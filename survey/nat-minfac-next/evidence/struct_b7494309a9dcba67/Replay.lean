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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
= 3 0
imp 27 7
* 1 11
s 29
= 4 30
imp 31 7
all 32
imp 33 7
* 3 30
+ 35 1
= 5 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 34 41
imp 42 7
s 5
+ 44 3
v n7
= 45 46
imp 47 7
all 48
imp 49 7
s 11
+ 51 3
* 44 13
s 53
= 52 54
imp 55 7
all 56
imp 57 7
v n4
* 3 54
+ 60 11
= 59 61
imp 62 7
all 63
imp 64 7
imp 65 7
imp 58 66
imp 67 7
v n8
* 11 69
s 70
+ 71 3
s 44
* 73 13
s 74
= 72 75
imp 76 7
all 77
imp 78 7
* 3 75
+ 80 70
= 59 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
imp 68 88
imp 50 89
all 90
all 91
s 59
+ 93 3
v n5
s 95
* 96 11
s 97
= 94 98
imp 99 7
all 100
imp 101 7
* 3 98
+ 103 59
= 5 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 111 7
imp 92 112
imp 113 7
imp 114 7
imp 43 115
imp 116 7
imp 117 7
all 118
imp 119 7
imp 120 7
all 121
imp 122 7
= 11 1
imp 124 18
imp 124 7
= 4 11
imp 127 7
all 128
imp 129 7
= 12 5
imp 131 7
all 132
imp 133 7
= 52 5
imp 135 7
all 136
imp 137 7
imp 17 7
imp 138 139
imp 130 140
all 141
imp 142 7
imp 134 143
imp 144 7
imp 145 7
imp 130 146
imp 147 7
imp 126 148
imp 149 7
imp 125 150
imp 151 7
= 3 13
imp 152 153
imp 123 154
all 155
all 156
imp 28 157
imp 26 158
all 159
all 160"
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
imp 188 123
all 246
all 247
= 7 17
imp 249 89
all 250
imp 251 89
imp 215 252
all 253
all 254
imp 201 89
imp 256 219
all 257
all 258
s 51
+ 260 1
= 261 5
imp 262 89
all 263
imp 264 89
= 59 17
imp 266 89
all 267
imp 268 89
= 59 127
imp 270 89
all 271
imp 272 89
imp 273 89
imp 252 274
imp 265 275
all 276
imp 277 89
imp 269 278
imp 279 89
imp 280 89
imp 265 281
imp 282 89
imp 283 89
all 284
imp 285 89
imp 286 89
all 277
imp 287 288
all 289
= 59 142
imp 291 89
all 292
imp 293 89
imp 294 89
imp 252 295
imp 265 296
all 297
imp 298 89
imp 273 299
imp 300 89
imp 301 89
imp 265 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 269 307
imp 265 308
all 309
all 310
= 5 51
= 1 51
imp 312 313
imp 312 89
imp 315 283
imp 316 89
imp 314 317
imp 318 89
imp 319 89
all 320
imp 321 89
all 322
= 17 51
imp 324 313
imp 324 89
imp 326 304
imp 327 89
imp 325 328
imp 329 89
imp 330 219
all 331
imp 269 332
imp 265 333
all 334
all 335
= 70 5
imp 337 89
all 338
imp 339 89
imp 313 89
= 1 5
imp 341 342
imp 269 343
all 344
imp 345 89
imp 265 346
imp 347 89
imp 348 89
imp 202 349
imp 315 350
imp 340 351
all 352
all 353
= 261 17
imp 355 89
all 356
imp 357 89
imp 201 349
imp 358 359
imp 340 360
all 361
all 362
imp 342 89
imp 364 89
imp 341 365
imp 366 89
imp 367 89
imp 269 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 349 373
imp 265 374
all 375
= 48 5
imp 377 89
all 378
imp 379 89
imp 380 206
all 381
= 5 0
imp 383 89
imp 207 384
imp 340 385
all 386
all 387
+ 51 1
= 389 5
imp 390 89
all 391
imp 392 89
= 25 69
imp 394 89
all 395
imp 396 89
imp 393 397
all 398
all 399
imp 207 123
imp 340 401
all 402
all 403
imp 252 89
imp 265 405
imp 406 89
imp 407 89
imp 269 408
imp 409 89
imp 410 89
all 411
imp 412 89
imp 349 413
imp 265 414
all 415
imp 269 89
imp 252 417
imp 265 418
all 419
imp 420 89
imp 265 421
imp 422 89
imp 348 423
imp 423 348
imp 425 89
imp 424 426
imp 427 89
all 428
* 127 1
= 430 17
imp 431 89
all 432
imp 433 89
= 430 5
imp 435 89
all 436
imp 437 89
imp 340 438
imp 434 439
all 440
all 441
all 442
imp 283 348
all 444
all 445
imp 319 348
all 447
imp 341 448
all 449
imp 319 269
all 451
all 452
* 51 5
s 454
= 261 455
imp 456 89
all 457
imp 458 89
* 1 455
+ 460 51
= 17 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
= 184 0
imp 469 89
all 470
imp 471 89
* 183 127
s 473
= 7 474
imp 475 89
all 476
imp 477 89
* 1 474
+ 479 5
= 142 480
imp 481 89
all 482
imp 483 89
imp 484 89
imp 478 485
imp 486 89
v n5
* 5 488
s 489
+ 490 1
s 183
* 492 127
s 493
= 491 494
imp 495 89
all 496
imp 497 89
* 1 494
+ 499 489
= 142 500
imp 501 89
all 502
imp 503 89
imp 504 89
imp 498 505
imp 506 89
imp 487 507
imp 472 508
all 509
all 510
imp 468 89
imp 511 512
imp 513 89
imp 514 89
imp 468 515
imp 516 89
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
all 523
= 389 6
imp 525 89
all 526
imp 527 89
all 528
= 389 17
imp 530 89
all 531
imp 532 89
= 389 69
imp 534 89
all 535
imp 536 89
imp 393 537
imp 533 538
all 539
all 540
= 430 69
imp 542 89
all 543
imp 544 89
imp 434 545
all 546
all 547
all 548
= 8 127
imp 550 89
all 551
imp 552 89
imp 553 269
imp 393 554
all 555
imp 136 89
imp 556 557
imp 558 89
imp 559 89
imp 393 560
imp 561 89
imp 562 89
all 563
imp 564 89
all 565
all 566
s 127
= 7 568
imp 569 89
all 570
imp 571 89
* 568 1
+ 573 5
= 574 17
imp 575 89
all 576
imp 577 89
imp 578 89
imp 572 579
imp 580 89
imp 581 89
all 582
imp 583 89
all 584
all 585
* 474 1
+ 587 5
= 588 142
imp 589 89
all 590
imp 591 89
imp 592 89
imp 478 593
imp 594 89
imp 595 487
all 596
all 597
all 598
all 599
imp 487 89
all 601
imp 602 89
all 603
all 604
all 605
imp 393 212
all 607
* 5 5
* 5 609
s 610
= 58 611
imp 612 89
all 613
imp 614 89
imp 393 615
all 616
* 127 17
* 618 59
* 163 70
= 619 620
all 621
all 622
all 623
all 624
= 389 142
imp 626 89
all 627
imp 628 89
= 8 142
imp 630 89
all 631
imp 632 89
= 59 488
imp 634 89
all 635
imp 636 89
imp 633 637
imp 393 638
all 639
= 25 127
imp 641 89
all 642
imp 643 89
* 183 488
s 645
* 646 5
* 568 488
s 648
* 649 1
s 650
= 647 651
imp 652 89
all 653
imp 654 89
imp 655 89
all 656
imp 657 89
imp 252 658
imp 644 659
imp 640 660
imp 629 661
all 662
all 663
all 664
all 665
s 70
* 5 667
+ 668 1
* 17 669
s 670
s 69
* 672 667
= 671 673
all 674
all 675
all 676
imp 219 273
imp 393 678
all 679
= 7 127
imp 681 89
all 682
imp 683 89
* 6 142
s 685
* 686 1
* 568 142
s 688
* 689 17
s 690
= 687 691
imp 692 89
all 693
imp 694 89
imp 684 695
all 696
imp 697 89
all 698
imp 699 89
imp 680 700
imp 533 701
all 702
all 703
s 573
+ 618 5
* 705 706
+ 17 707
* 1 706
+ 709 17
* 710 568
+ 711 5
= 708 712
all 713
all 714
all 715
all 716
= 184 689
imp 718 89
all 719
imp 720 89
* 1 689
+ 722 17
= 488 723
imp 724 89
all 725
imp 726 89
imp 727 89
imp 721 728
imp 729 89
* 689 1
= 731 5
imp 732 89
all 733
imp 734 89
+ 488 5
= 736 723
imp 737 89
all 738
imp 739 89
imp 740 89
imp 721 741
imp 742 89
imp 735 743
imp 730 744
all 745
all 746
all 747
all 748
all 749
= 389 127
imp 751 89
all 752
imp 753 89
imp 553 294
imp 393 755
all 756
= 5 723
imp 758 89
all 759
imp 760 89
imp 761 89
imp 721 762
imp 763 89
= 184 488
imp 765 89
all 766
imp 767 89
v n6
* 183 769
s 770
= 7 771
imp 772 89
all 773
imp 774 89
v n7
* 1 771
+ 777 5
= 776 778
imp 779 89
all 780
imp 781 89
imp 782 89
imp 775 783
imp 784 89
= 127 778
imp 786 89
all 787
imp 788 89
imp 789 89
imp 775 790
imp 791 89
imp 785 792
imp 768 793
all 794
all 795
imp 796 89
imp 764 797
imp 798 89
imp 799 89
all 800
imp 801 89
imp 553 802
imp 757 803
imp 754 804
all 805
all 806
all 807
all 808
imp 487 633
all 810
all 811
all 812
all 813
s 142
+ 815 1
s 488
= 816 817
imp 818 89
all 819
imp 820 89
* 815 5
+ 822 127
= 823 488
* 815 1
+ 825 17
= 826 488
imp 827 219
imp 824 828
imp 821 829
all 830
all 831
all 832
all 833
all 834
all 835
= 184 568
imp 837 89
all 838
imp 839 89
+ 573 17
= 841 142
imp 842 89
all 843
imp 844 89
imp 845 89
imp 840 846
imp 847 89
= 574 142
imp 849 89
all 850
imp 851 89
imp 852 89
imp 572 853
imp 854 89
imp 855 119
imp 848 856
all 857
all 858
all 859
all 860
imp 487 595
all 862
all 863
all 864
all 865
= 7 689
imp 867 89
all 868
imp 869 89
+ 722 5
= 488 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 870 876
imp 877 89
imp 878 119
imp 730 879
all 880
all 881
all 882
all 883
all 884
= 143 5
imp 886 89
all 887
imp 888 89
* 183 142
s 890
= 7 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 5
= 127 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
imp 785 904
imp 768 905
all 906
all 907
imp 908 89
all 909
imp 910 89
imp 889 911
imp 556 912
imp 393 913
all 914
all 915
all 916
all 917
+ 568 1
s 822
= 919 920
imp 921 89
all 922
imp 923 89
* 1 920
+ 925 127
= 17 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 924 931
imp 932 89
= 184 769
imp 934 89
all 935
imp 936 89
* 183 776
s 938
= 7 939
imp 940 89
all 941
imp 942 89
v n8
* 1 939
+ 945 5
= 944 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 943 951
imp 952 89
imp 953 487
imp 937 954
all 955
all 956
imp 957 89
imp 933 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
all 966
all 967
all 968
all 969
* 183 944
s 971
= 7 972
imp 973 89
all 974
imp 975 89
v n9
* 1 972
+ 978 5
= 977 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 976 984
imp 985 89
imp 986 785
imp 768 987
all 988
all 989
= 184 127
imp 991 89
all 992
imp 993 89
= 488 897
imp 995 89
all 996
imp 997 89
imp 998 89
imp 895 999
imp 1000 89
imp 1001 785
imp 994 1002
imp 990 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
all 1010
* 5 776
s 1012
+ 1013 1
= 1014 494
imp 1015 89
all 1016
imp 1017 89
+ 499 1012
= 142 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
imp 1018 1024
imp 1025 89
imp 487 1026
imp 937 1027
all 1028
all 1029
imp 933 89
imp 1030 1031
imp 1032 89
imp 1033 89
imp 468 1034
imp 1035 89
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
s 769
= 184 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 1027
all 1048
all 1049
* 127 488
s 1051
+ 1052 1
s 815
* 1054 5
s 1055
= 1053 1056
imp 1057 89
all 1058
imp 1059 89
* 1 1056
+ 1061 1051
= 17 1062
imp 1063 89
all 1064
imp 1065 89
imp 1066 89
imp 1060 1067
imp 1068 89
imp 1069 89
imp 1050 1070
imp 1071 89
imp 1072 89
imp 468 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1042 1081
all 1082
all 1083
all 1084
imp 1042 89
all 1086
imp 1087 89
all 1088
all 1089
* 5 769
s 1091
+ 1092 1
= 1093 494
imp 1094 89
all 1095
imp 1096 89
+ 499 1091
= 142 1098
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1097 1103
imp 1104 89
imp 487 1105
imp 472 1106
all 1107
all 1108
= 919 455
imp 1110 89
all 1111
imp 1112 89
+ 460 127
= 17 1114
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
imp 1113 1119
imp 1120 89
imp 1121 89
imp 1109 1122
imp 1123 89
imp 1124 89
imp 468 1125
imp 1126 89
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
all 1131
imp 1132 89
imp 1133 313
all 1134
all 1135
= 919 1056
imp 1137 89
all 1138
imp 1139 89
+ 1061 127
= 17 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
imp 1140 1146
imp 1147 89
imp 1148 89
imp 1050 1149
imp 1150 89
imp 1151 89
imp 468 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
= 184 776
imp 1161 89
all 1162
imp 1163 89
* 5 944
s 1165
+ 1166 1
= 1167 494
imp 1168 89
all 1169
imp 1170 89
+ 499 1165
= 142 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1171 1177
imp 1178 89
imp 487 1179
imp 1164 1180
all 1181
all 1182
* 817 5
s 1184
= 919 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 127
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
imp 468 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
* 1 127
= 5 1211
imp 1212 89
imp 1210 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1160 1218
all 1219
all 1220
all 1221
= 816 1185
imp 1223 89
all 1224
imp 1225 89
+ 1190 142
= 17 1227
imp 1228 89
all 1229
imp 1230 89
imp 1231 89
imp 1226 1232
imp 1233 89
imp 1234 89
imp 1183 1235
imp 1236 89
imp 1237 89
imp 468 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1210 119
imp 1246 1247
all 1248
all 1249
all 1250
all 1251
* 5 977
s 1253
+ 1254 1
= 1255 494
imp 1256 89
all 1257
imp 1258 89
+ 499 1253
= 142 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 487 1267
imp 937 1268
all 1269
all 1270
imp 1271 1031
imp 1272 89
imp 1273 89
imp 468 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
+ 944 769
= 184 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 1268
all 1288
all 1289
* 488 127
s 1291
+ 1292 1
+ 769 142
s 1294
* 1295 5
s 1296
= 1293 1297
imp 1298 89
all 1299
imp 1300 89
* 1 1297
+ 1302 1291
= 17 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1301 1308
imp 1309 89
imp 1310 89
imp 1290 1311
imp 1312 89
imp 1313 89
imp 468 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1282 1322
all 1323
all 1324
imp 1042 1325
all 1326
all 1327
all 1328
= 184 944
imp 1330 89
all 1331
imp 1332 89
imp 1333 1268
all 1334
all 1335
* 1043 5
s 1337
= 816 1338
imp 1339 89
all 1340
imp 1341 89
* 1 1338
+ 1343 142
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1342 1349
imp 1350 89
imp 1351 89
imp 1336 1352
imp 1353 89
imp 1354 89
imp 468 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1164 1268
all 1364
all 1365
imp 1366 1199
imp 1367 89
imp 1368 89
imp 468 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 340
imp 1363 1378
imp 147 1379
all 1380
all 1381
all 1382
all 1383
all 1384
= 184 51
imp 1386 89
all 1387
imp 1388 89
imp 1389 508
all 1390
all 1391
* 260 5
s 1393
= 919 1394
imp 1395 89
all 1396
imp 1397 89
* 1 1394
+ 1399 127
= 17 1400
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
imp 1398 1405
imp 1406 89
imp 1407 89
imp 1392 1408
imp 1409 89
imp 1410 89
imp 468 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
all 1419
imp 269 119
imp 340 1421
all 1422
all 1423
= 59 51
imp 1425 89
all 1426
imp 1427 89
imp 1428 313
all 1429
imp 231 89
all 1431
imp 1432 89
imp 1433 206
all 1434
imp 269 269
imp 102 1436
all 1437
imp 1438 89
imp 92 1439
imp 1440 89
imp 1441 89
imp 102 1442
imp 1443 89
all 1444
+ 69 1
= 1446 127
imp 1447 89
imp 684 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 393 1456
all 1457
all 1458
= 17 0
= 1 127
imp 1460 1461
+ 430 5
= 1463 142
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 684 1468
imp 1469 89
imp 754 1470
imp 1471 89
imp 1462 1472
imp 1473 89
imp 1450 1474
all 1475
all 1476
all 1477
all 1478
= 1 17
imp 383 1480
+ 70 5
= 1482 127
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 252 1487
imp 1488 89
imp 533 1489
imp 1490 89
imp 1481 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
all 1496
all 1497
imp 273 269
imp 294 1499
all 1500
imp 1501 89
imp 269 1502
imp 1503 89
imp 1504 89
imp 273 1505
imp 1506 89
imp 294 269
imp 273 1508
all 1509
imp 1510 89
imp 273 1511
imp 1512 89
imp 1513 89
imp 269 1514
imp 1515 89
imp 1507 1516
all 1517
all 1518
all 1519
= 430 18
imp 1521 89
all 1522
imp 1523 89
imp 1524 438
imp 434 1525
all 1526
all 1527
all 1528
imp 1524 434
imp 438 1530
all 1531
all 1532
all 1533
+ 17 163
+ 0 430
= 1535 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 340
all 1544
all 1545
* 488 5
+ 142 1547
* 488 1
+ 127 1549
= 1548 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
+ 127 1547
+ 17 1549
= 1558 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
= 1548 1559
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1566 1573
imp 1557 1574
all 1575
all 1576
all 1577
all 1578
* 142 5
+ 127 1580
* 142 1
+ 17 1582
= 1581 1583
imp 1584 89
all 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
+ 17 1580
+ 127 1582
= 1591 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1590 1599
all 1600
all 1601
all 1602
= 1582 127
imp 1604 89
all 1605
imp 1606 89
imp 1590 1566
imp 1607 1608
all 1609
all 1610
all 1611
all 1612
imp 340 1543
all 1614
all 1615
imp 637 269
imp 294 1617
all 1618
imp 1619 89
imp 294 1620
imp 1621 89
imp 1622 89
imp 273 1623
imp 1624 89
imp 273 1617
all 1626
imp 1627 89
imp 294 1628
imp 1629 89
imp 1630 89
imp 269 1631
imp 1632 89
imp 1625 1633
imp 1557 1634
all 1635
all 1636
all 1637
all 1638
imp 1460 383
= 7 142
imp 1641 89
all 1642
imp 1643 89
+ 618 1
= 1645 142
imp 1646 89
imp 1644 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 754 1652
imp 1653 89
imp 1640 1654
imp 1655 89
imp 1450 1656
all 1657
all 1658
all 1659
all 1660
imp 383 206
imp 533 1453
imp 1663 89
imp 1662 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
all 1669
all 1670
= 919 488
imp 1672 89
all 1673
imp 1674 89
* 142 127
+ 1676 17
= 1677 488
imp 1678 89
imp 1675 1679
imp 1680 89
= 7 488
imp 1682 89
all 1683
imp 1684 89
+ 1580 1
= 1686 488
imp 1687 89
imp 1685 1688
imp 1689 89
= 127 5
= 17 1
imp 1692 89
imp 1691 1693
imp 1694 89
imp 1690 1695
imp 1681 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
imp 1474 1450
imp 1656 1704
imp 754 1705
all 1706
all 1707
all 1708
all 1709
imp 1474 1447
imp 1656 1711
all 1712
all 1713
all 1714
all 1715
+ 142 430
= 1535 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1493 1724
all 1725
all 1726
all 1727
= 127 0
= 5 17
imp 1729 1730
= 184 142
imp 1732 89
all 1733
imp 1734 89
+ 1582 17
= 1736 127
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 629 1743
imp 1744 89
imp 1731 1745
imp 1746 89
imp 637 1508
all 1748
imp 1749 89
imp 273 1750
imp 1751 89
imp 1752 89
imp 294 1753
imp 1754 89
imp 1633 1755
imp 1747 1756
all 1757
all 1758
all 1759
all 1760
imp 1507 89
all 1762
imp 1763 89
imp 644 1764
all 1765
all 1766
all 1767
all 1764
all 1769
* 618 1
= 1771 163
imp 1772 89
all 1773
imp 1774 89
imp 340 1775
all 1776
all 1777
all 1778
imp 1460 89
imp 1775 340
imp 1780 1781
all 1782
all 1783
all 1784
= 430 488
imp 1786 89
all 1787
imp 1788 89
= 430 142
imp 1790 89
all 1791
imp 1792 89
= 59 769
imp 1794 89
all 1795
imp 1796 89
imp 637 294
imp 1797 1798
all 1799
imp 1800 89
imp 1793 1801
imp 1802 89
imp 1803 89
imp 1789 1804
imp 1805 89
* 17 488
= 59 1807
imp 1808 89
all 1809
imp 1810 89
* 17 142
= 59 1812
imp 1813 89
all 1814
imp 1815 89
* 17 127
= 59 1817
imp 1818 89
all 1819
imp 1820 89
imp 1816 1821
imp 1811 1822
imp 1806 1823
all 1824
all 1825
all 1826
all 1827
all 1828
imp 119 340
all 1830
all 1831
imp 269 313
imp 273 1833
all 1834
= 55 17
imp 1836 89
all 1837
imp 1838 89
imp 269 1428
imp 273 1840
all 1841
imp 1842 89
imp 97 1843
imp 1844 89
imp 1845 89
imp 1839 1846
imp 1847 89
imp 1835 1848
all 1849
all 1850
imp 273 313
imp 269 1852
all 1853
= 59 618
imp 1855 89
all 1856
imp 1857 89
imp 1858 273
imp 273 1858
imp 1860 89
imp 1859 1861
imp 1862 89
imp 1854 1863
all 1864
all 1865
all 1866
imp 294 313
imp 269 1868
all 1869
imp 1858 269
imp 269 1858
imp 1872 89
imp 1871 1873
imp 1874 89
imp 1870 1875
all 1876
all 1877
all 1878
= 261 127
imp 1880 89
all 1881
imp 1882 89
imp 341 1461
imp 294 1884
all 1885
imp 1886 89
imp 1883 1887
imp 1888 89
imp 434 89
imp 1890 438
imp 545 1891
imp 1891 545
imp 1893 89
imp 1892 1894
imp 1895 89
imp 1889 1896
all 1897
all 1898
all 1899
s 776
= 184 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 1180
all 1906
all 1907
s 817
* 1909 5
s 1910
= 919 1911
imp 1912 89
all 1913
imp 1914 89
* 1 1911
+ 1916 127
= 17 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1915 1922
imp 1923 89
imp 1924 89
imp 1908 1925
imp 1926 89
imp 1927 89
imp 468 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
* 5 127
= 1 1937
imp 1936 1938
imp 1246 1939
all 1940
all 1941
all 1942
all 1943
imp 341 1480
imp 273 1945
all 1946
imp 1947 89
imp 358 1948
imp 1949 89
= 1582 5
imp 1951 89
all 1952
imp 1953 89
imp 1954 1607
imp 1042 1955
all 1956
all 1957
imp 1950 1958
all 1959
all 1960
* 5 51
s 1962
+ 1963 1
= 1964 494
imp 1965 89
all 1966
imp 1967 89
+ 499 1962
= 142 1969
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 487 1976
imp 768 1977
all 1978
all 1979
* 568 5
s 1981
= 261 1982
imp 1983 89
all 1984
imp 1985 89
* 1 1982
+ 1987 51
= 17 1988
imp 1989 89
all 1990
imp 1991 89
imp 1992 89
imp 1986 1993
imp 1994 89
imp 1995 89
imp 1980 1996
imp 1997 89
imp 1998 89
imp 468 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
all 2007
+ 817 1
= 2009 1338
imp 2010 89
all 2011
imp 2012 89
+ 1343 488
= 17 2014
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 2013 2019
imp 2020 89
imp 2021 89
imp 1336 2022
imp 2023 89
imp 2024 89
imp 468 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 324 312
= 70 127
imp 2035 89
all 2036
imp 2037 89
imp 684 295
imp 265 2039
all 2040
imp 2041 89
imp 2038 2042
imp 2043 89
imp 2044 89
imp 358 2045
imp 2046 89
imp 326 2047
imp 2048 89
imp 2034 2049
imp 2050 89
= 142 51
imp 2052 313
imp 2052 89
imp 1797 89
imp 252 2055
imp 265 2056
all 2057
imp 2058 89
imp 637 2059
imp 2060 89
imp 2061 89
imp 265 2062
imp 2063 89
imp 2054 2064
imp 2065 89
imp 2053 2066
imp 2067 89
imp 2068 119
imp 2051 2069
imp 2033 2070
all 2071
all 2072
all 2073
imp 207 2074
all 2075
all 2076
imp 319 342
all 2078
imp 348 2079
all 2080
imp 2068 89
all 2082
hyp
spec 322 127 2084
= 5 142
= 488 51
imp 2087 313
imp 2087 89
= 59 776
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
imp 252 2094
imp 265 2095
all 2096
imp 2097 89
imp 1797 2098
imp 2099 89
imp 2100 89
imp 265 2101
imp 2102 89
imp 2089 2103
imp 2104 89
imp 2088 2105
imp 2106 89
= 1 488
imp 2107 2108
= 261 488
imp 2110 89
all 2111
imp 2112 89
imp 341 2108
imp 1797 2114
all 2115
imp 2116 89
imp 2113 2117
imp 2118 89
spec 2080 142 2084
mp 2119 2120 2084
spec 2109 1 2121
mp 2068 2122 2084
= 184 977
imp 2124 89
all 2125
imp 2126 89
v n10
* 5 2128
s 2129
+ 2130 1
= 2131 494
imp 2132 89
all 2133
imp 2134 89
+ 499 2129
= 142 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 487 2143
imp 2127 2144
all 2145
all 2146
+ 1043 1
* 1901 5
s 2149
= 2148 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 769
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
imp 2163 89
imp 2147 2164
imp 2165 89
imp 2166 89
imp 468 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
= 127 51
imp 2176 324
imp 2176 89
imp 637 89
imp 1644 2179
imp 265 2180
all 2181
imp 2182 89
imp 1793 2183
imp 2184 89
imp 2185 89
imp 1883 2186
imp 2187 89
imp 2178 2188
imp 2189 89
imp 2177 2190
imp 2191 89
imp 2107 1692
imp 2192 2193
imp 2175 2194
= 184 2128
imp 2196 89
all 2197
imp 2198 89
v n11
* 5 2200
s 2201
+ 2202 1
= 2203 494
imp 2204 89
all 2205
imp 2206 89
+ 499 2201
= 142 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2207 2213
imp 2214 89
imp 487 2215
imp 2199 2216
all 2217
all 2218
+ 1901 1
s 944
* 2221 5
s 2222
= 2220 2223
imp 2224 89
all 2225
imp 2226 89
* 1 2223
+ 2228 776
= 17 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2227 2234
imp 2235 89
imp 2236 89
imp 2219 2237
imp 2238 89
imp 2239 89
imp 468 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2052 312
= 70 488
imp 2250 89
all 2251
imp 2252 89
imp 684 2055
imp 265 2254
all 2255
imp 2256 89
imp 2253 2257
imp 2258 89
imp 2259 89
imp 358 2260
imp 2261 89
imp 2054 2262
imp 2263 89
imp 2249 2264
imp 2265 89
= 769 51
imp 2267 313
imp 2267 89
= 59 944
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 252 2274
imp 265 2275
all 2276
imp 2277 89
imp 2093 2278
imp 2279 89
imp 2280 89
imp 265 2281
imp 2282 89
imp 2269 2283
imp 2284 89
imp 2268 2285
imp 2286 89
imp 2287 119
imp 2266 2288
imp 2248 2289
all 2290
= 184 2200
imp 2292 89
all 2293
imp 2294 89
v n12
* 5 2296
s 2297
+ 2298 1
= 2299 494
imp 2300 89
all 2301
imp 2302 89
+ 499 2297
= 142 2304
imp 2305 89
all 2306
imp 2307 89
imp 2308 89
imp 2303 2309
imp 2310 89
imp 487 2311
imp 2295 2312
all 2313
all 2314
s 977
* 2316 5
s 2317
= 2009 2318
imp 2319 89
all 2320
imp 2321 89
* 1 2318
+ 2323 488
= 17 2324
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
imp 2322 2329
imp 2330 89
imp 2331 89
imp 2315 2332
imp 2333 89
imp 2334 89
imp 468 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
= 776 51
imp 2344 313
imp 2344 89
= 59 977
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 252 2351
imp 265 2352
all 2353
imp 2354 89
imp 2273 2355
imp 2356 89
imp 2357 89
imp 265 2358
imp 2359 89
imp 2346 2360
imp 2361 89
imp 2345 2362
imp 2363 89
imp 2364 119
imp 2051 2365
imp 2343 2366
all 2367
all 2368
imp 1729 89
v n13
* 5 2371
s 2372
+ 2373 1
= 2374 494
imp 2375 89
all 2376
imp 2377 89
+ 499 2372
= 142 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 487 2386
imp 1333 2387
all 2388
all 2389
imp 2390 2022
imp 2391 89
imp 2392 89
imp 468 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
= 944 51
imp 2402 313
imp 2402 89
= 59 2128
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 252 2409
imp 265 2410
all 2411
imp 2412 89
imp 2350 2413
imp 2414 89
imp 2415 89
imp 265 2416
imp 2417 89
imp 2404 2418
imp 2419 89
imp 2403 2420
imp 2421 89
imp 2422 119
imp 2051 2423
imp 2401 2424
all 2425
all 2426
all 2427
imp 207 2428
spec 2076 142 2084
spec 2429 127 2430
mp 2370 2431 2084
spec 2369 17 2432
spec 2291 5 2433
spec 2195 1 2434
mp 2033 2435 2084
mp 2051 2436 2084
mp 2068 2437 2084
subst 1692 1 142 2123 2438
mp 2086 2084 2439
intro 2440
gen 2441
mp 2083 2085 2442
intro 2443
dne 2444
intro 2445
intro 2446
gen 2447
gen 2448
intro 2449
intro 2450
gen 2451
gen 2452
intro 2453
spec 229 1 2084
spec 228 5 2455
imp 330 553
= 70 17
imp 2458 89
all 2459
imp 2460 89
imp 2176 313
imp 252 2179
imp 265 2463
all 2464
imp 2465 89
imp 294 2466
imp 2467 89
imp 2468 89
imp 265 2469
imp 2470 89
imp 2178 2471
imp 2472 89
imp 2462 2473
imp 2474 89
imp 2475 219
all 2476
imp 273 2477
imp 265 2478
spec 335 5 2084
spec 2479 5 2480
mp 358 2084 2084
intro 2482
intro 2483
mp 1949 2084 2484
intro 2485
dne 2486
mp 358 2481 2487
spec 92 5 2084
mp 2461 2488 2489
spec 2457 1 2490
mp 319 2491 2084
mp 219 2456 2492
spec 258 1 2084
spec 257 5 2494
spec 362 1 2084
spec 361 5 2496
imp 330 273
spec 452 5 2084
spec 2498 1 2499
mp 319 2500 2084
mp 269 2497 2501
mp 316 2084 2084
intro 2503
intro 2504
mp 318 2084 2505
intro 2506
dne 2507
= 261 51
imp 2509 89
all 2510
imp 2511 89
spec 196 51 2084
subst 265 5 51 2084 2487
mp 2512 2513 2514
intro 2515
mp 315 2508 2516
mp 265 2084 2084
intro 2518
intro 2519
mp 282 2517 2520
intro 2521
dne 2522
mp 265 2502 2523
mp 252 2524 2084
mp 1950 2525 2084
intro 2526
mp 405 2495 2527
mp 123 2493 2528
intro 2529
gen 2530
intro 2531
gen 2532
mp 2081 2454 2533
intro 2534
imp 553 1692
imp 136 2536
spec 229 5 2084
spec 2537 1 2538
imp 2068 219
all 2540
imp 294 2541
imp 265 2542
spec 335 17 2084
spec 2543 1 2544
imp 2107 348
spec 449 142 2084
mp 2054 2547 2084
spec 2546 1 2548
mp 2068 2549 2084
mp 347 2550 2520
intro 2551
dne 2552
mp 265 2545 2553
= 1549 127
imp 2555 89
all 2556
imp 2557 89
= 70 769
imp 2559 89
all 2560
imp 2561 89
* 769 1
= 2563 5
imp 2564 89
all 2565
imp 2566 89
imp 2567 340
imp 2562 2568
spec 442 1 2084
spec 441 142 2570
spec 2569 17 2571
imp 2107 1797
spec 452 142 2084
spec 2573 1 2574
mp 2068 2575 2084
mp 637 2572 2576
imp 1389 1268
all 2578
all 2579
= 2220 1394
imp 2581 89
all 2582
imp 2583 89
+ 1399 776
= 17 2585
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
imp 2584 2590
imp 2591 89
imp 2592 89
imp 2580 2593
imp 2594 89
imp 2595 89
imp 468 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
= 389 488
imp 2605 89
all 2606
imp 2607 89
imp 1389 2144
all 2609
all 2610
+ 2221 1
= 2612 1394
imp 2613 89
all 2614
imp 2615 89
+ 1399 944
= 17 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
imp 2616 2622
imp 2623 89
imp 2624 89
imp 2611 2625
imp 2626 89
imp 2627 89
imp 468 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
= 919 2150
imp 2637 89
all 2638
imp 2639 89
+ 2155 127
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2640 2646
imp 2647 89
imp 2648 89
imp 2147 2649
imp 2650 89
imp 2651 89
imp 468 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 2567
imp 2636 2661
imp 2608 2662
= 389 769
imp 2664 89
all 2665
imp 2666 89
imp 1389 2216
all 2668
all 2669
= 816 1394
imp 2671 89
all 2672
imp 2673 89
+ 1399 142
= 17 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2674 2680
imp 2681 89
imp 2682 89
imp 2670 2683
imp 2684 89
imp 2685 89
imp 468 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
= 919 2223
imp 2695 89
all 2696
imp 2697 89
+ 2228 127
= 17 2699
imp 2700 89
all 2701
imp 2702 89
imp 2703 89
imp 2698 2704
imp 2705 89
imp 2706 89
imp 2219 2707
imp 2708 89
imp 2709 89
imp 468 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 340
imp 2694 2719
imp 2667 2720
all 2721
imp 1389 2312
all 2723
all 2724
imp 2725 2683
imp 2726 89
imp 2727 89
imp 468 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 1164 2312
all 2737
all 2738
imp 2739 1199
imp 2740 89
imp 2741 89
imp 468 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 340
imp 2736 2751
imp 754 2752
all 2753
all 2754
imp 2390 1352
imp 2756 89
imp 2757 89
imp 468 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 1164 2387
all 2767
all 2768
imp 2769 1199
imp 2770 89
imp 2771 89
imp 468 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
imp 2780 340
imp 2766 2781
imp 147 2782
all 2783
all 2784
all 2785
spec 1384 142 2084
spec 2786 51 2787
spec 2755 127 2788
spec 2722 142 2789
spec 2663 17 2790
= 0 127
imp 2792 89
= 2 142
imp 2794 89
all 2795
imp 2796 89
= 0 1
imp 2798 89
imp 2799 393
imp 112 2800
spec 225 0 2084
spec 2801 127 2802
spec 112 127 2084
mp 2797 2803 2804
refl 0
law 2806
subst 206 0 127 2084 2807
mp 1729 2084 2808
intro 2809
mp 2793 2805 2810
mp 629 2791 2811
spec 1419 142 2084
mp 2604 2812 2813
mp 2033 2814 2084
mp 2558 2577 2815
mp 273 2554 2816
spec 2476 5 2817
mp 2051 2818 2084
mp 123 2539 2819
imp 2107 553
imp 2287 219
all 2822
imp 1797 2823
imp 265 2824
spec 335 142 2084
spec 2825 5 2826
imp 2475 348
spec 449 17 2084
= 1549 51
imp 2830 89
all 2831
imp 2832 89
spec 1429 142 2084
subst 2567 17 51 2084 2815
mp 2833 2834 2835
mp 2052 2084 2836
intro 2837
mp 326 2829 2838
spec 2828 5 2839
mp 2051 2840 2084
mp 1949 2841 2484
intro 2842
dne 2843
mp 358 2827 2844
= 430 769
imp 2846 89
all 2847
imp 2848 89
imp 438 2849
imp 2660 2850
imp 937 2216
all 2852
all 2853
imp 2854 1031
imp 2855 89
imp 2856 89
imp 468 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
= 1582 776
imp 2866 89
all 2867
imp 2868 89
imp 1954 2869
imp 2865 2870
all 2871
= 1549 5
imp 2873 89
all 2874
imp 2875 89
imp 2876 2558
imp 1042 2877
all 2878
all 2879
imp 1889 2880
spec 1960 5 2084
spec 2881 142 2882
mp 1950 2883 2841
spec 2872 127 2884
spec 2851 17 2885
mp 2033 2886 2084
imp 2475 294
spec 452 17 2084
spec 2888 5 2889
mp 2051 2890 2084
mp 2038 2887 2891
mp 2253 2845 2892
spec 2821 1 2893
mp 2068 2894 2084
mp 219 2820 2895
mp 119 2084 2896
intro 2897
mp 2034 2084 2084
intro 2899
intro 2900
mp 2050 2084 2901
intro 2902
dne 2903
imp 1333 1977
all 2905
all 2906
= 261 1338
imp 2908 89
all 2909
imp 2910 89
+ 1343 51
= 17 2912
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
imp 2911 2917
imp 2918 89
imp 2919 89
imp 2907 2920
imp 2921 89
imp 2922 89
imp 468 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2907 2022
imp 2932 89
imp 2933 89
imp 468 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2127 1977
all 2943
all 2944
imp 2945 2164
imp 2946 89
imp 2947 89
imp 468 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2945 2649
imp 2957 89
imp 2958 89
imp 468 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
= 127 1
imp 2967 2968
imp 2956 2969
imp 2199 1977
all 2971
all 2972
= 816 2223
imp 2974 89
all 2975
imp 2976 89
+ 2228 142
= 17 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
imp 2977 2983
imp 2984 89
imp 2985 89
imp 2973 2986
imp 2987 89
imp 2988 89
imp 468 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2973 2707
imp 2998 89
imp 2999 89
imp 468 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 119
imp 2997 3009
all 3010
imp 1164 1977
all 3012
all 3013
imp 3014 1235
imp 3015 89
imp 3016 89
imp 468 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3014 1199
imp 3026 89
imp 3027 89
imp 468 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 119
imp 3025 3037
all 3038
all 3039
spec 1251 51 2084
spec 3040 127 3041
spec 3011 17 3042
spec 2970 51 3043
imp 2127 508
all 3045
all 3046
imp 3047 2164
imp 3048 89
imp 3049 89
imp 468 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
subst 3058 142 51 2084 2084
mp 2942 3044 3059
spec 2007 127 2084
mp 2931 3060 3061
mp 324 2904 3062
refl 5
law 3064
subst 1480 5 51 3063 3065
mp 2053 2084 2084
intro 3067
intro 3068
mp 2067 2084 3069
intro 3070
dne 3071
mp 2052 3072 2084
subst 119 51 5 3066 3073
refl 1
law 3075
subst 342 1 5 3074 3076
mp 119 2084 3077
intro 3078
mp 2054 2898 3079
intro 3080
dne 3081
intro 3082
intro 3083
intro 3084
gen 3085
gen 3086
gen 3087
intro 3088
gen 3089
gen 3090
mp 2077 2535 3091
intro 3092
= 184 817
imp 3094 89
all 3095
imp 3096 89
imp 3097 1977
all 3098
all 3099
s 568
* 3101 5
s 3102
= 261 3103
imp 3104 89
all 3105
imp 3106 89
* 1 3103
+ 3108 51
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3107 3114
imp 3115 89
imp 3116 89
imp 3100 3117
imp 3118 89
imp 3119 89
imp 468 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 2007 3128
all 3129
imp 472 1977
all 3131
all 3132
imp 3133 512
imp 3134 89
imp 3135 89
imp 468 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
ind 2007
spec 523 51 2084
mp 3144 3145 3146
imp 1047 1977
all 3148
all 3149
imp 3150 1149
imp 3151 89
imp 3152 89
imp 468 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
* 51 51
spec 56 51 2084
imp 937 1977
all 3164
all 3165
imp 3166 1031
imp 3167 89
imp 3168 89
imp 468 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
* 127 51
s 3178
+ 3179 1
= 3180 1056
imp 3181 89
all 3182
imp 3183 89
+ 1061 3178
= 17 3185
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
imp 3184 3190
imp 3191 89
imp 3192 89
imp 3150 3193
imp 3194 89
imp 3195 89
imp 468 3196
imp 3197 89
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3177 3204
all 3205
spec 1084 51 2084
spec 3206 1 3207
spec 3205 51 3208
mp 2007 3209 2084
subst 3161 3162 51 3163 3210
intro 3211
gen 3212
mp 3130 3147 3213
mp 2008 3093 3214
intro 3215
imp 1160 1955
all 3217
imp 1957 3218
all 3219
imp 438 434
imp 1133 3221
all 3222
ind 1957
mp 1883 2084 2084
intro 3225
intro 3226
mp 1888 2084 3227
intro 3228
dne 3229
subst 265 17 51 2084 3230
mp 2512 2513 3231
intro 3232
= 430 51
imp 3234 89
all 3235
imp 3236 89
spec 1429 17 2084
imp 472 1027
all 3239
all 3240
imp 3241 1122
imp 3242 89
imp 3243 89
imp 468 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 313
spec 1135 5 2084
spec 3253 1 3254
mp 1133 3255 2084
subst 1954 1 51 3256 2084
mp 3237 3238 3257
mp 324 3233 3258
intro 3259
dne 3260
intro 3261
intro 3262
gen 3263
mp 3223 3224 3264
imp 1210 89
all 3266
imp 1282 89
all 3268
imp 3269 89
spec 1089 17 2084
spec 3270 5 3271
= 1549 142
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 2876 89
* 5 142
= 1549 3279
imp 3280 89
all 3281
imp 3282 89
imp 3278 3276
imp 3283 3284
imp 3284 3283
imp 3286 89
imp 3285 3287
= 261 769
imp 3289 89
all 3290
imp 3291 89
= 1 769
imp 341 3293
imp 2093 3294
all 3295
imp 3296 89
imp 3292 3297
imp 3298 89
= 2563 69
imp 3300 89
all 3301
imp 3302 89
= 2563 17
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3308 2567
imp 3303 3309
imp 3309 3303
imp 3311 89
imp 3310 3312
imp 3313 89
imp 3299 3314
= 261 776
imp 3316 89
all 3317
imp 3318 89
= 1 776
imp 341 3320
imp 2273 3321
all 3322
imp 3323 89
imp 3319 3324
imp 3325 89
* 776 1
= 3327 69
imp 3328 89
all 3329
imp 3330 89
= 3327 17
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
= 3327 5
imp 3337 89
all 3338
imp 3339 89
imp 3336 3340
imp 3331 3341
imp 3341 3331
imp 3343 89
imp 3342 3344
imp 3345 89
imp 3326 3346
all 3347
spec 1899 142 2084
spec 3348 1 3349
spec 3315 127 3350
mp 2119 3351 2084
mp 3285 2084 2084
intro 3353
intro 3354
mp 3288 3352 3355
intro 3356
dne 3357
= 816 1911
imp 3359 89
all 3360
imp 3361 89
+ 1916 142
= 17 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3362 3368
imp 3369 89
imp 3370 89
imp 1908 3371
imp 3372 89
imp 3373 89
imp 468 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
= 184 2221
imp 3383 89
all 3384
imp 3385 89
imp 3386 1268
all 3387
all 3388
s 1043
* 3390 5
s 3391
= 919 3392
imp 3393 89
all 3394
imp 3395 89
* 1 3392
+ 3397 127
= 17 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
imp 3396 3403
imp 3404 89
imp 3405 89
imp 3389 3406
imp 3407 89
imp 3408 89
imp 468 3409
imp 3410 89
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
= 1 3279
imp 3417 3418
imp 1363 3419
= 816 2150
imp 3421 89
all 3422
imp 3423 89
+ 2155 142
= 17 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3424 3430
imp 3431 89
imp 3432 89
imp 2147 3433
imp 3434 89
imp 3435 89
imp 468 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
= 184 2316
imp 3445 89
all 3446
imp 3447 89
imp 3448 2144
all 3449
all 3450
s 1901
* 3452 5
s 3453
= 919 3454
imp 3455 89
all 3456
imp 3457 89
* 1 3454
+ 3459 127
= 17 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3458 3465
imp 3466 89
imp 3467 89
imp 3451 3468
imp 3469 89
imp 3470 89
imp 468 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
= 1 489
imp 3479 3480
imp 3444 3481
all 3482
imp 1164 2216
all 3484
all 3485
imp 3486 1235
imp 3487 89
imp 3488 89
imp 468 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 1905 2216
all 3498
all 3499
imp 3500 1925
imp 3501 89
imp 3502 89
imp 468 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
= 1 1091
imp 3511 3512
imp 3497 3513
all 3514
all 3515
spec 1943 127 2084
spec 3516 17 3517
spec 3483 1 3518
spec 3420 5 3519
mp 1210 3520 2084
mp 3382 3521 2084
subst 2567 5 1211 3522 2084
mp 3283 3358 3523
= 919 1338
imp 3525 89
all 3526
imp 3527 89
+ 1343 127
= 17 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3528 3534
imp 3535 89
imp 3536 89
imp 1336 3537
imp 3538 89
imp 3539 89
imp 468 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
= 2563 488
imp 3549 89
all 3550
imp 3551 89
imp 2567 3552
imp 3548 3553
spec 3554 1 2084
mp 1210 3555 2084
mp 2876 3556 2084
mp 3276 2084 3557
intro 3558
mp 3278 3524 3559
mp 3276 2084 3560
intro 3561
mp 3276 2084 2084
intro 3563
mp 3277 3562 3564
intro 3565
dne 3566
mp 3276 2084 3567
intro 3568
gen 3569
mp 3267 3272 3570
intro 3571
dne 3572
intro 3573
intro 3574
gen 3575
intro 3576
gen 3577
mp 3220 3265 3578
intro 3579
gen 3580
gen 3581
mp 1961 3216 3582
intro 3583
* 142 769
s 3585
+ 3586 1
= 3587 1911
imp 3588 89
all 3589
imp 3590 89
+ 1916 3585
= 17 3592
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
imp 3599 89
imp 1908 3600
imp 3601 89
imp 3602 89
imp 468 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
= 816 3392
imp 3612 89
all 3613
imp 3614 89
+ 3397 142
= 17 3616
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 3615 3621
imp 3622 89
imp 3623 89
imp 3389 3624
imp 3625 89
imp 3626 89
imp 468 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3417 119
imp 3635 3636
= 816 3454
imp 3638 89
all 3639
imp 3640 89
+ 3459 142
= 17 3642
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 3641 3647
imp 3648 89
imp 3649 89
imp 3451 3650
imp 3651 89
imp 3652 89
imp 468 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3479 119
imp 3661 3662
all 3663
imp 3486 1199
imp 3665 89
imp 3666 89
imp 468 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 119
imp 3497 3676
all 3677
all 3678
spec 1251 127 2084
spec 3679 183 3680
spec 3664 1 3681
spec 3637 1937 3682
mp 1936 3683 2084
* 127 776
s 3685
+ 3686 1
= 3687 3392
imp 3688 89
all 3689
imp 3690 89
+ 3397 3685
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
imp 3699 89
imp 3389 3700
imp 3701 89
imp 3702 89
imp 468 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3548 3711
imp 937 2144
all 3713
all 3714
imp 3715 1031
imp 3716 89
imp 3717 89
imp 468 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 1047 2144
all 3727
all 3728
* 127 944
s 3730
+ 3731 1
= 3732 1056
imp 3733 89
all 3734
imp 3735 89
+ 1061 3730
= 17 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3736 3742
imp 3743 89
imp 3744 89
imp 3729 3745
imp 3746 89
imp 3747 89
imp 468 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3726 3756
all 3757
spec 1084 127 2084
spec 3758 17 3759
spec 3712 5 3760
mp 1246 3761 2084
mp 3611 3684 3762
intro 3763
intro 3764
gen 3765
gen 3766
gen 3767
gen 3768
mp 1944 3584 3769
intro 3770
imp 545 438
imp 438 545
imp 3773 89
imp 3772 3774
imp 294 1852
all 3776
imp 637 313
imp 269 3778
all 3779
= 59 161
imp 3781 89
all 3782
imp 3783 89
imp 3784 269
imp 269 3784
imp 3786 89
imp 3785 3787
imp 3788 89
imp 3780 3789
all 3790
spec 1878 5 2084
spec 3791 1 3792
spec 1876 17 3793
= 1 142
imp 341 3795
imp 637 3796
= 261 142
imp 3798 89
all 3799
imp 3800 89
all 3797
imp 3802 89
imp 3801 3803
mp 3802 2084 2084
intro 3805
intro 3806
mp 3804 2084 3807
intro 3808
dne 3809
spec 3797 1 3810
mp 294 3811 2084
mp 341 3812 2084
subst 294 1 127 3813 2084
mp 1607 2084 3814
intro 3815
dne 3816
intro 3817
intro 3818
gen 3819
mp 3777 3794 3820
mp 3772 2084 2084
intro 3822
intro 3823
mp 3775 3821 3824
intro 3825
dne 3826
mp 545 3827 2084
intro 3828
intro 3829
mp 1892 2084 3830
= 1 69
* 1 17
= 70 3833
spec 66 5 2084
spec 3834 1 3835
refl 59
law 3837
subst 3832 59 64 3836 3838
= 1582 17
imp 3840 89
all 3841
imp 3842 89
= 1582 69
imp 3844 89
all 3845
imp 3846 89
imp 3843 3847
= 1549 17
imp 3849 89
all 3850
imp 3851 89
= 1549 69
imp 3853 89
all 3854
imp 3855 89
imp 3852 3856
all 3857
spec 548 17 2084
spec 3858 1 3859
spec 3848 5 3860
mp 1890 2084 2084
mp 438 3861 3862
subst 1954 64 59 3839 3863
mp 545 2084 3864
intro 3865
= 1582 163
imp 3867 89
all 3868
imp 3869 89
imp 1607 3870
spec 3858 5 3859
spec 3871 1 3872
mp 434 3873 2084
mp 545 2084 3874
intro 3875
mp 1890 3866 3876
intro 3877
dne 3878
intro 3879
mp 1893 3831 3880
intro 3881
intro 3882
gen 3883
gen 3884
gen 3885
mp 1900 3771 3886
intro 3887
imp 1821 269
imp 269 1821
imp 3890 89
imp 3889 3891
* 127 142
= 59 3893
imp 3894 89
all 3895
imp 3896 89
imp 3897 273
imp 273 3897
imp 3899 89
imp 3898 3900
imp 3901 89
imp 3780 3902
imp 3784 294
imp 294 3784
imp 3905 89
imp 3904 3906
imp 3907 89
imp 1854 3908
all 3909
spec 1866 5 2084
spec 3910 17 3911
spec 3903 1 3912
mp 1870 3913 2084
mp 3889 2084 2084
intro 3915
intro 3916
mp 3892 3914 3917
intro 3918
dne 3919
* 5 17
= 430 1211
spec 66 17 2084
spec 3922 5 3923
subst 340 69 3921 3924 2084
mp 1821 3920 3925
intro 3926
mp 1871 2084 3927
= 1 618
refl 69
law 3930
subst 3929 69 3921 3924 3931
= 70 163
imp 3933 89
all 3934
imp 3935 89
imp 2038 3936
spec 548 1 2084
spec 547 5 3938
spec 3937 17 3939
mp 269 3940 2084
subst 340 3921 69 3932 3941
intro 3942
mp 1872 3928 3943
intro 3944
intro 3945
gen 3946
gen 3947
gen 3948
mp 1879 3888 3949
intro 3950
* 17 51
spec 53 17 2084
= 59 163
imp 3954 89
all 3955
imp 3956 89
imp 273 1428
imp 269 3958
all 3959
imp 3960 89
imp 1839 3961
imp 3962 89
imp 3963 89
imp 97 3964
imp 3965 89
= 55 127
imp 3967 89
all 3968
imp 3969 89
imp 294 1428
imp 273 3971
all 3972
imp 3973 89
imp 3970 3974
imp 3975 89
imp 3976 89
imp 1839 3977
imp 3978 89
= 59 1676
imp 3980 89
all 3981
imp 3982 89
* 142 51
= 59 3984
imp 3985 89
all 3986
imp 3987 89
imp 3983 3988
imp 3784 3989
imp 3979 3990
= 55 142
imp 3992 89
all 3993
imp 3994 89
imp 637 1428
imp 294 3996
all 3997
imp 3998 89
imp 3995 3999
imp 4000 89
imp 4001 89
imp 3970 4002
imp 4003 89
= 59 3952
imp 4005 89
all 4006
imp 4007 89
imp 1816 4008
imp 1821 4009
imp 4004 4010
all 4011
imp 1797 294
imp 637 4013
all 4014
imp 4015 89
imp 1789 4016
imp 4017 89
imp 4018 89
imp 1793 4019
imp 4020 89
imp 1811 1821
imp 1816 4022
imp 4021 4023
all 4024
all 4025
spec 1828 1 2084
spec 1827 5 4027
spec 4026 51 4028
spec 4012 17 4029
spec 3991 1 4030
spec 1850 1 2084
spec 1849 5 4032
mp 1854 4033 2084
mp 3966 4031 4034
= 3833 70
spec 3955 17 2084
= 1 163
spec 3922 1 3923
refl 70
law 4040
subst 4038 70 3833 4039 4041
mp 4036 4037 4042
intro 4043
mp 3957 4035 4044
mp 1858 4045 2084
subst 340 3952 17 3953 4046
intro 4047
mp 1859 2084 4048
= 70 142
imp 4050 89
all 4051
imp 4052 89
= 70 1580
imp 4054 89
all 4055
imp 4056 89
imp 4053 4057
spec 547 17 3938
spec 4058 5 4059
mp 273 4060 2084
intro 4061
mp 1860 4049 4062
intro 4063
intro 4064
gen 4065
gen 4066
gen 4067
mp 1867 3951 4068
intro 4069
spec 97 5 2084
mp 1839 2084 4071
spec 97 1 2084
mp 97 2084 4073
spec 1831 1 2084
spec 1830 51 4075
spec 3776 1 2084
mp 273 4077 2084
mp 269 4078 2084
mp 313 4076 4079
intro 4080
intro 4081
gen 4082
mp 1842 4074 4083
intro 4084
mp 1845 4072 4085
intro 4086
intro 4087
gen 4088
gen 4089
mp 1851 4070 4090
intro 4091
subst 438 5 1 2084 2489
intro 4093
gen 4094
gen 4095
mp 1832 4092 4096
intro 4097
* 127 769
= 59 4099
imp 4100 89
all 4101
imp 4102 89
= 59 1051
imp 4104 89
all 4105
imp 4106 89
* 142 776
= 59 4108
imp 4109 89
all 4110
imp 4111 89
= 59 3585
imp 4113 89
all 4114
imp 4115 89
imp 4116 269
imp 4112 4117
all 4118
imp 4119 89
imp 4107 4120
imp 4121 89
imp 4122 89
imp 4103 4123
imp 4124 89
imp 4125 89
all 4126
* 488 944
= 59 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 1499
all 4133
imp 4134 89
imp 269 4135
imp 4136 89
imp 4137 89
imp 4112 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
spec 1769 3279 2084
spec 4143 1937 4144
= 70 3893
imp 4146 89
all 4147
imp 4148 89
= 430 1051
imp 4150 89
all 4151
imp 4152 89
= 430 4099
imp 4154 89
all 4155
imp 4156 89
mp 4122 2084 2084
intro 4158
intro 4159
mp 4124 2084 4160
intro 4161
dne 4162
mp 4119 2084 2084
intro 4164
intro 4165
mp 4121 4163 4166
intro 4167
dne 4168
spec 4118 17 4169
= 1807 1807
spec 4155 488 2084
refl 1807
law 4173
mp 4171 4172 4174
intro 4175
mp 4157 4170 4176
= 1812 1812
spec 4151 142 2084
refl 1812
law 4180
mp 4178 4179 4181
intro 4182
mp 4153 4177 4183
* 142 488
= 430 4185
imp 4186 89
all 4187
imp 4188 89
= 70 4185
imp 4190 89
all 4191
imp 4192 89
imp 438 1954
imp 1607 4194
imp 340 2876
imp 3852 4196
all 4197
spec 442 17 2084
spec 4198 5 4199
spec 4195 3893 4200
= 430 3585
imp 4202 89
all 4203
imp 4204 89
= 430 4108
imp 4206 89
all 4207
imp 4208 89
* 488 776
= 59 4210
imp 4211 89
all 4212
imp 4213 89
imp 4214 273
imp 4132 4215
= 70 3585
imp 4217 89
all 4218
imp 4219 89
all 4216
imp 4221 89
imp 4220 4222
= 70 4108
imp 4224 89
all 4225
imp 4226 89
imp 4223 89
imp 4228 89
imp 4227 4229
mp 4228 2084 2084
intro 4231
intro 4232
mp 4230 2084 4233
intro 4234
dne 4235
mp 4221 2084 2084
intro 4237
intro 4238
mp 4223 4236 4239
intro 4240
dne 4241
spec 4216 17 4242
mp 4209 4243 2084
mp 4205 4244 2084
mp 434 4201 4245
* 488 769
= 59 4247
imp 4248 89
all 4249
imp 4250 89
* 488 17
* 4252 1
= 4253 1547
imp 4254 89
all 4255
imp 4256 89
imp 340 4257
* 769 17
* 4259 1
* 769 5
= 4260 4261
imp 4262 89
all 4263
imp 4264 89
imp 340 4265
all 4266
spec 1778 127 2084
spec 4267 1 4268
spec 4258 142 4269
imp 2093 1797
imp 2273 4271
= 1549 769
imp 4273 89
all 4274
imp 4275 89
all 4272
imp 4277 89
imp 4276 4278
= 1549 776
imp 4280 89
all 4281
imp 4282 89
imp 4279 89
imp 4284 89
imp 4283 4285
mp 4284 2084 2084
intro 4287
intro 4288
mp 4286 2084 4289
intro 4290
dne 4291
mp 4277 2084 2084
intro 4293
intro 4294
mp 4279 4292 4295
intro 4296
dne 4297
spec 4272 1 4298
* 1580 1
= 4300 4108
imp 4301 89
all 4302
imp 4303 89
= 142 0
imp 4305 89
imp 4257 340
imp 4306 4307
= 488 0
imp 4309 89
imp 4265 340
imp 4310 4311
all 4312
spec 1784 127 2084
spec 4313 1 4314
spec 4308 769 4315
mp 2370 4316 2084
= 1 1580
refl 430
law 4319
subst 4318 430 5 2084 4320
mp 4227 2084 2084
intro 4322
intro 4323
mp 4230 2084 4324
intro 4325
dne 4326
subst 4132 5 430 4321 4327
mp 4304 4317 4328
mp 2093 4299 4329
= 4300 3585
imp 4331 89
all 4332
imp 4333 89
spec 4308 488 4315
mp 2370 4335 2084
mp 4220 2084 2084
intro 4337
intro 4338
mp 4223 4236 4339
intro 4340
dne 4341
subst 4214 5 430 4321 4342
mp 4334 4336 4343
mp 1797 4330 4344
mp 637 4270 4345
subst 4251 430 5 2084 4346
mp 4193 4246 4347
mp 4189 2084 4348
intro 4349
gen 4350
mp 437 4184 4351
intro 4352
dne 4353
mp 4149 2084 4354
intro 4355
gen 4356
mp 4127 4145 4357
intro 4358
dne 4359
mp 1821 2084 4360
intro 4361
= 1 1817
= 1211 0
subst 1480 5 0 2084 3065
spec 49 17 2084
subst 4364 0 5 4365 4366
refl 3921
law 4368
subst 4363 3921 0 4367 4369
spec 102 1 2084
subst 340 0 3921 4370 4371
mp 1821 2084 4372
intro 4373
mp 384 4362 4374
intro 4375
dne 4376
intro 4377
intro 4378
intro 4379
gen 4380
gen 4381
gen 4382
gen 4383
gen 4384
mp 1829 4098 4385
intro 4386
spec 432 1 2084
= 142 208
imp 4389 89
all 4390
spec 213 127 2084
mp 2370 4392 2084
= 163 17
* 163 208
= 4395 235
* 161 208
* 127 208
= 4397 4398
= 161 127
imp 4399 4400
* 1291 208
= 4402 236
= 1291 5
imp 4403 4404
all 4405
spec 244 163 2084
spec 4406 17 4407
spec 4401 1 4408
* 161 1
= 4410 430
* 161 488
= 4412 1
* 1676 5
* 488 142
* 4415 17
= 4416 1
* 1 488
= 1549 4418
spec 66 142 2084
spec 4419 17 4420
subst 4417 161 1812 4421 2084
* 5 3893
= 1 4416
* 3893 5
* 4185 17
= 4426 1
* 127 3279
* 142 1807
= 4429 1
* 1937 142
* 1812 1
* 17 1582
= 4432 4433
* 163 1
* 127 59
= 4435 4436
all 4437
spec 86 5 2084
spec 4438 127 4439
spec 4434 142 4440
* 163 142
= 4412 4418
* 1 142
= 1582 4444
spec 66 127 2084
spec 4445 5 4446
refl 4442
law 4448
subst 4443 163 1937 4447 4449
= 1 4412
* 142 70
= 4410 4452
* 1547 1
* 488 59
= 4454 4455
all 4456
spec 86 127 2084
spec 4457 5 4458
spec 4453 142 4459
subst 4451 4442 4428 4460 4449
subst 4430 4442 4431 4450 4461
subst 4430 4431 4423 4441 4462
* 127 1580
* 142 4252
= 4465 1582
spec 4419 5 4420
refl 4464
law 4468
subst 4466 1580 3279 4467 4469
* 4185 1
* 142 1549
= 4471 4472
spec 4457 142 4458
spec 4473 5 4474
subst 4427 4464 4428 4470 4475
subst 4427 4428 4423 4463 4476
= 4416 3833
spec 4419 127 4420
refl 4414
law 4480
subst 4478 1676 3893 4479 4481
subst 4417 4425 4423 4477 4482
subst 4424 4414 4423 4483 4481
subst 4413 4431 4423 4441 4450
subst 4413 4423 4414 4484 4485
subst 4413 4414 1812 4422 4486
subst 4411 142 208 2084 4487
mp 4396 4409 4488
mp 4394 2084 4489
intro 4490
gen 4491
mp 4391 4393 4492
intro 4493
dne 4494
mp 337 4388 4495
intro 4496
mp 434 2084 4497
intro 4498
gen 4499
mp 1774 2084 4500
intro 4501
dne 4502
intro 4503
intro 4504
gen 4505
gen 4506
gen 4507
mp 1785 4387 4508
intro 4509
* 1676 1
= 4511 161
imp 4512 89
all 4513
imp 4514 89
spec 4513 1 2084
= 4414 1
* 127 70
* 142 163
= 4519 1582
refl 4518
law 4521
subst 4520 70 5 2084 4522
* 1 1817
= 1 4519
= 4519 1
* 127 3833
* 142 1937
= 4528 1
* 1 618
* 5 1676
= 4531 59
spec 4445 17 4446
refl 4530
law 4534
subst 4532 618 1817 4533 4535
* 1211 17
* 3279 1
* 5 1582
= 4538 4539
spec 86 1 2084
spec 85 127 4541
spec 4540 17 4542
* 430 17
* 1580 127
= 4545 1211
spec 4445 1 4446
refl 4544
law 4548
subst 4546 430 1211 4547 4549
= 1 4545
* 142 59
= 4300 4552
spec 4457 1 4458
spec 4553 17 4554
subst 4551 4544 4527 4555 4549
subst 4529 4544 4537 4550 4556
subst 4529 4537 4530 4543 4557
subst 4529 4530 4524 4536 4558
subst 4520 70 3833 4039 4522
subst 4526 4527 4524 4559 4560
subst 4525 4518 4524 4561 4522
* 1817 1
= 4425 1
* 17 1211
= 4428 1
* 3833 127
* 1937 1
* 5 430
= 4568 4569
spec 85 17 4541
spec 4570 127 4571
* 70 127
= 4442 4444
refl 4573
law 4575
subst 4574 70 3833 4039 4576
= 1 4442
all 4553
spec 86 17 2084
spec 4579 1 4580
spec 4437 127 4581
subst 4578 4573 4565 4582 4576
subst 4566 4573 4567 4577 4583
subst 4566 4567 4524 4572 4584
* 17 430
= 4464 430
refl 4586
law 4588
subst 4587 430 1211 4547 4589
* 3893 1
* 127 1582
= 4591 4592
spec 4579 127 4580
spec 4593 1 4594
subst 4564 4586 4565 4590 4595
subst 4564 4565 4524 4585 4596
= 4414 64
refl 1771
law 4599
subst 4598 618 1817 4533 4600
subst 4517 4563 4524 4597 4601
subst 4517 4524 4518 4562 4602
subst 4517 4518 163 4523 4603
mp 1772 4516 4604
intro 4605
mp 4515 2084 4606
intro 4607
gen 4608
mp 339 2084 4609
intro 4610
dne 4611
intro 4612
gen 4613
gen 4614
gen 4615
mp 1779 4510 4616
intro 4617
= 25 17
imp 4619 89
all 4620
imp 4621 89
= 128 127
imp 4623 89
all 4624
imp 4625 89
imp 637 1499
all 4627
imp 4628 89
imp 269 4629
imp 4630 89
imp 4631 89
imp 294 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4626 4637
= 25 142
imp 4639 89
all 4640
imp 4641 89
imp 4642 1764
all 4643
spec 1767 5 2084
spec 4644 5 4645
spec 4638 1 4646
spec 107 5 2084
mp 4622 4647 4648
gen 4649
gen 4650
mp 1770 4618 4651
intro 4652
= 25 568
imp 4654 89
all 4655
imp 4656 89
imp 4657 1764
all 4658
all 4659
imp 1767 4660
all 4661
= 25 0
imp 4663 89
all 4664
imp 4665 89
imp 4666 1764
all 4667
all 4668
ind 1767
imp 273 1436
all 4671
imp 4672 89
imp 92 4673
imp 4674 89
imp 4675 89
imp 269 4676
imp 4677 89
spec 1762 1 2084
imp 273 273
imp 269 4680
all 4681
imp 4682 89
imp 2461 4683
imp 4684 89
imp 4685 89
imp 340 4686
imp 4687 89
spec 1434 5 2084
mp 4666 4689 2084
subst 1480 5 0 4690 3065
spec 1444 1 2084
subst 4688 0 5 4691 4692
mp 4678 4679 4693
intro 4694
intro 4695
gen 4696
gen 4697
mp 4669 4670 4698
imp 1460 342
= 1463 17
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 684 4705
imp 4706 89
imp 754 4707
imp 4708 89
imp 4700 4709
imp 4710 89
imp 4711 89
all 4712
spec 1497 1 2084
spec 1496 5 4714
imp 1755 89
all 4716
imp 4717 89
imp 1633 89
all 4719
= 25 488
imp 4721 89
all 4722
imp 4723 89
imp 4724 1764
= 25 769
imp 4726 89
all 4727
imp 4728 89
imp 4729 1764
all 4730
spec 4731 1 2084
spec 4725 17 4732
= 7 815
imp 4734 89
all 4735
imp 4736 89
spec 247 1 2084
spec 246 127 4738
= 128 815
imp 4740 89
all 4741
imp 4742 89
imp 889 201
imp 1735 4744
= 919 17
imp 4746 89
all 4747
imp 4748 89
= 919 5
imp 4750 89
all 4751
imp 4752 89
imp 123 4753
imp 4749 4754
all 4755
spec 140 208 2084
spec 4756 17 4757
spec 4745 568 4758
mp 4708 2084 2084
intro 4760
intro 4761
mp 4710 2084 4762
intro 4763
dne 4764
= 0 17
imp 4766 89
= 2 127
imp 4768 89
all 4769
imp 4770 89
spec 2801 17 2802
spec 112 17 2084
mp 4771 4772 4773
subst 206 0 17 2084 2807
mp 1460 2084 4775
intro 4776
mp 4767 4774 4777
mp 754 4765 4778
mp 684 2084 2084
intro 4780
intro 4781
mp 4706 4779 4782
intro 4783
dne 4784
mp 684 4759 4785
mp 4743 4786 2084
mp 4737 4739 4787
mp 633 4733 4788
imp 1797 1617
all 4790
imp 4791 89
imp 294 4792
imp 4793 89
imp 4794 89
imp 637 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
spec 4798 1 2084
= 17 127
imp 4305 4802
+ 1549 127
= 4804 142
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 1675 4809
imp 4810 89
imp 2608 4811
imp 4812 89
imp 4803 4813
imp 4814 89
imp 1797 269
imp 294 4816
all 4817
imp 4818 89
imp 637 4819
imp 4820 89
imp 4821 89
imp 273 4822
imp 4823 89
imp 4824 4797
imp 4815 4825
imp 4309 2086
+ 2563 17
= 4828 488
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 937 4833
imp 4834 89
imp 2667 4835
imp 4836 89
imp 4827 4837
imp 4838 89
imp 2093 269
imp 273 4840
all 4841
imp 4842 89
imp 1797 4843
imp 4844 89
imp 4845 89
imp 269 4846
imp 4847 89
imp 2093 4816
all 4849
imp 4850 89
imp 637 4851
imp 4852 89
imp 4853 89
imp 1797 4854
imp 4855 89
imp 4848 4856
imp 4839 4857
all 4858
= 769 0
imp 4860 1730
= 389 776
imp 4862 89
all 4863
imp 4864 89
+ 3327 17
= 4866 127
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
imp 1164 4871
imp 4872 89
imp 4865 4873
imp 4874 89
imp 4861 4875
imp 4876 89
imp 2273 269
imp 273 4878
all 4879
imp 4880 89
imp 2093 4881
imp 4882 89
imp 4883 89
imp 269 4884
imp 4885 89
imp 2273 1508
all 4887
imp 4888 89
imp 273 4889
imp 4890 89
imp 4891 89
imp 2093 4892
imp 4893 89
imp 4886 4894
imp 4877 4895
all 4896
all 4897
spec 1760 127 2084
spec 4898 17 4899
spec 4859 5 4900
spec 4826 1 4901
mp 1747 4902 2084
mp 1633 4903 2084
mp 1755 4801 4904
intro 4905
mp 4800 2084 4906
intro 4907
gen 4908
mp 4720 4789 4909
intro 4910
dne 4911
mp 4718 2084 4912
intro 4913
gen 4914
mp 4713 4715 4915
intro 4916
dne 4917
mp 1764 2084 4918
intro 4919
subst 4688 0 5 4365 4692
mp 4678 4679 4921
intro 4922
mp 1764 2084 4923
intro 4924
mp 384 4920 4925
intro 4926
dne 4927
intro 4928
gen 4929
gen 4930
intro 4931
gen 4932
mp 4662 4699 4933
mp 1768 4653 4934
intro 4935
imp 637 4816
all 4937
imp 4938 89
imp 637 4939
imp 4940 89
imp 4941 89
imp 294 4942
imp 4943 89
imp 4944 4797
imp 1797 1499
all 4946
imp 4947 89
imp 269 4948
imp 4949 89
imp 4950 89
imp 637 4951
imp 4952 89
imp 273 4816
all 4954
imp 4955 89
imp 637 4956
imp 4957 89
imp 4958 89
imp 269 4959
imp 4960 89
imp 4953 4961
all 4962
spec 1519 17 2084
spec 4963 127 4964
spec 4945 1 4965
+ 142 1549
= 1558 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
+ 142 4261
+ 488 2563
= 4975 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4824 4944
imp 4983 4984
* 776 5
+ 488 4986
+ 127 3327
= 4987 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 637 4840
all 4996
imp 4997 89
imp 1797 4998
imp 4999 89
imp 5000 89
imp 294 5001
imp 5002 89
imp 5003 4848
imp 4995 5004
all 5005
* 944 5
+ 142 5007
* 944 1
+ 127 5009
= 5008 5010
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 294 4878
all 5018
imp 5019 89
imp 2093 5020
imp 5021 89
imp 5022 89
imp 273 5023
imp 5024 89
imp 5025 4886
imp 5017 5026
all 5027
all 5028
spec 1638 127 2084
spec 5029 5 5030
spec 5006 17 5031
spec 4985 1 5032
imp 4305 1461
+ 1549 5
= 5035 142
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 1685 5040
imp 5041 89
imp 2608 5042
imp 5043 89
imp 5034 5044
imp 5045 89
+ 17 4261
= 5047 4976
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5046 5054
imp 383 3795
= 1482 488
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
imp 252 5061
imp 5062 89
imp 533 5063
imp 5064 89
imp 5056 5065
imp 5066 89
+ 769 430
= 1535 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5067 5075
all 5076
spec 1727 17 2084
spec 5077 127 5078
spec 5055 5 5079
mp 1747 5080 2084
mp 4974 5033 5081
mp 1633 5082 2084
mp 1625 4966 5083
intro 5084
intro 5085
gen 5086
gen 5087
gen 5088
gen 5089
mp 1761 4936 5090
intro 5091
imp 1460 206
+ 163 1
= 5094 142
imp 5095 89
imp 1644 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 754 5101
imp 5102 89
imp 5093 5103
imp 5104 89
imp 5105 89
all 5106
= 1446 488
imp 5108 89
imp 684 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 533 5114
imp 5115 89
imp 1662 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
spec 1670 17 2084
spec 5121 5 5122
+ 488 1582
= 1581 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
spec 5129 1 2084
+ 5 70
* 17 0
+ 127 5134
= 5133 5135
spec 1719 0 2084
= 1535 1
+ 163 17
= 5139 1
* 127 0
+ 142 5141
= 1 5142
= 5142 1
+ 127 0
add0 127
law 5146
= 5142 143
mul0 17
law 5149
refl 5135
law 5151
subst 5148 5134 0 5150 5152
subst 5144 5145 127 5147 5153
subst 5143 5135 127 5154 5152
= 5 127
imp 1460 5156
+ 430 17
= 5158 142
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 994 5163
imp 5164 89
imp 754 5165
imp 5166 89
imp 5157 5167
imp 5168 89
imp 1729 383
= 162 488
imp 5171 89
imp 1685 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 629 5177
imp 5178 89
imp 5170 5179
imp 5180 89
imp 1729 3795
+ 1582 5
= 5183 488
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 1644 5188
imp 5189 89
imp 629 5190
imp 5191 89
imp 5182 5192
imp 5193 89
imp 5194 5095
imp 5181 5195
imp 4305 383
= 7 769
imp 5198 89
all 5199
imp 5200 89
+ 4252 1
= 5202 769
imp 5203 89
imp 5201 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 2608 5209
imp 5210 89
imp 5197 5211
imp 5212 89
imp 4305 2108
= 5035 769
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 1685 5219
imp 5220 89
imp 2608 5221
imp 5222 89
imp 5214 5223
imp 5224 89
imp 5225 1687
imp 5213 5226
all 5227
= 1645 776
imp 5229 89
imp 1644 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 754 5235
imp 5236 89
imp 1640 5237
imp 5238 89
imp 1460 3293
= 1463 776
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 684 5245
imp 5246 89
imp 754 5247
imp 5248 89
imp 5240 5249
imp 5250 89
= 1446 769
imp 5251 5252
imp 5239 5253
all 5254
all 5255
spec 1715 127 2084
spec 5256 17 5257
spec 5228 1 5258
spec 5196 5 5259
mp 5105 5260 2084
mp 5169 5261 2084
subst 5140 127 5135 5155 5262
+ 3833 5
= 1 5139
= 5139 42
refl 1482
law 5267
subst 5266 70 3833 4039 5268
subst 5265 1482 5264 5269 5268
+ 5 3833
= 25 42
spec 15 5 2084
spec 5272 3833 5273
= 1535 25
refl 5133
law 5276
subst 5275 70 3833 4039 5277
subst 5138 5271 5264 5274 5278
subst 5138 5264 1482 5270 5279
subst 5138 1482 5135 5263 5280
mp 5136 5137 5281
intro 5282
mp 1721 5132 5283
intro 5284
mp 5131 2084 5285
intro 5286
gen 5287
mp 5107 5123 5288
intro 5289
dne 5290
intro 5291
gen 5292
gen 5293
gen 5294
mp 1728 5092 5295
intro 5296
imp 1729 1460
+ 1676 1
= 5299 488
imp 5300 89
imp 1685 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
imp 629 5306
imp 5307 89
imp 5298 5308
imp 5309 89
imp 5194 1649
imp 5310 5311
imp 629 5312
imp 5225 1690
imp 5213 5314
imp 2608 5315
all 5316
imp 5252 89
imp 684 5318
imp 5319 89
imp 5251 5320
imp 5239 5321
imp 754 5322
all 5323
all 5324
spec 1709 127 2084
spec 5325 17 5326
spec 5317 5 5327
spec 5313 1 5328
mp 754 5329 4778
mp 1656 5330 2084
mp 1474 5331 2084
mp 1447 2084 2084
intro 5333
intro 5334
mp 1449 5332 5335
intro 5336
dne 5337
mp 1447 2084 5338
intro 5339
= 706 1
mp 1462 2084 2084
intro 5342
intro 5343
mp 1473 2084 5344
intro 5345
dne 5346
mp 1460 5347 2084
spec 3 1 2084
= 706 13
= 618 1
* 0 5
spec 49 5 2084
= 618 3833
subst 5354 17 0 2084 3931
subst 5351 5352 0 5353 5355
refl 1446
law 5357
subst 5350 69 0 5356 5358
subst 5341 2 1 5349 5359
subst 5341 1 127 5348 5360
mp 1447 2084 5361
intro 5362
mp 1780 5340 5363
intro 5364
dne 5365
intro 5366
intro 5367
gen 5368
gen 5369
gen 5370
gen 5371
mp 1716 5297 5372
intro 5373
mp 1653 2084 2084
intro 5375
intro 5376
mp 1655 2084 5377
intro 5378
dne 5379
mp 754 5380 2084
= 706 142
imp 5382 89
imp 1735 5383
imp 5384 89
= 1736 488
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
imp 1735 5390
imp 5391 89
imp 1675 5387
imp 5393 89
+ 4415 1
= 5395 769
imp 5396 89
imp 5201 5397
imp 5398 89
imp 1730 89
imp 2968 5400
+ 1676 5
= 5402 488
imp 5403 89
imp 768 5404
imp 5405 89
= 919 769
imp 5407 89
all 5408
imp 5409 89
+ 4415 17
= 5411 769
imp 5412 89
imp 5410 5413
imp 5414 89
+ 1547 1
= 5416 769
imp 5417 89
imp 5201 5418
imp 5419 89
= 142 5
imp 5421 1693
imp 5422 89
imp 5420 5423
imp 5415 5424
= 816 776
imp 5426 89
all 5427
imp 5428 89
* 769 488
+ 5430 127
= 5431 776
imp 5432 89
imp 5429 5433
imp 5434 89
= 7 776
imp 5436 89
all 5437
imp 5438 89
+ 4261 1
= 5440 776
imp 5441 89
imp 5439 5442
imp 5443 89
= 488 5
imp 2968 89
imp 5445 5446
imp 5447 89
imp 5444 5448
imp 5435 5449
all 5450
= 919 944
imp 5452 89
all 5453
imp 5454 89
* 776 769
+ 5456 17
= 5457 944
imp 5458 89
imp 5455 5459
imp 5460 89
= 7 944
imp 5462 89
all 5463
imp 5464 89
+ 4986 1
= 5466 944
imp 5467 89
imp 5465 5468
imp 5469 89
= 769 5
imp 5471 1693
imp 5472 89
imp 5470 5473
imp 5461 5474
all 5475
all 5476
= 919 977
imp 5478 89
all 5479
imp 5480 89
* 944 127
+ 5482 17
= 5483 977
imp 5484 89
imp 5481 5485
imp 5486 89
= 7 977
imp 5488 89
all 5489
imp 5490 89
+ 5007 1
= 5492 977
imp 5493 89
imp 5491 5494
imp 5495 89
imp 5496 1695
imp 5487 5497
all 5498
all 5499
all 5500
= 1677 2128
imp 5502 89
imp 1675 5503
imp 5504 89
= 1686 2128
imp 5506 89
imp 1685 5507
imp 5508 89
imp 5509 1695
imp 5505 5510
all 5511
all 5512
all 5513
all 5514
spec 1702 488 2084
spec 5515 142 5516
spec 5501 127 5517
spec 5477 5 5518
spec 5451 1 5519
spec 5425 17 5520
mp 5406 5521 2084
mp 5394 5522 2084
mp 1730 2084 2084
intro 5524
intro 5525
mp 5401 5523 5526
intro 5527
dne 5528
subst 5399 5 17 5529 2084
intro 5530
mp 1675 2084 2084
mp 5386 5532 2084
intro 5533
mp 5394 5531 5534
mp 1681 2084 5535
intro 5536
gen 5537
mp 5388 2084 5538
intro 5539
dne 5540
intro 5541
mp 5389 2084 2084
intro 5543
intro 5544
mp 5391 2084 5545
intro 5546
dne 5547
mp 5389 5542 5548
intro 5549
mp 1735 2084 2084
intro 5551
intro 5552
mp 5391 2084 5553
intro 5554
dne 5555
mp 1735 5550 5556
intro 5557
imp 1729 2086
imp 629 5392
imp 5560 89
imp 5559 5561
mp 5560 2084 2084
intro 5563
intro 5564
mp 5562 2084 5565
intro 5566
dne 5567
mp 629 5568 2084
mp 5392 5558 5569
intro 5570
mp 1646 2084 2084
intro 5572
intro 5573
mp 1648 2084 5574
intro 5575
dne 5576
mp 1646 5571 5577
intro 5578
mp 1644 2084 2084
intro 5580
intro 5581
mp 1648 2084 5582
intro 5583
dne 5584
mp 1644 5579 5585
intro 5586
mp 1649 5587 2084
mp 5385 2084 5588
intro 5589
gen 5590
mp 1651 5381 5591
intro 5592
dne 5593
intro 5594
intro 5595
intro 5596
gen 5597
gen 5598
gen 5599
gen 5600
mp 1710 5374 5601
intro 5602
= 488 208
imp 5604 89
all 5605
spec 607 142 2084
= 389 568
imp 5608 89
all 5609
imp 5610 89
= 389 815
imp 5612 89
all 5613
imp 5614 89
= 816 5
imp 5616 89
all 5617
imp 5618 89
imp 5619 393
imp 5615 5620
imp 123 393
imp 533 5622
all 5623
spec 140 51 2084
spec 5624 183 5625
spec 5621 142 5626
imp 112 528
spec 190 0 2084
spec 5628 17 5629
mp 4771 5630 4773
mp 5611 5627 5631
intro 5532
intro 5633
mp 1680 2084 5634
intro 5635
dne 5636
mp 1675 5632 5637
mp 2608 5607 5638
= 142 17
imp 1691 89
imp 5640 5641
imp 5642 89
= 816 6
imp 5644 89
all 5645
imp 5646 89
* 208 142
+ 5648 127
= 5649 769
imp 5650 89
imp 5647 5651
imp 5652 89
* 208 17
+ 5654 5
= 5655 769
imp 5656 89
imp 188 5657
imp 5658 89
= 128 488
imp 5660 89
all 5661
imp 5662 89
+ 488 1
= 5664 127
imp 5665 89
all 5666
imp 5667 89
+ 769 1
= 5669 5
imp 5670 89
all 5671
imp 5672 89
= 8 769
imp 5674 89
all 5675
imp 5676 89
= 488 1
imp 5677 5678
imp 5673 5679
spec 229 142 2084
spec 5680 17 5681
= 919 183
imp 5683 89
all 5684
imp 5685 89
* 6 127
+ 5687 17
= 5688 776
+ 58 142
= 5690 776
imp 5691 633
imp 5689 5692
imp 5686 5693
= 816 568
imp 5695 89
all 5696
imp 5697 89
* 183 5
+ 5699 127
= 5700 944
* 183 1
+ 5702 488
= 5703 944
imp 5704 219
imp 5701 5705
imp 5698 5706
all 5707
= 2009 815
imp 5709 89
all 5710
imp 5711 89
+ 1981 142
= 5713 977
= 841 977
imp 5715 219
imp 5714 5716
imp 5712 5717
all 5718
all 5719
= 823 2128
= 826 2128
imp 5722 219
imp 5721 5723
imp 821 5724
all 5725
all 5726
all 5727
= 823 2200
= 826 2200
imp 5730 219
imp 5729 5731
imp 821 5732
all 5733
all 5734
all 5735
all 5736
spec 835 769 2084
spec 5737 1 5738
spec 5728 5 5739
spec 5720 127 5740
spec 5708 17 5741
spec 5694 142 5742
mp 188 5743 2084
mp 5656 5744 2084
mp 5650 5745 2084
mp 5668 5682 5746
= 2009 183
imp 5748 89
all 5749
imp 5750 89
* 6 488
+ 5752 142
= 5753 776
+ 58 17
= 5755 776
imp 5756 5677
imp 5754 5757
imp 5751 5758
= 2148 568
imp 5760 89
all 5761
imp 5762 89
+ 5699 488
= 5764 944
+ 5702 127
= 5766 944
imp 5767 219
imp 5765 5768
imp 5763 5769
all 5770
= 2220 815
imp 5772 89
all 5773
imp 5774 89
+ 1981 769
= 5776 977
imp 5777 5716
imp 5775 5778
all 5779
all 5780
spec 5728 127 5739
spec 5781 5 5782
spec 5771 142 5783
spec 5759 17 5784
mp 5647 5785 2084
mp 5650 5786 2084
mp 5656 5787 2084
mp 5663 5747 5788
mp 5640 2084 5789
+ 5648 5
= 5649 5791
+ 1 142
= 5793 42
imp 5794 5640
+ 1 488
= 5796 13
imp 5797 5445
all 5798
spec 46 127 2084
spec 5799 5 5800
spec 5795 5648 5801
= 5753 1
= 776 1
= 5688 5755
refl 142
law 5806
subst 2108 142 17 5789 5807
refl 5655
law 5809
subst 5805 17 142 5808 5810
= 1 5688
subst 5812 5655 769 2084 5810
subst 5804 5655 5791 5811 5813
subst 5803 769 5791 5814 2084
mp 5792 5802 5815
mp 1691 5790 5816
intro 5817
intro 5818
mp 5656 2084 2084
intro 5820
intro 5821
mp 5658 2084 5822
intro 5823
dne 5824
mp 5656 5819 5825
intro 5826
mp 188 2084 2084
intro 5828
intro 5829
mp 5658 2084 5830
intro 5831
dne 5832
mp 188 5827 5833
intro 5834
+ 1211 17
= 5836 776
imp 5837 89
imp 4753 5838
imp 5839 89
subst 5840 488 208 2084 2084
mp 5659 5835 5841
intro 5842
mp 5650 2084 2084
intro 5844
intro 5845
mp 5652 2084 5846
intro 5847
dne 5848
mp 5650 5843 5849
intro 5850
mp 5647 2084 2084
intro 5852
intro 5853
mp 5652 2084 5854
intro 5855
dne 5856
mp 5647 5851 5857
intro 5858
= 2009 5
imp 5860 89
all 5861
imp 5862 89
+ 4418 142
= 5864 776
imp 5865 89
imp 5863 5866
imp 5867 89
subst 5868 488 208 2084 2084
mp 5653 5859 5869
mp 5643 2084 5870
intro 5871
gen 5872
mp 5606 5639 5873
intro 5874
dne 5875
intro 5876
intro 5877
gen 5878
gen 5879
gen 5880
gen 5881
gen 5882
gen 5883
mp 1703 5603 5884
intro 5885
= 1446 142
imp 5887 89
imp 684 5888
imp 5889 89
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
all 5894
imp 5895 89
imp 393 5896
spec 1458 5 2084
spec 5897 1 5898
spec 2801 1 2802
spec 112 1 2084
mp 112 5900 5901
subst 206 0 1 2084 2807
mp 206 2084 5903
intro 5904
mp 2799 5902 5905
mp 393 5899 5906
imp 5107 89
imp 1729 206
imp 1690 89
all 5910
imp 5911 89
imp 629 5912
imp 5913 89
imp 5909 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
spec 5917 5 2084
imp 1649 5310
imp 1690 5213
all 5922
imp 5320 5239
all 5924
all 5925
spec 1660 127 2084
spec 5926 17 5927
spec 5923 5 5928
spec 5921 1 5929
mp 1450 5930 2084
mp 1656 5920 5931
intro 5932
mp 5919 2084 5933
intro 5934
gen 5935
mp 1452 2084 5936
intro 5937
dne 5938
mp 5908 2084 5939
intro 5940
gen 5941
mp 1455 5907 5942
intro 5943
dne 5944
mp 1669 2084 5945
intro 5946
= 0 0
imp 206 5948
* 5 0
+ 5950 1
= 5951 17
imp 5952 89
imp 252 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 393 5958
imp 5959 89
imp 5949 5960
imp 5961 89
spec 1667 0 2084
intro 2807
mp 5949 2084 5964
imp 393 2799
spec 204 0 2084
spec 5966 1 5967
mp 393 5968 2084
subst 342 1 0 2084 3076
mp 2798 5969 5970
intro 5971
dne 5972
intro 5973
mp 5959 5965 5974
intro 5975
mp 5962 5963 5976
intro 5977
mp 1669 2084 5978
intro 5979
mp 207 5947 5980
intro 5981
dne 5982
gen 5983
gen 5984
mp 1671 5886 5985
intro 5986
spec 5966 17 5967
= 389 183
imp 5989 89
all 5990
imp 5991 89
imp 201 393
imp 5992 5993
spec 5624 208 5625
spec 5994 17 5995
spec 5628 1 5629
mp 112 5997 5901
mp 528 5996 5998
mp 1449 2084 4782
intro 6000
dne 6001
mp 684 5999 6002
mp 754 5988 6003
refl 17
law 6005
subst 1461 17 0 2084 6006
mp 4766 6004 6007
intro 6008
dne 6009
intro 6010
mp 1640 2084 6011
spec 1650 1 2084
mp 1450 6013 2084
intro 6014
intro 6015
mp 1653 6012 6016
intro 6017
intro 6018
gen 6019
gen 6020
gen 6021
gen 6022
mp 1661 5987 6023
intro 6024
+ 127 69
+ 0 70
= 6026 6027
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
spec 1545 1 2084
spec 1544 5 6035
+ 142 69
= 6037 6027
imp 6038 89
all 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
+ 142 70
= 6026 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
+ 142 163
+ 488 430
= 6053 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
all 6059
imp 6060 89
+ 488 163
+ 17 430
= 6062 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
= 6053 6063
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6070 6077
imp 6061 6078
+ 488 1580
= 6080 1592
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
= 6080 1583
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 1590 6094
imp 6087 6095
all 6096
spec 1578 1 2084
spec 1577 5 6098
spec 6097 17 6099
spec 6079 0 6100
+ 127 70
= 6037 6102
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
= 1535 6054
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6070 6116
spec 1602 1 2084
spec 1601 17 6118
spec 6117 5 6119
+ 488 4261
+ 17 2563
= 6121 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 6070
imp 2253 6130
+ 127 4986
+ 17 3327
= 6132 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 1590
imp 2849 6141
all 6142
spec 1612 1 2084
spec 1611 127 6144
spec 6143 17 6145
spec 6131 5 6146
mp 1622 2084 2084
intro 6148
intro 6149
mp 1624 2084 6150
intro 6151
dne 6152
mp 294 2084 2084
intro 6154
intro 6155
mp 1621 6153 6156
intro 6157
dne 6158
mp 294 6147 6159
mp 1557 6160 2084
mp 6109 6120 6161
mp 6052 6101 6162
spec 1615 1 2084
spec 1614 17 6164
mp 273 2084 2084
intro 6166
intro 6167
mp 1624 2084 6168
intro 6169
dne 6170
mp 273 6165 6171
mp 6044 6163 6172
mp 6034 6036 6173
mp 269 2084 6174
mp 294 2084 6159
imp 1797 273
imp 637 6177
all 6178
imp 6179 89
imp 2253 6180
imp 6181 89
imp 6182 89
imp 4053 6183
mp 6182 2084 2084
intro 6185
intro 6186
mp 6184 2084 6187
intro 6188
dne 6189
mp 6179 2084 2084
intro 6191
intro 6192
mp 6181 6190 6193
intro 6194
dne 6195
spec 6178 1 6196
+ 488 69
= 6198 6027
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
spec 1544 127 6035
= 6198 6045
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
all 6211
imp 6212 89
+ 769 163
= 6214 6054
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
= 6214 6063
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6070 6228
imp 6221 6229
+ 776 1580
= 6231 1592
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
= 6231 1583
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
all 6243
imp 6244 89
imp 1590 6245
imp 6238 6246
all 6247
spec 1577 127 6098
spec 6248 17 6249
spec 6230 0 6250
+ 488 70
= 6037 6252
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
spec 6117 127 6119
= 4987 6133
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 6070
imp 2562 6268
= 430 776
imp 6270 89
all 6271
imp 6272 89
+ 127 5007
+ 17 5009
= 6274 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
imp 6282 1590
imp 6273 6283
all 6284
spec 1611 142 6144
spec 6285 17 6286
spec 6269 127 6287
mp 637 6288 2084
+ 142 2563
= 6121 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
all 6295
imp 6296 89
+ 769 4986
= 6298 6133
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
+ 17 4986
+ 769 3327
= 6306 6307
imp 6308 89
all 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6305 6314
+ 17 5007
= 6316 5010
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6282 6323
all 6324
spec 1602 142 2084
spec 6325 127 6326
spec 6315 17 6327
mp 6297 6328 2084
mp 4983 6289 6329
mp 6259 6260 6330
mp 6213 6251 6331
mp 273 6165 2084
mp 6044 6332 6333
mp 6205 6206 6334
mp 294 6197 6335
mp 637 6336 2084
intro 6337
intro 6338
gen 6339
mp 1627 6176 6340
intro 6341
mp 1630 6175 6342
intro 6343
intro 6344
intro 6345
gen 6346
gen 6347
gen 6348
gen 6349
mp 1639 6025 6350
intro 6351
+ 0 1582
= 1581 6353
imp 6354 89
all 6355
imp 6356 89
imp 6357 89
all 6358
imp 6359 89
+ 17 5141
= 6361 1536
imp 6362 89
all 6363
imp 6364 89
spec 6358 0 2084
+ 5 5134
= 6367 6027
spec 6363 1 2084
= 6361 1
= 163 1
+ 0 163
= 1 6372
= 6372 1
+ 0 3833
spec 3 3833 2084
= 6372 2
refl 6027
law 6378
subst 6377 70 3833 4039 6379
subst 6374 6375 3833 6376 6380
subst 6373 6027 3833 6381 6379
subst 6371 3833 6027 6382 4039
subst 4038 70 5 2084 4041
subst 1692 70 6027 6383 6384
+ 5 0
add0 5
law 6387
= 6361 25
refl 6367
law 6390
subst 6389 5134 0 5150 6391
subst 6370 6386 5 6388 6392
subst 6370 5 6027 6385 6393
mp 6368 6369 6394
intro 6395
mp 6365 6366 6396
intro 6397
mp 6360 2084 6398
intro 6399
gen 6400
mp 339 2084 6401
intro 6402
dne 6403
intro 6404
gen 6405
gen 6406
mp 1616 6352 6407
intro 6408
+ 127 2563
= 4975 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
+ 142 3327
= 4987 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
+ 769 5007
+ 488 5009
= 6426 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
* 776 618
+ 488 6435
= 6436 6418
imp 6437 89
all 6438
imp 6439 89
spec 6432 69 2084
* 769 69
+ 142 6442
* 769 70
+ 127 6444
= 6443 6445
spec 6438 70 2084
= 6436 1
* 4259 5
+ 142 6449
* 776 127
* 6451 17
+ 488 6452
= 6453 1
+ 488 4259
= 6455 1
= 4975 1
+ 127 4260
* 6451 5
+ 142 6459
= 6460 1
* 17 769
* 1 6462
+ 6463 127
* 776 163
+ 142 6465
= 1 6466
= 6466 1
+ 127 6463
= 143 5793
spec 15 127 2084
spec 6470 6463 6471
= 6466 143
= 6465 1
* 769 3833
* 776 1937
= 6476 1
* 1 4259
* 5 6451
= 6479 59
* 1 776
= 3327 6481
spec 66 769 2084
spec 6482 17 6483
refl 6478
law 6485
subst 6480 4259 6462 6484 6486
* 1 769
* 6488 17
* 1012 1
* 5 3327
= 6490 6491
spec 85 769 4541
spec 6492 17 6493
* 2563 17
* 4986 127
= 6496 1211
spec 6482 1 6483
refl 6495
law 6499
subst 6497 2563 6488 6498 6500
= 1 6496
* 4986 1
* 776 59
= 6503 6504
* 5007 1
* 944 59
= 6506 6507
all 6508
spec 86 769 2084
spec 6509 1 6510
spec 6505 17 6511
subst 6502 6495 6475 6512 6500
subst 6477 6495 6489 6501 6513
subst 6477 6489 6478 6494 6514
subst 6477 6478 6463 6487 6515
= 6465 3327
refl 6444
law 6518
subst 6517 70 3833 4039 6519
subst 6474 6475 6463 6516 6520
refl 6445
law 6522
subst 6473 6444 6463 6521 6523
subst 6468 6469 6464 6472 6524
subst 6467 6445 6464 6525 6523
= 6460 143
= 6459 1
* 6462 1
* 3685 5
= 6530 1
* 17 6488
* 127 1012
= 6533 1
* 3833 769
spec 4570 769 4571
* 70 769
* 163 776
= 6538 6481
refl 6537
law 6540
subst 6539 70 3833 4039 6541
= 1 6538
spec 4437 769 4581
subst 6543 6537 6532 6544 6541
subst 6534 6537 6535 6542 6545
subst 6534 6535 6463 6536 6546
* 17 2563
* 127 4986
= 6549 430
refl 6548
law 6551
subst 6550 2563 6488 6498 6552
* 3685 1
* 127 3327
= 6554 6555
spec 4579 769 4580
spec 6556 1 6557
subst 6531 6548 6532 6553 6558
subst 6531 6532 6463 6547 6559
= 6459 64
refl 4260
law 6562
subst 6561 4259 6462 6484 6563
subst 6528 6529 6463 6560 6564
refl 6458
law 6566
subst 6527 4260 6463 6565 6567
subst 6461 6469 6464 6472 6568
subst 6461 6464 6445 6526 6569
+ 142 64
= 4975 6571
= 1 6451
refl 4259
law 6574
subst 6573 4259 488 2084 6575
refl 1550
law 6577
subst 6572 488 4259 6576 6578
subst 6457 6458 6445 6570 6579
subst 6456 1550 6445 6580 2084
+ 488 3833
= 6453 6582
refl 6450
law 6584
subst 6583 4259 488 2084 6585
subst 6454 1548 6445 6581 6586
* 5 6462
+ 6588 142
= 1 6453
+ 142 6588
= 5664 5796
spec 15 142 2084
spec 6592 6588 6593
= 6453 5664
= 6452 1
* 6462 5
* 3685 17
= 6598 1
* 17 1091
* 17 776
* 127 6601
= 6602 1
* 3921 769
= 4563 4586
spec 4438 17 4439
spec 6605 769 6606
* 69 769
* 618 776
= 6609 6481
refl 6608
law 6611
subst 6610 69 3921 3924 6612
= 1 6609
= 1771 4518
spec 4579 5 4580
spec 6615 769 6616
subst 6614 6608 6600 6617 6612
subst 6603 6608 6604 6613 6618
subst 6603 6604 6588 6607 6619
* 17 4261
* 776 17
* 127 6622
= 6623 430
spec 6482 5 6483
refl 6621
law 6626
subst 6624 4261 1091 6625 6627
spec 6556 5 6557
subst 6599 6621 6600 6628 6629
subst 6599 6600 6588 6620 6630
= 6452 3833
refl 6449
law 6633
subst 6632 4259 6462 6484 6634
subst 6596 6597 6588 6631 6635
subst 6595 6449 6588 6636 6585
subst 6454 6591 6589 6594 6637
subst 6590 6450 6589 6638 6585
= 6436 5664
= 6435 1
* 769 3921
* 776 1817
= 6643 1
* 5 4259
* 17 6451
= 6646 70
refl 6645
law 6648
subst 6647 4259 6462 6484 6649
* 1091 17
* 6601 1
* 17 3327
= 6652 6653
spec 4438 769 4439
spec 6654 17 6655
* 4261 17
* 6622 127
= 6658 1211
refl 6657
law 6660
subst 6659 4261 1091 6625 6661
= 1 6658
* 6622 1
* 776 70
= 6664 6665
spec 6509 5 6510
spec 6666 17 6667
subst 6663 6657 6642 6668 6661
subst 6644 6657 6651 6662 6669
subst 6644 6651 6645 6656 6670
subst 6644 6645 6588 6650 6671
= 6435 3327
refl 6442
law 6674
subst 6673 69 3921 3924 6675
subst 6641 6642 6588 6672 6676
refl 6443
law 6678
subst 6640 6442 6588 6677 6679
subst 6448 6591 6589 6594 6680
subst 6448 6589 6450 6639 6681
subst 6448 6450 6445 6587 6682
mp 6446 6447 6683
intro 6684
mp 6440 6441 6685
intro 6686
mp 6434 2084 6687
intro 6688
gen 6689
mp 1553 2084 6690
intro 6691
dne 6692
mp 6425 2084 6693
intro 6694
gen 6695
mp 1556 2084 6696
intro 6697
dne 6698
mp 6417 2084 6699
intro 6700
gen 6701
mp 1606 2084 6702
intro 6703
dne 6704
intro 6705
intro 6706
gen 6707
gen 6708
gen 6709
gen 6710
mp 1613 6409 6711
intro 6712
spec 4981 1 2084
= 1583 1581
spec 4969 5 2084
+ 142 4252
= 1 6717
refl 1581
law 6719
subst 6718 1581 1583 2084 6720
mp 6715 6716 6721
intro 6722
mp 4971 6714 6723
intro 6724
mp 4983 2084 6725
intro 6726
gen 6727
mp 1586 2084 6728
intro 6729
dne 6730
mp 4974 2084 6731
intro 6732
gen 6733
mp 1589 2084 6734
intro 6735
dne 6736
intro 6737
gen 6738
gen 6739
gen 6740
mp 1603 6713 6741
intro 6742
= 6121 6410
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
= 6298 6418
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
+ 776 5007
= 6758 6427
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
* 977 5
+ 944 6766
* 977 1
+ 769 6768
= 6767 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
* 944 148
+ 776 6777
= 6778 6427
imp 6779 89
all 6780
imp 6781 89
spec 6774 150 2084
* 776 150
+ 769 6784
* 776 25
+ 142 6786
= 6785 6787
spec 6780 25 2084
= 6778 1
+ 769 6451
+ 6791 4986
* 944 142
+ 776 6793
* 944 17
+ 6794 6795
= 6796 1
+ 488 6622
+ 6798 4986
+ 769 5482
+ 6800 6795
= 6801 1
+ 4987 6622
+ 769 6795
+ 6804 5482
= 6805 1
+ 6418 6622
+ 488 5007
+ 6808 5482
= 6809 1
+ 6601 142
+ 6481 6811
* 944 150
+ 488 6813
= 1 6814
= 6814 1
+ 6481 6601
+ 142 6817
+ 1165 3730
+ 488 6819
= 6820 1
+ 142 6601
+ 6481 6822
+ 488 3730
+ 1165 6824
+ 1165 1
= 6825 6826
spec 6592 6601 6593
refl 6823
law 6829
subst 6827 6822 6811 6828 6830
+ 488 6826
+ 1165 5664
= 6832 6833
+ 769 8
+ 5 5669
= 6835 6836
all 6837
spec 34 142 2084
spec 6838 6481 6839
spec 6834 6601 6840
subst 6821 6823 6812 6831 6841
= 6814 5664
= 6813 1
* 776 42
+ 5 127
* 944 6846
= 6847 1
+ 3327 6622
+ 5007 5482
= 6850 1
+ 6481 6622
+ 1165 5482
= 6853 6826
* 1 944
= 5009 6855
spec 66 776 2084
spec 6856 17 6857
refl 6852
law 6859
subst 6854 6622 6601 6858 6860
+ 1 5482
= 6850 6862
spec 6856 1 6857
refl 6849
law 6865
subst 6863 3327 6481 6864 6866
subst 6851 6852 6817 6861 6867
* 944 8
+ 5007 5009
= 6869 6870
* 977 8
+ 6766 6768
= 6872 6873
all 6874
spec 74 776 2084
spec 6875 1 6876
spec 6871 17 6877
subst 6848 6849 6817 6868 6878
= 6813 5009
+ 1 127
= 128 6881
spec 15 17 2084
spec 6882 1 6883
refl 6786
law 6885
subst 6880 25 42 6884 6886
subst 6844 6845 6817 6879 6887
refl 6787
law 6889
subst 6843 6786 6817 6888 6890
subst 6816 6818 6812 6842 6891
subst 6815 6787 6812 6892 6890
+ 6481 142
+ 6894 6601
+ 1165 488
+ 6896 3730
= 6897 1
+ 6896 1
= 6899 6833
* 17 977
+ 6901 5
+ 6902 1
+ 6901 8
= 6903 6904
all 6905
spec 23 6481 2084
spec 6906 142 6907
spec 6900 6601 6908
subst 6898 6823 6812 6831 6909
+ 6894 6622
+ 6896 5482
= 6912 6899
refl 6911
law 6914
subst 6913 6622 6601 6858 6915
= 6809 6862
= 6808 1
+ 142 6481
spec 6592 6481 6593
= 6808 5664
refl 6418
law 6922
subst 6921 3327 6481 6864 6923
subst 6918 6919 6894 6920 6924
refl 6807
law 6926
subst 6917 6418 6894 6925 6927
subst 6810 6911 6895 6916 6928
subst 6810 6895 6812 6910 6929
subst 6810 6812 6787 6893 6930
= 6805 6862
refl 6803
law 6933
subst 6932 4987 6418 2084 6934
subst 6806 6807 6787 6931 6935
+ 6601 488
+ 1012 6937
= 1 6805
+ 1012 488
+ 6940 6601
* 17 944
+ 6942 769
+ 6943 3730
= 6944 1
+ 488 6601
+ 1012 6946
+ 769 3730
+ 6942 6948
+ 6942 1
= 6949 6950
+ 1 769
= 5669 6952
spec 15 488 2084
spec 6953 6601 6954
refl 6947
law 6956
subst 6951 6946 6937 6955 6957
+ 6943 1
+ 6942 5669
= 6959 6960
* 127 977
+ 6962 5
+ 6963 1
+ 6962 8
= 6964 6965
all 6966
spec 23 1012 2084
spec 6967 488 6968
spec 6961 6601 6969
subst 6945 6947 6938 6958 6970
+ 6940 6622
+ 6943 5482
= 6973 6959
refl 6972
law 6975
subst 6974 6622 6601 6858 6976
= 6804 1
+ 488 1012
spec 6953 1012 6954
= 6804 5669
spec 6856 5 6857
refl 4987
law 6983
subst 6981 4986 1012 6982 6984
subst 6978 6979 6940 6980 6985
subst 6932 4987 6940 6986 6934
subst 6806 6972 6941 6977 6987
subst 6806 6941 6938 6971 6988
subst 6939 6803 6938 6989 6934
+ 6937 1012
+ 3730 769
+ 6992 6942
= 6993 1
+ 6601 6940
+ 3730 6950
+ 3730 1
+ 6942 6997
= 6996 6998
* 142 977
+ 7000 8
+ 7000 1
+ 5 7002
= 7001 7003
all 7004
spec 34 6601 2084
spec 7005 1012 7006
spec 6999 488 7007
+ 6601 6979
+ 769 6942
+ 3730 7010
= 7011 6997
refl 7009
law 7013
subst 7012 6979 6940 6980 7014
+ 6992 1
+ 3730 5669
= 7016 7017
+ 7000 5
+ 7019 1
= 7020 7001
all 7021
spec 23 6601 2084
spec 7022 488 7023
spec 7018 1012 7024
subst 6994 7009 6995 7015 7025
subst 6994 6995 6938 7008 7026
+ 6937 4986
+ 6992 6795
= 7029 7016
refl 7028
law 7031
subst 7030 4986 1012 6982 7032
+ 1 6795
= 6801 7034
= 6800 1
= 6800 5669
refl 6798
law 7038
subst 7037 6622 6601 6858 7039
subst 7036 6946 6937 6955 7040
refl 6799
law 7042
subst 7035 6798 6937 7041 7043
subst 6802 7028 6991 7033 7044
subst 6802 6991 6938 7027 7045
subst 6802 6938 6803 6990 7046
subst 6802 6803 6787 6936 7047
= 6796 7034
refl 6792
law 7050
subst 7049 6791 6798 2084 7051
subst 6797 6799 6787 7048 7052
+ 3685 769
+ 1012 7054
= 1 6796
+ 7054 1012
* 142 944
+ 7058 776
+ 7059 6942
= 7060 1
+ 1012 769
+ 3685 7062
+ 7058 6950
+ 7058 1
+ 6942 7065
= 7064 7066
* 488 977
+ 7068 8
+ 7068 1
+ 5 7070
= 7069 7071
all 7072
spec 34 3685 2084
spec 7073 1012 7074
spec 7067 769 7075
+ 769 1012
+ 3685 7077
+ 776 6942
+ 7058 7079
= 7080 7065
+ 776 1
+ 1 776
= 7082 7083
spec 15 769 2084
spec 7084 1012 7085
refl 7078
law 7087
subst 7081 7077 7062 7086 7088
+ 7059 1
+ 7058 7082
= 7090 7091
+ 7068 5
+ 7093 1
= 7094 7069
all 7095
spec 23 3685 2084
spec 7096 769 7097
spec 7092 1012 7098
subst 7061 7078 7063 7089 7099
subst 7061 7063 7055 7076 7100
+ 7054 4986
+ 7059 6795
= 7103 7090
refl 7102
law 7105
subst 7104 4986 1012 6982 7106
= 6794 1
+ 769 3685
spec 7084 3685 7085
= 6794 7082
spec 6856 127 6857
refl 6791
law 7113
subst 7111 6451 3685 7112 7114
subst 7108 7109 7054 7110 7115
subst 7049 6791 7054 7116 7051
subst 6797 7102 7057 7107 7117
subst 6797 7057 7055 7101 7118
subst 7056 6792 7055 7119 7051
+ 1012 3685
+ 769 7121
+ 6942 7058
+ 776 7123
= 7124 1
+ 1012 7109
+ 776 7058
+ 6942 7127
= 7128 6950
refl 7126
law 7130
subst 7129 7109 7054 7110 7131
+ 776 6950
+ 6942 7082
= 7133 7134
+ 944 8
+ 944 1
+ 5 7137
= 7136 7138
all 7139
spec 34 769 2084
spec 7140 1012 7141
spec 7135 3685 7142
subst 7125 7126 7055 7132 7143
= 6778 7082
= 6777 1
* 776 6846
+ 17 142
* 944 7148
= 7149 1
+ 4986 6451
+ 6795 6793
= 7152 1
+ 1012 6451
+ 6942 6793
= 7155 6950
refl 7154
law 7157
subst 7156 6451 3685 7112 7158
+ 1 6793
= 7152 7160
refl 7151
law 7162
subst 7161 4986 1012 6982 7163
subst 7153 7154 7121 7159 7164
* 944 25
+ 6795 5009
= 7166 7167
spec 6875 5 6876
spec 7168 127 7169
subst 7150 7151 7121 7165 7170
= 6777 5009
spec 6470 5 6471
refl 6784
law 7174
subst 7172 150 6846 7173 7175
subst 7146 7147 7121 7171 7176
refl 6785
law 7178
subst 7145 6784 7121 7177 7179
subst 6790 7122 7055 7144 7180
subst 6790 7055 6792 7120 7181
subst 6790 6792 6787 7053 7182
mp 6788 6789 7183
intro 7184
mp 6782 6783 7185
intro 7186
mp 6776 2084 7187
intro 7188
gen 7189
mp 6421 2084 7190
intro 7191
dne 7192
mp 6765 2084 7193
intro 7194
gen 7195
mp 6424 2084 7196
intro 7197
dne 7198
mp 6757 2084 7199
intro 7200
gen 7201
mp 1553 2084 7202
intro 7203
dne 7204
mp 6750 2084 7205
intro 7206
gen 7207
mp 1556 2084 7208
intro 7209
dne 7210
intro 7211
intro 7212
gen 7213
gen 7214
gen 7215
gen 7216
mp 1579 6743 7217
intro 7218
+ 127 161
= 1582 7220
imp 7221 89
all 7222
imp 7223 89
= 1582 161
imp 7225 89
all 7226
imp 7227 89
+ 142 5
= 1549 7229
imp 7230 89
all 7231
imp 7232 89
imp 7233 3276
imp 2876 7234
= 2563 18
imp 7236 89
all 7237
imp 7238 89
imp 7239 3307
imp 2567 7240
all 7241
spec 1533 127 2084
spec 7242 17 7243
spec 7235 163 7244
= 163 163
spec 7226 5 2084
refl 163
law 7248
mp 7246 7247 7249
intro 7250
mp 7228 7245 7251
= 430 1535
spec 7222 1 2084
= 1580 1
= 1 7220
refl 1535
law 7257
subst 7256 1535 1536 2084 7258
+ 0 1580
= 1 7260
= 7260 1
+ 0 1211
spec 3 1211 2084
= 7260 2
refl 1536
law 7266
subst 7265 430 1211 4547 7267
subst 7262 7263 1211 7264 7268
subst 7261 1536 1211 7269 7267
subst 7255 1211 1536 7270 4547
subst 7255 1536 1535 7259 7271
mp 7253 7254 7272
intro 7273
mp 7224 7252 7274
mp 1607 2084 7275
intro 7276
gen 7277
mp 1539 2084 7278
intro 7279
dne 7280
mp 434 2084 7281
intro 7282
gen 7283
mp 1542 2084 7284
intro 7285
dne 7286
intro 7287
gen 7288
gen 7289
mp 1546 7219 7290
intro 7291
+ 5 17
= 430 7293
imp 7294 89
all 7295
imp 7296 89
= 1582 18
imp 7298 89
all 7299
imp 7300 89
imp 7301 1954
imp 3843 7302
= 1549 18
imp 7304 89
all 7305
imp 7306 89
imp 7307 2876
imp 3852 7308
all 7309
spec 1528 17 2084
spec 7310 1 7311
spec 7303 5 7312
mp 438 7313 2084
spec 5272 1 5273
subst 1954 8 13 7315 2084
mp 7297 7314 7316
intro 7317
intro 7318
gen 7319
gen 7320
gen 7321
mp 1534 7292 7322
intro 7323
+ 127 17
= 1582 7325
imp 7326 89
all 7327
+ 142 127
+ 7329 1
= 7330 142
imp 7331 89
all 7332
imp 7333 89
spec 102 142 2084
subst 2567 0 17 6007 7335
intro 7336
= 128 0
imp 7338 89
all 7339
imp 7340 89
spec 1434 17 2084
+ 127 142
+ 7343 1
+ 0 142
= 7344 7345
imp 7346 89
all 7347
imp 7348 89
+ 7229 1
+ 0 5
= 7350 7351
imp 7352 89
all 7353
imp 7354 89
= 143 0
imp 7356 89
all 7357
imp 7358 89
imp 7355 7359
+ 736 1
= 7361 18
imp 7362 89
all 7363
imp 7364 89
= 5664 17
imp 7366 89
all 7367
imp 7368 89
imp 7365 7369
all 7370
spec 181 17 2084
spec 7371 0 7372
spec 7360 127 7373
= 7330 7345
imp 7375 89
all 7376
imp 7377 89
= 7344 7329
imp 7379 89
all 7380
imp 7381 89
+ 142 488
+ 7383 1
+ 488 142
= 7384 7385
imp 7386 89
all 7387
imp 7388 89
+ 7385 1
= 7390 5
imp 7391 89
all 7392
imp 7393 89
= 7384 5
imp 7395 89
all 7396
imp 7397 89
imp 7394 7398
imp 7389 7399
+ 0 127
+ 488 769
+ 7402 1
= 7403 17
imp 7404 89
all 7405
imp 7406 89
= 7403 5
imp 7408 89
all 7409
imp 7410 89
imp 123 7411
imp 7407 7412
all 7413
+ 17 127
spec 140 7415 2084
spec 7414 7325 7416
spec 7400 7401 7417
= 7415 7325
= 7343 1
imp 7420 7398
spec 125 7415 2084
spec 7421 7325 7422
= 1 7329
spec 6470 17 6471
refl 7325
law 7426
subst 7424 7325 7415 7425 7427
mp 7419 7423 7428
mp 7382 7418 7429
= 143 7345
imp 7431 89
all 7432
imp 7433 89
= 7390 488
imp 7435 89
all 7436
imp 7437 89
= 5664 5
imp 7439 89
all 7440
imp 7441 89
imp 7442 7394
imp 7438 7443
+ 769 488
+ 7445 1
= 7446 17
imp 7447 89
all 7448
imp 7449 89
= 7446 5
imp 7451 89
all 7452
imp 7453 89
imp 123 7454
imp 7450 7455
all 7456
spec 140 7325 2084
spec 7457 127 7458
spec 7444 7401 7459
mp 7334 7460 2084
= 127 7401
= 142 1
imp 7463 7442
spec 125 127 2084
spec 7464 7401 7465
= 1 7345
spec 3 127 2084
refl 7401
law 7469
subst 7467 7401 127 7468 7470
mp 7462 7466 7471
mp 7434 7461 7472
mp 7378 7430 7473
mp 7349 7374 7474
mp 7341 7342 7475
mp 1460 7337 7476
intro 7477
= 5416 142
imp 7479 89
all 7480
imp 7481 89
= 7330 1547
imp 7483 89
all 7484
imp 7485 89
= 7390 4259
imp 7487 89
all 7488
imp 7489 89
+ 4259 1
= 7491 5
imp 7492 89
all 7493
imp 7494 89
imp 7495 7394
imp 7490 7496
spec 7457 1582 7458
spec 7497 127 7498
= 7325 1582
= 7329 1
imp 7501 7394
spec 125 7325 2084
spec 7502 1582 7503
= 1 1547
refl 1582
law 7506
subst 7505 1582 7325 2084 7507
mp 7500 7504 7508
mp 7486 7499 7509
= 5202 142
imp 7511 89
all 7512
imp 7513 89
= 5416 4252
imp 7515 89
all 7516
imp 7517 89
* 769 127
= 7491 7519
imp 7520 89
all 7521
imp 7522 89
+ 7519 1
= 7524 5
imp 7525 89
all 7526
imp 7527 89
imp 7528 7495
imp 7523 7529
+ 6451 1
= 7531 17
imp 7532 89
all 7533
imp 7534 89
= 7531 5
imp 7536 89
all 7537
imp 7538 89
imp 123 7539
imp 7535 7540
all 7541
spec 140 1582 2084
spec 7542 1580 7543
spec 7530 127 7544
= 5664 488
imp 7546 89
all 7547
imp 7548 89
= 5669 769
imp 7550 89
all 7551
imp 7552 89
= 7491 4261
imp 7554 89
all 7555
imp 7556 89
imp 123 7557
imp 7553 7558
= 7082 776
imp 7560 89
all 7561
imp 7562 89
+ 6622 1
= 7564 4986
imp 7565 89
all 7566
imp 7567 89
imp 123 7568
imp 7563 7569
all 7570
= 7137 127
imp 7572 89
all 7573
imp 7574 89
+ 6795 1
= 7576 163
imp 7577 89
all 7578
imp 7579 89
imp 123 7580
imp 7575 7581
all 7582
all 7583
spec 172 142 2084
spec 7584 142 7585
spec 7571 1 7586
spec 7559 5 7587
spec 107 142 2084
mp 7549 7588 7589
imp 557 553
spec 221 5 2084
spec 7591 1 7592
mp 215 7593 2084
mp 219 7590 7594
mp 7518 7545 7595
= 1580 127
= 4252 1
imp 7598 7528
spec 125 1580 2084
spec 7599 127 7600
mp 7597 7601 2084
mp 7514 7596 7602
mp 7482 7510 7603
mp 7334 7478 7604
mp 2558 2084 7605
intro 7606
= 2563 142
imp 7608 89
all 7609
imp 7610 89
spec 7609 1 2084
= 4967 7329
+ 1 4261
= 7614 5793
= 4261 142
imp 7615 7616
+ 1 6622
= 7618 13
= 6622 5
imp 7619 7620
all 7621
spec 46 1549 2084
spec 7622 127 7623
spec 7617 142 7624
= 6121 1
+ 4252 1549
+ 7519 4261
= 7628 1
* 488 25
* 769 150
= 7631 1
= 7631 2563
refl 7630
law 7634
subst 7633 25 5 2084 7635
subst 7632 1547 7329 2084 7636
= 1 7631
* 769 128
+ 7519 2563
= 7639 7640
* 776 8
+ 4986 3327
= 7642 7643
all 7644
spec 74 488 2084
spec 7645 17 7646
spec 7641 1 7647
subst 7638 7630 7627 7648 7635
subst 7629 7630 7329 7637 7649
= 6121 7614
= 1 7519
refl 4252
law 7653
subst 7652 4252 142 2084 7654
refl 4967
law 7656
subst 7651 142 4252 7655 7657
subst 7626 7627 7329 7650 7658
mp 7613 7625 7659
mp 2555 7612 7660
intro 7661
mp 7611 2084 7662
intro 7663
gen 7664
mp 122 2084 7665
intro 7666
dne 7667
mp 2558 2084 7668
intro 7669
mp 215 7607 7670
intro 7671
dne 7672
mp 2558 2084 7673
intro 7674
gen 7675
mp 7328 2084 7676
intro 7677
dne 7678
mp 3843 2084 7679
intro 7680
gen 7681
mp 433 2084 7682
intro 7683
dne 7684
intro 7685
intro 7686
gen 7687
gen 7688
gen 7689
mp 1529 7324 7690
intro 7691
mp 1504 2084 2084
intro 7693
intro 7694
mp 1506 2084 7695
intro 7696
dne 7697
mp 269 2084 2084
intro 7699
intro 7700
mp 1503 7698 7701
intro 7702
dne 7703
mp 269 2084 7704
mp 1506 2084 6168
intro 7706
dne 7707
mp 273 2084 7708
imp 294 273
imp 637 7710
all 7711
imp 7712 89
imp 2038 7713
imp 7714 89
imp 7715 89
imp 4053 7716
mp 7715 2084 2084
intro 7718
intro 7719
mp 7717 2084 7720
intro 7721
dne 7722
mp 7712 2084 2084
intro 7724
intro 7725
mp 7714 7723 7726
intro 7727
dne 7728
spec 7711 1 7729
mp 294 7730 2084
mp 273 7731 2084
intro 7732
intro 7733
gen 7734
mp 1510 7709 7735
intro 7736
mp 1513 7705 7737
intro 7738
intro 7739
gen 7740
gen 7741
gen 7742
mp 1520 7692 7743
intro 7744
imp 1474 89
all 7746
imp 7747 89
imp 5194 89
all 7749
imp 7750 89
spec 7749 1 2084
imp 1649 5194
imp 1690 5225
all 7754
imp 5320 5251
all 7756
all 7757
spec 1478 127 2084
spec 7758 17 7759
spec 7755 5 7760
spec 7753 1 7761
mp 1450 7762 2084
mp 1474 7752 7763
intro 7764
mp 7751 2084 7765
intro 7766
gen 7767
mp 1452 2084 7768
intro 7769
dne 7770
mp 7748 2084 7771
intro 7772
gen 7773
mp 1455 5907 7774
intro 7775
dne 7776
mp 1496 2084 7777
intro 7778
= 5 5
imp 206 7780
+ 59 17
= 7782 17
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 201 7787
imp 7788 89
imp 393 7789
imp 7790 89
imp 7781 7791
imp 7792 89
spec 1494 5 2084
intro 3065
mp 7781 2084 7795
mp 7790 7796 5974
intro 7797
mp 7793 7794 7798
intro 7799
mp 1496 2084 7800
intro 7801
mp 207 7779 7802
intro 7803
dne 7804
gen 7805
gen 7806
mp 1498 7745 7807
intro 7808
mp 1462 2084 6011
mp 684 2084 6002
spec 1465 5 2084
mp 1449 2084 5335
intro 7813
dne 7814
mp 1447 7812 7815
intro 7816
mp 1467 7811 7817
intro 7818
intro 7819
mp 1471 7810 7820
intro 7821
intro 7822
gen 7823
gen 7824
gen 7825
gen 7826
mp 1479 7809 7827
intro 7828
spec 607 1 2084
mp 393 7830 2084
imp 5101 89
all 7832
imp 7833 89
imp 5114 89
all 7835
imp 7836 89
subst 1480 5 208 2084 3065
= 7 183
imp 7839 89
all 7840
imp 7841 89
+ 5702 5
= 7843 142
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7842 7848
imp 7849 89
imp 7850 89
all 7851
spec 585 1 2084
spec 584 17 7853
+ 1981 1
= 7855 488
imp 7856 89
imp 4737 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
= 7 817
imp 7866 89
all 7867
imp 7868 89
+ 822 1
= 7870 769
imp 7871 89
imp 7869 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
spec 7878 1 2084
imp 840 7845
imp 7882 89
spec 7860 5 2084
mp 840 2084 2084
mp 7844 7885 2084
intro 7886
mp 7883 7884 7887
intro 7888
mp 7862 7881 7889
intro 7890
mp 7880 2084 7891
intro 7892
gen 7893
mp 7846 2084 7894
intro 7895
dne 7896
intro 7897
mp 7847 2084 2084
intro 7899
intro 7900
mp 7849 2084 7901
intro 7902
dne 7903
mp 7847 7898 7904
intro 7905
mp 7842 2084 2084
intro 7907
intro 7908
mp 7849 2084 7909
intro 7910
dne 7911
mp 7842 7906 7912
intro 7913
mp 7850 7914 2084
mp 7865 2084 7915
intro 7916
gen 7917
mp 7852 7854 7918
intro 7919
dne 7920
subst 7837 208 5 7838 7921
mp 7834 2084 7922
intro 7923
gen 7924
mp 211 7831 7925
intro 7926
dne 7927
intro 7928
gen 7929
gen 7930
mp 1459 7829 7931
intro 7932
mp 102 2084 4371
spec 92 1 2084
mp 92 2084 7935
intro 2084
intro 7937
gen 7938
mp 1438 7936 7939
intro 7940
mp 1441 7934 7941
intro 7942
gen 7943
mp 1445 7933 7944
intro 7945
spec 228 0 2455
mp 1433 7947 2084
mp 112 7948 5901
intro 7949
gen 7950
mp 1435 7946 7951
intro 7952
spec 1423 1 2084
spec 1422 51 7954
mp 1428 7955 2084
mp 97 7956 4073
intro 7957
gen 7958
mp 1430 7953 7959
intro 7960
imp 207 136
imp 438 7962
spec 403 5 2084
spec 7963 1 7964
mp 340 7965 2084
mp 207 7966 2084
mp 123 2539 7967
spec 403 1 2084
spec 402 5 7969
mp 269 7970 2084
mp 384 7971 2084
mp 219 7968 7972
mp 119 2084 7973
intro 7974
subst 119 0 5 4365 2084
intro 7976
= 48 17
imp 7978 89
all 7979
imp 7980 89
spec 381 5 2084
subst 273 1 0 2084 2084
mp 7981 7982 7983
mp 383 7977 7984
subst 342 1 5 7985 3076
mp 119 2084 7986
intro 7987
mp 207 7975 7988
intro 7989
dne 7990
mp 119 2084 7991
intro 7992
subst 1692 0 1 5970 2084
intro 7994
spec 381 1 2084
subst 269 5 0 2084 2084
mp 380 7996 7997
mp 206 7995 7998
mp 119 2084 7999
intro 8000
mp 384 7993 8001
intro 8002
dne 8003
intro 8004
intro 8005
gen 8006
gen 8007
mp 1424 7961 8008
intro 8009
imp 1389 1106
all 8011
all 8012
imp 8013 1408
imp 8014 89
imp 8015 89
imp 468 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
spec 56 1 2084
s 3893
+ 8026 1
= 8027 1394
imp 8028 89
all 8029
imp 8030 89
+ 1399 3893
= 17 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
imp 8039 89
imp 8013 8040
imp 8041 89
imp 8042 89
imp 468 8043
imp 8044 89
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 1133 8051
spec 1084 1 2084
spec 1083 0 8053
spec 8052 51 8054
spec 523 1 2084
mp 523 8055 8056
subst 8024 55 1 8025 8057
gen 8058
mp 1420 8010 8059
intro 8060
imp 2865 89
all 8062
imp 937 2312
all 8064
all 8065
imp 8066 1031
imp 8067 89
imp 8068 89
imp 468 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
spec 1089 488 2084
spec 8080 1 8081
imp 2127 2216
all 8083
all 8084
= 2009 2150
imp 8086 89
all 8087
imp 8088 89
+ 2155 488
= 17 8090
imp 8091 89
all 8092
imp 8093 89
imp 8094 89
imp 8089 8095
imp 8096 89
imp 8097 89
imp 8085 8098
imp 8099 89
imp 8100 89
imp 468 8101
imp 8102 89
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
all 8107
imp 8108 89
s 7519
+ 8110 1
= 8111 2150
imp 8112 89
all 8113
imp 8114 89
+ 2155 7519
= 17 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8115 8121
imp 8122 89
imp 8123 89
imp 8085 8124
imp 8125 89
imp 8126 89
imp 468 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 2199 2312
all 8136
all 8137
* 776 142
s 8139
+ 8140 1
= 8141 2223
imp 8142 89
all 8143
imp 8144 89
+ 2228 8139
= 17 8146
imp 8147 89
all 8148
imp 8149 89
imp 8150 89
imp 8145 8151
imp 8152 89
imp 8153 89
imp 8138 8154
imp 8155 89
imp 8156 89
imp 468 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8138 2707
imp 8166 89
imp 8167 89
imp 468 8168
imp 8169 89
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 8176 7255
imp 8165 8177
imp 2295 2387
all 8179
all 8180
= 816 2318
imp 8182 89
all 8183
imp 8184 89
+ 2323 142
= 17 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8185 8191
imp 8192 89
imp 8193 89
imp 8181 8194
imp 8195 89
imp 8196 89
imp 468 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
= 919 2318
imp 8206 89
all 8207
imp 8208 89
+ 2323 127
= 17 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8209 8215
imp 8216 89
imp 8217 89
imp 8181 8218
imp 8219 89
imp 8220 89
imp 468 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
imp 8229 119
imp 8205 8230
all 8231
v n14
* 5 8233
s 8234
+ 8235 1
= 8236 494
imp 8237 89
all 8238
imp 8239 89
+ 499 8234
= 142 8241
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 8240 8246
imp 8247 89
imp 487 8248
imp 1164 8249
all 8250
all 8251
imp 8252 1235
imp 8253 89
imp 8254 89
imp 468 8255
imp 8256 89
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 8252 1199
imp 8264 89
imp 8265 89
imp 468 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 89
all 8272
imp 8273 89
imp 8274 119
imp 8263 8275
all 8276
all 8277
spec 1251 769 2084
spec 8278 142 8279
spec 8232 430 8280
spec 8178 17 8281
imp 768 2312
all 8283
all 8284
= 8141 1982
imp 8286 89
all 8287
imp 8288 89
+ 1987 8139
= 17 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
imp 8297 89
imp 8285 8298
imp 8299 89
imp 8300 89
imp 468 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
+ 2200 776
= 184 8310
imp 8311 89
all 8312
imp 8313 89
imp 8314 2312
all 8315
all 8316
s 6451
+ 8318 1
+ 977 488
s 8320
* 8321 5
s 8322
= 8319 8323
imp 8324 89
all 8325
imp 8326 89
* 1 8323
+ 8328 6451
= 17 8329
imp 8330 89
all 8331
imp 8332 89
imp 8333 89
imp 8327 8334
imp 8335 89
imp 8336 89
imp 8317 8337
imp 8338 89
imp 8339 89
imp 468 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 2750 8348
imp 937 2387
all 8350
all 8351
imp 8352 1031
imp 8353 89
imp 8354 89
imp 468 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
+ 2296 769
= 184 8364
imp 8365 89
all 8366
imp 8367 89
imp 8368 2387
all 8369
all 8370
s 5482
+ 8372 1
+ 2128 142
s 8374
* 8375 5
s 8376
= 8373 8377
imp 8378 89
all 8379
imp 8380 89
* 1 8377
+ 8382 5482
= 17 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8381 8388
imp 8389 89
imp 8390 89
imp 8371 8391
imp 8392 89
imp 8393 89
imp 468 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8363 8402
all 8403
= 2148 2223
imp 8405 89
all 8406
imp 8407 89
+ 2228 769
= 17 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8408 8414
imp 8415 89
imp 8416 89
imp 2219 8417
imp 8418 89
imp 8419 89
imp 468 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 2315 8218
imp 8429 89
imp 8430 89
imp 468 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 937 8249
all 8440
all 8441
imp 8442 1031
imp 8443 89
imp 8444 89
imp 468 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
+ 2371 769
= 184 8454
imp 8455 89
all 8456
imp 8457 89
imp 8458 8249
all 8459
all 8460
+ 2200 142
s 8462
* 8463 5
s 8464
= 1293 8465
imp 8466 89
all 8467
imp 8468 89
* 1 8465
+ 8470 1291
= 17 8471
imp 8472 89
all 8473
imp 8474 89
imp 8475 89
imp 8469 8476
imp 8477 89
imp 8478 89
imp 8461 8479
imp 8480 89
imp 8481 89
imp 468 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
imp 8453 8490
all 8491
all 8492
imp 8439 8493
v n15
* 5 8495
s 8496
+ 8497 1
= 8498 494
imp 8499 89
all 8500
imp 8501 89
+ 499 8496
= 142 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 8502 8508
imp 8509 89
imp 487 8510
imp 937 8511
all 8512
all 8513
imp 8514 1031
imp 8515 89
imp 8516 89
imp 468 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 1287 8511
all 8526
all 8527
imp 8528 1311
imp 8529 89
imp 8530 89
imp 468 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
all 8537
imp 8538 89
imp 8525 8539
all 8540
all 8541
imp 8363 8542
all 8543
spec 1328 769 2084
spec 8544 488 8545
spec 8494 127 8546
mp 8428 8547 2084
spec 8404 5 8548
spec 8349 1 8549
mp 2865 8550 2084
subst 8309 736 142 2084 8551
mp 8135 8282 8552
mp 8109 8553 2084
= 430 430
= 1582 1580
imp 8556 89
spec 8557 1 2084
mp 8555 8558 4320
intro 8559
subst 2876 430 17 8554 8560
mp 1607 2084 8561
intro 8562
gen 8563
mp 8063 8082 8564
intro 8565
dne 8566
mp 434 2084 8567
intro 8568
gen 8569
mp 146 2084 8570
intro 8571
dne 8572
intro 8573
intro 8574
intro 8575
gen 8576
gen 8577
gen 8578
gen 8579
gen 8580
mp 1385 8061 8581
intro 8582
imp 1047 1268
all 8584
all 8585
imp 8586 1149
imp 8587 89
imp 8588 89
imp 468 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 89
all 8595
imp 8596 89
+ 944 1043
= 184 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 1268
all 8603
all 8604
+ 769 815
s 8606
* 8607 5
s 8608
= 1293 8609
imp 8610 89
all 8611
imp 8612 89
* 1 8609
+ 8614 1291
= 17 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
imp 8613 8620
imp 8621 89
imp 8622 89
imp 8605 8623
imp 8624 89
imp 8625 89
imp 468 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8597 8634
all 8635
imp 1324 8636
all 8637
imp 472 1180
all 8639
all 8640
imp 8641 1122
imp 8642 89
imp 8643 89
imp 468 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
+ 776 0
= 184 8653
imp 8654 89
all 8655
imp 8656 89
imp 8657 1180
all 8658
all 8659
s 1676
+ 8661 1
+ 488 0
s 8663
* 8664 5
s 8665
= 8662 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 1676
= 17 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
imp 8679 89
imp 8660 8680
imp 8681 89
imp 8682 89
imp 468 8683
imp 8684 89
imp 8685 89
all 8686
imp 8687 89
imp 8688 89
all 8689
imp 8690 89
imp 8652 8691
all 8692
ind 1324
+ 944 0
= 184 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 1268
all 8700
all 8701
+ 769 0
s 8703
* 8704 5
s 8705
= 919 8706
imp 8707 89
all 8708
imp 8709 89
* 1 8706
+ 8711 127
= 17 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8710 8717
imp 8718 89
imp 8719 89
imp 8702 8720
imp 8721 89
imp 8722 89
imp 468 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
imp 8728 89
all 8729
imp 8730 89
imp 472 1268
all 8732
all 8733
imp 8734 1122
imp 8735 89
imp 8736 89
imp 468 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 313
spec 1135 127 2084
spec 8746 1 8747
mp 8652 8748 2084
subst 342 1 51 8749 3076
spec 53 5 2084
subst 2458 51 1 8750 8751
subst 3832 59 5 8752 3838
imp 768 1268
all 8754
all 8755
= 2009 1982
imp 8757 89
all 8758
imp 8759 89
+ 1987 488
= 17 8761
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 8760 8766
imp 8767 89
imp 8768 89
imp 8756 8769
imp 8770 89
imp 8771 89
imp 468 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
+ 17 0
= 1 5145
add0 17
law 8783
refl 8781
law 8785
subst 8782 8781 17 8784 8786
subst 8780 17 8781 8787 2084
subst 8731 5 59 8753 8788
intro 8789
gen 8790
mp 8693 8694 8791
imp 1164 2144
all 8793
all 8794
imp 8795 1199
imp 8796 89
imp 8797 89
imp 468 8798
imp 8799 89
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
all 8804
imp 8805 89
= 5 4418
imp 8807 89
imp 8806 8808
imp 8809 89
imp 8810 89
all 8811
imp 1905 2144
all 8813
all 8814
imp 8815 1925
imp 8816 89
imp 8817 89
imp 468 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 1333 2216
all 8827
all 8828
imp 8829 3537
imp 8830 89
imp 8831 89
imp 468 8832
imp 8833 89
imp 8834 89
all 8835
imp 8836 89
imp 8837 89
all 8838
imp 8839 89
= 5 6488
imp 8841 89
imp 8840 8842
imp 8843 89
imp 8844 89
all 8845
imp 8846 89
imp 8826 8847
imp 1047 2216
all 8849
all 8850
imp 8851 1149
imp 8852 89
imp 8853 89
imp 468 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
= 5 6481
imp 8863 89
imp 2750 8864
imp 8865 89
imp 8866 89
all 8867
imp 8868 89
imp 8862 8869
all 8870
spec 1221 142 2084
spec 8871 5 8872
spec 8848 1 8873
mp 8597 8874 2084
+ 977 1901
= 184 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 2144
all 8881
all 8882
* 769 142
s 8884
+ 8885 1
+ 776 817
s 8887
* 8888 5
s 8889
= 8886 8890
imp 8891 89
all 8892
imp 8893 89
* 1 8890
+ 8895 8884
= 17 8896
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
imp 8894 8901
imp 8902 89
imp 8903 89
imp 8883 8904
imp 8905 89
imp 8906 89
imp 468 8907
imp 8908 89
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
all 8913
imp 8914 89
+ 2128 2221
= 184 8916
imp 8917 89
all 8918
imp 8919 89
imp 8920 2216
all 8921
all 8922
s 8598
* 8924 5
s 8925
= 919 8926
imp 8927 89
all 8928
imp 8929 89
* 1 8926
+ 8931 127
= 17 8932
imp 8933 89
all 8934
imp 8935 89
imp 8936 89
imp 8930 8937
imp 8938 89
imp 8939 89
imp 8923 8940
imp 8941 89
imp 8942 89
imp 468 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
all 8949
imp 8950 89
* 430 488
* 1580 769
= 8953 1
* 127 4418
* 142 1091
= 8956 1582
subst 1480 5 4418 2084 3065
refl 8955
law 8959
subst 8957 4418 5 8958 8960
* 1 1051
= 1 8956
= 8956 1
* 1211 488
spec 4540 488 4542
= 8953 6488
refl 8952
law 8968
subst 8967 430 1211 4547 8969
= 1 8953
spec 4553 488 4554
subst 8971 8952 8955 8972 8969
subst 8964 8952 8965 8970 8973
subst 8964 8965 8962 8966 8974
subst 8963 8955 8962 8975 8960
subst 8954 8965 8962 8966 8970
subst 8954 8962 8955 8976 8977
subst 8954 8955 163 8961 8978
imp 768 2216
all 8980
all 8981
* 8139 977
s 8983
+ 8984 1
= 8985 1982
imp 8986 89
all 8987
imp 8988 89
+ 1987 8983
= 17 8990
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
imp 8989 8995
imp 8996 89
imp 8997 89
imp 8982 8998
imp 8999 89
imp 9000 89
imp 468 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
s 148
+ 142 183
+ 488 127
s 9012
= 9013 1
+ 51 7148
+ 488 568
= 1 9016
= 9016 1
+ 51 17
+ 142 9019
+ 51 127
+ 488 9021
= 9022 1
+ 51 148
+ 51 9012
= 9025 389
spec 6592 17 6593
refl 9024
law 9028
subst 9026 148 7148 9027 9029
+ 488 389
+ 51 5664
= 9031 9032
spec 6838 51 6839
spec 9033 17 9034
subst 9023 9024 9015 9030 9035
= 9016 5664
= 568 1
+ 17 51
spec 6882 51 6883
+ 127 51
= 1 9041
= 9041 1
s 8781
s 5145
= 9045 208
refl 9044
law 9047
subst 9046 8781 17 8784 9048
addS 17 0
law 9050
subst 9043 9044 183 9049 9051
refl 9039
law 9053
subst 9042 9039 183 9052 9054
subst 9038 9039 9019 9040 9055
refl 9011
law 9057
subst 9037 183 9019 9056 9058
subst 9018 9020 9015 9036 9059
subst 9017 9011 9015 9060 9058
+ 7148 51
+ 127 488
+ 9063 51
= 9064 1
+ 51 142
+ 17 9066
+ 127 389
+ 51 128
= 9068 9069
+ 142 8
+ 5 143
= 9071 9072
all 9073
spec 34 17 2084
spec 9074 51 9075
spec 9070 142 9076
+ 142 51
+ 17 9078
+ 488 51
+ 127 9080
= 9081 128
spec 6592 51 6593
refl 9079
law 9084
subst 9082 9078 9066 9083 9085
+ 9063 1
+ 127 5664
= 9087 9088
= 7350 9071
all 9090
spec 23 17 2084
spec 9091 142 9092
spec 9089 51 9093
subst 9065 9079 9067 9086 9094
subst 9065 9067 9015 9077 9095
s 7148
= 1 9064
+ 7148 0
s 9099
+ 9063 0
s 9101
= 9102 208
add0 7148
law 9104
refl 9100
law 9106
subst 9103 9099 7148 9105 9107
addS 7148 0
law 9109
subst 9065 9100 9097 9108 9110
refl 9062
law 9112
subst 9098 9062 9097 9111 9113
= 9013 208
refl 9010
law 9116
subst 9115 148 7148 9027 9117
subst 9014 9097 9062 9114 9118
subst 9014 9062 9015 9096 9119
subst 9014 9015 9011 9061 9120
+ 977 776
= 184 9122
imp 9123 89
all 9124
imp 9125 89
imp 9126 2144
all 9127
all 9128
+ 776 488
s 9130
* 9131 5
s 9132
= 8111 9133
imp 9134 89
all 9135
imp 9136 89
* 1 9133
+ 9138 7519
= 17 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9137 9144
imp 9145 89
imp 9146 89
imp 9129 9147
imp 9148 89
imp 9149 89
imp 468 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
all 9156
imp 9157 89
+ 2128 944
= 184 9159
imp 9160 89
all 9161
imp 9162 89
imp 9163 2216
all 9164
all 9165
s 1283
* 9167 5
s 9168
= 919 9169
imp 9170 89
all 9171
imp 9172 89
* 1 9169
+ 9174 127
= 17 9175
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
imp 9173 9180
imp 9181 89
imp 9182 89
imp 9166 9183
imp 9184 89
imp 9185 89
imp 468 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9191 89
all 9192
imp 9193 89
s 9159
= 184 9195
imp 9196 89
all 9197
imp 9198 89
imp 9199 2216
all 9200
all 9201
s 6962
+ 9203 1
s 9167
* 9205 5
s 9206
= 9204 9207
imp 9208 89
all 9209
imp 9210 89
* 1 9207
+ 9212 6962
= 17 9213
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
imp 9211 9218
imp 9219 89
imp 9220 89
imp 9202 9221
imp 9222 89
imp 9223 89
imp 468 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9194 9232
imp 1047 2312
all 9234
all 9235
* 127 2128
s 9237
+ 9238 1
= 9239 1056
imp 9240 89
all 9241
imp 9242 89
+ 1061 9237
= 17 9244
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9243 9249
imp 9250 89
imp 9251 89
imp 9236 9252
imp 9253 89
imp 9254 89
imp 468 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 8077 9263
all 9264
spec 1084 488 2084
spec 9265 148 9266
spec 9233 430 9267
= 8319 9169
imp 9269 89
all 9270
imp 9271 89
+ 9174 6451
= 17 9273
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 9272 9278
imp 9279 89
imp 9280 89
imp 9166 9281
imp 9282 89
imp 9283 89
imp 468 9284
imp 9285 89
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
imp 8840 9292
spec 9293 1 2084
mp 8806 9294 2084
mp 9158 9268 9295
subst 9009 9010 9011 9121 9296
subst 8951 8952 163 8979 9297
intro 9298
mp 8807 2084 2084
intro 9300
intro 9301
mp 8809 2084 9302
intro 9303
dne 9304
mp 8807 9299 9305
intro 9306
mp 8806 2084 2084
intro 9308
intro 9309
mp 8809 2084 9310
intro 9311
dne 9312
mp 8806 9307 9313
intro 9314
mp 8810 9315 2084
mp 8915 2084 9316
intro 9317
gen 9318
mp 8812 8875 9319
intro 9320
dne 9321
intro 9322
gen 9323
intro 9324
gen 9325
mp 8638 8792 9326
intro 9327
gen 9328
gen 9329
gen 9330
mp 1329 8583 9331
intro 9332
imp 1936 119
imp 3382 9334
all 9335
all 9336
imp 1250 9337
all 9338
= 816 455
imp 9340 89
all 9341
imp 9342 89
+ 460 142
= 17 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9343 9349
imp 9350 89
imp 9351 89
imp 3241 9352
imp 9353 89
imp 9354 89
imp 468 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 3252 119
imp 9363 9364
all 9365
all 9366
ind 1250
imp 8652 313
spec 1135 17 2084
spec 9369 1 9370
mp 3252 9371 2084
subst 342 1 51 9372 3076
spec 9369 5 9370
mp 9363 9374 2084
subst 1692 51 1 9373 9375
intro 9376
intro 9377
gen 9378
gen 9379
mp 9367 9368 9380
= 17 4444
imp 9382 89
imp 3548 9383
imp 9384 89
imp 9385 89
all 9386
imp 2660 8808
imp 9388 89
imp 9389 89
all 9390
imp 9391 89
imp 3417 9392
imp 3729 1149
imp 9394 89
imp 9395 89
imp 468 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 3675 8842
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9404 9409
all 9410
spec 1221 127 2084
spec 9411 17 9412
spec 9393 5 9413
mp 3382 9414 2084
= 17 4418
imp 9416 89
imp 2660 9417
imp 9418 89
imp 9419 89
all 9420
imp 2718 8842
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 3479 9426
spec 8871 127 8872
spec 9427 5 9428
mp 3635 9429 2084
= 127 17
= 6462 1
mp 9416 2084 2084
intro 9433
intro 9434
mp 9418 2084 9435
intro 9436
dne 9437
subst 1461 17 4418 9438 6006
= 6462 6488
= 2009 2223
imp 9441 89
all 9442
imp 9443 89
+ 2228 488
= 17 9445
imp 9446 89
all 9447
imp 9448 89
imp 9449 89
imp 9444 9450
imp 9451 89
imp 9452 89
imp 2219 9453
imp 9454 89
imp 9455 89
imp 468 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
imp 2718 1692
imp 9464 9465
imp 2315 8194
imp 9467 89
imp 9468 89
imp 468 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
imp 9474 89
all 9475
imp 9476 89
imp 8439 119
imp 9477 9478
all 9479
spec 9480 5 2084
spec 9466 1 9481
= 127 489
imp 9483 89
imp 3444 9484
mp 3444 2084 2084
intro 9486
intro 9487
mp 9485 2084 9488
intro 9489
dne 9490
mp 3444 9482 9491
mp 2660 2084 2084
intro 9493
intro 9494
mp 9418 2084 9495
intro 9496
dne 9497
mp 2660 9492 9498
refl 489
law 9500
subst 9440 5 1 9499 9501
subst 9432 4418 17 9439 9502
mp 9483 2084 2084
intro 9504
intro 9505
mp 9485 2084 9506
intro 9507
dne 9508
subst 7463 489 17 9503 9509
mp 9431 2084 9510
intro 9511
gen 9512
mp 9421 9430 9513
intro 9514
dne 9515
mp 37 2084 9516
intro 9517
gen 9518
mp 9387 9415 9519
intro 9520
dne 9521
intro 9522
intro 9523
gen 9524
gen 9525
intro 9526
gen 9527
mp 9339 9381 9528
gen 9529
mp 1252 9333 9530
intro 9531
imp 9387 89
= 127 4418
imp 9534 89
imp 2660 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
* 817 17
s 9541
= 7 9542
imp 9543 89
all 9544
imp 9545 89
* 1 9542
+ 9547 5
= 127 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 9546 9553
imp 9554 89
imp 9555 89
all 9556
= 488 480
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
imp 478 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
all 9567
spec 605 5 2084
spec 9568 1 9569
spec 603 127 9570
= 142 6488
imp 9572 89
imp 2718 9573
imp 9574 89
imp 9575 89
all 9576
imp 9577 89
spec 9576 1 2084
= 142 461
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 459 9584
imp 9585 89
= 769 480
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 478 9591
imp 9592 89
= 769 1260
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 1259 9598
imp 9599 89
imp 9593 9600
imp 1333 9601
all 9602
all 9603
= 184 1338
imp 9605 89
all 9606
imp 9607 89
+ 1343 17
= 142 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9608 9614
imp 9615 89
imp 9616 89
imp 9604 9617
imp 9618 89
imp 9619 89
imp 9586 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
spec 2658 17 2084
* 51 17
s 9627
= 261 9628
imp 9629 89
all 9630
imp 9631 89
* 1 9628
+ 9633 51
= 127 9634
imp 9635 89
all 9636
imp 9637 89
imp 9638 89
imp 9632 9639
imp 9640 89
* 492 142
s 9642
= 1167 9643
imp 9644 89
all 9645
imp 9646 89
* 1 9643
+ 9648 1165
= 488 9649
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
imp 9647 9654
imp 9655 89
imp 1001 9656
imp 1164 9657
all 9658
all 9659
imp 9660 9556
imp 9661 89
imp 9662 89
imp 9641 9663
imp 9664 89
spec 9623 5 2084
mp 9641 2084 2084
= 919 2221
imp 9668 89
all 9669
imp 9670 89
= 7 649
imp 9672 89
all 9673
imp 9674 89
* 1 649
+ 9676 5
= 769 9677
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 9675 9682
imp 9683 89
* 3101 488
s 9685
= 1255 9686
imp 9687 89
all 9688
imp 9689 89
* 1 9686
+ 9691 1253
= 769 9692
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 9690 9697
imp 9698 89
imp 9684 9699
imp 9671 9700
* 492 769
s 9702
= 2131 9703
imp 9704 89
all 9705
imp 9706 89
* 1 9703
+ 9708 2129
= 776 9709
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 9707 9714
imp 9715 89
imp 785 9716
imp 3448 9717
all 9718
spec 9719 5 2084
spec 9701 1 9720
= 7082 1901
imp 9722 89
all 9723
imp 9724 89
= 7137 5
imp 9726 89
all 9727
imp 9728 89
imp 9729 4753
imp 5455 9730
= 816 17
imp 9732 89
all 9733
imp 9734 89
imp 123 5619
imp 9735 9736
all 9737
spec 140 6 2084
spec 9738 769 9739
spec 9731 1043 9740
mp 1164 9741 2084
spec 117 769 2084
mp 9725 9742 9743
mp 1905 9721 9744
mp 1001 9745 2084
intro 9746
intro 9747
gen 9748
gen 9749
mp 9660 2084 9750
mp 9555 9751 2084
intro 9752
mp 9662 9667 9753
intro 9754
mp 9665 9666 9755
intro 9756
mp 9625 9626 9757
intro 9758
mp 2660 2084 9759
* 1909 17
s 9761
= 1093 9762
imp 9763 89
all 9764
imp 9765 89
* 1 9762
+ 9767 1091
= 127 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9766 9773
imp 9774 89
= 816 9762
imp 9776 89
all 9777
imp 9778 89
+ 9767 142
= 127 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9779 9785
imp 9786 89
* 3390 127
s 9788
= 2009 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 488
= 142 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
= 7 9789
imp 9803 89
all 9804
imp 9805 89
+ 9794 5
= 142 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9806 9812
imp 9813 89
imp 9814 7463
imp 9802 9815
* 3452 142
s 9817
= 184 9818
imp 9819 89
all 9820
imp 9821 89
* 1 9818
+ 9823 17
= 488 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9822 9829
imp 9830 89
= 7 9818
imp 9832 89
all 9833
imp 9834 89
+ 9823 5
= 488 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9835 9841
imp 9842 89
imp 9843 119
imp 9831 9844
all 9845
= 184 649
imp 9847 89
all 9848
imp 9849 89
+ 9676 17
= 769 9851
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
imp 9850 9856
imp 9857 89
imp 9684 119
imp 9858 9859
all 9860
all 9861
= 776 723
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 721 9867
imp 9868 89
= 776 871
imp 9870 89
all 9871
imp 9872 89
imp 9873 89
imp 870 9874
imp 9875 89
imp 9876 119
imp 9869 9877
all 9878
all 9879
all 9880
spec 884 17 2084
spec 9881 5 9882
spec 9862 815 9883
spec 9846 127 9884
spec 9816 4418 9885
mp 9787 9886 2084
= 2009 817
imp 9888 89
all 9889
imp 9890 89
= 2148 1043
imp 9892 89
all 9893
imp 9894 89
* 1043 127
s 9896
= 7 9897
imp 9898 89
all 9899
imp 9900 89
* 1 9897
+ 9902 5
= 142 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9901 9908
imp 9909 89
= 1014 9789
imp 9911 89
all 9912
imp 9913 89
+ 9794 1012
= 142 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9914 9920
imp 9921 89
imp 9910 9922
imp 9895 9923
imp 1905 9657
all 9925
spec 9926 142 2084
spec 9924 1 9927
spec 107 815 2084
mp 9891 9928 9929
mp 9555 9930 2084
mp 9775 9887 9931
mp 9534 9760 9932
intro 9933
mp 9537 9579 9934
intro 9935
mp 9578 2084 9936
intro 9937
gen 9938
mp 9557 9571 9939
intro 9940
dne 9941
intro 9942
mp 1148 2084 2084
intro 9944
intro 9945
mp 1150 2084 9946
intro 9947
dne 9948
mp 1148 9943 9949
intro 9950
mp 1050 2084 2084
intro 9952
intro 9953
mp 1150 2084 9954
intro 9955
dne 9956
mp 1050 9951 9957
intro 9958
mp 1151 2084 2084
intro 9960
intro 9961
mp 1153 2084 9962
intro 9963
dne 9964
mp 1151 9959 9965
intro 9966
mp 468 2084 2084
intro 9968
intro 9969
mp 1153 2084 9970
intro 9971
dne 9972
mp 468 9967 9973
intro 9974
mp 1154 9975 2084
mp 9540 2084 9976
intro 9977
gen 9978
mp 1156 2084 9979
intro 9980
dne 9981
mp 9533 2084 9982
intro 9983
gen 9984
mp 1159 2084 9985
intro 9986
dne 9987
intro 9988
gen 9989
gen 9990
gen 9991
mp 1222 9532 9992
intro 9993
= 816 9628
imp 9995 89
all 9996
imp 9997 89
+ 9633 142
= 127 9999
imp 10000 89
all 10001
imp 10002 89
imp 10003 89
imp 9998 10004
imp 10005 89
= 7 9628
imp 10007 89
all 10008
imp 10009 89
+ 9633 5
= 127 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10010 10016
imp 10017 89
imp 10018 2968
imp 10006 10019
* 51 127
s 10021
= 184 10022
imp 10023 89
all 10024
imp 10025 89
* 1 10022
+ 10027 17
= 142 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10026 10033
imp 10034 89
= 7 10022
imp 10036 89
all 10037
imp 10038 89
+ 10027 5
= 142 10040
imp 10041 89
all 10042
imp 10043 89
imp 10044 89
imp 10039 10045
imp 10046 89
imp 10047 119
imp 10035 10048
all 10049
= 769 723
imp 10051 89
all 10052
imp 10053 89
imp 10054 89
imp 721 10055
imp 10056 89
= 769 871
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
imp 870 10062
imp 10063 89
imp 10064 119
imp 10057 10065
all 10066
all 10067
all 10068
spec 884 5 2084
spec 10069 1 10070
spec 882 0 10071
spec 10050 17 10072
spec 10020 51 10073
mp 1121 10074 2084
mp 468 10075 2084
intro 10076
mp 1121 2084 2084
intro 10078
intro 10079
mp 1123 2084 10080
intro 10081
dne 10082
mp 1121 10077 10083
intro 10084
mp 1109 2084 2084
intro 10086
intro 10087
mp 1123 2084 10088
intro 10089
dne 10090
mp 1109 10085 10091
intro 10092
mp 1124 2084 2084
intro 10094
intro 10095
mp 1126 2084 10096
intro 10097
dne 10098
mp 1124 10093 10099
intro 10100
mp 1126 2084 9970
intro 10102
dne 10103
mp 468 10101 10104
intro 10105
mp 1127 10106 2084
mp 324 2084 10107
intro 10108
gen 10109
mp 1129 2084 10110
intro 10111
dne 10112
mp 312 2084 10113
intro 10114
gen 10115
mp 1132 2084 10116
intro 10117
dne 10118
intro 10119
gen 10120
gen 10121
mp 1136 9994 10122
intro 10123
imp 1160 89
all 10125
imp 10126 89
imp 1088 10127
all 10128
imp 1133 89
all 10130
imp 10131 89
ind 1088
spec 10130 51 2084
mp 523 10134 8056
intro 10135
mp 10132 10133 10136
imp 1936 89
all 10138
imp 10139 89
spec 10138 3833 2084
s 4099
+ 10142 1
= 10143 1911
imp 10144 89
all 10145
imp 10146 89
+ 1916 4099
= 17 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10147 10153
imp 10154 89
imp 10155 89
imp 1908 10156
imp 10157 89
imp 10158 89
imp 468 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
imp 1210 10167
= 3687 1056
imp 10169 89
all 10170
imp 10171 89
+ 1061 3685
= 17 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10172 10178
imp 10179 89
imp 10180 89
imp 8586 10181
imp 10182 89
imp 10183 89
imp 468 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 1282 10192
all 10193
spec 1084 17 2084
spec 10194 5 10195
spec 10168 1 10196
mp 1042 10197 2084
mp 1081 10141 10198
intro 10199
mp 10140 2084 10200
intro 10201
gen 10202
mp 1087 2084 10203
intro 10204
dne 10205
intro 10206
gen 10207
mp 10129 10137 10208
gen 10209
mp 1090 10124 10210
intro 10211
s 4210
+ 10213 1
= 10214 3392
imp 10215 89
all 10216
imp 10217 89
+ 3397 4210
= 17 10219
imp 10220 89
all 10221
imp 10222 89
imp 10223 89
imp 10218 10224
imp 10225 89
imp 10226 89
imp 3389 10227
imp 10228 89
imp 10229 89
imp 468 10230
imp 10231 89
imp 10232 89
all 10233
imp 10234 89
imp 10235 89
all 10236
imp 10237 89
= 7 646
imp 10239 89
all 10240
imp 10241 89
* 1 646
+ 10243 5
= 769 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10242 10249
imp 10250 89
imp 10251 487
imp 3386 10252
all 10253
all 10254
imp 10255 89
imp 10226 10256
imp 10257 89
imp 10258 89
all 10259
imp 10260 89
imp 10261 89
all 10262
imp 785 487
imp 3448 10264
all 10265
all 10266
imp 10267 89
imp 3467 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
imp 10273 89
all 10274
imp 10275 89
= 977 946
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
imp 943 10281
imp 10282 89
imp 10283 487
imp 937 10284
all 10285
all 10286
imp 10287 89
imp 933 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
all 10294
imp 10295 89
all 10296
all 10297
spec 969 5 2084
spec 10298 1 10299
spec 967 568 10300
spec 10276 1812 10301
* 769 944
s 10303
+ 10304 1
= 10305 3454
imp 10306 89
all 10307
imp 10308 89
+ 3459 10303
= 17 10310
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 10309 10315
imp 10316 89
imp 10317 89
imp 3451 10318
imp 10319 89
imp 10320 89
imp 468 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
s 2128
= 184 10330
imp 10331 89
all 10332
imp 10333 89
imp 10334 2216
all 10335
all 10336
* 776 977
s 10338
+ 10339 1
s 2221
* 10341 5
s 10342
= 10340 10343
imp 10344 89
all 10345
imp 10346 89
* 1 10343
+ 10348 10338
= 17 10349
imp 10350 89
all 10351
imp 10352 89
imp 10353 89
imp 10347 10354
imp 10355 89
imp 10356 89
imp 10337 10357
imp 10358 89
imp 10359 89
imp 468 10360
imp 10361 89
imp 10362 89
all 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
= 127 461
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
imp 459 10373
imp 10374 89
= 488 2136
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
imp 2135 10380
imp 10381 89
imp 9564 10382
imp 3448 10383
all 10384
all 10385
= 127 10310
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 10309 10391
imp 10392 89
imp 10393 89
imp 10386 10394
imp 10395 89
imp 10396 89
imp 10375 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
spec 10366 5 2084
spec 10400 1 2084
= 261 10022
imp 10405 89
all 10406
imp 10407 89
+ 10027 51
= 142 10409
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
imp 10408 10414
imp 10415 89
= 389 1043
imp 10417 89
all 10418
imp 10419 89
= 389 1901
imp 10421 89
all 10422
imp 10423 89
* 51 142
s 10425
= 7 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 5
= 488 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
imp 10439 10018
imp 10424 10440
spec 10254 0 2084
spec 10441 51 10442
spec 528 488 2084
mp 10420 10443 10444
mp 10416 10445 2084
mp 468 2084 10446
= 5 776
imp 10448 89
* 492 488
s 10450
= 1255 10451
imp 10452 89
all 10453
imp 10454 89
* 1 10451
+ 10456 1253
= 769 10457
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
imp 10455 10462
imp 10463 89
+ 492 1
= 10465 2221
imp 10466 89
all 10467
imp 10468 89
+ 3101 1
= 10470 2316
imp 10471 89
all 10472
imp 10473 89
* 3101 769
s 10475
= 7 10476
imp 10477 89
all 10478
imp 10479 89
* 1 10476
+ 10481 5
= 776 10482
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
imp 10480 10487
imp 10488 89
* 3101 142
s 10490
= 7 10491
imp 10492 89
all 10493
imp 10494 89
* 1 10491
+ 10496 5
= 488 10497
imp 10498 89
all 10499
imp 10500 89
imp 10501 89
imp 10495 10502
imp 10503 89
imp 10489 10504
imp 10474 10505
imp 953 10251
imp 10334 10507
all 10508
spec 10509 6 2084
spec 10506 6855 10510
= 10470 6
imp 10512 89
all 10513
imp 10514 89
imp 4753 10515
spec 190 6 2084
spec 10516 776 10517
mp 1333 10518 2084
mp 10469 10511 10519
* 568 769
s 10521
= 7 10522
imp 10523 89
all 10524
imp 10525 89
* 1 10522
+ 10527 5
= 776 10528
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 10526 10533
imp 10534 89
= 2131 10476
imp 10536 89
all 10537
imp 10538 89
+ 10481 2129
= 776 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10539 10545
imp 10546 89
imp 10535 10547
imp 5481 10548
* 492 776
s 10550
= 2203 10551
imp 10552 89
all 10553
imp 10554 89
* 1 10551
+ 10556 2201
= 944 10557
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
imp 10555 10562
imp 10563 89
imp 953 10564
imp 2199 10565
all 10566
spec 10567 5 2084
spec 10549 1 10568
mp 1333 10569 2084
all 10509
s 2200
= 184 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 987
all 10577
all 10578
= 919 2316
imp 10580 89
all 10581
imp 10582 89
imp 878 10535
imp 10583 10584
imp 10579 10585
s 2296
= 184 10587
imp 10588 89
all 10589
imp 10590 89
* 183 977
s 10592
= 7 10593
imp 10594 89
all 10595
imp 10596 89
* 1 10593
+ 10598 5
= 2128 10599
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
imp 10597 10604
imp 10605 89
imp 10606 953
imp 10591 10607
all 10608
all 10609
imp 10251 953
imp 10334 10611
imp 10610 10612
all 10613
* 183 2128
s 10615
= 7 10616
imp 10617 89
all 10618
imp 10619 89
* 1 10616
+ 10621 5
= 2200 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10620 10627
imp 10628 89
imp 10629 986
imp 768 10630
all 10631
all 10632
imp 785 986
imp 994 10634
imp 10633 10635
all 10636
all 10637
* 183 2200
s 10639
= 7 10640
imp 10641 89
all 10642
imp 10643 89
* 1 10640
+ 10645 5
= 2296 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10644 10651
imp 10652 89
= 2128 778
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 775 10658
imp 10659 89
imp 10653 10660
imp 768 10661
all 10662
all 10663
= 944 897
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 895 10669
imp 10670 89
imp 10671 10606
imp 994 10672
imp 10664 10673
all 10674
all 10675
all 10676
* 183 2296
s 10678
= 7 10679
imp 10680 89
all 10681
imp 10682 89
* 1 10679
+ 10684 5
= 2371 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10683 10690
imp 10691 89
imp 10692 785
imp 768 10693
all 10694
all 10695
imp 1001 10629
imp 994 10697
imp 10696 10698
all 10699
all 10700
all 10701
all 10702
= 8233 979
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 976 10708
imp 10709 89
imp 10710 785
imp 768 10711
all 10712
all 10713
= 2296 778
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 775 10719
imp 10720 89
imp 1001 10721
imp 994 10722
imp 10714 10723
all 10724
all 10725
all 10726
all 10727
all 10728
spec 1010 488 2084
spec 10729 142 10730
spec 10703 127 10731
spec 10677 17 10732
spec 10638 1901 10733
spec 10614 5 10734
spec 10586 1 10735
mp 10571 10736 2084
mp 3386 10737 2084
mp 487 10738 2084
mp 10251 10570 10739
mp 10464 10520 10740
intro 10741
= 25 944
imp 10743 89
all 10744
imp 10745 89
imp 1693 4753
imp 136 10747
spec 225 5 2084
spec 10748 776 10749
= 919 6
imp 10751 89
all 10752
imp 10753 89
imp 10754 136
spec 247 5 2084
spec 10755 776 10756
mp 3386 10757 2084
mp 10746 10750 10758
mp 10449 10759 2084
mp 1333 10742 10760
mp 1267 2084 10761
intro 10762
* 17 2128
s 10764
+ 10765 1
s 6
* 10767 142
s 10768
= 10766 10769
imp 10770 89
all 10771
imp 10772 89
* 1 10769
+ 10774 10764
= 488 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10773 10780
imp 10781 89
subst 1480 5 776 2084 3065
s 2316
* 10784 142
s 10785
= 2131 10786
imp 10787 89
all 10788
imp 10789 89
* 1 10786
+ 10791 2129
= 488 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10790 10797
imp 10798 89
* 2221 127
s 10800
= 7 10801
imp 10802 89
all 10803
imp 10804 89
* 1 10801
+ 10806 5
= 142 10807
imp 10808 89
all 10809
imp 10810 89
imp 10811 89
imp 10805 10812
imp 10813 89
= 2220 10801
imp 10815 89
all 10816
imp 10817 89
+ 10806 776
= 142 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
imp 10818 10824
imp 10825 89
* 2316 142
s 10827
= 2612 10828
imp 10829 89
all 10830
imp 10831 89
* 1 10828
+ 10833 944
= 488 10834
imp 10835 89
all 10836
imp 10837 89
imp 10838 89
imp 10832 10839
imp 10840 89
= 7 10828
imp 10842 89
all 10843
imp 10844 89
+ 10833 5
= 488 10846
imp 10847 89
all 10848
imp 10849 89
imp 10850 89
imp 10845 10851
imp 10852 89
imp 10853 5804
imp 10841 10854
* 10330 488
s 10856
= 184 10857
imp 10858 89
all 10859
imp 10860 89
* 1 10857
+ 10862 17
= 769 10863
imp 10864 89
all 10865
imp 10866 89
imp 10867 89
imp 10861 10868
imp 10869 89
= 7 10857
imp 10871 89
all 10872
imp 10873 89
+ 10862 5
= 769 10875
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 10874 10880
imp 10881 89
imp 10882 119
imp 10870 10883
all 10884
= 184 10522
imp 10886 89
all 10887
imp 10888 89
+ 10527 17
= 776 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10889 10895
imp 10896 89
imp 10535 119
imp 10897 10898
all 10899
all 10900
= 944 723
imp 10902 89
all 10903
imp 10904 89
imp 10905 89
imp 721 10906
imp 10907 89
= 944 871
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 870 10913
imp 10914 89
imp 10915 119
imp 10908 10916
all 10917
all 10918
all 10919
spec 884 127 2084
spec 10920 17 10921
spec 10901 776 10922
spec 10885 769 10923
spec 10855 1 10924
* 2221 488
s 10926
= 2220 10927
imp 10928 89
all 10929
imp 10930 89
* 1 10927
+ 10932 776
= 769 10933
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
imp 10931 10938
imp 10939 89
= 2612 2221
imp 10941 89
all 10942
imp 10943 89
+ 2316 1
= 10945 2316
imp 10946 89
all 10947
imp 10948 89
* 2316 769
s 10950
= 7 10951
imp 10952 89
all 10953
imp 10954 89
* 1 10951
+ 10956 5
= 776 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10955 10962
imp 10963 89
imp 10964 10853
imp 10949 10965
spec 10509 776 2084
spec 10966 769 10967
spec 107 1901 2084
mp 10944 10968 10969
mp 10940 10970 2084
mp 10826 10925 10971
= 184 686
imp 10973 89
all 10974
imp 10975 89
* 1 686
+ 10977 17
= 488 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
subst 10985 5 776 2084 2084
mp 10814 10972 10986
subst 10799 769 1 10987 2084
subst 10782 776 5 10783 10988
mp 1267 2084 10989
intro 10990
mp 10449 10763 10991
intro 10992
dne 10993
intro 10994
intro 10995
gen 10996
gen 10997
mp 3389 2084 10998
mp 10226 10999 2084
intro 11000
mp 10229 10447 11001
intro 11002
mp 10232 10404 11003
intro 11004
mp 10402 10403 11005
intro 11006
intro 11007
mp 10255 2084 2084
intro 11009
intro 11010
mp 10257 2084 11011
intro 11012
dne 11013
mp 10255 11008 11014
intro 11015
mp 10226 2084 2084
intro 11017
intro 11018
mp 10257 2084 11019
intro 11020
dne 11021
mp 10226 11016 11022
intro 11023
mp 10258 11024 2084
mp 10368 2084 11025
intro 11026
gen 11027
mp 10260 2084 11028
intro 11029
dne 11030
mp 10329 2084 11031
intro 11032
gen 11033
mp 10263 10302 11034
intro 11035
dne 11036
intro 11037
mp 933 2084 2084
intro 11039
intro 11040
mp 1032 2084 11041
intro 11042
dne 11043
mp 933 11038 11044
intro 11045
mp 1030 2084 2084
intro 11047
intro 11048
mp 1032 2084 11049
intro 11050
dne 11051
mp 1030 11046 11052
intro 11053
mp 1033 2084 2084
intro 11055
intro 11056
mp 1035 2084 11057
intro 11058
dne 11059
mp 1033 11054 11060
intro 11061
mp 1035 2084 9970
intro 11063
dne 11064
mp 468 11062 11065
intro 11066
mp 1036 11067 2084
mp 10238 2084 11068
intro 11069
gen 11070
mp 1038 2084 11071
intro 11072
dne 11073
mp 3611 2084 11074
intro 11075
gen 11076
mp 1041 2084 11077
intro 11078
dne 11079
intro 11080
gen 11081
gen 11082
gen 11083
mp 1085 10212 11084
intro 11085
* 568 776
s 11087
= 7 11088
imp 11089 89
all 11090
imp 11091 89
* 1 11088
+ 11093 5
= 944 11094
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
imp 11092 11099
imp 11100 89
imp 11101 89
all 11102
imp 986 89
all 11104
imp 11105 89
= 2128 480
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 478 11111
imp 11112 89
imp 11113 89
all 11114
imp 11115 89
all 11116
spec 605 769 2084
spec 11117 488 11118
spec 11106 5 11119
= 184 11088
imp 11121 89
all 11122
imp 11123 89
+ 11093 17
= 944 11125
imp 11126 89
all 11127
imp 11128 89
imp 11129 89
imp 11124 11130
imp 11131 89
* 815 944
s 11133
= 7 11134
imp 11135 89
all 11136
imp 11137 89
* 1 11134
+ 11139 5
= 977 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11138 11145
imp 11146 89
* 815 769
s 11148
= 184 11149
imp 11150 89
all 11151
imp 11152 89
* 1 11149
+ 11154 17
= 776 11155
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
= 776 11167
imp 11168 89
all 11169
imp 11170 89
imp 11171 89
imp 11166 11172
imp 11173 89
imp 11174 119
imp 11162 11175
* 817 776
s 11177
= 184 11178
imp 11179 89
all 11180
imp 11181 89
* 1 11178
+ 11183 17
= 944 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11182 11189
imp 11190 89
= 7 11178
imp 11192 89
all 11193
imp 11194 89
+ 11183 5
= 944 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11195 11201
imp 11202 89
imp 11203 119
imp 11191 11204
all 11205
* 568 944
s 11207
= 184 11208
imp 11209 89
all 11210
imp 11211 89
* 1 11208
+ 11213 17
= 977 11214
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 11212 11219
imp 11220 89
= 7 11208
imp 11222 89
all 11223
imp 11224 89
+ 11213 5
= 977 11226
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11225 11231
imp 11232 89
imp 11233 119
imp 11221 11234
all 11235
all 11236
= 2128 723
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 721 11242
imp 11243 89
= 2128 871
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 870 11249
imp 11250 89
imp 11251 119
imp 11244 11252
all 11253
all 11254
all 11255
spec 884 488 2084
spec 11256 142 11257
spec 11237 17 11258
spec 11206 1 11259
spec 11176 5 11260
= 919 142
imp 11262 89
all 11263
imp 11264 89
= 816 488
imp 11266 89
all 11267
imp 11268 89
imp 11147 11174
imp 11269 11270
imp 937 10607
all 11272
spec 11273 17 2084
spec 11271 1 11274
mp 11265 11275 2084
mp 11101 11276 2084
mp 9684 11261 11277
mp 9858 11278 2084
subst 11147 1 5 11279 2084
mp 11132 2084 11280
intro 11281
gen 11282
mp 11103 11120 11283
intro 11284
dne 11285
intro 11286
intro 11287
intro 11288
gen 11289
gen 11290
gen 11291
gen 11292
gen 11293
gen 11294
gen 11295
mp 1011 11086 11296
intro 11297
imp 633 269
imp 393 11299
all 11300
+ 488 17
+ 11302 1
= 11303 5
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11301 11308
imp 11309 89
imp 11310 89
imp 393 11311
imp 11312 89
imp 11313 89
all 11314
+ 769 127
+ 11316 1
= 11317 5
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 556 11322
imp 11323 89
imp 11324 89
imp 393 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
spec 566 128 2084
spec 11330 5 11331
imp 986 487
imp 1164 11333
all 11334
all 11335
imp 11336 89
imp 1234 11337
imp 11338 89
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 953 904
imp 937 11346
all 11347
all 11348
imp 11349 89
all 11350
= 8 488
imp 11352 89
all 11353
imp 11354 89
imp 11355 269
imp 393 11356
all 11357
imp 986 904
imp 1164 11359
all 11360
all 11361
imp 11362 89
all 11363
imp 11364 89
imp 5673 11365
imp 11358 11366
imp 393 11367
= 7082 5
imp 11369 89
all 11370
imp 11371 89
imp 10606 904
imp 768 11373
all 11374
all 11375
imp 11376 89
all 11377
imp 11378 89
imp 11372 11379
imp 556 11380
imp 393 11381
all 11382
= 2200 778
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 775 11388
imp 11389 89
imp 11390 904
imp 768 11391
all 11392
all 11393
imp 11394 89
all 11395
imp 11396 89
imp 9729 11397
imp 556 11398
imp 393 11399
all 11400
all 11401
spec 917 142 2084
spec 11402 127 11403
spec 11383 17 11404
spec 11368 1 11405
mp 393 11406 2084
mp 11301 11407 2084
= 5664 11302
imp 11409 89
all 11410
imp 11411 89
= 5669 11316
imp 11413 89
all 11414
imp 11415 89
imp 11321 5673
imp 11416 11417
= 7082 17
imp 11419 89
all 11420
imp 11421 89
imp 123 11372
imp 11422 11423
all 11424
spec 140 142 2084
spec 11425 7229 11426
spec 11418 1 11427
= 7229 7229
spec 11410 5 2084
refl 7229
law 11431
mp 11429 11430 11432
intro 11433
mp 11412 11428 11434
mp 11307 11435 2084
mp 7442 11408 11436
imp 10606 487
imp 1333 11438
all 11439
all 11440
imp 11441 89
imp 2021 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
* 817 127
s 11451
= 816 11452
imp 11453 89
all 11454
imp 11455 89
* 1 11452
+ 11457 142
= 5 11458
imp 11459 89
all 11460
imp 11461 89
imp 11462 89
imp 11456 11463
imp 11464 89
= 142 10244
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 10242 11470
imp 11471 89
= 127 10244
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
imp 10242 11477
imp 11478 89
imp 11472 11479
imp 1164 11480
all 11481
all 11482
imp 11483 89
imp 11465 11484
imp 11485 89
imp 11486 89
all 11487
imp 11355 273
imp 393 11489
all 11490
imp 5677 294
imp 393 11492
all 11493
* 1043 142
s 11495
= 184 11496
imp 11497 89
all 11498
imp 11499 89
* 1 11496
+ 11501 17
= 5 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11500 11507
imp 11508 89
= 488 778
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 775 11514
imp 11515 89
imp 11516 792
imp 1333 11517
all 11518
all 11519
imp 11520 89
imp 11509 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 553 11526
imp 11494 11527
imp 754 11528
imp 553 637
imp 393 11530
all 11531
= 5 9851
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
imp 9850 11537
imp 11538 89
= 769 946
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
imp 943 11544
imp 11545 89
= 127 946
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 943 11551
imp 11552 89
imp 11546 11553
imp 768 11554
all 11555
all 11556
imp 11557 89
imp 11539 11558
imp 11559 89
imp 11560 89
all 11561
imp 11562 89
imp 633 11563
imp 11532 11564
imp 629 11565
all 11566
spec 808 1 2084
spec 807 5 11568
spec 11567 127 11569
spec 11529 17 11570
mp 533 11571 2084
mp 11491 11572 2084
= 11317 17
imp 11574 89
all 11575
imp 11576 89
= 128 11316
imp 11578 89
all 11579
imp 11580 89
+ 776 142
= 143 11582
imp 11583 89
all 11584
imp 11585 89
+ 11582 1
= 11587 5
imp 11588 89
all 11589
imp 11590 89
imp 11591 889
imp 11586 11592
imp 123 7442
imp 7369 11594
all 11595
spec 140 17 2084
spec 11596 11302 11597
spec 11593 5 11598
+ 17 488
= 11600 11302
spec 11579 488 2084
spec 6882 488 6883
mp 11601 11602 11603
intro 11604
mp 11581 11599 11605
mp 11577 11606 2084
mp 132 11573 11607
imp 10629 487
imp 2127 11609
all 11610
all 11611
imp 11612 89
imp 2163 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
spec 11619 1 2084
imp 986 11479
imp 1164 11623
all 11624
all 11625
imp 11626 89
imp 11465 11627
imp 11628 89
spec 11445 17 2084
mp 11465 2084 2084
= 488 10528
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
imp 10526 11636
imp 11637 89
= 142 10528
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 10526 11643
imp 11644 89
imp 11638 11645
imp 5455 11646
= 488 946
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
imp 943 11652
imp 11653 89
imp 11546 11654
imp 2127 11655
all 11656
spec 11657 5 2084
spec 11647 1 11658
mp 1164 11659 2084
* 568 977
s 11661
= 7 11662
imp 11663 89
all 11664
imp 11665 89
* 1 11662
+ 11667 5
= 2128 11668
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 11666 11673
imp 11674 89
imp 11675 11638
imp 5455 11676
imp 10629 11546
imp 2127 11678
all 11679
spec 11680 5 2084
spec 11677 1 11681
mp 1164 11682 2084
mp 986 11683 2084
mp 11472 11660 11684
intro 11685
intro 11686
gen 11687
gen 11688
mp 11626 11631 11689
intro 11690
mp 11629 11630 11691
intro 11692
mp 11447 11622 11693
intro 11694
intro 11695
mp 11483 2084 2084
intro 11697
intro 11698
mp 11485 2084 11699
intro 11700
dne 11701
mp 11483 11696 11702
intro 11703
intro 11631
intro 11705
mp 11485 2084 11706
intro 11707
dne 11708
mp 11465 11704 11709
intro 11710
mp 11486 11711 2084
mp 11621 2084 11712
intro 11713
gen 11714
mp 11488 11608 11715
intro 11716
dne 11717
mp 11450 2084 11718
intro 11719
gen 11720
mp 11351 11437 11721
intro 11722
dne 11723
intro 11724
mp 11307 2084 2084
intro 11726
intro 11727
mp 11309 2084 11728
intro 11729
dne 11730
mp 11307 11725 11731
intro 11732
mp 11301 2084 2084
intro 11734
intro 11735
mp 11309 2084 11736
intro 11737
dne 11738
mp 11301 11733 11739
intro 11740
mp 11310 2084 2084
intro 11742
intro 11743
mp 11312 2084 11744
intro 11745
dne 11746
mp 11310 11741 11747
intro 11748
mp 393 2084 2084
intro 11750
intro 11751
mp 11312 2084 11752
intro 11753
dne 11754
mp 393 11749 11755
intro 11756
mp 11313 11757 2084
mp 11345 2084 11758
intro 11759
gen 11760
mp 11315 11332 11761
intro 11762
dne 11763
gen 11764
gen 11765
gen 11766
gen 11767
mp 970 11298 11768
intro 11769
imp 953 11479
imp 1735 11771
all 11772
all 11773
imp 11774 89
all 11775
imp 11776 89
imp 553 11777
all 11778
spec 11778 5 2084
mp 4622 11780 4648
intro 11781
= 184 815
imp 11783 89
all 11784
imp 11785 89
imp 11786 11771
all 11787
all 11788
imp 11789 89
all 11790
imp 11791 89
imp 684 11792
imp 11778 11793
all 11794
= 2 17
imp 11796 89
all 11797
imp 11798 89
imp 472 905
all 11800
all 11801
imp 11802 89
all 11803
imp 11804 89
imp 11799 11805
ind 11778
= 0 480
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 478 11812
imp 11813 89
imp 10251 11814
imp 472 11815
all 11816
all 11817
spec 11803 0 2084
= 184 17
imp 11820 89
all 11821
imp 11822 89
spec 196 5 2084
= 919 0
imp 11825 89
all 11826
imp 11827 89
imp 112 4753
imp 11828 11829
spec 9738 0 9739
spec 11830 5 11831
mp 472 11832 2084
spec 112 5 2084
mp 11799 11833 11834
mp 11823 11824 11835
intro 11836
dne 11837
intro 11838
intro 11839
gen 11840
gen 11841
mp 11818 11819 11842
intro 11843
intro 11844
mp 11806 11807 11845
mp 553 2084 2084
imp 986 792
imp 3097 11848
all 11849
all 11850
imp 11851 89
all 11852
imp 11853 89
imp 10535 89
all 11855
imp 953 89
all 11857
imp 11858 89
= 977 480
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 478 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
all 11869
spec 605 488 2084
spec 11870 142 11871
spec 11859 5 11872
imp 10606 11553
imp 1047 11874
all 11875
all 11876
imp 11877 89
all 11878
imp 11879 89
* 815 488
s 11881
= 184 11882
imp 11883 89
all 11884
imp 11885 89
* 1 11882
+ 11887 17
= 5 11888
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
imp 11886 11893
imp 11894 89
imp 11654 11553
imp 937 11896
all 11897
all 11898
imp 11899 89
imp 11895 11900
imp 11901 89
imp 11902 89
all 11903
imp 11355 1797
imp 393 11905
all 11906
* 817 769
s 11908
= 184 11909
imp 11910 89
all 11911
imp 11912 89
* 1 11909
+ 11914 17
= 5 11915
imp 11916 89
all 11917
imp 11918 89
imp 11919 89
imp 11913 11920
imp 11921 89
= 769 979
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 976 11927
imp 11928 89
= 127 979
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 976 11934
imp 11935 89
imp 11929 11936
imp 1164 11937
all 11938
all 11939
imp 11940 89
imp 11922 11941
imp 11942 89
imp 11943 89
all 11944
imp 11945 89
imp 11355 11946
imp 11907 11947
imp 2608 11948
imp 553 2093
imp 393 11950
all 11951
= 5 11125
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11124 11957
imp 11958 89
= 776 10599
imp 11960 89
all 11961
imp 11962 89
imp 11963 89
imp 10597 11964
imp 11965 89
= 127 10599
imp 11967 89
all 11968
imp 11969 89
imp 11970 89
imp 10597 11971
imp 11972 89
imp 11966 11973
imp 768 11974
all 11975
all 11976
imp 11977 89
imp 11959 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 5677 11983
imp 11952 11984
imp 2667 11985
all 11986
= 944 778
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 775 11992
imp 11993 89
imp 11994 792
imp 768 11995
all 11996
all 11997
imp 11998 89
imp 764 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 553 12004
imp 757 12005
imp 754 12006
all 12007
all 12008
spec 808 5 2084
spec 12009 127 12010
spec 11987 17 12011
spec 11949 1 12012
mp 629 12013 2084
= 8 776
imp 12015 89
all 12016
imp 12017 89
imp 12018 1797
imp 393 12019
spec 12020 1 2084
mp 393 12021 2084
= 143 769
imp 12023 89
all 12024
imp 12025 89
imp 7442 123
imp 4724 12027
spec 140 1 2084
spec 139 127 12029
spec 12028 488 12030
mp 633 12031 2084
mp 12026 12032 2084
mp 5677 12022 12033
intro 12034
intro 12035
gen 12036
mp 640 12014 12037
= 7082 142
imp 12039 89
all 12040
imp 12041 89
imp 9729 123
imp 10746 12043
spec 139 769 12029
spec 12044 127 12045
* 815 776
s 12047
= 7 12048
imp 12049 89
all 12050
imp 12051 89
* 1 12048
+ 12053 5
= 944 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12052 12059
imp 12060 89
= 8 944
imp 12062 89
all 12063
imp 12064 89
imp 12061 12065
= 8 977
imp 12067 89
all 12068
imp 12069 89
imp 986 12070
all 12071
= 8 2128
imp 12073 89
all 12074
imp 12075 89
imp 11113 12076
all 12077
all 12078
spec 813 769 2084
spec 12079 488 12080
spec 12072 17 12081
spec 12066 1 12082
mp 10535 12083 2084
mp 12018 12046 12084
mp 12042 12085 2084
mp 633 12038 12086
imp 10629 11936
imp 1905 12088
all 12089
all 12090
imp 12091 89
all 12092
imp 12093 89
spec 12092 1 2084
= 5 488
imp 12096 89
= 919 776
imp 12098 89
all 12099
imp 12100 89
= 769 11226
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 11225 12106
imp 12107 89
= 142 11226
imp 12109 89
all 12110
imp 12111 89
imp 12112 89
imp 11225 12113
imp 12114 89
imp 12108 12115
imp 12101 12116
= 488 10599
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
imp 10597 12122
imp 12123 89
imp 11966 12124
imp 1333 12125
all 12126
spec 12127 5 2084
spec 12117 1 12128
mp 937 12129 2084
* 568 2128
s 12131
= 7 12132
imp 12133 89
all 12134
imp 12135 89
* 1 12132
+ 12137 5
= 2200 12138
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 12136 12143
imp 12144 89
imp 12145 12108
imp 12101 12146
imp 10653 11966
imp 1333 12148
all 12149
spec 12150 5 2084
spec 12147 1 12151
mp 937 12152 2084
mp 10606 12153 2084
mp 11654 12130 12154
intro 12155
spec 10748 488 10749
spec 10755 488 10756
mp 1047 12158 2084
mp 4729 12157 12159
mp 12097 12160 2084
mp 937 12156 12161
mp 11553 2084 12162
intro 12163
* 6 944
s 12165
= 184 12166
imp 12167 89
all 12168
imp 12169 89
* 1 12166
+ 12171 17
= 142 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12170 12177
imp 12178 89
subst 1480 5 488 2084 3065
* 1043 977
s 12181
= 7 12182
imp 12183 89
all 12184
imp 12185 89
* 1 12182
+ 12187 5
= 2128 12188
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 12186 12193
imp 12194 89
* 1901 944
s 12196
= 7 12197
imp 12198 89
all 12199
imp 12200 89
* 1 12197
+ 12202 5
= 142 12203
imp 12204 89
all 12205
imp 12206 89
imp 12207 89
imp 12201 12208
imp 12209 89
= 816 12182
imp 12211 89
all 12212
imp 12213 89
+ 12187 142
= 2128 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12214 12220
imp 12221 89
* 1901 2128
s 12223
= 2009 12224
imp 12225 89
all 12226
imp 12227 89
* 1 12224
+ 12229 488
= 2200 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12228 12235
imp 12236 89
= 7 12224
imp 12238 89
all 12239
imp 12240 89
+ 12229 5
= 2200 12242
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
imp 12241 12247
imp 12248 89
imp 12249 7463
imp 12237 12250
* 2221 2200
s 12252
= 184 12253
imp 12254 89
all 12255
imp 12256 89
* 1 12253
+ 12258 17
= 2296 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12257 12264
imp 12265 89
= 7 12253
imp 12267 89
all 12268
imp 12269 89
+ 12258 5
= 2296 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12270 12276
imp 12277 89
imp 12278 119
imp 12266 12279
all 12280
* 568 2296
s 12282
= 184 12283
imp 12284 89
all 12285
imp 12286 89
* 1 12283
+ 12288 17
= 2371 12289
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 12287 12294
imp 12295 89
= 7 12283
imp 12297 89
all 12298
imp 12299 89
+ 12288 5
= 2371 12301
imp 12302 89
all 12303
imp 12304 89
imp 12305 89
imp 12300 12306
imp 12307 89
imp 12308 119
imp 12296 12309
all 12310
all 12311
= 8233 723
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 721 12317
imp 12318 89
= 8233 871
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 870 12324
imp 12325 89
imp 12326 119
imp 12319 12327
all 12328
all 12329
all 12330
spec 884 977 2084
spec 12331 944 12332
spec 12312 488 12333
spec 12281 127 12334
spec 12251 1 12335
mp 12222 12336 2084
mp 12195 12337 2084
subst 12210 127 1 12338 2084
intro 12339
* 6 2128
s 12341
= 184 12342
imp 12343 89
all 12344
imp 12345 89
* 1 12342
+ 12347 17
= 2200 12348
imp 12349 89
all 12350
imp 12351 89
imp 12352 89
imp 12346 12353
imp 12354 89
refl 488
law 12356
subst 3293 488 5 12180 12357
subst 12355 5 488 12358 2084
mp 12195 12340 12359
subst 12179 488 5 12180 12360
mp 11553 2084 12361
intro 12362
mp 12097 12164 12363
intro 12364
dne 12365
intro 12366
intro 12367
gen 12368
gen 12369
mp 11877 12095 12370
intro 12371
intro 12372
mp 11899 2084 2084
intro 12374
intro 12375
mp 11901 2084 12376
intro 12377
dne 12378
mp 11899 12373 12379
intro 12380
mp 11895 2084 2084
intro 12382
intro 12383
mp 11901 2084 12384
intro 12385
dne 12386
mp 11895 12381 12387
intro 12388
mp 11902 12389 2084
mp 12094 2084 12390
intro 12391
gen 12392
mp 11904 12087 12393
intro 12394
dne 12395
mp 11880 2084 12396
intro 12397
gen 12398
mp 11856 11873 12399
intro 12400
dne 12401
mp 11854 2084 12402
intro 12403
gen 12404
mp 11776 11847 12405
intro 12406
dne 12407
intro 12408
= 25 183
imp 12410 89
all 12411
imp 12412 89
imp 201 123
imp 12413 12414
spec 139 208 12029
spec 12415 17 12416
spec 117 1 2084
mp 117 12417 12418
mp 684 12419 2084
mp 553 12409 12420
intro 12421
intro 12422
gen 12423
mp 11795 11846 12424
mp 11779 11782 12425
intro 12426
intro 12427
intro 12428
gen 12429
gen 12430
gen 12431
gen 12432
mp 918 11770 12433
intro 12434
+ 731 5
= 12436 488
imp 12437 89
all 12438
imp 12439 89
imp 12440 89
imp 870 12441
imp 12442 89
+ 731 17
= 12444 488
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 721 12449
imp 12450 89
= 919 11882
imp 12452 89
all 12453
imp 12454 89
* 11882 1
+ 12456 127
= 12457 769
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 12455 12462
imp 12463 89
= 7 11882
imp 12465 89
all 12466
imp 12467 89
+ 12456 5
= 12469 769
imp 12470 89
all 12471
imp 12472 89
imp 12473 89
imp 12468 12474
imp 12475 89
imp 12476 1692
imp 12464 12477
* 11909 1
+ 12479 17
= 12480 776
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 11913 12485
imp 12486 89
= 7 11909
imp 12488 89
all 12489
imp 12490 89
+ 12479 5
= 12492 776
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
imp 12491 12497
imp 12498 89
imp 12499 119
imp 12487 12500
all 12501
= 841 944
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 840 12507
imp 12508 89
= 574 944
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 572 12514
imp 12515 89
imp 12516 119
imp 12509 12517
all 12518
all 12519
spec 860 142 2084
spec 12520 473 12521
spec 12502 5 12522
spec 12478 1 12523
+ 11887 5
= 769 12525
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 12468 12530
imp 12531 89
imp 12532 12476
* 771 1
+ 12534 5
= 12535 776
imp 12536 89
all 12537
imp 12538 89
imp 12539 89
imp 775 12540
imp 12541 89
imp 785 12542
all 12543
= 944 480
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
imp 478 12549
imp 12550 89
= 588 944
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 478 12556
imp 12557 89
imp 12551 12558
all 12559
all 12560
spec 865 142 2084
spec 12561 127 12562
spec 12544 17 12563
spec 12533 5 12564
mp 730 12565 2084
mp 12451 12524 12566
spec 12533 1 12564
mp 878 12568 2084
mp 12443 12567 12569
intro 12570
intro 12571
gen 12572
gen 12573
gen 12574
gen 12575
gen 12576
mp 885 12435 12577
intro 12578
mp 478 2084 2084
intro 12580
intro 12581
mp 486 2084 12582
intro 12583
dne 12584
mp 478 2084 12585
mp 484 2084 2084
intro 12587
intro 12588
mp 486 2084 12589
intro 12590
dne 12591
spec 12446 1 2084
* 689 5
+ 12594 17
= 12595 1
subst 2108 142 480 2084 5807
= 12595 42
= 731 722
spec 66 474 2084
spec 12599 1 12600
refl 588
law 12602
subst 12598 587 479 12601 12603
subst 12596 480 142 12597 12604
mp 589 12593 12605
intro 12606
mp 12448 2084 12607
intro 12608
gen 12609
mp 483 12592 12610
intro 12611
dne 12612
mp 592 12586 12613
intro 12614
intro 12615
gen 12616
gen 12617
gen 12618
gen 12619
mp 866 12579 12620
intro 12621
imp 827 89
all 12623
+ 822 17
= 823 12625
= 5793 6881
= 142 127
imp 12627 12628
spec 5799 17 5800
spec 12629 822 12630
+ 9541 142
= 12632 1
= 769 1
* 817 1
+ 12635 127
+ 9541 127
= 12636 12637
= 919 817
imp 12639 89
all 12640
imp 12641 89
= 816 1043
imp 12643 89
all 12644
imp 12645 89
+ 1184 127
= 12647 769
+ 12635 142
= 12649 769
imp 12650 219
imp 12648 12651
imp 12646 12652
= 2009 1901
imp 12654 89
all 12655
imp 12656 89
+ 1337 142
= 12658 776
* 1043 1
+ 12660 488
= 12661 776
imp 12662 219
imp 12659 12663
imp 12657 12664
all 12665
= 2148 2221
imp 12667 89
all 12668
imp 12669 89
+ 2149 488
= 12671 944
* 1901 1
+ 12673 17
= 12674 944
imp 12675 219
imp 12672 12676
imp 12670 12677
all 12678
all 12679
= 816 2316
imp 12681 89
all 12682
imp 12683 89
+ 2222 127
= 12685 977
* 2221 1
+ 12687 17
= 12688 977
imp 12689 219
imp 12686 12690
imp 12684 12691
all 12692
all 12693
all 12694
all 5728
spec 835 488 2084
spec 12696 142 12697
spec 12695 17 12698
spec 12680 127 12699
spec 12666 1 12700
spec 12653 5 12701
mp 12642 12702 2084
mp 827 12703 2084
mp 824 12704 2084
mp 123 2539 12705
= 2009 1043
imp 12707 89
all 12708
imp 12709 89
= 12632 769
= 12636 769
imp 12712 553
imp 12711 12713
imp 12710 12714
= 2148 1901
imp 12716 89
all 12717
imp 12718 89
+ 1337 488
= 12720 776
+ 12660 142
= 12722 776
imp 12723 219
imp 12721 12724
imp 12719 12725
all 12726
= 2220 2221
imp 12728 89
all 12729
imp 12730 89
+ 2149 769
= 12732 944
imp 12733 12676
imp 12731 12734
all 12735
all 12736
spec 12695 127 12698
spec 12737 17 12738
spec 12727 5 12739
spec 12715 1 12740
mp 821 12741 2084
mp 824 12742 2084
mp 827 12743 2084
mp 219 12706 12744
subst 1480 5 1 12745 3065
subst 342 1 5 12746 3076
refl 12625
law 12748
subst 12638 5 1 12747 12749
= 1 12647
refl 826
law 12752
subst 12751 826 488 2084 12753
subst 12634 826 12625 12750 12754
subst 12633 488 12625 12755 2084
mp 12626 12631 12756
mp 9431 2084 12757
intro 12758
gen 12759
mp 12624 2084 12760
intro 12761
dne 12762
mp 37 2084 12763
intro 12764
gen 12765
mp 844 2084 12766
intro 12767
dne 12768
intro 12769
mp 852 2084 2084
intro 12771
intro 12772
mp 854 2084 12773
intro 12774
dne 12775
mp 852 12770 12776
intro 12777
mp 572 2084 2084
intro 12779
intro 12780
mp 854 2084 12781
intro 12782
dne 12783
mp 572 12778 12784
intro 12785
mp 855 12786 2084
intro 12787
mp 845 2084 2084
intro 12789
intro 12790
mp 847 2084 12791
intro 12792
dne 12793
mp 845 12788 12794
intro 12795
intro 7885
intro 12797
mp 847 2084 12798
intro 12799
dne 12800
mp 840 12796 12801
intro 12802
mp 848 12803 2084
intro 12804
intro 12805
gen 12806
gen 12807
gen 12808
gen 12809
mp 861 12622 12810
intro 12811
s 12632
+ 12813 1
= 12814 12632
imp 12815 89
all 12816
imp 12817 89
spec 196 823 2084
+ 12647 1
= 12820 12632
imp 12821 89
all 12822
imp 12823 89
= 12814 12647
imp 12825 89
all 12826
imp 12827 89
+ 9896 488
s 12829
+ 12830 1
* 1043 17
+ 12832 142
= 12831 12833
imp 12834 89
all 12835
imp 12836 89
+ 12833 1
= 12838 5
imp 12839 89
all 12840
imp 12841 89
= 12831 5
imp 12843 89
all 12844
imp 12845 89
imp 12842 12846
imp 12837 12847
* 1901 142
+ 12849 769
s 12850
+ 12851 1
= 12852 17
imp 12853 89
all 12854
imp 12855 89
= 12852 5
imp 12857 89
all 12858
imp 12859 89
imp 123 12860
imp 12856 12861
all 12862
s 823
spec 140 12864 2084
spec 12863 826 12865
spec 12848 823 12866
+ 9541 817
+ 12868 1
= 12869 12647
imp 12870 89
all 12871
imp 12872 89
= 12814 12868
imp 12874 89
all 12875
imp 12876 89
+ 9896 1043
= 12831 12878
imp 12879 89
all 12880
imp 12881 89
+ 12878 1
= 12883 5
imp 12884 89
all 12885
imp 12886 89
imp 12887 12846
imp 12882 12888
+ 822 815
spec 12863 12890 12865
spec 12889 826 12891
+ 9541 815
+ 12893 1
= 12894 12868
imp 12895 89
all 12896
imp 12897 89
= 12814 12893
imp 12899 89
all 12900
imp 12901 89
+ 9896 817
= 12831 12903
imp 12904 89
all 12905
imp 12906 89
+ 12903 1
= 12908 5
imp 12909 89
all 12910
imp 12911 89
imp 12912 12846
imp 12907 12913
+ 822 568
spec 12863 12915 12865
spec 12914 12890 12916
= 12864 12915
= 12813 1
imp 12919 12846
spec 125 12864 2084
spec 12920 12915 12921
= 1 12893
addS 822 127
law 12924
refl 12915
law 12926
subst 12923 12915 12864 12925 12927
mp 12918 12922 12928
mp 12902 12917 12929
+ 9541 1
= 12931 9541
imp 12932 89
all 12933
imp 12934 89
+ 9896 1
= 12936 9896
imp 12937 89
all 12938
imp 12939 89
+ 9896 5
= 12908 12941
imp 12942 89
all 12943
imp 12944 89
imp 5863 12945
imp 12940 12946
+ 12849 1
= 12948 12849
imp 12949 89
all 12950
imp 12951 89
+ 12849 17
+ 12953 1
+ 12849 5
= 12954 12955
imp 12956 89
all 12957
imp 12958 89
imp 123 12959
imp 12952 12960
all 12961
+ 10926 1
= 12963 127
imp 12964 89
all 12965
imp 12966 89
+ 10926 17
+ 12968 1
= 12969 150
imp 12970 89
all 12971
imp 12972 89
imp 123 12973
imp 12967 12974
all 12975
all 12976
spec 159 822 2084
spec 12977 822 12978
spec 12962 568 12979
spec 12947 815 12980
spec 107 822 2084
mp 12935 12981 12982
mp 821 12983 2084
mp 12898 12930 12984
mp 12877 12892 12985
+ 1184 1
= 12987 12647
imp 12988 89
all 12989
imp 12990 89
= 12869 1184
imp 12992 89
all 12993
imp 12994 89
= 12883 12832
imp 12996 89
all 12997
imp 12998 89
+ 12832 1
= 13000 5
imp 13001 89
all 13002
imp 13003 89
imp 13004 12887
imp 12999 13005
+ 12849 1901
+ 13007 1
= 13008 17
imp 13009 89
all 13010
imp 13011 89
= 13008 5
imp 13013 89
all 13014
imp 13015 89
imp 123 13016
imp 13012 13017
all 13018
spec 140 12890 2084
spec 13019 825 13020
spec 13006 826 13021
* 817 183
+ 13023 1
= 13024 1184
imp 13025 89
all 13026
imp 13027 89
= 12869 13023
imp 13029 89
all 13030
imp 13031 89
* 1043 568
= 12883 13033
imp 13034 89
all 13035
imp 13036 89
+ 13033 1
= 13038 5
imp 13039 89
all 13040
imp 13041 89
imp 13042 12887
imp 13037 13043
* 815 6
spec 13019 13045 13020
spec 13044 825 13046
= 12890 13045
= 12868 1
imp 13049 12887
spec 125 12890 2084
spec 13050 13045 13051
= 1 13023
mulS 815 5
law 13054
refl 13045
law 13056
subst 13053 13045 12890 13055 13057
mp 13048 13052 13058
mp 13032 13047 13059
= 13038 1337
imp 13061 89
all 13062
imp 13063 89
imp 4753 13064
imp 9895 13065
= 2220 1901
imp 13067 89
all 13068
imp 13069 89
* 1901 17
+ 13071 1
= 13072 2149
imp 13073 89
all 13074
imp 13075 89
imp 123 13076
imp 13070 13077
all 13078
= 2612 127
imp 13080 89
all 13081
imp 13082 89
* 2221 17
+ 13084 1
= 13085 163
imp 13086 89
all 13087
imp 13088 89
imp 123 13089
imp 13083 13090
all 13091
all 13092
spec 172 815 2084
spec 13093 815 13094
spec 13079 6 13095
spec 13066 1 13096
mp 9891 13097 9929
mp 201 13098 2084
mp 13028 13060 13099
mp 12995 13022 13100
= 826 826
spec 12989 17 2084
mp 13102 13103 12753
intro 13104
mp 12991 13101 13105
mp 12873 12986 13106
mp 12828 12867 13107
= 826 823
= 12647 1
imp 13110 12842
spec 125 826 2084
spec 13111 823 13112
= 1 12632
refl 823
law 13115
subst 13114 823 488 2084 13116
subst 13110 488 823 13117 2084
mp 13109 13113 13118
mp 12824 13108 13119
mp 12818 12819 13120
intro 13121
imp 219 89
spec 254 1 2084
spec 253 5 13124
mp 13123 13125 2084
mp 201 13122 13126
intro 13127
dne 13128
intro 13129
intro 13130
intro 13131
gen 13132
gen 13133
gen 13134
gen 13135
gen 13136
gen 13137
mp 836 12812 13138
intro 13139
+ 5 479
= 13141 142
spec 4722 479 2084
* 5 689
+ 17 13144
= 13145 1
spec 5272 479 5273
subst 13146 480 142 12597 13147
mp 13142 13143 13148
intro 13149
mp 4724 2084 13150
intro 13151
gen 13152
mp 483 12592 13153
intro 13154
dne 13155
intro 13156
gen 13157
gen 13158
gen 13159
gen 13160
mp 814 13140 13161
intro 13162
s 5752
* 13164 1
* 11882 17
s 13166
= 13165 13167
imp 13168 89
all 13169
imp 13170 89
imp 1644 13171
all 13172
imp 13173 89
all 13174
imp 219 637
imp 393 13176
all 13177
* 6 769
s 13179
* 13180 1
* 10522 17
s 13182
= 13181 13183
imp 13184 89
all 13185
imp 13186 89
imp 684 13187
all 13188
imp 13189 89
all 13190
imp 13191 89
imp 13178 13192
imp 629 13193
spec 703 17 2084
spec 13194 5 13195
mp 754 13196 2084
mp 757 13197 2084
+ 11887 127
= 5 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 12455 13204
imp 13205 89
imp 953 11553
imp 937 13207
all 13208
all 13209
imp 13210 89
imp 13206 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
s 12594
* 688 488
+ 13218 17
* 13217 13219
+ 488 13220
= 13221 723
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 721 13226
imp 13227 89
* 11909 127
s 13229
* 11908 776
+ 13231 142
* 13230 13232
+ 776 13233
= 13234 778
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 775 13239
imp 13240 89
imp 785 13241
imp 768 13242
all 13243
all 13244
imp 13245 89
imp 13228 13246
imp 13247 89
s 587
* 473 142
+ 13250 5
* 13249 13251
+ 142 13252
spec 13214 13253 2084
= 25 688
imp 13255 89
all 13256
imp 13257 89
imp 136 10754
spec 190 5 2084
spec 13259 473 13260
= 143 688
imp 13262 89
all 13263
imp 13264 89
imp 7442 136
imp 5663 13266
= 143 17
imp 13268 89
all 13269
imp 13270 89
imp 123 889
imp 13271 13272
all 13273
spec 140 5 2084
spec 13274 127 13275
spec 13267 473 13276
mp 4642 13277 2084
+ 10425 1
= 13279 688
imp 13280 89
all 13281
imp 13282 89
= 143 10425
imp 13284 89
all 13285
imp 13286 89
* 51 488
= 5664 13288
imp 13289 89
all 13290
imp 13291 89
+ 13288 1
= 13293 5
imp 13294 89
all 13295
imp 13296 89
imp 13297 7442
imp 13292 13298
= 5669 17
imp 13300 89
all 13301
imp 13302 89
imp 123 5673
imp 13303 13304
all 13305
spec 140 127 2084
spec 13306 10021 13307
spec 13299 473 13308
= 127 10021
spec 7464 10021 7465
= 1 10425
spec 56 127 2084
refl 10021
law 13314
subst 13312 10021 127 13313 13315
mp 13310 13311 13316
mp 13287 13309 13317
= 143 142
imp 13319 89
all 13320
imp 13321 89
= 13293 822
imp 13323 89
all 13324
imp 13325 89
imp 7442 13326
imp 5615 13327
= 389 817
imp 13329 89
all 13330
imp 13331 89
+ 9627 1
= 13333 1184
imp 13334 89
all 13335
imp 13336 89
imp 123 13337
imp 13332 13338
all 13339
= 13333 163
imp 13341 89
all 13342
imp 13343 89
imp 123 13344
imp 754 13345
all 13346
all 13347
spec 172 51 2084
spec 13348 183 13349
spec 13340 127 13350
spec 13328 127 13351
spec 528 17 2084
mp 5611 13352 13353
spec 107 127 2084
mp 13322 13354 13355
mp 13283 13318 13356
mp 13265 13278 13357
mp 13258 13261 13358
mp 721 2084 13359
* 1 13251
+ 13361 142
* 13362 474
+ 13363 5
= 13253 13364
spec 13223 13362 2084
s 731
* 13367 13219
+ 488 13368
* 1 13219
+ 13370 488
* 13371 689
+ 13372 17
= 13369 13373
s 12456
* 11881 769
+ 13376 5
* 13375 13377
+ 769 13378
* 1 13377
+ 13380 769
* 13381 11882
+ 13382 5
= 13379 13383
all 13384
s 12479
* 11908 17
+ 13387 5
* 13386 13388
+ 17 13389
* 1 13388
+ 13391 17
* 13392 11909
+ 13393 5
= 13390 13394
all 13395
all 13396
spec 716 473 2084
spec 13397 142 13398
spec 13385 5 13399
spec 13374 1 13400
mp 13365 13366 13401
intro 13402
mp 13225 13360 13403
intro 13404
mp 13228 2084 13405
= 12534 13233
imp 13407 89
all 13408
imp 13409 89
* 11088 1
= 13411 5
imp 13412 89
all 13413
imp 13414 89
+ 944 5
= 13416 11125
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
imp 11124 13421
imp 13422 89
imp 13415 13423
imp 11132 13424
+ 13376 127
* 13167 13426
= 184 11134
imp 13428 89
all 13429
imp 13430 89
+ 11139 17
= 977 13432
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 13431 13437
imp 13438 89
* 11134 1
= 13440 5
imp 13441 89
all 13442
imp 13443 89
+ 977 5
= 13445 13432
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 13431 13450
imp 13451 89
imp 13444 13452
imp 13439 13453
all 13454
= 184 11662
imp 13456 89
all 13457
imp 13458 89
+ 11667 17
= 2128 13460
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 13459 13465
imp 13466 89
* 11662 1
= 13468 5
imp 13469 89
all 13470
imp 13471 89
+ 2128 5
= 13473 13460
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 13459 13478
imp 13479 89
imp 13472 13480
imp 13467 13481
all 13482
all 13483
= 2200 723
imp 13485 89
all 13486
imp 13487 89
imp 13488 89
imp 721 13489
imp 13490 89
+ 2200 5
= 13492 723
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 721 13497
imp 13498 89
imp 735 13499
imp 13491 13500
all 13501
all 13502
all 13503
spec 749 769 2084
spec 13504 488 13505
spec 13484 5 13506
spec 13455 1 13507
spec 13425 13427 13508
mp 785 13509 2084
= 12534 13230
imp 13511 89
all 13512
imp 13513 89
* 1043 776
s 13515
* 13516 142
s 13517
= 13411 13518
imp 13519 89
all 13520
imp 13521 89
* 13518 5
= 13411 13523
imp 13524 89
all 13525
imp 13526 89
imp 13522 13527
= 13440 17
imp 13529 89
all 13530
imp 13531 89
= 13440 69
imp 13533 89
all 13534
imp 13535 89
imp 13532 13536
all 13537
spec 548 13164 2084
spec 13538 13167 13539
spec 13528 13426 13540
* 6 776
s 13542
* 13543 1
= 13544 13518
imp 13545 89
all 13546
imp 13547 89
imp 5201 13548
spec 13549 5 2084
mp 768 13550 2084
mp 13514 13541 13551
mp 13410 13510 13552
intro 13553
intro 13554
gen 13555
gen 13556
mp 13245 13406 13557
intro 13558
mp 13248 13254 13559
intro 13560
mp 13216 2084 13561
intro 13562
gen 13563
mp 13175 13198 13564
intro 13565
dne 13566
intro 13567
intro 13568
intro 13569
gen 13570
gen 13571
gen 13572
gen 13573
mp 809 13163 13574
intro 13575
mp 721 2084 2084
intro 13577
intro 13578
mp 729 2084 13579
intro 13580
dne 13581
mp 721 2084 13582
mp 727 2084 2084
intro 13584
intro 13585
mp 729 2084 13586
intro 13587
dne 13588
+ 769 17
= 13590 13199
imp 13591 89
all 13592
imp 13593 89
= 12456 17
imp 13595 89
all 13596
+ 776 127
+ 11914 142
= 13598 13599
imp 13600 89
all 13601
imp 13602 89
* 8 11882
+ 13604 127
= 13590 13605
spec 13601 8 2084
* 18 11909
+ 13608 142
= 6881 13609
* 5 11882
+ 13611 127
refl 769
law 13613
subst 3320 769 13612 2084 13614
* 17 11909
+ 13616 142
+ 13617 1
= 13618 13609
* 11909 5
= 1 13620
refl 12456
law 13622
subst 13621 12456 17 2084 13623
subst 1461 17 12456 13624 6006
+ 13617 13620
= 13626 1
* 1 4185
* 5 4185
+ 489 127
+ 13629 13630
+ 5 13631
+ 4418 13632
+ 13628 13633
+ 1 13634
= 1 13609
= 13609 1
+ 13629 489
+ 5 13638
+ 4418 13639
+ 13628 13640
+ 1 13641
+ 13642 127
* 5 4247
* 17 4247
+ 13645 6462
+ 17 13646
+ 1091 13647
+ 13644 13648
+ 5 13649
+ 13650 142
= 13651 1
+ 13641 127
+ 1 13653
+ 13649 142
+ 5 13655
= 13656 8
= 13655 1
+ 13640 127
+ 13628 13659
+ 13648 142
+ 13644 13661
+ 13644 1
= 13662 13663
= 13661 1
+ 13639 127
+ 4418 13666
+ 13647 142
+ 1091 13668
+ 1091 1
= 13669 13670
= 13668 1
+ 13638 127
+ 5 13673
+ 13646 142
+ 17 13675
= 13676 25
+ 13646 1
+ 6462 1
+ 13645 13679
= 13678 13680
* 769 776
* 127 13682
+ 13683 5
+ 13684 1
+ 13683 8
= 13685 13686
all 13687
spec 23 13629 2084
spec 13688 489 13689
spec 13681 127 13690
refl 13674
law 13692
subst 13677 13673 13631 13691 13693
+ 13647 1
+ 17 13678
= 13695 13696
+ 127 8
= 174 13698
all 13699
spec 23 5 2084
spec 13700 13638 13701
spec 13697 127 13702
subst 13672 13674 13632 13694 13703
refl 13667
law 13705
subst 13671 13666 13632 13704 13706
+ 13648 1
+ 1091 13695
= 13708 13709
+ 6601 5
+ 13711 1
+ 6601 8
= 13712 13713
all 13714
spec 23 4418 2084
spec 13715 13639 13716
spec 13710 127 13717
subst 13665 13667 13633 13707 13718
refl 13660
law 13720
subst 13664 13659 13633 13719 13721
+ 13649 1
+ 13644 13708
= 13723 13724
* 17 13682
+ 13726 5
+ 13727 1
+ 13726 8
= 13728 13729
all 13730
spec 23 13628 2084
spec 13731 13640 13732
spec 13725 127 13733
subst 13658 13660 13634 13722 13734
refl 13654
law 13736
subst 13657 13653 13634 13735 13737
+ 13650 1
+ 5 13723
= 13739 13740
spec 23 1 2084
spec 22 13641 13742
spec 13741 127 13743
subst 13652 13654 13635 13738 13744
= 13609 5793
= 13608 1
+ 4185 488
+ 51 13748
* 13 13749
+ 4247 769
+ 51 13751
* 7293 13752
= 13753 1
+ 13628 4418
+ 1 13755
+ 13756 13639
+ 13644 1091
+ 5 13758
+ 13759 13647
= 13760 1
+ 13755 13639
+ 1 13762
+ 13758 13647
+ 5 13764
= 13765 8
+ 13758 1
+ 13644 13670
= 13767 13768
spec 13731 4418 13732
spec 13769 13639 13770
refl 13763
law 13772
subst 13766 13762 13641 13771 13773
+ 13759 1
+ 5 13767
= 13775 13776
spec 22 13755 13742
spec 13777 13639 13778
subst 13761 13763 13642 13774 13779
* 1 13749
* 5 13749
+ 13781 13782
* 5 13752
* 17 13752
+ 13784 13785
= 13786 1
+ 13756 13782
+ 13759 13785
= 13789 13775
= 13785 1
* 5 13748
+ 1962 13792
* 17 13751
+ 3952 13794
= 13795 1
+ 5 13792
+ 17 13794
= 13798 25
+ 4247 1
* 17 13800
+ 13645 70
= 13801 13802
* 127 8
+ 163 430
= 13804 13805
all 13806
spec 74 5 2084
spec 13807 4185 13808
spec 13803 488 13809
refl 13797
law 13811
subst 13799 13792 13638 13810 13812
+ 1 13794
= 13795 13814
refl 13793
law 13816
subst 13815 1962 5 8751 13817
subst 13796 13797 13639 13813 13818
* 17 389
+ 3952 70
= 13820 13821
spec 13807 51 13808
spec 13822 13748 13823
subst 13791 13793 13639 13819 13824
refl 13788
law 13826
subst 13790 13782 13639 13825 13827
+ 1 13785
= 13786 13829
= 13784 1
* 1 13748
+ 52 13832
* 5 13751
+ 1962 13834
= 13835 1
+ 1 13832
+ 5 13834
= 13838 8
* 5 13800
+ 13644 59
= 13840 13841
spec 74 1 2084
spec 73 4185 13843
spec 13842 488 13844
refl 13837
law 13846
subst 13839 13832 13755 13845 13847
+ 1 13834
= 13835 13849
spec 53 1 2084
refl 13833
law 13852
subst 13850 52 1 13851 13853
subst 13836 13837 13756 13848 13854
* 5 389
+ 1962 59
= 13856 13857
spec 73 51 13843
spec 13858 13748 13859
subst 13831 13833 13756 13855 13860
refl 13783
law 13862
subst 13830 13781 13756 13861 13863
subst 13787 13788 13757 13828 13864
* 7293 1
+ 59 70
= 13866 13867
spec 80 1 2084
spec 79 5 13869
spec 13868 13749 13870
subst 13754 13783 13757 13865 13871
subst 13754 13757 13642 13780 13872
* 13 11882
* 7293 11909
= 13875 13866
= 11909 1
+ 13748 51
+ 13751 51
= 13879 1
+ 51 488
+ 4185 13881
+ 4247 389
+ 51 13800
= 13883 13884
+ 13682 8
+ 13682 1
+ 5 13887
= 13886 13888
all 13889
spec 34 4185 2084
spec 13890 51 13891
spec 13885 488 13892
+ 4185 9080
+ 769 51
+ 4247 13895
= 13896 13800
spec 6953 51 6954
refl 13894
law 13899
subst 13897 9080 13881 13898 13900
+ 13751 1
+ 4247 5669
= 13902 13903
+ 13682 5
+ 13905 1
= 13906 13886
all 13907
spec 23 4185 2084
spec 13908 488 13909
spec 13904 51 13910
subst 13880 13894 13882 13901 13911
subst 13880 13882 13749 13893 13912
s 13748
= 1 13879
+ 13748 0
s 13916
+ 13751 0
s 13918
= 13919 208
add0 13748
law 13921
refl 13917
law 13923
subst 13920 13916 13748 13922 13924
addS 13748 0
law 13926
subst 13880 13917 13914 13925 13927
refl 13878
law 13929
subst 13915 13878 13914 13928 13930
= 11909 208
= 11908 1
* 9066 488
* 13881 769
= 13935 1
+ 488 4185
spec 6953 4185 6954
+ 13288 4185
* 51 769
+ 13940 4247
+ 1 4247
= 13941 13942
spec 56 488 2084
refl 13939
law 13945
subst 13943 13288 488 13944 13946
* 13881 1
+ 55 1549
= 13948 13949
+ 51 5
* 13951 1
+ 55 59
= 13952 13953
all 13954
spec 80 51 2084
spec 13955 142 13956
spec 13950 488 13957
subst 13936 13939 13937 13947 13958
subst 13936 13937 13748 13938 13959
= 11908 6488
= 817 1
= 1 9080
= 9080 1
+ 142 0
s 13965
= 8664 208
add0 142
law 13968
refl 13966
law 13970
subst 13967 13965 142 13969 13971
addS 142 0
law 13973
subst 13964 13966 815 13972 13974
refl 9078
law 13976
subst 13963 9078 815 13975 13977
subst 13962 9078 9066 9083 13978
refl 11881
law 13980
subst 13961 815 9066 13979 13981
subst 13933 13934 13748 13960 13982
refl 11882
law 13984
subst 13932 11881 13748 13983 13985
subst 13877 13914 13878 13931 13986
subst 13877 13878 13749 13913 13987
refl 13874
law 13989
subst 13876 11882 13749 13988 13990
= 13608 11914
refl 13604
law 13993
subst 13992 8 13 7315 13994
subst 13747 13874 13750 13991 13995
subst 13747 13750 13642 13873 13996
refl 13605
law 13998
subst 13746 13604 13642 13997 13999
subst 13637 13643 13635 13745 14000
subst 13636 13605 13635 14001 13999
+ 13632 13756
+ 6462 142
+ 13645 14004
+ 17 14005
+ 14006 13759
= 14007 1
+ 4418 13631
+ 13628 14009
+ 1 14010
+ 5 14011
+ 1091 14005
+ 13644 14013
+ 5 14014
+ 17 14015
= 14016 1
+ 5 14010
+ 1 14018
+ 17 14014
+ 5 14020
= 14021 8
= 14020 1
+ 5 14009
+ 13628 14024
+ 17 14013
+ 13644 14026
= 14027 13663
+ 17 13670
+ 1091 25
= 14029 14030
+ 5 128
= 13698 14032
all 14033
spec 34 5 2084
spec 14034 4418 14035
spec 14031 13631 14036
refl 14025
law 14038
subst 14028 14024 13633 14037 14039
+ 17 13663
+ 13644 25
= 14041 14042
spec 14034 13628 14035
spec 14043 14009 14044
subst 14023 14025 13634 14040 14045
refl 14019
law 14047
subst 14022 14018 13634 14046 14048
spec 14034 1 14035
spec 32 14010 14050
subst 14017 14019 13635 14049 14051
+ 13631 13756
+ 5 14053
+ 14005 13759
+ 17 14055
= 14056 25
= 14055 1
+ 4418 13630
+ 13628 14059
+ 1 14060
+ 13629 14061
+ 1091 14004
+ 13644 14063
+ 5 14064
+ 13645 14065
= 14066 1
+ 13629 14060
+ 1 14068
+ 13645 14064
+ 5 14070
= 14071 8
= 14070 1
+ 13629 14059
+ 13628 14074
+ 13645 14063
+ 13644 14076
= 14077 13663
+ 13645 13670
+ 13645 1
+ 1091 14080
= 14079 14081
+ 13683 1
+ 5 14083
= 13686 14084
all 14085
spec 34 13629 2084
spec 14086 4418 14087
spec 14082 13630 14088
refl 14075
law 14090
subst 14078 14074 14009 14089 14091
+ 13645 13663
+ 13644 14080
= 14093 14094
spec 14086 13628 14087
spec 14095 14059 14096
subst 14073 14075 14010 14092 14097
refl 14069
law 14099
subst 14072 14068 14010 14098 14100
+ 13645 8
+ 5 14080
= 14102 14103
spec 14086 1 14087
spec 14104 14060 14105
subst 14067 14069 14011 14101 14106
+ 13630 13756
+ 13629 14108
+ 14004 13759
+ 13645 14110
= 14111 14080
= 14110 1
+ 4418 127
+ 13628 14114
+ 1 14115
+ 489 14116
+ 1091 142
+ 13644 14118
+ 5 14119
+ 6462 14120
= 14121 1
+ 489 14115
+ 1 14123
+ 6462 14119
+ 5 14125
= 14126 8
= 14125 1
+ 489 14114
+ 13628 14129
+ 6462 14118
+ 13644 14131
= 14132 13663
+ 6462 13670
+ 1091 13679
= 14134 14135
+ 3685 8
+ 3685 1
+ 5 14138
= 14137 14139
all 14140
spec 34 489 2084
spec 14141 4418 14142
spec 14136 127 14143
refl 14130
law 14145
subst 14133 14129 14059 14144 14146
+ 6462 13663
+ 13644 13679
= 14148 14149
spec 14141 13628 14142
spec 14150 14114 14151
subst 14128 14130 14060 14147 14152
refl 14124
law 14154
subst 14127 14123 14060 14153 14155
+ 6462 8
+ 5 13679
= 14157 14158
spec 14141 1 14142
spec 14159 14115 14160
subst 14122 14124 14061 14156 14161
+ 127 13756
+ 489 14163
+ 142 13759
+ 6462 14165
= 14166 13679
= 14165 1
+ 127 13755
+ 1 14169
+ 142 13758
+ 5 14171
= 14172 8
= 14171 1
+ 127 4418
+ 13628 14175
+ 142 1091
+ 13644 14177
= 14178 13663
spec 6470 4418 6471
refl 14176
law 14181
subst 14179 14175 14114 14180 14182
+ 142 13663
+ 13644 143
= 14184 14185
+ 488 8
+ 5 5664
= 14187 14188
all 14189
spec 34 127 2084
spec 14190 13628 14191
spec 14186 4418 14192
subst 14174 14176 14115 14183 14193
refl 14170
law 14195
subst 14173 14169 14115 14194 14196
spec 14190 1 14191
spec 9073 13755 14198
subst 14168 14170 14116 14197 14199
refl 14164
law 14201
subst 14167 14163 14116 14200 14202
+ 14004 1
+ 6462 143
= 14204 14205
+ 3685 5
+ 14207 1
= 14208 14137
all 14209
spec 23 489 2084
spec 14210 127 14211
spec 14206 13756 14212
subst 14113 14164 14117 14203 14213
subst 14113 14117 14061 14162 14214
refl 14109
law 14216
subst 14112 14108 14061 14215 14217
+ 14005 1
+ 13645 14204
= 14219 14220
spec 13688 13630 13689
spec 14221 13756 14222
subst 14058 14109 14062 14218 14223
subst 14058 14062 14011 14107 14224
refl 14054
law 14226
subst 14057 14053 14011 14225 14227
+ 14006 1
+ 17 14219
= 14229 14230
spec 13700 13631 13701
spec 14231 13756 14232
subst 14008 14054 14012 14228 14233
subst 14008 14012 13635 14052 14234
+ 13632 12456
+ 14006 13620
= 14237 14229
= 13620 1
* 13749 1
* 13752 5
= 14241 1
* 13748 1
+ 55 14243
* 13751 5
+ 454 14245
= 14246 1
+ 1 14243
+ 5 14245
= 14249 8
= 14245 1
+ 4471 1549
* 4247 5
+ 14253 4261
= 14254 1
+ 13628 1549
+ 13644 4261
= 14257 13663
= 2563 6488
spec 66 488 2084
spec 14259 1 14260
refl 14256
law 14262
subst 14258 1549 4418 14261 14263
= 14254 7614
= 14253 1
* 142 4418
* 488 1091
= 14268 1
* 4444 488
* 489 1
* 5 1549
= 14271 14272
spec 85 142 4541
spec 14273 488 14274
* 1582 488
* 1547 769
= 14277 6488
spec 4419 1 4420
refl 14276
law 14280
subst 14278 1582 4444 14279 14281
= 1 14277
* 4261 1
* 769 59
= 14284 14285
all 14286
spec 86 142 2084
spec 14287 1 14288
spec 4456 488 14289
subst 14283 14276 14267 14290 14281
subst 14269 14276 14270 14282 14291
subst 14269 14270 13628 14275 14292
* 488 4261
= 14294 1549
refl 4472
law 14296
subst 14295 1549 4418 14261 14297
* 4247 1
* 488 2563
= 14299 14300
spec 14287 488 14288
spec 14301 1 14302
subst 14266 4472 14267 14298 14303
subst 14266 14267 13628 14293 14304
refl 14252
law 14306
subst 14265 4471 13628 14305 14307
subst 14255 14256 13755 14264 14308
* 13751 1
+ 14299 2563
= 14310 14311
* 13905 1
* 13682 1
+ 14314 59
= 14313 14315
all 14316
spec 80 4185 2084
spec 14317 488 14318
spec 14312 1 14319
subst 14251 14252 13755 14309 14320
refl 14248
law 14322
subst 14250 14243 13755 14321 14323
+ 1 14245
= 14246 14325
refl 14244
law 14327
subst 14326 55 1 8025 14328
subst 14247 14248 13756 14324 14329
* 13752 1
+ 55 14310
= 14331 14332
spec 13955 13748 13956
spec 14333 1 14334
subst 14242 14244 13756 14330 14335
= 13620 64
subst 14337 11882 13749 13988 13623
subst 14239 14240 13756 14336 14338
refl 14236
law 14340
subst 14238 12456 13756 14339 14341
+ 1 13620
= 13626 14343
= 13617 1
= 13617 5793
= 13616 1
= 13616 70
refl 13611
law 14349
subst 14348 11882 13749 13988 14350
subst 14347 13782 13639 13825 14351
refl 13612
law 14353
subst 14346 13611 13639 14352 14354
subst 14345 13666 13632 13704 14355
+ 13612 12456
refl 14357
law 14358
subst 14344 13612 13632 14356 14359
subst 13627 14236 14003 14342 14360
subst 13627 14003 13635 14235 14361
subst 13627 13635 13605 14002 14362
subst 13619 12456 17 13625 14363
subst 13610 13612 769 13615 14364
mp 13606 13607 14365
intro 14366
mp 13603 2084 14367
intro 14368
gen 14369
mp 13597 2084 14370
intro 14371
dne 14372
mp 13594 2084 14373
intro 14374
gen 14375
mp 726 13589 14376
intro 14377
dne 14378
mp 740 13583 14379
intro 14380
intro 14381
intro 14382
gen 14383
gen 14384
gen 14385
gen 14386
gen 14387
mp 750 13576 14388
intro 14389
* 920 1677
+ 127 14391
= 14392 1
* 1 1937
* 127 127
* 17 14395
* 1 14396
+ 17 1817
+ 5 14398
+ 14397 14399
+ 4524 14400
+ 14394 14401
+ 64 14402
* 5 1677
+ 14404 127
* 14405 815
+ 14406 17
= 1 14407
= 14407 1
+ 14397 14398
+ 4524 14410
+ 14394 14411
+ 64 14412
+ 14413 5
* 5 1812
* 142 142
* 127 14416
* 5 14417
+ 127 3893
+ 14418 14419
+ 4423 14420
+ 14415 14421
+ 3921 14422
+ 14423 17
= 14424 1
+ 14412 5
+ 64 14426
+ 14422 17
+ 3921 14428
+ 3921 1
= 14429 14430
= 14428 1
+ 14411 5
+ 14394 14433
+ 14421 17
+ 14415 14435
+ 14415 1
= 14436 14437
= 14435 1
+ 14410 5
+ 4524 14440
+ 14420 17
+ 4423 14442
+ 4423 1
= 14443 14444
= 14442 1
+ 14398 5
+ 14397 14447
+ 14419 17
+ 14418 14449
+ 14418 1
= 14450 14451
= 14449 1
+ 5 1817
+ 17 14454
+ 127 25
+ 17 128
= 14456 14457
spec 9074 5 9075
spec 14458 1817 14459
+ 1817 5
+ 17 14461
+ 3893 17
+ 127 14463
= 14464 128
+ 3893 1
+ 1 3893
= 14466 14467
spec 15 1817 2084
spec 14468 5 14469
refl 14462
law 14471
subst 14465 14461 14454 14470 14472
+ 14419 1
+ 127 14466
= 14474 14475
spec 9091 1817 9092
spec 14476 5 14477
subst 14453 14462 14455 14473 14478
subst 14453 14455 14399 14460 14479
refl 14448
law 14481
subst 14452 14447 14399 14480 14482
+ 14420 1
+ 14418 14474
= 14484 14485
* 488 488
* 142 14487
* 17 14488
+ 14489 5
+ 14490 1
+ 14489 8
= 14491 14492
all 14493
spec 23 14397 2084
spec 14494 14398 14495
spec 14486 5 14496
subst 14446 14448 14400 14483 14497
refl 14441
law 14499
subst 14445 14440 14400 14498 14500
+ 14421 1
+ 4423 14484
= 14502 14503
* 17 4185
+ 14505 5
+ 14506 1
+ 14505 8
= 14507 14508
all 14509
spec 23 4524 2084
spec 14510 14410 14511
spec 14504 5 14512
subst 14439 14441 14401 14501 14513
refl 14434
law 14515
subst 14438 14433 14401 14514 14516
+ 14422 1
+ 14415 14502
= 14518 14519
* 17 1051
+ 14521 5
+ 14522 1
+ 14521 8
= 14523 14524
all 14525
spec 23 14394 2084
spec 14526 14411 14527
spec 14520 5 14528
subst 14432 14434 14402 14517 14529
refl 14427
law 14531
subst 14431 14426 14402 14530 14532
+ 14423 1
+ 3921 14518
= 14534 14535
+ 14461 1
+ 1817 8
= 14537 14538
all 14539
spec 23 64 2084
spec 14540 14412 14541
spec 14536 5 14542
subst 14425 14427 14403 14533 14543
= 14407 42
= 14406 1
+ 4524 17
+ 64 14547
* 14548 9021
+ 4423 127
+ 3921 14550
* 14551 9066
= 14552 1
+ 64 14394
+ 14554 14411
+ 3921 14415
+ 14556 1
+ 3921 14437
= 14557 14558
spec 14540 14394 14541
spec 14559 14411 14560
* 64 9021
* 14547 9021
+ 14562 14563
* 3921 9066
* 14550 9066
+ 14565 14566
= 14567 1
+ 14554 14563
+ 14556 14566
= 14570 14557
= 14566 1
+ 4524 14397
+ 14573 14398
+ 4423 14418
+ 14575 1
+ 4423 14451
= 14576 14577
spec 14510 14397 14511
spec 14578 14398 14579
* 4524 9021
* 17 9021
+ 14581 14582
* 4423 9066
* 127 9066
+ 14584 14585
= 14586 1
+ 14573 14582
+ 14575 14585
= 14589 14576
= 14585 1
+ 3952 1817
+ 3178 3893
= 14593 14467
refl 14592
law 14595
subst 14594 3952 17 3953 14596
* 127 389
+ 3178 430
= 14598 14599
* 142 8
+ 1580 1582
= 14601 14602
all 14603
spec 74 17 2084
spec 14604 51 14605
spec 14600 127 14606
subst 14591 14592 14398 14597 14607
refl 14588
law 14609
subst 14590 14582 14398 14608 14610
+ 1 14585
= 14586 14612
= 14584 1
* 4524 51
* 4524 127
+ 14615 14616
* 4423 51
* 4423 142
+ 14618 14619
= 14620 1
+ 4524 14616
+ 4423 14619
= 14623 14444
= 14619 1
* 1817 127
* 1 14626
* 3893 142
* 5 14628
= 14629 59
spec 4593 127 4594
refl 14627
law 14632
subst 14630 14626 14396 14631 14633
* 4423 1
* 5 4591
= 14635 14636
spec 85 1817 4541
spec 14637 127 14638
subst 14625 14627 14397 14634 14639
refl 14622
law 14641
subst 14624 14616 14397 14640 14642
+ 1 14619
= 14620 14644
spec 53 4524 2084
refl 14617
law 14647
subst 14645 14615 4524 14646 14648
subst 14621 14622 14573 14643 14649
* 4423 389
+ 14618 14635
= 14651 14652
* 14505 8
* 14505 5
* 14505 1
+ 14655 14656
= 14654 14657
all 14658
spec 74 4524 2084
spec 14659 51 14660
spec 14653 127 14661
subst 14614 14617 14573 14650 14662
refl 14583
law 14664
subst 14613 14581 14573 14663 14665
subst 14587 14588 14574 14611 14666
* 14550 1
+ 14635 430
= 14668 14669
* 14506 1
+ 14656 59
= 14671 14672
all 14673
spec 80 4524 2084
spec 14674 17 14675
spec 14670 9021 14676
subst 14572 14583 14574 14667 14677
subst 14572 14574 14411 14580 14678
refl 14569
law 14680
subst 14571 14563 14411 14679 14681
+ 1 14566
= 14567 14683
= 14565 1
* 64 51
* 64 127
+ 14686 14687
* 3921 51
* 3921 142
+ 14689 14690
= 14691 1
+ 64 14687
+ 3921 14690
= 14694 14430
* 3921 1
* 5 70
= 14696 14697
spec 85 5 4541
spec 14698 127 14699
refl 14693
law 14701
subst 14695 14687 14394 14700 14702
+ 1 14690
= 14691 14704
spec 53 64 2084
refl 14688
law 14707
subst 14705 14686 64 14706 14708
subst 14692 14693 14554 14703 14709
* 3921 389
+ 14689 14696
= 14711 14712
* 1817 8
* 1817 5
+ 14715 4563
= 14714 14716
all 14717
spec 74 64 2084
spec 14718 51 14719
spec 14713 127 14720
subst 14685 14688 14554 14710 14721
refl 14564
law 14723
subst 14684 14562 14554 14722 14724
subst 14568 14569 14555 14682 14725
* 14551 1
+ 14696 14668
= 14727 14728
* 14461 1
+ 4563 59
= 14730 14731
all 14732
spec 80 64 2084
spec 14733 14547 14734
spec 14729 9021 14735
subst 14553 14564 14555 14726 14736
subst 14553 14555 14413 14561 14737
* 14548 568
* 14551 815
= 14740 14727
= 815 1
spec 6470 51 6471
= 1 9078
= 9078 1
= 13966 208
refl 9045
law 14747
subst 14746 5145 127 5147 14748
addS 127 0
law 14750
subst 14745 9045 568 14749 14751
refl 9041
law 14753
subst 14744 9041 568 14752 14754
subst 14742 9041 9021 14743 14755
refl 14739
law 14757
subst 14741 568 9021 14756 14758
* 1 815
= 14406 14760
= 14405 1
+ 64 4524
+ 14763 17
+ 3921 4423
+ 14765 1
+ 3921 14444
= 14766 14767
spec 14540 4524 14541
spec 14768 17 14769
= 14405 6881
= 14404 1
* 1 14454
* 5 25
+ 3921 59
= 14774 14775
spec 73 5 13843
spec 14776 1817 14777
= 14404 59
= 1677 1
= 1677 42
refl 706
law 14782
subst 14781 618 1817 4533 14783
subst 14780 14461 14454 14470 14784
refl 709
law 14786
subst 14779 706 14454 14785 14787
subst 14772 14773 14763 14778 14788
refl 710
law 14790
subst 14771 709 14763 14789 14791
subst 14762 14764 14548 14770 14792
refl 711
law 14794
subst 14761 710 14548 14793 14795
subst 14546 14739 14549 14759 14796
subst 14546 14549 14413 14738 14797
refl 712
law 14799
subst 14545 711 14413 14798 14800
subst 14409 14414 14403 14544 14801
subst 14408 712 14403 14802 14800
+ 14397 14454
+ 4524 14804
+ 14394 14805
+ 64 14806
+ 17 14807
+ 17 3893
+ 14418 14809
+ 4423 14810
+ 14415 14811
+ 3921 14812
+ 127 14813
= 14814 1
+ 17 14806
+ 64 14816
+ 127 14812
+ 3921 14818
= 14819 14430
= 14818 1
+ 17 14805
+ 14394 14822
+ 127 14811
+ 14415 14824
= 14825 14437
= 14824 1
+ 17 14804
+ 4524 14828
+ 127 14810
+ 4423 14830
= 14831 14444
= 14830 1
+ 14397 14455
+ 127 14809
+ 14418 14835
= 14836 14451
refl 14834
law 14838
subst 14837 14455 14399 14460 14839
+ 127 14451
+ 14418 128
= 14841 14842
spec 9074 14397 9075
spec 14843 14454 14844
subst 14833 14834 14400 14840 14845
refl 14829
law 14847
subst 14832 14828 14400 14846 14848
+ 127 14444
+ 4423 128
= 14850 14851
spec 9074 4524 9075
spec 14852 14804 14853
subst 14827 14829 14401 14849 14854
refl 14823
law 14856
subst 14826 14822 14401 14855 14857
+ 127 14437
+ 14415 128
= 14859 14860
spec 9074 14394 9075
spec 14861 14805 14862
subst 14821 14823 14402 14858 14863
refl 14817
law 14865
subst 14820 14816 14402 14864 14866
+ 127 14430
+ 3921 128
= 14868 14869
spec 9074 64 9075
spec 14870 14806 14871
subst 14815 14817 14403 14867 14872
= 14392 128
= 14391 1
+ 1 1211
+ 51 14876
* 14877 14454
+ 5 3279
+ 51 14879
* 14880 14809
= 14881 1
+ 14394 14573
+ 64 14883
+ 14454 14884
+ 14415 14575
+ 3921 14886
+ 14809 14887
= 14888 1
+ 14397 1817
+ 4524 14890
+ 14394 14891
+ 64 14892
+ 5 14893
+ 14418 3893
+ 4423 14895
+ 14415 14896
+ 3921 14897
+ 17 14898
= 14899 1
+ 5 14892
+ 64 14901
+ 17 14897
+ 3921 14903
= 14904 14430
= 14903 1
+ 5 14891
+ 14394 14907
+ 17 14896
+ 14415 14909
= 14910 14437
= 14909 1
+ 5 14890
+ 4524 14913
+ 17 14895
+ 4423 14915
= 14916 14444
+ 17 14451
+ 14418 25
= 14918 14919
spec 14034 14397 14035
spec 14920 1817 14921
refl 14914
law 14923
subst 14917 14913 14804 14922 14924
+ 17 14444
+ 4423 25
= 14926 14927
spec 14034 4524 14035
spec 14928 14890 14929
subst 14912 14914 14805 14925 14930
refl 14908
law 14932
subst 14911 14907 14805 14931 14933
+ 17 14437
+ 14415 25
= 14935 14936
spec 14034 14394 14035
spec 14937 14891 14938
subst 14906 14908 14806 14934 14939
refl 14902
law 14941
subst 14905 14901 14806 14940 14942
+ 17 14430
+ 3921 25
= 14944 14945
spec 14034 64 14035
spec 14946 14892 14947
subst 14900 14902 14807 14943 14948
+ 1817 14884
+ 5 14950
+ 3893 14887
+ 17 14952
= 14953 25
= 14952 1
+ 1817 14883
+ 64 14956
+ 3893 14886
+ 3921 14958
= 14959 14430
= 14958 1
+ 1817 14573
+ 14394 14962
+ 3893 14575
+ 14415 14964
= 14965 14437
= 14964 1
+ 1817 14397
+ 4524 14968
+ 3893 14418
+ 4423 14970
= 14971 14444
spec 14468 14397 14469
refl 14969
law 14974
subst 14972 14968 14890 14973 14975
+ 3893 14444
+ 4423 14466
= 14977 14978
+ 4185 8
+ 4185 1
+ 5 14981
= 14980 14982
all 14983
spec 34 1817 2084
spec 14984 4524 14985
spec 14979 14397 14986
subst 14967 14969 14891 14976 14987
refl 14963
law 14989
subst 14966 14962 14891 14988 14990
+ 3893 14437
+ 14415 14466
= 14992 14993
spec 14984 14394 14985
spec 14994 14573 14995
subst 14961 14963 14892 14991 14996
refl 14957
law 14998
subst 14960 14956 14892 14997 14999
+ 3893 14430
+ 3921 14466
= 15001 15002
spec 14984 64 14985
spec 15003 14883 15004
subst 14955 14957 14893 15000 15005
refl 14951
law 15007
subst 14954 14950 14893 15006 15008
+ 14809 1
+ 17 14466
= 15010 15011
spec 13700 1817 13701
spec 15012 14884 15013
subst 14889 14951 14894 15009 15014
subst 14889 14894 14807 14949 15015
* 51 14454
* 14876 14454
+ 15017 15018
* 51 14809
* 14879 14809
+ 15020 15021
= 15022 1
+ 14454 15018
+ 14809 15021
= 15025 15010
= 15021 1
+ 14394 14397
+ 14763 15028
+ 14415 14418
+ 14765 15030
= 15031 1
+ 4524 15028
+ 64 15033
+ 4423 15030
+ 3921 15035
= 15036 14430
+ 4423 14437
+ 14415 14444
= 15038 15039
+ 14505 1
+ 5 15041
= 14508 15042
all 15043
spec 34 4524 2084
spec 15044 14394 15045
spec 15040 14397 15046
refl 15034
law 15048
subst 15037 15033 14883 15047 15049
spec 14768 15028 14769
subst 15032 15034 14884 15050 15051
* 1211 14454
+ 14773 15053
* 5 14809
* 3279 14809
+ 15055 15056
= 15057 1
+ 14763 15053
+ 14765 15056
= 15060 14766
= 15056 1
* 1211 5
* 1211 1817
+ 15063 15064
* 3279 17
* 3279 3893
+ 15066 15067
= 15068 1
+ 14394 15064
+ 14415 15067
= 15071 14437
= 15067 1
* 127 1817
* 1 15074
* 142 3893
* 5 15076
= 15077 59
= 15076 1
* 618 127
* 1676 142
= 15081 4444
refl 15080
law 15083
subst 15082 618 1817 4533 15084
= 1 15081
* 142 430
= 4511 15087
spec 4457 17 4458
spec 15088 127 15089
subst 15086 15080 15074 15090 15084
subst 15079 15080 14626 15085 15091
subst 15079 14626 14396 14631 15092
refl 15075
law 15094
subst 15078 15074 14396 15093 15095
spec 4540 1817 4542
subst 15073 15075 14397 15096 15097
refl 15070
law 15099
subst 15072 15064 14397 15098 15100
+ 1 15067
= 15068 15102
= 15066 1
* 1 163
* 5 161
= 15106 59
refl 15105
law 15108
subst 15107 163 1937 4447 15109
spec 4540 5 4542
subst 15104 15105 14394 15110 15111
refl 15065
law 15113
subst 15103 15063 14394 15112 15114
subst 15069 15070 15028 15101 15115
* 3279 25
+ 15066 4538
= 15117 15118
* 1807 8
* 1807 5
* 1807 1
+ 15121 15122
= 15120 15123
all 15124
spec 74 1211 2084
spec 15125 5 15126
spec 15119 1817 15127
subst 15062 15065 15028 15116 15128
refl 15059
law 15130
subst 15061 15053 15028 15129 15131
+ 1 15056
= 15057 15133
refl 15054
law 15135
subst 15134 14773 14763 14778 15136
subst 15058 15059 15029 15132 15137
* 14879 1
+ 59 4538
= 15139 15140
spec 79 1211 13869
spec 15141 14454 15142
subst 15027 15054 15029 15138 15143
subst 15027 15029 14884 15052 15144
refl 15024
law 15146
subst 15026 15018 14884 15145 15147
+ 1 15021
= 15022 15149
= 15020 1
* 51 1817
+ 454 15152
* 51 3893
+ 9627 15154
= 15155 1
+ 5 15152
+ 17 15154
= 15158 25
spec 56 1817 2084
refl 15157
law 15161
subst 15159 15152 1817 15160 15162
+ 1 15154
= 15155 15164
spec 56 5 2084
refl 15153
law 15167
subst 15165 454 5 15166 15168
subst 15156 15157 14454 15163 15169
* 51 25
+ 9627 55
= 15171 15172
* 51 8
+ 454 55
= 15174 15175
all 15176
spec 74 51 2084
spec 15177 5 15178
spec 15173 1817 15179
subst 15151 15153 14454 15170 15180
refl 15019
law 15182
subst 15150 15017 14454 15181 15183
subst 15023 15024 14885 15148 15184
* 14880 1
+ 55 15139
= 15186 15187
spec 13955 14876 13956
spec 15188 14454 15189
subst 14882 15019 14885 15185 15190
subst 14882 14885 14807 15016 15191
* 14877 706
* 14880 1677
= 15194 15186
refl 15193
law 15196
subst 15195 706 14454 14785 15197
* 1 1677
= 14391 15199
= 920 1
+ 14876 51
+ 14879 51
= 15203 1
+ 51 1211
+ 1 15205
+ 5 389
+ 51 8
= 15207 15208
spec 34 1 2084
spec 33 51 15210
spec 15209 1211 15211
+ 1211 51
+ 1 15213
+ 3279 51
+ 5 15215
= 15216 8
+ 3279 1
+ 1 3279
= 15218 15219
spec 15 1211 2084
spec 15220 51 15221
refl 15214
law 15223
subst 15217 15213 15205 15222 15224
+ 14879 1
+ 5 15218
= 15226 15227
spec 22 1211 13742
spec 15228 51 15229
subst 15204 15214 15206 15225 15230
subst 15204 15206 14877 15212 15231
s 14876
= 1 15203
+ 14876 0
s 15235
+ 14879 0
s 15237
= 15238 208
add0 14876
law 15240
refl 15236
law 15242
subst 15239 15235 14876 15241 15243
addS 14876 0
law 15245
subst 15204 15236 15233 15244 15246
refl 15202
law 15248
subst 15234 15202 15233 15247 15249
= 920 208
= 822 1
* 9021 1
* 9066 5
= 15254 1
+ 55 430
+ 454 1580
= 15257 1
+ 1 430
+ 5 1580
= 15260 8
refl 15259
law 15262
subst 15261 430 1211 4547 15263
+ 1 1580
= 15257 15265
refl 15256
law 15267
subst 15266 55 1 8025 15268
subst 15258 15259 14876 15264 15269
* 9066 1
+ 55 1582
= 15271 15272
spec 13955 127 13956
spec 15273 1 15274
subst 15255 15256 14876 15270 15275
= 822 64
refl 573
law 15278
subst 15277 568 9021 14756 15279
subst 15252 15253 14876 15276 15280
refl 705
law 15282
subst 15251 573 14876 15281 15283
subst 15201 15233 15202 15250 15284
subst 15201 15202 14877 15232 15285
refl 707
law 15287
subst 15200 705 14877 15286 15288
subst 14875 15193 14878 15198 15289
subst 14875 14878 14807 15192 15290
refl 708
law 15292
subst 14874 707 14807 15291 15293
subst 14393 14808 14403 14873 15294
subst 14393 14403 712 14803 15295
gen 15296
gen 15297
gen 15298
gen 15299
mp 717 14390 15300
intro 15301
imp 684 13171
all 15303
imp 15304 89
all 15305
imp 15306 89
imp 219 15307
all 15308
spec 15308 1 2084
spec 107 1 2084
mp 107 15310 15311
intro 15312
imp 572 13171
all 15314
imp 15315 89
all 15316
imp 15317 89
imp 252 15318
imp 15308 15319
all 15320
= 7 0
imp 15322 89
all 15323
imp 15324 89
imp 15325 695
all 15326
imp 15327 89
all 15328
imp 15329 89
imp 112 15330
ind 15308
s 5687
* 15333 1
* 474 0
s 15335
= 15334 15336
imp 15337 89
all 15338
imp 15339 89
imp 15325 15340
all 15341
spec 15328 0 2084
spec 196 1 2084
imp 112 201
imp 472 15345
spec 4756 0 4757
spec 15346 1 15347
mp 15325 15348 2084
mp 112 15349 5901
mp 195 15344 15350
intro 15351
dne 15352
intro 15353
gen 15354
mp 15342 15343 15355
intro 15356
intro 15357
mp 15331 15332 15358
spec 12415 5 12416
mp 117 15360 12418
mp 252 15361 2084
mp 219 2084 15362
* 11909 17
s 15364
= 13181 15365
imp 15366 89
all 15367
imp 15368 89
imp 4737 15369
all 15370
imp 15371 89
all 15372
imp 15373 89
* 649 5
= 15375 13375
imp 15376 89
all 15377
imp 15378 89
imp 15379 89
all 15380
* 771 5
= 15382 13386
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
all 15387
imp 15388 89
imp 1644 15389
imp 13322 15390
imp 11907 15391
imp 2608 15392
imp 5677 2093
imp 393 15394
all 15395
* 939 5
s 13411
= 15397 15398
imp 15399 89
all 15400
imp 15401 89
imp 15402 89
all 15403
imp 15404 89
imp 252 15405
imp 4724 15406
imp 15396 15407
imp 2667 15408
all 15409
imp 633 2273
imp 393 15411
all 15412
* 972 5
* 11208 1
s 15415
= 15414 15416
imp 15417 89
all 15418
imp 15419 89
imp 15420 89
all 15421
imp 15422 89
imp 252 15423
imp 644 15424
imp 15413 15425
imp 4865 15426
all 15427
all 15428
spec 665 127 2084
spec 15429 17 15430
spec 15410 17 15431
spec 15393 5 15432
mp 629 15433 2084
mp 640 15434 2084
spec 107 17 2084
mp 4626 15435 15436
mp 994 15437 2084
* 13516 17
s 15439
= 13544 15440
imp 15441 89
all 15442
imp 15443 89
imp 7869 15444
all 15445
imp 15446 89
all 15447
imp 15448 89
= 7 1043
imp 15450 89
all 15451
imp 15452 89
* 12166 1
* 12197 17
s 15455
= 15454 15456
imp 15457 89
all 15458
imp 15459 89
imp 15453 15460
all 15461
imp 15462 89
all 15463
imp 15464 89
* 142 15440
+ 15466 17
* 13516 15467
s 15468
= 13544 15469
imp 15470 89
all 15471
imp 15472 89
imp 7869 15473
all 15474
* 17 13375
+ 15476 1
spec 15463 15477 2084
* 972 1
= 15479 5
imp 15480 89
all 15481
imp 15482 89
s 13620
* 13230 15484
* 127 15484
+ 15486 5
* 11909 15487
s 15488
= 1 15469
* 13516 1
s 15491
* 142 15492
+ 15493 1
* 13516 15494
s 15495
* 13518 15492
= 15496 15497
* 12197 1
s 15499
* 5 15500
+ 15501 1
* 12197 15502
s 15503
* 12197 5
s 15505
* 15506 15500
= 15504 15507
all 15508
spec 676 11909 2084
spec 15509 127 15510
spec 15498 5 15511
refl 15489
law 15513
subst 15490 15489 15485 15512 15514
imp 3795 89
* 13518 15440
= 13544 15517
imp 15518 89
all 15519
imp 15520 89
* 12197 488
s 15522
= 15479 15523
imp 15524 89
all 15525
imp 15526 89
* 15523 5
= 15479 15528
imp 15529 89
all 15530
imp 15531 89
imp 15527 15532
= 13468 17
imp 15534 89
all 15535
imp 15536 89
= 13468 69
imp 15538 89
all 15539
imp 15540 89
imp 15537 15541
all 15542
* 208 769
s 15544
spec 548 15545 2084
spec 15543 13230 15546
spec 15533 15484 15547
= 15454 15523
imp 15549 89
all 15550
imp 15551 89
imp 5201 15552
spec 15553 1 2084
spec 225 1 2084
spec 224 142 15555
spec 246 142 4738
mp 7869 15557 2084
mp 11355 15556 15558
mp 15516 15559 2084
mp 1685 15554 15560
mp 13548 15548 15561
mp 15521 2084 15562
intro 15563
* 12197 127
s 15565
* 15523 15566
= 15454 15567
imp 15568 89
all 15569
imp 15570 89
subst 342 1 142 2084 3076
* 1043 944
s 15573
* 15574 1
= 15575 5
imp 15576 89
all 15577
imp 15578 89
* 15484 13230
= 1 15517
* 13518 1
* 1 13518
= 15582 15583
spec 66 13230 2084
spec 15584 15484 15585
refl 15485
law 15587
subst 15581 15485 15580 15586 15588
* 11178 1
= 15590 15440
imp 15591 89
all 15592
imp 15593 89
= 15575 15566
imp 15595 89
all 15596
imp 15597 89
* 15566 5
= 15575 15599
imp 15600 89
all 15601
imp 15602 89
imp 15598 15603
* 1901 977
s 15605
* 15606 1
= 15607 17
imp 15608 89
all 15609
imp 15610 89
= 15607 69
imp 15612 89
all 15613
imp 15614 89
imp 15611 15615
all 15616
spec 548 11149 2084
spec 15617 15484 15618
spec 15604 13230 15619
* 11149 17
= 15621 15484
spec 15592 17 2084
mp 15622 15623 2084
intro 15624
mp 15594 15620 15625
subst 15579 15580 15485 15589 15626
subst 15571 142 1 15572 15627
mp 15521 2084 15628
intro 15629
mp 15516 15564 15630
intro 15631
dne 15632
subst 15483 15485 15489 15515 15633
intro 15634
gen 15635
mp 15475 15478 15636
intro 15637
mp 15465 2084 15638
intro 15639
gen 15640
mp 15378 2084 15641
intro 15642
dne 15643
mp 15449 2084 15644
intro 15645
gen 15646
mp 15381 15438 15647
intro 15648
dne 15649
mp 15374 2084 15650
intro 15651
gen 15652
mp 15306 15363 15653
intro 15654
dne 15655
intro 15656
intro 15657
gen 15658
mp 15321 15359 15659
mp 15309 15313 15660
intro 15661
intro 15662
gen 15663
gen 15664
mp 704 15302 15665
intro 15666
s 163
* 17 15668
+ 15669 5
* 127 15670
s 15671
= 15672 1
* 17 17
* 5 15674
* 1 15675
+ 3833 3921
+ 15676 15677
+ 51 15678
s 618
* 15680 15668
= 1 15681
= 15681 1
+ 51 3921
+ 51 3833
* 15684 15685
+ 51 1817
+ 51 1937
* 15687 15688
= 15689 1
+ 15676 3921
+ 15685 15691
* 5 14396
+ 15693 1817
+ 15688 15694
= 15695 1
+ 3833 15691
+ 51 15697
+ 1937 15694
+ 51 15699
= 15700 389
+ 15693 1
+ 1937 15702
+ 1937 1
+ 15693 15704
= 15703 15705
+ 1812 8
+ 1812 1
+ 5 15708
= 15707 15709
all 15710
spec 34 3833 2084
spec 15711 15676 15712
spec 15706 3921 15713
refl 15698
law 15715
subst 15701 15697 15678 15714 15716
+ 15688 1
+ 51 15704
= 15718 15719
+ 13951 1
= 15721 15208
all 15722
spec 23 51 2084
spec 15723 3833 15724
spec 15720 15691 15725
subst 15696 15698 15679 15717 15726
* 51 15685
* 3921 15685
+ 15728 15729
* 51 15688
* 1817 15688
+ 15731 15732
= 15733 1
+ 15685 15729
+ 15688 15732
= 15736 15718
= 15732 1
+ 3921 15676
+ 1817 1
+ 1 1817
= 15740 15741
spec 15 3921 2084
spec 15742 15676 15743
* 3921 3833
+ 14689 15745
* 1817 51
* 1817 1937
+ 15747 15748
= 15749 1
+ 3921 15745
+ 1817 15748
= 15752 15740
= 15748 1
* 1 15674
* 5 15755
* 5 14395
* 17 15757
= 15758 1
* 64 15674
spec 14698 15674 14699
* 59 15674
* 69 14395
* 1 14395
= 15763 15764
refl 15762
law 15766
subst 15765 59 64 3836 15767
= 1 15763
spec 4438 1 4439
spec 84 15674 15770
subst 15769 15762 15756 15771 15767
subst 15759 15762 15760 15768 15772
subst 15759 15760 15676 15761 15773
* 17 3833
* 5 15775
* 127 1937
* 17 15777
= 15778 70
= 15777 1
* 3833 17
spec 4570 17 4571
* 70 17
* 163 127
= 15784 1211
refl 15783
law 15786
subst 15785 70 3833 4039 15787
= 1 15784
spec 4437 17 4581
subst 15789 15783 15775 15790 15787
subst 15780 15783 15781 15788 15791
subst 15780 15781 15755 15782 15792
refl 15776
law 15794
subst 15779 15775 15755 15793 15795
spec 6605 3833 6606
subst 15754 15776 15756 15796 15797
subst 15754 15756 15676 15774 15798
refl 15751
law 15800
subst 15753 15745 15676 15799 15801
+ 1 15748
= 15749 15803
spec 53 3921 2084
refl 15746
law 15806
subst 15804 14689 3921 15805 15807
subst 15750 15751 15739 15802 15808
* 1817 389
+ 15747 4563
= 15810 15811
* 3893 8
+ 4425 4591
= 15813 15814
all 15815
spec 74 3921 2084
spec 15816 51 15817
spec 15812 3833 15818
subst 15738 15746 15739 15809 15819
subst 15738 15739 15691 15744 15820
refl 15735
law 15822
subst 15737 15729 15691 15821 15823
+ 1 15732
= 15733 15825
= 15731 1
* 51 3833
+ 3162 15828
* 51 1937
+ 3162 15830
= 15831 1
+ 51 15828
+ 51 15830
= 15834 389
spec 56 3833 2084
refl 15833
law 15837
subst 15835 15828 3833 15836 15838
+ 1 15830
= 15831 15840
refl 15829
law 15842
subst 15841 3162 51 3163 15843
subst 15832 15833 15685 15839 15844
* 51 389
+ 3162 55
= 15846 15847
spec 15177 51 15178
spec 15848 3833 15849
subst 15827 15829 15685 15845 15850
refl 15730
law 15852
subst 15826 15728 15685 15851 15853
subst 15734 15735 15692 15824 15854
* 15687 1
+ 55 4563
= 15856 15857
spec 13955 3921 13956
spec 15858 15685 15859
subst 15690 15730 15692 15855 15860
subst 15690 15692 15679 15727 15861
* 15684 667
* 15687 15668
= 15864 15856
= 15668 1
+ 3833 51
+ 1 1937
= 15704 15868
spec 15 3833 2084
spec 15869 51 15870
s 3833
+ 1937 51
= 1 15873
= 15873 1
+ 3833 0
s 15876
+ 1937 0
s 15878
= 15879 208
add0 3833
law 15881
refl 15877
law 15883
subst 15880 15876 3833 15882 15884
addS 3833 0
law 15886
subst 15875 15877 15872 15885 15887
refl 15867
law 15889
subst 15874 15867 15872 15888 15890
= 15668 208
refl 667
law 15893
subst 15892 70 3833 4039 15894
subst 15866 15872 15867 15891 15895
subst 15866 15867 15685 15871 15896
refl 15863
law 15898
subst 15865 667 15685 15897 15899
* 1 15668
= 15681 15901
= 15680 1
+ 3921 51
spec 15742 51 15743
s 3921
+ 1817 51
= 1 15907
= 15907 1
+ 3921 0
s 15910
+ 1817 0
s 15912
= 15913 208
add0 3921
law 15915
refl 15911
law 15917
subst 15914 15910 3921 15916 15918
addS 3921 0
law 15920
subst 15909 15911 15906 15919 15921
refl 15904
law 15923
subst 15908 15904 15906 15922 15924
= 15680 208
refl 672
law 15927
subst 15926 69 3921 3924 15928
subst 15903 15906 15904 15925 15929
subst 15903 15904 15684 15905 15930
refl 673
law 15932
subst 15902 672 15684 15931 15933
subst 15683 15863 15686 15900 15934
subst 15683 15686 15679 15862 15935
subst 15682 673 15679 15936 15933
+ 15678 51
+ 1937 1817
+ 15693 15939
+ 15940 51
= 15941 1
+ 51 15677
+ 15676 15943
+ 15693 389
+ 51 15702
= 15945 15946
* 17 14417
+ 15948 8
+ 15948 1
+ 5 15950
= 15949 15951
all 15952
spec 34 15676 2084
spec 15953 51 15954
spec 15947 15677 15955
+ 15677 51
+ 15676 15957
+ 15939 51
+ 15693 15959
= 15960 15702
= 15959 1
+ 3833 15684
+ 1937 389
= 15964 15719
spec 15711 51 15712
spec 15965 3921 15966
+ 3833 15904
+ 1937 15907
= 15969 15704
refl 15968
law 15971
subst 15970 15904 15684 15905 15972
+ 15939 1
+ 1937 15740
= 15974 15975
+ 1812 5
+ 15977 1
= 15978 15707
all 15979
spec 23 3833 2084
spec 15980 3921 15981
spec 15976 51 15982
subst 15962 15968 15963 15973 15983
subst 15962 15963 15943 15967 15984
refl 15958
law 15986
subst 15961 15957 15943 15985 15987
+ 15940 1
+ 15693 15974
= 15989 15990
+ 15948 5
+ 15992 1
= 15993 15949
all 15994
spec 23 15676 2084
spec 15995 15677 15996
spec 15991 51 15997
subst 15942 15958 15944 15988 15998
subst 15942 15944 15679 15956 15999
s 15678
= 1 15941
+ 15678 0
s 16003
+ 15940 0
s 16005
= 16006 208
add0 15678
law 16008
refl 16004
law 16010
subst 16007 16003 15678 16009 16011
addS 15678 0
law 16013
subst 15942 16004 16001 16012 16014
refl 15938
law 16016
subst 16002 15938 16001 16015 16017
= 15672 208
= 15671 1
* 1 3921
+ 16021 5
+ 1 16022
* 17 16023
* 5 1817
+ 16025 17
+ 5 16026
* 127 16027
= 16028 1
* 17 16022
+ 70 16030
* 127 16026
+ 163 16032
= 16033 1
+ 3833 16030
+ 1937 16032
= 16036 15704
= 16032 1
* 17 16021
+ 16039 69
* 127 16025
+ 16041 618
= 16042 1
+ 15676 69
+ 15693 618
= 16045 15702
refl 16044
law 16047
subst 16046 69 3921 3924 16048
+ 1 618
= 16042 16050
= 16041 1
* 17 3921
* 1 16053
* 5 15074
= 16055 59
= 15074 1
* 3921 17
spec 6605 17 6606
* 69 17
= 15080 1211
refl 16060
law 16062
subst 16061 69 3921 3924 16063
= 1 15080
spec 6615 17 6616
subst 16065 16060 16053 16066 16063
subst 16057 16060 16058 16064 16067
subst 16057 16058 15675 16059 16068
refl 16054
law 16070
subst 16056 16053 15675 16069 16071
* 3833 3921
spec 4570 3921 4571
* 70 3921
* 163 1817
= 16076 4524
refl 16075
law 16078
subst 16077 70 3833 4039 16079
= 1 16076
spec 4437 3921 4581
subst 16081 16075 16039 16082 16079
subst 16052 16075 16073 16080 16083
subst 16052 16073 16054 16074 16084
subst 16052 16054 15676 16072 16085
refl 16040
law 16087
subst 16051 16039 15676 16086 16088
subst 16043 16044 15691 16049 16089
+ 16025 1
* 127 16091
+ 16041 430
= 16092 16093
spec 14604 16021 14605
spec 16094 5 16095
subst 16038 16040 15691 16090 16096
refl 16035
law 16098
subst 16037 16030 15691 16097 16099
+ 1 16032
= 16033 16101
refl 16031
law 16103
subst 16102 70 3833 4039 16104
subst 16034 16035 15697 16100 16105
spec 14604 1 14605
spec 13806 16022 16107
subst 16029 16031 15697 16106 16108
subst 16029 15697 15678 15714 16109
= 15671 430
= 15670 1
+ 16022 1
+ 16026 5
= 16114 1
+ 16021 13
+ 16025 8
+ 5 16091
= 16117 16118
* 17 3893
+ 16120 8
+ 16120 1
+ 5 16122
= 16121 16123
all 16124
spec 34 16021 2084
spec 16125 1 16126
spec 16119 5 16127
+ 16021 8
+ 16025 18
= 16130 16091
refl 16129
law 16132
subst 16131 8 13 7315 16133
+ 16026 1
+ 16025 25
= 16135 16136
+ 16120 5
+ 16138 1
= 16139 16121
all 16140
spec 23 16021 2084
spec 16141 5 16142
spec 16137 1 16143
subst 16115 16129 16116 16134 16144
subst 16115 16116 16023 16128 16145
= 15670 13
= 15669 1
* 5 15685
* 17 15688
= 16150 1
+ 5 16021
spec 5272 16021 5273
* 5 3833
+ 1962 16154
* 17 1937
+ 3952 16156
= 16157 1
+ 5 16154
+ 17 16156
= 16160 25
= 16156 1
* 64 17
spec 14698 17 14699
* 59 17
* 69 127
= 16166 1211
refl 16165
law 16168
subst 16167 59 64 3836 16169
= 1 16166
spec 84 17 15770
subst 16171 16165 16154 16172 16169
subst 16162 16165 16163 16170 16173
subst 16162 16163 16021 16164 16174
refl 16159
law 16176
subst 16161 16154 16021 16175 16177
+ 1 16156
= 16157 16179
refl 16155
law 16181
subst 16180 1962 5 8751 16182
subst 16158 16159 16152 16178 16183
spec 13822 3833 13823
subst 16151 16155 16152 16184 16185
subst 16151 16152 16022 16153 16186
= 15669 70
refl 668
law 16189
subst 16188 667 15685 15897 16190
subst 16148 16149 16022 16187 16191
refl 669
law 16193
subst 16147 668 16022 16192 16194
subst 16112 16113 16023 16146 16195
refl 670
law 16197
subst 16111 669 16023 16196 16198
subst 16020 16024 15678 16110 16199
refl 671
law 16201
subst 16019 670 15678 16200 16202
subst 15673 16001 15938 16018 16203
subst 15673 15938 15679 16000 16204
subst 15673 15679 673 15937 16205
gen 16206
gen 16207
gen 16208
mp 677 15667 16209
intro 16210
* 10522 5
* 11149 1
s 16213
= 16212 16214
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
all 16219
imp 16220 89
= 58 488
imp 16222 89
all 16223
spec 11906 208 2084
spec 528 1 2084
mp 528 16225 16226
= 128 142
imp 16228 89
all 16229
imp 16230 89
spec 4745 127 4758
+ 208 5
= 16233 17
spec 682 5 2084
+ 6 17
= 16236 1
+ 51 13
+ 183 5
= 1 16239
= 16239 1
+ 9019 5
= 16242 1
+ 51 18
= 16244 389
refl 15208
law 16246
subst 16245 8 13 7315 16247
+ 9019 1
+ 51 25
= 16249 16250
spec 15723 5 15724
spec 16251 1 16252
subst 16243 15208 16238 16248 16253
= 16239 13
= 183 1
+ 5 51
spec 5272 51 5273
= 1 9039
= 9039 1
s 6386
= 9044 208
refl 16261
law 16263
subst 16262 6386 5 6388 16264
addS 5 0
law 16266
subst 16260 16261 6 16265 16267
refl 16257
law 16269
subst 16259 16257 6 16268 16270
subst 16256 16257 13951 16258 16271
refl 7
law 16273
subst 16255 6 13951 16272 16274
subst 16241 15721 16238 16254 16275
subst 16240 7 16238 16276 16274
+ 389 5
spec 15723 1 15724
spec 15722 5 16279
= 16236 42
= 6 1
+ 1 51
spec 15 1 2084
spec 14 51 16284
= 1 16257
= 16257 1
+ 1 0
s 16288
= 16261 208
add0 1
law 16291
refl 16289
law 16293
subst 16290 16288 1 16292 16294
addS 1 0
law 16296
subst 16287 16289 208 16295 16297
refl 16283
law 16299
subst 16286 16283 208 16298 16300
subst 16282 16283 389 16285 16301
refl 16233
law 16303
subst 16281 208 389 16302 16304
subst 16237 16278 16238 16280 16305
subst 16237 16238 7 16277 16306
subst 16237 7 17 2084 16307
mp 16234 16235 16308
intro 16309
mp 684 16232 16310
mp 16231 16311 2084
mp 1644 16227 16312
* 12048 5
s 15590
= 16314 16315
imp 16316 89
all 16317
imp 16318 89
imp 16319 89
all 16320
imp 16321 89
* 10522 1
* 10521 10521
* 10521 16324
s 16325
= 16323 16326
imp 16327 89
all 16328
= 389 10521
imp 16330 89
all 16331
imp 16332 89
spec 616 645 2084
= 389 822
imp 16335 89
all 16336
imp 16337 89
imp 393 16338
imp 5615 16339
spec 540 183 2084
spec 16340 488 16341
mp 5611 16342 13353
mp 2667 16343 2084
mp 16333 16334 16344
* 817 944
s 16346
* 16347 5
s 15575
= 16348 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
all 16354
imp 16355 89
* 815 17
* 815 12047
* 16357 16358
+ 16359 5
* 12048 16360
= 16361 16315
imp 16362 89
all 16363
imp 16364 89
* 568 10521
* 1981 16366
+ 16367 1
spec 16354 16368 2084
* 10522 16368
* 11149 16367
s 16371
= 16370 16372
spec 16363 16367 2084
= 16361 1
* 10522 16367
+ 16376 16323
* 12048 16359
+ 16378 16314
= 16379 1
+ 16376 16326
* 12047 12047
* 12047 16382
s 16383
+ 16378 16384
= 16385 1
* 770 16367
s 16387
+ 16376 16388
* 11087 16359
s 16390
+ 16378 16391
= 16392 1
+ 10522 770
* 16394 16367
s 16395
+ 12048 11087
* 16397 16359
s 16398
* 1 16359
s 16400
= 16399 16401
= 1 11178
= 11178 1
+ 568 183
* 16405 769
s 16406
+ 815 568
* 16408 776
s 16409
= 16410 1
+ 10521 770
s 16412
= 1 16397
+ 12048 1
+ 12047 1
s 16416
= 16415 16417
spec 11 10521 2084
spec 16418 770 16419
refl 16394
law 16421
subst 16414 16394 16413 16420 16422
= 16410 208
* 16408 1
+ 825 573
= 16425 16426
+ 817 5
* 16428 1
+ 12635 59
= 16429 16430
all 16431
spec 80 568 2084
spec 16432 183 16433
spec 16427 769 16434
refl 16407
law 16436
subst 16424 16406 16412 16435 16437
subst 16411 16413 16394 16423 16438
s 6481
= 11178 16440
+ 568 17
s 16442
= 1 16408
addS 568 17
law 16445
refl 16405
law 16447
subst 16444 16405 16443 16446 16448
= 817 208
+ 815 127
= 1 16451
refl 16442
law 16453
subst 16452 16442 142 2084 16454
refl 815
law 16456
subst 16450 142 16442 16455 16457
subst 13962 16443 16405 16449 16458
refl 11149
law 16460
subst 16441 815 16405 16459 16461
subst 16404 16407 16394 16439 16462
subst 16403 11149 16394 16463 16461
refl 16396
law 16465
subst 16402 16394 11149 16464 16466
+ 16376 16387
s 16468
+ 16378 16390
s 16470
= 16471 208
= 1 16398
* 16397 1
* 12048 1
* 11087 1
+ 16475 16476
= 16474 16477
+ 16347 5
* 16479 1
* 16347 1
+ 16481 59
= 16480 16482
all 16483
spec 80 10522 2084
spec 16484 770 16485
spec 16478 16367 16486
refl 16395
law 16488
subst 16473 16395 16468 16487 16489
refl 16469
law 16491
subst 16472 16468 16395 16490 16492
addS 16376 16387
law 16494
subst 16393 16469 16396 16493 16495
subst 16393 16396 16372 16467 16496
+ 16378 208
= 16385 16498
= 1 16390
= 16390 1
* 183 1981
* 769 16366
* 16502 16503
* 776 16358
* 1 16505
= 16506 16383
* 568 16357
= 1 16508
= 16508 1
* 568 5699
* 568 17
* 815 16512
= 16513 825
refl 16511
law 16515
subst 16514 5699 769 2084 16516
+ 16025 1937
+ 3921 16518
+ 5 16519
= 1 16513
= 16513 1
+ 5 3921
* 9021 16523
* 9066 14398
= 16525 1
+ 16523 16518
+ 14398 1
+ 17 15740
= 16528 16529
spec 13700 3921 13701
spec 16530 16518 16531
* 51 16523
* 127 16523
+ 16533 16534
* 51 14398
* 142 14398
+ 16536 16537
= 16538 1
+ 16523 16534
+ 14398 16537
= 16541 16528
= 16537 1
+ 1937 16025
+ 1 1812
= 15708 16545
spec 15 1937 2084
spec 16546 16025 16547
* 127 3921
+ 163 16549
* 142 1817
+ 161 16551
= 16552 1
+ 1937 16549
+ 1812 16551
= 16555 15708
= 16551 1
* 5 618
* 17 1676
= 16559 70
refl 16558
law 16561
subst 16560 618 1817 4533 16562
* 1937 17
spec 4434 17 4440
* 163 17
* 161 127
= 16567 1211
refl 16566
law 16569
subst 16568 163 1937 4447 16570
= 1 16567
spec 4453 17 4459
subst 16572 16566 16549 16573 16570
subst 16557 16566 16564 16571 16574
subst 16557 16564 16558 16565 16575
subst 16557 16558 16025 16563 16576
refl 16554
law 16578
subst 16556 16549 16025 16577 16579
+ 1 16551
= 16552 16581
refl 16550
law 16583
subst 16582 163 1937 4447 16584
subst 16553 16554 16544 16580 16585
* 142 25
+ 161 1582
= 16587 16588
* 488 8
+ 1547 1549
= 16590 16591
all 16592
spec 74 127 2084
spec 16593 5 16594
spec 16589 3921 16595
subst 16543 16550 16544 16586 16596
subst 16543 16544 16518 16548 16597
refl 16540
law 16599
subst 16542 16534 16518 16598 16600
+ 1 16537
= 16538 16602
= 16536 1
* 51 3921
+ 454 16605
+ 9627 15152
= 16607 1
+ 5 16605
+ 17 15152
= 16610 25
spec 56 3921 2084
refl 16609
law 16613
subst 16611 16605 3921 16612 16614
+ 1 15152
= 16607 16616
refl 16606
law 16618
subst 16617 454 5 15166 16619
subst 16608 16609 16523 16615 16620
spec 15173 3921 15179
subst 16604 16606 16523 16621 16622
refl 16535
law 16624
subst 16603 16533 16523 16623 16625
subst 16539 16540 16527 16601 16626
spec 15273 16523 15274
subst 16526 16535 16527 16627 16628
subst 16526 16527 16520 16532 16629
* 9021 5699
* 9066 16512
= 16632 15271
= 16512 1
* 9019 5
* 9021 17
= 16636 1
+ 454 69
+ 9627 618
= 16639 1
+ 5 69
+ 17 618
= 16642 25
refl 16641
law 16644
subst 16643 69 3921 3924 16645
= 16639 16050
refl 16638
law 16648
subst 16647 454 5 15166 16649
subst 16640 16641 16523 16646 16650
= 15253 15256
spec 13955 17 13956
spec 16652 5 16653
subst 16637 16638 16523 16651 16654
= 16512 3833
refl 5699
law 16657
subst 16656 183 9019 9056 16658
subst 16634 16635 16523 16655 16659
refl 16631
law 16661
subst 16633 5699 16523 16660 16662
* 1 16512
= 16513 16664
subst 16665 568 9021 14756 16516
subst 16522 16631 16524 16663 16666
subst 16522 16524 16520 16630 16667
subst 16521 16511 16520 16668 16516
+ 5 1937
* 9019 16670
+ 17 1812
* 9021 16672
= 16673 1
+ 3921 16025
+ 16670 16675
+ 1817 16120
+ 16672 16677
= 16678 1
+ 1937 16675
+ 5 16680
+ 1812 16677
+ 17 16682
= 16683 25
= 16682 1
+ 3921 16544
+ 1812 16120
+ 1817 16687
= 16688 15740
refl 16686
law 16690
subst 16689 16544 16518 16548 16691
+ 1812 15740
+ 1817 15708
= 16693 16694
+ 1051 8
+ 1051 1
+ 5 16697
= 16696 16698
all 16699
spec 34 1937 2084
spec 16700 3921 16701
spec 16695 16025 16702
subst 16685 16686 16519 16692 16703
refl 16681
law 16705
subst 16684 16680 16519 16704 16706
+ 16672 1
+ 17 15708
= 16708 16709
spec 13700 1937 13701
spec 16710 16675 16711
subst 16679 16681 16520 16707 16712
* 51 16670
* 17 16670
+ 16714 16715
* 51 16672
* 127 16672
+ 16717 16718
= 16719 1
+ 16670 16715
+ 16672 16718
= 16722 16708
= 16718 1
+ 69 16156
* 127 1812
+ 618 16726
= 16727 1
+ 3921 16156
+ 1817 16726
= 16730 15740
= 16726 1
* 3921 127
spec 6605 127 6606
* 618 142
= 16735 4444
refl 16166
law 16737
subst 16736 69 3921 3924 16738
= 1 16735
spec 6615 127 6616
subst 16740 16166 16156 16741 16738
subst 16732 16166 16733 16739 16742
subst 16732 16733 16025 16734 16743
refl 16729
law 16745
subst 16731 16156 16025 16744 16746
+ 1 16726
= 16727 16748
refl 16725
law 16750
subst 16749 69 3921 3924 16751
subst 16728 16729 16675 16747 16752
* 127 25
+ 618 430
= 16754 16755
spec 14604 5 14605
spec 16756 1937 16757
subst 16724 16725 16675 16753 16758
refl 16721
law 16760
subst 16723 16715 16675 16759 16761
+ 1 16718
= 16719 16763
= 16717 1
+ 454 15830
* 51 1812
+ 9627 16767
= 16768 1
+ 5 15830
+ 17 16767
= 16771 25
spec 56 1937 2084
refl 16770
law 16774
subst 16772 15830 1937 16773 16775
+ 1 16767
= 16768 16777
refl 16766
law 16779
subst 16778 454 5 15166 16780
subst 16769 16770 16670 16776 16781
spec 15173 1937 15179
subst 16765 16766 16670 16782 16783
refl 16716
law 16785
subst 16764 16714 16670 16784 16786
subst 16720 16721 16676 16762 16787
spec 16652 16670 16653
subst 16674 16716 16676 16788 16789
subst 16674 16676 16520 16713 16790
* 9019 1981
* 9021 16357
= 16793 15253
= 16357 1
* 9021 5
* 9066 17
= 16797 1
+ 454 163
+ 9627 161
= 16800 1
+ 5 163
+ 17 161
= 16803 25
refl 16802
law 16805
subst 16804 163 1937 4447 16806
+ 1 161
= 16800 16808
refl 16799
law 16810
subst 16809 454 5 15166 16811
subst 16801 16802 16670 16807 16812
spec 15273 5 15274
subst 16798 16799 16670 16813 16814
= 16357 3833
refl 1981
law 16817
subst 16816 568 9021 14756 16818
subst 16795 16796 16670 16815 16819
refl 16792
law 16821
subst 16794 1981 16670 16820 16822
* 1 16357
= 16508 16824
refl 16502
law 16826
subst 16825 183 9019 9056 16827
subst 16510 16792 16671 16823 16828
subst 16510 16671 16520 16791 16829
subst 16510 16520 16511 16669 16830
subst 16510 16511 10521 16517 16831
subst 16509 16502 10521 16832 16827
* 12047 1
= 16834 16383
= 1 16505
= 16505 1
* 769 568
* 16838 10521
* 776 815
* 16840 12047
* 1 12047
= 16841 16842
spec 6482 568 6483
refl 16839
law 16845
subst 16843 16838 10521 16844 16846
= 1 16841
* 16840 1
* 776 825
= 16849 16850
spec 6509 568 6510
spec 16851 10521 16852
subst 16848 16839 16503 16853 16846
subst 16837 16839 16324 16847 16854
refl 16503
law 16856
subst 16836 16503 16324 16855 16857
refl 16325
law 16859
subst 16835 16324 16503 16858 16860
subst 16507 10521 16502 16833 16861
* 16357 1
* 11087 16863
* 16508 3327
= 16864 16865
* 11133 59
* 822 5009
= 16867 16868
all 16869
* 9541 59
* 1184 70
= 16871 16872
all 16873
all 16874
spec 624 183 2084
spec 16875 769 16876
spec 16870 1981 16877
spec 16866 16366 16878
subst 16501 16504 16325 16862 16879
refl 16387
law 16881
subst 16500 16387 16325 16880 16882
refl 16381
law 16884
subst 16499 16325 16387 16883 16885
subst 16386 16389 16372 16497 16886
+ 16378 1
= 16379 16888
refl 16377
law 16890
subst 16889 16323 16326 2084 16891
subst 16380 16381 16372 16887 16892
+ 16359 1
* 12048 16894
+ 16378 16475
= 16895 16896
* 16347 8
+ 16348 16481
= 16898 16899
all 16900
spec 74 10522 2084
spec 16901 16367 16902
spec 16897 1 16903
subst 16375 16377 16372 16893 16904
mp 16373 16374 16905
intro 16906
mp 16365 16369 16907
intro 16908
mp 16356 2084 16909
intro 16910
gen 16911
mp 16329 16345 16912
intro 16913
dne 16914
mp 16322 2084 16915
intro 16916
gen 16917
mp 16224 16313 16918
intro 16919
dne 16920
mp 16221 2084 16921
intro 16922
gen 16923
mp 251 2084 16924
intro 16925
dne 16926
intro 16927
intro 16928
intro 16929
intro 16930
gen 16931
gen 16932
gen 16933
gen 16934
mp 666 16211 16935
intro 16936
* 1676 69
= 16938 1
* 127 83
* 127 69
* 142 16941
= 16942 1
* 127 14697
* 161 163
= 1 16945
spec 4453 70 4459
refl 620
law 16948
subst 16946 620 16944 16947 16949
= 16942 1582
= 16941 1
* 17 163
= 1 16953
= 16953 1
= 16953 70
refl 14697
law 16957
subst 16956 70 3833 4039 16958
subst 16955 16154 16021 16175 16959
subst 16954 14697 16021 16960 16958
* 17 64
= 16549 1
* 1 69
= 16558 59
refl 16964
law 16966
subst 16965 69 3921 3924 16967
* 3833 5
spec 4570 5 4571
* 70 5
= 16566 3833
refl 16971
law 16973
subst 16972 70 3833 4039 16974
= 1 16566
spec 4437 5 4581
subst 16976 16971 16962 16977 16974
subst 16963 16971 16969 16975 16978
subst 16963 16969 16964 16970 16979
subst 16963 16964 16021 16968 16980
= 16941 430
refl 83
law 16983
subst 16982 59 64 3836 16984
subst 16952 16962 16021 16981 16985
subst 16952 16021 14697 16961 16986
refl 16940
law 16988
subst 16951 83 14697 16987 16989
subst 16943 16944 620 16950 16990
spec 15088 59 15089
subst 16939 16940 620 16991 16992
gen 16993
gen 16994
gen 16995
gen 16996
mp 625 16937 16997
intro 16998
* 17 15674
s 17000
= 5702 17001
imp 17002 89
all 17003
imp 17004 89
s 59
* 6 17006
= 17007 611
spec 17003 17006 2084
s 64
* 208 17010
* 1 1
* 1 17012
s 17013
= 17011 17014
* 6 5
s 17016
* 10767 17017
= 17018 1
+ 17012 17013
+ 17012 17020
+ 17012 17021
+ 1 17022
+ 1 17023
+ 1 17024
+ 51 17025
+ 51 17026
* 208 208
* 208 17028
s 17029
* 6 6
* 6 17031
s 17032
= 1 17033
= 17033 1
+ 17026 51
+ 609 610
+ 609 17037
+ 609 17038
+ 5 17039
+ 5 17040
+ 5 17041
+ 51 17042
+ 17043 51
= 17044 1
+ 17025 51
+ 51 17046
+ 17042 51
+ 51 17048
= 17049 389
= 17048 1
+ 51 17024
+ 1 17052
spec 15209 17024 15211
+ 17024 51
+ 1 17055
+ 17041 51
+ 5 17057
= 17058 8
= 17057 1
+ 51 17023
+ 1 17061
spec 15209 17023 15211
+ 17023 51
+ 1 17064
+ 17040 51
+ 5 17066
= 17067 8
= 17066 1
+ 51 17022
+ 1 17070
spec 15209 17022 15211
+ 17022 51
+ 1 17073
+ 17039 51
+ 5 17075
= 17076 8
= 17075 1
+ 51 17021
+ 17012 17079
+ 609 389
+ 609 1
+ 51 17082
= 17081 17083
+ 15674 8
+ 15674 1
+ 5 17086
= 17085 17087
all 17088
spec 34 17012 2084
spec 17089 51 17090
spec 17084 17021 17091
+ 17021 51
+ 17012 17093
+ 17038 51
+ 609 17095
= 17096 17082
= 17095 1
+ 51 17020
+ 17012 17099
spec 17084 17020 17091
+ 17020 51
+ 17012 17102
+ 17037 51
+ 609 17104
= 17105 17082
= 17104 1
+ 51 17013
+ 17012 17108
spec 17084 17013 17091
+ 17013 51
+ 17012 17111
+ 610 51
+ 609 17113
= 17114 17082
+ 610 1
+ 1 610
= 17116 17117
spec 15 17013 2084
spec 17118 51 17119
refl 17112
law 17121
subst 17115 17111 17108 17120 17122
+ 17037 1
+ 609 17116
= 17124 17125
+ 15674 5
+ 17127 1
= 17128 17085
all 17129
spec 23 17012 2084
spec 17130 17013 17131
spec 17126 51 17132
subst 17107 17112 17109 17123 17133
subst 17107 17109 17099 17110 17134
refl 17103
law 17136
subst 17106 17102 17099 17135 17137
+ 17038 1
+ 609 17124
= 17139 17140
spec 17130 17020 17131
spec 17141 51 17142
subst 17098 17103 17100 17138 17143
subst 17098 17100 17079 17101 17144
refl 17094
law 17146
subst 17097 17093 17079 17145 17147
+ 17039 1
+ 609 17139
= 17149 17150
spec 17130 17021 17131
spec 17151 51 17152
subst 17078 17094 17080 17148 17153
subst 17078 17080 17070 17092 17154
refl 17074
law 17156
subst 17077 17073 17070 17155 17157
+ 17040 1
+ 5 17149
= 17159 17160
spec 22 17022 13742
spec 17161 51 17162
subst 17069 17074 17071 17158 17163
subst 17069 17071 17061 17072 17164
refl 17065
law 17166
subst 17068 17064 17061 17165 17167
+ 17041 1
+ 5 17159
= 17169 17170
spec 22 17023 13742
spec 17171 51 17172
subst 17060 17065 17062 17168 17173
subst 17060 17062 17052 17063 17174
refl 17056
law 17176
subst 17059 17055 17052 17175 17177
+ 17042 1
+ 5 17169
= 17179 17180
spec 22 17024 13742
spec 17181 51 17182
subst 17051 17056 17053 17178 17183
subst 17051 17053 17026 17054 17184
refl 17047
law 17186
subst 17050 17046 17026 17185 17187
+ 17043 1
+ 51 17179
= 17189 17190
spec 15723 17025 15724
spec 17191 51 17192
subst 17045 17047 17027 17188 17193
s 17026
= 1 17044
+ 17026 0
s 17197
+ 17043 0
s 17199
= 17200 208
add0 17026
law 17202
refl 17198
law 17204
subst 17201 17197 17026 17203 17205
addS 17026 0
law 17207
subst 17045 17198 17195 17206 17208
refl 17036
law 17210
subst 17196 17036 17195 17209 17211
= 17033 208
= 17032 1
+ 1 17012
+ 1 17215
+ 51 17216
* 389 17217
+ 5 609
+ 5 17219
+ 51 17220
* 13951 17221
= 17222 1
+ 1 17021
+ 17217 17224
+ 5 17038
+ 17221 17226
= 17227 1
+ 17216 17224
+ 51 17229
+ 17220 17226
+ 51 17231
= 17232 389
= 17231 1
+ 17215 17224
+ 1 17235
+ 17219 17226
+ 5 17237
= 17238 8
= 17237 1
+ 17012 17224
+ 1 17241
+ 609 17226
+ 5 17243
= 17244 8
+ 609 8
+ 5 17082
= 17246 17247
spec 17089 1 17090
spec 17248 17021 17249
refl 17242
law 17251
subst 17245 17241 17023 17250 17252
+ 17219 1
= 17254 17247
spec 22 17012 13742
spec 17255 17224 17256
subst 17240 17242 17024 17253 17257
refl 17236
law 17259
subst 17239 17235 17024 17258 17260
+ 17220 1
+ 5 17254
= 17262 17263
spec 22 17215 13742
spec 17264 17224 17265
subst 17234 17236 17025 17261 17266
refl 17230
law 17268
subst 17233 17229 17025 17267 17269
+ 17221 1
+ 51 17262
= 17271 17272
spec 15723 17216 15724
spec 17273 17224 17274
subst 17228 17230 17026 17270 17275
* 51 17217
* 1 17217
+ 17277 17278
* 51 17221
* 5 17221
+ 17280 17281
= 17282 1
+ 17217 17278
+ 17221 17281
= 17285 17271
= 17281 1
* 1 17216
+ 52 17288
* 5 17220
+ 1962 17290
= 17291 1
+ 1 17288
+ 5 17290
= 17294 8
= 17290 1
* 1 17215
+ 17012 17297
* 5 17219
+ 609 17299
= 17300 17082
* 5 8
+ 609 59
= 17302 17303
spec 73 1 13843
spec 17304 17012 17305
refl 17298
law 17307
subst 17301 17297 17020 17306 17308
spec 17304 17215 17305
subst 17296 17298 17021 17309 17310
refl 17293
law 17312
subst 17295 17288 17021 17311 17313
+ 1 17290
= 17291 17315
refl 17289
law 17317
subst 17316 52 1 13851 17318
subst 17292 17293 17224 17314 17319
spec 13858 17216 13859
subst 17287 17289 17224 17320 17321
refl 17284
law 17323
subst 17286 17278 17224 17322 17324
+ 1 17281
= 17282 17326
= 17280 1
* 51 17216
+ 3162 17329
* 51 17220
+ 3162 17331
= 17332 1
+ 51 17329
+ 51 17331
= 17335 389
= 17331 1
* 51 17215
+ 55 17338
* 51 17219
+ 454 17340
= 17341 1
+ 1 17338
+ 5 17340
= 17344 8
= 17340 1
* 51 17012
+ 55 17347
* 51 609
+ 454 17349
= 17350 1
+ 1 17347
+ 5 17349
= 17353 8
spec 56 17012 2084
refl 17352
law 17356
subst 17354 17347 17012 17355 17357
+ 1 17349
= 17350 17359
refl 17348
law 17361
subst 17360 55 1 8025 17362
subst 17351 17352 17215 17358 17363
spec 15177 1 15178
spec 15176 17012 17365
subst 17346 17348 17215 17364 17366
refl 17343
law 17368
subst 17345 17338 17215 17367 17369
+ 1 17340
= 17341 17371
refl 17339
law 17373
subst 17372 55 1 8025 17374
subst 17342 17343 17216 17370 17375
spec 15176 17215 17365
subst 17337 17339 17216 17376 17377
refl 17334
law 17379
subst 17336 17329 17216 17378 17380
+ 1 17331
= 17332 17382
refl 17330
law 17384
subst 17383 3162 51 3163 17385
subst 17333 17334 17217 17381 17386
spec 15848 17216 15849
subst 17328 17330 17217 17387 17388
refl 17279
law 17390
subst 17327 17277 17217 17389 17391
subst 17283 17284 17225 17325 17392
spec 13955 1 13956
spec 13954 17217 17394
subst 17223 17279 17225 17393 17395
subst 17223 17225 17026 17276 17396
* 389 17028
* 13951 17031
= 17399 13952
= 17031 1
* 389 389
* 13951 13951
= 17403 1
+ 389 17215
spec 15722 17215 16279
* 1 389
+ 15846 17407
* 51 13951
* 5 13951
+ 17409 17410
= 17411 1
+ 389 17407
+ 13951 17410
= 17414 15721
= 17410 1
+ 52 17012
+ 1962 609
+ 1 609
= 17418 17419
refl 17417
law 17421
subst 17420 52 1 13851 17422
spec 13858 1 13859
subst 17416 17417 17215 17423 17424
refl 17413
law 17426
subst 17415 17407 17215 17425 17427
+ 1 17410
= 17411 17429
= 17409 1
+ 3162 454
= 17432 1
+ 51 55
+ 51 454
= 17435 389
refl 17434
law 17437
subst 17436 55 1 8025 17438
+ 1 454
= 17432 17440
refl 15847
law 17442
subst 17441 3162 51 3163 17443
subst 17433 17434 389 17439 17444
spec 15848 1 15849
subst 17431 15847 389 17445 17446
refl 17408
law 17448
subst 17430 15846 389 17447 17449
subst 17412 17413 17405 17428 17450
spec 13954 389 17394
subst 17404 17408 17405 17451 17452
subst 17404 17405 17217 17406 17453
* 389 208
* 13951 6
= 17456 13952
refl 17455
law 17458
subst 17457 208 389 16302 17459
* 1 6
= 17031 17461
refl 17028
law 17463
subst 17462 208 389 16302 17464
subst 17401 17455 17402 17460 17465
subst 17401 17402 17217 17454 17466
refl 17398
law 17468
subst 17400 17028 17217 17467 17469
* 1 17031
= 17032 17471
refl 17029
law 17473
subst 17472 208 389 16302 17474
subst 17214 17398 17218 17470 17475
subst 17214 17218 17026 17397 17476
refl 17030
law 17478
subst 17213 17029 17026 17477 17479
subst 17035 17195 17036 17212 17480
subst 17035 17036 17027 17194 17481
subst 17034 17030 17027 17482 17479
+ 51 389
+ 51 17215
* 17484 17485
+ 51 13951
+ 51 17219
* 17487 17488
= 17489 1
+ 1 17224
+ 51 17491
+ 17485 17492
+ 5 17226
+ 51 17494
+ 17488 17495
= 17496 1
+ 17215 17492
+ 51 17498
+ 17219 17495
+ 51 17500
= 17501 389
= 17500 1
+ 17012 17492
+ 1 17504
+ 609 17495
+ 5 17506
= 17507 8
= 17506 1
+ 17012 17491
+ 51 17510
+ 609 17494
+ 51 17512
= 17513 389
= 17512 1
spec 17248 17224 17249
subst 17515 17242 17024 17253 17516
refl 17511
law 17518
subst 17514 17510 17024 17517 17519
spec 17084 17491 17091
subst 17509 17511 17052 17520 17521
refl 17505
law 17523
subst 17508 17504 17052 17522 17524
spec 17255 17492 17256
subst 17503 17505 17053 17525 17526
subst 17503 17053 17026 17054 17527
refl 17499
law 17529
subst 17502 17498 17026 17528 17530
+ 17488 1
+ 51 17254
= 17532 17533
spec 15723 17215 15724
spec 17534 17492 17535
subst 17497 17499 17027 17531 17536
* 51 17485
* 389 17485
+ 17538 17539
* 51 17488
* 13951 17488
+ 17541 17542
= 17543 1
+ 17485 17539
+ 17488 17542
= 17546 17532
= 17542 1
+ 1 17020
+ 17485 17549
+ 5 17037
+ 17488 17551
= 17552 1
+ 17215 17549
+ 51 17554
+ 17219 17551
+ 51 17556
= 17557 389
= 17556 1
+ 17012 17549
+ 1 17560
+ 609 17551
+ 5 17562
= 17563 8
spec 17248 17020 17249
refl 17561
law 17566
subst 17564 17560 17224 17565 17567
spec 17255 17549 17256
subst 17559 17561 17491 17568 17569
refl 17555
law 17571
subst 17558 17554 17491 17570 17572
spec 17534 17549 17535
subst 17553 17555 17492 17573 17574
* 1 17485
+ 17538 17576
* 5 17488
+ 17541 17578
= 17579 1
+ 17485 17576
+ 17488 17578
= 17582 17532
= 17578 1
+ 52 17297
+ 1962 17299
= 17586 1
+ 1 17297
+ 5 17299
= 17589 8
refl 17588
law 17591
subst 17590 17297 17020 17306 17592
+ 1 17299
= 17586 17594
refl 17585
law 17596
subst 17595 52 1 13851 17597
subst 17587 17588 17549 17593 17598
spec 13858 17215 13859
subst 17584 17585 17549 17599 17600
refl 17581
law 17602
subst 17583 17576 17549 17601 17603
+ 1 17578
= 17579 17605
= 17541 1
+ 3162 17338
+ 3162 17340
= 17609 1
+ 51 17338
+ 51 17340
= 17612 389
refl 17611
law 17614
subst 17613 17338 17215 17367 17615
= 17609 17371
refl 17608
law 17618
subst 17617 3162 51 3163 17619
subst 17610 17611 17485 17616 17620
spec 15848 17215 15849
subst 17607 17608 17485 17621 17622
refl 17577
law 17624
subst 17606 17538 17485 17623 17625
subst 17580 17581 17550 17604 17626
spec 13954 17485 17394
subst 17548 17577 17550 17627 17628
subst 17548 17550 17492 17575 17629
refl 17545
law 17631
subst 17547 17539 17492 17630 17632
+ 1 17542
= 17543 17634
refl 17540
law 17636
subst 17635 17538 17485 17623 17637
subst 17544 17545 17493 17633 17638
* 17487 1
+ 55 13952
= 17640 17641
spec 13955 389 13956
spec 17642 17485 17643
subst 17490 17540 17493 17639 17644
subst 17490 17493 17027 17537 17645
* 208 1
s 17647
* 17484 17648
* 17487 17017
= 17650 17640
= 17017 1
+ 17215 51
+ 17219 51
= 17654 1
+ 51 17012
+ 1 17656
spec 15209 17012 15211
+ 17012 51
+ 1 17659
+ 609 51
+ 5 17661
= 17662 8
= 17082 17419
spec 15 17012 2084
spec 17664 51 17665
refl 17660
law 17667
subst 17663 17659 17656 17666 17668
spec 17255 51 17256
subst 17655 17660 17657 17669 17670
subst 17655 17657 17485 17658 17671
s 17215
= 1 17654
+ 17215 0
s 17675
+ 17219 0
s 17677
= 17678 208
add0 17215
law 17680
refl 17676
law 17682
subst 17679 17675 17215 17681 17683
addS 17215 0
law 17685
subst 17655 17676 17673 17684 17686
refl 17653
law 17688
subst 17674 17653 17673 17687 17689
= 17017 208
= 17016 1
* 389 1
* 13951 5
= 17694 1
+ 55 17012
+ 454 609
= 17697 17419
refl 17696
law 17699
subst 17698 55 1 8025 17700
spec 13954 1 17394
subst 17695 17696 17215 17701 17702
= 17016 64
refl 17647
law 17705
subst 17704 208 389 16302 17706
subst 17692 17693 17215 17703 17707
refl 17648
law 17709
subst 17691 17647 17215 17708 17710
subst 17652 17673 17653 17690 17711
subst 17652 17653 17485 17672 17712
refl 17649
law 17714
subst 17651 17648 17485 17713 17715
* 1 17017
= 17018 17717
s 208
= 10767 1
+ 389 51
+ 13951 51
= 17722 1
+ 51 16283
+ 51 16257
= 17725 389
refl 17724
law 17727
subst 17726 16283 389 16285 17728
spec 15722 51 16279
subst 17723 17724 17484 17729 17730
s 389
= 1 17722
+ 389 0
s 17734
+ 13951 0
s 17736
= 17737 208
add0 389
law 17739
refl 17735
law 17741
subst 17738 17734 389 17740 17742
addS 389 0
law 17744
subst 17723 17735 17732 17743 17745
refl 17721
law 17747
subst 17733 17721 17732 17746 17748
= 10767 208
refl 17719
law 17751
subst 17750 208 389 16302 17752
subst 17720 17732 17721 17749 17753
subst 17720 17721 17484 17731 17754
* 17719 17648
refl 17756
law 17757
subst 17718 17719 17484 17755 17758
subst 17019 17649 17486 17716 17759
subst 17019 17486 17027 17646 17760
subst 17019 17027 17030 17483 17761
subst 17015 208 5 7838 17762
mp 17008 17009 17763
intro 17764
mp 17005 2084 17765
intro 17766
gen 17767
mp 211 7831 17768
intro 17769
dne 17770
intro 17771
gen 17772
mp 617 16999 17773
intro 17774
spec 213 1 2084
mp 207 17776 5972
intro 17777
gen 17778
mp 608 17775 17779
intro 17780
imp 595 89
all 17782
= 12436 17
imp 17784 89
all 17785
imp 17786 89
imp 17787 89
imp 870 17788
imp 17789 89
imp 17790 89
all 17791
imp 17792 89
* 208 5
spec 585 17794 2084
spec 17793 17 17795
imp 878 89
all 17797
imp 17798 89
spec 17797 1 2084
imp 12443 878
* 646 1
+ 17802 5
= 17803 769
imp 17804 89
all 17805
imp 17806 89
imp 17807 89
imp 10242 17808
imp 17809 89
imp 17810 10251
all 17811
= 588 776
imp 17813 89
all 17814
imp 17815 89
imp 17816 89
imp 478 17817
imp 17818 89
= 776 480
imp 17820 89
all 17821
imp 17822 89
imp 17823 89
imp 478 17824
imp 17825 89
imp 17819 17826
all 17827
all 17828
spec 599 127 2084
spec 17829 17 17830
spec 17812 5 17831
spec 17801 1 17832
mp 595 17833 2084
mp 487 17800 17834
intro 17835
mp 17799 2084 17836
intro 17837
gen 17838
mp 17783 17796 17839
intro 17840
dne 17841
gen 17842
gen 17843
gen 17844
mp 606 17781 17845
intro 17846
mp 594 2084 12582
intro 17848
dne 17849
mp 478 2084 17850
mp 592 2084 2084
intro 17852
intro 17853
mp 594 2084 17854
intro 17855
dne 17856
spec 725 1 2084
= 1 12595
subst 17859 588 142 2084 12603
subst 5678 588 480 12604 17860
mp 481 17858 17861
intro 17862
mp 727 2084 17863
intro 17864
gen 17865
mp 591 17857 17866
intro 17867
dne 17868
mp 484 17851 17869
intro 17870
intro 17871
gen 17872
gen 17873
gen 17874
gen 17875
mp 600 17847 17876
intro 17877
= 574 183
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
imp 572 17883
imp 17884 89
imp 17885 89
all 17886
imp 17887 89
imp 584 17888
all 17889
= 7843 0
imp 17891 89
all 17892
imp 17893 89
imp 17894 89
imp 7842 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
ind 584
+ 58 0
= 17902 0
imp 17903 89
all 17904
imp 17905 89
imp 17906 89
imp 528 17907
imp 17908 89
spec 17898 0 2084
mp 528 2084 16226
* 208 0
+ 17912 0
= 17913 0
spec 17904 0 2084
* 6 0
+ 17916 0
= 17917 1
mul0 208
law 17919
add0 17912
law 17921
subst 17918 17912 0 17920 17922
mp 17914 17915 17923
intro 17924
mp 17906 17911 17925
intro 17926
mp 17909 17910 17927
intro 17928
mp 17900 17901 17929
+ 825 5
= 17931 568
imp 17932 89
all 17933
imp 17934 89
imp 17935 89
imp 4737 17936
imp 17937 89
imp 17938 89
all 17939
imp 17940 89
mp 578 2084 2084
intro 17942
intro 17943
mp 580 2084 17944
intro 17945
dne 17946
+ 12635 5
= 17948 815
imp 17949 89
all 17950
imp 17951 89
imp 17952 89
imp 7869 17953
imp 17954 89
imp 17955 89
all 17956
imp 17957 89
= 6 568
imp 17959 89
= 10465 815
imp 17961 89
all 17962
imp 17963 89
+ 825 183
= 17965 568
imp 17966 89
all 17967
imp 17968 89
imp 17969 89
imp 17964 17970
imp 17971 89
spec 17956 6 2084
imp 16256 89
= 10470 5
imp 17975 89
all 17976
imp 17977 89
imp 17974 17978
imp 4753 17979
spec 225 6 2084
spec 17980 568 17981
mp 11786 17982 2084
mp 17960 17983 2084
mp 17964 2084 17984
+ 573 6
= 17986 183
spec 17967 1 2084
+ 822 183
= 17989 1
s 574
s 12625
= 17992 208
refl 17991
law 17994
subst 17993 574 17 2084 17995
addS 573 5
law 17997
subst 17990 17991 183 17996 17998
mp 17987 17988 17999
intro 18000
mp 17969 17985 18001
intro 18002
mp 17972 17973 18003
intro 18004
mp 17958 2084 18005
intro 18006
+ 825 0
= 18008 568
imp 18009 89
all 18010
imp 18011 89
imp 18012 89
imp 5615 18013
imp 18014 89
spec 17956 0 2084
spec 528 127 2084
mp 5615 2084 18017
* 568 208
+ 18019 0
= 18020 183
spec 18010 208 2084
+ 13045 0
= 18023 1
+ 573 568
= 12890 1
+ 64 1
+ 64 183
= 18027 18028
= 1 815
= 1 183
refl 6
law 18032
subst 18031 6 568 2084 18033
refl 568
law 18035
subst 18030 568 6 18034 18036
+ 58 6
refl 18038
law 18039
subst 18029 6 568 18037 18040
subst 18026 17986 183 17999 18041
mulS 568 1
law 18043
add0 18019
law 18045
subst 18024 18019 18025 18044 18046
subst 18024 18025 183 18042 18047
mp 18021 18022 18048
intro 18049
mp 18012 18018 18050
intro 18051
mp 18015 18016 18052
intro 18053
mp 17958 2084 18054
intro 18055
mp 17960 18007 18056
intro 18057
dne 18058
mp 17958 2084 18059
intro 18060
gen 18061
mp 577 17947 18062
intro 18063
dne 18064
intro 18065
mp 580 2084 12781
intro 18067
dne 18068
mp 572 18066 18069
mp 17941 2084 18070
intro 18071
gen 18072
mp 583 2084 18073
intro 18074
dne 18075
intro 18076
gen 18077
mp 17890 17930 18078
gen 18079
mp 586 17878 18080
intro 18081
= 8 568
imp 18083 89
all 18084
imp 18085 89
imp 18086 269
imp 393 18087
all 18088
imp 18089 557
imp 18090 89
imp 18091 89
imp 393 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
imp 565 18097
all 18098
imp 1433 269
imp 393 18100
all 18101
imp 18102 215
imp 18103 89
imp 18104 89
imp 393 18105
imp 18106 89
imp 18107 89
all 18108
imp 18109 89
ind 565
= 59 183
imp 18112 89
all 18113
imp 18114 89
imp 1433 18115
imp 393 18116
all 18117
imp 117 89
imp 18118 18119
imp 18120 89
imp 18121 89
imp 528 18122
imp 18123 89
spec 18108 208 2084
= 389 0
imp 18126 89
all 18127
imp 18128 89
spec 196 0 2084
spec 5624 1 5625
spec 5623 0 18131
mp 393 18132 2084
mp 1433 18133 2084
mp 18129 18130 18134
intro 18135
dne 18136
intro 18137
intro 18138
gen 18139
mp 18118 2084 18140
mp 117 18141 12418
intro 18142
mp 18121 17911 18143
intro 18144
mp 18124 18125 18145
intro 18146
mp 18110 18111 18147
= 8 815
imp 18149 89
all 18150
imp 18151 89
imp 18152 269
imp 393 18153
all 18154
imp 889 89
imp 18155 18156
imp 18157 89
imp 18158 89
imp 393 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
* 5 183
= 389 18165
imp 18166 89
all 18167
imp 18168 89
* 17 568
= 59 18170
imp 18171 89
all 18172
imp 18173 89
imp 18086 18174
imp 393 18175
all 18176
= 128 18165
imp 18178 89
all 18179
imp 18180 89
imp 18181 89
imp 18177 18182
imp 18183 89
imp 18184 89
imp 18169 18185
imp 18186 89
spec 18162 17461 2084
spec 540 1 2084
spec 539 6 18189
mp 393 18190 2084
spec 528 5 2084
mp 5992 18191 18192
mp 18169 2084 18193
imp 18031 89
spec 3937 183 3939
imp 633 273
imp 393 18197
spec 18198 1 2084
mp 393 18199 2084
spec 246 17 4738
spec 224 183 15555
mp 18086 18202 2084
mp 18195 18203 2084
mp 572 18201 18204
mp 553 18200 18205
mp 269 18196 18206
mp 18174 2084 18207
intro 18208
= 64 18165
spec 18172 5 2084
= 3833 18170
subst 342 1 183 2084 3076
* 1 568
= 573 18214
spec 66 183 2084
spec 18215 5 18216
subst 18212 183 1 18213 18217
mp 18210 18211 18218
intro 18219
mp 18174 2084 18220
intro 18221
mp 18195 18209 18222
intro 18223
dne 18224
intro 18225
intro 18226
gen 18227
mp 18177 2084 18228
= 8 18165
imp 18230 89
all 18231
imp 18232 89
spec 11596 1 11597
spec 13273 17461 18234
mp 136 18235 2084
spec 399 1 2084
spec 398 6 18237
mp 5992 18238 18192
mp 18233 18236 18239
mp 18181 18229 18240
intro 18241
mp 18184 18194 18242
intro 18243
mp 18187 18188 18244
intro 18245
intro 18246
mp 136 2084 2084
intro 18248
intro 18249
mp 558 2084 18250
intro 18251
dne 18252
mp 136 18247 18253
intro 18254
mp 556 2084 2084
intro 18256
intro 18257
mp 558 2084 18258
intro 18259
dne 18260
mp 556 18255 18261
intro 18262
mp 559 2084 2084
intro 18264
intro 18265
mp 561 2084 18266
intro 18267
dne 18268
mp 559 18263 18269
intro 18270
mp 561 2084 11752
intro 18272
dne 18273
mp 393 18271 18274
intro 18275
mp 562 18276 2084
mp 18164 2084 18277
intro 18278
gen 18279
mp 564 2084 18280
intro 18281
dne 18282
intro 18283
gen 18284
mp 18099 18148 18285
gen 18286
mp 567 18082 18287
intro 18288
= 1582 618
imp 18290 89
all 18291
imp 18292 89
* 127 64
= 18294 69
spec 18291 64 2084
* 142 3921
= 18297 1
* 430 5
* 1580 17
= 18300 3833
refl 18299
law 18302
subst 18301 430 17 2084 18303
= 1 18300
spec 4553 5 4554
subst 18305 18299 18294 18306 18303
subst 18298 18299 69 18304 18307
mp 18295 18296 18308
intro 18309
mp 18293 2084 18310
intro 18311
gen 18312
mp 433 2084 18313
intro 18314
dne 18315
intro 18316
gen 18317
gen 18318
gen 18319
mp 549 18289 18320
intro 18321
+ 3162 1
= 18323 69
imp 18324 89
all 18325
imp 18326 89
= 389 3162
imp 18328 89
all 18329
imp 18330 89
= 18323 5
imp 18332 89
all 18333
imp 18334 89
imp 18335 393
imp 18331 18336
spec 5624 3162 5625
spec 18337 59 18338
= 51 3162
= 51 1
imp 18341 393
spec 125 51 2084
spec 18342 3162 18343
= 1 3162
refl 3162
law 18346
subst 18345 3162 51 3163 18347
mp 18340 18344 18348
mp 18331 18339 18349
= 18323 163
imp 18351 89
all 18352
imp 18353 89
imp 393 18354
imp 754 18355
= 13333 1580
imp 18357 89
all 18358
imp 18359 89
imp 123 18360
imp 629 18361
all 18362
spec 13348 5 13349
spec 18363 51 18364
spec 18356 1 18365
mp 533 18366 2084
mp 393 18367 2084
mp 18327 18350 18368
intro 18369
intro 18370
gen 18371
gen 18372
mp 541 18322 18373
intro 18374
gen 5998
mp 529 18375 18376
intro 18377
= 51 461
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 459 18383
imp 18384 89
= 51 480
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
imp 478 18390
imp 18391 89
s 3279
+ 18393 1
= 18394 494
imp 18395 89
all 18396
imp 18397 89
+ 499 3279
= 51 18399
imp 18400 89
all 18401
imp 18402 89
imp 18403 89
imp 18398 18404
imp 18405 89
imp 18392 18406
imp 472 18407
all 18408
all 18409
imp 18385 89
imp 18410 18411
imp 18412 89
imp 18413 89
imp 18385 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
spec 521 51 2084
s 3162
= 261 18421
imp 18422 89
all 18423
imp 18424 89
* 1 18421
+ 18426 51
= 51 18427
imp 18428 89
all 18429
imp 18430 89
imp 18431 89
imp 18425 18432
imp 18433 89
* 183 51
s 18435
= 7 18436
imp 18437 89
all 18438
imp 18439 89
* 1 18436
+ 18441 5
= 51 18442
imp 18443 89
all 18444
imp 18445 89
imp 18446 89
imp 18440 18447
imp 18448 89
s 1937
+ 18450 1
* 492 51
s 18452
= 18451 18453
imp 18454 89
all 18455
imp 18456 89
* 1 18453
+ 18458 1937
= 51 18459
imp 18460 89
all 18461
imp 18462 89
imp 18463 89
imp 18457 18464
imp 18465 89
imp 18449 18466
imp 472 18467
all 18468
all 18469
imp 18434 89
imp 18470 18471
imp 18472 89
imp 18473 89
imp 18434 18474
imp 18475 89
spec 18417 51 2084
+ 260 0
= 18478 18421
spec 18423 0 2084
= 18478 1
+ 51 51
= 1 18421
= 18421 1
= 1 18482
= 18482 1
+ 51 0
s 18487
= 18488 208
add0 51
law 18490
refl 18488
law 18492
subst 18489 18487 51 18491 18493
addS 51 0
law 18495
subst 18486 18488 260 18494 18496
refl 18482
law 18498
subst 18485 18482 260 18497 18499
= 18421 208
refl 18421
law 18502
subst 18501 3162 51 3163 18503
subst 18484 260 18482 18500 18504
subst 18483 18421 18482 18505 18503
+ 18482 0
add0 18482
law 18508
= 18478 16288
refl 18478
law 18511
subst 18510 260 18482 18500 18512
subst 18481 18507 18482 18509 18513
subst 18481 18482 18421 18506 18514
mp 18479 18480 18515
intro 18516
mp 18425 2084 18517
* 0 18421
+ 18519 51
= 51 18520
spec 18429 0 2084
= 1 18520
= 18520 1
+ 0 51
spec 3 51 2084
= 18520 16283
= 18519 1
* 0 18482
spec 49 18482 2084
= 18519 48
refl 18519
law 18532
subst 18531 18421 18482 18505 18533
subst 18528 18529 0 18530 18534
refl 18520
law 18536
subst 18527 18519 0 18535 18537
subst 18524 18525 51 18526 18538
subst 18523 18520 51 18539 18537
mp 18521 18522 18540
intro 18541
mp 18431 18518 18542
intro 18543
mp 18434 2084 18544
mp 18470 2084 11842
mp 18434 18546 18544
intro 18547
mp 18473 18545 18548
intro 18549
mp 18476 18477 18550
intro 18551
mp 18419 18420 18552
intro 18553
gen 18554
mp 524 18378 18555
intro 18556
mp 315 2508 2084
mp 280 2084 2084
intro 18559
intro 18560
mp 282 18558 18561
intro 18562
dne 18563
mp 279 18564 7701
intro 18565
dne 18566
mp 269 2084 18567
intro 18568
mp 314 2084 2084
intro 18570
intro 18571
mp 318 2084 18572
intro 18573
dne 18574
mp 312 18575 2084
subst 342 1 51 18576 3076
subst 273 51 1 18577 4071
mp 269 2084 18578
intro 18579
mp 315 18569 18580
intro 18581
dne 18582
intro 18583
gen 18584
gen 18585
mp 453 18557 18586
intro 18587
imp 304 348
spec 445 5 2084
spec 18589 1 18590
mp 283 18591 18558
intro 18592
gen 18593
intro 18594
gen 18595
mp 450 18588 18596
intro 18597
spec 428 1 2084
mp 425 2084 2084
intro 18600
intro 18601
mp 427 18599 18602
intro 18603
dne 18604
mp 2044 2084 2084
intro 18606
intro 18607
mp 2046 2084 18608
intro 18609
dne 18610
mp 2041 2084 2084
intro 18612
intro 18613
mp 2043 18611 18614
intro 18615
dne 18616
spec 2040 1 18617
mp 265 18618 2084
mp 252 18619 2084
imp 438 340
imp 2038 18621
spec 441 5 2570
spec 18622 17 18623
mp 269 18624 2084
mp 2038 18625 2084
mp 273 18620 18626
intro 18627
intro 18628
intro 18629
gen 18630
mp 420 2518 18631
intro 18632
mp 423 18605 18633
intro 18634
mp 277 2084 2084
intro 18636
intro 18637
mp 279 2084 18638
intro 18639
dne 18640
mp 277 18635 18641
intro 18642
mp 279 2084 7701
intro 18644
dne 18645
mp 269 18643 18646
intro 18647
mp 282 2084 18561
intro 18649
dne 18650
mp 280 18648 18651
intro 18652
mp 282 2084 2520
intro 18654
dne 18655
mp 265 18653 18656
intro 18657
mp 283 18658 2084
intro 18659
gen 18660
gen 18661
mp 446 18598 18662
intro 18663
= 4552 17
spec 2556 59 2084
* 488 69
= 18667 1
* 4252 5
= 18669 1
= 18669 64
refl 4300
law 18672
subst 18671 1580 127 2084 18673
subst 18670 430 17 2084 18674
= 1 18669
* 488 70
= 4253 18677
spec 14287 5 14288
spec 18678 1 18679
subst 18676 4300 4552 18680 18673
subst 18668 4300 17 18675 18681
mp 18665 18666 18682
intro 18683
mp 2558 2084 18684
intro 18685
gen 18686
mp 433 2084 18687
intro 18688
dne 18689
mp 3843 2084 18690
intro 18691
gen 18692
mp 433 2084 18693
intro 18694
dne 18695
intro 18696
intro 18697
gen 18698
gen 18699
gen 18700
mp 443 18664 18701
intro 18702
mp 347 2084 2520
intro 18704
dne 18705
mp 265 2084 18706
mp 269 2497 2084
mp 265 18708 2084
mp 252 18709 2084
mp 1950 18710 2084
intro 18711
intro 18712
intro 18713
gen 18714
mp 420 18707 18715
intro 18716
intro 18717
mp 424 2084 18718
spec 415 1 2084
mp 265 18720 2084
mp 349 18721 2084
imp 684 274
imp 265 18723
spec 18724 1 2084
mp 265 18725 2084
mp 252 18726 2084
mp 269 18727 2084
intro 18728
mp 252 2084 2084
intro 18730
intro 18731
mp 406 2084 18732
intro 18733
dne 18734
mp 252 18729 18735
intro 18736
mp 406 2084 2520
intro 18738
dne 18739
mp 265 18737 18740
intro 18741
mp 407 2084 2084
intro 18743
intro 18744
mp 409 2084 18745
intro 18746
dne 18747
mp 407 18742 18748
intro 18749
mp 409 2084 7701
intro 18751
dne 18752
mp 269 18750 18753
intro 18754
mp 410 18755 2084
mp 89 2084 18756
intro 18757
gen 18758
mp 412 18722 18759
intro 18760
dne 18761
intro 18762
dne 18763
intro 18764
mp 420 2084 2084
intro 18766
intro 18767
mp 422 2084 18768
intro 18769
dne 18770
mp 420 18765 18771
intro 18772
mp 422 2084 2520
intro 18774
dne 18775
mp 265 18773 18776
intro 18777
mp 423 18778 2084
intro 18779
mp 425 18719 18780
intro 18781
gen 18782
mp 429 18703 18783
intro 18784
spec 375 1 2084
mp 265 18786 2084
mp 349 18787 2084
imp 684 89
imp 265 18789
imp 18790 89
imp 18791 89
imp 273 18792
imp 18793 89
imp 18794 89
all 18795
imp 18796 89
spec 18795 1 2084
imp 18341 89
imp 18799 265
imp 393 18800
spec 225 51 2084
spec 18801 1 18802
spec 387 1 2084
spec 386 5 18804
mp 269 18805 2084
= 0 5
spec 5966 5 5967
= 389 260
imp 18809 89
all 18810
imp 18811 89
imp 265 393
imp 18812 18813
spec 5624 260 5625
spec 18814 5 18815
spec 117 51 2084
mp 18812 18816 18817
mp 358 18818 2084
mp 533 18808 18819
mp 18807 18820 4365
intro 18821
mp 384 18806 18822
mp 206 18823 5903
intro 18824
mp 2799 5902 18825
mp 393 18803 18826
refl 51
law 18828
subst 313 51 1 2084 18829
mp 313 2084 18830
intro 18831
mp 18799 18827 18832
mp 265 2084 18833
spec 224 5 15555
mp 384 7971 18822
mp 219 18835 18836
mp 364 18837 2084
mp 252 18834 18838
intro 18839
mp 407 7699 18840
intro 18841
mp 410 18798 18842
intro 18843
intro 18844
mp 364 2084 2084
intro 18846
intro 18847
mp 366 2084 18848
intro 18849
dne 18850
mp 364 18845 18851
intro 18852
mp 341 2084 2084
intro 18854
intro 18855
mp 366 2084 18856
intro 18857
dne 18858
mp 341 18853 18859
intro 18860
mp 367 2084 2084
intro 18862
intro 18863
mp 369 2084 18864
intro 18865
dne 18866
mp 367 18861 18867
intro 18868
mp 369 2084 7701
intro 18870
dne 18871
mp 269 18869 18872
intro 18873
mp 370 18874 2084
mp 18797 2084 18875
intro 18876
gen 18877
mp 372 18788 18878
intro 18879
dne 18880
intro 18881
intro 18882
gen 18883
mp 416 18785 18884
intro 18885
= 5094 17
imp 18887 89
all 18888
imp 18889 89
= 128 163
imp 18891 89
all 18892
imp 18893 89
= 143 161
imp 18895 89
all 18896
imp 18897 89
= 162 5
imp 18899 89
all 18900
imp 18901 89
imp 18902 889
imp 18898 18903
spec 11596 70 11597
spec 18904 5 18905
= 143 1580
imp 18907 89
all 18908
imp 18909 89
imp 393 18910
spec 399 17 2084
spec 18911 1 18912
mp 393 18913 5906
mp 18894 18906 18914
imp 6371 18902
spec 125 70 2084
spec 18916 5 18917
mp 337 18918 2084
mp 18890 18915 18919
intro 18920
= 163 430
subst 18922 1 0 2084 4041
subst 6371 5134 0 5150 18923
subst 1692 70 0 18924 6384
mp 383 2084 18925
intro 18926
mp 207 18921 18927
mp 132 2084 18928
intro 18929
gen 18930
mp 339 2084 18931
intro 18932
dne 18933
intro 18934
intro 18935
gen 18936
gen 18937
mp 404 18886 18938
intro 18939
+ 3952 1
= 18941 69
imp 18942 89
all 18943
imp 18944 89
= 25 3952
imp 18946 89
all 18947
imp 18948 89
= 128 3178
imp 18950 89
all 18951
imp 18952 89
+ 3178 1
= 18954 5
imp 18955 89
all 18956
imp 18957 89
imp 18958 136
imp 18953 18959
spec 13274 1962 13275
spec 18960 59 18961
= 5 1962
imp 1692 136
spec 125 5 2084
spec 18964 1962 18965
= 1 3952
refl 1962
law 18968
subst 18967 1962 5 8751 18969
mp 18963 18966 18970
mp 18949 18962 18971
= 18954 163
imp 18973 89
all 18974
imp 18975 89
imp 393 18976
imp 4626 18977
= 162 1580
imp 18979 89
all 18980
imp 18981 89
imp 123 18982
imp 13322 18983
all 18984
= 5202 163
imp 18986 89
all 18987
imp 18988 89
imp 123 18989
imp 5668 18990
all 18991
all 18992
spec 172 5 2084
spec 18993 5 18994
spec 18985 51 18995
spec 18978 1 18996
mp 4622 18997 4648
mp 393 18998 2084
mp 18945 18972 18999
intro 19000
gen 19001
gen 19002
mp 400 18940 19003
intro 19004
mp 206 2084 7998
intro 19006
intro 19007
intro 19008
gen 19009
gen 19010
mp 388 19005 19011
intro 19012
spec 49 1 2084
= 1 5352
refl 48
law 19016
subst 19015 48 5 2084 19017
subst 1692 48 0 19014 19018
mp 383 2084 19019
intro 19020
gen 19021
mp 379 2084 19022
intro 19023
dne 19024
intro 19025
gen 19026
mp 382 19013 19027
intro 19028
imp 1480 89
imp 19030 89
imp 341 19031
imp 19032 89
imp 19033 89
imp 273 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
spec 19037 1 2084
mp 364 18854 2084
intro 19041
mp 367 7699 19042
intro 19043
mp 370 19040 19044
intro 19045
mp 19039 2084 19046
intro 19047
dne 19048
intro 19049
intro 19050
gen 19051
mp 345 2518 19052
intro 19053
mp 348 2084 19054
intro 19055
dne 19056
intro 19057
intro 19058
gen 19059
mp 376 19029 19060
intro 19061
imp 1693 349
imp 326 19063
imp 438 19064
spec 353 5 2084
spec 19065 1 19066
mp 340 19067 2084
= 51 5
imp 265 18799
spec 204 51 2084
spec 19070 5 19071
mp 358 19072 2084
subst 1480 5 51 2084 3065
mp 19069 19073 19074
intro 19075
mp 315 19068 19076
imp 4753 1693
spec 204 5 2084
spec 19078 1 19079
mp 201 19080 2084
mp 202 19077 19081
intro 19082
intro 19083
intro 19084
gen 19085
gen 19086
mp 363 19062 19087
intro 19088
mp 345 2084 2084
intro 19090
intro 19091
mp 347 2084 19092
intro 19093
dne 19094
spec 344 5 19095
mp 340 19096 2084
mp 315 19097 2084
mp 119 2084 19098
intro 19099
intro 19100
intro 19101
intro 19102
gen 19103
gen 19104
mp 354 19089 19105
intro 19106
imp 4753 89
imp 19108 553
spec 258 5 2084
spec 19109 1 19110
mp 301 2084 2084
intro 19112
intro 19113
mp 303 2084 19114
intro 19115
dne 19116
mp 298 2084 2084
intro 19118
intro 19119
mp 300 19117 19120
intro 19121
dne 19122
spec 297 5 19123
mp 358 19124 2084
mp 201 19125 2084
mp 2038 19126 2084
intro 19127
mp 327 2084 2084
intro 19129
intro 19130
mp 329 2084 19131
intro 19132
dne 19133
mp 326 19134 2084
mp 304 19128 19135
intro 19136
mp 256 19111 19137
mp 219 2084 19138
intro 19139
mp 325 2084 2084
intro 19141
intro 19142
mp 329 2084 19143
intro 19144
dne 19145
mp 324 19146 2084
subst 342 1 51 19147 3076
subst 553 51 1 19148 18819
mp 219 2084 19149
intro 19150
mp 326 19140 19151
intro 19152
dne 19153
intro 19154
gen 19155
intro 19156
intro 19157
gen 19158
gen 19159
mp 336 19107 19160
intro 19161
spec 310 1 2084
spec 309 1 19163
mp 393 18803 5906
mp 18799 19165 18832
mp 265 19164 19166
mp 92 19167 7935
imp 330 89
all 19169
imp 19170 89
spec 19169 1 2084
mp 312 2084 2084
intro 19173
dne 19174
intro 19175
mp 314 2084 19176
mp 316 19177 7937
intro 19178
mp 319 19172 19179
intro 19180
mp 19171 2084 19181
intro 19182
gen 19183
mp 285 19168 19184
intro 19185
dne 19186
mp 322 2084 19187
intro 19188
* 260 1
= 19190 5
imp 19191 89
all 19192
imp 19193 89
= 261 260
imp 19195 89
all 19196
imp 19197 89
spec 309 260 19163
spec 107 260 2084
mp 19198 19199 19200
* 260 0
= 19202 0
= 19190 0
imp 19204 89
spec 19205 0 2084
= 19202 1
* 18482 0
mul0 18482
law 19209
* 1 0
= 19202 19211
refl 19202
law 19213
subst 19212 260 18482 18500 19214
subst 19207 19208 0 19210 19215
mp 19203 19206 19216
intro 19217
subst 19194 0 1 5970 19218
mp 19194 19201 19219
mp 285 19220 19184
intro 19221
dne 19222
mp 322 2084 19223
intro 19224
mp 207 19189 19225
intro 19226
dne 19227
mp 322 2084 19228
intro 19229
= 51 51
imp 313 19231
= 7 51
imp 19233 89
all 19234
imp 19235 89
imp 19236 417
imp 265 19237
all 19238
imp 19239 89
imp 97 19240
imp 19241 89
imp 19242 89
imp 2512 19243
imp 19244 89
imp 341 19245
imp 19246 89
imp 19232 19247
imp 19248 89
spec 320 51 2084
intro 18829
mp 19232 2084 19251
mp 313 2084 2084
intro 19253
dne 19254
intro 19255
mp 19246 19252 19256
intro 19257
mp 19249 19250 19258
intro 19259
mp 322 2084 19260
intro 19261
mp 341 19230 19262
intro 19263
dne 19264
gen 19265
mp 323 19162 19266
intro 19267
= 7 6
imp 19269 89
all 19270
imp 19271 89
imp 7842 274
imp 265 19273
imp 307 89
spec 289 5 2084
mp 19275 19276 2084
spec 298 208 19277
spec 19274 1 19278
mp 265 19279 2084
spec 107 208 2084
mp 19272 19280 19281
mp 269 19282 2084
intro 19283
dne 19284
intro 19285
intro 19286
gen 19287
gen 19288
mp 311 19268 19289
intro 19290
all 19274
imp 277 19292
all 19293
imp 15325 417
imp 265 19295
all 19296
ind 277
intro 15352
intro 19299
gen 19300
mp 19297 19298 19301
imp 2471 89
all 19303
imp 19304 89
spec 19303 5 2084
spec 246 5 4738
mp 7842 19307 2084
mp 219 2456 19308
mp 405 2495 2084
mp 123 19309 19310
subst 265 1 5 19311 2084
mp 358 2084 19312
subst 294 1 5 19311 2084
mp 2038 2084 19314
mp 2041 19315 2084
intro 19316
mp 2044 19313 19317
intro 19318
mp 2047 19306 19319
intro 19320
mp 19305 2084 19321
mp 89 2084 19322
intro 19323
spec 2040 1 2084
mp 265 19325 2084
mp 252 19326 2084
mp 273 19327 2084
mp 89 2084 19328
intro 19329
mp 405 19324 19330
intro 19331
dne 19332
intro 19333
intro 19334
intro 19335
gen 19336
intro 19337
gen 19338
mp 19294 19302 19339
intro 19340
gen 19341
mp 290 19291 19342
intro 19343
mp 201 2084 13126
intro 19345
dne 19346
intro 19347
gen 19348
gen 19349
mp 259 19344 19350
intro 19351
mp 219 18835 7594
spec 18964 1 18965
subst 342 1 5 2084 3076
mp 119 19354 19355
mp 123 2084 19356
intro 19357
mp 364 19353 19358
intro 19359
gen 19360
gen 19361
mp 255 19352 19362
intro 19363
+ 9039 1
= 19365 16257
imp 19366 89
all 19367
imp 19368 89
= 7350 18
imp 19370 89
all 19371
imp 19372 89
imp 19373 13271
all 19374
spec 181 5 2084
spec 19375 1 19376
spec 179 51 19377
= 184 16257
imp 19379 89
all 19380
imp 19381 89
= 19365 183
imp 19383 89
all 19384
imp 19385 89
+ 9041 1
= 19387 568
imp 19388 89
all 19389
imp 19390 89
= 19387 5
imp 19392 89
all 19393
imp 19394 89
imp 4753 19395
imp 19391 19396
+ 9078 1
= 19398 17
imp 19399 89
all 19400
imp 19401 89
= 19398 5
imp 19403 89
all 19404
imp 19405 89
imp 123 19406
imp 19402 19407
all 19408
spec 140 16257 2084
spec 19409 6 19410
spec 19397 16283 19411
= 16257 6
imp 16260 19395
spec 125 16257 2084
spec 19414 6 19415
subst 18031 6 13951 16272 18033
subst 16260 13951 6 19417 16258
mp 19413 19416 19418
mp 19386 19412 19419
= 7 16257
imp 19421 89
all 19422
imp 19423 89
imp 201 4753
imp 5686 19425
spec 9738 208 9739
spec 19426 16283 19427
mp 188 19428 2084
= 208 16283
imp 16282 201
spec 125 208 2084
spec 19431 16283 19432
subst 16286 16283 389 16285 16300
subst 16282 389 16283 19434 16302
mp 19430 19433 19435
mp 19424 19429 19436
mp 19382 19420 19437
mp 19369 19378 19438
intro 19439
gen 19440
gen 19441
mp 248 19364 19442
intro 19443
imp 132 89
= 236 235
= 235 4398
imp 19447 4802
imp 16231 19448
= 4398 236
imp 19450 1691
imp 13271 19451
all 19452
spec 241 5 2084
spec 19453 17 19454
spec 19449 1 19455
imp 18156 633
spec 221 17 2084
spec 19457 5 19458
mp 19445 19459 2084
mp 644 19456 19460
* 127 6
= 1 19462
refl 235
law 19464
subst 19463 235 236 2084 19465
mp 19446 19461 19466
subst 1480 5 17 19467 3065
mp 37 2084 19468
intro 19469
= 4398 235
imp 19471 9431
imp 147 19472
* 142 208
= 19474 236
imp 19475 5421
imp 7369 19476
all 19477
spec 241 17 2084
spec 19478 5 19479
spec 19473 1 19480
mp 132 19481 2084
mp 237 19482 2084
mp 37 2084 19483
intro 19484
mp 19445 19470 19485
intro 19486
dne 19487
intro 19488
gen 19489
gen 19490
gen 19491
mp 245 19444 19492
intro 19493
= 17461 0
= 142 143
= 1 13965
refl 5145
law 19498
subst 19497 5145 127 5147 19499
subst 19496 0 1 5970 19500
subst 7463 128 17 2084 19501
intro 19502
= 18027 0
= 14430 0
imp 19505 206
spec 233 64 2084
spec 19506 1 19507
+ 3921 5
= 19509 1
= 1 18165
mulS 1 5
law 19512
refl 17461
law 19514
subst 19511 17461 18027 19513 19515
subst 19510 17461 0 2084 19516
mp 19504 19508 19517
mp 206 19503 19518
intro 19519
+ 19462 17461
+ 19462 0
= 19521 19522
+ 1 18165
= 19524 16288
= 18165 0
imp 19525 19526
+ 1 18170
= 19528 13
= 18170 5
imp 19529 19530
all 19531
spec 46 17461 2084
spec 19532 0 19533
spec 19527 19462 19534
* 142 183
+ 19536 18165
= 19537 1
* 128 6
* 7229 183
= 19540 1
* 17 6
* 127 183
= 19543 1
+ 19536 0
= 1 19545
add0 19462
law 19547
refl 19522
law 19549
subst 19546 19522 19462 19548 19550
= 1 19536
refl 19462
law 19553
subst 19552 19462 19542 2084 19554
subst 19544 19462 19522 19551 19555
* 1 183
= 19540 19557
refl 19539
law 19559
subst 19558 128 17 2084 19560
subst 19541 19542 19522 19556 19561
+ 1937 127
+ 64 19563
+ 1 19564
= 1 19540
* 6881 13951
+ 5 142
* 19568 9019
= 19569 1
+ 1 64
+ 19571 19563
+ 16523 1
+ 5 14430
= 19573 19574
spec 22 64 13742
spec 19575 19563 19576
* 1 13951
* 127 13951
+ 19578 19579
* 5 9019
* 142 9019
+ 19581 19582
= 19583 1
+ 19571 19579
+ 16523 19582
= 19586 19573
= 19582 1
+ 127 1937
spec 6470 1937 6471
+ 3178 163
+ 3984 161
= 19592 1
+ 127 163
+ 142 161
= 19595 143
refl 19594
law 19597
subst 19596 163 1937 4447 19598
= 19592 16808
spec 53 127 2084
refl 19591
law 19602
subst 19600 3178 127 19601 19603
subst 19593 19594 19589 19599 19604
* 142 389
+ 3984 1582
= 19606 19607
spec 16593 51 16594
spec 19608 5 19609
subst 19588 19591 19589 19605 19610
subst 19588 19589 19563 19590 19611
refl 19585
law 19613
subst 19587 19579 19563 19612 19614
+ 1 19582
= 19583 19616
= 19581 1
+ 52 64
+ 1962 3921
+ 1 3921
= 19620 19621
refl 19619
law 19623
subst 19622 52 1 13851 19624
spec 13858 5 13859
subst 19618 19619 19571 19625 19626
refl 19580
law 19628
subst 19617 19578 19571 19627 19629
subst 19584 19585 19572 19615 19630
* 19568 1
+ 59 1582
= 19632 19633
spec 79 127 13869
spec 19634 13951 19635
subst 19570 19580 19572 19631 19636
subst 19570 19572 19565 19577 19637
* 6881 6
* 19568 183
= 19640 19632
refl 19639
law 19642
subst 19641 6 13951 16272 19643
spec 6470 1 6471
subst 19558 128 6881 19645 19560
subst 19541 19639 19567 19644 19646
subst 19541 19567 19565 19638 19647
subst 19566 19539 19565 19648 19560
+ 19563 19571
+ 1812 142
+ 19651 16523
= 19652 1
+ 64 127
+ 1 19654
+ 1937 19655
+ 3921 142
+ 5 19657
+ 1812 19658
= 19659 1
+ 1937 19654
+ 1 19661
+ 1812 19657
+ 5 19663
= 19664 8
+ 1812 14430
+ 3921 15708
= 19666 19667
spec 16700 64 16701
spec 19668 127 19669
refl 19662
law 19671
subst 19665 19661 19564 19670 19672
spec 16700 1 16701
spec 15710 19654 19674
subst 19660 19662 19565 19673 19675
+ 127 19571
+ 1937 19677
+ 142 16523
+ 1812 19679
= 19680 15708
= 19679 1
+ 127 64
+ 1 19683
+ 142 3921
+ 5 19685
= 19686 8
spec 6470 64 6471
refl 19684
law 19689
subst 19687 19683 19654 19688 19690
spec 9073 64 14198
subst 19682 19684 19655 19691 19692
refl 19678
law 19694
subst 19681 19677 19655 19693 19695
+ 19651 1
+ 1812 143
= 19697 19698
+ 1051 5
+ 19700 1
= 19701 16696
all 19702
spec 23 1937 2084
spec 19703 127 19704
spec 19699 19571 19705
subst 19653 19678 19656 19696 19706
subst 19653 19656 19565 19676 19707
+ 19563 17461
+ 19651 18165
= 19710 19697
= 18165 1
= 18165 59
subst 19713 6 13951 16272 19515
subst 19712 19578 19571 19627 19714
refl 19709
law 19716
subst 19711 17461 19571 19715 19717
= 19537 19524
= 19536 1
= 19536 1582
subst 19721 6 13951 16272 19554
subst 19720 19579 19563 19612 19722
refl 19521
law 19724
subst 19719 19462 19563 19723 19725
subst 19538 19709 19650 19718 19726
subst 19538 19650 19565 19708 19727
subst 19538 19565 19539 19649 19728
subst 19538 19539 19522 19562 19729
mp 19523 19535 19730
mp 19495 19520 19731
mp 9431 2084 19732
intro 19733
gen 19734
mp 131 2084 19735
intro 19736
dne 19737
intro 19738
intro 19739
gen 19740
gen 19741
gen 19742
mp 242 19494 19743
intro 19744
+ 5 208
= 19746 0
= 208 0
imp 19747 19748
imp 232 19749
all 19750
= 16288 0
imp 19752 5948
ind 232
mp 19753 19754 5964
= 9 0
nz 8
law 19757
s 18
= 19759 1
+ 17 6
= 1 19761
addS 5 1
law 19763
refl 19746
law 19765
subst 19762 19746 9 19764 19766
subst 19760 19746 0 2084 19767
mp 19756 19758 19768
intro 19769
dne 19770
intro 19771
intro 19772
gen 19773
mp 19751 19755 19774
gen 19775
mp 234 19745 19776
intro 19777
spec 9738 1 9739
spec 4755 5 19779
spec 10748 1 10749
mp 123 19781 2084
mp 202 19782 2084
mp 201 19780 19783
mp 219 19784 2084
mp 11823 11824 19785
intro 19786
dne 19787
intro 19788
intro 19789
gen 19790
gen 19791
mp 230 19778 19792
intro 19793
mp 207 17776 2084
= 816 127
imp 19796 89
all 19797
imp 19798 89
spec 19797 1 2084
+ 815 5
= 19801 1
= 1 148
refl 150
law 19804
subst 19803 150 17 2084 19805
subst 1461 17 150 19806 6006
= 19801 143
+ 51 6881
+ 127 208
+ 142 6
= 1 19811
= 19811 1
+ 142 13951
= 19814 1
+ 51 7229
= 19816 389
refl 9069
law 19818
subst 19817 128 6881 19645 19819
+ 142 389
+ 51 143
= 19821 19822
spec 14190 51 14191
spec 19823 1 19824
subst 19815 9069 19809 19820 19825
= 19811 143
refl 19810
law 19828
subst 19827 208 389 16302 19829
subst 19813 9068 19809 19826 19830
subst 19812 19810 19809 19831 19829
+ 9021 1
+ 9066 5
= 19834 1
+ 9066 1
= 19836 19822
spec 15723 127 15724
spec 19837 1 19838
subst 19835 9069 19809 19820 19839
= 19801 13
refl 919
law 19842
subst 19841 568 9021 14756 19843
subst 19802 19833 19809 19840 19844
subst 19802 19809 19810 19832 19845
subst 19808 208 5 7838 19846
subst 19802 150 17 19807 19847
mp 4746 19800 19848
intro 19849
mp 19799 2084 19850
intro 19851
gen 19852
mp 211 19795 19853
intro 19854
dne 19855
mp 4749 2084 19856
intro 19857
= 127 128
subst 19859 0 1 5970 8787
subst 2968 25 5 2084 19860
mp 37 2084 19861
intro 19862
dne 19863
mp 4749 2084 19864
intro 19865
mp 207 19858 19866
intro 19867
dne 19868
mp 4749 2084 19869
intro 19870
gen 19871
mp 122 2084 19872
intro 19873
dne 19874
intro 19875
intro 19876
gen 19877
gen 19878
mp 226 19794 19879
intro 19880
= 8 183
imp 19882 89
all 19883
imp 19884 89
imp 256 19885
all 19886
imp 221 19887
all 19888
imp 112 89
imp 19890 1433
all 19891
ind 221
mp 112 2084 5901
intro 19894
dne 19895
intro 19896
gen 19897
mp 19892 19893 19898
spec 190 1 2084
spec 189 17 19900
spec 19457 1 2084
imp 889 5647
spec 190 17 2084
spec 19903 1 19904
mp 136 19905 2084
subst 5619 208 5 7838 19906
mp 4749 2084 19907
intro 19908
mp 557 19902 19909
mp 553 19901 19910
subst 18152 208 5 7838 19911
mp 4657 2084 19912
intro 19913
gen 19914
mp 211 19795 19915
intro 19916
dne 19917
mp 19885 2084 19918
intro 19919
spec 112 6 2084
subst 18086 0 1 5970 19921
mp 19885 2084 19922
intro 19923
mp 207 19920 19924
intro 19925
dne 19926
intro 19927
gen 19928
intro 19929
gen 19930
mp 19889 19899 19931
mp 222 19881 19932
intro 19933
imp 19748 89
= 6 208
imp 19936 89
all 19937
imp 19938 89
imp 19935 19939
imp 213 19940
all 19941
imp 5948 89
= 0 208
imp 19944 89
all 19945
imp 19946 89
imp 19943 19947
ind 213
mp 5948 2084 2807
intro 19950
dne 19951
intro 19952
mp 19948 19949 19953
= 208 208
spec 19937 1 2084
refl 208
law 19957
mp 19955 19956 19958
intro 19959
intro 19960
intro 19961
gen 19962
mp 19942 19954 19963
mp 214 19934 19964
intro 19965
mp 201 19780 2084
spec 125 1 2084
spec 124 5 19968
subst 1480 5 1 2084 3065
mp 342 19969 19970
mp 219 19967 19971
mp 11823 11824 19972
intro 19973
intro 19974
gen 19975
gen 19976
mp 205 19966 19977
intro 19978
nz 1
law 19980
= 19746 6386
+ 1 6
= 19983 16288
= 6 0
imp 19984 19985
+ 1 183
= 19987 13
= 183 5
imp 19988 19989
all 19990
spec 46 208 2084
spec 19991 0 19992
spec 19986 5 19993
= 19761 1
= 1 8781
refl 6386
law 19997
subst 19996 6386 5 6388 19998
subst 16241 5 6386 19999 2084
+ 17 13951
= 20001 1
+ 17 389
= 20003 16250
spec 14034 51 14035
spec 20004 1 20005
subst 20002 15208 16238 16248 20006
= 19761 25
subst 20008 208 389 16302 19766
subst 19995 15207 16238 20007 20009
subst 19995 16238 7 16277 20010
subst 19995 7 6386 20000 20011
mp 19982 19994 20012
mp 19748 19981 20013
mp 89 2084 20014
intro 20015
gen 20016
mp 194 2084 20017
intro 20018
dne 20019
intro 20020
gen 20021
mp 197 19979 20022
intro 20023
spec 5684 1 2084
+ 568 5
= 20026 208
= 1 150
refl 25
law 20029
subst 20028 25 5 2084 20030
subst 1480 5 25 20031 3065
= 20026 1
+ 51 42
s 25
s 150
= 1 20036
= 20036 1
+ 42 51
+ 6846 51
= 20040 1
+ 1 9019
spec 15209 17 15211
+ 1 9039
+ 5 9041
= 20045 8
refl 20044
law 20047
subst 20046 9039 9019 9040 20048
+ 6846 1
= 20050 14032
spec 22 17 13742
spec 20051 51 20052
subst 20041 20044 20042 20049 20053
subst 20041 20042 20034 20043 20054
s 42
= 1 20040
+ 42 0
s 20058
+ 6846 0
s 20060
= 20061 208
add0 42
law 20063
refl 20059
law 20065
subst 20062 20058 42 20064 20066
addS 42 0
law 20068
subst 20041 20059 20056 20067 20069
refl 20039
law 20071
subst 20057 20039 20056 20070 20072
= 20036 208
refl 20035
law 20075
subst 20074 25 42 6884 20076
subst 20038 20056 20039 20073 20077
subst 20038 20039 20034 20055 20078
subst 20037 20035 20034 20079 20076
+ 9021 5
= 20081 1
+ 51 150
= 20083 389
refl 16250
law 20085
subst 20084 25 42 6884 20086
= 19833 9069
spec 15723 17 15724
spec 20088 1 20089
subst 20082 16250 20034 20087 20090
= 20026 13
refl 184
law 20093
subst 20092 183 9019 9056 20094
subst 20033 16249 20034 20091 20095
subst 20033 20034 20035 20080 20096
subst 20027 25 5 20032 20097
mp 185 20025 20098
intro 20099
mp 5686 2084 20100
intro 20101
gen 20102
mp 122 2084 20103
intro 20104
dne 20105
intro 20106
gen 20107
gen 20108
mp 191 20024 20109
intro 20110
spec 145 1 2084
+ 128 5
= 20113 18
= 7350 128
= 7229 127
imp 20115 20116
= 11303 8
= 11302 5
imp 20118 20119
all 20120
spec 40 128 2084
spec 20121 17 20122
spec 20117 5 20123
+ 7229 17
= 20125 1
+ 1 6846
+ 148 5
= 1 20128
= 20128 1
+ 7148 5
= 20131 1
+ 5 6881
spec 32 127 14050
+ 17 7229
= 20135 25
refl 14032
law 20137
subst 20136 128 6881 19645 20138
+ 7148 1
+ 17 143
= 20140 20141
spec 13700 127 13701
spec 20142 1 20143
subst 20132 14032 20133 20139 20144
subst 20132 20133 20127 20134 20145
= 20128 13
refl 174
law 20148
subst 20147 150 6846 7173 20149
subst 20130 20050 20127 20146 20150
subst 20129 174 20127 20151 20149
+ 6881 5
+ 19568 17
= 20154 1
+ 1 150
+ 5 148
= 20157 8
refl 20156
law 20159
subst 20158 150 6846 7173 20160
+ 19568 1
= 20162 9072
spec 22 127 13742
spec 20163 5 20164
subst 20155 20156 20127 20161 20165
= 20125 42
refl 20113
law 20168
subst 20167 128 6881 19645 20169
subst 20126 20153 20127 20166 20170
subst 20126 20127 174 20152 20171
subst 20126 174 18 2084 20172
mp 20114 20124 20173
mp 129 20112 20174
intro 20175
mp 147 2084 20176
intro 20177
gen 20178
mp 177 2084 20179
intro 20180
dne 20181
intro 20182
gen 20183
gen 20184
gen 20185
mp 182 20111 20186
intro 20187
+ 1291 1
= 20189 161
imp 20190 89
all 20191
imp 20192 89
+ 8884 1
= 20194 1291
imp 20195 89
all 20196
imp 20197 89
+ 1937 1582
+ 1291 20199
= 20200 161
spec 20196 20199 2084
+ 1812 64
+ 8884 20203
= 20204 1211
= 1 13590
refl 736
law 20207
subst 20206 736 142 2084 20208
subst 2108 142 736 20209 5807
* 13590 5
+ 1812 20211
+ 8884 20212
* 13590 1
= 20213 20214
= 1 7229
refl 128
law 20217
subst 20216 128 17 2084 20218
subst 1461 17 128 20219 6006
= 20213 1
+ 1937 1051
+ 4418 20222
+ 64 20223
* 736 128
* 13590 7229
= 1 20226
= 20226 1
+ 5 488
* 20229 6881
+ 17 769
* 20231 19568
= 20232 1
+ 64 1937
+ 4418 1051
+ 20234 20235
+ 3921 1812
+ 1091 3585
+ 20237 20238
= 20239 1
+ 1937 20235
+ 64 20241
+ 1812 20238
+ 3921 20243
= 20244 14430
+ 1812 13670
+ 1091 15708
= 20246 20247
spec 16700 4418 16701
spec 20248 1051 20249
refl 20242
law 20251
subst 20245 20241 20223 20250 20252
+ 20237 1
= 20254 19667
spec 14540 1937 14541
spec 20255 20235 20256
subst 20240 20242 20224 20253 20257
* 5 6881
* 488 6881
+ 20259 20260
* 17 19568
* 769 19568
+ 20262 20263
= 20264 1
+ 20234 20260
+ 20237 20263
= 20267 20254
= 20263 1
+ 1549 1291
+ 4261 8884
= 20271 1
+ 4418 1291
+ 1091 8884
= 20274 13670
spec 14259 127 14260
refl 20273
law 20277
subst 20275 1291 1051 20276 20278
+ 1 8884
= 20271 20280
refl 20270
law 20282
subst 20281 1549 4418 14261 20283
subst 20272 20273 20235 20279 20284
* 769 8
+ 4261 2563
= 20286 20287
spec 7645 1 7646
spec 20288 127 20289
subst 20269 20270 20235 20285 20290
refl 20266
law 20292
subst 20268 20260 20235 20291 20293
+ 1 20263
= 20264 20295
= 20262 1
+ 59 1937
+ 69 1812
= 20299 16545
refl 20298
law 20301
subst 20300 59 64 3836 20302
spec 13807 1 13808
spec 72 127 20304
subst 20297 20298 20234 20303 20305
refl 20261
law 20307
subst 20296 20259 20234 20306 20308
subst 20265 20266 20236 20294 20309
* 20231 1
+ 70 2563
= 20311 20312
* 150 1
+ 430 59
= 20314 20315
all 20316
spec 80 5 2084
spec 20317 488 20318
spec 20313 6881 20319
subst 20233 20261 20236 20310 20320
subst 20233 20236 20224 20258 20321
* 20229 128
* 20231 7229
= 20324 20311
refl 20323
law 20326
subst 20325 128 6881 19645 20327
* 1 7229
= 20226 20329
spec 6953 5 6954
refl 20225
law 20332
subst 20330 736 20229 20331 20333
subst 20228 20323 20230 20328 20334
subst 20228 20230 20224 20322 20335
subst 20227 20225 20224 20336 20333
+ 4418 1937
+ 64 20338
+ 1051 20339
+ 1091 1812
+ 3921 20341
+ 3585 20342
= 20343 1
+ 1051 20338
+ 64 20345
+ 3585 20341
+ 3921 20347
= 20348 14430
= 20347 1
+ 1051 1937
+ 4418 20351
+ 3585 1812
+ 1091 20353
= 20354 13670
+ 3585 1
+ 1 3585
= 20356 20357
spec 15 1051 2084
spec 20358 1937 20359
refl 20352
law 20361
subst 20355 20351 20222 20360 20362
+ 3585 13670
+ 1091 20356
= 20364 20365
+ 4210 8
+ 4210 1
+ 5 20368
= 20367 20369
all 20370
spec 34 1051 2084
spec 20371 4418 20372
spec 20366 1937 20373
subst 20350 20352 20223 20363 20374
refl 20346
law 20376
subst 20349 20345 20223 20375 20377
+ 3585 14430
+ 3921 20356
= 20379 20380
spec 20371 64 20372
spec 20381 20338 20382
subst 20344 20346 20224 20378 20383
* 736 1
+ 1937 20385
+ 1051 20386
+ 3585 20212
= 20388 20356
= 20212 1
+ 64 4418
+ 1937 20391
+ 3921 1091
+ 1812 20393
= 20394 1
+ 1937 4418
+ 64 20396
+ 1812 1091
+ 3921 20398
= 20399 14430
spec 16546 4418 16547
refl 20397
law 20402
subst 20400 20396 20338 20401 20403
spec 19668 4418 19669
subst 20395 20397 20339 20404 20405
= 20212 15708
= 20211 1
* 20229 1
* 20231 5
= 20410 1
+ 59 1549
+ 69 4261
= 20413 1
+ 64 1549
+ 3921 4261
= 20416 14430
refl 20415
law 20418
subst 20417 1549 4418 14261 20419
= 20413 7614
refl 20412
law 20422
subst 20421 59 64 3836 20423
subst 20414 20415 20391 20420 20424
spec 20313 1 20319
subst 20411 20412 20391 20425 20426
= 20211 64
refl 20385
law 20429
subst 20428 736 20229 20331 20430
subst 20408 20409 20391 20427 20431
refl 20386
law 20433
subst 20407 20385 20391 20432 20434
subst 20390 20392 20339 20406 20435
refl 20387
law 20437
subst 20389 20386 20339 20436 20438
+ 1 20212
= 20213 20440
+ 1291 20386
refl 20442
law 20443
subst 20441 1291 1051 20276 20444
subst 20221 20387 20340 20439 20445
subst 20221 20340 20224 20384 20446
subst 20221 20224 20225 20337 20447
subst 20215 128 17 20220 20448
subst 20205 736 142 20210 20449
mp 20201 20202 20450
intro 20451
mp 20198 2084 20452
intro 20453
gen 20454
mp 131 2084 20455
intro 20456
dne 20457
mp 20193 2084 20458
intro 20459
gen 20460
mp 146 2084 20461
intro 20462
dne 20463
intro 20464
intro 20465
gen 20466
gen 20467
gen 20468
gen 20469
mp 173 20188 20470
intro 20471
+ 9012 1
= 20473 148
imp 20474 89
all 20475
imp 20476 89
+ 1294 1
= 20478 9012
imp 20479 89
all 20480
imp 20481 89
+ 9012 8
= 20483 148
spec 20480 8 2084
+ 1294 18
= 20486 6881
+ 13590 1
= 20486 20488
= 20486 1
+ 5 9063
+ 1 20491
+ 736 128
+ 13590 7229
= 1 20494
= 20494 1
+ 20229 6881
+ 20231 19568
= 20498 1
+ 1 9063
+ 5 20500
spec 32 9063 14050
+ 488 6881
+ 5 20503
+ 769 19568
+ 17 20505
= 20506 25
= 20505 1
+ 1 9012
+ 5 1294
= 20510 8
spec 6953 127 6954
refl 20509
law 20513
subst 20511 9012 9063 20512 20514
+ 776 8
+ 5 7082
= 20516 20517
all 20518
spec 34 488 2084
spec 20519 1 20520
spec 6837 127 20521
subst 20508 20509 20500 20515 20522
refl 20504
law 20524
subst 20507 20503 20500 20523 20525
+ 20231 1
+ 17 5669
= 20527 20528
spec 13700 488 13701
spec 20529 6881 20530
subst 20499 20504 20501 20526 20531
subst 20499 20501 20492 20502 20532
+ 20229 128
+ 20231 7229
= 20535 20527
refl 20534
law 20537
subst 20536 128 6881 19645 20538
+ 1 7229
= 20494 20540
refl 20493
law 20542
subst 20541 736 20229 20331 20543
subst 20496 20534 20497 20539 20544
subst 20496 20497 20492 20533 20545
subst 20495 20493 20492 20546 20543
+ 9063 13
+ 142 769
+ 20549 7293
= 20550 1
+ 1 20229
+ 127 20552
+ 5 20231
+ 142 20554
= 20555 1
+ 127 20229
+ 1 20557
+ 142 20231
+ 5 20559
= 20560 8
+ 142 25
= 20562 20141
spec 14190 5 14191
spec 20563 488 20564
refl 20558
law 20566
subst 20561 20557 20491 20565 20567
spec 9073 20229 14198
subst 20556 20558 20492 20568 20569
+ 488 13
+ 127 20571
+ 769 7293
+ 142 20573
= 20574 143
= 20573 1
+ 1 736
+ 5 13590
= 20578 8
refl 20577
law 20580
subst 20579 736 20229 20331 20581
spec 6837 5 20521
subst 20576 20577 20552 20582 20583
refl 20572
law 20585
subst 20575 20571 20552 20584 20586
+ 20549 1
+ 142 5669
= 20588 20589
= 7361 14187
all 20591
spec 23 127 2084
spec 20592 488 20593
spec 20590 13 20594
subst 20551 20572 20553 20587 20595
subst 20551 20553 20492 20570 20596
+ 9063 8
+ 20549 18
= 20599 20588
refl 20598
law 20601
subst 20600 8 13 7315 20602
+ 1 18
= 20486 20604
refl 20483
law 20606
subst 20605 9012 9063 20512 20607
subst 20490 20598 20548 20603 20608
subst 20490 20548 20492 20597 20609
subst 20490 20492 20493 20547 20610
subst 20489 128 17 20220 20611
subst 20487 736 142 20210 20612
mp 20484 20485 20613
intro 20614
mp 20482 2084 20615
intro 20616
gen 20617
mp 131 2084 20618
intro 20619
dne 20620
mp 20477 2084 20621
intro 20622
gen 20623
mp 146 2084 20624
intro 20625
dne 20626
intro 20627
intro 20628
gen 20629
gen 20630
gen 20631
gen 20632
mp 160 20472 20633
intro 20634
= 9071 17
spec 5666 8 2084
+ 488 18
= 20638 1
= 20638 13
= 1 11302
subst 20641 7229 127 2084 11432
refl 127
law 20643
subst 3795 127 7229 20642 20644
+ 1 19568
+ 11302 5
= 1 20647
= 20647 1
+ 11600 5
= 20650 1
+ 5 5793
spec 32 142 14050
+ 17 736
= 20654 25
spec 6592 1 6593
refl 9072
law 20657
subst 20655 143 5793 20656 20658
+ 11600 1
+ 17 5664
= 20660 20661
spec 13700 142 13701
spec 20662 1 20663
subst 20651 9072 20652 20659 20664
subst 20651 20652 20646 20653 20665
= 20647 13
spec 6592 5 6593
refl 7350
law 20669
subst 20667 7229 19568 20668 20670
subst 20649 20162 20646 20666 20671
subst 20648 7350 20646 20672 20670
+ 142 13
+ 488 7293
= 20675 1
+ 5 11302
= 20677 8
refl 20540
law 20679
subst 20678 7229 19568 20668 20680
spec 6838 1 6839
spec 14189 5 20682
subst 20676 20540 20646 20681 20683
= 20638 5664
refl 9071
law 20686
subst 20685 8 13 7315 20687
subst 20639 20674 20646 20684 20688
subst 20639 20646 7350 20673 20689
subst 20640 7229 127 20645 20690
subst 20639 128 17 20220 20691
mp 20636 20637 20692
intro 20693
mp 5668 2084 20694
intro 20695
gen 20696
mp 131 2084 20697
intro 20698
dne 20699
mp 13271 2084 20700
intro 20701
gen 20702
mp 131 2084 20703
intro 20704
dne 20705
intro 20706
intro 20707
gen 20708
gen 20709
gen 20710
mp 141 20635 20711
intro 20712
= 6386 1
spec 121 0 2084
= 8781 1
subst 20716 5 1 2084 6388
mp 20714 20715 20717
intro 20718
intro 20719
gen 20720
gen 20721
mp 126 20713 20722
intro 20723
= 16283 208
spec 115 51 2084
= 1 6
subst 20727 208 389 16302 19958
subst 16287 389 208 20728 16285
mp 20725 20726 20729
intro 20730
gen 20731
mp 118 20724 20732
intro 20733
spec 110 1 2084
mp 3 20735 5349
intro 20736
gen 20737
mp 113 20734 20738
intro 20739
= 16288 1
spec 105 0 2084
mp 20741 20742 16292
intro 20743
gen 20744
mp 108 20740 20745
intro 20746
= 19211 0
spec 100 0 2084
mul0 1
law 20750
mp 20748 20749 20751
intro 20752
gen 20753
mp 103 20747 20754
intro 20755
spec 95 1 2084
mp 56 20757 8025
intro 20758
gen 20759
mp 98 20756 20760
intro 20761
spec 90 51 2084
mp 53 20763 13851
intro 20764
gen 20765
mp 93 20762 20766
intro 20767
* 69 208
* 17 236
= 20769 20770
imp 84 20771
all 20772
* 59 0
* 5 19211
= 20774 20775
ind 84
* 69 0
= 20778 1
= 5134 70
= 1 5950
refl 19211
law 20782
subst 20781 19211 0 20751 20783
refl 5950
law 20785
subst 20780 0 19211 20784 20786
= 1 5134
mul0 5
law 20789
subst 20788 5950 0 20790 20786
subst 2798 5950 20775 20787 20791
mul0 59
law 20793
subst 20779 0 20775 20792 20794
mp 20776 20777 20795
* 618 6
= 20797 1
+ 82 69
* 618 5
+ 20800 618
= 20801 1
+ 83 69
+ 16941 618
= 20804 1
+ 59 5
* 17 20806
+ 69 17
* 127 20808
= 20809 430
= 1 19542
mulS 5 1
law 20812
refl 236
law 20814
subst 20811 236 20806 20813 20815
refl 20807
law 20817
subst 20810 20806 236 20816 20818
= 1 20809
* 127 1446
+ 16941 430
= 20821 20822
spec 14604 59 14605
spec 20823 5 20824
subst 20820 20807 20803 20825 20818
subst 20805 20807 20770 20819 20826
= 20801 16050
refl 20799
law 20829
subst 20828 82 83 2084 20830
subst 20802 20803 20770 20827 20831
mulS 69 1
law 20833
subst 20798 20799 20770 20832 20834
intro 20835
gen 20836
mp 20773 20796 20837
gen 20838
gen 20839
mp 87 20768 20840
intro 20841
* 7325 5
= 20843 1
* 1 18
* 5 7325
= 20846 1
+ 3833 64
+ 1937 3921
= 20849 1
+ 70 64
+ 163 3921
= 20852 5094
spec 66 1 2084
spec 65 5 20854
refl 20851
law 20856
subst 20853 64 59 20855 20857
= 20849 19621
spec 65 17 20854
refl 20848
law 20861
subst 20859 3833 70 20860 20862
subst 20850 20851 77 20858 20863
* 5 128
+ 1937 59
= 20865 20866
spec 73 17 13843
spec 20867 5 20868
subst 20847 20848 77 20864 20869
* 7325 1
* 1 7325
= 20871 20872
spec 66 18 2084
spec 20873 1 20874
subst 20844 20845 77 20870 20875
gen 20876
gen 20877
gen 20878
mp 81 20842 20879
intro 20880
* 17 19746
+ 69 235
= 20882 20883
imp 72 20884
all 20885
* 5 16288
+ 59 5950
= 20887 20888
ind 72
* 17 6386
= 20891 1
= 69 1
+ 59 0
+ 69 0
= 20895 1446
refl 20894
law 20897
subst 20896 0 5950 20791 20898
= 1 20895
add0 59
law 20901
subst 20900 20894 59 20902 20898
subst 20893 20894 20888 20899 20903
= 20891 70
refl 20887
law 20906
subst 20905 16288 1 16292 20907
subst 20892 59 20888 20904 20908
mp 20889 20890 20909
* 127 19761
= 20911 1
* 17 9
* 127 19759
= 20914 1
+ 68 17
* 127 18
+ 20917 127
= 20918 1
+ 71 17
+ 618 163
+ 20921 127
= 20922 1
+ 70 17
+ 69 20924
+ 163 127
+ 618 20926
= 20927 1645
mulS 17 1
law 20929
subst 19463 235 20924 20930 19465
refl 20925
law 20932
subst 20928 20924 235 20931 20933
+ 20921 1
+ 618 5094
= 20935 20936
+ 5402 1
+ 1676 8
= 20938 20939
all 20940
spec 23 69 2084
spec 20941 70 20942
spec 20937 17 20943
subst 20923 20925 20883 20934 20944
= 20918 6881
refl 20916
law 20947
subst 20946 68 71 2084 20948
subst 20919 20920 20883 20945 20949
mulS 17 8
law 20951
subst 20915 20916 20883 20950 20952
= 20911 430
refl 20882
law 20955
subst 20954 19746 9 19764 20956
subst 20912 20913 20883 20953 20957
intro 20958
gen 20959
mp 20886 20910 20960
gen 20961
gen 20962
mp 75 20881 20963
intro 20964
= 236 17794
imp 65 20966
all 20967
= 19211 48
ind 65
= 5950 1
subst 19015 48 0 19014 19017
subst 20971 0 48 20972 20751
mp 20969 20970 20973
= 19542 1
= 20808 1
+ 64 5
* 6 17
= 1 20978
spec 62 1 2084
spec 61 5 20980
refl 17794
law 20982
subst 20979 17794 20977 20981 20983
= 20808 42
refl 20806
law 20986
subst 20985 59 64 2084 20987
subst 20976 20977 17794 20984 20988
subst 20975 20806 17794 20989 20813
intro 20990
gen 20991
mp 20968 20974 20992
gen 20993
mp 67 20965 20994
intro 20995
* 6 208
+ 236 208
= 20997 20998
imp 61 20999
all 21000
+ 19211 0
= 17912 21002
ind 61
= 17916 1
+ 5950 0
= 1 21006
add0 19211
law 21008
refl 21002
law 21010
subst 21007 21002 19211 21009 21011
subst 2798 19211 21002 21012 20784
subst 21005 0 21002 21013 17920
mp 21003 21004 21014
* 183 6
= 21016 1
+ 5699 183
= 21018 1
+ 60 6
+ 69 5
+ 21021 183
= 21022 1
+ 60 5
s 21024
+ 21021 17
s 21026
= 21027 1
+ 20806 1
s 21029
+ 20808 5
s 21031
= 21032 1
+ 20806 208
+ 20808 6
= 21035 19983
refl 21034
law 21037
subst 21036 20806 236 20816 21038
= 1 21035
addS 20806 1
law 21041
subst 21040 21034 21030 21042 21038
subst 21033 21034 20998 21039 21043
= 21027 208
+ 21021 1
+ 1446 5
= 21046 21047
+ 706 1
+ 1645 5
= 21049 21050
all 21051
spec 29 59 2084
spec 21052 1 21053
spec 21048 5 21054
refl 21025
law 21056
subst 21045 21024 21029 21055 21057
subst 21028 21030 20998 21044 21058
addS 60 5
law 21060
subst 21023 21025 20998 21059 21061
= 21018 19987
subst 21063 58 60 2084 18040
subst 21019 21020 20998 21062 21064
mulS 6 1
law 21066
subst 21017 18038 20998 21065 21067
intro 21068
gen 21069
mp 21001 21015 21070
gen 21071
mp 63 20996 21072
intro 21073
* 51 208
= 21075 208
imp 56 21076
all 21077
* 51 0
= 21079 0
ind 56
mul0 51
law 21082
mp 21080 21081 21083
* 51 6
= 21085 1
+ 55 51
+ 454 51
= 21088 1
+ 55 0
s 21090
+ 454 0
s 21092
= 21093 1
s 55
= 455 208
refl 21095
law 21097
subst 21096 55 1 2084 21098
= 21093 208
add0 55
law 21101
refl 21091
law 21103
subst 21100 21090 55 21102 21104
subst 21094 21095 208 21099 21105
addS 55 0
law 21107
subst 21089 21091 208 21106 21108
mulS 51 1
law 21110
subst 21086 21087 208 21109 21111
intro 21112
gen 21113
mp 21078 21084 21114
mp 57 21074 21115
intro 21116
= 1962 1
+ 19211 1
+ 5950 5
= 21120 1
= 21120 13
refl 21119
law 21123
subst 21122 19211 0 20751 21124
subst 21121 2 1 5349 21125
mulS 1 0
law 21127
subst 21118 21119 1 21126 21128
gen 21129
mp 54 21117 21130
intro 21131
* 0 208
= 21133 0
imp 49 21134
all 21135
* 0 0
= 21137 0
ind 49
mul0 0
law 21140
mp 21138 21139 21141
* 0 6
= 21143 1
+ 48 0
+ 5352 0
= 21146 1
add0 48
law 21148
subst 21147 48 0 2084 21149
mulS 0 1
law 21151
subst 21144 21145 0 21150 21152
intro 21153
gen 21154
mp 21136 21142 21155
mp 50 21132 21156
intro 21157
= 128 25
imp 21159 9431
= 143 8
imp 21161 5421
all 21162
spec 40 17 2084
spec 21163 5 21164
spec 21160 1 21165
= 150 1
= 6846 1
spec 14 5 16284
subst 21168 13 8 21169 2084
subst 21167 42 8 21170 6884
mp 36 21166 21171
intro 21172
gen 21173
gen 21174
gen 21175
mp 47 21158 21176
intro 21177
+ 17 208
= 21179 19746
imp 21180 37
imp 38 21181
all 21182
= 6386 16288
imp 21184 119
ind 38
subst 20716 16288 1 16292 2084
subst 1692 6386 1 21187 19999
intro 21188
mp 21185 21186 21189
= 20035 9
inj 25 8
law 21192
+ 127 6
= 21194 1
subst 21195 19746 9 19764 2084
= 1 21194
addS 17 1
law 21198
refl 21179
law 21200
subst 21197 21179 20035 21199 21201
subst 20038 21179 9 21196 21202
mp 21191 21193 21203
mp 36 2084 21204
intro 21205
intro 21206
gen 21207
mp 21183 21190 21208
gen 21209
gen 21210
mp 41 21178 21211
intro 21212
+ 127 18
= 21214 1
+ 7325 5
= 21216 1
+ 7293 1
+ 7415 1
= 21219 14457
spec 13700 17 13701
spec 21220 1 21221
= 21216 13
spec 6882 5 6883
refl 19
law 21225
subst 21223 18 7293 21224 21226
subst 21217 21218 31 21222 21227
= 1 21216
+ 7325 1
= 21230 14456
spec 9091 5 9092
spec 21231 1 21232
subst 21229 19 20 21233 21226
subst 21215 19 31 21228 21234
gen 21235
gen 21236
gen 21237
mp 35 21213 21238
intro 21239
+ 17 13
+ 150 17
= 1 21242
spec 9091 1 9092
spec 13699 5 21244
refl 26
law 21246
subst 21243 26 21241 21245 21247
= 21214 128
refl 20
law 21250
subst 21249 8 13 7315 21251
subst 21215 21241 26 21248 21252
subst 21217 20 26 21253 21233
gen 21254
gen 21255
gen 21256
mp 30 21240 21257
intro 21258
+ 18 208
+ 17 19746
= 21260 21261
imp 21 21262
all 21263
+ 8 0
+ 5 16288
= 21265 21266
ind 21
+ 18 0
= 21269 1
= 18 25
= 1 6386
refl 16288
law 21273
subst 21272 16288 1 16292 21274
refl 8
law 21276
subst 21271 1 16288 21275 21277
add0 8
law 21279
subst 21270 8 21266 21278 21280
mp 21267 21268 21281
+ 7325 6
= 21283 1
s 19
s 21216
= 21286 1
s 20
s 21214
= 21289 1
+ 17 9
+ 127 19759
= 21292 128
refl 21291
law 21294
subst 21293 9 19746 19767 21295
= 1 21292
addS 17 8
law 21298
subst 21297 21291 21288 21299 21295
subst 21290 21291 21261 21296 21300
= 21286 208
refl 21285
law 21303
subst 21302 19 20 2084 21304
subst 21287 21288 21261 21301 21305
addS 18 1
law 21307
subst 21284 21285 21261 21306 21308
intro 21309
gen 21310
mp 21264 21282 21311
gen 21312
gen 21313
mp 24 21259 21314
intro 21315
= 19746 16233
imp 14 21317
all 21318
= 16288 2
ind 14
= 1 7351
refl 2
law 21323
subst 21322 2 1 5349 21324
subst 20714 1 2 21325 16292
mp 21320 21321 21326
s 13
= 1 16236
spec 11 1 2084
spec 10 5 21330
subst 21329 16233 21328 21331 16304
= 19759 208
refl 9
law 21334
subst 21333 8 13 2084 21335
subst 19760 21328 16233 21332 21336
subst 19995 9 16233 21337 19764
intro 21338
gen 21339
mp 21319 21327 21340
gen 21341
mp 16 21316 21342
intro 21343
+ 6 208
s 19746
= 21345 21346
imp 10 21347
all 21348
+ 208 0
= 21350 16289
ind 10
+ 6 0
= 21353 1
subst 19936 1 16288 21275 19958
add0 208
law 21356
subst 21354 208 16289 21355 21357
mp 21351 21352 21358
+ 183 6
= 21360 1
s 7
s 16239
= 21363 1
s 9
s 19759
= 21366 208
refl 21365
law 21368
subst 21367 9 19746 19767 21369
= 21363 208
refl 21362
law 21372
subst 21371 7 9 2084 21373
subst 21364 21365 21346 21370 21374
addS 6 1
law 21376
subst 21361 21362 21346 21375 21377
intro 21378
gen 21379
mp 21349 21359 21380
gen 21381
mp 12 21344 21382
intro 21383
+ 0 208
= 21385 208
imp 3 21386
all 21387
+ 0 0
= 21389 0
ind 3
add0 0
law 21392
mp 21390 21391 21393
+ 0 6
= 21395 1
s 2
s 7351
= 21398 208
refl 21397
law 21400
subst 21399 2 1 2084 21401
addS 0 1
law 21403
subst 21396 21397 208 21402 21404
intro 21405
gen 21406
mp 21388 21394 21407
mp 4 21384 21408"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 12
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 11
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 9
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 10
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 2
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 12 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 11 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 9 result13
    (link Peanis.Theory.pa target part13.rest 10 result14
    (link Peanis.Theory.pa target part14.rest 2 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0)))) → False)) → False) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) → ((((n2 = (Nat.succ 0)) → False) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n4) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n3) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n0))))) → (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((((n2 = (Nat.succ 0)) → (n3 = (Nat.succ 0))) ∧ (((n2 = (Nat.succ 0)) → False) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) ∧ ((∃ n4 : Nat, ((n3 * n4) = n2)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n4)) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n3)) → ((∃ n5 : Nat, ((n4 * n5) = n2)) → False)))))))) → (n3 = n0))))))))) :=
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
