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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n2
s 1
= 5 6
= 0 6
imp 7 8
imp 7 3
s 6
+ 11 0
v n1
= 12 13
imp 14 3
all 15
imp 16 3
* 13 0
v n3
= 18 19
imp 20 3
all 21
imp 22 3
s 13
+ 24 0
= 25 5
imp 26 3
all 27
imp 28 3
v n4
= 18 30
imp 31 3
all 32
imp 33 3
imp 34 3
imp 29 35
imp 17 36
all 37
imp 38 3
imp 23 39
imp 40 3
imp 41 3
imp 17 42
imp 43 3
imp 10 44
imp 45 3
imp 9 46
imp 47 3
s 5
+ 49 0
= 50 13
imp 51 3
all 52
imp 53 3
imp 48 54
all 55
= 18 5
imp 57 3
all 58
imp 59 3
imp 60 8
imp 23 61
all 62
imp 56 63
imp 4 64
all 65
all 66"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 56 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
* 123 17
+ 129 1
* 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
+ 108 5
+ 142 1
= 143 18
imp 144 80
all 145
imp 146 80
imp 147 113
all 148
all 149
all 150
s 17
+ 152 1
= 153 6
imp 154 80
all 155
imp 156 80
imp 104 157
all 158
all 159
= 7 5
imp 161 80
all 162
imp 163 80
imp 164 80
all 165
= 1 0
imp 167 80
s 1
= 5 169
imp 170 80
all 171
imp 172 80
imp 168 173
all 174
imp 104 80
= 8 17
imp 177 80
all 178
imp 179 80
imp 176 180
all 181
all 182
imp 100 80
= 153 5
imp 185 80
all 186
imp 187 80
imp 184 188
imp 104 189
all 190
all 191
imp 180 100
imp 104 193
all 194
all 195
imp 157 104
all 197
all 198
= 7 17
imp 200 80
all 201
imp 202 80
imp 176 203
all 204
all 205
imp 188 80
imp 207 180
all 208
all 209
s 51
+ 211 1
= 212 5
imp 213 80
all 214
imp 215 80
= 56 17
imp 217 80
all 218
imp 219 80
= 56 108
imp 221 80
all 222
imp 223 80
imp 224 80
imp 203 225
imp 216 226
all 227
imp 228 80
imp 220 229
imp 230 80
imp 231 80
imp 216 232
imp 233 80
imp 234 80
all 235
imp 236 80
imp 237 80
all 228
imp 238 239
all 240
= 56 123
imp 242 80
all 243
imp 244 80
imp 245 80
imp 203 246
imp 216 247
all 248
imp 249 80
imp 224 250
imp 251 80
imp 252 80
imp 216 253
imp 254 80
imp 255 80
all 256
imp 257 80
imp 220 258
imp 216 259
all 260
all 261
= 5 51
= 1 51
imp 263 264
imp 263 80
imp 266 234
imp 267 80
imp 265 268
imp 269 80
imp 270 80
all 271
imp 272 80
all 273
= 17 51
imp 275 264
imp 275 80
imp 277 255
imp 278 80
imp 276 279
imp 280 80
imp 281 180
all 282
imp 220 283
imp 216 284
all 285
all 286
= 48 5
imp 288 80
all 289
imp 290 80
imp 291 167
all 292
+ 51 1
= 294 5
imp 295 80
all 296
imp 297 80
= 25 66
imp 299 80
all 300
imp 301 80
imp 298 302
all 303
all 304
= 67 5
imp 306 80
all 307
imp 308 80
imp 168 104
imp 309 310
all 311
all 312
imp 281 80
all 314
hyp
spec 273 5 316
imp 224 264
imp 245 318
all 319
s 108
+ 321 1
= 322 108
imp 323 80
all 324
imp 325 80
spec 165 17 316
= 25 108
imp 328 80
all 329
imp 330 80
= 322 17
imp 332 80
all 333
imp 334 80
s 123
+ 336 1
= 337 108
imp 338 80
all 339
imp 340 80
= 337 5
imp 342 80
all 343
imp 344 80
imp 117 345
imp 341 346
v n5
s 348
+ 349 1
= 350 17
imp 351 80
all 352
imp 353 80
= 350 5
imp 355 80
all 356
imp 357 80
imp 104 358
imp 354 359
all 360
spec 121 152 316
spec 361 5 362
spec 347 17 363
mp 335 364 316
= 8 108
imp 366 80
all 367
imp 368 80
= 124 17
imp 370 80
all 371
imp 372 80
= 124 5
imp 374 80
all 375
imp 376 80
imp 104 377
imp 373 378
all 379
spec 121 5 316
spec 380 1 381
spec 119 17 382
= 108 51
imp 384 263
imp 384 80
= 212 17
imp 387 80
all 388
imp 389 80
= 67 123
imp 391 80
all 392
imp 393 80
= 7 108
imp 395 80
all 396
imp 397 80
= 56 348
imp 399 80
all 400
imp 401 80
imp 402 80
imp 398 403
imp 216 404
all 405
imp 406 80
imp 394 407
imp 408 80
imp 409 80
imp 390 410
imp 411 80
imp 386 412
imp 413 80
imp 385 414
imp 415 80
= 123 51
imp 417 264
imp 417 80
v n6
= 56 420
imp 421 80
all 422
imp 423 80
imp 424 80
imp 203 425
imp 216 426
all 427
imp 428 80
imp 402 429
imp 430 80
imp 431 80
imp 216 432
imp 433 80
imp 419 434
imp 435 80
imp 418 436
imp 437 80
imp 438 180
= 348 51
imp 440 264
imp 440 80
v n7
= 56 443
imp 444 80
all 445
imp 446 80
imp 447 80
imp 203 448
imp 216 449
all 450
imp 451 80
imp 424 452
imp 453 80
imp 454 80
imp 216 455
imp 456 80
imp 442 457
imp 458 80
imp 441 459
imp 460 80
imp 461 180
all 462
imp 402 463
imp 216 464
spec 286 108 316
spec 465 1 466
= 51 1
imp 468 80
imp 469 216
imp 298 470
spec 191 51 316
spec 471 1 472
= 0 1
imp 474 80
imp 475 298
imp 93 476
spec 191 0 316
spec 477 1 478
spec 93 1 316
mp 93 479 480
= 17 0
= 48 108
imp 483 80
all 484
imp 485 80
spec 292 17 316
subst 245 1 0 316 316
mp 486 487 488
mp 482 316 489
intro 490
refl 0
law 492
subst 167 0 1 316 493
mp 167 491 494
intro 495
mp 475 481 496
mp 298 473 497
refl 51
law 499
subst 264 51 1 316 500
mp 264 316 501
intro 502
mp 469 498 503
mp 216 467 504
mp 245 505 316
spec 439 5 506
mp 416 507 316
mp 104 383 508
imp 482 80
spec 312 1 316
spec 311 17 511
mp 224 512 316
mp 510 513 316
mp 369 509 514
mp 331 365 515
mp 326 327 516
intro 517
dne 518
intro 519
intro 520
gen 521
intro 522
imp 384 264
imp 203 403
imp 216 525
all 526
imp 527 80
imp 245 528
imp 529 80
imp 530 80
imp 216 531
imp 532 80
imp 386 533
imp 534 80
imp 524 535
imp 536 80
= 322 5
imp 538 80
all 539
imp 540 80
imp 537 541
spec 542 1 316
mp 281 543 316
mp 188 523 544
mp 320 316 545
intro 546
gen 547
mp 315 317 548
intro 549
dne 550
intro 551
intro 552
gen 553
gen 554
intro 555
+ 131 1
= 557 17
imp 558 80
all 559
imp 560 80
= 109 131
imp 562 80
all 563
imp 564 80
= 124 129
imp 566 80
all 567
imp 568 80
= 130 5
imp 570 80
all 571
imp 572 80
imp 573 377
imp 569 574
+ 348 1
= 576 17
imp 577 80
all 578
imp 579 80
= 576 5
imp 581 80
all 582
imp 583 80
imp 104 584
imp 580 585
all 586
spec 121 17 316
spec 587 67 588
spec 575 5 589
* 123 5
= 124 591
imp 592 80
all 593
imp 594 80
imp 298 595
spec 304 17 316
spec 596 1 597
mp 167 316 494
intro 599
mp 475 481 600
mp 298 598 601
mp 565 590 602
= 131 1
imp 604 573
spec 106 67 316
spec 605 5 606
mp 306 607 316
mp 561 603 608
intro 609
= 5 0
= 17 1
* 17 0
mul0 17
law 614
* 108 1
= 131 616
refl 67
law 618
subst 617 1 0 316 619
subst 604 613 0 615 620
= 1 131
subst 622 67 5 316 619
subst 612 67 0 621 623
mp 611 316 624
intro 625
mp 168 610 626
mp 113 316 627
intro 628
gen 629
mp 308 316 630
intro 631
dne 632
intro 633
intro 634
gen 635
gen 636
mp 313 556 637
intro 638
* 17 51
+ 640 1
= 641 66
imp 642 80
all 643
imp 644 80
= 25 640
imp 646 80
all 647
imp 648 80
* 108 51
= 109 650
imp 651 80
all 652
imp 653 80
+ 650 1
= 655 5
imp 656 80
all 657
imp 658 80
imp 659 117
imp 654 660
* 5 51
spec 380 662 381
spec 661 56 663
= 5 662
imp 612 117
spec 106 5 316
spec 666 662 667
= 1 640
spec 53 5 316
refl 662
law 671
subst 669 662 5 670 672
mp 665 668 673
mp 649 664 674
= 25 17
imp 676 80
all 677
imp 678 80
= 109 108
imp 680 80
all 681
imp 682 80
= 655 131
imp 684 80
all 685
imp 686 80
imp 298 687
imp 683 688
= 124 123
imp 690 80
all 691
imp 692 80
= 130 591
imp 694 80
all 695
imp 696 80
imp 104 697
imp 693 698
all 699
= 576 108
imp 701 80
all 702
imp 703 80
* 348 17
+ 705 1
= 706 131
imp 707 80
all 708
imp 709 80
imp 104 710
imp 704 711
all 712
all 713
spec 140 5 316
spec 714 5 715
spec 700 51 716
spec 689 1 717
spec 88 5 316
mp 679 718 719
mp 298 720 316
mp 645 675 721
intro 722
gen 723
gen 724
mp 305 639 725
intro 726
spec 49 1 316
* 0 5
= 1 729
refl 48
law 731
subst 730 48 5 316 732
subst 612 48 0 728 733
mp 611 316 734
intro 735
gen 736
mp 290 316 737
intro 738
dne 739
intro 740
gen 741
mp 293 727 742
intro 743
imp 541 80
imp 745 369
spec 209 5 316
spec 746 1 747
= 67 108
imp 749 80
all 750
imp 751 80
mp 252 316 316
intro 753
intro 754
mp 254 316 755
intro 756
dne 757
mp 249 316 316
intro 759
intro 760
mp 251 758 761
intro 762
dne 763
spec 248 5 764
mp 390 765 316
mp 188 766 316
mp 752 767 316
intro 768
mp 278 316 316
intro 770
intro 771
mp 280 316 772
intro 773
dne 774
mp 277 775 316
mp 255 769 776
intro 777
mp 207 748 778
mp 180 316 779
intro 780
= 1 5
mp 276 316 316
intro 783
intro 784
mp 280 316 785
intro 786
dne 787
mp 275 788 316
refl 1
law 790
subst 782 1 51 789 791
= 294 211
imp 793 80
all 794
imp 795 80
imp 216 298
imp 796 797
= 294 17
imp 799 80
all 800
imp 801 80
imp 104 298
imp 802 803
all 804
spec 121 51 316
spec 805 211 806
spec 798 5 807
spec 98 51 316
mp 796 808 809
mp 390 810 316
subst 369 51 1 792 811
mp 180 316 812
intro 813
mp 277 781 814
intro 815
dne 816
intro 817
gen 818
intro 819
intro 820
gen 821
gen 822
mp 287 744 823
intro 824
imp 264 80
spec 261 1 316
spec 260 1 827
mp 298 473 601
mp 469 829 503
mp 216 828 830
spec 83 1 316
mp 83 831 832
imp 315 80
spec 314 1 316
mp 263 316 316
intro 836
dne 837
intro 838
mp 265 316 839
intro 316
mp 267 840 841
intro 842
mp 270 835 843
intro 844
mp 834 316 845
intro 846
gen 847
mp 236 833 848
intro 849
dne 850
mp 273 316 851
intro 852
* 211 1
= 854 5
imp 855 80
all 856
imp 857 80
= 212 211
imp 859 80
all 860
imp 861 80
spec 260 211 827
spec 88 211 316
mp 862 863 864
subst 782 1 0 316 791
* 211 0
= 867 0
= 854 0
imp 869 80
spec 870 0 316
= 867 1
+ 51 51
* 873 0
mul0 873
law 875
* 1 0
= 867 877
= 1 873
= 873 1
+ 51 0
s 881
= 882 169
add0 51
law 884
refl 882
law 886
subst 883 881 51 885 887
addS 51 0
law 889
subst 880 882 211 888 890
refl 873
law 892
subst 879 873 211 891 893
refl 867
law 895
subst 878 211 873 894 896
subst 872 874 0 876 897
mp 868 871 898
intro 899
subst 858 0 1 866 900
mp 858 865 901
mp 236 902 848
intro 903
dne 904
mp 273 316 905
intro 906
mp 168 853 907
intro 908
dne 909
mp 273 316 910
intro 911
= 51 51
imp 264 913
= 212 51
imp 915 80
all 916
imp 917 80
* 51 1
= 919 5
imp 920 80
all 921
imp 922 80
= 7 51
imp 924 80
all 925
imp 926 80
imp 220 80
imp 927 928
imp 216 929
all 930
imp 931 80
imp 923 932
imp 933 80
imp 934 80
imp 918 935
imp 936 80
imp 826 937
imp 938 80
imp 914 939
imp 940 80
spec 271 51 316
intro 500
mp 914 316 943
mp 264 316 316
intro 945
dne 946
intro 947
mp 938 944 948
intro 949
mp 941 942 950
intro 951
mp 273 316 952
intro 953
mp 826 912 954
intro 955
dne 956
gen 957
mp 274 825 958
intro 959
= 7 6
imp 961 80
all 962
imp 963 80
= 7 152
imp 965 80
all 966
imp 967 80
imp 968 225
imp 216 969
imp 258 80
spec 240 5 316
mp 971 972 316
spec 249 169 973
spec 970 1 974
mp 216 975 316
spec 88 169 316
mp 964 976 977
mp 220 978 316
intro 979
dne 980
intro 981
intro 982
gen 983
gen 984
mp 262 960 985
intro 986
all 970
imp 228 988
all 989
= 7 0
imp 991 80
all 992
imp 993 80
imp 994 928
imp 216 995
all 996
ind 228
spec 165 1 316
= 153 0
imp 1000 80
all 1001
imp 1002 80
imp 93 188
imp 1003 1004
imp 104 541
imp 335 1006
all 1007
spec 121 169 316
spec 1008 0 1009
spec 1005 1 1010
mp 994 1011 316
mp 93 1012 480
mp 164 999 1013
intro 1014
intro 1015
intro 1016
gen 1017
mp 997 998 1018
imp 203 80
imp 533 80
all 1021
imp 1022 80
imp 398 246
imp 216 1024
all 1025
imp 1026 80
imp 752 1027
imp 1028 80
imp 1029 80
imp 390 1030
imp 1031 80
spec 1021 5 316
spec 195 1 316
spec 194 5 1034
spec 198 1 316
spec 197 5 1036
mp 968 1037 316
mp 180 1035 1038
spec 209 1 316
spec 208 5 1040
mp 1020 1041 316
mp 104 1039 1042
subst 216 1 5 1043 316
mp 390 316 1044
subst 245 1 5 1043 316
mp 752 316 1046
mp 1026 1047 316
intro 1048
mp 1029 1045 1049
intro 1050
mp 1032 1033 1051
intro 1052
mp 1023 316 1053
mp 80 316 1054
intro 1055
spec 1025 1 316
mp 216 1057 316
mp 203 1058 316
mp 224 1059 316
mp 80 316 1060
intro 1061
mp 1020 1056 1062
intro 1063
dne 1064
intro 1065
intro 1066
intro 1067
gen 1068
intro 1069
gen 1070
mp 990 1019 1071
intro 1072
gen 1073
mp 241 987 1074
intro 1075
imp 180 80
spec 205 1 316
spec 204 5 1078
mp 1077 1079 316
mp 188 316 1080
intro 1081
dne 1082
intro 1083
gen 1084
gen 1085
mp 210 1076 1086
intro 1087
imp 782 80
spec 191 1 316
spec 190 5 1090
imp 117 80
imp 1092 369
spec 182 5 316
spec 1093 1 1094
mp 176 1095 316
mp 180 1091 1096
spec 666 1 667
subst 782 1 5 316 791
mp 100 1098 1099
mp 104 316 1100
intro 1101
mp 1089 1097 1102
intro 1103
gen 1104
gen 1105
mp 206 1088 1106
intro 1107
+ 17 51
+ 1109 1
+ 5 51
= 1110 1111
imp 1112 80
all 1113
imp 1114 80
+ 123 5
+ 1116 1
= 1117 18
imp 1118 80
all 1119
imp 1120 80
imp 1121 373
all 1122
spec 150 5 316
spec 1123 1 1124
spec 148 51 1125
= 153 1111
imp 1127 80
all 1128
imp 1129 80
= 1110 152
imp 1131 80
all 1132
imp 1133 80
+ 108 51
+ 1135 1
= 1136 321
imp 1137 80
all 1138
imp 1139 80
= 1136 5
imp 1141 80
all 1142
imp 1143 80
imp 541 1144
imp 1140 1145
+ 1 51
+ 123 51
+ 1148 1
= 1149 17
imp 1150 80
all 1151
imp 1152 80
= 1149 5
imp 1154 80
all 1155
imp 1156 80
imp 104 1157
imp 1153 1158
all 1159
spec 121 1111 316
spec 1160 6 1161
spec 1146 1147 1162
= 1111 6
= 1109 1
imp 1165 1144
spec 106 1111 316
spec 1166 6 1167
+ 51 5
= 1 152
= 152 1
= 25 42
spec 15 5 316
spec 1172 51 1173
= 1 1109
+ 5 0
s 1176
+ 17 0
s 1178
= 1179 169
add0 5
law 1181
refl 1177
law 1183
subst 1180 1176 5 1182 1184
addS 5 0
law 1186
subst 1165 1177 6 1185 1187
refl 1111
law 1189
subst 1175 1111 6 1188 1190
subst 1171 1111 1169 1174 1191
refl 6
law 1193
subst 1170 6 1169 1192 1194
subst 1165 1169 6 1195 1174
mp 1164 1168 1196
mp 1134 1163 1197
= 7 1111
imp 1199 80
all 1200
imp 1201 80
= 322 152
imp 1203 80
all 1204
imp 1205 80
imp 188 541
imp 1206 1207
= 337 17
imp 1209 80
all 1210
imp 1211 80
imp 104 345
imp 1212 1213
all 1214
spec 121 6 316
spec 1215 169 1216
spec 1208 1147 1217
mp 157 1218 316
= 169 1147
= 6 1
imp 1221 188
spec 106 169 316
spec 1222 1147 1223
= 1 1111
spec 15 1 316
spec 14 51 1226
refl 1147
law 1228
subst 1225 1147 294 1227 1229
= 1111 1
+ 1 0
s 1232
= 1177 169
add0 1
law 1235
refl 1233
law 1237
subst 1234 1232 1 1236 1238
addS 1 0
law 1240
subst 1231 1233 169 1239 1241
subst 1225 1147 169 1242 1229
subst 1221 1147 294 1227 1243
subst 1221 294 1147 1230 1244
mp 1220 1224 1245
mp 1202 1219 1246
mp 1130 1198 1247
mp 1115 1126 1248
intro 1249
gen 1250
gen 1251
mp 199 1108 1252
intro 1253
= 153 17
imp 1255 80
all 1256
imp 1257 80
spec 165 5 316
spec 1215 1 1216
spec 1007 5 1260
imp 612 80
imp 1262 541
imp 117 1263
spec 191 5 316
spec 1264 1 1265
mp 104 1266 316
mp 184 1267 316
mp 188 1261 1268
mp 180 1269 316
mp 1258 1259 1270
intro 1271
dne 1272
intro 1273
intro 1274
gen 1275
gen 1276
mp 196 1254 1277
intro 1278
spec 174 1 316
mp 168 1280 316
spec 339 1 316
+ 336 5
= 1283 1
= 1 108
+ 123 17
= 1 1286
refl 142
law 1288
subst 1287 142 17 316 1289
refl 17
law 1291
subst 1285 17 142 1290 1292
= 1283 124
= 1 17
refl 5
law 1296
subst 1295 5 169 316 1297
+ 1 108
+ 51 1299
+ 108 169
+ 123 6
= 1 1302
= 1302 1
+ 108 294
+ 123 1169
= 1306 1
+ 51 109
+ 51 1116
= 1309 294
+ 1 123
= 124 1311
spec 15 108 316
spec 1312 1 1313
refl 1308
law 1315
subst 1310 109 1299 1314 1316
+ 123 294
+ 51 124
= 1318 1319
+ 348 8
+ 5 576
= 1321 1322
all 1323
spec 34 108 316
spec 1324 51 1325
spec 1320 1 1326
subst 1307 1308 1300 1317 1327
= 1302 124
refl 1301
law 1330
subst 1329 169 294 1244 1331
subst 1304 1305 1300 1328 1332
subst 1303 1301 1300 1333 1331
+ 51 108
+ 1335 1
+ 51 123
+ 1337 5
= 1338 1
+ 1337 1
= 1340 1319
+ 1169 1
+ 51 8
= 1342 1343
all 1344
spec 23 51 316
spec 1345 108 1346
spec 1341 1 1347
subst 1339 1308 1300 1317 1348
= 1283 13
= 336 1
spec 1312 51 1313
= 1 1148
= 1148 1
+ 108 0
s 1355
+ 123 0
s 1357
= 1358 169
add0 108
law 1360
refl 1356
law 1362
subst 1359 1355 108 1361 1363
addS 108 0
law 1365
subst 1354 1356 321 1364 1366
refl 1135
law 1368
subst 1353 1135 321 1367 1369
subst 1351 1135 1335 1352 1370
refl 322
law 1372
subst 1350 321 1335 1371 1373
subst 1284 1336 1300 1349 1374
subst 1284 1300 1301 1334 1375
subst 1294 169 5 1298 1376
subst 1284 142 17 1293 1377
mp 332 1282 1378
intro 1379
mp 341 316 1380
intro 1381
gen 1382
mp 172 1281 1383
intro 1384
dne 1385
mp 335 316 1386
intro 1387
= 108 1
= 108 109
= 1 1355
add0 17
law 1392
refl 1178
law 1394
subst 1391 1178 17 1393 1395
subst 1390 0 1 866 1396
subst 1389 25 5 316 1397
mp 37 316 1398
intro 1399
dne 1400
mp 335 316 1401
intro 1402
mp 168 1388 1403
intro 1404
dne 1405
mp 335 316 1406
intro 1407
gen 1408
mp 103 316 1409
intro 1410
dne 1411
intro 1412
intro 1413
gen 1414
gen 1415
mp 192 1279 1416
intro 1417
= 8 152
imp 1419 80
all 1420
imp 1421 80
imp 207 1422
all 1423
imp 182 1424
all 1425
imp 93 80
= 8 0
imp 1428 80
all 1429
imp 1430 80
imp 1427 1431
all 1432
ind 182
mp 93 316 480
intro 1435
dne 1436
intro 1437
gen 1438
mp 1433 1434 1439
= 25 321
imp 1441 80
all 1442
imp 1443 80
= 8 336
imp 1445 80
all 1446
imp 1447 80
spec 159 1 316
spec 158 17 1449
imp 377 80
= 8 123
imp 1452 80
all 1453
imp 1454 80
imp 1451 1455
spec 1456 1 316
= 337 6
imp 1458 80
all 1459
imp 1460 80
imp 377 1461
spec 159 17 316
spec 1462 1 1463
mp 117 1464 316
subst 345 169 5 1298 1465
mp 335 316 1466
intro 1467
mp 1092 1457 1468
mp 369 1450 1469
subst 1448 169 5 1298 1470
mp 1444 316 1471
intro 1472
gen 1473
mp 172 1281 1474
intro 1475
dne 1476
mp 1422 316 1477
intro 1478
= 8 321
imp 1480 80
all 1481
imp 1482 80
spec 93 6 316
subst 1483 0 1 866 1484
mp 1422 316 1485
intro 1486
mp 168 1479 1487
intro 1488
dne 1489
intro 1490
gen 1491
intro 1492
gen 1493
mp 1426 1440 1494
mp 183 1418 1495
intro 1496
= 169 0
imp 1498 80
= 6 169
imp 1500 80
all 1501
imp 1502 80
imp 1499 1503
imp 174 1504
all 1505
= 0 0
imp 1507 80
= 0 169
imp 1509 80
all 1510
imp 1511 80
imp 1508 1512
ind 174
mp 1507 316 493
intro 1515
dne 1516
intro 1517
mp 1513 1514 1518
= 169 169
spec 1501 1 316
refl 169
law 1522
mp 1520 1521 1523
intro 1524
intro 1525
intro 1526
gen 1527
mp 1506 1519 1528
mp 175 1497 1529
intro 1530
nz 1
law 1532
+ 5 169
= 1534 1176
+ 1 6
= 1536 1232
= 6 0
imp 1537 1538
+ 1 152
= 1540 13
= 152 5
imp 1541 1542
all 1543
spec 46 169 316
spec 1544 0 1545
spec 1539 5 1546
+ 17 6
= 1548 1
+ 152 5
= 1550 1
= 1 1178
refl 1176
law 1553
subst 1552 1176 5 1182 1554
subst 1551 5 1176 1555 316
+ 51 13
= 1 1550
+ 51 17
+ 1559 5
= 1560 1
+ 51 18
= 1562 294
spec 1172 1 1173
refl 1343
law 1565
subst 1563 8 13 1564 1566
+ 1559 1
+ 51 25
= 1568 1569
spec 1345 5 1346
spec 1570 1 1571
subst 1561 1343 1557 1567 1572
= 1550 13
refl 7
law 1575
subst 1574 6 1169 1192 1576
subst 1551 1342 1557 1573 1577
subst 1558 7 1557 1578 1576
+ 5 294
+ 17 1169
= 1581 1
+ 17 294
= 1583 1569
+ 108 8
+ 5 109
= 1585 1586
all 1587
spec 34 5 316
spec 1588 51 1589
spec 1584 1 1590
subst 1582 1343 1557 1567 1591
= 1548 25
refl 1534
law 1594
subst 1593 169 294 1244 1595
subst 1549 1580 1557 1592 1596
subst 1549 1557 7 1579 1597
subst 1549 7 1176 1556 1598
mp 1535 1547 1599
mp 1498 1533 1600
mp 80 316 1601
intro 1602
gen 1603
mp 163 316 1604
intro 1605
dne 1606
intro 1607
gen 1608
mp 166 1531 1609
intro 1610
spec 1204 1 316
+ 321 5
= 1613 169
= 1 142
refl 25
law 1616
subst 1615 25 5 316 1617
subst 1295 5 25 1618 1297
= 1613 1
+ 51 42
s 25
s 142
= 1 1623
= 1623 1
+ 42 51
+ 5 108
+ 1627 51
= 1628 1
+ 1 1559
= 1580 1343
spec 34 1 316
spec 33 51 1632
spec 1631 17 1633
+ 1 1109
+ 5 1135
= 1636 8
= 109 1299
spec 15 17 316
spec 1638 51 1639
refl 1635
law 1641
subst 1637 1109 1559 1640 1642
+ 1627 1
= 1644 1586
spec 23 1 316
spec 22 17 1646
spec 1645 51 1647
subst 1629 1635 1630 1643 1648
subst 1629 1630 1621 1634 1649
s 42
= 1 1628
+ 42 0
s 1653
+ 1627 0
s 1655
= 1656 169
add0 42
law 1658
refl 1654
law 1660
subst 1657 1653 42 1659 1661
addS 42 0
law 1663
subst 1629 1654 1651 1662 1664
refl 1626
law 1666
subst 1652 1626 1651 1665 1667
= 1623 169
spec 1638 1 1639
refl 1622
law 1671
subst 1669 25 42 1670 1672
subst 1625 1651 1626 1668 1673
subst 1625 1626 1621 1650 1674
subst 1624 1622 1621 1675 1672
+ 1335 5
= 1677 1
+ 51 142
= 1679 294
refl 1569
law 1681
subst 1680 25 42 1670 1682
= 1336 1308
spec 1345 17 1346
spec 1684 1 1685
subst 1678 1569 1621 1683 1686
= 1613 13
= 321 1
= 1 1135
= 1135 1
= 1356 169
refl 1179
law 1693
subst 1692 1178 17 1393 1694
addS 17 0
law 1696
subst 1691 1179 152 1695 1697
refl 1109
law 1699
subst 1690 1109 152 1698 1700
subst 1689 1109 1559 1640 1701
refl 153
law 1703
subst 1688 152 1559 1702 1704
subst 1620 1568 1621 1687 1705
subst 1620 1621 1622 1676 1706
subst 1614 25 5 1619 1707
mp 154 1612 1708
intro 1709
mp 1206 316 1710
intro 1711
gen 1712
mp 103 316 1713
intro 1714
dne 1715
intro 1716
gen 1717
gen 1718
mp 160 1611 1719
intro 1720
spec 126 1 316
+ 109 5
= 1723 18
= 1117 109
= 1116 108
imp 1725 1726
+ 348 17
+ 1728 1
= 1729 8
= 1728 5
imp 1730 1731
all 1732
spec 40 109 316
spec 1733 17 1734
spec 1727 5 1735
+ 1116 17
= 1737 1
+ 1 1627
+ 1286 5
= 1 1740
= 1740 1
+ 17 123
+ 1743 5
= 1744 1
+ 5 1299
spec 1588 1 1589
spec 32 108 1747
+ 17 1116
= 1749 25
refl 1586
law 1751
subst 1750 109 1299 1314 1752
+ 1743 1
+ 17 124
= 1754 1755
= 143 1585
all 1757
spec 23 5 316
spec 1758 108 1759
spec 1756 1 1760
subst 1745 1586 1746 1753 1761
subst 1745 1746 1739 1748 1762
= 1740 13
spec 1312 5 1313
refl 143
law 1766
subst 1764 142 1627 1765 1767
subst 1742 1644 1739 1763 1768
subst 1741 143 1739 1769 1767
+ 1299 5
+ 5 123
+ 1772 17
= 1773 1
+ 1 142
+ 5 1286
= 1776 8
refl 1775
law 1778
subst 1777 142 1627 1765 1779
+ 1772 1
+ 5 124
= 1781 1782
spec 22 108 1646
spec 1783 5 1784
subst 1774 1775 1739 1780 1785
= 1737 42
refl 1723
law 1788
subst 1787 109 1299 1314 1789
subst 1738 1771 1739 1786 1790
subst 1738 1739 143 1770 1791
subst 1738 143 18 316 1792
mp 1724 1736 1793
mp 110 1722 1794
intro 1795
mp 128 316 1796
intro 1797
gen 1798
mp 146 316 1799
intro 1800
dne 1801
intro 1802
gen 1803
gen 1804
gen 1805
mp 151 1721 1806
intro 1807
* 348 108
+ 1809 1
= 1810 129
imp 1811 80
all 1812
imp 1813 80
* 420 123
+ 1815 1
= 1816 1809
imp 1817 80
all 1818
imp 1819 80
* 5 108
* 123 1
+ 1821 1822
+ 1809 1823
= 1824 129
spec 1818 1823 316
* 17 123
+ 1827 61
+ 1815 1828
* 1 108
= 1829 1830
+ 348 5
= 1 348
+ 420 17
= 1 1834
refl 1832
law 1836
subst 1835 1832 123 316 1837
refl 123
law 1839
subst 1833 123 1832 1838 1840
* 1834 5
+ 1827 1842
+ 1815 1843
* 1834 1
= 1844 1845
= 1 1116
refl 109
law 1848
subst 1847 109 17 316 1849
subst 1285 17 109 1850 1292
= 1844 1
* 1 348
* 108 348
+ 1821 1854
+ 1853 1855
+ 61 1856
* 1832 109
* 1834 1116
= 1 1859
= 1859 1
+ 5 348
* 1862 1299
+ 17 420
* 1864 1772
= 1865 1
+ 61 1821
+ 1853 1854
+ 1867 1868
* 5 17
+ 1870 1827
* 5 420
* 123 420
+ 1872 1873
+ 1871 1874
= 1875 1
+ 1821 1868
+ 61 1877
+ 1827 1874
+ 1870 1879
+ 1870 1
= 1880 1881
+ 1872 1
+ 1827 1883
+ 1827 1
+ 1872 1885
= 1884 1886
+ 1854 8
+ 1854 1
+ 5 1889
= 1888 1890
all 1891
spec 34 1821 316
spec 1892 1853 1893
spec 1887 1854 1894
refl 1878
law 1896
subst 1882 1877 1856 1895 1897
+ 1871 1
+ 1870 1885
= 1899 1900
* 17 108
+ 1902 5
+ 1903 1
+ 1902 8
= 1904 1905
all 1906
spec 23 61 316
spec 1907 1821 1908
spec 1901 1868 1909
subst 1876 1878 1857 1898 1910
* 5 1299
* 348 1299
+ 1912 1913
* 17 1772
* 420 1772
+ 1915 1916
= 1917 1
+ 1867 1913
+ 1871 1916
= 1920 1899
= 1916 1
* 348 1
+ 1923 1809
* 420 5
+ 1925 1815
= 1926 1
+ 1853 1809
+ 1872 1815
= 1929 1883
* 420 1
* 1 420
= 1931 1932
spec 63 348 316
spec 1933 108 1934
refl 1928
law 1936
subst 1930 1809 1854 1935 1937
+ 1 1815
= 1926 1939
spec 1933 1 1934
refl 1924
law 1942
subst 1940 1923 1853 1941 1943
subst 1927 1928 1868 1938 1944
* 420 8
+ 1925 1931
= 1946 1947
* 443 8
* 443 5
* 443 1
+ 1950 1951
= 1949 1952
all 1953
spec 71 348 316
spec 1954 1 1955
spec 1948 108 1956
subst 1922 1924 1868 1945 1957
refl 1919
law 1959
subst 1921 1913 1868 1958 1960
+ 1 1916
= 1917 1962
= 1915 1
+ 56 1821
+ 66 1827
+ 1 1827
= 1966 1967
* 1 17
= 67 1969
spec 63 5 316
spec 1970 1 1971
refl 1965
law 1973
subst 1968 56 61 1972 1974
* 108 8
+ 131 616
= 1976 1977
all 1978
spec 71 5 316
spec 1979 1 1980
spec 69 108 1981
subst 1964 1965 1867 1975 1982
refl 1914
law 1984
subst 1963 1912 1867 1983 1985
subst 1918 1919 1869 1961 1986
* 1864 1
+ 67 1931
= 1988 1989
* 142 1
+ 616 56
= 1991 1992
all 1993
spec 77 5 316
spec 1994 348 1995
spec 1990 1299 1996
subst 1866 1914 1869 1987 1997
subst 1866 1869 1857 1911 1998
* 1862 109
* 1864 1116
= 2001 1988
refl 2000
law 2003
subst 2002 109 1299 1314 2004
* 1 1116
= 1859 2006
+ 420 1
+ 1 420
= 2008 2009
spec 15 348 316
spec 2010 5 2011
refl 1858
law 2013
subst 2007 1832 1862 2012 2014
subst 1861 2000 1863 2005 2015
subst 1861 1863 1857 1999 2016
subst 1860 1858 1857 2017 2014
+ 1853 1821
+ 61 2019
+ 1854 2020
+ 1872 1827
+ 1870 2022
+ 1873 2023
= 2024 1
+ 1854 2019
+ 61 2026
+ 1873 2022
+ 1870 2028
= 2029 1881
= 2028 1
+ 1854 1821
+ 1853 2032
+ 1873 1827
+ 1872 2034
= 2035 1883
+ 1873 1
+ 1 1873
= 2037 2038
spec 15 1854 316
spec 2039 1821 2040
refl 2033
law 2042
subst 2036 2032 1855 2041 2043
+ 1873 1883
+ 1872 2037
= 2045 2046
* 348 443
+ 2048 8
+ 2048 1
+ 5 2050
= 2049 2051
all 2052
spec 34 1854 316
spec 2053 1853 2054
spec 2047 1821 2055
subst 2031 2033 1856 2044 2056
refl 2027
law 2058
subst 2030 2026 1856 2057 2059
+ 1873 1881
+ 1870 2037
= 2061 2062
spec 2053 61 2054
spec 2063 2019 2064
subst 2025 2027 1857 2060 2065
* 1832 1
+ 1821 2067
+ 1854 2068
+ 1873 1843
= 2070 2037
= 1843 1
+ 61 1853
+ 1821 2073
+ 1870 1872
+ 1827 2075
= 2076 1
+ 1821 1853
+ 61 2078
+ 1827 1872
+ 1870 2080
= 2081 1881
= 1885 1967
spec 15 1821 316
spec 2083 1853 2084
refl 2079
law 2086
subst 2082 2078 2019 2085 2087
+ 1827 1881
= 2089 1900
spec 1892 61 1893
spec 2090 1853 2091
subst 2077 2079 2020 2088 2092
= 1843 1885
= 1842 1
* 1862 1
* 1864 5
= 2097 1
+ 56 1923
+ 66 1925
= 2100 1
+ 61 1923
+ 1870 1925
= 2103 1881
refl 2102
law 2105
subst 2104 1923 1853 1941 2106
+ 1 1925
= 2100 2108
refl 2099
law 2110
subst 2109 56 61 1972 2111
subst 2101 2102 2073 2107 2112
spec 1990 1 1996
subst 2098 2099 2073 2113 2114
= 1842 61
refl 2067
law 2117
subst 2116 1832 1862 2012 2118
subst 2095 2096 2073 2115 2119
refl 2068
law 2121
subst 2094 2067 2073 2120 2122
subst 2072 2074 2020 2093 2123
refl 2069
law 2125
subst 2071 2068 2020 2124 2126
+ 1 1843
= 1844 2128
+ 1809 2068
refl 2130
law 2131
subst 2129 1809 1854 1935 2132
subst 1852 2069 2021 2127 2133
subst 1852 2021 1857 2066 2134
subst 1852 1857 1858 2018 2135
subst 1846 109 17 1851 2136
subst 1831 1832 123 1841 2137
mp 1825 1826 2138
intro 2139
mp 1820 316 2140
intro 2141
gen 2142
mp 112 316 2143
intro 2144
dne 2145
mp 1814 316 2146
intro 2147
gen 2148
mp 127 316 2149
intro 2150
dne 2151
intro 2152
intro 2153
gen 2154
gen 2155
gen 2156
gen 2157
mp 141 1808 2158
intro 2159
+ 123 8
= 2161 17
spec 702 8 316
+ 348 18
= 2164 1
= 2164 13
= 1 123
= 1 1728
refl 1116
law 2169
subst 2168 1116 108 316 2170
refl 108
law 2172
subst 2167 108 1116 2171 2173
+ 1 1772
+ 1728 5
= 1 2176
= 2176 1
+ 17 348
+ 2179 5
= 2180 1
+ 5 1311
spec 32 123 1747
+ 17 1832
= 2184 25
+ 1 348
= 576 2186
spec 15 123 316
spec 2187 1 2188
refl 1782
law 2190
subst 2185 124 1311 2189 2191
+ 2179 1
+ 17 576
= 2193 2194
spec 1758 123 1759
spec 2195 1 2196
subst 2181 1782 2182 2192 2197
subst 2181 2182 2175 2183 2198
= 2176 13
spec 2187 5 2188
refl 1117
law 2202
subst 2200 1116 1772 2201 2203
subst 2178 1781 2175 2199 2204
subst 2177 1117 2175 2205 2203
+ 123 13
+ 5 17
+ 348 2208
= 2209 1
+ 1 1116
+ 5 1728
= 2212 8
refl 2211
law 2214
subst 2213 1116 1772 2201 2215
+ 420 8
+ 5 2008
= 2217 2218
all 2219
spec 34 123 316
spec 2220 1 2221
spec 1323 5 2222
subst 2210 2211 2175 2216 2223
= 2164 576
refl 2161
law 2226
subst 2225 8 13 1564 2227
subst 2165 2207 2175 2224 2228
subst 2165 2175 1117 2206 2229
subst 2166 1116 108 2174 2230
subst 2165 109 17 1851 2231
mp 2162 2163 2232
intro 2233
mp 704 316 2234
intro 2235
gen 2236
mp 112 316 2237
intro 2238
dne 2239
mp 373 316 2240
intro 2241
gen 2242
mp 112 316 2243
intro 2244
dne 2245
intro 2246
intro 2247
gen 2248
gen 2249
gen 2250
mp 122 2160 2251
intro 2252
= 1176 1
spec 102 0 316
= 1178 1
subst 2256 5 1 316 1182
mp 2254 2255 2257
intro 2258
intro 2259
gen 2260
gen 2261
mp 107 2253 2262
intro 2263
= 1147 169
spec 96 51 316
= 1 6
subst 2267 169 294 1244 1523
subst 1231 294 169 2268 1227
mp 2265 2266 2269
intro 2270
gen 2271
mp 99 2264 2272
intro 2273
spec 91 1 316
spec 3 1 316
mp 3 2275 2276
intro 2277
gen 2278
mp 94 2274 2279
intro 2280
= 1232 1
spec 86 0 316
mp 2282 2283 1236
intro 2284
gen 2285
mp 89 2281 2286
intro 2287
spec 81 51 316
spec 53 1 316
mp 53 2289 2290
intro 2291
gen 2292
mp 84 2288 2293
intro 2294
+ 108 17
* 2296 5
= 2297 1
* 1 18
* 5 2296
= 2300 1
+ 1969 61
+ 1821 1870
= 2303 1
+ 67 61
+ 131 1870
= 2306 557
spec 63 1 316
spec 62 5 2308
refl 2305
law 2310
subst 2307 61 56 2309 2311
+ 1 1870
= 2303 2313
spec 62 17 2308
refl 2302
law 2316
subst 2314 1969 67 2315 2317
subst 2304 2305 74 2312 2318
* 5 109
+ 1821 56
= 2320 2321
spec 71 1 316
spec 70 17 2323
spec 2322 5 2324
subst 2301 2302 74 2319 2325
* 2296 1
* 1 2296
= 2327 2328
spec 63 18 316
spec 2329 1 2330
subst 2298 2299 74 2326 2331
gen 2332
gen 2333
gen 2334
mp 78 2295 2335
intro 2336
* 17 1534
* 17 169
+ 66 2339
= 2338 2340
imp 69 2341
all 2342
* 5 1232
* 5 0
+ 56 2345
= 2344 2346
ind 69
* 17 1176
= 2349 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 2353 2354
= 1 613
mul0 5
law 2357
refl 2345
law 2359
subst 2356 2345 0 2358 2360
refl 2352
law 2362
subst 2355 0 2345 2361 2363
= 1 2353
add0 56
law 2366
subst 2365 2352 56 2367 2363
subst 2351 2352 2346 2364 2368
= 2349 67
refl 2344
law 2371
subst 2370 1232 1 1236 2372
subst 2350 56 2346 2369 2373
mp 2347 2348 2374
* 108 1548
= 2376 1
* 17 9
s 18
* 108 2379
= 2380 1
+ 65 17
* 108 18
+ 2383 108
= 2384 1
+ 68 17
* 108 17
+ 2387 131
+ 2388 108
= 2389 1
+ 67 17
+ 66 2391
+ 131 108
+ 2387 2393
+ 2387 1
= 2394 2395
* 108 6
= 1 2397
mulS 17 1
law 2399
refl 2339
law 2401
subst 2398 2339 2391 2400 2402
refl 2392
law 2404
subst 2396 2391 2339 2403 2405
+ 2388 1
+ 2387 557
= 2407 2408
* 123 108
+ 2410 5
+ 2411 1
+ 2410 8
= 2412 2413
all 2414
spec 23 66 316
spec 2415 67 2416
spec 2409 17 2417
subst 2390 2392 2340 2406 2418
= 2384 1299
refl 2382
law 2421
subst 2420 65 68 316 2422
subst 2385 2386 2340 2419 2423
mulS 17 8
law 2425
subst 2381 2382 2340 2424 2426
= 2376 616
addS 5 1
law 2429
refl 2338
law 2431
subst 2428 1534 9 2430 2432
subst 2377 2378 2340 2427 2433
intro 2434
gen 2435
mp 2343 2375 2436
gen 2437
gen 2438
mp 72 2337 2439
intro 2440
* 5 169
* 169 5
= 2442 2443
imp 62 2444
all 2445
= 877 48
ind 62
= 2345 1
subst 730 48 0 728 732
mul0 1
law 2451
subst 2449 0 48 2450 2452
mp 2447 2448 2453
* 17 6
= 2455 1
+ 56 5
+ 66 17
= 2458 1
+ 61 5
* 6 17
= 1 2461
spec 59 1 316
spec 58 5 2463
refl 2443
law 2465
subst 2462 2443 2460 2464 2466
= 2458 42
refl 2457
law 2469
subst 2468 56 61 316 2470
subst 2459 2460 2443 2467 2471
mulS 5 1
law 2473
subst 2456 2457 2443 2472 2474
intro 2475
gen 2476
mp 2446 2454 2477
gen 2478
mp 64 2441 2479
intro 2480
* 6 169
+ 2442 169
= 2482 2483
imp 58 2484
all 2485
* 169 0
+ 877 0
= 2487 2488
ind 58
* 6 0
= 2491 1
+ 2345 0
= 1 2493
add0 877
law 2495
refl 2488
law 2497
subst 2494 2488 877 2496 2498
= 1 2345
refl 877
law 2501
subst 2500 877 0 2452 2502
subst 474 877 2488 2499 2503
mul0 169
law 2505
subst 2492 0 2488 2504 2506
mp 2489 2490 2507
* 152 6
= 2509 1
+ 55 6
* 152 5
+ 2512 152
= 2513 1
+ 57 6
+ 66 5
+ 2516 152
= 2517 1
+ 57 5
s 2519
+ 2516 17
s 2521
= 2522 1
+ 2457 1
s 2524
+ 2458 5
s 2526
= 2527 1
+ 2457 169
+ 2458 6
= 2530 1536
= 1 2455
refl 2442
law 2533
subst 2532 2442 2457 2474 2534
refl 2529
law 2536
subst 2531 2457 2442 2535 2537
= 1 2530
addS 2457 1
law 2540
subst 2539 2529 2525 2541 2537
subst 2528 2529 2483 2538 2542
= 2522 169
+ 2516 1
+ 2354 5
= 2545 2546
+ 2387 5
+ 2548 1
+ 2395 5
= 2549 2550
all 2551
spec 29 56 316
spec 2552 1 2553
spec 2547 5 2554
refl 2520
law 2556
subst 2544 2519 2524 2555 2557
subst 2523 2525 2483 2543 2558
addS 57 5
law 2560
subst 2518 2520 2483 2559 2561
= 2513 1540
refl 2511
law 2564
subst 2563 55 57 316 2565
subst 2514 2515 2483 2562 2566
mulS 6 1
law 2568
subst 2510 2511 2483 2567 2569
intro 2570
gen 2571
mp 2486 2508 2572
gen 2573
mp 60 2481 2574
intro 2575
= 662 1
+ 877 1
+ 2345 5
= 2579 1
= 2579 13
refl 2578
law 2582
subst 2581 877 0 2452 2583
subst 2580 2 1 2276 2584
mulS 1 0
law 2586
subst 2577 2578 1 2585 2587
gen 2588
mp 54 2576 2589
intro 2590
* 0 169
= 2592 0
imp 49 2593
all 2594
* 0 0
= 2596 0
ind 49
mul0 0
law 2599
mp 2597 2598 2600
* 0 6
= 2602 1
+ 48 0
+ 729 0
= 2605 1
add0 48
law 2607
subst 2606 48 0 316 2608
mulS 0 1
law 2610
subst 2603 2604 0 2609 2611
intro 2612
gen 2613
mp 2595 2601 2614
mp 50 2591 2615
intro 2616
= 109 25
= 108 17
imp 2618 2619
= 124 8
= 123 5
imp 2621 2622
all 2623
spec 40 17 316
spec 2624 5 2625
spec 2620 1 2626
= 142 1
= 1627 1
spec 14 5 1226
subst 2629 13 8 2630 316
subst 2628 42 8 2631 1670
mp 36 2627 2632
intro 2633
gen 2634
gen 2635
gen 2636
mp 47 2617 2637
intro 2638
+ 17 169
= 2640 1534
imp 2641 37
imp 38 2642
all 2643
= 1176 1232
imp 2645 100
ind 38
subst 2256 1232 1 1236 316
subst 612 1176 1 2648 1555
intro 2649
mp 2646 2647 2650
= 1622 9
inj 25 8
law 2653
+ 108 6
= 2655 1
subst 2656 1534 9 2430 316
= 1 2655
addS 17 1
law 2659
refl 2640
law 2661
subst 2658 2640 1622 2660 2662
subst 1625 2640 9 2657 2663
mp 2652 2654 2664
mp 36 316 2665
intro 2666
intro 2667
gen 2668
mp 2644 2651 2669
gen 2670
gen 2671
mp 41 2639 2672
intro 2673
+ 108 18
= 2675 1
+ 2296 5
= 2677 1
+ 2208 1
+ 17 108
+ 2680 1
+ 17 109
= 2681 2682
spec 1758 17 1759
spec 2683 1 2684
= 2677 13
spec 1638 5 1639
refl 19
law 2688
subst 2686 18 2208 2687 2689
subst 2678 2679 31 2685 2690
= 1 2677
+ 2296 1
+ 108 25
= 2693 2694
= 1117 2161
all 2696
spec 23 17 316
spec 2697 5 2698
spec 2695 1 2699
subst 2692 19 20 2700 2689
subst 2676 19 31 2691 2701
gen 2702
gen 2703
gen 2704
mp 35 2674 2705
intro 2706
+ 17 13
+ 142 17
= 1 2709
spec 2697 1 2698
spec 1757 5 2711
refl 26
law 2713
subst 2710 26 2708 2712 2714
= 2675 109
refl 20
law 2717
subst 2716 8 13 1564 2718
subst 2676 2708 26 2715 2719
subst 2678 20 26 2720 2700
gen 2721
gen 2722
gen 2723
mp 30 2707 2724
intro 2725
+ 18 169
+ 17 1534
= 2727 2728
imp 21 2729
all 2730
+ 8 0
+ 5 1232
= 2732 2733
ind 21
+ 18 0
= 2736 1
= 18 25
= 1 1176
refl 1232
law 2740
subst 2739 1232 1 1236 2741
refl 8
law 2743
subst 2738 1 1232 2742 2744
add0 8
law 2746
subst 2737 8 2733 2745 2747
mp 2734 2735 2748
+ 2296 6
= 2750 1
s 19
s 2677
= 2753 1
s 20
s 2675
= 2756 1
+ 17 9
+ 108 2379
= 2759 109
= 1 1548
subst 2761 1534 9 2430 1595
refl 2758
law 2763
subst 2760 9 1534 2762 2764
= 1 2759
addS 17 8
law 2767
subst 2766 2758 2755 2768 2764
subst 2757 2758 2728 2765 2769
= 2753 169
refl 2752
law 2772
subst 2771 19 20 316 2773
subst 2754 2755 2728 2770 2774
addS 18 1
law 2776
subst 2751 2752 2728 2775 2777
intro 2778
gen 2779
mp 2731 2749 2780
gen 2781
gen 2782
mp 24 2726 2783
intro 2784
+ 169 5
= 1534 2786
imp 14 2787
all 2788
= 1232 2
ind 14
+ 0 5
= 1 2792
refl 2
law 2794
subst 2793 2 1 2276 2795
subst 2254 1 2 2796 1236
mp 2790 2791 2797
= 2379 1
s 13
+ 6 17
= 1 2801
spec 11 1 316
spec 10 5 2803
refl 2786
law 2805
subst 2802 2786 2800 2804 2806
= 2379 169
refl 9
law 2809
subst 2808 8 13 316 2810
subst 2799 2800 2786 2807 2811
subst 1549 9 2786 2812 2430
intro 2813
gen 2814
mp 2789 2798 2815
gen 2816
mp 16 2785 2817
intro 2818
+ 6 169
s 1534
= 2820 2821
imp 10 2822
all 2823
+ 169 0
= 2825 1233
ind 10
+ 6 0
= 2828 1
subst 1500 1 1232 2742 1523
add0 169
law 2831
subst 2829 169 1233 2830 2832
mp 2826 2827 2833
+ 152 6
= 2835 1
s 7
s 1550
= 2838 1
s 9
s 2379
= 2841 169
refl 2840
law 2843
subst 2842 9 1534 2762 2844
= 2838 169
refl 2837
law 2847
subst 2846 7 9 316 2848
subst 2839 2840 2821 2845 2849
addS 6 1
law 2851
subst 2836 2837 2821 2850 2852
intro 2853
gen 2854
mp 2824 2834 2855
gen 2856
mp 12 2819 2857
intro 2858
+ 0 169
= 2860 169
imp 3 2861
all 2862
+ 0 0
= 2864 0
ind 3
add0 0
law 2867
mp 2865 2866 2868
+ 0 6
= 2870 1
s 2
s 2792
= 2873 169
refl 2872
law 2875
subst 2874 2 1 316 2876
addS 0 1
law 2878
subst 2871 2872 169 2877 2879
intro 2880
gen 2881
mp 2863 2869 2882
mp 4 2859 2883"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))))) :=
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
