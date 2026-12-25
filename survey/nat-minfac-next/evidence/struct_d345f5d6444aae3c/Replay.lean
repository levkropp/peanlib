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
imp 23 60
imp 34 61
all 62
imp 63 3
imp 60 64
imp 65 3
imp 66 3
imp 23 67
imp 68 3
imp 69 8
all 70
imp 56 71
imp 4 72
all 73
all 74"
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
= 59 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 55 5
imp 88 83
all 89
imp 90 83
all 91
= 8 5
imp 93 83
all 94
imp 95 83
all 96
= 2 5
imp 98 83
all 99
imp 100 83
all 101
= 8 6
imp 103 83
all 104
imp 105 83
all 106
= 5 1
= 25 5
imp 109 83
all 110
imp 111 83
imp 108 112
all 113
all 114
v n3
+ 116 1
= 117 17
imp 118 83
all 119
imp 120 83
= 117 5
imp 122 83
all 123
imp 124 83
imp 112 125
imp 121 126
all 127
all 128
all 129
v n4
+ 131 1
= 132 116
imp 133 83
all 134
imp 135 83
* 131 17
+ 137 1
* 116 5
= 138 139
imp 140 83
all 141
imp 142 83
imp 112 143
imp 136 144
all 145
all 146
all 147
all 148
+ 116 5
+ 150 1
= 151 18
imp 152 83
all 153
imp 154 83
imp 155 121
all 156
all 157
all 158
s 17
+ 160 1
= 161 6
imp 162 83
all 163
imp 164 83
imp 112 165
all 166
all 167
= 7 5
imp 169 83
all 170
imp 171 83
imp 172 83
all 173
= 1 0
imp 175 83
s 1
= 5 177
imp 178 83
all 179
imp 180 83
imp 176 181
all 182
imp 112 83
= 8 17
imp 185 83
all 186
imp 187 83
imp 184 188
all 189
all 190
imp 108 83
= 161 5
imp 193 83
all 194
imp 195 83
imp 192 196
imp 112 197
all 198
all 199
imp 188 108
imp 112 201
all 202
all 203
+ 51 1
= 205 5
imp 206 83
all 207
imp 208 83
= 25 69
imp 210 83
all 211
imp 212 83
imp 209 213
all 214
all 215
= 70 5
imp 217 83
all 218
imp 219 83
imp 176 112
imp 220 221
all 222
all 223
= 48 5
imp 225 83
all 226
imp 227 83
imp 228 175
all 229
= 59 17
imp 231 83
all 232
imp 233 83
imp 234 108
imp 220 235
all 236
all 237
= 59 51
imp 239 83
all 240
imp 241 83
= 1 51
imp 242 243
all 244
= 59 116
imp 246 83
all 247
imp 248 83
= 59 131
imp 250 83
all 251
imp 252 83
imp 249 234
imp 253 254
all 255
imp 256 83
imp 234 257
imp 258 83
imp 259 83
imp 249 260
imp 261 83
imp 249 243
imp 253 263
all 264
imp 265 243
imp 243 265
imp 267 83
imp 266 268
imp 269 83
imp 262 270
all 271
all 272
all 273
imp 165 112
all 275
all 276
= 7 17
imp 278 83
all 279
imp 280 83
imp 184 281
all 282
all 283
imp 196 83
imp 285 188
all 286
all 287
s 51
+ 289 1
= 290 5
imp 291 83
all 292
imp 293 83
imp 249 83
imp 281 295
imp 294 296
all 297
imp 298 83
imp 234 299
imp 300 83
imp 301 83
imp 294 302
imp 303 83
imp 304 83
all 305
imp 306 83
imp 307 83
all 298
imp 308 309
all 310
imp 253 83
imp 281 312
imp 294 313
all 314
imp 315 83
imp 249 316
imp 317 83
imp 318 83
imp 294 319
imp 320 83
imp 321 83
all 322
imp 323 83
imp 234 324
imp 294 325
all 326
all 327
= 5 51
imp 329 243
imp 329 83
imp 331 304
imp 332 83
imp 330 333
imp 334 83
imp 335 83
all 336
imp 337 83
all 338
= 17 51
imp 340 243
imp 340 83
imp 342 321
imp 343 83
imp 341 344
imp 345 83
imp 346 188
all 347
imp 234 348
imp 294 349
all 350
all 351
imp 346 196
all 353
imp 234 243
imp 249 355
all 356
imp 354 357
imp 176 358
all 359
all 360
v n5
= 59 362
imp 363 83
all 364
imp 365 83
imp 253 234
imp 366 367
all 368
imp 369 83
imp 249 370
imp 371 83
imp 372 83
imp 253 373
imp 374 83
imp 253 243
imp 366 376
all 377
imp 378 243
imp 243 378
imp 380 83
imp 379 381
imp 382 83
imp 375 383
v n6
= 59 385
imp 386 83
all 387
imp 388 83
imp 389 254
all 390
imp 391 83
imp 234 392
imp 393 83
imp 394 83
imp 366 395
imp 396 83
imp 389 263
all 398
imp 399 243
imp 243 399
imp 401 83
imp 400 402
imp 403 83
imp 397 404
all 405
hyp
spec 273 17 407
spec 406 5 408
spec 384 1 409
mp 262 410 407
mp 266 407 407
intro 412
intro 413
mp 269 411 414
intro 415
dne 416
= 116 51
imp 418 243
imp 418 83
imp 366 83
imp 281 421
imp 294 422
all 423
imp 424 83
imp 253 425
imp 426 83
imp 427 83
imp 294 428
imp 429 83
imp 420 430
imp 431 83
imp 419 432
imp 433 83
s 116
+ 435 1
= 436 5
imp 437 83
all 438
imp 439 83
imp 434 440
all 441
= 5 0
imp 443 83
= 131 51
imp 445 243
imp 445 83
imp 389 83
imp 281 448
imp 294 449
all 450
imp 451 83
imp 366 452
imp 453 83
imp 454 83
imp 294 455
imp 456 83
imp 447 457
imp 458 83
imp 446 459
imp 460 83
imp 461 196
all 462
imp 366 355
all 464
imp 463 465
imp 176 466
spec 360 17 407
spec 467 5 468
mp 444 469 407
mp 442 470 407
mp 265 417 471
intro 472
gen 473
intro 474
intro 475
gen 476
gen 477
intro 478
imp 346 83
all 480
spec 338 5 407
= 436 116
imp 483 83
all 484
imp 485 83
spec 173 17 407
= 25 116
imp 488 83
all 489
imp 490 83
= 436 17
imp 492 83
all 493
imp 494 83
s 131
+ 496 1
= 497 116
imp 498 83
all 499
imp 500 83
= 497 5
imp 502 83
all 503
imp 504 83
imp 125 505
imp 501 506
s 362
+ 508 1
= 509 17
imp 510 83
all 511
imp 512 83
= 509 5
imp 514 83
all 515
imp 516 83
imp 112 517
imp 513 518
all 519
spec 129 160 407
spec 520 5 521
spec 507 17 522
mp 495 523 407
= 8 116
imp 525 83
all 526
imp 527 83
= 132 17
imp 529 83
all 530
imp 531 83
= 132 5
imp 533 83
all 534
imp 535 83
imp 112 536
imp 532 537
all 538
spec 129 5 407
spec 539 1 540
spec 127 17 541
imp 418 329
= 290 17
imp 544 83
all 545
imp 546 83
= 70 131
imp 548 83
all 549
imp 550 83
= 7 116
imp 552 83
all 553
imp 554 83
imp 555 421
imp 294 556
all 557
imp 558 83
imp 551 559
imp 560 83
imp 561 83
imp 547 562
imp 563 83
imp 420 564
imp 565 83
imp 543 566
imp 567 83
imp 461 188
= 362 51
imp 570 243
imp 570 83
v n7
= 59 573
imp 574 83
all 575
imp 576 83
imp 577 83
imp 281 578
imp 294 579
all 580
imp 581 83
imp 389 582
imp 583 83
imp 584 83
imp 294 585
imp 586 83
imp 572 587
imp 588 83
imp 571 589
imp 590 83
imp 591 188
all 592
imp 366 593
imp 294 594
spec 351 116 407
spec 595 1 596
= 51 1
imp 598 83
imp 599 294
imp 209 600
spec 199 51 407
spec 601 1 602
= 0 1
imp 604 83
imp 605 209
imp 101 606
spec 199 0 407
spec 607 1 608
spec 101 1 407
mp 101 609 610
= 17 0
= 48 116
imp 613 83
all 614
imp 615 83
spec 229 17 407
subst 253 1 0 407 407
mp 616 617 618
mp 612 407 619
intro 620
refl 0
law 622
subst 175 0 1 407 623
mp 175 621 624
intro 625
mp 605 611 626
mp 209 603 627
refl 51
law 629
subst 243 51 1 407 630
mp 243 407 631
intro 632
mp 599 628 633
mp 294 597 634
mp 253 635 407
spec 569 5 636
mp 568 637 407
mp 112 542 638
imp 612 83
spec 223 1 407
spec 222 17 641
mp 249 642 407
mp 640 643 407
mp 528 639 644
mp 491 524 645
mp 486 487 646
intro 647
dne 648
intro 649
intro 650
gen 651
intro 652
spec 441 1 407
mp 346 654 407
mp 196 653 655
mp 265 407 656
intro 657
gen 658
mp 481 482 659
intro 660
dne 661
intro 662
intro 663
gen 664
gen 665
mp 361 479 666
intro 667
imp 440 83
imp 669 528
spec 287 5 407
spec 670 1 671
= 70 116
imp 673 83
all 674
imp 675 83
mp 318 407 407
intro 677
intro 678
mp 320 407 679
intro 680
dne 681
mp 315 407 407
intro 683
intro 684
mp 317 682 685
intro 686
dne 687
spec 314 5 688
mp 547 689 407
mp 196 690 407
mp 676 691 407
intro 692
mp 343 407 407
intro 694
intro 695
mp 345 407 696
intro 697
dne 698
mp 342 699 407
mp 321 693 700
intro 701
mp 285 672 702
mp 188 407 703
intro 704
= 1 5
mp 341 407 407
intro 707
intro 708
mp 345 407 709
intro 710
dne 711
mp 340 712 407
refl 1
law 714
subst 706 1 51 713 715
= 205 289
imp 717 83
all 718
imp 719 83
imp 294 209
imp 720 721
= 205 17
imp 723 83
all 724
imp 725 83
imp 112 209
imp 726 727
all 728
spec 129 51 407
spec 729 289 730
spec 722 5 731
spec 106 51 407
mp 720 732 733
mp 547 734 407
subst 528 51 1 716 735
mp 188 407 736
intro 737
mp 342 705 738
intro 739
dne 740
intro 741
gen 742
intro 743
intro 744
gen 745
gen 746
mp 352 668 747
intro 748
imp 243 83
spec 327 1 407
spec 326 1 751
mp 175 407 624
intro 753
mp 605 611 754
mp 209 603 755
mp 599 756 633
mp 294 752 757
spec 86 1 407
mp 86 758 759
imp 481 83
spec 480 1 407
mp 329 407 407
intro 763
dne 764
intro 765
mp 330 407 766
intro 407
mp 332 767 768
intro 769
mp 335 762 770
intro 771
mp 761 407 772
intro 773
gen 774
mp 306 760 775
intro 776
dne 777
mp 338 407 778
intro 779
* 289 1
= 781 5
imp 782 83
all 783
imp 784 83
= 290 289
imp 786 83
all 787
imp 788 83
spec 326 289 751
spec 96 289 407
mp 789 790 791
subst 706 1 0 407 715
* 289 0
= 794 0
= 781 0
imp 796 83
spec 797 0 407
= 794 1
+ 51 51
* 800 0
mul0 800
law 802
* 1 0
= 794 804
= 1 800
= 800 1
+ 51 0
s 808
= 809 177
add0 51
law 811
refl 809
law 813
subst 810 808 51 812 814
addS 51 0
law 816
subst 807 809 289 815 817
refl 800
law 819
subst 806 800 289 818 820
refl 794
law 822
subst 805 289 800 821 823
subst 799 801 0 803 824
mp 795 798 825
intro 826
subst 785 0 1 793 827
mp 785 792 828
mp 306 829 775
intro 830
dne 831
mp 338 407 832
intro 833
mp 176 780 834
intro 835
dne 836
mp 338 407 837
intro 838
= 51 51
imp 243 840
= 290 51
imp 842 83
all 843
imp 844 83
= 7 51
imp 846 83
all 847
imp 848 83
imp 234 83
imp 849 850
imp 294 851
all 852
imp 853 83
imp 91 854
imp 855 83
imp 856 83
imp 845 857
imp 858 83
imp 750 859
imp 860 83
imp 841 861
imp 862 83
spec 336 51 407
intro 630
mp 841 407 865
mp 243 407 407
intro 867
dne 868
intro 869
mp 860 866 870
intro 871
mp 863 864 872
intro 873
mp 338 407 874
intro 875
mp 750 839 876
intro 877
dne 878
gen 879
mp 339 749 880
intro 881
= 7 6
imp 883 83
all 884
imp 885 83
= 7 160
imp 887 83
all 888
imp 889 83
imp 890 295
imp 294 891
imp 324 83
spec 310 5 407
mp 893 894 407
spec 315 177 895
spec 892 1 896
mp 294 897 407
spec 96 177 407
mp 886 898 899
mp 234 900 407
intro 901
dne 902
intro 903
intro 904
gen 905
gen 906
mp 328 882 907
intro 908
all 892
imp 298 910
all 911
= 7 0
imp 913 83
all 914
imp 915 83
imp 916 850
imp 294 917
all 918
ind 298
spec 173 1 407
= 161 0
imp 922 83
all 923
imp 924 83
imp 101 196
imp 925 926
imp 112 440
imp 495 928
all 929
spec 129 177 407
spec 930 0 931
spec 927 1 932
mp 916 933 407
mp 101 934 610
mp 172 921 935
intro 936
intro 937
intro 938
gen 939
mp 919 920 940
imp 281 83
imp 430 83
all 943
imp 944 83
imp 555 312
imp 294 946
all 947
imp 948 83
imp 676 949
imp 950 83
imp 951 83
imp 547 952
imp 953 83
spec 943 5 407
spec 203 1 407
spec 202 5 956
spec 276 1 407
spec 275 5 958
mp 890 959 407
mp 188 957 960
spec 287 1 407
spec 286 5 962
mp 942 963 407
mp 112 961 964
subst 294 1 5 965 407
mp 547 407 966
subst 253 1 5 965 407
mp 676 407 968
mp 948 969 407
intro 970
mp 951 967 971
intro 972
mp 954 955 973
intro 974
mp 945 407 975
mp 83 407 976
intro 977
spec 947 1 407
mp 294 979 407
mp 281 980 407
mp 249 981 407
mp 83 407 982
intro 983
mp 942 978 984
intro 985
dne 986
intro 987
intro 988
intro 989
gen 990
intro 991
gen 992
mp 912 941 993
intro 994
gen 995
mp 311 909 996
intro 997
imp 188 83
spec 283 1 407
spec 282 5 1000
mp 999 1001 407
mp 196 407 1002
intro 1003
dne 1004
intro 1005
gen 1006
gen 1007
mp 288 998 1008
intro 1009
imp 706 83
spec 199 1 407
spec 198 5 1012
imp 125 83
imp 1014 528
spec 190 5 407
spec 1015 1 1016
mp 184 1017 407
mp 188 1013 1018
= 17 1
imp 1020 125
spec 114 5 407
spec 1021 1 1022
subst 706 1 5 407 715
mp 108 1023 1024
mp 112 407 1025
intro 1026
mp 1011 1019 1027
intro 1028
gen 1029
gen 1030
mp 284 1010 1031
intro 1032
+ 17 51
+ 1034 1
+ 5 51
= 1035 1036
imp 1037 83
all 1038
imp 1039 83
+ 131 5
+ 1041 1
= 1042 18
imp 1043 83
all 1044
imp 1045 83
imp 1046 532
all 1047
spec 158 5 407
spec 1048 1 1049
spec 156 51 1050
= 161 1036
imp 1052 83
all 1053
imp 1054 83
= 1035 160
imp 1056 83
all 1057
imp 1058 83
+ 116 51
+ 1060 1
= 1061 435
imp 1062 83
all 1063
imp 1064 83
= 1061 5
imp 1066 83
all 1067
imp 1068 83
imp 440 1069
imp 1065 1070
+ 1 51
+ 131 51
+ 1073 1
= 1074 17
imp 1075 83
all 1076
imp 1077 83
= 1074 5
imp 1079 83
all 1080
imp 1081 83
imp 112 1082
imp 1078 1083
all 1084
spec 129 1036 407
spec 1085 6 1086
spec 1071 1072 1087
= 1036 6
= 1034 1
imp 1090 1069
spec 114 1036 407
spec 1091 6 1092
+ 51 5
= 1 160
= 160 1
= 25 42
spec 15 5 407
spec 1097 51 1098
= 1 1034
+ 5 0
s 1101
+ 17 0
s 1103
= 1104 177
add0 5
law 1106
refl 1102
law 1108
subst 1105 1101 5 1107 1109
addS 5 0
law 1111
subst 1090 1102 6 1110 1112
refl 1036
law 1114
subst 1100 1036 6 1113 1115
subst 1096 1036 1094 1099 1116
refl 6
law 1118
subst 1095 6 1094 1117 1119
subst 1090 1094 6 1120 1099
mp 1089 1093 1121
mp 1059 1088 1122
= 7 1036
imp 1124 83
all 1125
imp 1126 83
= 436 160
imp 1128 83
all 1129
imp 1130 83
imp 196 440
imp 1131 1132
= 497 17
imp 1134 83
all 1135
imp 1136 83
imp 112 505
imp 1137 1138
all 1139
spec 129 6 407
spec 1140 177 1141
spec 1133 1072 1142
mp 165 1143 407
= 177 1072
= 6 1
imp 1146 196
spec 114 177 407
spec 1147 1072 1148
= 1 1036
spec 15 1 407
spec 14 51 1151
refl 1072
law 1153
subst 1150 1072 205 1152 1154
= 1036 1
+ 1 0
s 1157
= 1102 177
add0 1
law 1160
refl 1158
law 1162
subst 1159 1157 1 1161 1163
addS 1 0
law 1165
subst 1156 1158 177 1164 1166
subst 1150 1072 177 1167 1154
subst 1146 1072 205 1152 1168
subst 1146 205 1072 1155 1169
mp 1145 1149 1170
mp 1127 1144 1171
mp 1055 1123 1172
mp 1040 1051 1173
intro 1174
gen 1175
gen 1176
mp 277 1033 1177
intro 1178
spec 264 1 407
mp 249 407 407
intro 1181
intro 1182
mp 261 407 1183
intro 1184
dne 1185
mp 249 1180 1186
mp 259 407 407
intro 1188
intro 1189
mp 261 407 1190
intro 1191
dne 1192
mp 234 407 407
intro 1194
intro 1195
mp 258 1193 1196
intro 1197
dne 1198
mp 234 1187 1199
intro 1200
mp 266 407 1201
spec 244 1 407
imp 253 249
imp 366 1204
all 1205
imp 1206 83
imp 676 1207
imp 1208 83
imp 1209 83
imp 551 1210
mp 1209 407 407
intro 1212
intro 1213
mp 1211 407 1214
intro 1215
dne 1216
mp 1206 407 407
intro 1218
intro 1219
mp 1208 1217 1220
intro 1221
dne 1222
spec 1205 1 1223
mp 253 1224 407
mp 249 1225 407
subst 220 5 51 407 1226
mp 242 1203 1227
intro 1228
intro 1229
gen 1230
intro 1231
mp 267 1202 1232
intro 1233
intro 1234
gen 1235
gen 1236
gen 1237
mp 274 1179 1238
intro 1239
spec 237 1 407
spec 236 51 1241
mp 242 1242 407
spec 91 1 407
mp 91 1243 1244
intro 1245
gen 1246
mp 245 1240 1247
intro 1248
imp 528 1020
imp 125 1250
spec 203 5 407
spec 1251 1 1252
* 116 1
= 1254 5
imp 1255 83
all 1256
imp 1257 83
imp 176 125
imp 1258 1259
spec 223 5 407
spec 1260 1 1261
mp 220 1262 407
mp 176 1263 407
mp 112 1253 1264
spec 222 5 641
mp 234 1266 407
mp 444 1267 407
mp 188 1265 1268
mp 108 407 1269
intro 1270
= 1 17
refl 5
law 1273
subst 1272 5 0 407 1274
subst 108 0 5 1275 407
intro 1276
= 48 17
imp 1278 83
all 1279
imp 1280 83
spec 229 5 407
subst 249 1 0 407 407
mp 1281 1282 1283
mp 443 1277 1284
subst 706 1 5 1285 715
mp 108 407 1286
intro 1287
mp 176 1271 1288
intro 1289
dne 1290
mp 108 407 1291
intro 1292
subst 1020 0 1 793 407
intro 1294
spec 229 1 407
subst 234 5 0 407 407
mp 228 1296 1297
mp 175 1295 1298
mp 108 407 1299
intro 1300
mp 444 1293 1301
intro 1302
dne 1303
intro 1304
intro 1305
gen 1306
gen 1307
mp 238 1249 1308
intro 1309
spec 49 1 407
* 0 5
= 1 1312
refl 48
law 1314
subst 1313 48 5 407 1315
subst 1020 48 0 1311 1316
mp 443 407 1317
intro 1318
gen 1319
mp 227 407 1320
intro 1321
dne 1322
intro 1323
gen 1324
mp 230 1310 1325
intro 1326
+ 139 1
= 1328 17
imp 1329 83
all 1330
imp 1331 83
= 117 139
imp 1333 83
all 1334
imp 1335 83
= 132 137
imp 1337 83
all 1338
imp 1339 83
= 138 5
imp 1341 83
all 1342
imp 1343 83
imp 1344 536
imp 1340 1345
+ 362 1
= 1347 17
imp 1348 83
all 1349
imp 1350 83
= 1347 5
imp 1352 83
all 1353
imp 1354 83
imp 112 1355
imp 1351 1356
all 1357
spec 129 17 407
spec 1358 70 1359
spec 1346 5 1360
* 131 5
= 132 1362
imp 1363 83
all 1364
imp 1365 83
imp 209 1366
spec 215 17 407
spec 1367 1 1368
mp 209 1369 755
mp 1336 1361 1370
= 139 1
imp 1372 1344
spec 114 70 407
spec 1373 5 1374
mp 217 1375 407
mp 1332 1371 1376
intro 1377
* 17 0
mul0 17
law 1380
= 139 1254
refl 70
law 1383
subst 1382 1 0 407 1384
subst 1372 1379 0 1381 1385
= 1 139
subst 1387 70 5 407 1384
subst 1020 70 0 1386 1388
mp 443 407 1389
intro 1390
mp 176 1378 1391
mp 121 407 1392
intro 1393
gen 1394
mp 219 407 1395
intro 1396
dne 1397
intro 1398
intro 1399
gen 1400
gen 1401
mp 224 1327 1402
intro 1403
* 17 51
+ 1405 1
= 1406 69
imp 1407 83
all 1408
imp 1409 83
= 25 1405
imp 1411 83
all 1412
imp 1413 83
* 116 51
= 117 1415
imp 1416 83
all 1417
imp 1418 83
+ 1415 1
= 1420 5
imp 1421 83
all 1422
imp 1423 83
imp 1424 125
imp 1419 1425
* 5 51
spec 539 1427 540
spec 1426 59 1428
= 5 1427
spec 1021 1427 1022
= 1 1405
spec 53 5 407
refl 1427
law 1434
subst 1432 1427 5 1433 1435
mp 1430 1431 1436
mp 1414 1429 1437
= 25 17
imp 1439 83
all 1440
imp 1441 83
= 117 116
imp 1443 83
all 1444
imp 1445 83
= 1420 139
imp 1447 83
all 1448
imp 1449 83
imp 209 1450
imp 1446 1451
= 132 131
imp 1453 83
all 1454
imp 1455 83
= 138 1362
imp 1457 83
all 1458
imp 1459 83
imp 112 1460
imp 1456 1461
all 1462
= 1347 116
imp 1464 83
all 1465
imp 1466 83
* 362 17
+ 1468 1
= 1469 139
imp 1470 83
all 1471
imp 1472 83
imp 112 1473
imp 1467 1474
all 1475
all 1476
spec 148 5 407
spec 1477 5 1478
spec 1463 51 1479
spec 1452 1 1480
spec 96 5 407
mp 1442 1481 1482
mp 209 1483 407
mp 1410 1438 1484
intro 1485
gen 1486
gen 1487
mp 216 1404 1488
intro 1489
= 161 17
imp 1491 83
all 1492
imp 1493 83
spec 173 5 407
spec 1140 1 1141
spec 929 5 1496
imp 1020 83
imp 1498 440
imp 125 1499
spec 199 5 407
spec 1500 1 1501
mp 112 1502 407
mp 192 1503 407
mp 196 1497 1504
mp 188 1505 407
mp 1494 1495 1506
intro 1507
dne 1508
intro 1509
intro 1510
gen 1511
gen 1512
mp 204 1490 1513
intro 1514
spec 182 1 407
mp 176 1516 407
spec 499 1 407
+ 496 5
= 1519 1
= 1 116
+ 131 17
= 1 1522
refl 150
law 1524
subst 1523 150 17 407 1525
refl 17
law 1527
subst 1521 17 150 1526 1528
= 1519 132
subst 1272 5 177 407 1274
+ 1 116
+ 51 1532
+ 116 177
+ 131 6
= 1 1535
= 1535 1
+ 116 205
+ 131 1094
= 1539 1
+ 51 117
+ 51 1041
= 1542 205
+ 1 131
= 132 1544
spec 15 116 407
spec 1545 1 1546
refl 1541
law 1548
subst 1543 117 1532 1547 1549
+ 131 205
+ 51 132
= 1551 1552
+ 362 8
+ 5 1347
= 1554 1555
all 1556
spec 34 116 407
spec 1557 51 1558
spec 1553 1 1559
subst 1540 1541 1533 1550 1560
= 1535 132
refl 1534
law 1563
subst 1562 177 205 1169 1564
subst 1537 1538 1533 1561 1565
subst 1536 1534 1533 1566 1564
+ 51 116
+ 1568 1
+ 51 131
+ 1570 5
= 1571 1
+ 1570 1
= 1573 1552
+ 1094 1
+ 51 8
= 1575 1576
all 1577
spec 23 51 407
spec 1578 116 1579
spec 1574 1 1580
subst 1572 1541 1533 1550 1581
= 1519 13
= 496 1
spec 1545 51 1546
= 1 1073
= 1073 1
+ 116 0
s 1588
+ 131 0
s 1590
= 1591 177
add0 116
law 1593
refl 1589
law 1595
subst 1592 1588 116 1594 1596
addS 116 0
law 1598
subst 1587 1589 435 1597 1599
refl 1060
law 1601
subst 1586 1060 435 1600 1602
subst 1584 1060 1568 1585 1603
refl 436
law 1605
subst 1583 435 1568 1604 1606
subst 1520 1569 1533 1582 1607
subst 1520 1533 1534 1567 1608
subst 1530 177 5 1531 1609
subst 1520 150 17 1529 1610
mp 492 1518 1611
intro 1612
mp 501 407 1613
intro 1614
gen 1615
mp 180 1517 1616
intro 1617
dne 1618
mp 495 407 1619
intro 1620
= 116 1
= 116 117
= 1 1588
add0 17
law 1625
refl 1103
law 1627
subst 1624 1103 17 1626 1628
subst 1623 0 1 793 1629
subst 1622 25 5 407 1630
mp 37 407 1631
intro 1632
dne 1633
mp 495 407 1634
intro 1635
mp 176 1621 1636
intro 1637
dne 1638
mp 495 407 1639
intro 1640
gen 1641
mp 111 407 1642
intro 1643
dne 1644
intro 1645
intro 1646
gen 1647
gen 1648
mp 200 1515 1649
intro 1650
= 8 160
imp 1652 83
all 1653
imp 1654 83
imp 285 1655
all 1656
imp 190 1657
all 1658
imp 101 83
= 8 0
imp 1661 83
all 1662
imp 1663 83
imp 1660 1664
all 1665
ind 190
mp 101 407 610
intro 1668
dne 1669
intro 1670
gen 1671
mp 1666 1667 1672
= 25 435
imp 1674 83
all 1675
imp 1676 83
= 8 496
imp 1678 83
all 1679
imp 1680 83
spec 167 1 407
spec 166 17 1682
imp 536 83
= 8 131
imp 1685 83
all 1686
imp 1687 83
imp 1684 1688
spec 1689 1 407
= 497 6
imp 1691 83
all 1692
imp 1693 83
imp 536 1694
spec 167 17 407
spec 1695 1 1696
mp 125 1697 407
subst 505 177 5 1531 1698
mp 495 407 1699
intro 1700
mp 1014 1690 1701
mp 528 1683 1702
subst 1681 177 5 1531 1703
mp 1677 407 1704
intro 1705
gen 1706
mp 180 1517 1707
intro 1708
dne 1709
mp 1655 407 1710
intro 1711
= 8 435
imp 1713 83
all 1714
imp 1715 83
spec 101 6 407
subst 1716 0 1 793 1717
mp 1655 407 1718
intro 1719
mp 176 1712 1720
intro 1721
dne 1722
intro 1723
gen 1724
intro 1725
gen 1726
mp 1659 1673 1727
mp 191 1651 1728
intro 1729
= 177 0
imp 1731 83
= 6 177
imp 1733 83
all 1734
imp 1735 83
imp 1732 1736
imp 182 1737
all 1738
= 0 0
imp 1740 83
= 0 177
imp 1742 83
all 1743
imp 1744 83
imp 1741 1745
ind 182
mp 1740 407 623
intro 1748
dne 1749
intro 1750
mp 1746 1747 1751
= 177 177
spec 1734 1 407
refl 177
law 1755
mp 1753 1754 1756
intro 1757
intro 1758
intro 1759
gen 1760
mp 1739 1752 1761
mp 183 1730 1762
intro 1763
nz 1
law 1765
+ 5 177
= 1767 1101
+ 1 6
= 1769 1157
= 6 0
imp 1770 1771
+ 1 160
= 1773 13
= 160 5
imp 1774 1775
all 1776
spec 46 177 407
spec 1777 0 1778
spec 1772 5 1779
+ 17 6
= 1781 1
+ 160 5
= 1783 1
= 1 1103
refl 1101
law 1786
subst 1785 1101 5 1107 1787
subst 1784 5 1101 1788 407
+ 51 13
= 1 1783
+ 51 17
+ 1792 5
= 1793 1
+ 51 18
= 1795 205
spec 1097 1 1098
refl 1576
law 1798
subst 1796 8 13 1797 1799
+ 1792 1
+ 51 25
= 1801 1802
spec 1578 5 1579
spec 1803 1 1804
subst 1794 1576 1790 1800 1805
= 1783 13
refl 7
law 1808
subst 1807 6 1094 1117 1809
subst 1784 1575 1790 1806 1810
subst 1791 7 1790 1811 1809
+ 5 205
+ 17 1094
= 1814 1
+ 17 205
= 1816 1802
+ 116 8
+ 5 117
= 1818 1819
all 1820
spec 34 5 407
spec 1821 51 1822
spec 1817 1 1823
subst 1815 1576 1790 1800 1824
= 1781 25
refl 1767
law 1827
subst 1826 177 205 1169 1828
subst 1782 1813 1790 1825 1829
subst 1782 1790 7 1812 1830
subst 1782 7 1101 1789 1831
mp 1768 1780 1832
mp 1731 1766 1833
mp 83 407 1834
intro 1835
gen 1836
mp 171 407 1837
intro 1838
dne 1839
intro 1840
gen 1841
mp 174 1764 1842
intro 1843
spec 1129 1 407
+ 435 5
= 1846 177
= 1 150
refl 25
law 1849
subst 1848 25 5 407 1850
subst 1272 5 25 1851 1274
= 1846 1
+ 51 42
s 25
s 150
= 1 1856
= 1856 1
+ 42 51
+ 5 116
+ 1860 51
= 1861 1
+ 1 1792
= 1813 1576
spec 34 1 407
spec 33 51 1865
spec 1864 17 1866
+ 1 1034
+ 5 1060
= 1869 8
= 117 1532
spec 15 17 407
spec 1871 51 1872
refl 1868
law 1874
subst 1870 1034 1792 1873 1875
+ 1860 1
= 1877 1819
spec 23 1 407
spec 22 17 1879
spec 1878 51 1880
subst 1862 1868 1863 1876 1881
subst 1862 1863 1854 1867 1882
s 42
= 1 1861
+ 42 0
s 1886
+ 1860 0
s 1888
= 1889 177
add0 42
law 1891
refl 1887
law 1893
subst 1890 1886 42 1892 1894
addS 42 0
law 1896
subst 1862 1887 1884 1895 1897
refl 1859
law 1899
subst 1885 1859 1884 1898 1900
= 1856 177
spec 1871 1 1872
refl 1855
law 1904
subst 1902 25 42 1903 1905
subst 1858 1884 1859 1901 1906
subst 1858 1859 1854 1883 1907
subst 1857 1855 1854 1908 1905
+ 1568 5
= 1910 1
+ 51 150
= 1912 205
refl 1802
law 1914
subst 1913 25 42 1903 1915
= 1569 1541
spec 1578 17 1579
spec 1917 1 1918
subst 1911 1802 1854 1916 1919
= 1846 13
= 435 1
= 1 1060
= 1060 1
= 1589 177
refl 1104
law 1926
subst 1925 1103 17 1626 1927
addS 17 0
law 1929
subst 1924 1104 160 1928 1930
refl 1034
law 1932
subst 1923 1034 160 1931 1933
subst 1922 1034 1792 1873 1934
refl 161
law 1936
subst 1921 160 1792 1935 1937
subst 1853 1801 1854 1920 1938
subst 1853 1854 1855 1909 1939
subst 1847 25 5 1852 1940
mp 162 1845 1941
intro 1942
mp 1131 407 1943
intro 1944
gen 1945
mp 111 407 1946
intro 1947
dne 1948
intro 1949
gen 1950
gen 1951
mp 168 1844 1952
intro 1953
spec 134 1 407
+ 117 5
= 1956 18
= 1042 117
= 1041 116
imp 1958 1959
+ 362 17
+ 1961 1
= 1962 8
= 1961 5
imp 1963 1964
all 1965
spec 40 117 407
spec 1966 17 1967
spec 1960 5 1968
+ 1041 17
= 1970 1
+ 1 1860
+ 1522 5
= 1 1973
= 1973 1
+ 17 131
+ 1976 5
= 1977 1
+ 5 1532
spec 1821 1 1822
spec 32 116 1980
+ 17 1041
= 1982 25
refl 1819
law 1984
subst 1983 117 1532 1547 1985
+ 1976 1
+ 17 132
= 1987 1988
= 151 1818
all 1990
spec 23 5 407
spec 1991 116 1992
spec 1989 1 1993
subst 1978 1819 1979 1986 1994
subst 1978 1979 1972 1981 1995
= 1973 13
spec 1545 5 1546
refl 151
law 1999
subst 1997 150 1860 1998 2000
subst 1975 1877 1972 1996 2001
subst 1974 151 1972 2002 2000
+ 1532 5
+ 5 131
+ 2005 17
= 2006 1
+ 1 150
+ 5 1522
= 2009 8
refl 2008
law 2011
subst 2010 150 1860 1998 2012
+ 2005 1
+ 5 132
= 2014 2015
spec 22 116 1879
spec 2016 5 2017
subst 2007 2008 1972 2013 2018
= 1970 42
refl 1956
law 2021
subst 2020 117 1532 1547 2022
subst 1971 2004 1972 2019 2023
subst 1971 1972 151 2003 2024
subst 1971 151 18 407 2025
mp 1957 1969 2026
mp 118 1955 2027
intro 2028
mp 136 407 2029
intro 2030
gen 2031
mp 154 407 2032
intro 2033
dne 2034
intro 2035
gen 2036
gen 2037
gen 2038
mp 159 1954 2039
intro 2040
* 362 116
+ 2042 1
= 2043 137
imp 2044 83
all 2045
imp 2046 83
* 385 131
+ 2048 1
= 2049 2042
imp 2050 83
all 2051
imp 2052 83
* 5 116
* 131 1
+ 2054 2055
+ 2042 2056
= 2057 137
spec 2051 2056 407
* 17 131
+ 2060 64
+ 2048 2061
* 1 116
= 2062 2063
+ 362 5
= 1 362
+ 385 17
= 1 2067
refl 2065
law 2069
subst 2068 2065 131 407 2070
refl 131
law 2072
subst 2066 131 2065 2071 2073
* 2067 5
+ 2060 2075
+ 2048 2076
* 2067 1
= 2077 2078
= 1 1041
refl 117
law 2081
subst 2080 117 17 407 2082
subst 1521 17 117 2083 1528
= 2077 1
* 1 362
* 116 362
+ 2054 2087
+ 2086 2088
+ 64 2089
* 2065 117
* 2067 1041
= 1 2092
= 2092 1
+ 5 362
* 2095 1532
+ 17 385
* 2097 2005
= 2098 1
+ 64 2054
+ 2086 2087
+ 2100 2101
* 5 17
+ 2103 2060
* 5 385
* 131 385
+ 2105 2106
+ 2104 2107
= 2108 1
+ 2054 2101
+ 64 2110
+ 2060 2107
+ 2103 2112
+ 2103 1
= 2113 2114
+ 2105 1
+ 2060 2116
+ 2060 1
+ 2105 2118
= 2117 2119
+ 2087 8
+ 2087 1
+ 5 2122
= 2121 2123
all 2124
spec 34 2054 407
spec 2125 2086 2126
spec 2120 2087 2127
refl 2111
law 2129
subst 2115 2110 2089 2128 2130
+ 2104 1
+ 2103 2118
= 2132 2133
* 17 116
+ 2135 5
+ 2136 1
+ 2135 8
= 2137 2138
all 2139
spec 23 64 407
spec 2140 2054 2141
spec 2134 2101 2142
subst 2109 2111 2090 2131 2143
* 5 1532
* 362 1532
+ 2145 2146
* 17 2005
* 385 2005
+ 2148 2149
= 2150 1
+ 2100 2146
+ 2104 2149
= 2153 2132
= 2149 1
* 362 1
+ 2156 2042
* 385 5
+ 2158 2048
= 2159 1
+ 2086 2042
+ 2105 2048
= 2162 2116
* 385 1
* 1 385
= 2164 2165
spec 66 362 407
spec 2166 116 2167
refl 2161
law 2169
subst 2163 2042 2087 2168 2170
+ 1 2048
= 2159 2172
spec 2166 1 2167
refl 2157
law 2175
subst 2173 2156 2086 2174 2176
subst 2160 2161 2101 2171 2177
* 385 8
+ 2158 2164
= 2179 2180
* 573 8
* 573 5
* 573 1
+ 2183 2184
= 2182 2185
all 2186
spec 74 362 407
spec 2187 1 2188
spec 2181 116 2189
subst 2155 2157 2101 2178 2190
refl 2152
law 2192
subst 2154 2146 2101 2191 2193
+ 1 2149
= 2150 2195
= 2148 1
+ 59 2054
+ 69 2060
+ 1 2060
= 2199 2200
* 1 17
= 70 2202
spec 66 5 407
spec 2203 1 2204
refl 2198
law 2206
subst 2201 59 64 2205 2207
* 116 8
+ 139 1254
= 2209 2210
all 2211
spec 74 5 407
spec 2212 1 2213
spec 72 116 2214
subst 2197 2198 2100 2208 2215
refl 2147
law 2217
subst 2196 2145 2100 2216 2218
subst 2151 2152 2102 2194 2219
* 2097 1
+ 70 2164
= 2221 2222
* 150 1
+ 1254 59
= 2224 2225
all 2226
spec 80 5 407
spec 2227 362 2228
spec 2223 1532 2229
subst 2099 2147 2102 2220 2230
subst 2099 2102 2090 2144 2231
* 2095 117
* 2097 1041
= 2234 2221
refl 2233
law 2236
subst 2235 117 1532 1547 2237
* 1 1041
= 2092 2239
+ 385 1
+ 1 385
= 2241 2242
spec 15 362 407
spec 2243 5 2244
refl 2091
law 2246
subst 2240 2065 2095 2245 2247
subst 2094 2233 2096 2238 2248
subst 2094 2096 2090 2232 2249
subst 2093 2091 2090 2250 2247
+ 2086 2054
+ 64 2252
+ 2087 2253
+ 2105 2060
+ 2103 2255
+ 2106 2256
= 2257 1
+ 2087 2252
+ 64 2259
+ 2106 2255
+ 2103 2261
= 2262 2114
= 2261 1
+ 2087 2054
+ 2086 2265
+ 2106 2060
+ 2105 2267
= 2268 2116
+ 2106 1
+ 1 2106
= 2270 2271
spec 15 2087 407
spec 2272 2054 2273
refl 2266
law 2275
subst 2269 2265 2088 2274 2276
+ 2106 2116
+ 2105 2270
= 2278 2279
* 362 573
+ 2281 8
+ 2281 1
+ 5 2283
= 2282 2284
all 2285
spec 34 2087 407
spec 2286 2086 2287
spec 2280 2054 2288
subst 2264 2266 2089 2277 2289
refl 2260
law 2291
subst 2263 2259 2089 2290 2292
+ 2106 2114
+ 2103 2270
= 2294 2295
spec 2286 64 2287
spec 2296 2252 2297
subst 2258 2260 2090 2293 2298
* 2065 1
+ 2054 2300
+ 2087 2301
+ 2106 2076
= 2303 2270
= 2076 1
+ 64 2086
+ 2054 2306
+ 2103 2105
+ 2060 2308
= 2309 1
+ 2054 2086
+ 64 2311
+ 2060 2105
+ 2103 2313
= 2314 2114
= 2118 2200
spec 15 2054 407
spec 2316 2086 2317
refl 2312
law 2319
subst 2315 2311 2252 2318 2320
+ 2060 2114
= 2322 2133
spec 2125 64 2126
spec 2323 2086 2324
subst 2310 2312 2253 2321 2325
= 2076 2118
= 2075 1
* 2095 1
* 2097 5
= 2330 1
+ 59 2156
+ 69 2158
= 2333 1
+ 64 2156
+ 2103 2158
= 2336 2114
refl 2335
law 2338
subst 2337 2156 2086 2174 2339
+ 1 2158
= 2333 2341
refl 2332
law 2343
subst 2342 59 64 2205 2344
subst 2334 2335 2306 2340 2345
spec 2223 1 2229
subst 2331 2332 2306 2346 2347
= 2075 64
refl 2300
law 2350
subst 2349 2065 2095 2245 2351
subst 2328 2329 2306 2348 2352
refl 2301
law 2354
subst 2327 2300 2306 2353 2355
subst 2305 2307 2253 2326 2356
refl 2302
law 2358
subst 2304 2301 2253 2357 2359
+ 1 2076
= 2077 2361
+ 2042 2301
refl 2363
law 2364
subst 2362 2042 2087 2168 2365
subst 2085 2302 2254 2360 2366
subst 2085 2254 2090 2299 2367
subst 2085 2090 2091 2251 2368
subst 2079 117 17 2084 2369
subst 2064 2065 131 2074 2370
mp 2058 2059 2371
intro 2372
mp 2053 407 2373
intro 2374
gen 2375
mp 120 407 2376
intro 2377
dne 2378
mp 2047 407 2379
intro 2380
gen 2381
mp 135 407 2382
intro 2383
dne 2384
intro 2385
intro 2386
gen 2387
gen 2388
gen 2389
gen 2390
mp 149 2041 2391
intro 2392
+ 131 8
= 2394 17
spec 1465 8 407
+ 362 18
= 2397 1
= 2397 13
= 1 131
= 1 1961
refl 1041
law 2402
subst 2401 1041 116 407 2403
refl 116
law 2405
subst 2400 116 1041 2404 2406
+ 1 2005
+ 1961 5
= 1 2409
= 2409 1
+ 17 362
+ 2412 5
= 2413 1
+ 5 1544
spec 32 131 1980
+ 17 2065
= 2417 25
+ 1 362
= 1347 2419
spec 15 131 407
spec 2420 1 2421
refl 2015
law 2423
subst 2418 132 1544 2422 2424
+ 2412 1
+ 17 1347
= 2426 2427
spec 1991 131 1992
spec 2428 1 2429
subst 2414 2015 2415 2425 2430
subst 2414 2415 2408 2416 2431
= 2409 13
spec 2420 5 2421
refl 1042
law 2435
subst 2433 1041 2005 2434 2436
subst 2411 2014 2408 2432 2437
subst 2410 1042 2408 2438 2436
+ 131 13
+ 5 17
+ 362 2441
= 2442 1
+ 1 1041
+ 5 1961
= 2445 8
refl 2444
law 2447
subst 2446 1041 2005 2434 2448
+ 385 8
+ 5 2241
= 2450 2451
all 2452
spec 34 131 407
spec 2453 1 2454
spec 1556 5 2455
subst 2443 2444 2408 2449 2456
= 2397 1347
refl 2394
law 2459
subst 2458 8 13 1797 2460
subst 2398 2440 2408 2457 2461
subst 2398 2408 1042 2439 2462
subst 2399 1041 116 2407 2463
subst 2398 117 17 2084 2464
mp 2395 2396 2465
intro 2466
mp 1467 407 2467
intro 2468
gen 2469
mp 120 407 2470
intro 2471
dne 2472
mp 532 407 2473
intro 2474
gen 2475
mp 120 407 2476
intro 2477
dne 2478
intro 2479
intro 2480
gen 2481
gen 2482
gen 2483
mp 130 2393 2484
intro 2485
= 1101 1
spec 110 0 407
= 1103 1
subst 2489 5 1 407 1107
mp 2487 2488 2490
intro 2491
intro 2492
gen 2493
gen 2494
mp 115 2486 2495
intro 2496
= 1072 177
spec 104 51 407
= 1 6
subst 2500 177 205 1169 1756
subst 1156 205 177 2501 1152
mp 2498 2499 2502
intro 2503
gen 2504
mp 107 2497 2505
intro 2506
spec 99 1 407
spec 3 1 407
mp 3 2508 2509
intro 2510
gen 2511
mp 102 2507 2512
intro 2513
= 1157 1
spec 94 0 407
mp 2515 2516 1161
intro 2517
gen 2518
mp 97 2514 2519
intro 2520
spec 89 1 407
spec 56 1 407
mp 56 2522 2523
intro 2524
gen 2525
mp 92 2521 2526
intro 2527
spec 84 51 407
spec 53 1 407
mp 53 2529 2530
intro 2531
gen 2532
mp 87 2528 2533
intro 2534
+ 116 17
* 2536 5
= 2537 1
* 1 18
* 5 2536
= 2540 1
+ 2202 64
+ 2054 2103
= 2543 1
+ 70 64
+ 139 2103
= 2546 1328
spec 66 1 407
spec 65 5 2548
refl 2545
law 2550
subst 2547 64 59 2549 2551
+ 1 2103
= 2543 2553
spec 65 17 2548
refl 2542
law 2556
subst 2554 2202 70 2555 2557
subst 2544 2545 77 2552 2558
* 5 117
+ 2054 59
= 2560 2561
spec 74 1 407
spec 73 17 2563
spec 2562 5 2564
subst 2541 2542 77 2559 2565
* 2536 1
* 1 2536
= 2567 2568
spec 66 18 407
spec 2569 1 2570
subst 2538 2539 77 2566 2571
gen 2572
gen 2573
gen 2574
mp 81 2535 2575
intro 2576
* 17 1767
* 17 177
+ 69 2579
= 2578 2580
imp 72 2581
all 2582
* 5 1157
* 5 0
+ 59 2585
= 2584 2586
ind 72
* 17 1101
= 2589 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2593 2594
= 1 1379
mul0 5
law 2597
refl 2585
law 2599
subst 2596 2585 0 2598 2600
refl 2592
law 2602
subst 2595 0 2585 2601 2603
= 1 2593
add0 59
law 2606
subst 2605 2592 59 2607 2603
subst 2591 2592 2586 2604 2608
= 2589 70
refl 2584
law 2611
subst 2610 1157 1 1161 2612
subst 2590 59 2586 2609 2613
mp 2587 2588 2614
* 116 1781
= 2616 1
* 17 9
s 18
* 116 2619
= 2620 1
+ 68 17
* 116 18
+ 2623 116
= 2624 1
+ 71 17
* 116 17
+ 2627 139
+ 2628 116
= 2629 1
+ 70 17
+ 69 2631
+ 139 116
+ 2627 2633
+ 2627 1
= 2634 2635
* 116 6
= 1 2637
mulS 17 1
law 2639
refl 2579
law 2641
subst 2638 2579 2631 2640 2642
refl 2632
law 2644
subst 2636 2631 2579 2643 2645
+ 2628 1
+ 2627 1328
= 2647 2648
* 131 116
+ 2650 5
+ 2651 1
+ 2650 8
= 2652 2653
all 2654
spec 23 69 407
spec 2655 70 2656
spec 2649 17 2657
subst 2630 2632 2580 2646 2658
= 2624 1532
refl 2622
law 2661
subst 2660 68 71 407 2662
subst 2625 2626 2580 2659 2663
mulS 17 8
law 2665
subst 2621 2622 2580 2664 2666
= 2616 1254
addS 5 1
law 2669
refl 2578
law 2671
subst 2668 1767 9 2670 2672
subst 2617 2618 2580 2667 2673
intro 2674
gen 2675
mp 2583 2615 2676
gen 2677
gen 2678
mp 75 2577 2679
intro 2680
* 5 177
* 177 5
= 2682 2683
imp 65 2684
all 2685
= 804 48
ind 65
= 2585 1
subst 1313 48 0 1311 1315
mul0 1
law 2691
subst 2689 0 48 2690 2692
mp 2687 2688 2693
* 17 6
= 2695 1
+ 59 5
+ 69 17
= 2698 1
+ 64 5
* 6 17
= 1 2701
spec 62 1 407
spec 61 5 2703
refl 2683
law 2705
subst 2702 2683 2700 2704 2706
= 2698 42
refl 2697
law 2709
subst 2708 59 64 407 2710
subst 2699 2700 2683 2707 2711
mulS 5 1
law 2713
subst 2696 2697 2683 2712 2714
intro 2715
gen 2716
mp 2686 2694 2717
gen 2718
mp 67 2681 2719
intro 2720
* 6 177
+ 2682 177
= 2722 2723
imp 61 2724
all 2725
* 177 0
+ 804 0
= 2727 2728
ind 61
* 6 0
= 2731 1
+ 2585 0
= 1 2733
add0 804
law 2735
refl 2728
law 2737
subst 2734 2728 804 2736 2738
= 1 2585
refl 804
law 2741
subst 2740 804 0 2692 2742
subst 604 804 2728 2739 2743
mul0 177
law 2745
subst 2732 0 2728 2744 2746
mp 2729 2730 2747
* 160 6
= 2749 1
+ 58 6
* 160 5
+ 2752 160
= 2753 1
+ 60 6
+ 69 5
+ 2756 160
= 2757 1
+ 60 5
s 2759
+ 2756 17
s 2761
= 2762 1
+ 2697 1
s 2764
+ 2698 5
s 2766
= 2767 1
+ 2697 177
+ 2698 6
= 2770 1769
= 1 2695
refl 2682
law 2773
subst 2772 2682 2697 2714 2774
refl 2769
law 2776
subst 2771 2697 2682 2775 2777
= 1 2770
addS 2697 1
law 2780
subst 2779 2769 2765 2781 2777
subst 2768 2769 2723 2778 2782
= 2762 177
+ 2756 1
+ 2594 5
= 2785 2786
+ 2627 5
+ 2788 1
+ 2635 5
= 2789 2790
all 2791
spec 29 59 407
spec 2792 1 2793
spec 2787 5 2794
refl 2760
law 2796
subst 2784 2759 2764 2795 2797
subst 2763 2765 2723 2783 2798
addS 60 5
law 2800
subst 2758 2760 2723 2799 2801
= 2753 1773
refl 2751
law 2804
subst 2803 58 60 407 2805
subst 2754 2755 2723 2802 2806
mulS 6 1
law 2808
subst 2750 2751 2723 2807 2809
intro 2810
gen 2811
mp 2726 2748 2812
gen 2813
mp 63 2721 2814
intro 2815
* 51 177
= 2817 177
imp 56 2818
all 2819
* 51 0
= 2821 0
ind 56
mul0 51
law 2824
mp 2822 2823 2825
* 51 6
= 2827 1
+ 55 51
* 51 5
+ 2830 51
= 2831 1
+ 55 0
s 2833
+ 2830 0
s 2835
= 2836 1
s 55
s 2830
= 2839 177
refl 2838
law 2841
subst 2840 55 1 407 2842
= 2836 177
add0 55
law 2845
refl 2834
law 2847
subst 2844 2833 55 2846 2848
subst 2837 2838 177 2843 2849
addS 55 0
law 2851
subst 2832 2834 177 2850 2852
mulS 51 1
law 2854
subst 2828 2829 177 2853 2855
intro 2856
gen 2857
mp 2820 2826 2858
mp 57 2816 2859
intro 2860
= 1427 1
+ 804 1
+ 2585 5
= 2864 1
= 2864 13
refl 2863
law 2867
subst 2866 804 0 2692 2868
subst 2865 2 1 2509 2869
mulS 1 0
law 2871
subst 2862 2863 1 2870 2872
gen 2873
mp 54 2861 2874
intro 2875
* 0 177
= 2877 0
imp 49 2878
all 2879
* 0 0
= 2881 0
ind 49
mul0 0
law 2884
mp 2882 2883 2885
* 0 6
= 2887 1
+ 48 0
+ 1312 0
= 2890 1
add0 48
law 2892
subst 2891 48 0 407 2893
mulS 0 1
law 2895
subst 2888 2889 0 2894 2896
intro 2897
gen 2898
mp 2880 2886 2899
mp 50 2876 2900
intro 2901
= 117 25
= 116 17
imp 2903 2904
= 132 8
= 131 5
imp 2906 2907
all 2908
spec 40 17 407
spec 2909 5 2910
spec 2905 1 2911
= 150 1
= 1860 1
spec 14 5 1151
subst 2914 13 8 2915 407
subst 2913 42 8 2916 1903
mp 36 2912 2917
intro 2918
gen 2919
gen 2920
gen 2921
mp 47 2902 2922
intro 2923
+ 17 177
= 2925 1767
imp 2926 37
imp 38 2927
all 2928
= 1101 1157
imp 2930 108
ind 38
subst 2489 1157 1 1161 407
subst 1020 1101 1 2933 1788
intro 2934
mp 2931 2932 2935
= 1855 9
inj 25 8
law 2938
+ 116 6
= 2940 1
subst 2941 1767 9 2670 407
= 1 2940
addS 17 1
law 2944
refl 2925
law 2946
subst 2943 2925 1855 2945 2947
subst 1858 2925 9 2942 2948
mp 2937 2939 2949
mp 36 407 2950
intro 2951
intro 2952
gen 2953
mp 2929 2936 2954
gen 2955
gen 2956
mp 41 2924 2957
intro 2958
+ 116 18
= 2960 1
+ 2536 5
= 2962 1
+ 2441 1
+ 17 116
+ 2965 1
+ 17 117
= 2966 2967
spec 1991 17 1992
spec 2968 1 2969
= 2962 13
spec 1871 5 1872
refl 19
law 2973
subst 2971 18 2441 2972 2974
subst 2963 2964 31 2970 2975
= 1 2962
+ 2536 1
+ 116 25
= 2978 2979
= 1042 2394
all 2981
spec 23 17 407
spec 2982 5 2983
spec 2980 1 2984
subst 2977 19 20 2985 2974
subst 2961 19 31 2976 2986
gen 2987
gen 2988
gen 2989
mp 35 2959 2990
intro 2991
+ 17 13
+ 150 17
= 1 2994
spec 2982 1 2983
spec 1990 5 2996
refl 26
law 2998
subst 2995 26 2993 2997 2999
= 2960 117
refl 20
law 3002
subst 3001 8 13 1797 3003
subst 2961 2993 26 3000 3004
subst 2963 20 26 3005 2985
gen 3006
gen 3007
gen 3008
mp 30 2992 3009
intro 3010
+ 18 177
+ 17 1767
= 3012 3013
imp 21 3014
all 3015
+ 8 0
+ 5 1157
= 3017 3018
ind 21
+ 18 0
= 3021 1
= 18 25
= 1 1101
refl 1157
law 3025
subst 3024 1157 1 1161 3026
refl 8
law 3028
subst 3023 1 1157 3027 3029
add0 8
law 3031
subst 3022 8 3018 3030 3032
mp 3019 3020 3033
+ 2536 6
= 3035 1
s 19
s 2962
= 3038 1
s 20
s 2960
= 3041 1
+ 17 9
+ 116 2619
= 3044 117
= 1 1781
subst 3046 1767 9 2670 1828
refl 3043
law 3048
subst 3045 9 1767 3047 3049
= 1 3044
addS 17 8
law 3052
subst 3051 3043 3040 3053 3049
subst 3042 3043 3013 3050 3054
= 3038 177
refl 3037
law 3057
subst 3056 19 20 407 3058
subst 3039 3040 3013 3055 3059
addS 18 1
law 3061
subst 3036 3037 3013 3060 3062
intro 3063
gen 3064
mp 3016 3034 3065
gen 3066
gen 3067
mp 24 3011 3068
intro 3069
+ 177 5
= 1767 3071
imp 14 3072
all 3073
= 1157 2
ind 14
+ 0 5
= 1 3077
refl 2
law 3079
subst 3078 2 1 2509 3080
subst 2487 1 2 3081 1161
mp 3075 3076 3082
= 2619 1
s 13
+ 6 17
= 1 3086
spec 11 1 407
spec 10 5 3088
refl 3071
law 3090
subst 3087 3071 3085 3089 3091
= 2619 177
refl 9
law 3094
subst 3093 8 13 407 3095
subst 3084 3085 3071 3092 3096
subst 1782 9 3071 3097 2670
intro 3098
gen 3099
mp 3074 3083 3100
gen 3101
mp 16 3070 3102
intro 3103
+ 6 177
s 1767
= 3105 3106
imp 10 3107
all 3108
+ 177 0
= 3110 1158
ind 10
+ 6 0
= 3113 1
subst 1733 1 1157 3027 1756
add0 177
law 3116
subst 3114 177 1158 3115 3117
mp 3111 3112 3118
+ 160 6
= 3120 1
s 7
s 1783
= 3123 1
s 9
s 2619
= 3126 177
refl 3125
law 3128
subst 3127 9 1767 3047 3129
= 3123 177
refl 3122
law 3132
subst 3131 7 9 407 3133
subst 3124 3125 3106 3130 3134
addS 6 1
law 3136
subst 3121 3122 3106 3135 3137
intro 3138
gen 3139
mp 3109 3119 3140
gen 3141
mp 12 3104 3142
intro 3143
+ 0 177
= 3145 177
imp 3 3146
all 3147
+ 0 0
= 3149 0
ind 3
add0 0
law 3152
mp 3150 3151 3153
+ 0 6
= 3155 1
s 2
s 3077
= 3158 177
refl 3157
law 3160
subst 3159 2 1 407 3161
addS 0 1
law 3163
subst 3156 3157 177 3162 3164
intro 3165
gen 3166
mp 3148 3154 3167
mp 4 3144 3168"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → ((∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))) → (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (n2 = (Nat.succ 0)))))))) :=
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
