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
s 1
= 0 2
bot
imp 3 4
v n1
= 6 2
imp 7 3
imp 7 4
s 2
+ 10 0
= 11 6
imp 12 4
all 13
imp 14 4
* 6 0
v n2
= 16 17
imp 18 4
all 19
imp 20 4
s 6
+ 22 0
= 23 17
imp 24 4
all 25
imp 26 4
v n3
= 16 28
imp 29 4
all 30
imp 31 4
imp 32 4
imp 27 33
imp 15 34
all 35
imp 36 4
imp 21 37
imp 38 4
imp 39 4
imp 15 40
imp 41 4
imp 9 42
imp 43 4
imp 8 44
imp 45 4
+ 28 0
= 47 6
imp 48 4
all 49
imp 50 4
imp 46 51
all 52
imp 5 53
= 0 6
imp 5 55
imp 21 56
all 57
imp 58 4
imp 15 59
imp 60 4
imp 21 51
imp 61 62
all 63
imp 54 64
imp 64 54
imp 66 4
imp 65 67
imp 68 4
all 69
all 70"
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
imp 171 118
all 214
all 215
= 7 17
imp 217 89
all 218
imp 219 89
imp 198 220
all 221
all 222
imp 184 89
imp 224 202
all 225
all 226
s 51
+ 228 1
= 229 5
imp 230 89
all 231
imp 232 89
= 59 17
imp 234 89
all 235
imp 236 89
= 59 122
imp 238 89
all 239
imp 240 89
imp 241 89
imp 220 242
imp 233 243
all 244
imp 245 89
imp 237 246
imp 247 89
imp 248 89
imp 233 249
imp 250 89
imp 251 89
all 252
imp 253 89
imp 254 89
all 245
imp 255 256
all 257
= 59 137
imp 259 89
all 260
imp 261 89
imp 262 89
imp 220 263
imp 233 264
all 265
imp 266 89
imp 241 267
imp 268 89
imp 269 89
imp 233 270
imp 271 89
imp 272 89
all 273
imp 274 89
imp 237 275
imp 233 276
all 277
all 278
= 5 51
= 1 51
imp 280 281
imp 280 89
imp 283 251
imp 284 89
imp 282 285
imp 286 89
imp 287 89
all 288
imp 289 89
all 290
+ 51 1
= 292 5
imp 293 89
all 294
imp 295 89
= 25 69
imp 297 89
all 298
imp 299 89
imp 296 300
all 301
all 302
= 70 5
imp 304 89
all 305
imp 306 89
imp 190 118
imp 307 308
all 309
all 310
= 48 5
imp 312 89
all 313
imp 314 89
imp 315 189
all 316
imp 237 114
imp 307 318
all 319
all 320
= 59 51
imp 322 89
all 323
imp 324 89
imp 325 281
all 326
= 17 51
imp 328 281
imp 328 89
imp 330 272
imp 331 89
imp 329 332
imp 333 89
imp 334 202
all 335
imp 237 336
imp 233 337
all 338
all 339
imp 281 89
= 1 5
imp 341 342
imp 237 343
all 344
imp 345 89
imp 233 346
imp 347 89
imp 348 89
imp 185 349
imp 283 350
imp 307 351
all 352
all 353
= 229 17
imp 355 89
all 356
imp 357 89
imp 184 349
imp 358 359
imp 307 360
all 361
all 362
imp 342 89
imp 364 89
imp 341 365
imp 366 89
imp 367 89
imp 237 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 349 373
imp 233 374
all 375
= 5 0
imp 377 89
imp 190 378
imp 307 379
all 380
all 381
imp 220 89
imp 233 383
imp 384 89
imp 385 89
imp 237 386
imp 387 89
imp 388 89
all 389
imp 390 89
imp 349 391
imp 233 392
all 393
imp 237 89
imp 220 395
imp 233 396
all 397
imp 398 89
imp 233 399
imp 400 89
imp 348 401
imp 401 348
imp 403 89
imp 402 404
imp 405 89
all 406
* 122 1
= 408 17
imp 409 89
all 410
imp 411 89
= 408 5
imp 413 89
all 414
imp 415 89
imp 307 416
imp 412 417
all 418
all 419
all 420
imp 251 348
all 422
all 423
imp 287 348
all 425
imp 341 426
all 427
imp 287 237
all 429
all 430
imp 237 131
imp 348 432
all 433
imp 287 131
all 435
imp 341 436
imp 434 437
imp 437 434
hyp
imp 334 89
all 441
spec 290 5 440
= 138 17
imp 444 89
all 445
imp 446 89
= 138 5
imp 448 89
all 449
imp 450 89
v n5
+ 452 1
= 453 17
imp 454 89
all 455
imp 456 89
= 453 5
imp 458 89
all 459
imp 460 89
imp 118 461
imp 457 462
v n6
+ 464 1
= 465 17
imp 466 89
all 467
imp 468 89
= 465 5
imp 470 89
all 471
imp 472 89
imp 118 473
imp 469 474
all 475
spec 135 122 440
spec 476 1 477
spec 463 5 478
= 122 51
imp 480 281
imp 480 89
= 59 452
imp 483 89
all 484
imp 485 89
imp 486 89
imp 220 487
imp 233 488
all 489
imp 490 89
imp 262 491
imp 492 89
imp 493 89
imp 233 494
imp 495 89
imp 482 496
imp 497 89
imp 481 498
imp 499 89
imp 500 461
= 229 51
imp 502 89
all 503
imp 504 89
spec 179 51 440
= 1 17
imp 341 507
imp 241 508
all 509
imp 510 89
imp 358 511
mp 358 440 440
intro 513
intro 514
mp 512 440 515
intro 516
dne 517
subst 233 5 51 440 518
mp 505 506 519
intro 520
= 70 51
imp 522 89
all 523
imp 524 89
spec 326 5 440
subst 416 17 51 440 440
mp 525 526 527
mp 280 521 528
intro 529
mp 330 440 530
spec 501 1 531
mp 334 532 440
mp 451 479 533
= 8 122
imp 535 89
all 536
imp 537 89
imp 500 538
= 70 122
imp 540 89
all 541
imp 542 89
= 137 51
imp 544 281
imp 544 89
= 59 464
imp 547 89
all 548
imp 549 89
imp 550 89
imp 220 551
imp 233 552
all 553
imp 554 89
imp 486 555
imp 556 89
imp 557 89
imp 233 558
imp 559 89
imp 546 560
imp 561 89
imp 545 562
imp 563 89
imp 564 202
all 565
imp 262 566
imp 233 567
spec 339 17 440
spec 568 5 569
mp 358 570 518
mp 543 571 440
spec 539 1 572
mp 334 573 440
mp 202 534 574
mp 447 440 575
intro 576
gen 577
mp 442 443 578
intro 579
dne 580
intro 581
intro 582
gen 583
intro 584
mp 439 440 585
imp 241 451
imp 348 587
spec 588 1 440
imp 334 348
spec 427 5 440
mp 283 591 440
spec 590 1 592
mp 287 593 440
mp 348 589 594
imp 334 241
spec 430 5 440
spec 596 1 597
mp 287 598 440
mp 237 595 599
intro 600
gen 601
intro 602
intro 603
mp 438 586 604
intro 605
gen 606
gen 607
intro 608
mp 284 440 440
intro 610
intro 611
mp 286 440 612
intro 613
dne 614
mp 283 615 440
mp 248 440 440
intro 617
intro 618
mp 250 616 619
intro 620
dne 621
mp 237 440 440
intro 623
intro 624
mp 247 622 625
intro 626
dne 627
mp 237 440 628
intro 629
mp 282 440 440
intro 631
intro 632
mp 286 440 633
intro 634
dne 635
mp 280 636 440
refl 1
law 638
subst 342 1 51 637 639
spec 97 5 440
subst 241 51 1 640 641
mp 237 440 642
intro 643
mp 283 630 644
intro 645
dne 646
intro 647
gen 648
gen 649
mp 431 609 650
intro 651
imp 272 348
spec 423 5 440
spec 653 1 654
mp 251 655 616
intro 656
gen 657
intro 658
gen 659
mp 428 652 660
intro 661
spec 406 1 440
mp 403 440 440
intro 664
intro 665
mp 405 663 666
intro 667
dne 668
mp 233 440 440
= 7 122
imp 671 89
all 672
imp 673 89
imp 674 263
imp 233 675
all 676
imp 677 89
imp 543 678
imp 679 89
imp 680 89
imp 358 681
mp 680 440 440
intro 683
intro 684
mp 682 440 685
intro 686
dne 687
mp 677 440 440
intro 689
intro 690
mp 679 688 691
intro 692
dne 693
spec 676 1 694
mp 233 695 440
mp 220 696 440
imp 416 307
imp 543 698
spec 420 1 440
spec 419 5 700
spec 699 17 701
mp 237 702 440
mp 543 703 440
mp 241 697 704
intro 705
intro 706
intro 707
gen 708
mp 398 670 709
intro 710
mp 401 669 711
intro 712
mp 245 440 440
intro 714
intro 715
mp 247 440 716
intro 717
dne 718
mp 245 713 719
intro 720
mp 247 440 625
intro 722
dne 723
mp 237 721 724
intro 725
mp 250 440 619
intro 727
dne 728
mp 248 726 729
intro 730
intro 670
intro 732
mp 250 440 733
intro 734
dne 735
mp 233 731 736
intro 737
mp 251 738 440
intro 739
gen 740
gen 741
mp 424 662 742
intro 743
* 137 1
= 745 17
imp 746 89
all 747
imp 748 89
* 452 1
= 750 122
imp 751 89
all 752
imp 753 89
* 137 59
= 755 17
spec 752 59 440
* 452 69
= 758 1
* 137 5
* 760 1
* 452 17
* 762 5
= 763 1
= 763 64
refl 761
law 766
subst 765 760 122 440 767
subst 764 408 17 440 768
= 1 763
* 762 1
* 452 70
= 771 772
* 464 5
* 774 1
* 464 59
= 775 776
all 777
spec 86 137 440
spec 778 5 779
spec 773 1 780
subst 770 761 755 781 767
subst 759 761 17 769 782
mp 756 757 783
intro 784
mp 754 440 785
intro 786
gen 787
mp 411 440 788
intro 789
dne 790
mp 749 440 791
intro 792
gen 793
mp 411 440 794
intro 795
dne 796
intro 797
intro 798
gen 799
gen 800
gen 801
mp 421 744 802
intro 803
mp 347 440 733
intro 805
dne 806
mp 233 440 807
imp 512 89
spec 362 1 440
spec 361 5 810
mp 237 811 440
mp 233 812 440
mp 220 813 440
mp 809 814 440
intro 815
intro 816
intro 817
gen 818
mp 398 808 819
intro 820
intro 821
mp 402 440 822
spec 393 1 440
mp 233 824 440
mp 349 825 440
imp 674 242
imp 233 827
spec 828 1 440
mp 233 829 440
mp 220 830 440
mp 237 831 440
intro 832
mp 220 440 440
intro 834
intro 835
mp 384 440 836
intro 837
dne 838
mp 220 833 839
intro 840
mp 384 440 733
intro 842
dne 843
mp 233 841 844
intro 845
mp 385 440 440
intro 847
intro 848
mp 387 440 849
intro 850
dne 851
mp 385 846 852
intro 853
mp 387 440 625
intro 855
dne 856
mp 237 854 857
intro 858
mp 388 859 440
mp 89 440 860
intro 861
gen 862
mp 390 826 863
intro 864
dne 865
intro 866
dne 867
intro 868
mp 398 440 440
intro 870
intro 871
mp 400 440 872
intro 873
dne 874
mp 398 869 875
intro 876
mp 400 440 733
intro 878
dne 879
mp 233 877 880
intro 881
mp 401 882 440
intro 883
mp 403 823 884
intro 885
gen 886
mp 407 804 887
intro 888
spec 375 1 440
mp 233 890 440
mp 349 891 440
imp 674 89
imp 233 893
imp 894 89
imp 895 89
imp 241 896
imp 897 89
imp 898 89
all 899
imp 900 89
spec 899 1 440
= 51 1
imp 903 89
imp 904 233
imp 296 905
spec 208 51 440
spec 906 1 907
= 0 1
imp 909 89
imp 910 296
imp 107 911
spec 208 0 440
spec 912 1 913
spec 107 1 440
mp 107 914 915
spec 381 1 440
spec 380 5 917
mp 237 918 440
= 0 5
= 292 17
imp 921 89
all 922
imp 923 89
imp 296 910
spec 187 0 440
spec 925 5 926
= 292 228
imp 928 89
all 929
imp 930 89
imp 233 296
imp 931 932
imp 118 296
imp 924 934
all 935
spec 135 51 440
spec 936 228 937
spec 933 5 938
spec 112 51 440
mp 931 939 940
mp 358 941 440
mp 924 927 942
refl 5
law 944
subst 507 5 0 440 945
mp 920 943 946
intro 947
mp 378 919 948
refl 0
law 950
subst 189 0 1 440 951
mp 189 949 952
intro 953
mp 910 916 954
mp 296 908 955
refl 51
law 957
subst 281 51 1 440 958
mp 281 440 959
intro 960
mp 904 956 961
mp 233 440 962
spec 208 1 440
spec 207 5 964
spec 310 1 440
spec 309 5 966
mp 237 967 440
mp 378 968 948
mp 202 965 969
mp 364 970 440
mp 220 963 971
intro 972
mp 385 623 973
intro 974
mp 388 902 975
intro 976
intro 977
mp 364 440 440
intro 979
intro 980
mp 366 440 981
intro 982
dne 983
mp 364 978 984
intro 985
mp 341 440 440
intro 987
intro 988
mp 366 440 989
intro 990
dne 991
mp 341 986 992
intro 993
mp 367 440 440
intro 995
intro 996
mp 369 440 997
intro 998
dne 999
mp 367 994 1000
intro 1001
mp 369 440 625
intro 1003
dne 1004
mp 237 1002 1005
intro 1006
mp 370 1007 440
mp 901 440 1008
intro 1009
gen 1010
mp 372 892 1011
intro 1012
dne 1013
intro 1014
intro 1015
gen 1016
mp 394 889 1017
intro 1018
spec 316 1 440
subst 237 5 0 440 440
mp 315 1020 1021
mp 189 440 1022
intro 1023
intro 1024
intro 1025
gen 1026
gen 1027
mp 382 1019 1028
intro 1029
imp 507 89
imp 1031 89
imp 341 1032
imp 1033 89
imp 1034 89
imp 241 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
spec 1038 1 440
mp 364 987 440
intro 1042
mp 367 623 1043
intro 1044
mp 370 1041 1045
intro 1046
mp 1040 440 1047
intro 1048
dne 1049
intro 1050
intro 1051
gen 1052
mp 345 670 1053
intro 1054
mp 348 440 1055
intro 1056
dne 1057
intro 1058
intro 1059
gen 1060
mp 376 1030 1061
intro 1062
= 17 1
imp 1064 89
imp 1065 349
imp 330 1066
imp 416 1067
spec 353 5 440
spec 1068 1 1069
mp 307 1070 440
= 51 5
imp 233 904
spec 187 51 440
spec 1073 5 1074
mp 358 1075 440
subst 507 5 51 440 945
mp 1072 1076 1077
intro 1078
mp 283 1071 1079
s 122
+ 1081 1
= 1082 5
imp 1083 89
all 1084
imp 1085 89
imp 1086 1065
spec 187 5 440
spec 1087 1 1088
mp 184 1089 440
mp 185 1080 1090
intro 1091
intro 1092
intro 1093
gen 1094
gen 1095
mp 363 1063 1096
intro 1097
mp 345 440 440
intro 1099
intro 1100
mp 347 440 1101
intro 1102
dne 1103
spec 344 5 1104
mp 307 1105 440
mp 283 1106 440
mp 114 440 1107
intro 1108
intro 1109
intro 1110
intro 1111
gen 1112
gen 1113
mp 354 1098 1114
intro 1115
imp 1086 89
imp 1117 538
spec 226 5 440
spec 1118 1 1119
mp 269 440 440
intro 1121
intro 1122
mp 271 440 1123
intro 1124
dne 1125
mp 266 440 440
intro 1127
intro 1128
mp 268 1126 1129
intro 1130
dne 1131
spec 265 5 1132
mp 358 1133 440
mp 184 1134 440
mp 543 1135 440
intro 1136
mp 331 440 440
intro 1138
intro 1139
mp 333 440 1140
intro 1141
dne 1142
mp 330 1143 440
mp 272 1137 1144
intro 1145
mp 224 1120 1146
mp 202 440 1147
intro 1148
mp 329 440 440
intro 1150
intro 1151
mp 333 440 1152
intro 1153
dne 1154
mp 328 1155 440
subst 342 1 51 1156 639
subst 538 51 1 1157 942
mp 202 440 1158
intro 1159
mp 330 1149 1160
intro 1161
dne 1162
intro 1163
gen 1164
intro 1165
intro 1166
gen 1167
gen 1168
mp 340 1116 1169
intro 1170
spec 320 1 440
spec 319 51 1172
mp 325 1173 440
spec 97 1 440
mp 97 1174 1175
intro 1176
gen 1177
mp 327 1171 1178
intro 1179
imp 538 1064
imp 131 1181
spec 212 5 440
spec 1182 1 1183
imp 190 131
imp 416 1185
spec 310 5 440
spec 1186 1 1187
mp 307 1188 440
mp 190 1189 440
mp 118 1184 1190
mp 378 968 440
mp 202 1191 1192
mp 114 440 1193
intro 1194
subst 114 0 5 946 440
intro 1196
= 48 17
imp 1198 89
all 1199
imp 1200 89
spec 316 5 440
subst 241 1 0 440 440
mp 1201 1202 1203
mp 377 1197 1204
subst 342 1 5 1205 639
mp 114 440 1206
intro 1207
mp 190 1195 1208
intro 1209
dne 1210
mp 114 440 1211
intro 1212
subst 342 1 0 440 639
subst 1064 0 1 1214 440
intro 1215
mp 189 1216 1022
mp 114 440 1217
intro 1218
mp 378 1213 1219
intro 1220
dne 1221
intro 1222
intro 1223
gen 1224
gen 1225
mp 321 1180 1226
intro 1227
spec 49 1 440
* 0 5
= 1 1230
refl 48
law 1232
subst 1231 48 5 440 1233
subst 1064 48 0 1229 1234
mp 377 440 1235
intro 1236
gen 1237
mp 314 440 1238
intro 1239
dne 1240
intro 1241
gen 1242
mp 317 1228 1243
intro 1244
+ 145 1
= 1246 17
imp 1247 89
all 1248
imp 1249 89
= 123 145
imp 1251 89
all 1252
imp 1253 89
= 138 143
imp 1255 89
all 1256
imp 1257 89
= 144 5
imp 1259 89
all 1260
imp 1261 89
imp 1262 451
imp 1258 1263
all 463
spec 135 17 440
spec 1265 70 1266
spec 1264 5 1267
= 138 760
imp 1269 89
all 1270
imp 1271 89
imp 296 1272
spec 302 17 440
spec 1273 1 1274
mp 189 440 952
intro 1276
mp 910 916 1277
mp 296 1275 1278
mp 1254 1268 1279
= 145 1
imp 1281 1262
spec 120 70 440
spec 1282 5 1283
mp 304 1284 440
mp 1250 1280 1285
intro 1286
* 17 0
mul0 17
law 1289
= 145 408
refl 70
law 1292
subst 1291 1 0 440 1293
subst 1281 1288 0 1290 1294
= 1 145
subst 1296 70 5 440 1293
subst 1064 70 0 1295 1297
mp 377 440 1298
intro 1299
mp 190 1287 1300
mp 127 440 1301
intro 1302
gen 1303
mp 306 440 1304
intro 1305
dne 1306
intro 1307
intro 1308
gen 1309
gen 1310
mp 311 1245 1311
intro 1312
* 17 51
+ 1314 1
= 1315 69
imp 1316 89
all 1317
imp 1318 89
= 25 1314
imp 1320 89
all 1321
imp 1322 89
* 122 51
= 123 1324
imp 1325 89
all 1326
imp 1327 89
+ 1324 1
= 1329 5
imp 1330 89
all 1331
imp 1332 89
imp 1333 131
imp 1328 1334
imp 118 451
imp 447 1336
all 1337
* 5 51
spec 135 5 440
spec 1338 1339 1340
spec 1335 59 1341
= 5 1339
imp 1064 131
spec 120 5 440
spec 1344 1339 1345
= 1 1314
spec 53 5 440
refl 1339
law 1349
subst 1347 1339 5 1348 1350
mp 1343 1346 1351
mp 1323 1342 1352
= 25 17
imp 1354 89
all 1355
imp 1356 89
= 123 122
imp 1358 89
all 1359
imp 1360 89
= 1329 145
imp 1362 89
all 1363
imp 1364 89
imp 296 1365
imp 1361 1366
= 138 137
imp 1368 89
all 1369
imp 1370 89
= 144 760
imp 1372 89
all 1373
imp 1374 89
imp 118 1375
imp 1371 1376
all 1377
= 453 122
imp 1379 89
all 1380
imp 1381 89
+ 762 1
= 1383 145
imp 1384 89
all 1385
imp 1386 89
imp 118 1387
imp 1382 1388
all 1389
all 1390
spec 154 5 440
spec 1391 5 1392
spec 1378 51 1393
spec 1367 1 1394
spec 102 5 440
mp 1357 1395 1396
mp 296 1397 440
mp 1319 1353 1398
intro 1399
gen 1400
gen 1401
mp 303 1313 1402
intro 1403
spec 278 1 440
spec 277 1 1405
mp 296 908 1278
mp 904 1407 961
mp 233 1406 1408
spec 92 1 440
mp 92 1409 1410
imp 442 89
spec 441 1 440
mp 280 440 440
intro 1414
dne 1415
intro 1416
mp 282 440 1417
intro 440
mp 284 1418 1419
intro 1420
mp 287 1413 1421
intro 1422
mp 1412 440 1423
intro 1424
gen 1425
mp 253 1411 1426
intro 1427
dne 1428
mp 290 440 1429
intro 1430
* 228 1
= 1432 5
imp 1433 89
all 1434
imp 1435 89
= 229 228
imp 1437 89
all 1438
imp 1439 89
spec 277 228 1405
spec 102 228 440
mp 1440 1441 1442
* 228 0
= 1444 0
= 1432 0
imp 1446 89
spec 1447 0 440
= 1444 1
+ 51 51
* 1450 0
mul0 1450
law 1452
* 1 0
= 1444 1454
= 1 1450
= 1450 1
+ 51 0
s 1458
= 1459 191
add0 51
law 1461
refl 1459
law 1463
subst 1460 1458 51 1462 1464
addS 51 0
law 1466
subst 1457 1459 228 1465 1467
refl 1450
law 1469
subst 1456 1450 228 1468 1470
refl 1444
law 1472
subst 1455 228 1450 1471 1473
subst 1449 1451 0 1453 1474
mp 1445 1448 1475
intro 1476
subst 1436 0 1 1214 1477
mp 1436 1443 1478
mp 253 1479 1426
intro 1480
dne 1481
mp 290 440 1482
intro 1483
mp 190 1431 1484
intro 1485
dne 1486
mp 290 440 1487
intro 1488
= 51 51
imp 281 1490
= 7 51
imp 1492 89
all 1493
imp 1494 89
imp 1495 395
imp 233 1496
all 1497
imp 1498 89
imp 97 1499
imp 1500 89
imp 1501 89
imp 505 1502
imp 1503 89
imp 341 1504
imp 1505 89
imp 1491 1506
imp 1507 89
spec 288 51 440
intro 958
mp 1491 440 1510
mp 281 440 440
intro 1512
dne 1513
intro 1514
mp 1505 1511 1515
intro 1516
mp 1508 1509 1517
intro 1518
mp 290 440 1519
intro 1520
mp 341 1489 1521
intro 1522
dne 1523
gen 1524
mp 291 1404 1525
intro 1526
= 7 6
imp 1528 89
all 1529
imp 1530 89
= 7 166
imp 1532 89
all 1533
imp 1534 89
imp 1535 242
imp 233 1536
imp 275 89
spec 257 5 440
mp 1538 1539 440
spec 266 191 1540
spec 1537 1 1541
mp 233 1542 440
spec 102 191 440
mp 1531 1543 1544
mp 237 1545 440
intro 1546
dne 1547
intro 1548
intro 1549
gen 1550
gen 1551
mp 279 1527 1552
intro 1553
all 1537
imp 245 1555
all 1556
= 7 0
imp 1558 89
all 1559
imp 1560 89
imp 1561 395
imp 233 1562
all 1563
ind 245
spec 179 1 440
= 167 0
imp 1567 89
all 1568
imp 1569 89
imp 107 184
imp 1570 1571
= 1082 17
imp 1573 89
all 1574
imp 1575 89
imp 118 1086
imp 1576 1577
all 1578
spec 135 191 440
spec 1579 0 1580
spec 1572 1 1581
mp 1561 1582 440
mp 107 1583 915
mp 178 1566 1584
intro 1585
intro 1586
intro 1587
gen 1588
mp 1564 1565 1589
imp 496 89
all 1591
imp 1592 89
imp 682 89
spec 1591 5 440
spec 212 1 440
spec 211 5 1596
spec 215 1 440
spec 214 5 1598
mp 1535 1599 440
mp 202 1597 1600
spec 226 1 440
spec 225 5 1602
mp 383 1603 440
mp 118 1601 1604
subst 233 1 5 1605 440
mp 358 440 1606
subst 262 1 5 1605 440
mp 543 440 1608
mp 677 1609 440
intro 1610
mp 680 1607 1611
intro 1612
mp 1594 1595 1613
intro 1614
mp 1593 440 1615
mp 89 440 1616
intro 1617
spec 676 1 440
mp 233 1619 440
mp 220 1620 440
mp 241 1621 440
mp 89 440 1622
intro 1623
mp 383 1618 1624
intro 1625
dne 1626
intro 1627
intro 1628
intro 1629
gen 1630
intro 1631
gen 1632
mp 1557 1590 1633
intro 1634
gen 1635
mp 258 1554 1636
intro 1637
imp 202 89
spec 222 1 440
spec 221 5 1640
mp 1639 1641 440
mp 184 440 1642
intro 1643
dne 1644
intro 1645
gen 1646
gen 1647
mp 227 1638 1648
intro 1649
imp 131 89
imp 1651 538
spec 204 5 440
spec 1652 1 1653
mp 198 1654 440
mp 202 965 1655
spec 1344 1 1345
subst 342 1 5 440 639
mp 114 1657 1658
mp 118 440 1659
intro 1660
mp 364 1656 1661
intro 1662
gen 1663
gen 1664
mp 223 1650 1665
intro 1666
+ 17 51
+ 1668 1
+ 5 51
= 1669 1670
imp 1671 89
all 1672
imp 1673 89
+ 137 5
+ 1675 1
= 1676 18
imp 1677 89
all 1678
imp 1679 89
imp 1680 447
all 1681
spec 164 5 440
spec 1682 1 1683
spec 162 51 1684
= 167 1670
imp 1686 89
all 1687
imp 1688 89
= 1669 166
imp 1690 89
all 1691
imp 1692 89
+ 122 51
+ 1694 1
= 1695 1081
imp 1696 89
all 1697
imp 1698 89
= 1695 5
imp 1700 89
all 1701
imp 1702 89
imp 1086 1703
imp 1699 1704
+ 1 51
+ 137 51
+ 1707 1
= 1708 17
imp 1709 89
all 1710
imp 1711 89
= 1708 5
imp 1713 89
all 1714
imp 1715 89
imp 118 1716
imp 1712 1717
all 1718
spec 135 1670 440
spec 1719 6 1720
spec 1705 1706 1721
= 1670 6
= 1668 1
imp 1724 1703
spec 120 1670 440
spec 1725 6 1726
+ 51 5
= 1 166
= 166 1
= 25 42
spec 15 5 440
spec 1731 51 1732
= 1 1668
+ 5 0
s 1735
+ 17 0
s 1737
= 1738 191
add0 5
law 1740
refl 1736
law 1742
subst 1739 1735 5 1741 1743
addS 5 0
law 1745
subst 1724 1736 6 1744 1746
refl 1670
law 1748
subst 1734 1670 6 1747 1749
subst 1730 1670 1728 1733 1750
refl 6
law 1752
subst 1729 6 1728 1751 1753
subst 1724 1728 6 1754 1733
mp 1723 1727 1755
mp 1693 1722 1756
= 7 1670
imp 1758 89
all 1759
imp 1760 89
= 1082 166
imp 1762 89
all 1763
imp 1764 89
imp 184 1086
imp 1765 1766
s 137
+ 1768 1
= 1769 17
imp 1770 89
all 1771
imp 1772 89
= 1769 5
imp 1774 89
all 1775
imp 1776 89
imp 118 1777
imp 1773 1778
all 1779
spec 135 6 440
spec 1780 191 1781
spec 1767 1706 1782
mp 171 1783 440
= 191 1706
= 6 1
imp 1786 184
spec 120 191 440
spec 1787 1706 1788
= 1 1670
spec 15 1 440
spec 14 51 1791
refl 1706
law 1793
subst 1790 1706 292 1792 1794
= 1670 1
+ 1 0
s 1797
= 1736 191
add0 1
law 1800
refl 1798
law 1802
subst 1799 1797 1 1801 1803
addS 1 0
law 1805
subst 1796 1798 191 1804 1806
subst 1790 1706 191 1807 1794
subst 1786 1706 292 1792 1808
subst 1786 292 1706 1795 1809
mp 1785 1789 1810
mp 1761 1784 1811
mp 1689 1757 1812
mp 1674 1685 1813
intro 1814
gen 1815
gen 1816
mp 216 1667 1817
intro 1818
= 167 17
imp 1820 89
all 1821
imp 1822 89
spec 179 5 440
spec 1780 1 1781
spec 1578 5 1825
imp 1065 1086
imp 131 1827
spec 208 5 440
spec 1828 1 1829
mp 118 1830 440
mp 185 1831 440
mp 184 1826 1832
mp 202 1833 440
mp 1823 1824 1834
intro 1835
dne 1836
intro 1837
intro 1838
gen 1839
gen 1840
mp 213 1819 1841
intro 1842
spec 196 1 440
mp 190 1844 440
= 1769 122
imp 1846 89
all 1847
imp 1848 89
spec 1847 1 440
+ 1768 5
= 1851 1
= 1 122
+ 137 17
= 1 1854
refl 156
law 1856
subst 1855 156 17 440 1857
refl 17
law 1859
subst 1853 17 156 1858 1860
= 1851 138
subst 507 5 191 440 945
+ 1 122
+ 51 1864
+ 122 191
+ 137 6
= 1 1867
= 1867 1
+ 122 292
+ 137 1728
= 1871 1
+ 51 123
+ 51 1675
= 1874 292
+ 1 137
= 138 1876
spec 15 122 440
spec 1877 1 1878
refl 1873
law 1880
subst 1875 123 1864 1879 1881
+ 137 292
+ 51 138
= 1883 1884
+ 452 8
+ 5 453
= 1886 1887
all 1888
spec 34 122 440
spec 1889 51 1890
spec 1885 1 1891
subst 1872 1873 1865 1882 1892
= 1867 138
refl 1866
law 1895
subst 1894 191 292 1809 1896
subst 1869 1870 1865 1893 1897
subst 1868 1866 1865 1898 1896
+ 51 122
+ 1900 1
+ 51 137
+ 1902 5
= 1903 1
+ 1902 1
= 1905 1884
+ 1728 1
+ 51 8
= 1907 1908
all 1909
spec 23 51 440
spec 1910 122 1911
spec 1906 1 1912
subst 1904 1873 1865 1882 1913
= 1851 13
= 1768 1
spec 1877 51 1878
= 1 1707
= 1707 1
+ 122 0
s 1920
+ 137 0
s 1922
= 1923 191
add0 122
law 1925
refl 1921
law 1927
subst 1924 1920 122 1926 1928
addS 122 0
law 1930
subst 1919 1921 1081 1929 1931
refl 1694
law 1933
subst 1918 1694 1081 1932 1934
subst 1916 1694 1900 1917 1935
refl 1082
law 1937
subst 1915 1081 1900 1936 1938
subst 1852 1901 1865 1914 1939
subst 1852 1865 1866 1899 1940
subst 1862 191 5 1863 1941
subst 1852 156 17 1861 1942
mp 1573 1850 1943
intro 1944
mp 1849 440 1945
intro 1946
gen 1947
mp 194 1845 1948
intro 1949
dne 1950
mp 1576 440 1951
intro 1952
= 122 1
= 122 123
= 1 1920
add0 17
law 1957
refl 1737
law 1959
subst 1956 1737 17 1958 1960
subst 1955 0 1 1214 1961
subst 1954 25 5 440 1962
mp 37 440 1963
intro 1964
dne 1965
mp 1576 440 1966
intro 1967
mp 190 1953 1968
intro 1969
dne 1970
mp 1576 440 1971
intro 1972
gen 1973
mp 117 440 1974
intro 1975
dne 1976
intro 1977
intro 1978
gen 1979
gen 1980
mp 209 1843 1981
intro 1982
= 8 166
imp 1984 89
all 1985
imp 1986 89
imp 224 1987
all 1988
imp 204 1989
all 1990
imp 107 89
= 8 0
imp 1993 89
all 1994
imp 1995 89
imp 1992 1996
all 1997
ind 204
mp 107 440 915
intro 2000
dne 2001
intro 2002
gen 2003
mp 1998 1999 2004
= 25 1081
imp 2006 89
all 2007
imp 2008 89
= 8 1768
imp 2010 89
all 2011
imp 2012 89
spec 173 1 440
spec 172 17 2014
imp 451 89
= 8 137
imp 2017 89
all 2018
imp 2019 89
imp 2016 2020
spec 2021 1 440
= 1769 6
imp 2023 89
all 2024
imp 2025 89
imp 451 2026
spec 173 17 440
spec 2027 1 2028
mp 131 2029 440
subst 1777 191 5 1863 2030
mp 1576 440 2031
intro 2032
mp 1651 2022 2033
mp 538 2015 2034
subst 2013 191 5 1863 2035
mp 2009 440 2036
intro 2037
gen 2038
mp 194 1845 2039
intro 2040
dne 2041
mp 1987 440 2042
intro 2043
= 8 1081
imp 2045 89
all 2046
imp 2047 89
spec 107 6 440
subst 2048 0 1 1214 2049
mp 1987 440 2050
intro 2051
mp 190 2044 2052
intro 2053
dne 2054
intro 2055
gen 2056
intro 2057
gen 2058
mp 1991 2005 2059
mp 205 1983 2060
intro 2061
= 191 0
imp 2063 89
= 6 191
imp 2065 89
all 2066
imp 2067 89
imp 2064 2068
imp 196 2069
all 2070
= 0 0
imp 2072 89
= 0 191
imp 2074 89
all 2075
imp 2076 89
imp 2073 2077
ind 196
mp 2072 440 951
intro 2080
dne 2081
intro 2082
mp 2078 2079 2083
= 191 191
spec 2066 1 440
refl 191
law 2087
mp 2085 2086 2088
intro 2089
intro 2090
intro 2091
gen 2092
mp 2071 2084 2093
mp 197 2062 2094
intro 2095
mp 184 1826 440
spec 120 1 440
spec 119 5 2098
subst 507 5 1 440 945
mp 342 2099 2100
mp 202 2097 2101
mp 1823 1824 2102
intro 2103
intro 2104
gen 2105
gen 2106
mp 188 2096 2107
intro 2108
nz 1
law 2110
+ 5 191
= 2112 1735
+ 1 6
= 2114 1797
= 6 0
imp 2115 2116
+ 1 166
= 2118 13
= 166 5
imp 2119 2120
all 2121
spec 46 191 440
spec 2122 0 2123
spec 2117 5 2124
+ 17 6
= 2126 1
+ 166 5
= 2128 1
= 1 1737
refl 1735
law 2131
subst 2130 1735 5 1741 2132
subst 2129 5 1735 2133 440
+ 51 13
= 1 2128
+ 51 17
+ 2137 5
= 2138 1
+ 51 18
= 2140 292
spec 1731 1 1732
refl 1908
law 2143
subst 2141 8 13 2142 2144
+ 2137 1
+ 51 25
= 2146 2147
spec 1910 5 1911
spec 2148 1 2149
subst 2139 1908 2135 2145 2150
= 2128 13
refl 7
law 2153
subst 2152 6 1728 1751 2154
subst 2129 1907 2135 2151 2155
subst 2136 7 2135 2156 2154
+ 5 292
+ 17 1728
= 2159 1
+ 17 292
= 2161 2147
+ 122 8
+ 5 123
= 2163 2164
all 2165
spec 34 5 440
spec 2166 51 2167
spec 2162 1 2168
subst 2160 1908 2135 2145 2169
= 2126 25
refl 2112
law 2172
subst 2171 191 292 1809 2173
subst 2127 2158 2135 2170 2174
subst 2127 2135 7 2157 2175
subst 2127 7 1735 2134 2176
mp 2113 2125 2177
mp 2063 2111 2178
mp 89 440 2179
intro 2180
gen 2181
mp 177 440 2182
intro 2183
dne 2184
intro 2185
gen 2186
mp 180 2109 2187
intro 2188
spec 1763 1 440
+ 1081 5
= 2191 191
= 1 156
refl 25
law 2194
subst 2193 25 5 440 2195
subst 507 5 25 2196 945
= 2191 1
+ 51 42
s 25
s 156
= 1 2201
= 2201 1
+ 42 51
+ 5 122
+ 2205 51
= 2206 1
+ 1 2137
= 2158 1908
spec 34 1 440
spec 33 51 2210
spec 2209 17 2211
+ 1 1668
+ 5 1694
= 2214 8
= 123 1864
spec 15 17 440
spec 2216 51 2217
refl 2213
law 2219
subst 2215 1668 2137 2218 2220
+ 2205 1
= 2222 2164
spec 23 1 440
spec 22 17 2224
spec 2223 51 2225
subst 2207 2213 2208 2221 2226
subst 2207 2208 2199 2212 2227
s 42
= 1 2206
+ 42 0
s 2231
+ 2205 0
s 2233
= 2234 191
add0 42
law 2236
refl 2232
law 2238
subst 2235 2231 42 2237 2239
addS 42 0
law 2241
subst 2207 2232 2229 2240 2242
refl 2204
law 2244
subst 2230 2204 2229 2243 2245
= 2201 191
spec 2216 1 2217
refl 2200
law 2249
subst 2247 25 42 2248 2250
subst 2203 2229 2204 2246 2251
subst 2203 2204 2199 2228 2252
subst 2202 2200 2199 2253 2250
+ 1900 5
= 2255 1
+ 51 156
= 2257 292
refl 2147
law 2259
subst 2258 25 42 2248 2260
= 1901 1873
spec 1910 17 1911
spec 2262 1 2263
subst 2256 2147 2199 2261 2264
= 2191 13
= 1081 1
= 1 1694
= 1694 1
= 1921 191
refl 1738
law 2271
subst 2270 1737 17 1958 2272
addS 17 0
law 2274
subst 2269 1738 166 2273 2275
refl 1668
law 2277
subst 2268 1668 166 2276 2278
subst 2267 1668 2137 2218 2279
refl 167
law 2281
subst 2266 166 2137 2280 2282
subst 2198 2146 2199 2265 2283
subst 2198 2199 2200 2254 2284
subst 2192 25 5 2197 2285
mp 168 2190 2286
intro 2287
mp 1765 440 2288
intro 2289
gen 2290
mp 117 440 2291
intro 2292
dne 2293
intro 2294
gen 2295
gen 2296
mp 174 2189 2297
intro 2298
spec 140 1 440
+ 123 5
= 2301 18
= 1676 123
= 1675 122
imp 2303 2304
+ 452 17
+ 2306 1
= 2307 8
= 2306 5
imp 2308 2309
all 2310
spec 40 123 440
spec 2311 17 2312
spec 2305 5 2313
+ 1675 17
= 2315 1
+ 1 2205
+ 1854 5
= 1 2318
= 2318 1
+ 17 137
+ 2321 5
= 2322 1
+ 5 1864
spec 2166 1 2167
spec 32 122 2325
+ 17 1675
= 2327 25
refl 2164
law 2329
subst 2328 123 1864 1879 2330
+ 2321 1
+ 17 138
= 2332 2333
= 157 2163
all 2335
spec 23 5 440
spec 2336 122 2337
spec 2334 1 2338
subst 2323 2164 2324 2331 2339
subst 2323 2324 2317 2326 2340
= 2318 13
spec 1877 5 1878
refl 157
law 2344
subst 2342 156 2205 2343 2345
subst 2320 2222 2317 2341 2346
subst 2319 157 2317 2347 2345
+ 1864 5
+ 5 137
+ 2350 17
= 2351 1
+ 1 156
+ 5 1854
= 2354 8
refl 2353
law 2356
subst 2355 156 2205 2343 2357
+ 2350 1
+ 5 138
= 2359 2360
spec 22 122 2224
spec 2361 5 2362
subst 2352 2353 2317 2358 2363
= 2315 42
refl 2301
law 2366
subst 2365 123 1864 1879 2367
subst 2316 2349 2317 2364 2368
subst 2316 2317 157 2348 2369
subst 2316 157 18 440 2370
mp 2302 2314 2371
mp 124 2300 2372
intro 2373
mp 142 440 2374
intro 2375
gen 2376
mp 160 440 2377
intro 2378
dne 2379
intro 2380
gen 2381
gen 2382
gen 2383
mp 165 2299 2384
intro 2385
* 452 122
+ 2387 1
= 2388 143
imp 2389 89
all 2390
imp 2391 89
* 464 137
+ 2393 1
= 2394 2387
imp 2395 89
all 2396
imp 2397 89
* 5 122
+ 2399 745
+ 2387 2400
= 2401 143
spec 2396 2400 440
* 17 137
+ 2404 64
+ 2393 2405
* 1 122
= 2406 2407
+ 452 5
= 1 452
+ 464 17
= 1 2411
refl 2409
law 2413
subst 2412 2409 137 440 2414
refl 137
law 2416
subst 2410 137 2409 2415 2417
* 2411 5
+ 2404 2419
+ 2393 2420
* 2411 1
= 2421 2422
= 1 1675
refl 123
law 2425
subst 2424 123 17 440 2426
subst 1853 17 123 2427 1860
= 2421 1
* 1 452
* 122 452
+ 2399 2431
+ 2430 2432
+ 64 2433
* 2409 123
* 2411 1675
= 1 2436
= 2436 1
+ 5 452
* 2439 1864
+ 17 464
* 2441 2350
= 2442 1
+ 64 2399
+ 2430 2431
+ 2444 2445
* 5 17
+ 2447 2404
* 5 464
* 137 464
+ 2449 2450
+ 2448 2451
= 2452 1
+ 2399 2445
+ 64 2454
+ 2404 2451
+ 2447 2456
+ 2447 1
= 2457 2458
+ 2449 1
+ 2404 2460
+ 2404 1
+ 2449 2462
= 2461 2463
+ 2431 8
+ 2431 1
+ 5 2466
= 2465 2467
all 2468
spec 34 2399 440
spec 2469 2430 2470
spec 2464 2431 2471
refl 2455
law 2473
subst 2459 2454 2433 2472 2474
+ 2448 1
+ 2447 2462
= 2476 2477
* 17 122
+ 2479 5
+ 2480 1
+ 2479 8
= 2481 2482
all 2483
spec 23 64 440
spec 2484 2399 2485
spec 2478 2445 2486
subst 2453 2455 2434 2475 2487
* 5 1864
* 452 1864
+ 2489 2490
* 17 2350
* 464 2350
+ 2492 2493
= 2494 1
+ 2444 2490
+ 2448 2493
= 2497 2476
= 2493 1
+ 750 2387
+ 774 2393
= 2501 1
+ 2430 2387
+ 2449 2393
= 2504 2460
* 464 1
* 1 464
= 2506 2507
spec 66 452 440
spec 2508 122 2509
refl 2503
law 2511
subst 2505 2387 2431 2510 2512
+ 1 2393
= 2501 2514
spec 2508 1 2509
refl 2500
law 2517
subst 2515 750 2430 2516 2518
subst 2502 2503 2445 2513 2519
* 464 8
+ 774 2506
= 2521 2522
v n7
* 2524 8
* 2524 5
* 2524 1
+ 2526 2527
= 2525 2528
all 2529
spec 74 452 440
spec 2530 1 2531
spec 2523 122 2532
subst 2499 2500 2445 2520 2533
refl 2496
law 2535
subst 2498 2490 2445 2534 2536
+ 1 2493
= 2494 2538
= 2492 1
+ 59 2399
+ 69 2404
+ 1 2404
= 2542 2543
* 1 17
= 70 2545
spec 66 5 440
spec 2546 1 2547
refl 2541
law 2549
subst 2544 59 64 2548 2550
* 122 8
+ 145 408
= 2552 2553
all 2554
spec 74 5 440
spec 2555 1 2556
spec 72 122 2557
subst 2540 2541 2444 2551 2558
refl 2491
law 2560
subst 2539 2489 2444 2559 2561
subst 2495 2496 2446 2537 2562
* 2441 1
+ 70 2506
= 2564 2565
* 156 1
+ 408 59
= 2567 2568
all 2569
spec 80 5 440
spec 2570 452 2571
spec 2566 1864 2572
subst 2443 2491 2446 2563 2573
subst 2443 2446 2434 2488 2574
* 2439 123
* 2441 1675
= 2577 2564
refl 2576
law 2579
subst 2578 123 1864 1879 2580
* 1 1675
= 2436 2582
+ 1 464
= 465 2584
spec 15 452 440
spec 2585 5 2586
refl 2435
law 2588
subst 2583 2409 2439 2587 2589
subst 2438 2576 2440 2581 2590
subst 2438 2440 2434 2575 2591
subst 2437 2435 2434 2592 2589
+ 2430 2399
+ 64 2594
+ 2431 2595
+ 2449 2404
+ 2447 2597
+ 2450 2598
= 2599 1
+ 2431 2594
+ 64 2601
+ 2450 2597
+ 2447 2603
= 2604 2458
= 2603 1
+ 2431 2399
+ 2430 2607
+ 2450 2404
+ 2449 2609
= 2610 2460
+ 2450 1
+ 1 2450
= 2612 2613
spec 15 2431 440
spec 2614 2399 2615
refl 2608
law 2617
subst 2611 2607 2432 2616 2618
+ 2450 2460
+ 2449 2612
= 2620 2621
* 452 2524
+ 2623 8
+ 2623 1
+ 5 2625
= 2624 2626
all 2627
spec 34 2431 440
spec 2628 2430 2629
spec 2622 2399 2630
subst 2606 2608 2433 2619 2631
refl 2602
law 2633
subst 2605 2601 2433 2632 2634
+ 2450 2458
+ 2447 2612
= 2636 2637
spec 2628 64 2629
spec 2638 2594 2639
subst 2600 2602 2434 2635 2640
* 2409 1
+ 2399 2642
+ 2431 2643
+ 2450 2420
= 2645 2612
= 2420 1
+ 64 2430
+ 2399 2648
+ 2447 2449
+ 2404 2650
= 2651 1
+ 2399 2430
+ 64 2653
+ 2404 2449
+ 2447 2655
= 2656 2458
= 2462 2543
spec 15 2399 440
spec 2658 2430 2659
refl 2654
law 2661
subst 2657 2653 2594 2660 2662
+ 2404 2458
= 2664 2477
spec 2469 64 2470
spec 2665 2430 2666
subst 2652 2654 2595 2663 2667
= 2420 2462
= 2419 1
* 2439 1
* 2441 5
= 2672 1
+ 59 750
+ 69 774
= 2675 1
+ 64 750
+ 2447 774
= 2678 2458
refl 2677
law 2680
subst 2679 750 2430 2516 2681
+ 1 774
= 2675 2683
refl 2674
law 2685
subst 2684 59 64 2548 2686
subst 2676 2677 2648 2682 2687
spec 2566 1 2572
subst 2673 2674 2648 2688 2689
= 2419 64
refl 2642
law 2692
subst 2691 2409 2439 2587 2693
subst 2670 2671 2648 2690 2694
refl 2643
law 2696
subst 2669 2642 2648 2695 2697
subst 2647 2649 2595 2668 2698
refl 2644
law 2700
subst 2646 2643 2595 2699 2701
+ 1 2420
= 2421 2703
+ 2387 2643
refl 2705
law 2706
subst 2704 2387 2431 2510 2707
subst 2429 2644 2596 2702 2708
subst 2429 2596 2434 2641 2709
subst 2429 2434 2435 2593 2710
subst 2423 123 17 2428 2711
subst 2408 2409 137 2418 2712
mp 2402 2403 2713
intro 2714
mp 2398 440 2715
intro 2716
gen 2717
mp 126 440 2718
intro 2719
dne 2720
mp 2392 440 2721
intro 2722
gen 2723
mp 141 440 2724
intro 2725
dne 2726
intro 2727
intro 2728
gen 2729
gen 2730
gen 2731
gen 2732
mp 155 2386 2733
intro 2734
+ 137 8
= 2736 17
spec 1380 8 440
+ 452 18
= 2739 1
= 2739 13
= 1 137
= 1 2306
refl 1675
law 2744
subst 2743 1675 122 440 2745
refl 122
law 2747
subst 2742 122 1675 2746 2748
+ 1 2350
+ 2306 5
= 1 2751
= 2751 1
+ 17 452
+ 2754 5
= 2755 1
+ 5 1876
spec 32 137 2325
+ 17 2409
= 2759 25
+ 1 452
= 453 2761
spec 15 137 440
spec 2762 1 2763
refl 2360
law 2765
subst 2760 138 1876 2764 2766
+ 2754 1
+ 17 453
= 2768 2769
spec 2336 137 2337
spec 2770 1 2771
subst 2756 2360 2757 2767 2772
subst 2756 2757 2750 2758 2773
= 2751 13
spec 2762 5 2763
refl 1676
law 2777
subst 2775 1675 2350 2776 2778
subst 2753 2359 2750 2774 2779
subst 2752 1676 2750 2780 2778
+ 137 13
+ 5 17
+ 452 2783
= 2784 1
+ 1 1675
+ 5 2306
= 2787 8
refl 2786
law 2789
subst 2788 1675 2350 2776 2790
+ 464 8
+ 5 465
= 2792 2793
all 2794
spec 34 137 440
spec 2795 1 2796
spec 1888 5 2797
subst 2785 2786 2750 2791 2798
= 2739 453
refl 2736
law 2801
subst 2800 8 13 2142 2802
subst 2740 2782 2750 2799 2803
subst 2740 2750 1676 2781 2804
subst 2741 1675 122 2749 2805
subst 2740 123 17 2428 2806
mp 2737 2738 2807
intro 2808
mp 1382 440 2809
intro 2810
gen 2811
mp 126 440 2812
intro 2813
dne 2814
mp 447 440 2815
intro 2816
gen 2817
mp 126 440 2818
intro 2819
dne 2820
intro 2821
intro 2822
gen 2823
gen 2824
gen 2825
mp 136 2735 2826
intro 2827
= 1735 1
spec 116 0 440
= 1737 1
subst 2831 5 1 440 1741
mp 2829 2830 2832
intro 2833
intro 2834
gen 2835
gen 2836
mp 121 2828 2837
intro 2838
= 1706 191
spec 110 51 440
= 1 6
subst 2842 191 292 1809 2088
subst 1796 292 191 2843 1792
mp 2840 2841 2844
intro 2845
gen 2846
mp 113 2839 2847
intro 2848
spec 105 1 440
spec 3 1 440
mp 3 2850 2851
intro 2852
gen 2853
mp 108 2849 2854
intro 2855
= 1797 1
spec 100 0 440
mp 2857 2858 1801
intro 2859
gen 2860
mp 103 2856 2861
intro 2862
spec 95 1 440
spec 56 1 440
mp 56 2864 2865
intro 2866
gen 2867
mp 98 2863 2868
intro 2869
spec 90 51 440
spec 53 1 440
mp 53 2871 2872
intro 2873
gen 2874
mp 93 2870 2875
intro 2876
* 69 191
* 5 191
* 17 2879
= 2878 2880
imp 84 2881
all 2882
* 59 0
* 5 1454
= 2884 2885
ind 84
* 69 0
= 2888 1
* 5 0
= 1288 70
= 1 2890
mul0 1
law 2893
refl 1454
law 2895
subst 2892 1454 0 2894 2896
refl 2890
law 2898
subst 2891 0 1454 2897 2899
= 1 1288
mul0 5
law 2902
subst 2901 2890 0 2903 2899
subst 909 2890 2885 2900 2904
mul0 59
law 2906
subst 2889 0 2885 2905 2907
mp 2886 2887 2908
* 122 17
* 2910 6
= 2911 1
+ 82 69
* 2910 5
+ 2914 2910
= 2915 1
+ 83 69
* 122 69
+ 2918 2910
= 2919 1
+ 59 5
* 17 2921
+ 69 17
* 122 2923
= 2924 408
* 17 6
= 1 2926
mulS 5 1
law 2928
refl 2879
law 2930
subst 2927 2879 2921 2929 2931
refl 2922
law 2933
subst 2925 2921 2879 2932 2934
= 1 2924
+ 69 1
* 122 2937
+ 2918 408
= 2938 2939
* 137 8
+ 760 745
= 2941 2942
all 2943
spec 74 17 440
spec 2944 59 2945
spec 2940 5 2946
subst 2936 2922 2917 2947 2934
subst 2920 2922 2880 2935 2948
+ 1 2910
= 2915 2950
refl 2913
law 2952
subst 2951 82 83 440 2953
subst 2916 2917 2880 2949 2954
mulS 69 1
law 2956
subst 2912 2913 2880 2955 2957
intro 2958
gen 2959
mp 2883 2909 2960
gen 2961
gen 2962
mp 87 2877 2963
intro 2964
+ 122 17
* 2966 5
= 2967 1
* 1 18
* 5 2966
= 2970 1
+ 2545 64
+ 2399 2447
= 2973 1
+ 70 64
+ 145 2447
= 2976 1246
spec 66 1 440
spec 65 5 2978
refl 2975
law 2980
subst 2977 64 59 2979 2981
+ 1 2447
= 2973 2983
spec 65 17 2978
refl 2972
law 2986
subst 2984 2545 70 2985 2987
subst 2974 2975 77 2982 2988
* 5 123
+ 2399 59
= 2990 2991
spec 74 1 440
spec 73 17 2993
spec 2992 5 2994
subst 2971 2972 77 2989 2995
* 2966 1
* 1 2966
= 2997 2998
spec 66 18 440
spec 2999 1 3000
subst 2968 2969 77 2996 3001
gen 3002
gen 3003
gen 3004
mp 81 2965 3005
intro 3006
* 17 2112
* 17 191
+ 69 3009
= 3008 3010
imp 72 3011
all 3012
* 5 1797
+ 59 2890
= 3014 3015
ind 72
* 17 1735
= 3018 1
= 69 1
+ 59 0
+ 69 0
= 3022 2937
refl 3021
law 3024
subst 3023 0 2890 2904 3025
= 1 3022
add0 59
law 3028
subst 3027 3021 59 3029 3025
subst 3020 3021 3015 3026 3030
= 3018 70
refl 3014
law 3033
subst 3032 1797 1 1801 3034
subst 3019 59 3015 3031 3035
mp 3016 3017 3036
* 122 2126
= 3038 1
* 17 9
s 18
* 122 3041
= 3042 1
+ 68 17
* 122 18
+ 3045 122
= 3046 1
+ 71 17
+ 2910 145
+ 3049 122
= 3050 1
+ 70 17
+ 69 3052
+ 145 122
+ 2910 3054
+ 2910 1
= 3055 3056
* 122 6
= 1 3058
mulS 17 1
law 3060
refl 3009
law 3062
subst 3059 3009 3052 3061 3063
refl 3053
law 3065
subst 3057 3052 3009 3064 3066
+ 3049 1
+ 2910 1246
= 3068 3069
* 137 122
+ 3071 5
+ 3072 1
+ 3071 8
= 3073 3074
all 3075
spec 23 69 440
spec 3076 70 3077
spec 3070 17 3078
subst 3051 3053 3010 3067 3079
= 3046 1864
refl 3044
law 3082
subst 3081 68 71 440 3083
subst 3047 3048 3010 3080 3084
mulS 17 8
law 3086
subst 3043 3044 3010 3085 3087
= 3038 408
addS 5 1
law 3090
refl 3008
law 3092
subst 3089 2112 9 3091 3093
subst 3039 3040 3010 3088 3094
intro 3095
gen 3096
mp 3013 3037 3097
gen 3098
gen 3099
mp 75 3007 3100
intro 3101
* 191 5
= 2879 3103
imp 65 3104
all 3105
= 1454 48
ind 65
= 2890 1
subst 1231 48 0 1229 1233
subst 3109 0 48 3110 2894
mp 3107 3108 3111
= 2926 1
= 2923 1
+ 64 5
* 6 17
= 1 3116
spec 62 1 440
spec 61 5 3118
refl 3103
law 3120
subst 3117 3103 3115 3119 3121
= 2923 42
refl 2921
law 3124
subst 3123 59 64 440 3125
subst 3114 3115 3103 3122 3126
subst 3113 2921 3103 3127 2929
intro 3128
gen 3129
mp 3106 3112 3130
gen 3131
mp 67 3102 3132
intro 3133
* 6 191
+ 2879 191
= 3135 3136
imp 61 3137
all 3138
* 191 0
+ 1454 0
= 3140 3141
ind 61
* 6 0
= 3144 1
+ 2890 0
= 1 3146
add0 1454
law 3148
refl 3141
law 3150
subst 3147 3141 1454 3149 3151
subst 909 1454 3141 3152 2897
mul0 191
law 3154
subst 3145 0 3141 3153 3155
mp 3142 3143 3156
* 166 6
= 3158 1
+ 58 6
* 166 5
+ 3161 166
= 3162 1
+ 60 6
+ 69 5
+ 3165 166
= 3166 1
+ 60 5
s 3168
+ 3165 17
s 3170
= 3171 1
+ 2921 1
s 3173
+ 2923 5
s 3175
= 3176 1
+ 2921 191
+ 2923 6
= 3179 2114
refl 3178
law 3181
subst 3180 2921 2879 2932 3182
= 1 3179
addS 2921 1
law 3185
subst 3184 3178 3174 3186 3182
subst 3177 3178 3136 3183 3187
= 3171 191
+ 3165 1
+ 2937 5
= 3190 3191
+ 2910 5
+ 3193 1
+ 3056 5
= 3194 3195
all 3196
spec 29 59 440
spec 3197 1 3198
spec 3192 5 3199
refl 3169
law 3201
subst 3189 3168 3173 3200 3202
subst 3172 3174 3136 3188 3203
addS 60 5
law 3205
subst 3167 3169 3136 3204 3206
= 3162 2118
refl 3160
law 3209
subst 3208 58 60 440 3210
subst 3163 3164 3136 3207 3211
mulS 6 1
law 3213
subst 3159 3160 3136 3212 3214
intro 3215
gen 3216
mp 3139 3157 3217
gen 3218
mp 63 3134 3219
intro 3220
* 51 191
= 3222 191
imp 56 3223
all 3224
* 51 0
= 3226 0
ind 56
mul0 51
law 3229
mp 3227 3228 3230
* 51 6
= 3232 1
+ 55 51
* 51 5
+ 3235 51
= 3236 1
+ 55 0
s 3238
+ 3235 0
s 3240
= 3241 1
s 55
s 3235
= 3244 191
refl 3243
law 3246
subst 3245 55 1 440 3247
= 3241 191
add0 55
law 3250
refl 3239
law 3252
subst 3249 3238 55 3251 3253
subst 3242 3243 191 3248 3254
addS 55 0
law 3256
subst 3237 3239 191 3255 3257
mulS 51 1
law 3259
subst 3233 3234 191 3258 3260
intro 3261
gen 3262
mp 3225 3231 3263
mp 57 3221 3264
intro 3265
= 1339 1
+ 1454 1
+ 2890 5
= 3269 1
= 3269 13
refl 3268
law 3272
subst 3271 1454 0 2894 3273
subst 3270 2 1 2851 3274
mulS 1 0
law 3276
subst 3267 3268 1 3275 3277
gen 3278
mp 54 3266 3279
intro 3280
* 0 191
= 3282 0
imp 49 3283
all 3284
* 0 0
= 3286 0
ind 49
mul0 0
law 3289
mp 3287 3288 3290
* 0 6
= 3292 1
+ 48 0
+ 1230 0
= 3295 1
add0 48
law 3297
subst 3296 48 0 440 3298
mulS 0 1
law 3300
subst 3293 3294 0 3299 3301
intro 3302
gen 3303
mp 3285 3291 3304
mp 50 3281 3305
intro 3306
= 123 25
= 122 17
imp 3308 3309
= 138 8
= 137 5
imp 3311 3312
all 3313
spec 40 17 440
spec 3314 5 3315
spec 3310 1 3316
= 156 1
= 2205 1
spec 14 5 1791
subst 3319 13 8 3320 440
subst 3318 42 8 3321 2248
mp 36 3317 3322
intro 3323
gen 3324
gen 3325
gen 3326
mp 47 3307 3327
intro 3328
+ 17 191
= 3330 2112
imp 3331 37
imp 38 3332
all 3333
= 1735 1797
imp 3335 114
ind 38
subst 2831 1797 1 1801 440
subst 1064 1735 1 3338 2133
intro 3339
mp 3336 3337 3340
= 2200 9
inj 25 8
law 3343
+ 122 6
= 3345 1
subst 3346 2112 9 3091 440
= 1 3345
addS 17 1
law 3349
refl 3330
law 3351
subst 3348 3330 2200 3350 3352
subst 2203 3330 9 3347 3353
mp 3342 3344 3354
mp 36 440 3355
intro 3356
intro 3357
gen 3358
mp 3334 3341 3359
gen 3360
gen 3361
mp 41 3329 3362
intro 3363
+ 122 18
= 3365 1
+ 2966 5
= 3367 1
+ 2783 1
+ 17 122
+ 3370 1
+ 17 123
= 3371 3372
spec 2336 17 2337
spec 3373 1 3374
= 3367 13
spec 2216 5 2217
refl 19
law 3378
subst 3376 18 2783 3377 3379
subst 3368 3369 31 3375 3380
= 1 3367
+ 2966 1
+ 122 25
= 3383 3384
= 1676 2736
all 3386
spec 23 17 440
spec 3387 5 3388
spec 3385 1 3389
subst 3382 19 20 3390 3379
subst 3366 19 31 3381 3391
gen 3392
gen 3393
gen 3394
mp 35 3364 3395
intro 3396
+ 17 13
+ 156 17
= 1 3399
spec 3387 1 3388
spec 2335 5 3401
refl 26
law 3403
subst 3400 26 3398 3402 3404
= 3365 123
refl 20
law 3407
subst 3406 8 13 2142 3408
subst 3366 3398 26 3405 3409
subst 3368 20 26 3410 3390
gen 3411
gen 3412
gen 3413
mp 30 3397 3414
intro 3415
+ 18 191
+ 17 2112
= 3417 3418
imp 21 3419
all 3420
+ 8 0
+ 5 1797
= 3422 3423
ind 21
+ 18 0
= 3426 1
= 18 25
= 1 1735
refl 1797
law 3430
subst 3429 1797 1 1801 3431
refl 8
law 3433
subst 3428 1 1797 3432 3434
add0 8
law 3436
subst 3427 8 3423 3435 3437
mp 3424 3425 3438
+ 2966 6
= 3440 1
s 19
s 3367
= 3443 1
s 20
s 3365
= 3446 1
+ 17 9
+ 122 3041
= 3449 123
= 1 2126
subst 3451 2112 9 3091 2173
refl 3448
law 3453
subst 3450 9 2112 3452 3454
= 1 3449
addS 17 8
law 3457
subst 3456 3448 3445 3458 3454
subst 3447 3448 3418 3455 3459
= 3443 191
refl 3442
law 3462
subst 3461 19 20 440 3463
subst 3444 3445 3418 3460 3464
addS 18 1
law 3466
subst 3441 3442 3418 3465 3467
intro 3468
gen 3469
mp 3421 3439 3470
gen 3471
gen 3472
mp 24 3416 3473
intro 3474
+ 191 5
= 2112 3476
imp 14 3477
all 3478
= 1797 2
ind 14
+ 0 5
= 1 3482
refl 2
law 3484
subst 3483 2 1 2851 3485
subst 2829 1 2 3486 1801
mp 3480 3481 3487
= 3041 1
s 13
+ 6 17
= 1 3491
spec 11 1 440
spec 10 5 3493
refl 3476
law 3495
subst 3492 3476 3490 3494 3496
= 3041 191
refl 9
law 3499
subst 3498 8 13 440 3500
subst 3489 3490 3476 3497 3501
subst 2127 9 3476 3502 3091
intro 3503
gen 3504
mp 3479 3488 3505
gen 3506
mp 16 3475 3507
intro 3508
+ 6 191
s 2112
= 3510 3511
imp 10 3512
all 3513
+ 191 0
= 3515 1798
ind 10
+ 6 0
= 3518 1
subst 2065 1 1797 3432 2088
add0 191
law 3521
subst 3519 191 1798 3520 3522
mp 3516 3517 3523
+ 166 6
= 3525 1
s 7
s 2128
= 3528 1
s 9
s 3041
= 3531 191
refl 3530
law 3533
subst 3532 9 2112 3452 3534
= 3528 191
refl 3527
law 3537
subst 3536 7 9 440 3538
subst 3529 3530 3511 3535 3539
addS 6 1
law 3541
subst 3526 3527 3511 3540 3542
intro 3543
gen 3544
mp 3514 3524 3545
gen 3546
mp 12 3509 3547
intro 3548
+ 0 191
= 3550 191
imp 3 3551
all 3552
+ 0 0
= 3554 0
ind 3
add0 0
law 3557
mp 3555 3556 3558
+ 0 6
= 3560 1
s 2
s 3482
= 3563 191
refl 3562
law 3565
subst 3564 2 1 440 3566
addS 0 1
law 3568
subst 3561 3562 191 3567 3569
intro 3570
gen 3571
mp 3553 3559 3572
mp 4 3549 3573"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 15
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 15 result2
    (link Peanis.Theory.pa target part2.rest 1 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((n1 = (Nat.succ 0)) → False) → (∀ n2 : Nat, (((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False)))) → (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))) → (((∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False)))) → (((n1 = (Nat.succ 0)) → False) → (∀ n2 : Nat, (((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n1 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n0 + n3) = n2) → False)) → False))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n1 = (Nat.succ 0)) → False) → (∀ n2 : Nat, ((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n1 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))))))) → (∃ n3 : Nat, ((n0 + n3) = n2))))) → (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n0 + n3) = n2)))))) ∧ ((∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n0 + n3) = n2))))) → (((n1 = (Nat.succ 0)) → False) → (∀ n2 : Nat, ((((n1 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n1 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → False)))))))) → (∃ n3 : Nat, ((n0 + n3) = n2))))))))) :=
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
