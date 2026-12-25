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
  peanis_table% "v n1
z
s 1
= 0 2
v n0
= 4 2
imp 3 5
bot
imp 3 7
s 2
+ 9 4
= 10 0
imp 11 7
all 12
imp 13 7
* 0 4
v n2
= 15 16
imp 17 7
all 18
imp 19 7
s 0
+ 21 4
= 22 16
imp 23 7
all 24
imp 25 7
v n3
= 15 27
imp 28 7
all 29
imp 30 7
imp 31 7
imp 26 32
imp 14 33
all 34
imp 35 7
imp 20 36
imp 37 7
imp 38 7
imp 14 39
imp 40 7
imp 8 41
imp 42 7
imp 6 43
imp 44 7
= 4 9
imp 45 46
all 47
* 9 4
= 49 0
imp 50 7
all 51
imp 52 7
imp 48 53
imp 53 48
imp 55 7
imp 54 56
imp 57 7
all 58"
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
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
* 126 17
+ 132 1
* 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
+ 111 5
+ 145 1
= 146 18
imp 147 83
all 148
imp 149 83
imp 150 116
all 151
all 152
all 153
s 17
+ 155 1
= 156 6
imp 157 83
all 158
imp 159 83
imp 107 160
all 161
all 162
= 7 5
imp 164 83
all 165
imp 166 83
imp 167 83
all 168
= 1 0
imp 170 83
s 1
= 5 172
imp 173 83
all 174
imp 175 83
imp 171 176
all 177
imp 107 83
= 8 17
imp 180 83
all 181
imp 182 83
imp 179 183
all 184
all 185
imp 103 83
= 156 5
imp 188 83
all 189
imp 190 83
imp 187 191
imp 107 192
all 193
all 194
imp 183 103
imp 107 196
all 197
all 198
imp 160 107
all 200
all 201
= 7 17
imp 203 83
all 204
imp 205 83
imp 179 206
all 207
all 208
imp 191 83
imp 210 183
all 211
all 212
s 51
+ 214 1
= 215 5
imp 216 83
all 217
imp 218 83
= 59 17
imp 220 83
all 221
imp 222 83
= 59 111
imp 224 83
all 225
imp 226 83
imp 227 83
imp 206 228
imp 219 229
all 230
imp 231 83
imp 223 232
imp 233 83
imp 234 83
imp 219 235
imp 236 83
imp 237 83
all 238
imp 239 83
imp 240 83
all 231
imp 241 242
all 243
= 59 126
imp 245 83
all 246
imp 247 83
imp 248 83
imp 206 249
imp 219 250
all 251
imp 252 83
imp 227 253
imp 254 83
imp 255 83
imp 219 256
imp 257 83
imp 258 83
all 259
imp 260 83
imp 223 261
imp 219 262
all 263
all 264
= 5 51
= 1 51
imp 266 267
imp 266 83
imp 269 237
imp 270 83
imp 268 271
imp 272 83
imp 273 83
all 274
imp 275 83
all 276
imp 273 223
all 278
all 279
= 215 17
imp 281 83
all 282
imp 283 83
= 70 111
imp 285 83
all 286
imp 287 83
= 7 111
imp 289 83
all 290
imp 291 83
imp 292 249
imp 219 293
all 294
imp 295 83
imp 288 296
imp 297 83
imp 298 83
imp 284 299
imp 300 83
imp 258 103
imp 301 302
all 303
all 304
all 305
+ 51 1
= 307 5
imp 308 83
all 309
imp 310 83
= 25 69
imp 312 83
all 313
imp 314 83
imp 311 315
all 316
all 317
= 70 5
imp 319 83
all 320
imp 321 83
imp 171 107
imp 322 323
all 324
all 325
= 48 5
imp 327 83
all 328
imp 329 83
imp 330 170
all 331
imp 223 103
imp 322 333
all 334
all 335
= 59 51
imp 337 83
all 338
imp 339 83
imp 340 267
all 341
* 214 1
= 343 5
imp 344 83
all 345
imp 346 83
= 215 214
imp 348 83
all 349
imp 350 83
= 7 214
imp 352 83
all 353
imp 354 83
imp 223 83
imp 355 356
imp 219 357
all 358
imp 359 83
imp 347 360
imp 361 83
imp 362 83
imp 351 363
imp 364 83
imp 347 365
all 366
= 1 214
imp 273 368
all 369
imp 347 370
imp 370 347
hyp
spec 276 1 373
= 343 17
imp 375 83
all 376
imp 377 83
= 17 51
imp 379 267
imp 379 83
imp 381 258
imp 382 83
imp 380 383
imp 384 83
imp 385 368
spec 386 1 373
mp 273 387 373
imp 385 227
spec 279 5 373
spec 389 1 390
mp 273 391 373
subst 227 1 214 388 392
mp 378 373 393
intro 394
gen 395
mp 275 374 396
intro 397
dne 398
intro 399
mp 372 373 400
imp 355 228
imp 219 402
all 403
imp 404 83
imp 378 405
imp 406 83
imp 407 83
imp 351 408
imp 409 83
= 70 126
imp 411 83
all 412
imp 413 83
v n5
= 59 415
imp 416 83
all 417
imp 418 83
imp 419 83
imp 292 420
imp 219 421
all 422
imp 423 83
imp 414 424
imp 425 83
imp 426 83
imp 284 427
imp 428 83
imp 206 420
imp 219 430
all 431
imp 432 83
imp 248 433
imp 434 83
imp 435 83
imp 219 436
imp 437 83
imp 438 103
imp 429 439
all 440
spec 305 5 373
spec 441 1 442
spec 303 214 443
mp 270 373 373
intro 445
intro 446
mp 272 373 447
intro 448
dne 449
= 214 51
= 215 51
imp 452 83
all 453
imp 454 83
spec 168 51 373
spec 96 214 373
subst 219 214 51 373 457
mp 455 456 458
intro 459
= 343 51
imp 461 83
all 462
imp 463 83
spec 341 214 373
subst 347 5 51 373 373
mp 464 465 466
mp 451 460 467
intro 468
mp 269 450 469
mp 237 444 470
spec 366 5 373
mp 378 472 373
mp 410 471 473
intro 474
gen 475
intro 476
mp 371 401 477
intro 478
gen 479
intro 480
mp 351 373 457
mp 347 373 373
spec 168 1 373
= 156 214
imp 485 83
all 486
imp 487 83
imp 219 191
imp 488 489
s 111
+ 491 1
= 492 17
imp 493 83
all 494
imp 495 83
= 492 5
imp 497 83
all 498
imp 499 83
imp 107 500
imp 496 501
all 502
spec 124 172 373
spec 503 214 504
spec 490 1 505
mp 355 506 373
mp 219 507 373
mp 167 484 508
intro 509
intro 510
intro 511
gen 512
mp 359 483 513
intro 514
mp 362 482 515
intro 516
intro 517
gen 518
mp 367 481 519
intro 520
spec 335 1 373
spec 334 51 522
mp 340 523 373
spec 91 1 373
mp 91 524 525
intro 526
gen 527
mp 342 521 528
intro 529
= 5 0
imp 531 83
= 8 111
imp 533 83
all 534
imp 535 83
= 17 1
imp 536 537
imp 120 538
spec 198 5 373
spec 539 1 540
* 111 1
= 542 5
imp 543 83
all 544
imp 545 83
imp 171 120
imp 546 547
spec 325 5 373
spec 548 1 549
mp 322 550 373
mp 171 551 373
mp 107 541 552
spec 325 1 373
spec 324 5 554
mp 223 555 373
mp 532 556 373
mp 183 553 557
mp 103 373 558
intro 559
= 1 5
= 1 17
refl 5
law 563
subst 562 5 0 373 564
subst 103 0 5 565 373
intro 566
= 48 17
imp 568 83
all 569
imp 570 83
spec 331 5 373
subst 227 1 0 373 373
mp 571 572 573
mp 531 567 574
refl 1
law 576
subst 561 1 5 575 577
mp 103 373 578
intro 579
mp 171 560 580
intro 581
dne 582
mp 103 373 583
intro 584
subst 561 1 0 373 577
subst 537 0 1 586 373
intro 587
spec 331 1 373
subst 223 5 0 373 373
mp 330 589 590
mp 170 588 591
mp 103 373 592
intro 593
mp 532 585 594
intro 595
dne 596
intro 597
intro 598
gen 599
gen 600
mp 336 530 601
intro 602
spec 49 1 373
* 0 5
= 1 605
refl 48
law 607
subst 606 48 5 373 608
subst 537 48 0 604 609
mp 531 373 610
intro 611
gen 612
mp 329 373 613
intro 614
dne 615
intro 616
gen 617
mp 332 603 618
intro 619
+ 134 1
= 621 17
imp 622 83
all 623
imp 624 83
= 112 134
imp 626 83
all 627
imp 628 83
= 127 132
imp 630 83
all 631
imp 632 83
= 133 5
imp 634 83
all 635
imp 636 83
= 127 5
imp 638 83
all 639
imp 640 83
imp 637 641
imp 633 642
+ 415 1
= 644 17
imp 645 83
all 646
imp 647 83
= 644 5
imp 649 83
all 650
imp 651 83
imp 107 652
imp 648 653
all 654
spec 124 17 373
spec 655 70 656
spec 643 5 657
* 126 5
= 127 659
imp 660 83
all 661
imp 662 83
imp 311 663
spec 317 17 373
spec 664 1 665
= 0 1
imp 667 83
imp 668 311
imp 101 669
spec 194 0 373
spec 670 1 671
spec 101 1 373
mp 101 672 673
refl 0
law 675
subst 170 0 1 373 676
mp 170 373 677
intro 678
mp 668 674 679
mp 311 666 680
mp 629 658 681
= 134 1
imp 683 637
spec 109 70 373
spec 684 5 685
mp 319 686 373
mp 625 682 687
intro 688
* 17 0
mul0 17
law 691
= 134 542
refl 70
law 694
subst 693 1 0 373 695
subst 683 690 0 692 696
= 1 134
subst 698 70 5 373 695
subst 537 70 0 697 699
mp 531 373 700
intro 701
mp 171 689 702
mp 116 373 703
intro 704
gen 705
mp 321 373 706
intro 707
dne 708
intro 709
intro 710
gen 711
gen 712
mp 326 620 713
intro 714
* 17 51
+ 716 1
= 717 69
imp 718 83
all 719
imp 720 83
= 25 716
imp 722 83
all 723
imp 724 83
* 111 51
= 112 726
imp 727 83
all 728
imp 729 83
+ 726 1
= 731 5
imp 732 83
all 733
imp 734 83
imp 735 120
imp 730 736
= 127 17
imp 738 83
all 739
imp 740 83
imp 107 641
imp 741 742
all 743
* 5 51
spec 124 5 373
spec 744 745 746
spec 737 59 747
= 5 745
imp 537 120
spec 109 5 373
spec 750 745 751
= 1 716
spec 53 5 373
refl 745
law 755
subst 753 745 5 754 756
mp 749 752 757
mp 725 748 758
= 25 17
imp 760 83
all 761
imp 762 83
= 112 111
imp 764 83
all 765
imp 766 83
= 731 134
imp 768 83
all 769
imp 770 83
imp 311 771
imp 767 772
= 127 126
imp 774 83
all 775
imp 776 83
= 133 659
imp 778 83
all 779
imp 780 83
imp 107 781
imp 777 782
all 783
= 644 111
imp 785 83
all 786
imp 787 83
* 415 17
+ 789 1
= 790 134
imp 791 83
all 792
imp 793 83
imp 107 794
imp 788 795
all 796
all 797
spec 143 5 373
spec 798 5 799
spec 784 51 800
spec 773 1 801
spec 96 5 373
mp 763 802 803
mp 311 804 373
mp 721 759 805
intro 806
gen 807
gen 808
mp 318 715 809
intro 810
imp 206 83
spec 212 1 373
spec 211 5 813
mp 812 814 373
mp 107 541 815
imp 500 83
imp 817 536
spec 212 5 373
spec 818 1 819
mp 210 820 373
mp 183 816 821
mp 103 373 822
intro 823
mp 298 373 373
intro 825
intro 826
mp 300 373 827
intro 828
dne 829
mp 295 373 373
intro 831
intro 832
mp 297 830 833
intro 834
dne 835
spec 294 1 836
mp 219 373 373
intro 838
intro 839
mp 257 373 840
intro 841
dne 842
mp 219 837 843
mp 206 844 373
mp 255 373 373
intro 846
intro 847
mp 257 373 848
intro 849
dne 850
mp 227 373 373
intro 852
intro 853
mp 254 851 854
intro 855
dne 856
mp 227 845 857
intro 858
dne 859
mp 103 373 860
intro 861
mp 812 824 862
intro 863
dne 864
mp 103 373 865
intro 866
mp 252 373 373
intro 868
intro 869
mp 254 851 870
intro 871
dne 872
spec 251 5 873
mp 284 373 373
intro 875
intro 876
mp 300 373 877
intro 878
dne 879
mp 284 874 880
mp 191 881 373
mp 288 373 373
intro 883
intro 884
mp 297 830 885
intro 886
dne 887
mp 288 882 888
intro 889
dne 890
mp 103 373 891
intro 892
mp 210 867 893
intro 894
dne 895
intro 896
intro 897
gen 898
gen 899
gen 900
mp 306 811 901
intro 902
mp 269 450 373
mp 234 373 373
intro 905
intro 906
mp 236 904 907
intro 908
dne 909
mp 223 373 373
intro 911
intro 912
mp 233 910 913
intro 914
dne 915
mp 223 373 916
intro 917
mp 268 373 373
intro 919
intro 920
mp 272 373 921
intro 922
dne 923
mp 266 924 373
subst 561 1 51 925 577
spec 91 5 373
subst 227 51 1 926 927
mp 223 373 928
intro 929
mp 269 918 930
intro 931
dne 932
intro 933
gen 934
gen 935
mp 280 903 936
intro 937
imp 267 83
spec 264 1 373
spec 263 1 940
= 51 1
imp 942 83
imp 943 219
imp 311 944
spec 194 51 373
spec 945 1 946
mp 311 947 680
refl 51
law 949
subst 267 51 1 373 950
mp 267 373 951
intro 952
mp 943 948 953
mp 219 941 954
spec 86 1 373
mp 86 955 956
imp 385 83
all 958
imp 959 83
spec 958 1 373
mp 266 373 373
intro 962
dne 963
intro 964
mp 268 373 965
intro 373
mp 270 966 967
intro 968
mp 273 961 969
intro 970
mp 960 373 971
intro 972
gen 973
mp 239 957 974
intro 975
dne 976
mp 276 373 977
intro 978
spec 263 214 940
mp 351 980 457
* 214 0
= 982 0
= 343 0
imp 984 83
spec 985 0 373
= 982 1
+ 51 51
* 988 0
mul0 988
law 990
* 1 0
= 982 992
= 1 988
= 988 1
+ 51 0
s 996
= 997 172
add0 51
law 999
refl 997
law 1001
subst 998 996 51 1000 1002
addS 51 0
law 1004
subst 995 997 214 1003 1005
refl 988
law 1007
subst 994 988 214 1006 1008
refl 982
law 1010
subst 993 214 988 1009 1011
subst 987 989 0 991 1012
mp 983 986 1013
intro 1014
subst 347 0 1 586 1015
mp 347 981 1016
mp 239 1017 974
intro 1018
dne 1019
mp 276 373 1020
intro 1021
mp 171 979 1022
intro 1023
dne 1024
mp 276 373 1025
intro 1026
= 51 51
imp 267 1028
= 7 51
imp 1030 83
all 1031
imp 1032 83
imp 1033 356
imp 219 1034
all 1035
imp 1036 83
imp 91 1037
imp 1038 83
imp 1039 83
imp 455 1040
imp 1041 83
imp 939 1042
imp 1043 83
imp 1029 1044
imp 1045 83
spec 274 51 373
intro 950
mp 1029 373 1048
mp 267 373 373
intro 1050
dne 1051
intro 1052
mp 1043 1049 1053
intro 1054
mp 1046 1047 1055
intro 1056
mp 276 373 1057
intro 1058
mp 939 1027 1059
intro 1060
dne 1061
gen 1062
mp 277 938 1063
intro 1064
= 7 6
imp 1066 83
all 1067
imp 1068 83
= 7 155
imp 1070 83
all 1071
imp 1072 83
imp 1073 228
imp 219 1074
imp 261 83
spec 243 5 373
mp 1076 1077 373
spec 252 172 1078
spec 1075 1 1079
mp 219 1080 373
spec 96 172 373
mp 1069 1081 1082
mp 223 1083 373
intro 1084
dne 1085
intro 1086
intro 1087
gen 1088
gen 1089
mp 265 1065 1090
intro 1091
all 1075
imp 231 1093
all 1094
= 7 0
imp 1096 83
all 1097
imp 1098 83
imp 1099 356
imp 219 1100
all 1101
ind 231
= 156 0
imp 1104 83
all 1105
imp 1106 83
imp 101 191
imp 1107 1108
spec 503 0 504
spec 1109 1 1110
mp 1099 1111 373
mp 101 1112 673
mp 167 484 1113
intro 1114
intro 1115
intro 1116
gen 1117
mp 1102 1103 1118
imp 438 83
all 1120
imp 1121 83
spec 1120 5 373
spec 198 1 373
spec 197 5 1124
spec 201 1 373
spec 200 5 1126
mp 1073 1127 373
mp 183 1125 1128
mp 107 1129 815
subst 219 1 5 1130 373
mp 284 373 1131
subst 248 1 5 1130 373
mp 288 373 1133
mp 295 1134 373
intro 1135
mp 298 1132 1136
intro 1137
mp 301 1123 1138
intro 1139
mp 1122 373 1140
mp 83 373 1141
intro 1142
spec 294 1 373
mp 219 1144 373
mp 206 1145 373
mp 227 1146 373
mp 83 373 1147
intro 1148
mp 812 1143 1149
intro 1150
dne 1151
intro 1152
intro 1153
intro 1154
gen 1155
intro 1156
gen 1157
mp 1095 1119 1158
intro 1159
gen 1160
mp 244 1092 1161
intro 1162
imp 183 83
spec 208 1 373
spec 207 5 1165
mp 1164 1166 373
mp 191 373 1167
intro 1168
dne 1169
intro 1170
gen 1171
gen 1172
mp 213 1163 1173
intro 1174
imp 561 83
spec 194 1 373
spec 193 5 1177
imp 120 83
imp 1179 536
spec 185 5 373
spec 1180 1 1181
mp 179 1182 373
mp 183 1178 1183
spec 750 1 751
subst 561 1 5 373 577
mp 103 1185 1186
mp 107 373 1187
intro 1188
mp 1176 1184 1189
intro 1190
gen 1191
gen 1192
mp 209 1175 1193
intro 1194
+ 17 51
+ 1196 1
+ 5 51
= 1197 1198
imp 1199 83
all 1200
imp 1201 83
+ 126 5
+ 1203 1
= 1204 18
imp 1205 83
all 1206
imp 1207 83
imp 1208 741
all 1209
spec 153 5 373
spec 1210 1 1211
spec 151 51 1212
= 156 1198
imp 1214 83
all 1215
imp 1216 83
= 1197 155
imp 1218 83
all 1219
imp 1220 83
+ 111 51
+ 1222 1
= 1223 491
imp 1224 83
all 1225
imp 1226 83
= 1223 5
imp 1228 83
all 1229
imp 1230 83
imp 500 1231
imp 1227 1232
+ 1 51
+ 126 51
+ 1235 1
= 1236 17
imp 1237 83
all 1238
imp 1239 83
= 1236 5
imp 1241 83
all 1242
imp 1243 83
imp 107 1244
imp 1240 1245
all 1246
spec 124 1198 373
spec 1247 6 1248
spec 1233 1234 1249
= 1198 6
= 1196 1
imp 1252 1231
spec 109 1198 373
spec 1253 6 1254
+ 51 5
= 1 155
= 155 1
= 25 42
spec 15 5 373
spec 1259 51 1260
= 1 1196
+ 5 0
s 1263
+ 17 0
s 1265
= 1266 172
add0 5
law 1268
refl 1264
law 1270
subst 1267 1263 5 1269 1271
addS 5 0
law 1273
subst 1252 1264 6 1272 1274
refl 1198
law 1276
subst 1262 1198 6 1275 1277
subst 1258 1198 1256 1261 1278
refl 6
law 1280
subst 1257 6 1256 1279 1281
subst 1252 1256 6 1282 1261
mp 1251 1255 1283
mp 1221 1250 1284
= 7 1198
imp 1286 83
all 1287
imp 1288 83
= 492 155
imp 1290 83
all 1291
imp 1292 83
imp 191 500
imp 1293 1294
s 126
+ 1296 1
= 1297 17
imp 1298 83
all 1299
imp 1300 83
= 1297 5
imp 1302 83
all 1303
imp 1304 83
imp 107 1305
imp 1301 1306
all 1307
spec 124 6 373
spec 1308 172 1309
spec 1295 1234 1310
mp 160 1311 373
= 172 1234
= 6 1
imp 1314 191
spec 109 172 373
spec 1315 1234 1316
= 1 1198
spec 15 1 373
spec 14 51 1319
refl 1234
law 1321
subst 1318 1234 307 1320 1322
= 1198 1
+ 1 0
s 1325
= 1264 172
add0 1
law 1328
refl 1326
law 1330
subst 1327 1325 1 1329 1331
addS 1 0
law 1333
subst 1324 1326 172 1332 1334
subst 1318 1234 172 1335 1322
subst 1314 1234 307 1320 1336
subst 1314 307 1234 1323 1337
mp 1313 1317 1338
mp 1289 1312 1339
mp 1217 1285 1340
mp 1202 1213 1341
intro 1342
gen 1343
gen 1344
mp 202 1195 1345
intro 1346
= 156 17
imp 1348 83
all 1349
imp 1350 83
spec 168 5 373
spec 1308 1 1309
spec 502 5 1353
imp 537 83
imp 1355 500
imp 120 1356
spec 194 5 373
spec 1357 1 1358
mp 107 1359 373
mp 187 1360 373
mp 191 1354 1361
mp 183 1362 373
mp 1351 1352 1363
intro 1364
dne 1365
intro 1366
intro 1367
gen 1368
gen 1369
mp 199 1347 1370
intro 1371
spec 177 1 373
mp 171 1373 373
= 1297 111
imp 1375 83
all 1376
imp 1377 83
spec 1376 1 373
+ 1296 5
= 1380 1
= 1 111
+ 126 17
= 1 1383
refl 145
law 1385
subst 1384 145 17 373 1386
refl 17
law 1388
subst 1382 17 145 1387 1389
= 1380 127
subst 562 5 172 373 564
+ 1 111
+ 51 1393
+ 111 172
+ 126 6
= 1 1396
= 1396 1
+ 111 307
+ 126 1256
= 1400 1
+ 51 112
+ 51 1203
= 1403 307
+ 1 126
= 127 1405
spec 15 111 373
spec 1406 1 1407
refl 1402
law 1409
subst 1404 112 1393 1408 1410
+ 126 307
+ 51 127
= 1412 1413
+ 415 8
+ 5 644
= 1415 1416
all 1417
spec 34 111 373
spec 1418 51 1419
spec 1414 1 1420
subst 1401 1402 1394 1411 1421
= 1396 127
refl 1395
law 1424
subst 1423 172 307 1337 1425
subst 1398 1399 1394 1422 1426
subst 1397 1395 1394 1427 1425
+ 51 111
+ 1429 1
+ 51 126
+ 1431 5
= 1432 1
+ 1431 1
= 1434 1413
+ 1256 1
+ 51 8
= 1436 1437
all 1438
spec 23 51 373
spec 1439 111 1440
spec 1435 1 1441
subst 1433 1402 1394 1411 1442
= 1380 13
= 1296 1
spec 1406 51 1407
= 1 1235
= 1235 1
+ 111 0
s 1449
+ 126 0
s 1451
= 1452 172
add0 111
law 1454
refl 1450
law 1456
subst 1453 1449 111 1455 1457
addS 111 0
law 1459
subst 1448 1450 491 1458 1460
refl 1222
law 1462
subst 1447 1222 491 1461 1463
subst 1445 1222 1429 1446 1464
refl 492
law 1466
subst 1444 491 1429 1465 1467
subst 1381 1430 1394 1443 1468
subst 1381 1394 1395 1428 1469
subst 1391 172 5 1392 1470
subst 1381 145 17 1390 1471
mp 493 1379 1472
intro 1473
mp 1378 373 1474
intro 1475
gen 1476
mp 175 1374 1477
intro 1478
dne 1479
mp 496 373 1480
intro 1481
= 111 1
= 111 112
= 1 1449
add0 17
law 1486
refl 1265
law 1488
subst 1485 1265 17 1487 1489
subst 1484 0 1 586 1490
subst 1483 25 5 373 1491
mp 37 373 1492
intro 1493
dne 1494
mp 496 373 1495
intro 1496
mp 171 1482 1497
intro 1498
dne 1499
mp 496 373 1500
intro 1501
gen 1502
mp 106 373 1503
intro 1504
dne 1505
intro 1506
intro 1507
gen 1508
gen 1509
mp 195 1372 1510
intro 1511
= 8 155
imp 1513 83
all 1514
imp 1515 83
imp 210 1516
all 1517
imp 185 1518
all 1519
imp 101 83
= 8 0
imp 1522 83
all 1523
imp 1524 83
imp 1521 1525
all 1526
ind 185
mp 101 373 673
intro 1529
dne 1530
intro 1531
gen 1532
mp 1527 1528 1533
= 25 491
imp 1535 83
all 1536
imp 1537 83
= 8 1296
imp 1539 83
all 1540
imp 1541 83
spec 162 1 373
spec 161 17 1543
imp 641 83
= 8 126
imp 1546 83
all 1547
imp 1548 83
imp 1545 1549
spec 1550 1 373
= 1297 6
imp 1552 83
all 1553
imp 1554 83
imp 641 1555
spec 162 17 373
spec 1556 1 1557
mp 120 1558 373
subst 1305 172 5 1392 1559
mp 496 373 1560
intro 1561
mp 1179 1551 1562
mp 536 1544 1563
subst 1542 172 5 1392 1564
mp 1538 373 1565
intro 1566
gen 1567
mp 175 1374 1568
intro 1569
dne 1570
mp 1516 373 1571
intro 1572
= 8 491
imp 1574 83
all 1575
imp 1576 83
spec 101 6 373
subst 1577 0 1 586 1578
mp 1516 373 1579
intro 1580
mp 171 1573 1581
intro 1582
dne 1583
intro 1584
gen 1585
intro 1586
gen 1587
mp 1520 1534 1588
mp 186 1512 1589
intro 1590
= 172 0
imp 1592 83
= 6 172
imp 1594 83
all 1595
imp 1596 83
imp 1593 1597
imp 177 1598
all 1599
= 0 0
imp 1601 83
= 0 172
imp 1603 83
all 1604
imp 1605 83
imp 1602 1606
ind 177
mp 1601 373 676
intro 1609
dne 1610
intro 1611
mp 1607 1608 1612
= 172 172
spec 1595 1 373
refl 172
law 1616
mp 1614 1615 1617
intro 1618
intro 1619
intro 1620
gen 1621
mp 1600 1613 1622
mp 178 1591 1623
intro 1624
nz 1
law 1626
+ 5 172
= 1628 1263
+ 1 6
= 1630 1325
= 6 0
imp 1631 1632
+ 1 155
= 1634 13
= 155 5
imp 1635 1636
all 1637
spec 46 172 373
spec 1638 0 1639
spec 1633 5 1640
+ 17 6
= 1642 1
+ 155 5
= 1644 1
= 1 1265
refl 1263
law 1647
subst 1646 1263 5 1269 1648
subst 1645 5 1263 1649 373
+ 51 13
= 1 1644
+ 51 17
+ 1653 5
= 1654 1
+ 51 18
= 1656 307
spec 1259 1 1260
refl 1437
law 1659
subst 1657 8 13 1658 1660
+ 1653 1
+ 51 25
= 1662 1663
spec 1439 5 1440
spec 1664 1 1665
subst 1655 1437 1651 1661 1666
= 1644 13
refl 7
law 1669
subst 1668 6 1256 1279 1670
subst 1645 1436 1651 1667 1671
subst 1652 7 1651 1672 1670
+ 5 307
+ 17 1256
= 1675 1
+ 17 307
= 1677 1663
+ 111 8
+ 5 112
= 1679 1680
all 1681
spec 34 5 373
spec 1682 51 1683
spec 1678 1 1684
subst 1676 1437 1651 1661 1685
= 1642 25
refl 1628
law 1688
subst 1687 172 307 1337 1689
subst 1643 1674 1651 1686 1690
subst 1643 1651 7 1673 1691
subst 1643 7 1263 1650 1692
mp 1629 1641 1693
mp 1592 1627 1694
mp 83 373 1695
intro 1696
gen 1697
mp 166 373 1698
intro 1699
dne 1700
intro 1701
gen 1702
mp 169 1625 1703
intro 1704
spec 1291 1 373
+ 491 5
= 1707 172
= 1 145
refl 25
law 1710
subst 1709 25 5 373 1711
subst 562 5 25 1712 564
= 1707 1
+ 51 42
s 25
s 145
= 1 1717
= 1717 1
+ 42 51
+ 5 111
+ 1721 51
= 1722 1
+ 1 1653
= 1674 1437
spec 34 1 373
spec 33 51 1726
spec 1725 17 1727
+ 1 1196
+ 5 1222
= 1730 8
= 112 1393
spec 15 17 373
spec 1732 51 1733
refl 1729
law 1735
subst 1731 1196 1653 1734 1736
+ 1721 1
= 1738 1680
spec 23 1 373
spec 22 17 1740
spec 1739 51 1741
subst 1723 1729 1724 1737 1742
subst 1723 1724 1715 1728 1743
s 42
= 1 1722
+ 42 0
s 1747
+ 1721 0
s 1749
= 1750 172
add0 42
law 1752
refl 1748
law 1754
subst 1751 1747 42 1753 1755
addS 42 0
law 1757
subst 1723 1748 1745 1756 1758
refl 1720
law 1760
subst 1746 1720 1745 1759 1761
= 1717 172
spec 1732 1 1733
refl 1716
law 1765
subst 1763 25 42 1764 1766
subst 1719 1745 1720 1762 1767
subst 1719 1720 1715 1744 1768
subst 1718 1716 1715 1769 1766
+ 1429 5
= 1771 1
+ 51 145
= 1773 307
refl 1663
law 1775
subst 1774 25 42 1764 1776
= 1430 1402
spec 1439 17 1440
spec 1778 1 1779
subst 1772 1663 1715 1777 1780
= 1707 13
= 491 1
= 1 1222
= 1222 1
= 1450 172
refl 1266
law 1787
subst 1786 1265 17 1487 1788
addS 17 0
law 1790
subst 1785 1266 155 1789 1791
refl 1196
law 1793
subst 1784 1196 155 1792 1794
subst 1783 1196 1653 1734 1795
refl 156
law 1797
subst 1782 155 1653 1796 1798
subst 1714 1662 1715 1781 1799
subst 1714 1715 1716 1770 1800
subst 1708 25 5 1713 1801
mp 157 1706 1802
intro 1803
mp 1293 373 1804
intro 1805
gen 1806
mp 106 373 1807
intro 1808
dne 1809
intro 1810
gen 1811
gen 1812
mp 163 1705 1813
intro 1814
spec 129 1 373
+ 112 5
= 1817 18
= 1204 112
= 1203 111
imp 1819 1820
+ 415 17
+ 1822 1
= 1823 8
= 1822 5
imp 1824 1825
all 1826
spec 40 112 373
spec 1827 17 1828
spec 1821 5 1829
+ 1203 17
= 1831 1
+ 1 1721
+ 1383 5
= 1 1834
= 1834 1
+ 17 126
+ 1837 5
= 1838 1
+ 5 1393
spec 1682 1 1683
spec 32 111 1841
+ 17 1203
= 1843 25
refl 1680
law 1845
subst 1844 112 1393 1408 1846
+ 1837 1
+ 17 127
= 1848 1849
= 146 1679
all 1851
spec 23 5 373
spec 1852 111 1853
spec 1850 1 1854
subst 1839 1680 1840 1847 1855
subst 1839 1840 1833 1842 1856
= 1834 13
spec 1406 5 1407
refl 146
law 1860
subst 1858 145 1721 1859 1861
subst 1836 1738 1833 1857 1862
subst 1835 146 1833 1863 1861
+ 1393 5
+ 5 126
+ 1866 17
= 1867 1
+ 1 145
+ 5 1383
= 1870 8
refl 1869
law 1872
subst 1871 145 1721 1859 1873
+ 1866 1
+ 5 127
= 1875 1876
spec 22 111 1740
spec 1877 5 1878
subst 1868 1869 1833 1874 1879
= 1831 42
refl 1817
law 1882
subst 1881 112 1393 1408 1883
subst 1832 1865 1833 1880 1884
subst 1832 1833 146 1864 1885
subst 1832 146 18 373 1886
mp 1818 1830 1887
mp 113 1816 1888
intro 1889
mp 131 373 1890
intro 1891
gen 1892
mp 149 373 1893
intro 1894
dne 1895
intro 1896
gen 1897
gen 1898
gen 1899
mp 154 1815 1900
intro 1901
* 415 111
+ 1903 1
= 1904 132
imp 1905 83
all 1906
imp 1907 83
v n6
* 1909 126
+ 1910 1
= 1911 1903
imp 1912 83
all 1913
imp 1914 83
* 5 111
* 126 1
+ 1916 1917
+ 1903 1918
= 1919 132
spec 1913 1918 373
* 17 126
+ 1922 64
+ 1910 1923
* 1 111
= 1924 1925
+ 415 5
= 1 415
+ 1909 17
= 1 1929
refl 1927
law 1931
subst 1930 1927 126 373 1932
refl 126
law 1934
subst 1928 126 1927 1933 1935
* 1929 5
+ 1922 1937
+ 1910 1938
* 1929 1
= 1939 1940
= 1 1203
refl 112
law 1943
subst 1942 112 17 373 1944
subst 1382 17 112 1945 1389
= 1939 1
* 1 415
* 111 415
+ 1916 1949
+ 1948 1950
+ 64 1951
* 1927 112
* 1929 1203
= 1 1954
= 1954 1
+ 5 415
* 1957 1393
+ 17 1909
* 1959 1866
= 1960 1
+ 64 1916
+ 1948 1949
+ 1962 1963
* 5 17
+ 1965 1922
* 5 1909
* 126 1909
+ 1967 1968
+ 1966 1969
= 1970 1
+ 1916 1963
+ 64 1972
+ 1922 1969
+ 1965 1974
+ 1965 1
= 1975 1976
+ 1967 1
+ 1922 1978
+ 1922 1
+ 1967 1980
= 1979 1981
+ 1949 8
+ 1949 1
+ 5 1984
= 1983 1985
all 1986
spec 34 1916 373
spec 1987 1948 1988
spec 1982 1949 1989
refl 1973
law 1991
subst 1977 1972 1951 1990 1992
+ 1966 1
+ 1965 1980
= 1994 1995
* 17 111
+ 1997 5
+ 1998 1
+ 1997 8
= 1999 2000
all 2001
spec 23 64 373
spec 2002 1916 2003
spec 1996 1963 2004
subst 1971 1973 1952 1993 2005
* 5 1393
* 415 1393
+ 2007 2008
* 17 1866
* 1909 1866
+ 2010 2011
= 2012 1
+ 1962 2008
+ 1966 2011
= 2015 1994
= 2011 1
* 415 1
+ 2018 1903
* 1909 5
+ 2020 1910
= 2021 1
+ 1948 1903
+ 1967 1910
= 2024 1978
* 1909 1
* 1 1909
= 2026 2027
spec 66 415 373
spec 2028 111 2029
refl 2023
law 2031
subst 2025 1903 1949 2030 2032
+ 1 1910
= 2021 2034
spec 2028 1 2029
refl 2019
law 2037
subst 2035 2018 1948 2036 2038
subst 2022 2023 1963 2033 2039
* 1909 8
+ 2020 2026
= 2041 2042
v n7
* 2044 8
* 2044 5
* 2044 1
+ 2046 2047
= 2045 2048
all 2049
spec 74 415 373
spec 2050 1 2051
spec 2043 111 2052
subst 2017 2019 1963 2040 2053
refl 2014
law 2055
subst 2016 2008 1963 2054 2056
+ 1 2011
= 2012 2058
= 2010 1
+ 59 1916
+ 69 1922
+ 1 1922
= 2062 2063
* 1 17
= 70 2065
spec 66 5 373
spec 2066 1 2067
refl 2061
law 2069
subst 2064 59 64 2068 2070
* 111 8
+ 134 542
= 2072 2073
all 2074
spec 74 5 373
spec 2075 1 2076
spec 72 111 2077
subst 2060 2061 1962 2071 2078
refl 2009
law 2080
subst 2059 2007 1962 2079 2081
subst 2013 2014 1964 2057 2082
* 1959 1
+ 70 2026
= 2084 2085
* 145 1
+ 542 59
= 2087 2088
all 2089
spec 80 5 373
spec 2090 415 2091
spec 2086 1393 2092
subst 1961 2009 1964 2083 2093
subst 1961 1964 1952 2006 2094
* 1957 112
* 1959 1203
= 2097 2084
refl 2096
law 2099
subst 2098 112 1393 1408 2100
* 1 1203
= 1954 2102
+ 1909 1
+ 1 1909
= 2104 2105
spec 15 415 373
spec 2106 5 2107
refl 1953
law 2109
subst 2103 1927 1957 2108 2110
subst 1956 2096 1958 2101 2111
subst 1956 1958 1952 2095 2112
subst 1955 1953 1952 2113 2110
+ 1948 1916
+ 64 2115
+ 1949 2116
+ 1967 1922
+ 1965 2118
+ 1968 2119
= 2120 1
+ 1949 2115
+ 64 2122
+ 1968 2118
+ 1965 2124
= 2125 1976
= 2124 1
+ 1949 1916
+ 1948 2128
+ 1968 1922
+ 1967 2130
= 2131 1978
+ 1968 1
+ 1 1968
= 2133 2134
spec 15 1949 373
spec 2135 1916 2136
refl 2129
law 2138
subst 2132 2128 1950 2137 2139
+ 1968 1978
+ 1967 2133
= 2141 2142
* 415 2044
+ 2144 8
+ 2144 1
+ 5 2146
= 2145 2147
all 2148
spec 34 1949 373
spec 2149 1948 2150
spec 2143 1916 2151
subst 2127 2129 1951 2140 2152
refl 2123
law 2154
subst 2126 2122 1951 2153 2155
+ 1968 1976
+ 1965 2133
= 2157 2158
spec 2149 64 2150
spec 2159 2115 2160
subst 2121 2123 1952 2156 2161
* 1927 1
+ 1916 2163
+ 1949 2164
+ 1968 1938
= 2166 2133
= 1938 1
+ 64 1948
+ 1916 2169
+ 1965 1967
+ 1922 2171
= 2172 1
+ 1916 1948
+ 64 2174
+ 1922 1967
+ 1965 2176
= 2177 1976
= 1980 2063
spec 15 1916 373
spec 2179 1948 2180
refl 2175
law 2182
subst 2178 2174 2115 2181 2183
+ 1922 1976
= 2185 1995
spec 1987 64 1988
spec 2186 1948 2187
subst 2173 2175 2116 2184 2188
= 1938 1980
= 1937 1
* 1957 1
* 1959 5
= 2193 1
+ 59 2018
+ 69 2020
= 2196 1
+ 64 2018
+ 1965 2020
= 2199 1976
refl 2198
law 2201
subst 2200 2018 1948 2036 2202
+ 1 2020
= 2196 2204
refl 2195
law 2206
subst 2205 59 64 2068 2207
subst 2197 2198 2169 2203 2208
spec 2086 1 2092
subst 2194 2195 2169 2209 2210
= 1937 64
refl 2163
law 2213
subst 2212 1927 1957 2108 2214
subst 2191 2192 2169 2211 2215
refl 2164
law 2217
subst 2190 2163 2169 2216 2218
subst 2168 2170 2116 2189 2219
refl 2165
law 2221
subst 2167 2164 2116 2220 2222
+ 1 1938
= 1939 2224
+ 1903 2164
refl 2226
law 2227
subst 2225 1903 1949 2030 2228
subst 1947 2165 2117 2223 2229
subst 1947 2117 1952 2162 2230
subst 1947 1952 1953 2114 2231
subst 1941 112 17 1946 2232
subst 1926 1927 126 1936 2233
mp 1920 1921 2234
intro 2235
mp 1915 373 2236
intro 2237
gen 2238
mp 115 373 2239
intro 2240
dne 2241
mp 1908 373 2242
intro 2243
gen 2244
mp 130 373 2245
intro 2246
dne 2247
intro 2248
intro 2249
gen 2250
gen 2251
gen 2252
gen 2253
mp 144 1902 2254
intro 2255
+ 126 8
= 2257 17
spec 786 8 373
+ 415 18
= 2260 1
= 2260 13
= 1 126
= 1 1822
refl 1203
law 2265
subst 2264 1203 111 373 2266
refl 111
law 2268
subst 2263 111 1203 2267 2269
+ 1 1866
+ 1822 5
= 1 2272
= 2272 1
+ 17 415
+ 2275 5
= 2276 1
+ 5 1405
spec 32 126 1841
+ 17 1927
= 2280 25
+ 1 415
= 644 2282
spec 15 126 373
spec 2283 1 2284
refl 1876
law 2286
subst 2281 127 1405 2285 2287
+ 2275 1
+ 17 644
= 2289 2290
spec 1852 126 1853
spec 2291 1 2292
subst 2277 1876 2278 2288 2293
subst 2277 2278 2271 2279 2294
= 2272 13
spec 2283 5 2284
refl 1204
law 2298
subst 2296 1203 1866 2297 2299
subst 2274 1875 2271 2295 2300
subst 2273 1204 2271 2301 2299
+ 126 13
+ 5 17
+ 415 2304
= 2305 1
+ 1 1203
+ 5 1822
= 2308 8
refl 2307
law 2310
subst 2309 1203 1866 2297 2311
+ 1909 8
+ 5 2104
= 2313 2314
all 2315
spec 34 126 373
spec 2316 1 2317
spec 1417 5 2318
subst 2306 2307 2271 2312 2319
= 2260 644
refl 2257
law 2322
subst 2321 8 13 1658 2323
subst 2261 2303 2271 2320 2324
subst 2261 2271 1204 2302 2325
subst 2262 1203 111 2270 2326
subst 2261 112 17 1946 2327
mp 2258 2259 2328
intro 2329
mp 788 373 2330
intro 2331
gen 2332
mp 115 373 2333
intro 2334
dne 2335
mp 741 373 2336
intro 2337
gen 2338
mp 115 373 2339
intro 2340
dne 2341
intro 2342
intro 2343
gen 2344
gen 2345
gen 2346
mp 125 2256 2347
intro 2348
= 1263 1
spec 105 0 373
= 1265 1
subst 2352 5 1 373 1269
mp 2350 2351 2353
intro 2354
intro 2355
gen 2356
gen 2357
mp 110 2349 2358
intro 2359
spec 99 1 373
spec 3 1 373
mp 3 2361 2362
intro 2363
gen 2364
mp 102 2360 2365
intro 2366
= 1325 1
spec 94 0 373
mp 2368 2369 1329
intro 2370
gen 2371
mp 97 2367 2372
intro 2373
spec 89 1 373
spec 56 1 373
mp 56 2375 2376
intro 2377
gen 2378
mp 92 2374 2379
intro 2380
spec 84 51 373
spec 53 1 373
mp 53 2382 2383
intro 2384
gen 2385
mp 87 2381 2386
intro 2387
+ 111 17
* 2389 5
= 2390 1
* 1 18
* 5 2389
= 2393 1
+ 2065 64
+ 1916 1965
= 2396 1
+ 70 64
+ 134 1965
= 2399 621
spec 66 1 373
spec 65 5 2401
refl 2398
law 2403
subst 2400 64 59 2402 2404
+ 1 1965
= 2396 2406
spec 65 17 2401
refl 2395
law 2409
subst 2407 2065 70 2408 2410
subst 2397 2398 77 2405 2411
* 5 112
+ 1916 59
= 2413 2414
spec 74 1 373
spec 73 17 2416
spec 2415 5 2417
subst 2394 2395 77 2412 2418
* 2389 1
* 1 2389
= 2420 2421
spec 66 18 373
spec 2422 1 2423
subst 2391 2392 77 2419 2424
gen 2425
gen 2426
gen 2427
mp 81 2388 2428
intro 2429
* 17 1628
* 17 172
+ 69 2432
= 2431 2433
imp 72 2434
all 2435
* 5 1325
* 5 0
+ 59 2438
= 2437 2439
ind 72
* 17 1263
= 2442 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 2446 2447
= 1 690
mul0 5
law 2450
refl 2438
law 2452
subst 2449 2438 0 2451 2453
refl 2445
law 2455
subst 2448 0 2438 2454 2456
= 1 2446
add0 59
law 2459
subst 2458 2445 59 2460 2456
subst 2444 2445 2439 2457 2461
= 2442 70
refl 2437
law 2464
subst 2463 1325 1 1329 2465
subst 2443 59 2439 2462 2466
mp 2440 2441 2467
* 111 1642
= 2469 1
* 17 9
s 18
* 111 2472
= 2473 1
+ 68 17
* 111 18
+ 2476 111
= 2477 1
+ 71 17
* 111 17
+ 2480 134
+ 2481 111
= 2482 1
+ 70 17
+ 69 2484
+ 134 111
+ 2480 2486
+ 2480 1
= 2487 2488
* 111 6
= 1 2490
mulS 17 1
law 2492
refl 2432
law 2494
subst 2491 2432 2484 2493 2495
refl 2485
law 2497
subst 2489 2484 2432 2496 2498
+ 2481 1
+ 2480 621
= 2500 2501
* 126 111
+ 2503 5
+ 2504 1
+ 2503 8
= 2505 2506
all 2507
spec 23 69 373
spec 2508 70 2509
spec 2502 17 2510
subst 2483 2485 2433 2499 2511
= 2477 1393
refl 2475
law 2514
subst 2513 68 71 373 2515
subst 2478 2479 2433 2512 2516
mulS 17 8
law 2518
subst 2474 2475 2433 2517 2519
= 2469 542
addS 5 1
law 2522
refl 2431
law 2524
subst 2521 1628 9 2523 2525
subst 2470 2471 2433 2520 2526
intro 2527
gen 2528
mp 2436 2468 2529
gen 2530
gen 2531
mp 75 2430 2532
intro 2533
* 5 172
* 172 5
= 2535 2536
imp 65 2537
all 2538
= 992 48
ind 65
= 2438 1
subst 606 48 0 604 608
mul0 1
law 2544
subst 2542 0 48 2543 2545
mp 2540 2541 2546
* 17 6
= 2548 1
+ 59 5
+ 69 17
= 2551 1
+ 64 5
* 6 17
= 1 2554
spec 62 1 373
spec 61 5 2556
refl 2536
law 2558
subst 2555 2536 2553 2557 2559
= 2551 42
refl 2550
law 2562
subst 2561 59 64 373 2563
subst 2552 2553 2536 2560 2564
mulS 5 1
law 2566
subst 2549 2550 2536 2565 2567
intro 2568
gen 2569
mp 2539 2547 2570
gen 2571
mp 67 2534 2572
intro 2573
* 6 172
+ 2535 172
= 2575 2576
imp 61 2577
all 2578
* 172 0
+ 992 0
= 2580 2581
ind 61
* 6 0
= 2584 1
+ 2438 0
= 1 2586
add0 992
law 2588
refl 2581
law 2590
subst 2587 2581 992 2589 2591
= 1 2438
refl 992
law 2594
subst 2593 992 0 2545 2595
subst 667 992 2581 2592 2596
mul0 172
law 2598
subst 2585 0 2581 2597 2599
mp 2582 2583 2600
* 155 6
= 2602 1
+ 58 6
* 155 5
+ 2605 155
= 2606 1
+ 60 6
+ 69 5
+ 2609 155
= 2610 1
+ 60 5
s 2612
+ 2609 17
s 2614
= 2615 1
+ 2550 1
s 2617
+ 2551 5
s 2619
= 2620 1
+ 2550 172
+ 2551 6
= 2623 1630
= 1 2548
refl 2535
law 2626
subst 2625 2535 2550 2567 2627
refl 2622
law 2629
subst 2624 2550 2535 2628 2630
= 1 2623
addS 2550 1
law 2633
subst 2632 2622 2618 2634 2630
subst 2621 2622 2576 2631 2635
= 2615 172
+ 2609 1
+ 2447 5
= 2638 2639
+ 2480 5
+ 2641 1
+ 2488 5
= 2642 2643
all 2644
spec 29 59 373
spec 2645 1 2646
spec 2640 5 2647
refl 2613
law 2649
subst 2637 2612 2617 2648 2650
subst 2616 2618 2576 2636 2651
addS 60 5
law 2653
subst 2611 2613 2576 2652 2654
= 2606 1634
refl 2604
law 2657
subst 2656 58 60 373 2658
subst 2607 2608 2576 2655 2659
mulS 6 1
law 2661
subst 2603 2604 2576 2660 2662
intro 2663
gen 2664
mp 2579 2601 2665
gen 2666
mp 63 2574 2667
intro 2668
* 51 172
= 2670 172
imp 56 2671
all 2672
* 51 0
= 2674 0
ind 56
mul0 51
law 2677
mp 2675 2676 2678
* 51 6
= 2680 1
+ 55 51
* 51 5
+ 2683 51
= 2684 1
+ 55 0
s 2686
+ 2683 0
s 2688
= 2689 1
s 55
s 2683
= 2692 172
refl 2691
law 2694
subst 2693 55 1 373 2695
= 2689 172
add0 55
law 2698
refl 2687
law 2700
subst 2697 2686 55 2699 2701
subst 2690 2691 172 2696 2702
addS 55 0
law 2704
subst 2685 2687 172 2703 2705
mulS 51 1
law 2707
subst 2681 2682 172 2706 2708
intro 2709
gen 2710
mp 2673 2679 2711
mp 57 2669 2712
intro 2713
= 745 1
+ 992 1
+ 2438 5
= 2717 1
= 2717 13
refl 2716
law 2720
subst 2719 992 0 2545 2721
subst 2718 2 1 2362 2722
mulS 1 0
law 2724
subst 2715 2716 1 2723 2725
gen 2726
mp 54 2714 2727
intro 2728
* 0 172
= 2730 0
imp 49 2731
all 2732
* 0 0
= 2734 0
ind 49
mul0 0
law 2737
mp 2735 2736 2738
* 0 6
= 2740 1
+ 48 0
+ 605 0
= 2743 1
add0 48
law 2745
subst 2744 48 0 373 2746
mulS 0 1
law 2748
subst 2741 2742 0 2747 2749
intro 2750
gen 2751
mp 2733 2739 2752
mp 50 2729 2753
intro 2754
= 112 25
= 111 17
imp 2756 2757
= 127 8
= 126 5
imp 2759 2760
all 2761
spec 40 17 373
spec 2762 5 2763
spec 2758 1 2764
= 145 1
= 1721 1
spec 14 5 1319
subst 2767 13 8 2768 373
subst 2766 42 8 2769 1764
mp 36 2765 2770
intro 2771
gen 2772
gen 2773
gen 2774
mp 47 2755 2775
intro 2776
+ 17 172
= 2778 1628
imp 2779 37
imp 38 2780
all 2781
= 1263 1325
imp 2783 103
ind 38
subst 2352 1325 1 1329 373
subst 537 1263 1 2786 1649
intro 2787
mp 2784 2785 2788
= 1716 9
inj 25 8
law 2791
+ 111 6
= 2793 1
subst 2794 1628 9 2523 373
= 1 2793
addS 17 1
law 2797
refl 2778
law 2799
subst 2796 2778 1716 2798 2800
subst 1719 2778 9 2795 2801
mp 2790 2792 2802
mp 36 373 2803
intro 2804
intro 2805
gen 2806
mp 2782 2789 2807
gen 2808
gen 2809
mp 41 2777 2810
intro 2811
+ 111 18
= 2813 1
+ 2389 5
= 2815 1
+ 2304 1
+ 17 111
+ 2818 1
+ 17 112
= 2819 2820
spec 1852 17 1853
spec 2821 1 2822
= 2815 13
spec 1732 5 1733
refl 19
law 2826
subst 2824 18 2304 2825 2827
subst 2816 2817 31 2823 2828
= 1 2815
+ 2389 1
+ 111 25
= 2831 2832
= 1204 2257
all 2834
spec 23 17 373
spec 2835 5 2836
spec 2833 1 2837
subst 2830 19 20 2838 2827
subst 2814 19 31 2829 2839
gen 2840
gen 2841
gen 2842
mp 35 2812 2843
intro 2844
+ 17 13
+ 145 17
= 1 2847
spec 2835 1 2836
spec 1851 5 2849
refl 26
law 2851
subst 2848 26 2846 2850 2852
= 2813 112
refl 20
law 2855
subst 2854 8 13 1658 2856
subst 2814 2846 26 2853 2857
subst 2816 20 26 2858 2838
gen 2859
gen 2860
gen 2861
mp 30 2845 2862
intro 2863
+ 18 172
+ 17 1628
= 2865 2866
imp 21 2867
all 2868
+ 8 0
+ 5 1325
= 2870 2871
ind 21
+ 18 0
= 2874 1
= 18 25
= 1 1263
refl 1325
law 2878
subst 2877 1325 1 1329 2879
refl 8
law 2881
subst 2876 1 1325 2880 2882
add0 8
law 2884
subst 2875 8 2871 2883 2885
mp 2872 2873 2886
+ 2389 6
= 2888 1
s 19
s 2815
= 2891 1
s 20
s 2813
= 2894 1
+ 17 9
+ 111 2472
= 2897 112
= 1 1642
subst 2899 1628 9 2523 1689
refl 2896
law 2901
subst 2898 9 1628 2900 2902
= 1 2897
addS 17 8
law 2905
subst 2904 2896 2893 2906 2902
subst 2895 2896 2866 2903 2907
= 2891 172
refl 2890
law 2910
subst 2909 19 20 373 2911
subst 2892 2893 2866 2908 2912
addS 18 1
law 2914
subst 2889 2890 2866 2913 2915
intro 2916
gen 2917
mp 2869 2887 2918
gen 2919
gen 2920
mp 24 2864 2921
intro 2922
+ 172 5
= 1628 2924
imp 14 2925
all 2926
= 1325 2
ind 14
+ 0 5
= 1 2930
refl 2
law 2932
subst 2931 2 1 2362 2933
subst 2350 1 2 2934 1329
mp 2928 2929 2935
= 2472 1
s 13
+ 6 17
= 1 2939
spec 11 1 373
spec 10 5 2941
refl 2924
law 2943
subst 2940 2924 2938 2942 2944
= 2472 172
refl 9
law 2947
subst 2946 8 13 373 2948
subst 2937 2938 2924 2945 2949
subst 1643 9 2924 2950 2523
intro 2951
gen 2952
mp 2927 2936 2953
gen 2954
mp 16 2923 2955
intro 2956
+ 6 172
s 1628
= 2958 2959
imp 10 2960
all 2961
+ 172 0
= 2963 1326
ind 10
+ 6 0
= 2966 1
subst 1594 1 1325 2880 1617
add0 172
law 2969
subst 2967 172 1326 2968 2970
mp 2964 2965 2971
+ 155 6
= 2973 1
s 7
s 1644
= 2976 1
s 9
s 2472
= 2979 172
refl 2978
law 2981
subst 2980 9 1628 2900 2982
= 2976 172
refl 2975
law 2985
subst 2984 7 9 373 2986
subst 2977 2978 2959 2983 2987
addS 6 1
law 2989
subst 2974 2975 2959 2988 2990
intro 2991
gen 2992
mp 2962 2972 2993
gen 2994
mp 12 2957 2995
intro 2996
+ 0 172
= 2998 172
imp 3 2999
all 3000
+ 0 0
= 3002 0
ind 3
add0 0
law 3005
mp 3003 3004 3006
+ 0 6
= 3008 1
s 2
s 2930
= 3011 172
refl 3010
law 3013
subst 3012 2 1 373 3014
addS 0 1
law 3016
subst 3009 3010 172 3015 3017
intro 3018
gen 3019
mp 3001 3007 3020
mp 4 2997 3021"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 7 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ 0))))) → ((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) * n1) = n0) → False)) → False) → (∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ (Nat.succ 0)))))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (n1 = (Nat.succ (Nat.succ 0))))) → (∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) * n1) = n0)) → (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (n1 = (Nat.succ (Nat.succ 0)))))))) :=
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
