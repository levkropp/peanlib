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
imp 5 7
= 4 0
imp 46 47
imp 20 48
all 49
imp 50 7
imp 14 51
imp 52 7
imp 45 53
all 54
imp 55 46
imp 46 55
imp 57 7
imp 56 58
imp 59 7
all 60"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 8 6
imp 101 86
all 102
imp 103 86
all 104
= 5 1
= 25 5
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 1
= 115 17
imp 116 86
all 117
imp 118 86
= 115 5
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 1
= 130 114
imp 131 86
all 132
imp 133 86
* 129 17
+ 135 1
* 114 5
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
+ 114 5
+ 148 1
= 149 18
imp 150 86
all 151
imp 152 86
imp 153 119
all 154
all 155
all 156
s 17
+ 158 1
= 159 6
imp 160 86
all 161
imp 162 86
imp 110 163
all 164
all 165
= 7 5
imp 167 86
all 168
imp 169 86
imp 170 86
all 171
= 159 5
imp 173 86
all 174
imp 175 86
imp 106 86
imp 176 177
all 178
all 179
= 1 0
imp 181 86
s 1
= 5 183
imp 184 86
all 185
imp 186 86
imp 182 187
all 188
imp 110 86
= 8 17
imp 191 86
all 192
imp 193 86
imp 190 194
all 195
all 196
imp 177 176
imp 110 198
all 199
all 200
imp 194 106
imp 110 202
all 203
all 204
imp 163 110
all 206
all 207
= 7 17
imp 209 86
all 210
imp 211 86
imp 190 212
all 213
all 214
imp 176 86
imp 216 194
all 217
all 218
s 51
+ 220 1
= 221 5
imp 222 86
all 223
imp 224 86
= 56 17
imp 226 86
all 227
imp 228 86
= 56 114
imp 230 86
all 231
imp 232 86
imp 233 86
imp 212 234
imp 225 235
all 236
imp 237 86
imp 229 238
imp 239 86
imp 240 86
imp 225 241
imp 242 86
imp 243 86
all 244
imp 245 86
imp 246 86
all 237
imp 247 248
all 249
= 56 129
imp 251 86
all 252
imp 253 86
imp 254 86
imp 212 255
imp 225 256
all 257
imp 258 86
imp 233 259
imp 260 86
imp 261 86
imp 225 262
imp 263 86
imp 264 86
all 265
imp 266 86
imp 229 267
imp 225 268
all 269
all 270
= 5 51
= 1 51
imp 272 273
imp 272 86
imp 275 243
imp 276 86
imp 274 277
imp 278 86
imp 279 86
all 280
imp 281 86
all 282
= 67 5
imp 284 86
all 285
imp 286 86
imp 273 86
= 1 5
imp 288 289
imp 229 290
all 291
imp 292 86
imp 225 293
imp 294 86
imp 295 86
imp 177 296
imp 275 297
imp 287 298
all 299
all 300
= 221 17
imp 302 86
all 303
imp 304 86
imp 176 296
imp 305 306
imp 287 307
all 308
all 309
imp 289 86
imp 311 86
imp 288 312
imp 313 86
imp 314 86
imp 229 315
imp 316 86
imp 317 86
all 318
imp 319 86
imp 296 320
imp 225 321
all 322
= 48 5
imp 324 86
all 325
imp 326 86
imp 327 181
all 328
= 5 0
imp 330 86
imp 182 331
imp 287 332
all 333
all 334
+ 51 1
= 336 5
imp 337 86
all 338
imp 339 86
= 25 66
imp 341 86
all 342
imp 343 86
imp 340 344
all 345
all 346
imp 182 110
imp 287 348
all 349
all 350
imp 212 86
imp 225 352
imp 353 86
imp 354 86
imp 229 355
imp 356 86
imp 357 86
all 358
imp 359 86
imp 296 360
imp 225 361
all 362
imp 229 86
imp 212 364
imp 225 365
all 366
imp 367 86
imp 225 368
imp 369 86
imp 295 370
imp 370 295
imp 372 86
imp 371 373
imp 374 86
all 375
* 114 1
= 377 17
imp 378 86
all 379
imp 380 86
= 377 5
imp 382 86
all 383
imp 384 86
imp 287 385
imp 381 386
all 387
all 388
all 389
imp 243 295
all 391
all 392
imp 279 295
all 394
imp 288 395
all 396
imp 395 288
hyp
spec 282 1 399
= 221 51
imp 401 86
all 402
imp 403 86
spec 171 51 399
mp 274 399 399
intro 406
intro 407
mp 278 399 408
intro 409
dne 410
mp 272 411 399
= 17 51
imp 413 273
imp 413 86
imp 415 264
imp 416 86
imp 414 417
imp 418 86
imp 419 295
spec 420 1 399
mp 279 421 399
mp 225 399 399
intro 423
intro 424
mp 294 422 425
intro 426
dne 427
subst 225 1 51 412 428
mp 404 405 429
intro 430
mp 275 399 431
intro 432
gen 433
mp 281 400 434
intro 435
dne 436
intro 437
mp 398 399 438
spec 396 1 399
mp 288 440 399
intro 441
mp 396 439 442
intro 443
gen 444
intro 445
imp 264 295
spec 392 5 399
spec 447 1 448
mp 276 399 399
intro 450
intro 451
mp 278 399 452
intro 453
dne 454
mp 275 455 399
mp 243 449 456
intro 457
gen 458
intro 459
gen 460
mp 397 446 461
intro 462
spec 375 1 399
mp 372 399 399
intro 465
intro 466
mp 374 464 467
intro 468
dne 469
= 7 114
imp 471 86
all 472
imp 473 86
imp 474 255
imp 225 475
= 67 114
imp 477 86
all 478
imp 479 86
all 476
imp 481 86
imp 480 482
imp 483 86
imp 484 86
imp 305 485
mp 484 399 399
intro 487
intro 488
mp 486 399 489
intro 490
dne 491
mp 481 399 399
intro 493
intro 494
mp 483 492 495
intro 496
dne 497
spec 476 1 498
mp 225 499 399
mp 212 500 399
imp 385 287
imp 480 502
spec 389 1 399
spec 388 5 504
spec 503 17 505
mp 229 506 399
mp 480 507 399
mp 233 501 508
intro 509
intro 510
intro 511
gen 512
mp 367 423 513
intro 514
mp 370 470 515
intro 516
mp 237 399 399
intro 518
intro 519
mp 239 399 520
intro 521
dne 522
mp 237 517 523
intro 524
mp 229 399 399
intro 526
intro 527
mp 239 399 528
intro 529
dne 530
mp 229 525 531
intro 532
mp 240 399 399
intro 534
intro 535
mp 242 399 536
intro 537
dne 538
mp 240 533 539
intro 540
mp 242 399 425
intro 542
dne 543
mp 225 541 544
intro 545
mp 243 546 399
intro 547
gen 548
gen 549
mp 393 463 550
intro 551
* 129 1
= 553 17
imp 554 86
all 555
imp 556 86
v n5
* 558 1
= 559 114
imp 560 86
all 561
imp 562 86
* 129 56
= 564 17
spec 561 56 399
* 558 66
= 567 1
* 129 5
* 569 1
* 558 17
* 571 5
= 572 1
= 572 61
refl 570
law 575
subst 574 569 114 399 576
subst 573 377 17 399 577
= 1 572
* 571 1
* 558 67
= 580 581
v n6
* 583 5
* 584 1
* 583 56
= 585 586
all 587
spec 83 129 399
spec 588 5 589
spec 582 1 590
subst 579 570 564 591 576
subst 568 570 17 578 592
mp 565 566 593
intro 594
mp 563 399 595
intro 596
gen 597
mp 380 399 598
intro 599
dne 600
mp 557 399 601
intro 602
gen 603
mp 380 399 604
intro 605
dne 606
intro 607
intro 608
gen 609
gen 610
gen 611
mp 390 552 612
intro 613
mp 294 399 425
intro 615
dne 616
mp 225 399 617
= 1 17
imp 288 619
imp 233 620
all 621
imp 622 86
imp 305 623
imp 624 86
spec 309 1 399
spec 308 5 626
mp 229 627 399
mp 225 628 399
mp 212 629 399
mp 625 630 399
intro 631
intro 632
intro 633
gen 634
mp 367 618 635
intro 636
intro 637
mp 371 399 638
spec 362 1 399
mp 225 640 399
mp 296 641 399
imp 474 234
imp 225 643
spec 644 1 399
mp 225 645 399
mp 212 646 399
mp 229 647 399
intro 648
mp 212 399 399
intro 650
intro 651
mp 353 399 652
intro 653
dne 654
mp 212 649 655
intro 656
mp 353 399 425
intro 658
dne 659
mp 225 657 660
intro 661
mp 354 399 399
intro 663
intro 664
mp 356 399 665
intro 666
dne 667
mp 354 662 668
intro 669
mp 356 399 528
intro 671
dne 672
mp 229 670 673
intro 674
mp 357 675 399
mp 86 399 676
intro 677
gen 678
mp 359 642 679
intro 680
dne 681
intro 682
dne 683
intro 684
mp 367 399 399
intro 686
intro 687
mp 369 399 688
intro 689
dne 690
mp 367 685 691
intro 692
mp 369 399 425
intro 694
dne 695
mp 225 693 696
intro 697
mp 370 698 399
intro 699
mp 372 639 700
intro 701
gen 702
mp 376 614 703
intro 704
spec 322 1 399
mp 225 706 399
mp 296 707 399
imp 474 86
imp 225 709
imp 710 86
imp 711 86
imp 233 712
imp 713 86
imp 714 86
all 715
imp 716 86
spec 715 1 399
= 51 1
imp 719 86
imp 720 225
imp 340 721
spec 200 51 399
spec 722 1 723
= 0 1
imp 725 86
imp 726 340
imp 99 727
spec 200 0 399
spec 728 1 729
spec 99 1 399
mp 99 730 731
spec 334 1 399
spec 333 5 733
mp 229 734 399
= 0 5
= 336 17
imp 737 86
all 738
imp 739 86
imp 340 726
spec 179 0 399
spec 741 5 742
= 336 220
imp 744 86
all 745
imp 746 86
imp 225 340
imp 747 748
imp 110 340
imp 740 750
all 751
spec 127 51 399
spec 752 220 753
spec 749 5 754
spec 104 51 399
mp 747 755 756
mp 305 757 399
mp 740 743 758
refl 5
law 760
subst 619 5 0 399 761
mp 736 759 762
intro 763
mp 331 735 764
refl 0
law 766
subst 181 0 1 399 767
mp 181 765 768
intro 769
mp 726 732 770
mp 340 724 771
refl 51
law 773
subst 273 51 1 399 774
mp 273 399 775
intro 776
mp 720 772 777
mp 225 399 778
spec 200 1 399
spec 199 5 780
spec 350 1 399
spec 349 5 782
mp 229 783 399
mp 331 784 764
mp 194 781 785
mp 311 786 399
mp 212 779 787
intro 788
mp 354 526 789
intro 790
mp 357 718 791
intro 792
intro 793
mp 311 399 399
intro 795
intro 796
mp 313 399 797
intro 798
dne 799
mp 311 794 800
intro 801
mp 288 399 399
intro 803
intro 804
mp 313 399 805
intro 806
dne 807
mp 288 802 808
intro 809
mp 314 399 399
intro 811
intro 812
mp 316 399 813
intro 814
dne 815
mp 314 810 816
intro 817
mp 316 399 528
intro 819
dne 820
mp 229 818 821
intro 822
mp 317 823 399
mp 717 399 824
intro 825
gen 826
mp 319 708 827
intro 828
dne 829
intro 830
intro 831
gen 832
mp 363 705 833
intro 834
+ 137 1
= 836 17
imp 837 86
all 838
imp 839 86
= 115 137
imp 841 86
all 842
imp 843 86
= 130 135
imp 845 86
all 846
imp 847 86
= 136 5
imp 849 86
all 850
imp 851 86
= 130 5
imp 853 86
all 854
imp 855 86
imp 852 856
imp 848 857
+ 558 1
= 859 17
imp 860 86
all 861
imp 862 86
= 859 5
imp 864 86
all 865
imp 866 86
imp 110 867
imp 863 868
all 869
spec 127 17 399
spec 870 67 871
spec 858 5 872
= 130 569
imp 874 86
all 875
imp 876 86
imp 340 877
spec 346 17 399
spec 878 1 879
mp 181 399 768
intro 881
mp 726 732 882
mp 340 880 883
mp 844 873 884
= 137 1
imp 886 852
spec 112 67 399
spec 887 5 888
mp 284 889 399
mp 840 885 890
intro 891
= 17 1
* 17 0
mul0 17
law 895
= 137 377
refl 67
law 898
subst 897 1 0 399 899
subst 886 894 0 896 900
= 1 137
subst 902 67 5 399 899
subst 893 67 0 901 903
mp 330 399 904
intro 905
mp 182 892 906
mp 119 399 907
intro 908
gen 909
mp 286 399 910
intro 911
dne 912
intro 913
intro 914
gen 915
gen 916
mp 351 835 917
intro 918
* 17 51
+ 920 1
= 921 66
imp 922 86
all 923
imp 924 86
= 25 920
imp 926 86
all 927
imp 928 86
* 114 51
= 115 930
imp 931 86
all 932
imp 933 86
+ 930 1
= 935 5
imp 936 86
all 937
imp 938 86
imp 939 123
imp 934 940
= 130 17
imp 942 86
all 943
imp 944 86
imp 110 856
imp 945 946
all 947
* 5 51
spec 127 5 399
spec 948 949 950
spec 941 56 951
= 5 949
imp 893 123
spec 112 5 399
spec 954 949 955
= 1 920
spec 53 5 399
refl 949
law 959
subst 957 949 5 958 960
mp 953 956 961
mp 929 952 962
= 25 17
imp 964 86
all 965
imp 966 86
= 115 114
imp 968 86
all 969
imp 970 86
= 935 137
imp 972 86
all 973
imp 974 86
imp 340 975
imp 971 976
= 130 129
imp 978 86
all 979
imp 980 86
= 136 569
imp 982 86
all 983
imp 984 86
imp 110 985
imp 981 986
all 987
= 859 114
imp 989 86
all 990
imp 991 86
+ 571 1
= 993 137
imp 994 86
all 995
imp 996 86
imp 110 997
imp 992 998
all 999
all 1000
spec 146 5 399
spec 1001 5 1002
spec 988 51 1003
spec 977 1 1004
spec 94 5 399
mp 967 1005 1006
mp 340 1007 399
mp 925 963 1008
intro 1009
gen 1010
gen 1011
mp 347 919 1012
intro 1013
spec 328 1 399
subst 229 5 0 399 399
mp 327 1015 1016
mp 181 399 1017
intro 1018
intro 1019
intro 1020
gen 1021
gen 1022
mp 335 1014 1023
intro 1024
spec 49 1 399
* 0 5
= 1 1027
refl 48
law 1029
subst 1028 48 5 399 1030
subst 893 48 0 1026 1031
mp 330 399 1032
intro 1033
gen 1034
mp 326 399 1035
intro 1036
dne 1037
intro 1038
gen 1039
mp 329 1025 1040
intro 1041
imp 619 86
imp 1043 86
imp 288 1044
imp 1045 86
imp 1046 86
imp 233 1047
imp 1048 86
imp 1049 86
all 1050
imp 1051 86
spec 1050 1 399
mp 311 803 399
intro 1054
mp 314 526 1055
intro 1056
mp 317 1053 1057
intro 1058
mp 1052 399 1059
intro 1060
dne 1061
intro 1062
intro 1063
gen 1064
mp 292 423 1065
intro 1066
mp 295 399 1067
intro 1068
dne 1069
intro 1070
intro 1071
gen 1072
mp 323 1042 1073
intro 1074
imp 893 86
imp 1076 296
imp 415 1077
imp 385 1078
spec 300 5 399
spec 1079 1 1080
mp 287 1081 399
= 51 5
imp 225 720
spec 179 51 399
spec 1084 5 1085
mp 305 1086 399
subst 619 5 51 399 761
mp 1083 1087 1088
intro 1089
mp 275 1082 1090
s 114
+ 1092 1
= 1093 5
imp 1094 86
all 1095
imp 1096 86
imp 1097 1076
spec 179 5 399
spec 1098 1 1099
mp 176 1100 399
mp 177 1091 1101
intro 1102
intro 1103
intro 1104
gen 1105
gen 1106
mp 310 1075 1107
intro 1108
mp 292 399 399
intro 1110
intro 1111
mp 294 399 1112
intro 1113
dne 1114
spec 291 5 1115
mp 287 1116 399
mp 275 1117 399
mp 106 399 1118
intro 1119
intro 1120
intro 1121
intro 1122
gen 1123
gen 1124
mp 301 1109 1125
intro 1126
spec 270 1 399
spec 269 1 1128
mp 340 724 883
mp 720 1130 777
mp 225 1129 1131
spec 89 1 399
mp 89 1132 1133
imp 419 86
all 1135
imp 1136 86
spec 1135 1 399
mp 272 399 399
intro 1139
dne 1140
intro 1141
mp 274 399 1142
intro 399
mp 276 1143 1144
intro 1145
mp 279 1138 1146
intro 1147
mp 1137 399 1148
intro 1149
gen 1150
mp 245 1134 1151
intro 1152
dne 1153
mp 282 399 1154
intro 1155
* 220 1
= 1157 5
imp 1158 86
all 1159
imp 1160 86
= 221 220
imp 1162 86
all 1163
imp 1164 86
spec 269 220 1128
spec 94 220 399
mp 1165 1166 1167
refl 1
law 1169
subst 289 1 0 399 1170
* 220 0
= 1172 0
= 1157 0
imp 1174 86
spec 1175 0 399
= 1172 1
+ 51 51
* 1178 0
mul0 1178
law 1180
* 1 0
= 1172 1182
= 1 1178
= 1178 1
+ 51 0
s 1186
= 1187 183
add0 51
law 1189
refl 1187
law 1191
subst 1188 1186 51 1190 1192
addS 51 0
law 1194
subst 1185 1187 220 1193 1195
refl 1178
law 1197
subst 1184 1178 220 1196 1198
refl 1172
law 1200
subst 1183 220 1178 1199 1201
subst 1177 1179 0 1181 1202
mp 1173 1176 1203
intro 1204
subst 1161 0 1 1171 1205
mp 1161 1168 1206
mp 245 1207 1151
intro 1208
dne 1209
mp 282 399 1210
intro 1211
mp 182 1156 1212
intro 1213
dne 1214
mp 282 399 1215
intro 1216
= 51 51
imp 273 1218
* 51 1
= 1220 5
imp 1221 86
all 1222
imp 1223 86
= 7 51
imp 1225 86
all 1226
imp 1227 86
imp 1228 364
imp 225 1229
all 1230
imp 1231 86
imp 1224 1232
imp 1233 86
imp 1234 86
imp 404 1235
imp 1236 86
imp 288 1237
imp 1238 86
imp 1219 1239
imp 1240 86
spec 280 51 399
intro 774
mp 1219 399 1243
mp 273 399 399
intro 1245
dne 1246
intro 1247
mp 1238 1244 1248
intro 1249
mp 1241 1242 1250
intro 1251
mp 282 399 1252
intro 1253
mp 288 1217 1254
intro 1255
dne 1256
gen 1257
mp 283 1127 1258
intro 1259
= 7 6
imp 1261 86
all 1262
imp 1263 86
= 7 158
imp 1265 86
all 1266
imp 1267 86
imp 1268 234
imp 225 1269
imp 267 86
spec 249 5 399
mp 1271 1272 399
spec 258 183 1273
spec 1270 1 1274
mp 225 1275 399
spec 94 183 399
mp 1264 1276 1277
mp 229 1278 399
intro 1279
dne 1280
intro 1281
intro 1282
gen 1283
gen 1284
mp 271 1260 1285
intro 1286
all 1270
imp 237 1288
all 1289
= 7 0
imp 1291 86
all 1292
imp 1293 86
imp 1294 364
imp 225 1295
all 1296
ind 237
spec 171 1 399
= 159 0
imp 1300 86
all 1301
imp 1302 86
imp 99 176
imp 1303 1304
= 1093 17
imp 1306 86
all 1307
imp 1308 86
imp 110 1097
imp 1309 1310
all 1311
spec 127 183 399
spec 1312 0 1313
spec 1305 1 1314
mp 1294 1315 399
mp 99 1316 731
mp 170 1299 1317
intro 1318
intro 1319
intro 1320
gen 1321
mp 1297 1298 1322
= 56 558
imp 1324 86
all 1325
imp 1326 86
imp 1327 86
imp 212 1328
imp 225 1329
all 1330
imp 1331 86
imp 254 1332
imp 1333 86
imp 1334 86
imp 225 1335
imp 1336 86
imp 1337 86
all 1338
imp 1339 86
imp 486 86
spec 1338 5 399
spec 204 1 399
spec 203 5 1343
spec 207 1 399
spec 206 5 1345
mp 1268 1346 399
mp 194 1344 1347
spec 218 1 399
spec 217 5 1349
mp 352 1350 399
mp 110 1348 1351
subst 225 1 5 1352 399
mp 305 399 1353
subst 254 1 5 1352 399
mp 480 399 1355
mp 481 1356 399
intro 1357
mp 484 1354 1358
intro 1359
mp 1341 1342 1360
intro 1361
mp 1340 399 1362
mp 86 399 1363
intro 1364
spec 476 1 399
mp 225 1366 399
mp 212 1367 399
mp 233 1368 399
mp 86 399 1369
intro 1370
mp 352 1365 1371
intro 1372
dne 1373
intro 1374
intro 1375
intro 1376
gen 1377
intro 1378
gen 1379
mp 1290 1323 1380
intro 1381
gen 1382
mp 250 1287 1383
intro 1384
imp 194 86
spec 214 1 399
spec 213 5 1387
mp 1386 1388 399
mp 176 399 1389
intro 1390
dne 1391
intro 1392
gen 1393
gen 1394
mp 219 1385 1395
intro 1396
imp 123 86
= 8 114
imp 1399 86
all 1400
imp 1401 86
imp 1398 1402
spec 196 5 399
spec 1403 1 1404
mp 190 1405 399
mp 194 781 1406
spec 954 1 955
subst 289 1 5 399 1170
mp 106 1408 1409
mp 110 399 1410
intro 1411
mp 311 1407 1412
intro 1413
gen 1414
gen 1415
mp 215 1397 1416
intro 1417
+ 17 51
+ 1419 1
+ 5 51
= 1420 1421
imp 1422 86
all 1423
imp 1424 86
+ 129 5
+ 1426 1
= 1427 18
imp 1428 86
all 1429
imp 1430 86
imp 1431 945
all 1432
spec 156 5 399
spec 1433 1 1434
spec 154 51 1435
= 159 1421
imp 1437 86
all 1438
imp 1439 86
= 1420 158
imp 1441 86
all 1442
imp 1443 86
+ 114 51
+ 1445 1
= 1446 1092
imp 1447 86
all 1448
imp 1449 86
= 1446 5
imp 1451 86
all 1452
imp 1453 86
imp 1097 1454
imp 1450 1455
+ 1 51
+ 129 51
+ 1458 1
= 1459 17
imp 1460 86
all 1461
imp 1462 86
= 1459 5
imp 1464 86
all 1465
imp 1466 86
imp 110 1467
imp 1463 1468
all 1469
spec 127 1421 399
spec 1470 6 1471
spec 1456 1457 1472
= 1421 6
= 1419 1
imp 1475 1454
spec 112 1421 399
spec 1476 6 1477
+ 51 5
= 1 158
= 158 1
= 25 42
spec 15 5 399
spec 1482 51 1483
= 1 1419
+ 5 0
s 1486
+ 17 0
s 1488
= 1489 183
add0 5
law 1491
refl 1487
law 1493
subst 1490 1486 5 1492 1494
addS 5 0
law 1496
subst 1475 1487 6 1495 1497
refl 1421
law 1499
subst 1485 1421 6 1498 1500
subst 1481 1421 1479 1484 1501
refl 6
law 1503
subst 1480 6 1479 1502 1504
subst 1475 1479 6 1505 1484
mp 1474 1478 1506
mp 1444 1473 1507
= 7 1421
imp 1509 86
all 1510
imp 1511 86
= 1093 158
imp 1513 86
all 1514
imp 1515 86
imp 176 1097
imp 1516 1517
s 129
+ 1519 1
= 1520 17
imp 1521 86
all 1522
imp 1523 86
= 1520 5
imp 1525 86
all 1526
imp 1527 86
imp 110 1528
imp 1524 1529
all 1530
spec 127 6 399
spec 1531 183 1532
spec 1518 1457 1533
mp 163 1534 399
= 183 1457
= 6 1
imp 1537 176
spec 112 183 399
spec 1538 1457 1539
= 1 1421
spec 15 1 399
spec 14 51 1542
refl 1457
law 1544
subst 1541 1457 336 1543 1545
= 1421 1
+ 1 0
s 1548
= 1487 183
add0 1
law 1551
refl 1549
law 1553
subst 1550 1548 1 1552 1554
addS 1 0
law 1556
subst 1547 1549 183 1555 1557
subst 1541 1457 183 1558 1545
subst 1537 1457 336 1543 1559
subst 1537 336 1457 1546 1560
mp 1536 1540 1561
mp 1512 1535 1562
mp 1440 1508 1563
mp 1425 1436 1564
intro 1565
gen 1566
gen 1567
mp 208 1418 1568
intro 1569
= 159 17
imp 1571 86
all 1572
imp 1573 86
spec 171 5 399
spec 1531 1 1532
spec 1311 5 1576
imp 1076 1097
imp 123 1578
spec 200 5 399
spec 1579 1 1580
mp 110 1581 399
mp 177 1582 399
mp 176 1577 1583
mp 194 1584 399
mp 1574 1575 1585
intro 1586
dne 1587
intro 1588
intro 1589
gen 1590
gen 1591
mp 205 1570 1592
intro 1593
spec 188 1 399
mp 182 1595 399
= 1520 114
imp 1597 86
all 1598
imp 1599 86
spec 1598 1 399
+ 1519 5
= 1602 1
= 1 114
+ 129 17
= 1 1605
refl 148
law 1607
subst 1606 148 17 399 1608
refl 17
law 1610
subst 1604 17 148 1609 1611
= 1602 130
subst 619 5 183 399 761
+ 1 114
+ 51 1615
+ 114 183
+ 129 6
= 1 1618
= 1618 1
+ 114 336
+ 129 1479
= 1622 1
+ 51 115
+ 51 1426
= 1625 336
+ 1 129
= 130 1627
spec 15 114 399
spec 1628 1 1629
refl 1624
law 1631
subst 1626 115 1615 1630 1632
+ 129 336
+ 51 130
= 1634 1635
+ 558 8
+ 5 859
= 1637 1638
all 1639
spec 34 114 399
spec 1640 51 1641
spec 1636 1 1642
subst 1623 1624 1616 1633 1643
= 1618 130
refl 1617
law 1646
subst 1645 183 336 1560 1647
subst 1620 1621 1616 1644 1648
subst 1619 1617 1616 1649 1647
+ 51 114
+ 1651 1
+ 51 129
+ 1653 5
= 1654 1
+ 1653 1
= 1656 1635
+ 1479 1
+ 51 8
= 1658 1659
all 1660
spec 23 51 399
spec 1661 114 1662
spec 1657 1 1663
subst 1655 1624 1616 1633 1664
= 1602 13
= 1519 1
spec 1628 51 1629
= 1 1458
= 1458 1
+ 114 0
s 1671
+ 129 0
s 1673
= 1674 183
add0 114
law 1676
refl 1672
law 1678
subst 1675 1671 114 1677 1679
addS 114 0
law 1681
subst 1670 1672 1092 1680 1682
refl 1445
law 1684
subst 1669 1445 1092 1683 1685
subst 1667 1445 1651 1668 1686
refl 1093
law 1688
subst 1666 1092 1651 1687 1689
subst 1603 1652 1616 1665 1690
subst 1603 1616 1617 1650 1691
subst 1613 183 5 1614 1692
subst 1603 148 17 1612 1693
mp 1306 1601 1694
intro 1695
mp 1600 399 1696
intro 1697
gen 1698
mp 186 1596 1699
intro 1700
dne 1701
mp 1309 399 1702
intro 1703
= 114 1
= 114 115
= 1 1671
add0 17
law 1708
refl 1488
law 1710
subst 1707 1488 17 1709 1711
subst 1706 0 1 1171 1712
subst 1705 25 5 399 1713
mp 37 399 1714
intro 1715
dne 1716
mp 1309 399 1717
intro 1718
mp 182 1704 1719
intro 1720
dne 1721
mp 1309 399 1722
intro 1723
gen 1724
mp 109 399 1725
intro 1726
dne 1727
intro 1728
intro 1729
gen 1730
gen 1731
mp 201 1594 1732
intro 1733
= 8 158
imp 1735 86
all 1736
imp 1737 86
imp 216 1738
all 1739
imp 196 1740
all 1741
imp 99 86
= 8 0
imp 1744 86
all 1745
imp 1746 86
imp 1743 1747
all 1748
ind 196
mp 99 399 731
intro 1751
dne 1752
intro 1753
gen 1754
mp 1749 1750 1755
= 25 1092
imp 1757 86
all 1758
imp 1759 86
= 8 1519
imp 1761 86
all 1762
imp 1763 86
spec 165 1 399
spec 164 17 1765
imp 856 86
= 8 129
imp 1768 86
all 1769
imp 1770 86
imp 1767 1771
spec 1772 1 399
= 1520 6
imp 1774 86
all 1775
imp 1776 86
imp 856 1777
spec 165 17 399
spec 1778 1 1779
mp 123 1780 399
subst 1528 183 5 1614 1781
mp 1309 399 1782
intro 1783
mp 1398 1773 1784
mp 1402 1766 1785
subst 1764 183 5 1614 1786
mp 1760 399 1787
intro 1788
gen 1789
mp 186 1596 1790
intro 1791
dne 1792
mp 1738 399 1793
intro 1794
= 8 1092
imp 1796 86
all 1797
imp 1798 86
spec 99 6 399
subst 1799 0 1 1171 1800
mp 1738 399 1801
intro 1802
mp 182 1795 1803
intro 1804
dne 1805
intro 1806
gen 1807
intro 1808
gen 1809
mp 1742 1756 1810
mp 197 1734 1811
intro 1812
= 183 0
imp 1814 86
= 6 183
imp 1816 86
all 1817
imp 1818 86
imp 1815 1819
imp 188 1820
all 1821
= 0 0
imp 1823 86
= 0 183
imp 1825 86
all 1826
imp 1827 86
imp 1824 1828
ind 188
mp 1823 399 767
intro 1831
dne 1832
intro 1833
mp 1829 1830 1834
= 183 183
spec 1817 1 399
refl 183
law 1838
mp 1836 1837 1839
intro 1840
intro 1841
intro 1842
gen 1843
mp 1822 1835 1844
mp 189 1813 1845
intro 1846
mp 176 1577 399
spec 112 1 399
spec 111 5 1849
subst 619 5 1 399 761
mp 289 1850 1851
mp 194 1848 1852
mp 1574 1575 1853
intro 1854
intro 1855
gen 1856
gen 1857
mp 180 1847 1858
intro 1859
nz 1
law 1861
+ 5 183
= 1863 1486
+ 1 6
= 1865 1548
= 6 0
imp 1866 1867
+ 1 158
= 1869 13
= 158 5
imp 1870 1871
all 1872
spec 46 183 399
spec 1873 0 1874
spec 1868 5 1875
+ 17 6
= 1877 1
+ 158 5
= 1879 1
= 1 1488
refl 1486
law 1882
subst 1881 1486 5 1492 1883
subst 1880 5 1486 1884 399
+ 51 13
= 1 1879
+ 51 17
+ 1888 5
= 1889 1
+ 51 18
= 1891 336
spec 1482 1 1483
refl 1659
law 1894
subst 1892 8 13 1893 1895
+ 1888 1
+ 51 25
= 1897 1898
spec 1661 5 1662
spec 1899 1 1900
subst 1890 1659 1886 1896 1901
= 1879 13
refl 7
law 1904
subst 1903 6 1479 1502 1905
subst 1880 1658 1886 1902 1906
subst 1887 7 1886 1907 1905
+ 5 336
+ 17 1479
= 1910 1
+ 17 336
= 1912 1898
+ 114 8
+ 5 115
= 1914 1915
all 1916
spec 34 5 399
spec 1917 51 1918
spec 1913 1 1919
subst 1911 1659 1886 1896 1920
= 1877 25
refl 1863
law 1923
subst 1922 183 336 1560 1924
subst 1878 1909 1886 1921 1925
subst 1878 1886 7 1908 1926
subst 1878 7 1486 1885 1927
mp 1864 1876 1928
mp 1814 1862 1929
mp 86 399 1930
intro 1931
gen 1932
mp 169 399 1933
intro 1934
dne 1935
intro 1936
gen 1937
mp 172 1860 1938
intro 1939
spec 1514 1 399
+ 1092 5
= 1942 183
= 1 148
refl 25
law 1945
subst 1944 25 5 399 1946
subst 619 5 25 1947 761
= 1942 1
+ 51 42
s 25
s 148
= 1 1952
= 1952 1
+ 42 51
+ 5 114
+ 1956 51
= 1957 1
+ 1 1888
= 1909 1659
spec 34 1 399
spec 33 51 1961
spec 1960 17 1962
+ 1 1419
+ 5 1445
= 1965 8
= 115 1615
spec 15 17 399
spec 1967 51 1968
refl 1964
law 1970
subst 1966 1419 1888 1969 1971
+ 1956 1
= 1973 1915
spec 23 1 399
spec 22 17 1975
spec 1974 51 1976
subst 1958 1964 1959 1972 1977
subst 1958 1959 1950 1963 1978
s 42
= 1 1957
+ 42 0
s 1982
+ 1956 0
s 1984
= 1985 183
add0 42
law 1987
refl 1983
law 1989
subst 1986 1982 42 1988 1990
addS 42 0
law 1992
subst 1958 1983 1980 1991 1993
refl 1955
law 1995
subst 1981 1955 1980 1994 1996
= 1952 183
spec 1967 1 1968
refl 1951
law 2000
subst 1998 25 42 1999 2001
subst 1954 1980 1955 1997 2002
subst 1954 1955 1950 1979 2003
subst 1953 1951 1950 2004 2001
+ 1651 5
= 2006 1
+ 51 148
= 2008 336
refl 1898
law 2010
subst 2009 25 42 1999 2011
= 1652 1624
spec 1661 17 1662
spec 2013 1 2014
subst 2007 1898 1950 2012 2015
= 1942 13
= 1092 1
= 1 1445
= 1445 1
= 1672 183
refl 1489
law 2022
subst 2021 1488 17 1709 2023
addS 17 0
law 2025
subst 2020 1489 158 2024 2026
refl 1419
law 2028
subst 2019 1419 158 2027 2029
subst 2018 1419 1888 1969 2030
refl 159
law 2032
subst 2017 158 1888 2031 2033
subst 1949 1897 1950 2016 2034
subst 1949 1950 1951 2005 2035
subst 1943 25 5 1948 2036
mp 160 1941 2037
intro 2038
mp 1516 399 2039
intro 2040
gen 2041
mp 109 399 2042
intro 2043
dne 2044
intro 2045
gen 2046
gen 2047
mp 166 1940 2048
intro 2049
spec 132 1 399
+ 115 5
= 2052 18
= 1427 115
= 1426 114
imp 2054 2055
+ 558 17
+ 2057 1
= 2058 8
= 2057 5
imp 2059 2060
all 2061
spec 40 115 399
spec 2062 17 2063
spec 2056 5 2064
+ 1426 17
= 2066 1
+ 1 1956
+ 1605 5
= 1 2069
= 2069 1
+ 17 129
+ 2072 5
= 2073 1
+ 5 1615
spec 1917 1 1918
spec 32 114 2076
+ 17 1426
= 2078 25
refl 1915
law 2080
subst 2079 115 1615 1630 2081
+ 2072 1
+ 17 130
= 2083 2084
= 149 1914
all 2086
spec 23 5 399
spec 2087 114 2088
spec 2085 1 2089
subst 2074 1915 2075 2082 2090
subst 2074 2075 2068 2077 2091
= 2069 13
spec 1628 5 1629
refl 149
law 2095
subst 2093 148 1956 2094 2096
subst 2071 1973 2068 2092 2097
subst 2070 149 2068 2098 2096
+ 1615 5
+ 5 129
+ 2101 17
= 2102 1
+ 1 148
+ 5 1605
= 2105 8
refl 2104
law 2107
subst 2106 148 1956 2094 2108
+ 2101 1
+ 5 130
= 2110 2111
spec 22 114 1975
spec 2112 5 2113
subst 2103 2104 2068 2109 2114
= 2066 42
refl 2052
law 2117
subst 2116 115 1615 1630 2118
subst 2067 2100 2068 2115 2119
subst 2067 2068 149 2099 2120
subst 2067 149 18 399 2121
mp 2053 2065 2122
mp 116 2051 2123
intro 2124
mp 134 399 2125
intro 2126
gen 2127
mp 152 399 2128
intro 2129
dne 2130
intro 2131
gen 2132
gen 2133
gen 2134
mp 157 2050 2135
intro 2136
* 558 114
+ 2138 1
= 2139 135
imp 2140 86
all 2141
imp 2142 86
* 583 129
+ 2144 1
= 2145 2138
imp 2146 86
all 2147
imp 2148 86
* 5 114
+ 2150 553
+ 2138 2151
= 2152 135
spec 2147 2151 399
* 17 129
+ 2155 61
+ 2144 2156
* 1 114
= 2157 2158
+ 558 5
= 1 558
+ 583 17
= 1 2162
refl 2160
law 2164
subst 2163 2160 129 399 2165
refl 129
law 2167
subst 2161 129 2160 2166 2168
* 2162 5
+ 2155 2170
+ 2144 2171
* 2162 1
= 2172 2173
= 1 1426
refl 115
law 2176
subst 2175 115 17 399 2177
subst 1604 17 115 2178 1611
= 2172 1
* 1 558
* 114 558
+ 2150 2182
+ 2181 2183
+ 61 2184
* 2160 115
* 2162 1426
= 1 2187
= 2187 1
+ 5 558
* 2190 1615
+ 17 583
* 2192 2101
= 2193 1
+ 61 2150
+ 2181 2182
+ 2195 2196
* 5 17
+ 2198 2155
* 5 583
* 129 583
+ 2200 2201
+ 2199 2202
= 2203 1
+ 2150 2196
+ 61 2205
+ 2155 2202
+ 2198 2207
+ 2198 1
= 2208 2209
+ 2200 1
+ 2155 2211
+ 2155 1
+ 2200 2213
= 2212 2214
+ 2182 8
+ 2182 1
+ 5 2217
= 2216 2218
all 2219
spec 34 2150 399
spec 2220 2181 2221
spec 2215 2182 2222
refl 2206
law 2224
subst 2210 2205 2184 2223 2225
+ 2199 1
+ 2198 2213
= 2227 2228
* 17 114
+ 2230 5
+ 2231 1
+ 2230 8
= 2232 2233
all 2234
spec 23 61 399
spec 2235 2150 2236
spec 2229 2196 2237
subst 2204 2206 2185 2226 2238
* 5 1615
* 558 1615
+ 2240 2241
* 17 2101
* 583 2101
+ 2243 2244
= 2245 1
+ 2195 2241
+ 2199 2244
= 2248 2227
= 2244 1
+ 559 2138
+ 584 2144
= 2252 1
+ 2181 2138
+ 2200 2144
= 2255 2211
* 583 1
* 1 583
= 2257 2258
spec 63 558 399
spec 2259 114 2260
refl 2254
law 2262
subst 2256 2138 2182 2261 2263
+ 1 2144
= 2252 2265
spec 2259 1 2260
refl 2251
law 2268
subst 2266 559 2181 2267 2269
subst 2253 2254 2196 2264 2270
* 583 8
+ 584 2257
= 2272 2273
v n7
* 2275 8
* 2275 5
* 2275 1
+ 2277 2278
= 2276 2279
all 2280
spec 71 558 399
spec 2281 1 2282
spec 2274 114 2283
subst 2250 2251 2196 2271 2284
refl 2247
law 2286
subst 2249 2241 2196 2285 2287
+ 1 2244
= 2245 2289
= 2243 1
+ 56 2150
+ 66 2155
+ 1 2155
= 2293 2294
* 1 17
= 67 2296
spec 63 5 399
spec 2297 1 2298
refl 2292
law 2300
subst 2295 56 61 2299 2301
* 114 8
+ 137 377
= 2303 2304
all 2305
spec 71 5 399
spec 2306 1 2307
spec 69 114 2308
subst 2291 2292 2195 2302 2309
refl 2242
law 2311
subst 2290 2240 2195 2310 2312
subst 2246 2247 2197 2288 2313
* 2192 1
+ 67 2257
= 2315 2316
* 148 1
+ 377 56
= 2318 2319
all 2320
spec 77 5 399
spec 2321 558 2322
spec 2317 1615 2323
subst 2194 2242 2197 2314 2324
subst 2194 2197 2185 2239 2325
* 2190 115
* 2192 1426
= 2328 2315
refl 2327
law 2330
subst 2329 115 1615 1630 2331
* 1 1426
= 2187 2333
+ 583 1
+ 1 583
= 2335 2336
spec 15 558 399
spec 2337 5 2338
refl 2186
law 2340
subst 2334 2160 2190 2339 2341
subst 2189 2327 2191 2332 2342
subst 2189 2191 2185 2326 2343
subst 2188 2186 2185 2344 2341
+ 2181 2150
+ 61 2346
+ 2182 2347
+ 2200 2155
+ 2198 2349
+ 2201 2350
= 2351 1
+ 2182 2346
+ 61 2353
+ 2201 2349
+ 2198 2355
= 2356 2209
= 2355 1
+ 2182 2150
+ 2181 2359
+ 2201 2155
+ 2200 2361
= 2362 2211
+ 2201 1
+ 1 2201
= 2364 2365
spec 15 2182 399
spec 2366 2150 2367
refl 2360
law 2369
subst 2363 2359 2183 2368 2370
+ 2201 2211
+ 2200 2364
= 2372 2373
* 558 2275
+ 2375 8
+ 2375 1
+ 5 2377
= 2376 2378
all 2379
spec 34 2182 399
spec 2380 2181 2381
spec 2374 2150 2382
subst 2358 2360 2184 2371 2383
refl 2354
law 2385
subst 2357 2353 2184 2384 2386
+ 2201 2209
+ 2198 2364
= 2388 2389
spec 2380 61 2381
spec 2390 2346 2391
subst 2352 2354 2185 2387 2392
* 2160 1
+ 2150 2394
+ 2182 2395
+ 2201 2171
= 2397 2364
= 2171 1
+ 61 2181
+ 2150 2400
+ 2198 2200
+ 2155 2402
= 2403 1
+ 2150 2181
+ 61 2405
+ 2155 2200
+ 2198 2407
= 2408 2209
= 2213 2294
spec 15 2150 399
spec 2410 2181 2411
refl 2406
law 2413
subst 2409 2405 2346 2412 2414
+ 2155 2209
= 2416 2228
spec 2220 61 2221
spec 2417 2181 2418
subst 2404 2406 2347 2415 2419
= 2171 2213
= 2170 1
* 2190 1
* 2192 5
= 2424 1
+ 56 559
+ 66 584
= 2427 1
+ 61 559
+ 2198 584
= 2430 2209
refl 2429
law 2432
subst 2431 559 2181 2267 2433
+ 1 584
= 2427 2435
refl 2426
law 2437
subst 2436 56 61 2299 2438
subst 2428 2429 2400 2434 2439
spec 2317 1 2323
subst 2425 2426 2400 2440 2441
= 2170 61
refl 2394
law 2444
subst 2443 2160 2190 2339 2445
subst 2422 2423 2400 2442 2446
refl 2395
law 2448
subst 2421 2394 2400 2447 2449
subst 2399 2401 2347 2420 2450
refl 2396
law 2452
subst 2398 2395 2347 2451 2453
+ 1 2171
= 2172 2455
+ 2138 2395
refl 2457
law 2458
subst 2456 2138 2182 2261 2459
subst 2180 2396 2348 2454 2460
subst 2180 2348 2185 2393 2461
subst 2180 2185 2186 2345 2462
subst 2174 115 17 2179 2463
subst 2159 2160 129 2169 2464
mp 2153 2154 2465
intro 2466
mp 2149 399 2467
intro 2468
gen 2469
mp 118 399 2470
intro 2471
dne 2472
mp 2143 399 2473
intro 2474
gen 2475
mp 133 399 2476
intro 2477
dne 2478
intro 2479
intro 2480
gen 2481
gen 2482
gen 2483
gen 2484
mp 147 2137 2485
intro 2486
+ 129 8
= 2488 17
spec 990 8 399
+ 558 18
= 2491 1
= 2491 13
= 1 129
= 1 2057
refl 1426
law 2496
subst 2495 1426 114 399 2497
refl 114
law 2499
subst 2494 114 1426 2498 2500
+ 1 2101
+ 2057 5
= 1 2503
= 2503 1
+ 17 558
+ 2506 5
= 2507 1
+ 5 1627
spec 32 129 2076
+ 17 2160
= 2511 25
+ 1 558
= 859 2513
spec 15 129 399
spec 2514 1 2515
refl 2111
law 2517
subst 2512 130 1627 2516 2518
+ 2506 1
+ 17 859
= 2520 2521
spec 2087 129 2088
spec 2522 1 2523
subst 2508 2111 2509 2519 2524
subst 2508 2509 2502 2510 2525
= 2503 13
spec 2514 5 2515
refl 1427
law 2529
subst 2527 1426 2101 2528 2530
subst 2505 2110 2502 2526 2531
subst 2504 1427 2502 2532 2530
+ 129 13
+ 5 17
+ 558 2535
= 2536 1
+ 1 1426
+ 5 2057
= 2539 8
refl 2538
law 2541
subst 2540 1426 2101 2528 2542
+ 583 8
+ 5 2335
= 2544 2545
all 2546
spec 34 129 399
spec 2547 1 2548
spec 1639 5 2549
subst 2537 2538 2502 2543 2550
= 2491 859
refl 2488
law 2553
subst 2552 8 13 1893 2554
subst 2492 2534 2502 2551 2555
subst 2492 2502 1427 2533 2556
subst 2493 1426 114 2501 2557
subst 2492 115 17 2179 2558
mp 2489 2490 2559
intro 2560
mp 992 399 2561
intro 2562
gen 2563
mp 118 399 2564
intro 2565
dne 2566
mp 945 399 2567
intro 2568
gen 2569
mp 118 399 2570
intro 2571
dne 2572
intro 2573
intro 2574
gen 2575
gen 2576
gen 2577
mp 128 2487 2578
intro 2579
= 1486 1
spec 108 0 399
= 1488 1
subst 2583 5 1 399 1492
mp 2581 2582 2584
intro 2585
intro 2586
gen 2587
gen 2588
mp 113 2580 2589
intro 2590
= 1457 183
spec 102 51 399
= 1 6
subst 2594 183 336 1560 1839
subst 1547 336 183 2595 1543
mp 2592 2593 2596
intro 2597
gen 2598
mp 105 2591 2599
intro 2600
spec 97 1 399
spec 3 1 399
mp 3 2602 2603
intro 2604
gen 2605
mp 100 2601 2606
intro 2607
= 1548 1
spec 92 0 399
mp 2609 2610 1552
intro 2611
gen 2612
mp 95 2608 2613
intro 2614
spec 87 51 399
spec 53 1 399
mp 53 2616 2617
intro 2618
gen 2619
mp 90 2615 2620
intro 2621
* 66 183
* 5 183
* 17 2624
= 2623 2625
imp 81 2626
all 2627
* 56 0
* 5 1182
= 2629 2630
ind 81
* 66 0
= 2633 1
* 5 0
= 894 67
= 1 2635
mul0 1
law 2638
refl 1182
law 2640
subst 2637 1182 0 2639 2641
refl 2635
law 2643
subst 2636 0 1182 2642 2644
= 1 894
mul0 5
law 2647
subst 2646 2635 0 2648 2644
subst 725 2635 2630 2645 2649
mul0 56
law 2651
subst 2634 0 2630 2650 2652
mp 2631 2632 2653
* 114 17
* 2655 6
= 2656 1
+ 79 66
* 2655 5
+ 2659 2655
= 2660 1
+ 80 66
* 114 66
+ 2663 2655
= 2664 1
+ 56 5
* 17 2666
+ 66 17
* 114 2668
= 2669 377
* 17 6
= 1 2671
mulS 5 1
law 2673
refl 2624
law 2675
subst 2672 2624 2666 2674 2676
refl 2667
law 2678
subst 2670 2666 2624 2677 2679
= 1 2669
+ 66 1
* 114 2682
+ 2663 377
= 2683 2684
* 129 8
+ 569 553
= 2686 2687
all 2688
spec 71 17 399
spec 2689 56 2690
spec 2685 5 2691
subst 2681 2667 2662 2692 2679
subst 2665 2667 2625 2680 2693
+ 1 2655
= 2660 2695
refl 2658
law 2697
subst 2696 79 80 399 2698
subst 2661 2662 2625 2694 2699
mulS 66 1
law 2701
subst 2657 2658 2625 2700 2702
intro 2703
gen 2704
mp 2628 2654 2705
gen 2706
gen 2707
mp 84 2622 2708
intro 2709
+ 114 17
* 2711 5
= 2712 1
* 1 18
* 5 2711
= 2715 1
+ 2296 61
+ 2150 2198
= 2718 1
+ 67 61
+ 137 2198
= 2721 836
spec 63 1 399
spec 62 5 2723
refl 2720
law 2725
subst 2722 61 56 2724 2726
+ 1 2198
= 2718 2728
spec 62 17 2723
refl 2717
law 2731
subst 2729 2296 67 2730 2732
subst 2719 2720 74 2727 2733
* 5 115
+ 2150 56
= 2735 2736
spec 71 1 399
spec 70 17 2738
spec 2737 5 2739
subst 2716 2717 74 2734 2740
* 2711 1
* 1 2711
= 2742 2743
spec 63 18 399
spec 2744 1 2745
subst 2713 2714 74 2741 2746
gen 2747
gen 2748
gen 2749
mp 78 2710 2750
intro 2751
* 17 1863
* 17 183
+ 66 2754
= 2753 2755
imp 69 2756
all 2757
* 5 1548
+ 56 2635
= 2759 2760
ind 69
* 17 1486
= 2763 1
= 66 1
+ 56 0
+ 66 0
= 2767 2682
refl 2766
law 2769
subst 2768 0 2635 2649 2770
= 1 2767
add0 56
law 2773
subst 2772 2766 56 2774 2770
subst 2765 2766 2760 2771 2775
= 2763 67
refl 2759
law 2778
subst 2777 1548 1 1552 2779
subst 2764 56 2760 2776 2780
mp 2761 2762 2781
* 114 1877
= 2783 1
* 17 9
s 18
* 114 2786
= 2787 1
+ 65 17
* 114 18
+ 2790 114
= 2791 1
+ 68 17
+ 2655 137
+ 2794 114
= 2795 1
+ 67 17
+ 66 2797
+ 137 114
+ 2655 2799
+ 2655 1
= 2800 2801
* 114 6
= 1 2803
mulS 17 1
law 2805
refl 2754
law 2807
subst 2804 2754 2797 2806 2808
refl 2798
law 2810
subst 2802 2797 2754 2809 2811
+ 2794 1
+ 2655 836
= 2813 2814
* 129 114
+ 2816 5
+ 2817 1
+ 2816 8
= 2818 2819
all 2820
spec 23 66 399
spec 2821 67 2822
spec 2815 17 2823
subst 2796 2798 2755 2812 2824
= 2791 1615
refl 2789
law 2827
subst 2826 65 68 399 2828
subst 2792 2793 2755 2825 2829
mulS 17 8
law 2831
subst 2788 2789 2755 2830 2832
= 2783 377
addS 5 1
law 2835
refl 2753
law 2837
subst 2834 1863 9 2836 2838
subst 2784 2785 2755 2833 2839
intro 2840
gen 2841
mp 2758 2782 2842
gen 2843
gen 2844
mp 72 2752 2845
intro 2846
* 183 5
= 2624 2848
imp 62 2849
all 2850
= 1182 48
ind 62
= 2635 1
subst 1028 48 0 1026 1030
subst 2854 0 48 2855 2639
mp 2852 2853 2856
= 2671 1
= 2668 1
+ 61 5
* 6 17
= 1 2861
spec 59 1 399
spec 58 5 2863
refl 2848
law 2865
subst 2862 2848 2860 2864 2866
= 2668 42
refl 2666
law 2869
subst 2868 56 61 399 2870
subst 2859 2860 2848 2867 2871
subst 2858 2666 2848 2872 2674
intro 2873
gen 2874
mp 2851 2857 2875
gen 2876
mp 64 2847 2877
intro 2878
* 6 183
+ 2624 183
= 2880 2881
imp 58 2882
all 2883
* 183 0
+ 1182 0
= 2885 2886
ind 58
* 6 0
= 2889 1
+ 2635 0
= 1 2891
add0 1182
law 2893
refl 2886
law 2895
subst 2892 2886 1182 2894 2896
subst 725 1182 2886 2897 2642
mul0 183
law 2899
subst 2890 0 2886 2898 2900
mp 2887 2888 2901
* 158 6
= 2903 1
+ 55 6
* 158 5
+ 2906 158
= 2907 1
+ 57 6
+ 66 5
+ 2910 158
= 2911 1
+ 57 5
s 2913
+ 2910 17
s 2915
= 2916 1
+ 2666 1
s 2918
+ 2668 5
s 2920
= 2921 1
+ 2666 183
+ 2668 6
= 2924 1865
refl 2923
law 2926
subst 2925 2666 2624 2677 2927
= 1 2924
addS 2666 1
law 2930
subst 2929 2923 2919 2931 2927
subst 2922 2923 2881 2928 2932
= 2916 183
+ 2910 1
+ 2682 5
= 2935 2936
+ 2655 5
+ 2938 1
+ 2801 5
= 2939 2940
all 2941
spec 29 56 399
spec 2942 1 2943
spec 2937 5 2944
refl 2914
law 2946
subst 2934 2913 2918 2945 2947
subst 2917 2919 2881 2933 2948
addS 57 5
law 2950
subst 2912 2914 2881 2949 2951
= 2907 1869
refl 2905
law 2954
subst 2953 55 57 399 2955
subst 2908 2909 2881 2952 2956
mulS 6 1
law 2958
subst 2904 2905 2881 2957 2959
intro 2960
gen 2961
mp 2884 2902 2962
gen 2963
mp 60 2879 2964
intro 2965
= 949 1
+ 1182 1
+ 2635 5
= 2969 1
= 2969 13
refl 2968
law 2972
subst 2971 1182 0 2639 2973
subst 2970 2 1 2603 2974
mulS 1 0
law 2976
subst 2967 2968 1 2975 2977
gen 2978
mp 54 2966 2979
intro 2980
* 0 183
= 2982 0
imp 49 2983
all 2984
* 0 0
= 2986 0
ind 49
mul0 0
law 2989
mp 2987 2988 2990
* 0 6
= 2992 1
+ 48 0
+ 1027 0
= 2995 1
add0 48
law 2997
subst 2996 48 0 399 2998
mulS 0 1
law 3000
subst 2993 2994 0 2999 3001
intro 3002
gen 3003
mp 2985 2991 3004
mp 50 2981 3005
intro 3006
= 115 25
= 114 17
imp 3008 3009
= 130 8
= 129 5
imp 3011 3012
all 3013
spec 40 17 399
spec 3014 5 3015
spec 3010 1 3016
= 148 1
= 1956 1
spec 14 5 1542
subst 3019 13 8 3020 399
subst 3018 42 8 3021 1999
mp 36 3017 3022
intro 3023
gen 3024
gen 3025
gen 3026
mp 47 3007 3027
intro 3028
+ 17 183
= 3030 1863
imp 3031 37
imp 38 3032
all 3033
= 1486 1548
imp 3035 106
ind 38
subst 2583 1548 1 1552 399
subst 893 1486 1 3038 1884
intro 3039
mp 3036 3037 3040
= 1951 9
inj 25 8
law 3043
+ 114 6
= 3045 1
subst 3046 1863 9 2836 399
= 1 3045
addS 17 1
law 3049
refl 3030
law 3051
subst 3048 3030 1951 3050 3052
subst 1954 3030 9 3047 3053
mp 3042 3044 3054
mp 36 399 3055
intro 3056
intro 3057
gen 3058
mp 3034 3041 3059
gen 3060
gen 3061
mp 41 3029 3062
intro 3063
+ 114 18
= 3065 1
+ 2711 5
= 3067 1
+ 2535 1
+ 17 114
+ 3070 1
+ 17 115
= 3071 3072
spec 2087 17 2088
spec 3073 1 3074
= 3067 13
spec 1967 5 1968
refl 19
law 3078
subst 3076 18 2535 3077 3079
subst 3068 3069 31 3075 3080
= 1 3067
+ 2711 1
+ 114 25
= 3083 3084
= 1427 2488
all 3086
spec 23 17 399
spec 3087 5 3088
spec 3085 1 3089
subst 3082 19 20 3090 3079
subst 3066 19 31 3081 3091
gen 3092
gen 3093
gen 3094
mp 35 3064 3095
intro 3096
+ 17 13
+ 148 17
= 1 3099
spec 3087 1 3088
spec 2086 5 3101
refl 26
law 3103
subst 3100 26 3098 3102 3104
= 3065 115
refl 20
law 3107
subst 3106 8 13 1893 3108
subst 3066 3098 26 3105 3109
subst 3068 20 26 3110 3090
gen 3111
gen 3112
gen 3113
mp 30 3097 3114
intro 3115
+ 18 183
+ 17 1863
= 3117 3118
imp 21 3119
all 3120
+ 8 0
+ 5 1548
= 3122 3123
ind 21
+ 18 0
= 3126 1
= 18 25
= 1 1486
refl 1548
law 3130
subst 3129 1548 1 1552 3131
refl 8
law 3133
subst 3128 1 1548 3132 3134
add0 8
law 3136
subst 3127 8 3123 3135 3137
mp 3124 3125 3138
+ 2711 6
= 3140 1
s 19
s 3067
= 3143 1
s 20
s 3065
= 3146 1
+ 17 9
+ 114 2786
= 3149 115
= 1 1877
subst 3151 1863 9 2836 1924
refl 3148
law 3153
subst 3150 9 1863 3152 3154
= 1 3149
addS 17 8
law 3157
subst 3156 3148 3145 3158 3154
subst 3147 3148 3118 3155 3159
= 3143 183
refl 3142
law 3162
subst 3161 19 20 399 3163
subst 3144 3145 3118 3160 3164
addS 18 1
law 3166
subst 3141 3142 3118 3165 3167
intro 3168
gen 3169
mp 3121 3139 3170
gen 3171
gen 3172
mp 24 3116 3173
intro 3174
+ 183 5
= 1863 3176
imp 14 3177
all 3178
= 1548 2
ind 14
+ 0 5
= 1 3182
refl 2
law 3184
subst 3183 2 1 2603 3185
subst 2581 1 2 3186 1552
mp 3180 3181 3187
= 2786 1
s 13
+ 6 17
= 1 3191
spec 11 1 399
spec 10 5 3193
refl 3176
law 3195
subst 3192 3176 3190 3194 3196
= 2786 183
refl 9
law 3199
subst 3198 8 13 399 3200
subst 3189 3190 3176 3197 3201
subst 1878 9 3176 3202 2836
intro 3203
gen 3204
mp 3179 3188 3205
gen 3206
mp 16 3175 3207
intro 3208
+ 6 183
s 1863
= 3210 3211
imp 10 3212
all 3213
+ 183 0
= 3215 1549
ind 10
+ 6 0
= 3218 1
subst 1816 1 1548 3132 1839
add0 183
law 3221
subst 3219 183 1549 3220 3222
mp 3216 3217 3223
+ 158 6
= 3225 1
s 7
s 1879
= 3228 1
s 9
s 2786
= 3231 183
refl 3230
law 3233
subst 3232 9 1863 3152 3234
= 3228 183
refl 3227
law 3237
subst 3236 7 9 399 3238
subst 3229 3230 3211 3235 3239
addS 6 1
law 3241
subst 3226 3227 3211 3240 3242
intro 3243
gen 3244
mp 3214 3224 3245
gen 3246
mp 12 3209 3247
intro 3248
+ 0 183
= 3250 183
imp 3 3251
all 3252
+ 0 0
= 3254 0
ind 3
add0 0
law 3257
mp 3255 3256 3258
+ 0 6
= 3260 1
s 2
s 3182
= 3263 183
refl 3262
law 3265
subst 3264 2 1 399 3266
addS 0 1
law 3268
subst 3261 3262 183 3267 3269
intro 3270
gen 3271
mp 3253 3259 3272
mp 4 3249 3273"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 18
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 18 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False))) → ((n0 = (Nat.succ 0)) → False)) → ((((n0 = (Nat.succ 0)) → False) → (∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))) → False)) → False)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1))))))) → ((n0 = (Nat.succ 0)) → False)) ∧ (((n0 = (Nat.succ 0)) → False) → (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n1)) → (((n2 = (Nat.succ 0)) → False) → (n2 = n1)))))))))) :=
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
