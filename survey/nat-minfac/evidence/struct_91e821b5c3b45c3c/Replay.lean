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
= 12 1
= 3 1
imp 17 18
imp 17 7
v n3
= 11 21
imp 22 7
all 23
imp 24 7
s 5
+ 26 3
= 27 12
imp 28 7
all 29
imp 30 7
v n4
= 11 32
imp 33 7
all 34
imp 35 7
imp 36 7
imp 31 37
imp 10 38
all 39
imp 40 7
imp 25 41
imp 42 7
imp 43 7
imp 10 44
imp 45 7
imp 20 46
imp 47 7
imp 19 48
imp 49 7
+ 5 3
= 51 12
imp 52 7
all 53
imp 54 7
imp 50 55
all 56
imp 16 57
imp 10 58
all 59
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
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 8 6
imp 82 77
all 83
imp 84 77
all 85
= 5 1
= 25 5
imp 88 77
all 89
imp 90 77
imp 87 91
all 92
all 93
v n3
+ 95 1
= 96 17
imp 97 77
all 98
imp 99 77
= 96 5
imp 101 77
all 102
imp 103 77
imp 91 104
imp 100 105
all 106
all 107
all 108
s 17
+ 110 1
= 111 6
imp 112 77
all 113
imp 114 77
imp 91 115
all 116
all 117
= 1 0
imp 119 77
s 1
= 5 121
imp 122 77
all 123
imp 124 77
imp 120 125
all 126
imp 91 77
= 8 17
imp 129 77
all 130
imp 131 77
imp 128 132
all 133
all 134
imp 87 77
= 111 5
imp 137 77
all 138
imp 139 77
imp 136 140
imp 91 141
all 142
all 143
= 7 17
imp 145 77
all 146
imp 147 77
imp 128 148
all 149
all 150
imp 140 77
imp 152 132
all 153
all 154
= 17 39
imp 156 77
hyp
s 95
+ 159 1
= 160 5
imp 161 77
all 162
imp 163 77
imp 164 77
= 8 95
imp 166 77
all 167
imp 168 77
imp 165 169
spec 154 5 158
spec 170 1 171
s 39
+ 173 1
= 174 5
imp 175 77
all 176
imp 177 77
= 47 95
imp 179 77
all 180
imp 181 77
v n4
= 47 183
imp 184 77
all 185
imp 186 77
imp 187 77
imp 148 188
imp 178 189
all 190
imp 191 77
imp 182 192
imp 193 77
imp 194 77
imp 178 195
imp 196 77
= 58 95
imp 198 77
all 199
imp 200 77
= 174 17
imp 202 77
all 203
imp 204 77
mp 194 158 158
intro 206
intro 207
mp 196 158 208
intro 209
dne 210
mp 191 158 158
intro 212
intro 213
mp 193 211 214
intro 215
dne 216
spec 190 5 217
mp 205 218 158
mp 140 219 158
mp 201 220 158
intro 221
= 1 39
imp 156 223
imp 157 197
imp 225 77
imp 224 226
mp 225 158 158
intro 228
intro 229
mp 227 158 230
intro 231
dne 232
mp 157 233 158
mp 197 222 234
intro 235
mp 152 172 236
mp 132 158 237
intro 238
= 1 5
mp 224 158 158
intro 241
intro 242
mp 227 158 243
intro 244
dne 245
mp 156 246 158
refl 1
law 248
subst 240 1 39 247 249
+ 39 1
= 251 173
imp 252 77
all 253
imp 254 77
= 251 5
imp 256 77
all 257
imp 258 77
imp 178 259
imp 255 260
= 251 17
imp 262 77
all 263
imp 264 77
imp 91 259
imp 265 266
all 267
spec 108 39 158
spec 268 173 269
spec 261 5 270
spec 85 39 158
mp 255 271 272
mp 205 273 158
subst 169 39 1 250 274
mp 132 158 275
intro 276
mp 157 239 277
intro 278
dne 279
intro 280
gen 281
intro 282
intro 283
gen 284
gen 285
intro 286
imp 132 77
spec 150 1 158
spec 149 5 289
mp 288 290 158
mp 140 158 291
intro 292
dne 293
intro 294
gen 295
gen 296
mp 155 287 297
intro 298
imp 240 77
spec 143 1 158
spec 142 5 301
imp 104 77
imp 303 169
spec 134 5 158
spec 304 1 305
mp 128 306 158
mp 132 302 307
= 17 1
imp 309 104
spec 93 5 158
spec 310 1 311
subst 240 1 5 158 249
mp 87 312 313
mp 91 158 314
intro 315
mp 300 308 316
intro 317
gen 318
gen 319
mp 151 299 320
intro 321
= 160 17
imp 323 77
all 324
imp 325 77
spec 126 1 158
mp 120 327 158
s 183
+ 329 1
= 330 95
imp 331 77
all 332
imp 333 77
spec 332 1 158
+ 329 5
= 336 1
+ 95 5
= 1 95
+ 183 17
= 1 340
refl 338
law 342
subst 341 338 17 158 343
refl 17
law 345
subst 339 17 338 344 346
+ 183 1
= 336 348
= 1 17
refl 5
law 351
subst 350 5 121 158 352
+ 1 95
+ 39 354
+ 95 121
+ 183 6
= 1 357
= 357 1
+ 95 251
+ 39 5
+ 183 361
= 362 1
+ 39 96
+ 183 5
+ 39 365
= 366 251
+ 1 183
= 348 368
spec 15 95 158
spec 369 1 370
refl 364
law 372
subst 367 96 354 371 373
+ 183 251
+ 39 348
= 375 376
v n5
+ 378 8
+ 378 1
+ 5 380
= 379 381
all 382
spec 34 95 158
spec 383 39 384
spec 377 1 385
subst 363 364 355 374 386
= 357 348
= 6 1
+ 1 39
spec 15 1 158
spec 14 39 391
+ 5 39
= 1 393
= 393 1
+ 1 0
s 396
+ 5 0
s 398
= 399 121
add0 1
law 401
refl 397
law 403
subst 400 396 1 402 404
addS 1 0
law 406
subst 395 397 121 405 407
refl 390
law 409
subst 394 390 121 408 410
subst 389 390 251 392 411
refl 356
law 413
subst 388 121 251 412 414
subst 359 360 355 387 415
subst 358 356 355 416 414
+ 39 95
+ 418 1
+ 39 183
+ 420 5
= 421 1
+ 420 1
= 423 376
+ 361 1
+ 39 8
= 425 426
all 427
spec 23 39 158
spec 428 95 429
spec 424 1 430
subst 422 364 355 374 431
= 336 13
= 329 1
+ 95 39
spec 369 39 370
+ 183 39
= 1 437
= 437 1
+ 95 0
s 440
+ 183 0
s 442
= 443 121
add0 95
law 445
refl 441
law 447
subst 444 440 95 446 448
addS 95 0
law 450
subst 439 441 159 449 451
refl 435
law 453
subst 438 435 159 452 454
subst 434 435 418 436 455
refl 160
law 457
subst 433 159 418 456 458
subst 337 419 355 432 459
subst 337 355 356 417 460
subst 349 121 5 353 461
subst 337 338 17 347 462
mp 323 335 463
intro 464
mp 334 158 465
intro 466
gen 467
mp 124 328 468
intro 469
dne 470
mp 326 158 471
intro 472
= 17 5
= 95 1
= 95 96
subst 240 1 0 158 249
= 1 440
+ 17 0
add0 17
law 480
refl 479
law 482
subst 478 479 17 481 483
subst 476 0 1 477 484
subst 475 25 5 158 485
mp 474 158 486
intro 487
dne 488
mp 326 158 489
intro 490
mp 120 473 491
intro 492
dne 493
mp 326 158 494
intro 495
gen 496
mp 90 158 497
intro 498
dne 499
intro 500
intro 501
gen 502
gen 503
mp 144 322 504
intro 505
= 8 110
imp 507 77
all 508
imp 509 77
imp 152 510
all 511
imp 134 512
all 513
imp 80 77
= 8 0
imp 516 77
all 517
imp 518 77
imp 515 519
all 520
ind 134
spec 80 1 158
mp 80 158 523
intro 524
dne 525
intro 526
gen 527
mp 521 522 528
= 25 159
imp 530 77
all 531
imp 532 77
= 8 329
imp 534 77
all 535
imp 536 77
spec 117 1 158
spec 116 17 538
= 348 5
imp 540 77
all 541
imp 542 77
imp 543 77
= 8 183
imp 545 77
all 546
imp 547 77
imp 544 548
spec 549 1 158
= 330 5
imp 551 77
all 552
imp 553 77
= 330 6
imp 555 77
all 556
imp 557 77
imp 543 558
spec 117 17 158
spec 559 1 560
mp 104 561 158
subst 554 121 5 353 562
mp 326 158 563
intro 564
mp 303 550 565
mp 169 539 566
subst 537 121 5 353 567
mp 533 158 568
intro 569
gen 570
mp 124 328 571
intro 572
dne 573
mp 510 158 574
intro 575
= 8 159
imp 577 77
all 578
imp 579 77
spec 80 6 158
subst 580 0 1 477 581
mp 510 158 582
intro 583
mp 120 576 584
intro 585
dne 586
intro 587
gen 588
intro 589
gen 590
mp 514 529 591
mp 135 506 592
intro 593
= 121 0
imp 595 77
= 6 121
imp 597 77
all 598
imp 599 77
imp 596 600
imp 126 601
all 602
= 0 0
imp 604 77
= 0 121
imp 606 77
all 607
imp 608 77
imp 605 609
ind 126
refl 0
law 612
mp 604 158 613
intro 614
dne 615
intro 616
mp 610 611 617
= 121 121
spec 598 1 158
refl 121
law 621
mp 619 620 622
intro 623
intro 624
intro 625
gen 626
mp 603 618 627
mp 127 594 628
intro 629
= 160 110
imp 631 77
all 632
imp 633 77
spec 632 1 158
+ 159 5
= 636 121
= 1 338
refl 25
law 639
subst 638 25 5 158 640
subst 350 5 25 641 352
= 636 1
+ 1 17
+ 39 644
s 25
s 338
= 1 647
= 647 1
+ 644 39
+ 5 95
+ 651 39
= 652 1
+ 39 17
+ 1 654
+ 5 251
= 656 426
spec 34 1 158
spec 33 39 658
spec 657 17 659
+ 17 39
+ 1 661
+ 5 435
= 663 8
= 96 354
spec 15 17 158
spec 665 39 666
refl 662
law 668
subst 664 661 654 667 669
+ 651 1
+ 5 96
= 671 672
spec 23 1 158
spec 22 17 674
spec 673 39 675
subst 653 662 655 670 676
subst 653 655 645 660 677
s 644
= 1 652
+ 644 0
s 681
+ 651 0
s 683
= 684 121
add0 644
law 686
refl 682
law 688
subst 685 681 644 687 689
addS 644 0
law 691
subst 653 682 679 690 692
refl 650
law 694
subst 680 650 679 693 695
= 647 121
spec 665 1 666
refl 646
law 699
subst 697 25 644 698 700
subst 649 679 650 696 701
subst 649 650 645 678 702
subst 648 646 645 703 700
+ 654 1
+ 418 5
= 706 1
+ 39 25
+ 39 338
= 709 251
refl 708
law 711
subst 710 25 644 698 712
= 419 364
spec 428 17 429
spec 714 1 715
subst 707 708 645 713 716
= 636 13
= 159 1
= 1 435
= 435 1
s 479
= 441 121
refl 722
law 724
subst 723 479 17 481 725
addS 17 0
law 727
subst 721 722 110 726 728
refl 661
law 730
subst 720 661 110 729 731
subst 719 661 654 667 732
refl 111
law 734
subst 718 110 654 733 735
subst 643 705 645 717 736
subst 643 645 646 704 737
subst 637 25 5 642 738
mp 112 635 739
intro 740
mp 634 158 741
intro 742
gen 743
mp 90 158 744
intro 745
dne 746
intro 747
gen 748
gen 749
mp 118 630 750
intro 751
= 348 17
imp 753 77
all 754
imp 755 77
= 380 95
imp 757 77
all 758
imp 759 77
+ 183 8
= 761 17
spec 758 8 158
+ 378 18
= 764 1
= 1 365
refl 96
law 767
subst 766 96 17 158 768
subst 339 17 96 769 346
= 764 13
= 1 183
+ 378 17
= 1 773
refl 365
law 775
subst 774 365 95 158 776
refl 95
law 778
subst 772 95 365 777 779
+ 5 183
+ 1 781
+ 365 1
+ 773 5
= 1 784
= 784 1
+ 781 1
+ 17 378
+ 788 5
= 789 1
+ 5 368
+ 95 8
= 792 672
all 793
spec 34 5 158
spec 794 1 795
spec 32 183 796
+ 5 348
+ 378 5
+ 17 799
= 800 25
+ 1 378
= 380 802
spec 15 183 158
spec 803 1 804
refl 798
law 806
subst 801 348 368 805 807
+ 788 1
+ 17 380
= 809 810
+ 338 1
= 812 792
all 813
spec 23 5 158
spec 814 183 815
spec 811 1 816
subst 790 798 791 808 817
subst 790 791 782 797 818
= 784 13
spec 803 5 804
refl 783
law 822
subst 820 365 781 821 823
subst 786 787 782 819 824
subst 785 783 782 825 823
+ 183 13
+ 5 17
+ 378 828
= 829 1
+ 1 365
+ 5 773
= 832 8
refl 831
law 834
subst 833 365 781 821 835
v n6
+ 837 8
+ 837 1
+ 5 839
= 838 840
all 841
spec 34 183 158
spec 842 1 843
spec 382 5 844
subst 830 831 782 836 845
= 764 380
= 25 644
spec 15 5 158
spec 848 1 849
refl 761
law 851
subst 847 8 13 850 852
subst 765 827 782 846 853
subst 765 782 783 826 854
subst 771 365 95 780 855
subst 765 96 17 770 856
mp 762 763 857
intro 858
mp 760 158 859
intro 860
gen 861
mp 99 158 862
intro 863
dne 864
mp 756 158 865
intro 866
gen 867
mp 99 158 868
intro 869
dne 870
intro 871
intro 872
gen 873
gen 874
gen 875
mp 109 752 876
intro 877
= 398 1
spec 89 0 158
= 479 1
add0 5
law 882
subst 881 5 1 158 883
mp 879 880 884
intro 885
intro 886
gen 887
gen 888
mp 94 878 889
intro 890
= 390 121
spec 83 39 158
= 1 6
subst 894 121 251 412 622
subst 395 251 121 895 392
mp 892 893 896
intro 897
gen 898
mp 86 891 899
intro 900
spec 78 1 158
spec 3 1 158
mp 3 902 903
intro 904
gen 905
mp 81 901 906
intro 907
* 57 121
* 5 121
* 17 910
= 909 911
imp 72 912
all 913
* 47 0
* 1 0
* 5 916
= 915 917
ind 72
* 57 0
= 920 1
= 0 1
* 5 0
* 17 0
= 924 58
= 1 923
mul0 1
law 927
refl 916
law 929
subst 926 916 0 928 930
refl 923
law 932
subst 925 0 916 931 933
= 1 924
mul0 5
law 936
subst 935 923 0 937 933
subst 922 923 917 934 938
mul0 47
law 940
subst 921 0 917 939 941
mp 918 919 942
* 95 17
* 944 6
= 945 1
+ 70 57
* 944 5
+ 948 944
= 949 1
+ 71 57
* 95 57
+ 952 944
= 953 1
+ 47 5
* 17 955
+ 57 17
* 95 957
* 95 1
= 958 959
* 17 6
= 1 961
mulS 5 1
law 963
refl 910
law 965
subst 962 910 955 964 966
refl 956
law 968
subst 960 955 910 967 969
= 1 958
+ 57 1
* 95 972
+ 952 959
= 973 974
* 183 8
* 183 5
* 183 1
+ 977 978
= 976 979
all 980
spec 62 17 158
spec 981 47 982
spec 975 5 983
subst 971 956 951 984 969
subst 954 956 911 970 985
+ 1 944
= 949 987
refl 947
law 989
subst 988 70 71 158 990
subst 950 951 911 986 991
mulS 57 1
law 993
subst 946 947 911 992 994
intro 995
gen 996
mp 914 943 997
gen 998
gen 999
mp 75 908 1000
intro 1001
+ 95 17
* 1003 5
= 1004 1
* 1 18
* 5 1003
= 1007 1
* 1 17
+ 1009 52
* 5 95
* 5 17
+ 1011 1012
= 1013 1
+ 58 52
* 95 5
+ 1016 1012
+ 1016 1
= 1017 1018
spec 54 1 158
spec 53 5 1020
refl 1015
law 1022
subst 1019 52 47 1021 1023
+ 1 1012
= 1013 1025
spec 53 17 1020
refl 1010
law 1028
subst 1026 1009 58 1027 1029
subst 1014 1015 65 1024 1030
* 5 96
+ 1011 47
= 1032 1033
spec 62 1 158
spec 61 17 1035
spec 1034 5 1036
subst 1008 1010 65 1031 1037
* 1003 1
* 1 1003
= 1039 1040
spec 54 18 158
spec 1041 1 1042
subst 1005 1006 65 1038 1043
gen 1044
gen 1045
gen 1046
mp 69 1002 1047
intro 1048
+ 5 121
* 17 1050
* 17 121
+ 57 1052
= 1051 1053
imp 60 1054
all 1055
* 5 396
+ 47 923
= 1057 1058
ind 60
* 17 398
= 1061 1
= 57 1
+ 47 0
+ 57 0
= 1065 972
refl 1064
law 1067
subst 1066 0 923 938 1068
= 1 1065
add0 47
law 1071
subst 1070 1064 47 1072 1068
subst 1063 1064 1058 1069 1073
= 1061 58
refl 1057
law 1076
subst 1075 396 1 402 1077
subst 1062 47 1058 1074 1078
mp 1059 1060 1079
+ 17 6
* 95 1081
= 1082 1
* 17 9
s 18
* 95 1085
= 1086 1
+ 56 17
* 95 18
+ 1089 95
= 1090 1
+ 59 17
+ 944 1016
+ 1093 95
= 1094 1
+ 58 17
+ 57 1096
+ 1016 95
+ 944 1098
+ 944 1
= 1099 1100
* 95 6
= 1 1102
mulS 17 1
law 1104
refl 1052
law 1106
subst 1103 1052 1096 1105 1107
refl 1097
law 1109
subst 1101 1096 1052 1108 1110
+ 1093 1
+ 944 1018
= 1112 1113
* 183 95
+ 1115 5
+ 1116 1
+ 1115 8
= 1117 1118
all 1119
spec 23 57 158
spec 1120 58 1121
spec 1114 17 1122
subst 1095 1097 1053 1111 1123
= 1090 354
refl 1088
law 1126
subst 1125 56 59 158 1127
subst 1091 1092 1053 1124 1128
mulS 17 8
law 1130
subst 1087 1088 1053 1129 1131
= 1082 959
addS 5 1
law 1134
refl 1051
law 1136
subst 1133 1050 9 1135 1137
subst 1083 1084 1053 1132 1138
intro 1139
gen 1140
mp 1056 1080 1141
gen 1142
gen 1143
mp 63 1049 1144
intro 1145
* 121 5
= 910 1147
imp 53 1148
all 1149
= 916 36
ind 53
= 923 1
* 0 5
= 1 1154
spec 37 1 158
refl 36
law 1157
subst 1155 36 0 1156 1158
subst 1153 0 36 1159 928
mp 1151 1152 1160
= 961 1
= 957 1
+ 52 5
* 6 17
= 1 1165
spec 50 1 158
spec 49 5 1167
refl 1147
law 1169
subst 1166 1147 1164 1168 1170
= 957 644
refl 955
law 1173
subst 1172 47 52 158 1174
subst 1163 1164 1147 1171 1175
subst 1162 955 1147 1176 964
intro 1177
gen 1178
mp 1150 1161 1179
gen 1180
mp 55 1146 1181
intro 1182
* 6 121
+ 910 121
= 1184 1185
imp 49 1186
all 1187
* 121 0
+ 916 0
= 1189 1190
ind 49
* 6 0
= 1193 1
+ 923 0
= 1 1195
add0 916
law 1197
refl 1190
law 1199
subst 1196 1190 916 1198 1200
subst 922 916 1190 1201 931
mul0 121
law 1203
subst 1194 0 1190 1202 1204
mp 1191 1192 1205
* 110 6
= 1207 1
+ 46 6
* 110 5
+ 1210 110
= 1211 1
+ 48 6
+ 57 5
+ 1214 110
= 1215 1
+ 48 5
s 1217
+ 1214 17
s 1219
= 1220 1
+ 955 1
s 1222
+ 957 5
s 1224
= 1225 1
+ 955 121
+ 957 6
+ 1 6
= 1228 1229
refl 1227
law 1231
subst 1230 955 910 967 1232
= 1 1228
addS 955 1
law 1235
subst 1234 1227 1223 1236 1232
subst 1226 1227 1185 1233 1237
= 1220 121
+ 1214 1
+ 972 5
= 1240 1241
+ 944 5
+ 1243 1
+ 1100 5
= 1244 1245
all 1246
spec 29 47 158
spec 1247 1 1248
spec 1242 5 1249
refl 1218
law 1251
subst 1239 1217 1222 1250 1252
subst 1221 1223 1185 1238 1253
addS 48 5
law 1255
subst 1216 1218 1185 1254 1256
+ 1 110
= 1211 1258
refl 1209
law 1260
subst 1259 46 48 158 1261
subst 1212 1213 1185 1257 1262
mulS 6 1
law 1264
subst 1208 1209 1185 1263 1265
intro 1266
gen 1267
mp 1188 1206 1268
gen 1269
mp 51 1183 1270
intro 1271
* 39 121
= 1273 121
imp 44 1274
all 1275
* 39 0
= 1277 0
ind 44
mul0 39
law 1280
mp 1278 1279 1281
* 39 6
= 1283 1
+ 43 39
* 39 5
+ 1286 39
= 1287 1
+ 43 0
s 1289
+ 1286 0
s 1291
= 1292 1
s 43
s 1286
= 1295 121
refl 1294
law 1297
subst 1296 43 1 158 1298
= 1292 121
add0 43
law 1301
refl 1290
law 1303
subst 1300 1289 43 1302 1304
subst 1293 1294 121 1299 1305
addS 43 0
law 1307
subst 1288 1290 121 1306 1308
mulS 39 1
law 1310
subst 1284 1285 121 1309 1311
intro 1312
gen 1313
mp 1276 1282 1314
mp 45 1272 1315
intro 1316
* 5 39
= 1318 1
+ 916 1
+ 923 5
= 1321 1
= 1321 13
refl 1320
law 1324
subst 1323 916 0 928 1325
subst 1322 2 1 903 1326
mulS 1 0
law 1328
subst 1319 1320 1 1327 1329
gen 1330
mp 42 1317 1331
intro 1332
* 0 121
= 1334 0
imp 37 1335
all 1336
* 0 0
= 1338 0
ind 37
mul0 0
law 1341
mp 1339 1340 1342
* 0 6
= 1344 1
+ 36 0
+ 1154 0
= 1347 1
add0 36
law 1349
subst 1348 36 0 158 1350
mulS 0 1
law 1352
subst 1345 1346 0 1351 1353
intro 1354
gen 1355
mp 1337 1343 1356
mp 38 1333 1357
intro 1358
+ 95 18
= 1360 1
+ 1003 5
= 1362 1
+ 828 1
+ 17 95
+ 1365 1
+ 17 96
= 1366 1367
spec 814 17 815
spec 1368 1 1369
= 1362 13
spec 665 5 666
refl 19
law 1373
subst 1371 18 828 1372 1374
subst 1363 1364 31 1370 1375
= 1 1362
+ 1003 1
+ 95 25
= 1378 1379
= 783 761
all 1381
spec 23 17 158
spec 1382 5 1383
spec 1380 1 1384
subst 1377 19 20 1385 1374
subst 1361 19 31 1376 1386
gen 1387
gen 1388
gen 1389
mp 35 1359 1390
intro 1391
+ 17 13
+ 338 17
= 1 1394
spec 1382 1 1383
spec 813 5 1396
refl 26
law 1398
subst 1395 26 1393 1397 1399
= 1360 96
refl 20
law 1402
subst 1401 8 13 850 1403
subst 1361 1393 26 1400 1404
subst 1363 20 26 1405 1385
gen 1406
gen 1407
gen 1408
mp 30 1392 1409
intro 1410
+ 18 121
+ 17 1050
= 1412 1413
imp 21 1414
all 1415
+ 8 0
+ 5 396
= 1417 1418
ind 21
+ 18 0
= 1421 1
= 18 25
= 1 398
refl 396
law 1425
subst 1424 396 1 402 1426
refl 8
law 1428
subst 1423 1 396 1427 1429
add0 8
law 1431
subst 1422 8 1418 1430 1432
mp 1419 1420 1433
+ 1003 6
= 1435 1
s 19
s 1362
= 1438 1
s 20
s 1360
= 1441 1
+ 17 9
+ 95 1085
= 1444 96
= 1 1081
refl 1050
law 1447
subst 1446 1050 9 1135 1448
refl 1443
law 1450
subst 1445 9 1050 1449 1451
= 1 1444
addS 17 8
law 1454
subst 1453 1443 1440 1455 1451
subst 1442 1443 1413 1452 1456
= 1438 121
refl 1437
law 1459
subst 1458 19 20 158 1460
subst 1439 1440 1413 1457 1461
addS 18 1
law 1463
subst 1436 1437 1413 1462 1464
intro 1465
gen 1466
mp 1416 1434 1467
gen 1468
gen 1469
mp 24 1411 1470
intro 1471
+ 121 5
= 1050 1473
imp 14 1474
all 1475
= 396 2
ind 14
+ 0 5
= 1 1479
refl 2
law 1481
subst 1480 2 1 903 1482
subst 879 1 2 1483 402
mp 1477 1478 1484
= 1081 1
= 1085 1
s 13
+ 6 17
= 1 1489
spec 11 1 158
spec 10 5 1491
refl 1473
law 1493
subst 1490 1473 1488 1492 1494
= 1085 121
refl 9
law 1497
subst 1496 8 13 158 1498
subst 1487 1488 1473 1495 1499
subst 1486 9 1473 1500 1135
intro 1501
gen 1502
mp 1476 1485 1503
gen 1504
mp 16 1472 1505
intro 1506
+ 6 121
s 1050
= 1508 1509
imp 10 1510
all 1511
+ 121 0
= 1513 397
ind 10
+ 6 0
= 1516 1
subst 597 1 396 1427 622
add0 121
law 1519
subst 1517 121 397 1518 1520
mp 1514 1515 1521
+ 110 6
= 1523 1
s 7
+ 110 5
s 1526
= 1527 1
s 9
s 1085
= 1530 121
refl 1529
law 1532
subst 1531 9 1050 1449 1533
= 1527 121
refl 1525
law 1536
subst 1535 7 9 158 1537
subst 1528 1529 1509 1534 1538
addS 6 1
law 1540
subst 1524 1525 1509 1539 1541
intro 1542
gen 1543
mp 1512 1522 1544
gen 1545
mp 12 1507 1546
intro 1547
+ 0 121
= 1549 121
imp 3 1550
all 1551
+ 0 0
= 1553 0
ind 3
add0 0
law 1556
mp 1554 1555 1557
+ 0 6
= 1559 1
s 2
s 1479
= 1562 121
refl 1561
law 1564
subst 1563 2 1 158 1565
addS 0 1
law 1567
subst 1560 1561 121 1566 1568
intro 1569
gen 1570
mp 1552 1558 1571
mp 4 1548 1572"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → (∀ n2 : Nat, (((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n3) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∀ n2 : Nat, ((((n0 = (Nat.succ 0)) → (n2 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n3)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → False)))))))) → (∃ n3 : Nat, ((n2 + n3) = n1)))))))) :=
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
