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
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
= 4 1
= 2 1
imp 10 11
imp 10 6
s 1
+ 14 2
= 15 4
imp 16 6
all 17
imp 18 6
* 4 2
v n2
= 20 21
imp 22 6
all 23
imp 24 6
s 4
+ 26 2
= 27 21
imp 28 6
all 29
imp 30 6
v n3
= 20 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 31 37
imp 19 38
all 39
imp 40 6
imp 25 41
imp 42 6
imp 43 6
imp 19 44
imp 45 6
imp 13 46
imp 47 6
imp 12 48
imp 49 6
+ 4 2
= 51 21
imp 52 6
all 53
imp 54 6
imp 50 55
all 56
imp 9 57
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
= 47 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 2 5
imp 82 77
all 83
imp 84 77
all 85
= 8 6
imp 87 77
all 88
imp 89 77
all 90
= 5 1
= 25 5
imp 93 77
all 94
imp 95 77
imp 92 96
all 97
all 98
v n3
+ 100 1
= 101 17
imp 102 77
all 103
imp 104 77
= 101 5
imp 106 77
all 107
imp 108 77
imp 96 109
imp 105 110
all 111
all 112
all 113
s 17
+ 115 1
= 116 6
imp 117 77
all 118
imp 119 77
imp 96 120
all 121
all 122
= 1 0
imp 124 77
s 1
= 5 126
imp 127 77
all 128
imp 129 77
imp 125 130
all 131
imp 96 77
= 8 17
imp 134 77
all 135
imp 136 77
imp 133 137
all 138
all 139
imp 92 77
= 116 5
imp 142 77
all 143
imp 144 77
imp 141 145
imp 96 146
all 147
all 148
= 7 17
imp 150 77
all 151
imp 152 77
imp 133 153
all 154
all 155
imp 145 77
imp 157 137
all 158
all 159
s 39
+ 161 1
= 162 5
imp 163 77
all 164
imp 165 77
= 47 17
imp 167 77
all 168
imp 169 77
= 17 39
= 1 39
imp 171 172
imp 171 77
= 47 100
imp 175 77
all 176
imp 177 77
v n4
= 47 179
imp 180 77
all 181
imp 182 77
imp 183 77
imp 153 184
imp 166 185
all 186
imp 187 77
imp 178 188
imp 189 77
imp 190 77
imp 166 191
imp 192 77
imp 174 193
imp 194 77
imp 173 195
imp 196 77
imp 197 137
all 198
imp 170 199
imp 166 200
all 201
all 202
= 5 39
imp 204 77
hyp
imp 204 172
imp 178 77
imp 153 208
imp 166 209
all 210
imp 211 77
imp 170 212
imp 213 77
imp 214 77
imp 166 215
imp 216 77
imp 205 217
imp 218 77
imp 207 219
imp 220 77
= 8 100
imp 222 77
all 223
imp 224 77
imp 197 225
= 58 17
imp 227 77
all 228
imp 229 77
= 162 17
imp 231 77
all 232
imp 233 77
= 100 39
imp 235 172
imp 235 77
v n5
= 47 238
imp 239 77
all 240
imp 241 77
imp 242 77
imp 153 243
imp 166 244
all 245
imp 246 77
imp 183 247
imp 248 77
imp 249 77
imp 166 250
imp 251 77
imp 237 252
imp 253 77
imp 236 254
imp 255 77
imp 256 137
all 257
imp 178 258
imp 166 259
spec 202 5 206
spec 260 5 261
= 39 5
imp 263 77
+ 39 1
= 265 17
imp 266 77
all 267
imp 268 77
= 265 5
imp 270 77
all 271
imp 272 77
= 39 1
imp 274 77
imp 275 166
imp 273 276
spec 148 39 206
spec 277 5 278
mp 269 279 206
refl 39
law 281
subst 172 39 5 206 282
mp 204 206 283
intro 284
mp 264 280 285
mp 234 262 286
spec 80 5 206
mp 230 287 288
spec 226 1 289
mp 221 290 206
mp 137 206 291
intro 292
= 1 17
refl 5
law 295
subst 294 5 39 206 296
spec 98 1 206
spec 97 39 298
mp 207 206 206
intro 300
intro 301
mp 220 206 302
intro 303
dne 304
mp 204 305 206
mp 172 299 306
subst 96 39 5 297 307
mp 137 206 308
intro 309
mp 205 293 310
intro 311
dne 312
intro 313
gen 314
intro 315
gen 316
intro 317
s 100
+ 319 1
= 320 5
imp 321 77
all 322
imp 323 77
imp 324 77
imp 325 225
spec 159 5 206
spec 326 1 327
= 58 100
imp 329 77
all 330
imp 331 77
mp 190 206 206
intro 333
intro 334
mp 192 206 335
intro 336
dne 337
mp 187 206 206
intro 339
intro 340
mp 189 338 341
intro 342
dne 343
spec 186 5 344
mp 234 345 206
mp 145 346 206
mp 332 347 206
intro 348
mp 194 206 206
intro 350
intro 351
mp 196 206 352
intro 353
dne 354
mp 174 355 206
mp 193 349 356
intro 357
mp 157 328 358
mp 137 206 359
intro 360
= 1 5
mp 173 206 206
intro 363
intro 364
mp 196 206 365
intro 366
dne 367
mp 171 368 206
refl 1
law 370
subst 362 1 39 369 371
= 265 161
imp 373 77
all 374
imp 375 77
imp 166 273
imp 376 377
imp 96 273
imp 269 379
all 380
spec 113 39 206
spec 381 161 382
spec 378 5 383
spec 90 39 206
mp 376 384 385
mp 234 386 206
subst 225 39 1 372 387
mp 137 206 388
intro 389
mp 174 361 390
intro 391
dne 392
intro 393
gen 394
intro 395
intro 396
gen 397
gen 398
mp 203 318 399
intro 400
imp 137 77
spec 155 1 206
spec 154 5 403
mp 402 404 206
mp 145 206 405
intro 406
dne 407
intro 408
gen 409
gen 410
mp 160 401 411
intro 412
imp 362 77
spec 148 1 206
spec 147 5 415
imp 109 77
imp 417 225
spec 139 5 206
spec 418 1 419
mp 133 420 206
mp 137 416 421
= 17 1
imp 423 109
spec 98 5 206
spec 424 1 425
subst 362 1 5 206 371
mp 92 426 427
mp 96 206 428
intro 429
mp 414 422 430
intro 431
gen 432
gen 433
mp 156 413 434
intro 435
= 320 17
imp 437 77
all 438
imp 439 77
spec 131 1 206
mp 125 441 206
s 179
+ 443 1
= 444 100
imp 445 77
all 446
imp 447 77
spec 446 1 206
+ 443 5
= 450 1
+ 100 5
= 1 100
+ 179 17
= 1 454
refl 452
law 456
subst 455 452 17 206 457
refl 17
law 459
subst 453 17 452 458 460
+ 179 1
= 450 462
subst 294 5 126 206 296
+ 1 100
+ 39 465
+ 100 126
+ 179 6
= 1 468
= 468 1
+ 100 265
+ 39 5
+ 179 472
= 473 1
+ 39 101
+ 179 5
+ 39 476
= 477 265
+ 1 179
= 462 479
spec 15 100 206
spec 480 1 481
refl 475
law 483
subst 478 101 465 482 484
+ 179 265
+ 39 462
= 486 487
+ 238 8
+ 238 1
+ 5 490
= 489 491
all 492
spec 34 100 206
spec 493 39 494
spec 488 1 495
subst 474 475 466 485 496
= 468 462
= 6 1
+ 1 39
spec 15 1 206
spec 14 39 501
+ 5 39
= 1 503
= 503 1
+ 1 0
s 506
+ 5 0
s 508
= 509 126
add0 1
law 511
refl 507
law 513
subst 510 506 1 512 514
addS 1 0
law 516
subst 505 507 126 515 517
refl 500
law 519
subst 504 500 126 518 520
subst 499 500 265 502 521
refl 467
law 523
subst 498 126 265 522 524
subst 470 471 466 497 525
subst 469 467 466 526 524
+ 39 100
+ 528 1
+ 39 179
+ 530 5
= 531 1
+ 530 1
= 533 487
+ 472 1
+ 39 8
= 535 536
all 537
spec 23 39 206
spec 538 100 539
spec 534 1 540
subst 532 475 466 485 541
= 450 13
= 443 1
+ 100 39
spec 480 39 481
+ 179 39
= 1 547
= 547 1
+ 100 0
s 550
+ 179 0
s 552
= 553 126
add0 100
law 555
refl 551
law 557
subst 554 550 100 556 558
addS 100 0
law 560
subst 549 551 319 559 561
refl 545
law 563
subst 548 545 319 562 564
subst 544 545 528 546 565
refl 320
law 567
subst 543 319 528 566 568
subst 451 529 466 542 569
subst 451 466 467 527 570
subst 463 126 5 464 571
subst 451 452 17 461 572
mp 437 449 573
intro 574
mp 448 206 575
intro 576
gen 577
mp 129 442 578
intro 579
dne 580
mp 440 206 581
intro 582
= 17 5
= 100 1
= 100 101
subst 362 1 0 206 371
= 1 550
+ 17 0
add0 17
law 590
refl 589
law 592
subst 588 589 17 591 593
subst 586 0 1 587 594
subst 585 25 5 206 595
mp 584 206 596
intro 597
dne 598
mp 440 206 599
intro 600
mp 125 583 601
intro 602
dne 603
mp 440 206 604
intro 605
gen 606
mp 95 206 607
intro 608
dne 609
intro 610
intro 611
gen 612
gen 613
mp 149 436 614
intro 615
= 8 115
imp 617 77
all 618
imp 619 77
imp 157 620
all 621
imp 139 622
all 623
imp 85 77
= 8 0
imp 626 77
all 627
imp 628 77
imp 625 629
all 630
ind 139
spec 85 1 206
mp 85 206 633
intro 634
dne 635
intro 636
gen 637
mp 631 632 638
= 25 319
imp 640 77
all 641
imp 642 77
= 8 443
imp 644 77
all 645
imp 646 77
spec 122 1 206
spec 121 17 648
= 462 5
imp 650 77
all 651
imp 652 77
imp 653 77
= 8 179
imp 655 77
all 656
imp 657 77
imp 654 658
spec 659 1 206
= 444 5
imp 661 77
all 662
imp 663 77
= 444 6
imp 665 77
all 666
imp 667 77
imp 653 668
spec 122 17 206
spec 669 1 670
mp 109 671 206
subst 664 126 5 464 672
mp 440 206 673
intro 674
mp 417 660 675
mp 225 649 676
subst 647 126 5 464 677
mp 643 206 678
intro 679
gen 680
mp 129 442 681
intro 682
dne 683
mp 620 206 684
intro 685
= 8 319
imp 687 77
all 688
imp 689 77
spec 85 6 206
subst 690 0 1 587 691
mp 620 206 692
intro 693
mp 125 686 694
intro 695
dne 696
intro 697
gen 698
intro 699
gen 700
mp 624 639 701
mp 140 616 702
intro 703
= 126 0
imp 705 77
= 6 126
imp 707 77
all 708
imp 709 77
imp 706 710
imp 131 711
all 712
= 0 0
imp 714 77
= 0 126
imp 716 77
all 717
imp 718 77
imp 715 719
ind 131
refl 0
law 722
mp 714 206 723
intro 724
dne 725
intro 726
mp 720 721 727
= 126 126
spec 708 1 206
refl 126
law 731
mp 729 730 732
intro 733
intro 734
intro 735
gen 736
mp 713 728 737
mp 132 704 738
intro 739
= 320 115
imp 741 77
all 742
imp 743 77
spec 742 1 206
+ 319 5
= 746 126
= 1 452
refl 25
law 749
subst 748 25 5 206 750
subst 294 5 25 751 296
= 746 1
+ 1 17
+ 39 754
s 25
s 452
= 1 757
= 757 1
+ 754 39
+ 5 100
+ 761 39
= 762 1
+ 39 17
+ 1 764
+ 5 265
= 766 536
spec 34 1 206
spec 33 39 768
spec 767 17 769
+ 17 39
+ 1 771
+ 5 545
= 773 8
= 101 465
spec 15 17 206
spec 775 39 776
refl 772
law 778
subst 774 771 764 777 779
+ 761 1
+ 5 101
= 781 782
spec 23 1 206
spec 22 17 784
spec 783 39 785
subst 763 772 765 780 786
subst 763 765 755 770 787
s 754
= 1 762
+ 754 0
s 791
+ 761 0
s 793
= 794 126
add0 754
law 796
refl 792
law 798
subst 795 791 754 797 799
addS 754 0
law 801
subst 763 792 789 800 802
refl 760
law 804
subst 790 760 789 803 805
= 757 126
spec 775 1 776
refl 756
law 809
subst 807 25 754 808 810
subst 759 789 760 806 811
subst 759 760 755 788 812
subst 758 756 755 813 810
+ 764 1
+ 528 5
= 816 1
+ 39 25
+ 39 452
= 819 265
refl 818
law 821
subst 820 25 754 808 822
= 529 475
spec 538 17 539
spec 824 1 825
subst 817 818 755 823 826
= 746 13
= 319 1
= 1 545
= 545 1
s 589
= 551 126
refl 832
law 834
subst 833 589 17 591 835
addS 17 0
law 837
subst 831 832 115 836 838
refl 771
law 840
subst 830 771 115 839 841
subst 829 771 764 777 842
refl 116
law 844
subst 828 115 764 843 845
subst 753 815 755 827 846
subst 753 755 756 814 847
subst 747 25 5 752 848
mp 117 745 849
intro 850
mp 744 206 851
intro 852
gen 853
mp 95 206 854
intro 855
dne 856
intro 857
gen 858
gen 859
mp 123 740 860
intro 861
= 462 17
imp 863 77
all 864
imp 865 77
= 490 100
imp 867 77
all 868
imp 869 77
+ 179 8
= 871 17
spec 868 8 206
+ 238 18
= 874 1
= 1 476
refl 101
law 877
subst 876 101 17 206 878
subst 453 17 101 879 460
= 874 13
= 1 179
+ 238 17
= 1 883
refl 476
law 885
subst 884 476 100 206 886
refl 100
law 888
subst 882 100 476 887 889
+ 5 179
+ 1 891
+ 476 1
+ 883 5
= 1 894
= 894 1
+ 891 1
+ 17 238
+ 898 5
= 899 1
+ 5 479
+ 100 8
= 902 782
all 903
spec 34 5 206
spec 904 1 905
spec 32 179 906
+ 5 462
+ 238 5
+ 17 909
= 910 25
+ 1 238
= 490 912
spec 15 179 206
spec 913 1 914
refl 908
law 916
subst 911 462 479 915 917
+ 898 1
+ 17 490
= 919 920
+ 452 1
= 922 902
all 923
spec 23 5 206
spec 924 179 925
spec 921 1 926
subst 900 908 901 918 927
subst 900 901 892 907 928
= 894 13
spec 913 5 914
refl 893
law 932
subst 930 476 891 931 933
subst 896 897 892 929 934
subst 895 893 892 935 933
+ 179 13
+ 5 17
+ 238 938
= 939 1
+ 1 476
+ 5 883
= 942 8
refl 941
law 944
subst 943 476 891 931 945
v n6
+ 947 8
+ 947 1
+ 5 949
= 948 950
all 951
spec 34 179 206
spec 952 1 953
spec 492 5 954
subst 940 941 892 946 955
= 874 490
= 25 754
spec 15 5 206
spec 958 1 959
refl 871
law 961
subst 957 8 13 960 962
subst 875 937 892 956 963
subst 875 892 893 936 964
subst 881 476 100 890 965
subst 875 101 17 880 966
mp 872 873 967
intro 968
mp 870 206 969
intro 970
gen 971
mp 104 206 972
intro 973
dne 974
mp 866 206 975
intro 976
gen 977
mp 104 206 978
intro 979
dne 980
intro 981
intro 982
gen 983
gen 984
gen 985
mp 114 862 986
intro 987
= 508 1
spec 94 0 206
= 589 1
add0 5
law 992
subst 991 5 1 206 993
mp 989 990 994
intro 995
intro 996
gen 997
gen 998
mp 99 988 999
intro 1000
= 500 126
spec 88 39 206
= 1 6
subst 1004 126 265 522 732
subst 505 265 126 1005 502
mp 1002 1003 1006
intro 1007
gen 1008
mp 91 1001 1009
intro 1010
spec 83 1 206
spec 3 1 206
mp 3 1012 1013
intro 1014
gen 1015
mp 86 1011 1016
intro 1017
spec 78 39 206
spec 41 1 206
mp 41 1019 1020
intro 1021
gen 1022
mp 81 1018 1023
intro 1024
* 57 126
* 5 126
* 17 1027
= 1026 1028
imp 72 1029
all 1030
* 47 0
* 1 0
* 5 1033
= 1032 1034
ind 72
* 57 0
= 1037 1
= 0 1
* 5 0
* 17 0
= 1041 58
= 1 1040
mul0 1
law 1044
refl 1033
law 1046
subst 1043 1033 0 1045 1047
refl 1040
law 1049
subst 1042 0 1033 1048 1050
= 1 1041
mul0 5
law 1053
subst 1052 1040 0 1054 1050
subst 1039 1040 1034 1051 1055
mul0 47
law 1057
subst 1038 0 1034 1056 1058
mp 1035 1036 1059
* 100 17
* 1061 6
= 1062 1
+ 70 57
* 1061 5
+ 1065 1061
= 1066 1
+ 71 57
* 100 57
+ 1069 1061
= 1070 1
+ 47 5
* 17 1072
+ 57 17
* 100 1074
* 100 1
= 1075 1076
* 17 6
= 1 1078
mulS 5 1
law 1080
refl 1027
law 1082
subst 1079 1027 1072 1081 1083
refl 1073
law 1085
subst 1077 1072 1027 1084 1086
= 1 1075
+ 57 1
* 100 1089
+ 1069 1076
= 1090 1091
* 179 8
* 179 5
* 179 1
+ 1094 1095
= 1093 1096
all 1097
spec 62 17 206
spec 1098 47 1099
spec 1092 5 1100
subst 1088 1073 1068 1101 1086
subst 1071 1073 1028 1087 1102
+ 1 1061
= 1066 1104
refl 1064
law 1106
subst 1105 70 71 206 1107
subst 1067 1068 1028 1103 1108
mulS 57 1
law 1110
subst 1063 1064 1028 1109 1111
intro 1112
gen 1113
mp 1031 1060 1114
gen 1115
gen 1116
mp 75 1025 1117
intro 1118
+ 100 17
* 1120 5
= 1121 1
* 1 18
* 5 1120
= 1124 1
* 1 17
+ 1126 52
* 5 100
* 5 17
+ 1128 1129
= 1130 1
+ 58 52
* 100 5
+ 1133 1129
+ 1133 1
= 1134 1135
spec 54 1 206
spec 53 5 1137
refl 1132
law 1139
subst 1136 52 47 1138 1140
+ 1 1129
= 1130 1142
spec 53 17 1137
refl 1127
law 1145
subst 1143 1126 58 1144 1146
subst 1131 1132 65 1141 1147
* 5 101
+ 1128 47
= 1149 1150
spec 62 1 206
spec 61 17 1152
spec 1151 5 1153
subst 1125 1127 65 1148 1154
* 1120 1
* 1 1120
= 1156 1157
spec 54 18 206
spec 1158 1 1159
subst 1122 1123 65 1155 1160
gen 1161
gen 1162
gen 1163
mp 69 1119 1164
intro 1165
+ 5 126
* 17 1167
* 17 126
+ 57 1169
= 1168 1170
imp 60 1171
all 1172
* 5 506
+ 47 1040
= 1174 1175
ind 60
* 17 508
= 1178 1
= 57 1
+ 47 0
+ 57 0
= 1182 1089
refl 1181
law 1184
subst 1183 0 1040 1055 1185
= 1 1182
add0 47
law 1188
subst 1187 1181 47 1189 1185
subst 1180 1181 1175 1186 1190
= 1178 58
refl 1174
law 1193
subst 1192 506 1 512 1194
subst 1179 47 1175 1191 1195
mp 1176 1177 1196
+ 17 6
* 100 1198
= 1199 1
* 17 9
s 18
* 100 1202
= 1203 1
+ 56 17
* 100 18
+ 1206 100
= 1207 1
+ 59 17
+ 1061 1133
+ 1210 100
= 1211 1
+ 58 17
+ 57 1213
+ 1133 100
+ 1061 1215
+ 1061 1
= 1216 1217
* 100 6
= 1 1219
mulS 17 1
law 1221
refl 1169
law 1223
subst 1220 1169 1213 1222 1224
refl 1214
law 1226
subst 1218 1213 1169 1225 1227
+ 1210 1
+ 1061 1135
= 1229 1230
* 179 100
+ 1232 5
+ 1233 1
+ 1232 8
= 1234 1235
all 1236
spec 23 57 206
spec 1237 58 1238
spec 1231 17 1239
subst 1212 1214 1170 1228 1240
= 1207 465
refl 1205
law 1243
subst 1242 56 59 206 1244
subst 1208 1209 1170 1241 1245
mulS 17 8
law 1247
subst 1204 1205 1170 1246 1248
= 1199 1076
addS 5 1
law 1251
refl 1168
law 1253
subst 1250 1167 9 1252 1254
subst 1200 1201 1170 1249 1255
intro 1256
gen 1257
mp 1173 1197 1258
gen 1259
gen 1260
mp 63 1166 1261
intro 1262
* 126 5
= 1027 1264
imp 53 1265
all 1266
= 1033 36
ind 53
= 1040 1
* 0 5
= 1 1271
spec 37 1 206
refl 36
law 1274
subst 1272 36 0 1273 1275
subst 1270 0 36 1276 1045
mp 1268 1269 1277
= 1078 1
= 1074 1
+ 52 5
* 6 17
= 1 1282
spec 50 1 206
spec 49 5 1284
refl 1264
law 1286
subst 1283 1264 1281 1285 1287
= 1074 754
refl 1072
law 1290
subst 1289 47 52 206 1291
subst 1280 1281 1264 1288 1292
subst 1279 1072 1264 1293 1081
intro 1294
gen 1295
mp 1267 1278 1296
gen 1297
mp 55 1263 1298
intro 1299
* 6 126
+ 1027 126
= 1301 1302
imp 49 1303
all 1304
* 126 0
+ 1033 0
= 1306 1307
ind 49
* 6 0
= 1310 1
+ 1040 0
= 1 1312
add0 1033
law 1314
refl 1307
law 1316
subst 1313 1307 1033 1315 1317
subst 1039 1033 1307 1318 1048
mul0 126
law 1320
subst 1311 0 1307 1319 1321
mp 1308 1309 1322
* 115 6
= 1324 1
+ 46 6
* 115 5
+ 1327 115
= 1328 1
+ 48 6
+ 57 5
+ 1331 115
= 1332 1
+ 48 5
s 1334
+ 1331 17
s 1336
= 1337 1
+ 1072 1
s 1339
+ 1074 5
s 1341
= 1342 1
+ 1072 126
+ 1074 6
+ 1 6
= 1345 1346
refl 1344
law 1348
subst 1347 1072 1027 1084 1349
= 1 1345
addS 1072 1
law 1352
subst 1351 1344 1340 1353 1349
subst 1343 1344 1302 1350 1354
= 1337 126
+ 1331 1
+ 1089 5
= 1357 1358
+ 1061 5
+ 1360 1
+ 1217 5
= 1361 1362
all 1363
spec 29 47 206
spec 1364 1 1365
spec 1359 5 1366
refl 1335
law 1368
subst 1356 1334 1339 1367 1369
subst 1338 1340 1302 1355 1370
addS 48 5
law 1372
subst 1333 1335 1302 1371 1373
+ 1 115
= 1328 1375
refl 1326
law 1377
subst 1376 46 48 206 1378
subst 1329 1330 1302 1374 1379
mulS 6 1
law 1381
subst 1325 1326 1302 1380 1382
intro 1383
gen 1384
mp 1305 1323 1385
gen 1386
mp 51 1300 1387
intro 1388
* 39 126
= 1390 126
imp 44 1391
all 1392
* 39 0
= 1394 0
ind 44
mul0 39
law 1397
mp 1395 1396 1398
* 39 6
= 1400 1
+ 43 39
* 39 5
+ 1403 39
= 1404 1
+ 43 0
s 1406
+ 1403 0
s 1408
= 1409 1
s 43
s 1403
= 1412 126
refl 1411
law 1414
subst 1413 43 1 206 1415
= 1409 126
add0 43
law 1418
refl 1407
law 1420
subst 1417 1406 43 1419 1421
subst 1410 1411 126 1416 1422
addS 43 0
law 1424
subst 1405 1407 126 1423 1425
mulS 39 1
law 1427
subst 1401 1402 126 1426 1428
intro 1429
gen 1430
mp 1393 1399 1431
mp 45 1389 1432
intro 1433
* 5 39
= 1435 1
+ 1033 1
+ 1040 5
= 1438 1
= 1438 13
refl 1437
law 1441
subst 1440 1033 0 1045 1442
subst 1439 2 1 1013 1443
mulS 1 0
law 1445
subst 1436 1437 1 1444 1446
gen 1447
mp 42 1434 1448
intro 1449
* 0 126
= 1451 0
imp 37 1452
all 1453
* 0 0
= 1455 0
ind 37
mul0 0
law 1458
mp 1456 1457 1459
* 0 6
= 1461 1
+ 36 0
+ 1271 0
= 1464 1
add0 36
law 1466
subst 1465 36 0 206 1467
mulS 0 1
law 1469
subst 1462 1463 0 1468 1470
intro 1471
gen 1472
mp 1454 1460 1473
mp 38 1450 1474
intro 1475
+ 100 18
= 1477 1
+ 1120 5
= 1479 1
+ 938 1
+ 17 100
+ 1482 1
+ 17 101
= 1483 1484
spec 924 17 925
spec 1485 1 1486
= 1479 13
spec 775 5 776
refl 19
law 1490
subst 1488 18 938 1489 1491
subst 1480 1481 31 1487 1492
= 1 1479
+ 1120 1
+ 100 25
= 1495 1496
= 893 871
all 1498
spec 23 17 206
spec 1499 5 1500
spec 1497 1 1501
subst 1494 19 20 1502 1491
subst 1478 19 31 1493 1503
gen 1504
gen 1505
gen 1506
mp 35 1476 1507
intro 1508
+ 17 13
+ 452 17
= 1 1511
spec 1499 1 1500
spec 923 5 1513
refl 26
law 1515
subst 1512 26 1510 1514 1516
= 1477 101
refl 20
law 1519
subst 1518 8 13 960 1520
subst 1478 1510 26 1517 1521
subst 1480 20 26 1522 1502
gen 1523
gen 1524
gen 1525
mp 30 1509 1526
intro 1527
+ 18 126
+ 17 1167
= 1529 1530
imp 21 1531
all 1532
+ 8 0
+ 5 506
= 1534 1535
ind 21
+ 18 0
= 1538 1
= 18 25
= 1 508
refl 506
law 1542
subst 1541 506 1 512 1543
refl 8
law 1545
subst 1540 1 506 1544 1546
add0 8
law 1548
subst 1539 8 1535 1547 1549
mp 1536 1537 1550
+ 1120 6
= 1552 1
s 19
s 1479
= 1555 1
s 20
s 1477
= 1558 1
+ 17 9
+ 100 1202
= 1561 101
= 1 1198
refl 1167
law 1564
subst 1563 1167 9 1252 1565
refl 1560
law 1567
subst 1562 9 1167 1566 1568
= 1 1561
addS 17 8
law 1571
subst 1570 1560 1557 1572 1568
subst 1559 1560 1530 1569 1573
= 1555 126
refl 1554
law 1576
subst 1575 19 20 206 1577
subst 1556 1557 1530 1574 1578
addS 18 1
law 1580
subst 1553 1554 1530 1579 1581
intro 1582
gen 1583
mp 1533 1551 1584
gen 1585
gen 1586
mp 24 1528 1587
intro 1588
+ 126 5
= 1167 1590
imp 14 1591
all 1592
= 506 2
ind 14
+ 0 5
= 1 1596
refl 2
law 1598
subst 1597 2 1 1013 1599
subst 989 1 2 1600 512
mp 1594 1595 1601
= 1198 1
= 1202 1
s 13
+ 6 17
= 1 1606
spec 11 1 206
spec 10 5 1608
refl 1590
law 1610
subst 1607 1590 1605 1609 1611
= 1202 126
refl 9
law 1614
subst 1613 8 13 206 1615
subst 1604 1605 1590 1612 1616
subst 1603 9 1590 1617 1252
intro 1618
gen 1619
mp 1593 1602 1620
gen 1621
mp 16 1589 1622
intro 1623
+ 6 126
s 1167
= 1625 1626
imp 10 1627
all 1628
+ 126 0
= 1630 507
ind 10
+ 6 0
= 1633 1
subst 707 1 506 1544 732
add0 126
law 1636
subst 1634 126 507 1635 1637
mp 1631 1632 1638
+ 115 6
= 1640 1
s 7
+ 115 5
s 1643
= 1644 1
s 9
s 1202
= 1647 126
refl 1646
law 1649
subst 1648 9 1167 1566 1650
= 1644 126
refl 1642
law 1653
subst 1652 7 9 206 1654
subst 1645 1646 1626 1651 1655
addS 6 1
law 1657
subst 1641 1642 1626 1656 1658
intro 1659
gen 1660
mp 1629 1639 1661
gen 1662
mp 12 1624 1663
intro 1664
+ 0 126
= 1666 126
imp 3 1667
all 1668
+ 0 0
= 1670 0
ind 3
add0 0
law 1673
mp 1671 1672 1674
+ 0 6
= 1676 1
s 2
s 1596
= 1679 126
refl 1678
law 1681
subst 1680 2 1 206 1682
addS 0 1
law 1684
subst 1677 1678 126 1683 1685
intro 1686
gen 1687
mp 1669 1675 1688
mp 4 1665 1689"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 2
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 2 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (∃ n2 : Nat, ((n1 + n2) = n0)))))) :=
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
