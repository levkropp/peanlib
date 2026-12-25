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
+ 2 4
= 46 0
imp 47 7
all 48
imp 49 7
imp 45 50
all 51
all 52"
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
v n3
+ 82 1
= 83 17
imp 84 77
all 85
imp 86 77
= 25 5
imp 88 77
all 89
imp 90 77
= 83 5
imp 92 77
all 93
imp 94 77
imp 91 95
imp 87 96
all 97
all 98
all 99
s 17
+ 101 1
= 102 6
imp 103 77
all 104
imp 105 77
imp 91 106
all 107
all 108
+ 39 1
= 110 6
imp 111 77
all 112
imp 113 77
all 114
= 5 39
imp 116 77
= 110 5
imp 118 77
all 119
imp 120 77
hyp
s 39
+ 123 1
= 124 5
imp 125 77
all 126
imp 127 77
= 110 123
imp 129 77
all 130
imp 131 77
imp 128 121
imp 132 133
= 110 17
imp 135 77
all 136
imp 137 77
imp 91 121
imp 138 139
all 140
spec 99 39 122
spec 141 123 142
spec 134 1 143
= 2 39
imp 145 77
all 146
imp 147 77
imp 80 114
spec 108 0 122
spec 149 39 150
spec 80 39 122
mp 148 151 152
mp 132 144 153
= 47 17
imp 155 77
all 156
imp 157 77
= 7 17
imp 159 77
all 160
imp 161 77
= 47 82
imp 163 77
all 164
imp 165 77
imp 166 77
imp 162 167
imp 128 168
all 169
imp 170 77
imp 158 171
imp 172 77
imp 173 77
imp 128 174
= 1 39
imp 116 176
imp 175 77
imp 117 178
imp 179 77
imp 177 180
mp 179 122 122
intro 182
intro 183
mp 181 122 184
intro 185
dne 186
mp 117 187 122
mp 128 122 122
intro 189
intro 190
mp 175 188 191
intro 192
dne 193
mp 128 154 194
mp 121 122 195
intro 196
= 1 5
mp 177 122 122
intro 199
intro 200
mp 181 122 201
intro 202
dne 203
mp 116 204 122
refl 1
law 206
subst 198 1 39 205 207
spec 114 0 122
subst 121 39 1 208 209
mp 121 122 210
intro 211
mp 117 197 212
intro 213
dne 214
intro 215
gen 216
gen 217
intro 218
spec 149 1 150
spec 80 1 122
mp 80 220 221
gen 222
mp 115 219 223
intro 224
s 82
+ 226 1
= 227 101
imp 228 77
all 229
imp 230 77
spec 229 1 122
+ 226 5
s 1
= 233 234
= 1 17
+ 82 5
= 1 237
refl 25
law 239
subst 238 25 5 122 240
refl 5
law 242
subst 236 5 25 241 243
= 233 1
+ 1 17
+ 39 246
s 25
s 237
= 1 249
= 249 1
+ 246 39
+ 5 82
+ 253 39
= 254 1
+ 39 17
+ 1 256
+ 5 110
+ 39 8
= 258 259
spec 34 1 122
spec 33 39 261
spec 260 17 262
+ 17 39
+ 1 264
+ 82 39
+ 5 266
= 267 8
+ 1 82
= 83 269
spec 15 17 122
spec 270 39 271
refl 265
law 273
subst 268 264 256 272 274
+ 253 1
+ 5 83
= 276 277
spec 23 1 122
spec 22 17 279
spec 278 39 280
subst 255 265 257 275 281
subst 255 257 247 263 282
s 246
= 1 254
+ 246 0
s 286
+ 253 0
s 288
= 289 234
add0 246
law 291
refl 287
law 293
subst 290 286 246 292 294
addS 246 0
law 296
subst 255 287 284 295 297
refl 252
law 299
subst 285 252 284 298 300
= 249 234
spec 270 1 271
refl 248
law 304
subst 302 25 246 303 305
subst 251 284 252 301 306
subst 251 252 247 283 307
subst 250 248 247 308 305
+ 256 1
+ 39 82
+ 311 5
= 312 1
+ 39 25
+ 39 237
= 315 110
refl 314
law 317
subst 316 25 246 303 318
+ 311 1
+ 39 83
= 320 321
+ 39 5
+ 323 1
= 324 259
all 325
spec 23 39 122
spec 326 17 327
spec 322 1 328
subst 313 314 247 319 329
= 233 13
= 226 1
= 1 266
= 266 1
+ 17 0
s 335
+ 82 0
s 337
= 338 234
add0 17
law 340
refl 336
law 342
subst 339 335 17 341 343
addS 17 0
law 345
subst 334 336 101 344 346
refl 264
law 348
subst 333 264 101 347 349
subst 332 264 256 272 350
refl 102
law 352
subst 331 101 256 351 353
subst 245 310 247 330 354
subst 245 247 248 309 355
subst 235 25 5 244 356
mp 103 232 357
intro 358
mp 231 122 359
intro 360
gen 361
mp 90 122 362
intro 363
dne 364
intro 365
gen 366
gen 367
mp 109 225 368
intro 369
v n4
+ 371 1
= 372 17
imp 373 77
all 374
imp 375 77
v n5
+ 377 1
= 378 82
imp 379 77
all 380
imp 381 77
+ 371 8
= 383 17
spec 380 8 122
+ 377 18
= 386 1
= 1 82
+ 371 5
= 1 389
refl 83
law 391
subst 390 83 17 122 392
refl 17
law 394
subst 388 17 83 393 395
= 386 13
= 1 371
+ 377 17
= 1 399
refl 389
law 401
subst 400 389 82 122 402
refl 82
law 404
subst 398 82 389 403 405
+ 5 371
+ 1 407
+ 389 1
+ 399 5
= 1 410
= 410 1
+ 407 1
+ 17 377
+ 414 5
= 415 1
+ 1 371
+ 5 417
+ 82 8
= 419 277
all 420
spec 34 5 122
spec 421 1 422
spec 32 371 423
+ 5 372
+ 377 5
+ 17 426
= 427 25
+ 1 377
= 378 429
spec 15 371 122
spec 430 1 431
refl 425
law 433
subst 428 372 417 432 434
+ 414 1
+ 17 378
= 436 437
+ 237 1
= 439 419
all 440
spec 23 5 122
spec 441 371 442
spec 438 1 443
subst 416 425 418 435 444
subst 416 418 408 424 445
= 410 13
spec 430 5 431
refl 409
law 449
subst 447 389 407 448 450
subst 412 413 408 446 451
subst 411 409 408 452 450
+ 371 13
+ 5 17
+ 377 455
= 456 1
+ 1 389
+ 5 399
= 459 8
refl 458
law 461
subst 460 389 407 448 462
+ 377 8
+ 5 378
= 464 465
v n6
+ 467 8
+ 467 1
+ 5 469
= 468 470
all 471
spec 34 371 122
spec 472 1 473
spec 466 5 474
subst 457 458 408 463 475
= 386 378
= 25 246
spec 15 5 122
spec 478 1 479
refl 383
law 481
subst 477 8 13 480 482
subst 387 454 408 476 483
subst 387 408 409 453 484
subst 397 389 82 406 485
subst 387 83 17 396 486
mp 384 385 487
intro 488
mp 382 122 489
intro 490
gen 491
mp 86 122 492
intro 493
dne 494
mp 376 122 495
intro 496
gen 497
mp 86 122 498
intro 499
dne 500
intro 501
intro 502
gen 503
gen 504
gen 505
mp 100 370 506
intro 507
spec 78 1 122
spec 3 1 122
mp 3 509 510
intro 511
gen 512
mp 81 508 513
intro 514
* 57 234
* 5 234
* 17 517
= 516 518
imp 72 519
all 520
* 47 0
* 1 0
* 5 523
= 522 524
ind 72
* 57 0
= 527 1
= 0 1
* 5 0
* 17 0
= 531 58
= 1 530
mul0 1
law 534
refl 523
law 536
subst 533 523 0 535 537
refl 530
law 539
subst 532 0 523 538 540
= 1 531
mul0 5
law 543
subst 542 530 0 544 540
subst 529 530 524 541 545
mul0 47
law 547
subst 528 0 524 546 548
mp 525 526 549
* 82 17
* 551 6
= 552 1
+ 70 57
* 551 5
+ 555 551
= 556 1
+ 71 57
* 82 57
+ 559 551
= 560 1
+ 47 5
* 17 562
+ 57 17
* 82 564
* 82 1
= 565 566
* 17 6
= 1 568
mulS 5 1
law 570
refl 517
law 572
subst 569 517 562 571 573
refl 563
law 575
subst 567 562 517 574 576
= 1 565
+ 57 1
* 82 579
+ 559 566
= 580 581
* 371 8
* 371 5
* 371 1
+ 584 585
= 583 586
all 587
spec 62 17 122
spec 588 47 589
spec 582 5 590
subst 578 563 558 591 576
subst 561 563 518 577 592
+ 1 551
= 556 594
refl 554
law 596
subst 595 70 71 122 597
subst 557 558 518 593 598
mulS 57 1
law 600
subst 553 554 518 599 601
intro 602
gen 603
mp 521 550 604
gen 605
gen 606
mp 75 515 607
intro 608
+ 82 17
* 610 5
= 611 1
* 1 18
* 5 610
= 614 1
* 1 17
+ 616 52
* 5 82
* 5 17
+ 618 619
= 620 1
+ 58 52
* 82 5
+ 623 619
+ 623 1
= 624 625
spec 54 1 122
spec 53 5 627
refl 622
law 629
subst 626 52 47 628 630
+ 1 619
= 620 632
spec 53 17 627
refl 617
law 635
subst 633 616 58 634 636
subst 621 622 65 631 637
* 5 83
+ 618 47
= 639 640
spec 62 1 122
spec 61 17 642
spec 641 5 643
subst 615 617 65 638 644
* 610 1
* 1 610
= 646 647
spec 54 18 122
spec 648 1 649
subst 612 613 65 645 650
gen 651
gen 652
gen 653
mp 69 609 654
intro 655
+ 5 234
* 17 657
* 17 234
+ 57 659
= 658 660
imp 60 661
all 662
+ 1 0
* 5 664
+ 47 530
= 665 666
ind 60
+ 5 0
* 17 669
= 670 1
= 57 1
+ 47 0
+ 57 0
= 674 579
refl 673
law 676
subst 675 0 530 545 677
= 1 674
add0 47
law 680
subst 679 673 47 681 677
subst 672 673 666 678 682
= 670 58
add0 1
law 685
refl 665
law 687
subst 684 664 1 686 688
subst 671 47 666 683 689
mp 667 668 690
+ 17 6
* 82 692
= 693 1
* 17 9
s 18
* 82 696
= 697 1
+ 56 17
* 82 18
+ 700 82
= 701 1
+ 59 17
+ 551 623
+ 704 82
= 705 1
+ 58 17
+ 57 707
+ 623 82
+ 551 709
+ 551 1
= 710 711
* 82 6
= 1 713
mulS 17 1
law 715
refl 659
law 717
subst 714 659 707 716 718
refl 708
law 720
subst 712 707 659 719 721
+ 704 1
+ 551 625
= 723 724
* 371 82
+ 726 5
+ 727 1
+ 726 8
= 728 729
all 730
spec 23 57 122
spec 731 58 732
spec 725 17 733
subst 706 708 660 722 734
= 701 269
refl 699
law 737
subst 736 56 59 122 738
subst 702 703 660 735 739
mulS 17 8
law 741
subst 698 699 660 740 742
= 693 566
addS 5 1
law 745
refl 658
law 747
subst 744 657 9 746 748
subst 694 695 660 743 749
intro 750
gen 751
mp 663 691 752
gen 753
gen 754
mp 63 656 755
intro 756
* 234 5
= 517 758
imp 53 759
all 760
= 523 36
ind 53
= 530 1
* 0 5
= 1 765
spec 37 1 122
refl 36
law 768
subst 766 36 0 767 769
subst 764 0 36 770 535
mp 762 763 771
= 568 1
= 564 1
+ 52 5
* 6 17
= 1 776
spec 50 1 122
spec 49 5 778
refl 758
law 780
subst 777 758 775 779 781
= 564 246
refl 562
law 784
subst 783 47 52 122 785
subst 774 775 758 782 786
subst 773 562 758 787 571
intro 788
gen 789
mp 761 772 790
gen 791
mp 55 757 792
intro 793
* 6 234
+ 517 234
= 795 796
imp 49 797
all 798
* 234 0
+ 523 0
= 800 801
ind 49
* 6 0
= 804 1
+ 530 0
= 1 806
add0 523
law 808
refl 801
law 810
subst 807 801 523 809 811
subst 529 523 801 812 538
mul0 234
law 814
subst 805 0 801 813 815
mp 802 803 816
* 101 6
= 818 1
+ 46 6
* 101 5
+ 821 101
= 822 1
+ 48 6
+ 57 5
+ 825 101
= 826 1
+ 48 5
s 828
+ 825 17
s 830
= 831 1
+ 562 1
s 833
+ 564 5
s 835
= 836 1
+ 562 234
+ 564 6
+ 1 6
= 839 840
refl 838
law 842
subst 841 562 517 574 843
= 1 839
addS 562 1
law 846
subst 845 838 834 847 843
subst 837 838 796 844 848
= 831 234
+ 825 1
+ 579 5
= 851 852
+ 551 5
+ 854 1
+ 711 5
= 855 856
all 857
spec 29 47 122
spec 858 1 859
spec 853 5 860
refl 829
law 862
subst 850 828 833 861 863
subst 832 834 796 849 864
addS 48 5
law 866
subst 827 829 796 865 867
+ 1 101
= 822 869
refl 820
law 871
subst 870 46 48 122 872
subst 823 824 796 868 873
mulS 6 1
law 875
subst 819 820 796 874 876
intro 877
gen 878
mp 799 817 879
gen 880
mp 51 794 881
intro 882
* 39 234
= 884 234
imp 44 885
all 886
* 39 0
= 888 0
ind 44
mul0 39
law 891
mp 889 890 892
* 39 6
= 894 1
+ 43 39
* 39 5
+ 897 39
= 898 1
+ 43 0
s 900
+ 897 0
s 902
= 903 1
s 43
s 897
= 906 234
refl 905
law 908
subst 907 43 1 122 909
= 903 234
add0 43
law 912
refl 901
law 914
subst 911 900 43 913 915
subst 904 905 234 910 916
addS 43 0
law 918
subst 899 901 234 917 919
mulS 39 1
law 921
subst 895 896 234 920 922
intro 923
gen 924
mp 887 893 925
mp 45 883 926
intro 927
* 5 39
= 929 1
+ 523 1
+ 530 5
= 932 1
= 932 13
refl 931
law 935
subst 934 523 0 535 936
subst 933 2 1 510 937
mulS 1 0
law 939
subst 930 931 1 938 940
gen 941
mp 42 928 942
intro 943
* 0 234
= 945 0
imp 37 946
all 947
* 0 0
= 949 0
ind 37
mul0 0
law 952
mp 950 951 953
* 0 6
= 955 1
+ 36 0
+ 765 0
= 958 1
add0 36
law 960
subst 959 36 0 122 961
mulS 0 1
law 963
subst 956 957 0 962 964
intro 965
gen 966
mp 948 954 967
mp 38 944 968
intro 969
+ 82 18
= 971 1
+ 610 5
= 973 1
+ 455 1
+ 17 82
+ 976 1
+ 17 83
= 977 978
spec 441 17 442
spec 979 1 980
= 973 13
spec 270 5 271
refl 19
law 984
subst 982 18 455 983 985
subst 974 975 31 981 986
= 1 973
+ 610 1
+ 82 25
= 989 990
= 409 383
all 992
spec 23 17 122
spec 993 5 994
spec 991 1 995
subst 988 19 20 996 985
subst 972 19 31 987 997
gen 998
gen 999
gen 1000
mp 35 970 1001
intro 1002
+ 17 13
+ 237 17
= 1 1005
spec 993 1 994
spec 440 5 1007
refl 26
law 1009
subst 1006 26 1004 1008 1010
= 971 83
refl 20
law 1013
subst 1012 8 13 480 1014
subst 972 1004 26 1011 1015
subst 974 20 26 1016 996
gen 1017
gen 1018
gen 1019
mp 30 1003 1020
intro 1021
+ 18 234
+ 17 657
= 1023 1024
imp 21 1025
all 1026
+ 8 0
+ 5 664
= 1028 1029
ind 21
+ 18 0
= 1032 1
= 18 25
= 1 669
refl 664
law 1036
subst 1035 664 1 686 1037
refl 8
law 1039
subst 1034 1 664 1038 1040
add0 8
law 1042
subst 1033 8 1029 1041 1043
mp 1030 1031 1044
+ 610 6
= 1046 1
s 19
s 973
= 1049 1
s 20
s 971
= 1052 1
+ 17 9
+ 82 696
= 1055 83
= 1 692
refl 657
law 1058
subst 1057 657 9 746 1059
refl 1054
law 1061
subst 1056 9 657 1060 1062
= 1 1055
addS 17 8
law 1065
subst 1064 1054 1051 1066 1062
subst 1053 1054 1024 1063 1067
= 1049 234
refl 1048
law 1070
subst 1069 19 20 122 1071
subst 1050 1051 1024 1068 1072
addS 18 1
law 1074
subst 1047 1048 1024 1073 1075
intro 1076
gen 1077
mp 1027 1045 1078
gen 1079
gen 1080
mp 24 1022 1081
intro 1082
+ 234 5
= 657 1084
imp 14 1085
all 1086
= 664 2
ind 14
= 669 1
+ 0 5
= 1 1091
refl 2
law 1093
subst 1092 2 1 510 1094
subst 1090 1 2 1095 686
mp 1088 1089 1096
= 692 1
= 696 1
s 13
+ 6 17
= 1 1101
spec 11 1 122
spec 10 5 1103
refl 1084
law 1105
subst 1102 1084 1100 1104 1106
= 696 234
refl 9
law 1109
subst 1108 8 13 122 1110
subst 1099 1100 1084 1107 1111
subst 1098 9 1084 1112 746
intro 1113
gen 1114
mp 1087 1097 1115
gen 1116
mp 16 1083 1117
intro 1118
+ 6 234
s 657
= 1120 1121
imp 10 1122
all 1123
+ 234 0
s 664
= 1125 1126
ind 10
+ 6 0
= 1129 1
= 6 234
refl 234
law 1132
subst 1131 1 664 1038 1133
add0 234
law 1135
subst 1130 234 1126 1134 1136
mp 1127 1128 1137
+ 101 6
= 1139 1
s 7
+ 101 5
s 1142
= 1143 1
s 9
s 696
= 1146 234
refl 1145
law 1148
subst 1147 9 657 1060 1149
= 1143 234
refl 1141
law 1152
subst 1151 7 9 122 1153
subst 1144 1145 1121 1150 1154
addS 6 1
law 1156
subst 1140 1141 1121 1155 1157
intro 1158
gen 1159
mp 1124 1138 1160
gen 1161
mp 12 1119 1162
intro 1163
+ 0 234
= 1165 234
imp 3 1166
all 1167
+ 0 0
= 1169 0
ind 3
add0 0
law 1172
mp 1170 1171 1173
+ 0 6
= 1175 1
s 2
s 1091
= 1178 234
refl 1177
law 1180
subst 1179 2 1 122 1181
addS 0 1
law 1183
subst 1176 1177 234 1182 1184
intro 1185
gen 1186
mp 1168 1174 1187
mp 4 1164 1188"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) → ((((n0 = (Nat.succ 0)) → False) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → False)))) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((n0 = (Nat.succ 0)) → (n1 = (Nat.succ 0))) ∧ (((n0 = (Nat.succ 0)) → False) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) ∧ ((∃ n2 : Nat, ((n1 * n2) = n0)) ∧ (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n1)) → ((∃ n3 : Nat, ((n2 * n3) = n0)) → False)))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))) :=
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
