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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 23 5
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
s 32
+ 72 3
s 39
* 74 5
s 75
= 73 76
imp 77 9
all 78
imp 79 9
* 3 76
+ 81 32
= 13 82
imp 83 9
all 84
imp 85 9
imp 86 9
imp 80 87
imp 88 9
imp 89 9
imp 71 90
imp 91 9
imp 92 9
imp 22 93
imp 94 9
imp 95 9
all 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
all 104
= 39 13
= 32 5
v n8
= 24 108
imp 109 9
all 110
imp 111 9
imp 112 68
all 113
all 114
+ 74 3
s 25
* 117 5
s 118
= 116 119
imp 120 9
all 121
imp 122 9
* 3 119
+ 124 39
= 13 125
imp 126 9
all 127
imp 128 9
imp 129 9
imp 123 130
imp 131 9
imp 132 9
imp 115 133
imp 134 9
imp 135 9
imp 22 136
imp 137 9
imp 138 9
all 139
imp 140 9
imp 141 9
all 142
imp 143 9
+ 1 3
v n5
+ 25 146
= 145 147
imp 148 9
all 149
imp 150 9
+ 146 39
= 145 152
imp 151 153
+ 147 3
= 155 1
imp 156 9
all 157
imp 158 9
= 3 0
imp 159 160
imp 161 9
imp 154 162
imp 163 9
= 31 146
imp 165 9
all 166
imp 167 9
= 5 0
imp 168 169
+ 146 3
= 171 5
imp 172 9
all 173
imp 174 9
+ 108 32
= 176 39
v n9
= 24 178
imp 179 9
all 180
imp 181 9
imp 182 68
all 183
all 184
s 146
+ 186 3
v n7
s 188
* 189 5
s 190
= 187 191
imp 192 9
all 193
imp 194 9
* 3 191
+ 196 146
= 13 197
imp 198 9
all 199
imp 200 9
imp 201 9
imp 195 202
imp 203 9
imp 204 9
imp 185 205
imp 206 9
imp 207 9
imp 22 208
imp 209 9
imp 210 9
all 211
imp 212 9
imp 213 9
all 214
imp 215 9
v n13
= 24 217
imp 218 9
all 219
imp 220 9
imp 221 68
all 222
all 223
v n11
s 225
* 226 5
s 227
= 116 228
imp 229 9
all 230
imp 231 9
* 3 228
+ 233 39
= 13 234
imp 235 9
all 236
imp 237 9
imp 238 9
imp 232 239
imp 240 9
imp 241 9
imp 224 242
imp 243 9
imp 244 9
imp 22 245
imp 246 9
imp 247 9
all 248
imp 249 9
imp 250 9
all 251
imp 252 9
= 73 119
imp 254 9
all 255
imp 256 9
+ 124 32
= 13 258
imp 259 9
all 260
imp 261 9
imp 262 9
imp 257 263
imp 264 9
imp 265 9
imp 115 266
imp 267 9
imp 268 9
imp 22 269
imp 270 9
imp 271 9
all 272
imp 273 9
imp 274 9
all 275
imp 276 9
* 5 3
* 278 146
= 279 13
imp 280 9
imp 277 281
imp 282 9
imp 283 9
imp 253 284
imp 285 9
imp 286 9
imp 216 287
imp 288 9
imp 289 9
imp 177 290
imp 291 9
imp 292 9
all 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
imp 301 9
all 302
imp 303 9
imp 175 304
imp 305 9
imp 170 306
imp 307 9
imp 308 9
imp 164 309
imp 310 9
imp 311 9
all 312
imp 313 9
= 13 278
imp 315 9
imp 314 316
imp 317 9
imp 318 9
imp 144 319
imp 320 9
imp 321 9
all 322
imp 323 9
imp 324 9
all 325
imp 326 9
v n10
= 24 328
imp 329 9
all 330
imp 331 9
imp 332 68
all 333
all 334
s 108
* 336 5
s 337
= 116 338
imp 339 9
all 340
imp 341 9
* 3 338
+ 343 39
= 13 344
imp 345 9
all 346
imp 347 9
imp 348 9
imp 342 349
imp 350 9
imp 351 9
imp 335 352
imp 353 9
imp 354 9
imp 22 355
imp 356 9
imp 357 9
all 358
imp 359 9
imp 360 9
all 361
imp 362 9
+ 108 188
= 145 364
imp 365 9
all 366
imp 367 9
+ 188 25
= 145 369
imp 368 370
+ 364 3
= 372 1
imp 373 9
all 374
imp 375 9
imp 376 160
imp 377 9
imp 371 378
imp 379 9
= 31 188
imp 381 9
all 382
imp 383 9
imp 384 169
+ 188 3
= 386 5
imp 387 9
all 388
imp 389 9
+ 328 32
= 391 39
v n15
= 24 393
imp 394 9
all 395
imp 396 9
imp 397 68
all 398
all 399
s 217
* 401 5
s 402
= 116 403
imp 404 9
all 405
imp 406 9
* 3 403
+ 408 39
= 13 409
imp 410 9
all 411
imp 412 9
imp 413 9
imp 407 414
imp 415 9
imp 416 9
imp 400 417
imp 418 9
imp 419 9
imp 22 420
imp 421 9
imp 422 9
all 423
imp 424 9
imp 425 9
all 426
imp 427 9
imp 428 284
imp 429 9
imp 430 9
imp 216 431
imp 432 9
imp 433 9
imp 392 434
imp 435 9
imp 436 9
all 437
imp 438 9
imp 439 9
all 440
imp 441 9
imp 442 9
all 443
imp 444 9
imp 445 9
all 446
imp 447 9
imp 390 448
imp 449 9
imp 385 450
imp 451 9
imp 452 9
imp 380 453
imp 454 9
imp 455 9
all 456
imp 457 9
imp 458 316
imp 459 9
imp 460 9
imp 363 461
imp 462 9
imp 463 9
all 464
imp 465 9
imp 466 9
all 467
imp 468 9
imp 327 469
imp 107 470
imp 106 471
all 472
all 473
all 474
all 475
all 476
= 13 5
+ 1 146
= 145 479
imp 480 9
all 481
imp 482 9
+ 1 39
= 145 484
imp 483 485
+ 479 3
= 487 1
imp 488 9
all 489
imp 490 9
imp 491 160
imp 492 9
imp 486 493
imp 494 9
imp 495 309
imp 496 9
imp 497 9
all 498
imp 499 9
imp 500 316
imp 501 9
imp 502 9
imp 144 503
imp 504 9
imp 505 9
all 506
imp 507 9
imp 508 9
all 509
imp 510 9
= 24 188
imp 512 9
all 513
imp 514 9
imp 515 68
all 516
all 517
* 186 5
s 519
= 73 520
imp 521 9
all 522
imp 523 9
* 3 520
+ 525 32
= 13 526
imp 527 9
all 528
imp 529 9
imp 530 9
imp 524 531
imp 532 9
imp 533 9
imp 518 534
imp 535 9
imp 536 9
imp 22 537
imp 538 9
imp 539 9
all 540
imp 541 9
imp 542 9
all 543
imp 544 9
imp 511 545
imp 478 546
all 547
all 548
all 549
= 146 39
= 32 13
+ 5 13
= 39 553
= 116 191
imp 555 9
all 556
imp 557 9
+ 196 39
= 13 559
imp 560 9
all 561
imp 562 9
imp 563 9
imp 558 564
imp 565 9
imp 566 9
imp 185 567
imp 568 9
imp 569 9
imp 22 570
imp 571 9
imp 572 9
all 573
imp 574 9
imp 575 9
all 576
imp 577 9
+ 146 1
+ 579 25
= 145 580
imp 581 9
all 582
imp 583 9
+ 39 1
+ 585 146
= 145 586
imp 584 587
+ 580 3
= 589 1
imp 590 9
all 591
imp 592 9
imp 593 160
imp 594 9
imp 588 595
imp 596 9
= 31 25
imp 598 9
all 599
imp 600 9
imp 601 169
+ 25 3
= 603 5
imp 604 9
all 605
imp 606 9
+ 178 32
= 608 39
v n14
= 24 610
imp 611 9
all 612
imp 613 9
imp 614 68
all 615
all 616
v n12
s 618
* 619 5
s 620
= 116 621
imp 622 9
all 623
imp 624 9
* 3 621
+ 626 39
= 13 627
imp 628 9
all 629
imp 630 9
imp 631 9
imp 625 632
imp 633 9
imp 634 9
imp 617 635
imp 636 9
imp 637 9
imp 22 638
imp 639 9
imp 640 9
all 641
imp 642 9
imp 643 9
all 644
imp 645 9
imp 646 284
imp 647 9
imp 648 9
imp 216 649
imp 650 9
imp 651 9
imp 609 652
imp 653 9
imp 654 9
all 655
imp 656 9
imp 657 9
all 658
imp 659 9
imp 660 9
all 661
imp 662 9
imp 663 9
all 664
imp 665 9
imp 607 666
imp 667 9
imp 602 668
imp 669 9
imp 670 9
imp 597 671
imp 672 9
imp 673 9
all 674
imp 675 9
imp 676 316
imp 677 9
imp 678 9
imp 578 679
imp 680 9
imp 681 9
all 682
imp 683 9
imp 684 9
all 685
imp 686 9
+ 336 3
= 688 25
imp 689 9
all 690
imp 691 9
imp 692 160
= 603 108
imp 694 9
all 695
imp 696 9
= 608 225
v n16
= 24 699
imp 700 9
all 701
imp 702 9
imp 703 68
all 704
all 705
s 610
* 707 5
s 708
= 187 709
imp 710 9
all 711
imp 712 9
* 3 709
+ 714 146
= 13 715
imp 716 9
all 717
imp 718 9
imp 719 9
imp 713 720
imp 721 9
imp 722 9
imp 706 723
imp 724 9
imp 725 9
imp 22 726
imp 727 9
imp 728 9
all 729
imp 730 9
imp 731 9
all 732
imp 733 9
* 278 39
= 735 13
imp 736 9
imp 277 737
imp 738 9
imp 739 9
imp 646 740
imp 741 9
imp 742 9
imp 734 743
imp 744 9
imp 745 9
imp 698 746
imp 747 9
imp 748 9
all 749
imp 750 9
imp 751 9
all 752
imp 753 9
imp 754 9
all 755
imp 756 9
imp 757 9
all 758
imp 759 9
imp 697 760
imp 761 9
imp 693 762
imp 763 9
imp 764 316
imp 765 9
imp 766 9
imp 363 767
imp 768 9
imp 769 9
all 770
imp 771 9
imp 772 9
all 773
imp 774 9
imp 687 775
imp 554 776
imp 552 777
imp 551 778
all 779
all 780
all 781
all 782
all 783
all 784
= 39 32
+ 3 32
+ 787 1
= 5 788
+ 189 3
= 790 146
imp 791 9
all 792
imp 793 9
imp 794 160
= 171 188
imp 796 9
all 797
imp 798 9
= 176 328
= 187 403
imp 801 9
all 802
imp 803 9
+ 408 146
= 13 805
imp 806 9
all 807
imp 808 9
imp 809 9
imp 804 810
imp 811 9
imp 812 9
imp 400 813
imp 814 9
imp 815 9
imp 22 816
imp 817 9
imp 818 9
all 819
imp 820 9
imp 821 9
all 822
imp 823 9
imp 253 740
imp 825 9
imp 826 9
imp 824 827
imp 828 9
imp 829 9
imp 800 830
imp 831 9
imp 832 9
all 833
imp 834 9
imp 835 9
all 836
imp 837 9
imp 838 9
all 839
imp 840 9
imp 841 9
all 842
imp 843 9
imp 799 844
imp 845 9
imp 795 846
imp 847 9
= 0 278
imp 849 9
imp 848 850
imp 851 9
imp 852 9
imp 578 853
imp 854 9
imp 855 9
all 856
imp 857 9
imp 858 9
all 859
imp 860 9
imp 789 861
imp 478 862
imp 786 863
all 864
all 865
all 866
all 867
all 868
imp 869 9
imp 785 870
imp 871 9
imp 872 9
imp 550 873
imp 874 9
imp 875 9
imp 477 876
imp 877 9
imp 878 9
imp 105 879
imp 880 9"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
s 51
+ 231 1
* 51 5
s 233
= 232 234
imp 235 89
all 236
imp 237 89
* 1 234
+ 239 51
= 17 240
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 169 0
imp 248 89
all 249
imp 250 89
* 168 112
s 252
= 7 253
imp 254 89
all 255
imp 256 89
* 1 253
+ 258 5
= 127 259
imp 260 89
all 261
imp 262 89
imp 263 89
imp 257 264
imp 265 89
* 168 5
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 266 285
imp 251 286
all 287
all 288
imp 247 89
imp 289 290
imp 291 89
imp 292 89
imp 247 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
+ 51 1
= 302 6
imp 303 89
all 304
imp 305 89
all 306
= 302 17
imp 308 89
all 309
imp 310 89
= 302 5
imp 312 89
all 313
imp 314 89
= 302 69
imp 316 89
all 317
imp 318 89
imp 315 319
imp 311 320
all 321
all 322
* 112 1
= 324 17
imp 325 89
all 326
imp 327 89
= 324 69
imp 329 89
all 330
imp 331 89
imp 328 332
all 333
all 334
all 335
imp 173 108
all 337
all 338
= 25 69
imp 340 89
all 341
imp 342 89
imp 315 343
all 344
all 345
= 8 112
imp 347 89
all 348
imp 349 89
= 59 17
imp 351 89
all 352
imp 353 89
imp 350 354
imp 315 355
all 356
imp 121 89
imp 357 358
imp 359 89
imp 360 89
imp 315 361
imp 362 89
imp 363 89
all 364
imp 365 89
all 366
all 367
s 112
= 7 369
imp 370 89
all 371
imp 372 89
* 369 1
+ 374 5
= 375 17
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
imp 382 89
all 383
imp 384 89
all 385
all 386
* 253 1
+ 388 5
= 389 127
imp 390 89
all 391
imp 392 89
imp 393 89
imp 257 394
imp 395 89
imp 396 266
all 397
all 398
all 399
all 400
imp 266 89
all 402
imp 403 89
all 404
all 405
all 406
imp 315 197
all 408
* 5 5
* 5 410
s 411
= 58 412
imp 413 89
all 414
imp 415 89
imp 315 416
all 417
* 112 17
* 419 59
* 148 70
= 420 421
all 422
all 423
all 424
all 425
= 302 127
imp 427 89
all 428
imp 429 89
= 8 127
imp 431 89
all 432
imp 433 89
v n5
= 59 435
imp 436 89
all 437
imp 438 89
imp 434 439
imp 315 440
all 441
= 25 112
imp 443 89
all 444
imp 445 89
= 7 17
imp 447 89
all 448
imp 449 89
* 168 435
s 451
* 452 5
* 369 435
s 454
* 455 1
s 456
= 453 457
imp 458 89
all 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 450 464
imp 446 465
imp 442 466
imp 430 467
all 468
all 469
all 470
all 471
s 70
* 5 473
+ 474 1
* 17 475
s 476
s 69
* 478 473
= 477 479
all 480
all 481
all 482
= 59 112
imp 484 89
all 485
imp 486 89
imp 204 487
imp 315 488
all 489
= 7 112
imp 491 89
all 492
imp 493 89
* 6 127
s 495
* 496 1
* 369 127
s 498
* 499 17
s 500
= 497 501
imp 502 89
all 503
imp 504 89
imp 494 505
all 506
imp 507 89
all 508
imp 509 89
imp 490 510
imp 311 511
all 512
all 513
s 374
+ 419 5
* 515 516
+ 17 517
* 1 516
+ 519 17
* 520 369
+ 521 5
= 518 522
all 523
all 524
all 525
all 526
= 169 499
imp 528 89
all 529
imp 530 89
* 1 499
+ 532 17
= 435 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
* 499 1
= 541 5
imp 542 89
all 543
imp 544 89
+ 435 5
= 546 533
imp 547 89
all 548
imp 549 89
imp 550 89
imp 531 551
imp 552 89
imp 545 553
imp 540 554
all 555
all 556
all 557
all 558
all 559
= 302 112
imp 561 89
all 562
imp 563 89
= 59 127
imp 565 89
all 566
imp 567 89
imp 350 568
imp 315 569
all 570
= 5 533
imp 572 89
all 573
imp 574 89
imp 575 89
imp 531 576
imp 577 89
= 169 435
imp 579 89
all 580
imp 581 89
v n6
* 168 583
s 584
= 7 585
imp 586 89
all 587
imp 588 89
v n7
* 1 585
+ 591 5
= 590 592
imp 593 89
all 594
imp 595 89
imp 596 89
imp 589 597
imp 598 89
= 112 592
imp 600 89
all 601
imp 602 89
imp 603 89
imp 589 604
imp 605 89
imp 599 606
imp 582 607
all 608
all 609
imp 610 89
imp 578 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 350 616
imp 571 617
imp 564 618
all 619
all 620
all 621
all 622
imp 266 434
all 624
all 625
all 626
all 627
imp 200 450
all 629
all 630
s 127
+ 632 1
s 435
= 633 634
imp 635 89
all 636
imp 637 89
* 632 5
+ 639 112
= 640 435
* 632 1
+ 642 17
= 643 435
imp 644 204
imp 641 645
imp 638 646
all 647
all 648
all 649
all 650
all 651
all 652
= 169 369
imp 654 89
all 655
imp 656 89
+ 374 17
= 658 127
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
= 375 127
imp 666 89
all 667
imp 668 89
imp 669 89
imp 373 670
imp 671 89
imp 672 104
imp 665 673
all 674
all 675
all 676
all 677
imp 266 396
all 679
all 680
all 681
all 682
= 7 499
imp 684 89
all 685
imp 686 89
+ 532 5
= 435 688
imp 689 89
all 690
imp 691 89
imp 692 89
imp 687 693
imp 694 89
imp 695 104
imp 540 696
all 697
all 698
all 699
all 700
all 701
= 128 5
imp 703 89
all 704
imp 705 89
* 168 127
s 707
= 7 708
imp 709 89
all 710
imp 711 89
* 1 708
+ 713 5
= 112 714
imp 715 89
all 716
imp 717 89
imp 718 89
imp 712 719
imp 720 89
imp 599 721
imp 582 722
all 723
all 724
imp 725 89
all 726
imp 727 89
imp 706 728
imp 357 729
imp 315 730
all 731
all 732
all 733
all 734
+ 369 1
s 639
= 736 737
imp 738 89
all 739
imp 740 89
* 1 737
+ 742 112
= 17 743
imp 744 89
all 745
imp 746 89
imp 747 89
imp 741 748
imp 749 89
= 169 583
imp 751 89
all 752
imp 753 89
* 168 590
s 755
= 7 756
imp 757 89
all 758
imp 759 89
v n8
* 1 756
+ 762 5
= 761 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 760 768
imp 769 89
imp 770 266
imp 754 771
all 772
all 773
imp 774 89
imp 750 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
all 783
all 784
all 785
all 786
* 168 761
s 788
= 7 789
imp 790 89
all 791
imp 792 89
v n9
* 1 789
+ 795 5
= 794 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 793 801
imp 802 89
imp 803 599
imp 582 804
all 805
all 806
= 169 112
imp 808 89
all 809
imp 810 89
= 435 714
imp 812 89
all 813
imp 814 89
imp 815 89
imp 712 816
imp 817 89
imp 818 599
imp 811 819
imp 807 820
all 821
all 822
all 823
all 824
all 825
all 826
all 827
imp 754 286
all 829
all 830
imp 750 89
imp 831 832
imp 833 89
imp 834 89
imp 247 835
imp 836 89
imp 837 89
all 838
imp 839 89
imp 840 89
all 841
imp 842 89
s 583
= 169 844
imp 845 89
all 846
imp 847 89
imp 848 286
all 849
all 850
* 632 112
s 852
+ 853 1
s 632
* 855 5
s 856
= 854 857
imp 858 89
all 859
imp 860 89
* 1 857
+ 862 852
= 17 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 861 868
imp 869 89
imp 870 89
imp 851 871
imp 872 89
imp 873 89
imp 247 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 879 89
all 880
imp 881 89
imp 843 882
all 883
all 884
imp 843 89
all 886
imp 887 89
all 888
= 127 17
= 112 5
= 169 761
imp 892 89
all 893
imp 894 89
imp 895 286
all 896
all 897
* 844 5
s 899
= 633 900
imp 901 89
all 902
imp 903 89
* 1 900
+ 905 127
= 17 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 904 911
imp 912 89
imp 913 89
imp 898 914
imp 915 89
imp 916 89
imp 247 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
+ 583 435
= 302 926
imp 927 89
all 928
imp 929 89
+ 435 127
= 302 931
imp 930 932
+ 926 1
= 934 51
imp 935 89
all 936
imp 937 89
imp 938 191
imp 939 89
imp 933 940
imp 941 89
= 7 435
imp 943 89
all 944
imp 945 89
= 5 0
imp 946 947
+ 435 1
= 949 5
imp 950 89
all 951
imp 952 89
+ 761 112
= 954 127
= 169 794
imp 956 89
all 957
imp 958 89
imp 959 286
all 960
all 961
+ 634 1
s 590
* 964 5
s 965
= 963 966
imp 967 89
all 968
imp 969 89
* 1 966
+ 971 435
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 970 977
imp 978 89
imp 979 89
imp 962 980
imp 981 89
imp 982 89
imp 247 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
v n13
= 169 992
imp 993 89
all 994
imp 995 89
imp 996 286
all 997
all 998
v n11
s 1000
* 1001 5
s 1002
= 633 1003
imp 1004 89
all 1005
imp 1006 89
* 1 1003
+ 1008 127
= 17 1009
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 1007 1014
imp 1015 89
imp 1016 89
imp 999 1017
imp 1018 89
imp 1019 89
imp 247 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
= 736 900
imp 1029 89
all 1030
imp 1031 89
+ 905 112
= 17 1033
imp 1034 89
all 1035
imp 1036 89
imp 1037 89
imp 1032 1038
imp 1039 89
imp 1040 89
imp 898 1041
imp 1042 89
imp 1043 89
imp 247 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
* 59 435
= 1053 17
imp 1054 89
imp 1052 1055
imp 1056 89
imp 1057 89
imp 1028 1058
imp 1059 89
imp 1060 89
imp 991 1061
imp 1062 89
imp 1063 89
imp 955 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 953 1078
imp 1079 89
imp 948 1080
imp 1081 89
imp 1082 89
imp 942 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
= 17 59
imp 1089 89
imp 1088 1090
imp 1091 89
imp 1092 89
imp 925 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
v n10
= 169 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 286
all 1107
all 1108
s 761
* 1110 5
s 1111
= 633 1112
imp 1113 89
all 1114
imp 1115 89
* 1 1112
+ 1117 127
= 17 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1116 1123
imp 1124 89
imp 1125 89
imp 1109 1126
imp 1127 89
imp 1128 89
imp 247 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
+ 761 590
= 302 1138
imp 1139 89
all 1140
imp 1141 89
+ 590 583
= 302 1143
imp 1142 1144
+ 1138 1
= 1146 51
imp 1147 89
all 1148
imp 1149 89
imp 1150 191
imp 1151 89
imp 1145 1152
imp 1153 89
= 7 590
imp 1155 89
all 1156
imp 1157 89
imp 1158 947
+ 590 1
= 1160 5
imp 1161 89
all 1162
imp 1163 89
+ 1102 112
= 1165 127
v n15
= 169 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 286
all 1172
all 1173
s 992
* 1175 5
s 1176
= 633 1177
imp 1178 89
all 1179
imp 1180 89
* 1 1177
+ 1182 127
= 17 1183
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
imp 1181 1188
imp 1189 89
imp 1190 89
imp 1174 1191
imp 1192 89
imp 1193 89
imp 247 1194
imp 1195 89
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
all 1200
imp 1201 89
imp 1202 1058
imp 1203 89
imp 1204 89
imp 991 1205
imp 1206 89
imp 1207 89
imp 1166 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
imp 1164 1222
imp 1223 89
imp 1159 1224
imp 1225 89
imp 1226 89
imp 1154 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 1090
imp 1233 89
imp 1234 89
imp 1137 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1101 1243
imp 891 1244
imp 890 1245
all 1246
all 1247
all 1248
all 1249
all 1250
= 736 234
imp 1252 89
all 1253
imp 1254 89
+ 239 112
= 17 1256
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
imp 1255 1261
imp 1262 89
imp 1263 89
imp 289 1264
imp 1265 89
imp 1266 89
imp 247 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
= 1 51
imp 1275 1276
all 1277
= 736 857
imp 1279 89
all 1280
imp 1281 89
+ 862 112
= 17 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 851 1291
imp 1292 89
imp 1293 89
imp 247 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
= 169 590
imp 1303 89
all 1304
imp 1305 89
imp 1306 286
all 1307
all 1308
* 634 5
s 1310
= 736 1311
imp 1312 89
all 1313
imp 1314 89
* 1 1311
+ 1316 112
= 17 1317
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
imp 1315 1322
imp 1323 89
imp 1324 89
imp 1309 1325
imp 1326 89
imp 1327 89
imp 247 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
* 168 1
= 5 1337
imp 1338 89
imp 1336 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1302 1344
all 1345
all 1346
= 633 1311
imp 1348 89
all 1349
imp 1350 89
+ 1316 127
= 17 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 89
imp 1351 1357
imp 1358 89
imp 1359 89
imp 1309 1360
imp 1361 89
imp 1362 89
imp 247 1363
imp 1364 89
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
imp 1336 104
imp 1371 1372
all 1373
all 1374
all 1375
imp 186 89
imp 1377 204
all 1378
all 1379
imp 843 315
all 1381
all 1382
+ 964 1
= 1384 583
imp 1385 89
all 1386
imp 1387 89
= 127 0
imp 1388 1389
+ 583 1
= 1391 590
imp 1392 89
all 1393
imp 1394 89
+ 794 112
= 1396 1102
= 963 1177
imp 1398 89
all 1399
imp 1400 89
+ 1182 435
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 1174 1410
imp 1411 89
imp 1412 89
imp 247 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
v n14
= 169 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 286
all 1427
all 1428
v n12
s 1430
* 1431 5
s 1432
= 633 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 127
= 17 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1446 89
imp 1429 1447
imp 1448 89
imp 1449 89
imp 247 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
* 59 761
= 1459 17
imp 1460 89
imp 1052 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 1421 1467
imp 1468 89
imp 1469 89
imp 1397 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1395 1484
imp 1485 89
imp 1390 1486
imp 1487 89
+ 435 112
= 1489 583
= 169 1000
imp 1491 89
all 1492
imp 1493 89
imp 1494 286
all 1495
all 1496
s 794
* 1498 5
s 1499
= 963 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 435
= 17 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
imp 1513 89
imp 1497 1514
imp 1515 89
imp 1516 89
imp 247 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
* 59 127
= 1526 17
imp 1052 1527
imp 1137 1528
imp 1525 1529
imp 1490 1530
imp 1488 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
= 736 17
imp 1540 89
all 1541
imp 1542 89
imp 1543 191
imp 1527 89
imp 1052 1545
imp 1546 89
imp 1547 89
imp 1137 1548
imp 1549 89
imp 1550 89
imp 1525 1551
imp 1552 89
imp 1553 89
imp 1490 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 446 1568
imp 1569 89
imp 1544 1570
imp 1571 89
imp 1572 191
imp 1543 1573
all 1574
all 1575
all 1576
= 633 112
imp 1578 89
all 1579
imp 1580 89
imp 1581 947
= 113 127
imp 1583 89
all 1584
imp 1585 89
+ 583 112
= 1587 590
= 169 1430
imp 1589 89
all 1590
imp 1591 89
imp 1592 286
all 1593
all 1594
s 1102
* 1596 5
s 1597
= 963 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 435
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
imp 1611 89
imp 1595 1612
imp 1613 89
imp 1614 89
imp 247 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
= 633 1500
imp 1624 89
all 1625
imp 1626 89
+ 1505 127
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1627 1633
imp 1634 89
imp 1635 89
imp 1497 1636
imp 1637 89
imp 1638 89
imp 247 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 1058
imp 1648 89
imp 1649 89
imp 1623 1650
imp 1651 89
imp 1652 89
imp 1588 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1586 1667
imp 1668 89
imp 1582 1669
imp 1670 89
imp 1581 191
imp 1647 1548
imp 1673 89
imp 1674 89
imp 1623 1675
imp 1676 89
imp 1677 89
imp 1588 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1586 1692
imp 1693 89
imp 1672 1694
imp 1695 89
imp 1696 104
imp 1671 1697
all 1698
all 1699
all 1700
all 1701
imp 1388 191
imp 1458 1548
imp 1704 89
imp 1705 89
imp 1421 1706
imp 1707 89
imp 1708 89
imp 1397 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 1395 1723
imp 1724 89
imp 1703 1725
imp 1726 89
= 127 59
imp 1728 89
imp 1727 1729
imp 1730 89
imp 1731 89
imp 1137 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
= 963 127
imp 1741 89
all 1742
imp 1743 89
imp 1744 191
= 128 435
imp 1746 89
all 1747
imp 1748 89
+ 590 112
= 1750 761
= 963 1003
imp 1752 89
all 1753
imp 1754 89
+ 1008 435
= 17 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1763 89
imp 999 1764
imp 1765 89
imp 1766 89
imp 247 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
= 633 1598
imp 1776 89
all 1777
imp 1778 89
+ 1603 127
= 17 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1779 1785
imp 1786 89
imp 1787 89
imp 1595 1788
imp 1789 89
imp 1790 89
imp 247 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 1548
imp 1800 89
imp 1801 89
imp 1775 1802
imp 1803 89
imp 1804 89
imp 1751 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1749 1819
imp 1820 89
imp 1745 1821
imp 1822 89
imp 1823 1089
imp 925 1824
imp 1740 1825
all 1826
all 1827
all 1828
all 1829
all 1830
imp 1527 1488
imp 1052 1832
imp 1137 1833
imp 1525 1834
imp 1490 1835
all 1836
all 1837
all 1838
all 1839
all 1840
all 1841
all 1842
= 51 0
imp 180 1844
+ 127 112
= 1846 127
= 633 966
imp 1848 89
all 1849
imp 1850 89
+ 971 127
= 17 1852
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
imp 1851 1857
imp 1858 89
imp 1859 89
imp 962 1860
imp 1861 89
imp 1862 89
imp 247 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
* 59 51
= 1872 17
imp 1873 89
imp 1052 1874
imp 1875 89
imp 1876 89
imp 1871 1877
imp 1878 89
imp 1879 89
imp 991 1880
imp 1881 89
imp 1882 89
imp 1847 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 92 1897
imp 1898 89
imp 1845 1899
imp 1900 89
all 1901
= 963 435
imp 1903 89
all 1904
imp 1905 89
imp 1906 191
= 949 435
imp 1908 89
all 1909
imp 1910 89
= 954 761
imp 1028 1548
imp 1913 89
imp 1914 89
imp 1775 1915
imp 1916 89
imp 1917 89
imp 1912 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1911 1932
imp 1933 89
imp 1907 1934
imp 1935 89
= 112 59
imp 1937 89
imp 1936 1938
imp 1939 89
imp 1940 89
imp 1871 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 1372
all 1950
all 1951
all 1952
imp 446 201
imp 117 191
imp 1955 89
imp 1954 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
all 1961
all 1962
= 0 0
imp 186 1964
= 1846 435
= 963 1112
imp 1967 89
all 1968
imp 1969 89
+ 1117 435
= 17 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1970 1976
imp 1977 89
imp 1978 89
imp 1109 1979
imp 1980 89
imp 1981 89
imp 247 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
* 59 0
= 1991 17
imp 1992 89
imp 1052 1993
imp 1994 89
imp 1995 89
imp 1871 1996
imp 1997 89
imp 1998 89
imp 1990 1999
imp 2000 89
imp 2001 89
imp 1966 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 204 2016
imp 2017 89
imp 1965 2018
imp 2019 89
imp 186 2020
all 2021
all 2022
= 7 0
imp 2024 89
all 2025
imp 2026 89
imp 2027 1844
+ 0 112
= 2029 127
= 633 234
imp 2031 89
all 2032
imp 2033 89
+ 239 127
= 17 2035
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
imp 2034 2040
imp 2041 89
imp 2042 89
imp 289 2043
imp 2044 89
imp 2045 89
imp 247 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 1877
imp 2055 89
imp 2056 89
imp 991 2057
imp 2058 89
imp 2059 89
imp 2030 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 97 2074
imp 2075 89
imp 2028 2076
imp 2077 89
all 2078
+ 369 17
= 2080 127
imp 1744 947
imp 1799 1058
imp 2083 89
imp 2084 89
imp 1775 2085
imp 2086 89
imp 2087 89
imp 1751 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 1749 2102
imp 2103 89
imp 2082 2104
imp 2105 89
= 963 632
imp 2107 89
all 2108
imp 2109 89
imp 2110 191
= 633 435
imp 2112 89
all 2113
imp 2114 89
+ 964 112
= 2116 761
= 169 1431
imp 2118 89
all 2119
imp 2120 89
imp 2121 286
all 2122
all 2123
s 1596
* 2125 5
s 2126
= 633 2127
imp 2128 89
all 2129
imp 2130 89
* 1 2127
+ 2132 127
= 17 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2131 2138
imp 2139 89
imp 2140 89
imp 2124 2141
imp 2142 89
imp 2143 89
imp 247 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 1548
imp 2153 89
imp 2154 89
imp 1775 2155
imp 2156 89
imp 2157 89
imp 2117 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2115 2172
imp 2173 89
imp 2111 2174
imp 2175 89
s 634
+ 2177 1
= 2178 632
imp 2179 89
all 2180
imp 2181 89
imp 2182 216
= 2116 1110
= 169 1175
imp 2185 89
all 2186
imp 2187 89
imp 2188 286
all 2189
all 2190
s 1001
* 2192 5
s 2193
= 963 2194
imp 2195 89
all 2196
imp 2197 89
* 1 2194
+ 2199 435
= 17 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2198 2205
imp 2206 89
imp 2207 89
imp 2191 2208
imp 2209 89
imp 2210 89
imp 247 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
* 59 931
= 2220 17
imp 2221 89
imp 1052 2222
imp 2223 89
imp 2224 89
imp 2152 2225
imp 2226 89
imp 2227 89
imp 2219 2228
imp 2229 89
imp 2230 89
imp 2184 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 638 2245
imp 2246 89
imp 2183 2247
imp 2248 89
imp 2176 2249
imp 2106 2250
imp 2081 2251
all 2252
all 2253
all 2254
all 2255
all 2256
= 633 369
imp 2258 89
all 2259
imp 2260 89
imp 2261 191
= 736 127
imp 2263 89
all 2264
imp 2265 89
+ 844 112
= 2267 590
= 169 1001
imp 2269 89
all 2270
imp 2271 89
imp 2272 286
all 2273
all 2274
s 1498
* 2276 5
s 2277
= 633 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 127
= 17 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
imp 2291 89
imp 2275 2292
imp 2293 89
imp 2294 89
imp 247 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 1548
imp 2304 89
imp 2305 89
imp 1623 2306
imp 2307 89
imp 2308 89
imp 2268 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2266 2323
imp 2324 89
imp 2262 2325
imp 2326 89
+ 855 1
= 2328 369
imp 2329 89
all 2330
imp 2331 89
imp 2332 216
= 736 632
imp 2334 89
all 2335
imp 2336 89
= 2267 964
= 963 2127
imp 2339 89
all 2340
imp 2341 89
+ 2132 435
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
imp 2350 89
imp 2124 2351
imp 2352 89
imp 2353 89
imp 247 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2303 2225
imp 2363 89
imp 2364 89
imp 2362 2365
imp 2366 89
imp 2367 89
imp 2338 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2337 2382
imp 2383 89
imp 2333 2384
imp 2385 89
imp 2327 2386
imp 1671 2387
all 2388
all 2389
all 2390
all 2391
imp 1572 89
all 2393
imp 2394 89
all 2395
all 2396
= 302 1846
imp 2398 89
all 2399
imp 2400 89
+ 112 17
= 302 2402
imp 2401 2403
+ 1846 1
= 2405 51
imp 2406 89
all 2407
imp 2408 89
imp 2409 191
imp 2410 89
imp 2404 2411
imp 2412 89
imp 494 947
= 1587 127
imp 991 1650
imp 2416 89
imp 2417 89
imp 2415 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 121 2432
imp 2433 89
imp 2414 2434
imp 2435 89
imp 2436 89
imp 2413 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
all 2445
all 2446
= 18 112
imp 1586 2448
imp 132 947
imp 2450 89
imp 2449 2451
imp 2452 89
imp 1586 443
imp 132 191
imp 2455 89
imp 2454 2456
imp 2457 89
imp 2458 104
imp 2453 2459
all 2460
all 2461
all 2462
all 2463
imp 932 89
all 2465
imp 2466 89
imp 2467 2398
+ 931 1
= 2469 51
imp 2470 89
all 2471
imp 2472 89
imp 2473 191
imp 2474 89
imp 2468 2475
imp 2476 89
= 7 127
imp 2478 89
all 2479
imp 2480 89
= 17 0
imp 2481 2482
= 1750 127
* 59 583
= 2485 17
imp 2486 89
imp 1052 2487
imp 2488 89
imp 2489 89
imp 1799 2490
imp 2491 89
imp 2492 89
imp 991 2493
imp 2494 89
imp 2495 89
imp 2484 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 706 2510
imp 2511 89
imp 2483 2512
imp 2513 89
imp 2514 89
imp 2477 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2413 2436
imp 2520 2521
all 2522
all 2523
all 2524
all 2525
imp 2481 947
imp 991 2085
imp 2528 89
imp 2529 89
imp 2484 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 706 2544
imp 2545 89
imp 2527 2546
imp 2547 89
imp 2548 89
imp 2477 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 104
imp 2520 2555
all 2556
all 2557
all 2558
all 2559
imp 1232 1729
imp 2561 89
imp 2562 89
imp 1137 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 1088 1089
imp 925 2572
imp 2571 2573
all 2574
all 2575
all 2576
all 2577
all 2578
imp 1144 89
all 2580
imp 2581 89
imp 2582 927
+ 1143 1
= 2584 51
imp 2585 89
all 2586
imp 2587 89
imp 2588 191
imp 2589 89
imp 2583 2590
imp 2591 89
= 7 583
imp 2593 89
all 2594
imp 2595 89
imp 2596 947
= 1391 5
imp 2598 89
all 2599
imp 2600 89
= 1396 127
imp 1458 1058
imp 2603 89
imp 2604 89
imp 991 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2601 2622
imp 2623 89
imp 2597 2624
imp 2625 89
imp 2626 89
imp 2592 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 1938
imp 2633 89
imp 2634 89
imp 1871 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
= 736 435
imp 2644 89
all 2645
imp 2646 89
imp 2647 191
= 949 112
imp 2649 89
all 2650
imp 2651 89
= 954 583
imp 1525 1915
imp 2654 89
imp 2655 89
imp 2653 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2652 2670
imp 2671 89
imp 2648 2672
imp 2673 89
imp 2674 1938
imp 2675 89
imp 2676 89
imp 1871 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2413 2685
imp 2643 2686
all 2687
all 2688
all 2689
all 2690
imp 201 1958
all 2692
all 2693
all 2694
+ 51 583
= 302 2696
imp 2697 89
all 2698
imp 2699 89
+ 51 435
= 302 2701
imp 2700 2702
+ 2696 1
= 2704 51
imp 2705 89
all 2706
imp 2707 89
imp 2708 191
imp 2709 89
imp 2703 2710
imp 2711 89
imp 2712 2627
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 1938
imp 2718 89
imp 2719 89
imp 1871 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 1372
all 2729
all 2730
all 2731
imp 2702 89
all 2733
imp 2734 89
+ 51 127
= 302 2736
imp 2735 2737
+ 2701 1
= 2739 51
imp 2740 89
all 2741
imp 2742 89
imp 2743 191
imp 2744 89
imp 2738 2745
imp 2746 89
imp 2747 1083
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 1090
imp 2753 89
imp 2754 89
imp 925 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 1336
imp 37 2764
all 2765
all 2766
all 2767
imp 1823 1090
imp 2769 89
imp 2770 89
imp 925 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
all 2782
all 2783
+ 844 1
= 2785 435
imp 2786 89
all 2787
imp 2788 89
imp 2789 191
= 949 583
imp 2791 89
all 2792
imp 2793 89
= 954 794
= 963 1433
imp 2796 89
all 2797
imp 2798 89
+ 1438 435
= 17 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2799 2805
imp 2806 89
imp 2807 89
imp 1429 2808
imp 2809 89
imp 2810 89
imp 247 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 2819 1915
imp 2820 89
imp 2821 89
imp 2795 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2794 2836
imp 2837 89
imp 2790 2838
imp 2839 89
imp 2840 1938
imp 2841 89
imp 2842 89
imp 1871 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2840 1090
imp 2852 89
imp 2853 89
imp 1871 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 104
imp 2851 2863
all 2864
all 2865
all 2866
all 2867
s 926
+ 2869 1
= 2870 435
imp 2871 89
all 2872
imp 2873 89
imp 2874 191
= 949 926
imp 2876 89
all 2877
imp 2878 89
+ 794 761
= 954 2880
+ 1422 992
= 169 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 286
all 2887
all 2888
+ 1430 1000
s 2890
* 2891 5
s 2892
= 963 2893
imp 2894 89
all 2895
imp 2896 89
* 1 2893
+ 2898 435
= 17 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2897 2904
imp 2905 89
imp 2906 89
imp 2889 2907
imp 2908 89
imp 2909 89
imp 247 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 1915
imp 2919 89
imp 2920 89
imp 2881 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
imp 2879 2935
imp 2936 89
imp 2875 2937
imp 2938 89
imp 2939 1938
imp 2940 89
imp 2941 89
imp 1871 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
+ 590 51
+ 2951 583
= 302 2952
imp 2953 89
all 2954
imp 2955 89
+ 583 51
+ 2957 435
= 302 2958
imp 2956 2959
+ 2952 1
= 2961 51
imp 2962 89
all 2963
imp 2964 89
imp 2965 191
imp 2966 89
imp 2960 2967
imp 2968 89
imp 2969 2627
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 1090
imp 2975 89
imp 2976 89
imp 1871 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 104
imp 2950 2986
all 2987
all 2988
all 2989
all 2990
= 435 127
= 112 17
+ 5 17
= 127 2994
+ 435 51
+ 2996 583
= 302 2997
imp 2998 89
all 2999
imp 3000 89
+ 127 51
+ 3002 435
= 302 3003
imp 3001 3004
+ 2997 1
= 3006 51
imp 3007 89
all 3008
imp 3009 89
imp 3010 191
imp 3011 89
imp 3005 3012
imp 3013 89
imp 3014 2627
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 1090
imp 3020 89
imp 3021 89
imp 1871 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
+ 1110 1
= 3031 583
imp 3032 89
all 3033
imp 3034 89
imp 3035 191
= 1391 761
imp 3037 89
all 3038
imp 3039 89
= 1396 1000
v n16
= 169 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 286
all 3047
all 3048
s 1422
* 3050 5
s 3051
= 963 3052
imp 3053 89
all 3054
imp 3055 89
* 1 3052
+ 3057 435
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3056 3063
imp 3064 89
imp 3065 89
imp 3049 3066
imp 3067 89
imp 3068 89
imp 247 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 1706
imp 3078 89
imp 3079 89
imp 3041 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3040 3094
imp 3095 89
imp 3036 3096
imp 3097 89
imp 3098 1090
imp 3099 89
imp 3100 89
imp 1137 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3030 3109
imp 2995 3110
imp 2993 3111
imp 2992 3112
all 3113
all 3114
all 3115
all 3116
all 3117
all 3118
imp 2779 191
imp 1543 3120
all 3121
all 3122
all 3123
= 127 112
+ 1 112
+ 3126 51
= 5 3127
= 1384 435
imp 3129 89
all 3130
imp 3131 89
imp 3132 191
= 949 590
imp 3134 89
all 3135
imp 3136 89
= 954 1102
imp 1421 1915
imp 3139 89
imp 3140 89
imp 3138 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3137 3155
imp 3156 89
imp 3133 3157
imp 3158 89
= 0 59
imp 3160 89
imp 3159 3161
imp 3162 89
imp 3163 89
imp 1871 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3128 3172
imp 37 3173
imp 3125 3174
all 3175
all 3176
all 3177
all 3178
all 3179
imp 3180 89
imp 3119 3181
imp 3182 89
imp 3183 89
imp 2768 3184
imp 3185 89
imp 3186 89
imp 1251 3187
imp 3188 89
hyp
mp 889 3190 3190
mp 1251 3190 3190
mp 2768 3190 3190
mp 3119 3190 3190
mp 3180 3194 3190
intro 3195
mp 3183 3193 3196
intro 3197
mp 3186 3192 3198
intro 3199
mp 3189 3191 3200
intro 3201
intro 3202
imp 3109 89
all 3204
+ 1498 1
= 3206 127
imp 3207 89
all 3208
imp 3209 89
imp 3210 191
= 128 794
imp 3212 89
all 3213
imp 3214 89
= 1750 1430
v n17
= 169 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 286
all 3222
all 3223
s 1167
* 3225 5
s 3226
= 963 3227
imp 3228 89
all 3229
imp 3230 89
* 1 3227
+ 3232 435
= 17 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3231 3238
imp 3239 89
imp 3240 89
imp 3224 3241
imp 3242 89
imp 3243 89
imp 247 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 1802
imp 3253 89
imp 3254 89
imp 3216 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3215 3269
imp 3270 89
imp 3211 3271
imp 3272 89
imp 3273 1090
imp 3274 89
imp 3275 89
imp 925 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
spec 2783 127 3190
spec 3287 17 3288
imp 3098 3161
imp 3290 89
imp 3291 89
imp 1137 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
= 2785 127
imp 3301 89
all 3302
imp 3303 89
= 3206 590
imp 3305 89
all 3306
imp 3307 89
imp 3308 191
= 1160 794
imp 3310 89
all 3311
imp 3312 89
= 1165 1430
imp 1202 1548
imp 3315 89
imp 3316 89
imp 3252 3317
imp 3318 89
imp 3319 89
imp 3314 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3313 3334
imp 3335 89
imp 3309 3336
imp 3337 89
imp 3338 1090
imp 3339 89
imp 3340 89
imp 1647 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 191
imp 3132 3350
= 3031 17
imp 3352 89
all 3353
imp 3354 89
+ 1596 1
= 3356 127
imp 3357 89
all 3358
imp 3359 89
imp 3360 191
= 128 1102
imp 3362 89
all 3363
imp 3364 89
= 1750 992
v n18
= 169 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 286
all 3372
all 3373
s 3042
* 3375 5
s 3376
= 963 3377
imp 3378 89
all 3379
imp 3380 89
* 1 3377
+ 3382 435
= 17 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3381 3388
imp 3389 89
imp 3390 89
imp 3374 3391
imp 3392 89
imp 3393 89
imp 247 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 1802
imp 3403 89
imp 3404 89
imp 3366 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3365 3419
imp 3420 89
imp 3361 3421
imp 3422 89
imp 3423 1090
imp 3424 89
imp 3425 89
imp 925 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 191
imp 3355 3435
all 3436
spec 3123 435 3190
spec 3437 112 3438
spec 3351 1 3439
mp 3304 3440 3190
mp 3109 3441 3190
subst 3349 1 0 3442 3190
intro 3443
= 1384 5
imp 3445 89
all 3446
imp 3447 89
+ 5 127
+ 3449 51
+ 17 435
+ 3451 51
= 3452 1
= 1 127
refl 112
law 3455
subst 3454 112 17 3190 3456
= 1 112
refl 17
law 3459
subst 3458 17 3450 3190 3460
subst 3453 17 112 3457 3461
+ 112 583
+ 3463 51
= 7 3464
imp 3465 89
all 3466
imp 3467 89
= 1 583
refl 435
law 3470
subst 3469 435 127 3190 3471
+ 632 5
= 3473 3450
= 963 3452
imp 3475 89
spec 3476 5 3190
+ 634 17
= 3478 1
+ 51 3449
= 1 3452
+ 5 2736
+ 17 302
+ 51 25
= 3483 3484
+ 112 8
+ 5 113
= 3486 3487
all 3488
spec 34 5 3190
spec 3489 51 3490
spec 3485 127 3491
+ 5 3002
+ 17 2996
= 3494 25
+ 1 435
= 949 3496
spec 15 127 3190
spec 3497 51 3498
refl 3493
law 3500
subst 3495 3002 2736 3499 3501
+ 3451 1
+ 17 949
= 3503 3504
= 159 3486
all 3506
spec 23 5 3190
spec 3507 127 3508
spec 3505 51 3509
subst 3453 3493 3482 3502 3510
subst 3453 3482 3480 3492 3511
refl 3450
law 3513
subst 3481 3450 3480 3512 3514
+ 2736 5
+ 2701 17
= 3517 1
+ 127 5
+ 51 3519
+ 435 17
+ 51 3521
= 3522 302
spec 3497 5 3498
refl 3520
law 3525
subst 3523 3519 3449 3524 3526
+ 51 949
= 2739 3528
+ 51 5
+ 3530 1
+ 51 8
= 3531 3532
all 3533
spec 23 51 3190
spec 3534 127 3535
spec 3529 5 3536
subst 3518 3520 3480 3527 3537
= 3478 42
= 634 1
= 1 2996
= 2996 1
+ 127 0
s 3543
+ 435 0
s 3545
= 3546 193
add0 127
law 3548
refl 3544
law 3550
subst 3547 3543 127 3549 3551
addS 127 0
law 3553
subst 3542 3544 632 3552 3554
refl 3002
law 3556
subst 3541 3002 632 3555 3557
subst 3540 3002 2736 3499 3558
refl 3473
law 3560
subst 3539 632 2736 3559 3561
subst 3479 3516 3480 3538 3562
subst 3479 3480 3450 3515 3563
mp 3474 3477 3564
intro 3565
subst 3468 127 435 3472 3566
subst 3448 3450 112 3462 3567
mp 3304 3444 3568
mp 3300 3190 3569
intro 3570
gen 3571
mp 3205 3289 3572
intro 3573
dne 3574
intro 3575
intro 3576
intro 3577
gen 3578
gen 3579
gen 3580
gen 3581
gen 3582
mp 3180 3203 3583
intro 3584
imp 1336 89
all 3586
spec 888 5 3190
= 17 1
* 1 0
mul0 1
law 3591
imp 1581 1964
imp 1647 1996
imp 3594 89
imp 3595 89
imp 1623 3596
imp 3597 89
imp 3598 89
imp 1588 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 1586 3613
imp 3614 89
imp 3593 3615
imp 3616 89
= 3031 590
imp 3618 89
all 3619
imp 3620 89
imp 3621 191
= 1160 761
imp 3623 89
all 3624
imp 3625 89
= 1165 1000
imp 3077 3317
imp 3628 89
imp 3629 89
imp 3627 3630
imp 3631 89
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3626 3644
imp 3645 89
imp 3622 3646
imp 3647 89
= 435 59
imp 3649 89
imp 3648 3650
imp 3651 89
imp 3652 89
imp 1647 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 2840 1937
imp 1871 3662
imp 3661 3663
all 3664
= 3206 761
imp 3666 89
all 3667
imp 3668 89
imp 3669 191
+ 761 1
= 3671 794
imp 3672 89
all 3673
imp 3674 89
+ 1000 112
= 3676 1430
= 633 3052
imp 3678 89
all 3679
imp 3680 89
+ 3057 127
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3681 3687
imp 3688 89
imp 3689 89
imp 3049 3690
imp 3691 89
imp 3692 89
imp 247 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 1548
imp 3702 89
imp 3703 89
imp 3252 3704
imp 3705 89
imp 3706 89
imp 3677 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 3675 3721
imp 3722 89
imp 3670 3723
imp 3724 89
imp 3725 1729
imp 3726 89
imp 3727 89
imp 1799 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 1727 1089
imp 1137 3737
imp 3736 3738
all 3739
all 3740
= 3356 583
imp 3742 89
all 3743
imp 3744 89
imp 3745 191
= 1391 1102
imp 3747 89
all 3748
imp 3749 89
= 1396 992
imp 3402 1706
imp 3752 89
imp 3753 89
imp 3751 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3750 3768
imp 3769 89
imp 3746 3770
imp 3771 89
imp 3772 1729
imp 3773 89
imp 3774 89
imp 1137 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
= 3031 127
imp 3784 89
all 3785
imp 3786 89
imp 3787 191
= 128 761
imp 3789 89
all 3790
imp 3791 89
= 1750 1000
imp 3077 1802
imp 3794 89
imp 3795 89
imp 3793 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3792 3810
imp 3811 89
imp 3788 3812
imp 3813 89
imp 3814 1089
imp 925 3815
imp 3783 3816
all 3817
all 3818
all 3819
spec 1830 112 3190
spec 3820 17 3821
spec 3741 5 3822
spec 3665 1 3823
spec 1826 0 3824
mp 2851 3825 3190
mp 1336 3826 3190
= 963 5
imp 3828 89
all 3829
imp 3830 89
imp 3831 1964
= 8 435
imp 3833 89
all 3834
imp 3835 89
= 1846 761
imp 1775 1999
imp 3838 89
imp 3839 89
imp 3837 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3836 3854
imp 3855 89
imp 3832 3856
imp 3857 89
imp 3831 3858
spec 2022 112 3190
spec 3859 17 3860
mp 1581 3861 3190
mp 3617 3827 3862
subst 3589 3590 0 3592 3863
mp 947 3190 3864
intro 3865
gen 3866
mp 3587 3588 3867
intro 3868
dne 3869
intro 3870
intro 3871
gen 3872
gen 3873
gen 3874
mp 3124 3585 3875
intro 3876
+ 435 583
s 3878
+ 3879 1
= 3880 583
imp 3881 89
all 3882
imp 3883 89
imp 3884 191
= 1391 3878
imp 3886 89
all 3887
imp 3888 89
+ 761 794
= 1396 3890
+ 992 1422
= 169 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 286
all 3897
all 3898
+ 1000 1430
s 3900
* 3901 5
s 3902
= 963 3903
imp 3904 89
all 3905
imp 3906 89
* 1 3903
+ 3908 435
= 17 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3907 3914
imp 3915 89
imp 3916 89
imp 3899 3917
imp 3918 89
imp 3919 89
imp 247 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 3928 1706
imp 3929 89
imp 3930 89
imp 3891 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3889 3945
imp 3946 89
imp 3885 3947
imp 3948 89
imp 3949 1090
imp 3950 89
imp 3951 89
imp 1137 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
+ 583 590
s 3963
+ 3964 1
= 3965 127
imp 3966 89
all 3967
imp 3968 89
imp 3969 191
= 128 3963
imp 3971 89
all 3972
imp 3973 89
+ 794 1102
= 1750 3975
+ 1422 1167
= 169 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 286
all 3982
all 3983
+ 1430 992
s 3985
* 3986 5
s 3987
= 963 3988
imp 3989 89
all 3990
imp 3991 89
* 1 3988
+ 3993 435
= 17 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3992 3999
imp 4000 89
imp 4001 89
imp 3984 4002
imp 4003 89
imp 4004 89
imp 247 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 1802
imp 4014 89
imp 4015 89
imp 3976 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 3974 4030
imp 4031 89
imp 3970 4032
imp 4033 89
imp 4034 1090
imp 4035 89
imp 4036 89
imp 925 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
all 4046
imp 4047 89
spec 2783 2994 3190
spec 4048 17 4049
imp 3338 1938
imp 4051 89
imp 4052 89
imp 1647 4053
imp 4054 89
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
= 736 761
imp 4062 89
all 4063
imp 4064 89
imp 4065 191
= 3671 112
imp 4067 89
all 4068
imp 4069 89
= 3676 583
imp 1525 3704
imp 4072 89
imp 4073 89
imp 4071 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4070 4088
imp 4089 89
imp 4066 4090
imp 4091 89
imp 4092 1729
imp 4093 89
imp 4094 89
imp 1799 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4100 89
all 4101
imp 4102 89
= 1 590
refl 583
law 4105
subst 4104 583 435 3190 4106
= 3206 112
imp 4108 89
all 4109
imp 4110 89
imp 4111 191
= 113 794
imp 4113 89
all 4114
imp 4115 89
= 1587 1430
imp 3252 1675
imp 4118 89
imp 4119 89
imp 4117 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4116 4134
imp 4135 89
imp 4112 4136
imp 4137 89
imp 4138 1729
imp 4139 89
imp 4140 89
imp 1371 4141
imp 4142 89
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
= 1 435
refl 127
law 4151
subst 4150 127 112 3190 4152
= 736 590
imp 4154 89
all 4155
imp 4156 89
imp 4157 191
= 1160 112
imp 4159 89
all 4160
imp 4161 89
= 1165 583
imp 1525 3317
imp 4164 89
imp 4165 89
imp 4163 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4162 4180
imp 4181 89
imp 4158 4182
imp 4183 89
imp 4184 1729
imp 4185 89
imp 4186 89
imp 1647 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
+ 17 112
subst 3469 435 4196 3190 3471
= 3965 590
imp 4198 89
all 4199
imp 4200 89
imp 4201 191
= 1160 3963
imp 4203 89
all 4204
imp 4205 89
= 1165 3975
imp 4013 3317
imp 4208 89
imp 4209 89
imp 4207 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4206 4224
imp 4225 89
imp 4202 4226
imp 4227 89
imp 4228 1090
imp 4229 89
imp 4230 89
imp 1647 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
+ 2957 590
= 302 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 2998
+ 4240 1
= 4246 51
imp 4247 89
all 4248
imp 4249 89
imp 4250 191
imp 4251 89
imp 4245 4252
imp 4253 89
imp 4254 1227
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 1938
imp 4260 89
imp 4261 89
imp 1137 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4228 1938
imp 4271 89
imp 4272 89
imp 1647 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
+ 2951 761
= 302 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 4241
+ 4282 1
= 4288 51
imp 4289 89
all 4290
imp 4291 89
imp 4292 191
imp 4293 89
imp 4287 4294
imp 4295 89
= 7 761
imp 4297 89
all 4298
imp 4299 89
imp 4300 947
= 3671 5
imp 4302 89
all 4303
imp 4304 89
= 3676 127
imp 3701 1058
imp 4307 89
imp 4308 89
imp 991 4309
imp 4310 89
imp 4311 89
imp 4306 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4305 4326
imp 4327 89
imp 4301 4328
imp 4329 89
imp 4330 89
imp 4296 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 1090
imp 4337 89
imp 4338 89
imp 1647 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 104
imp 4281 4348
+ 590 761
s 4350
+ 4351 1
= 4352 761
imp 4353 89
all 4354
imp 4355 89
imp 4356 191
= 3671 4350
imp 4358 89
all 4359
imp 4360 89
+ 1102 1000
= 3676 4362
+ 1167 3042
= 169 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 286
all 4369
all 4370
s 3892
* 4372 5
s 4373
= 963 4374
imp 4375 89
all 4376
imp 4377 89
* 1 4374
+ 4379 435
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4378 4385
imp 4386 89
imp 4387 89
imp 4371 4388
imp 4389 89
imp 4390 89
imp 247 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 3704
imp 4400 89
imp 4401 89
imp 4363 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4361 4416
imp 4417 89
imp 4357 4418
imp 4419 89
imp 4420 1938
imp 4421 89
imp 4422 89
imp 1799 4423
imp 4424 89
imp 4425 89
all 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
+ 761 51
+ 4432 794
= 302 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 4283
+ 4433 1
= 4439 51
imp 4440 89
all 4441
imp 4442 89
imp 4443 191
imp 4444 89
imp 4438 4445
imp 4446 89
= 7 794
imp 4448 89
all 4449
imp 4450 89
imp 4451 947
+ 794 1
= 4453 5
imp 4454 89
all 4455
imp 4456 89
+ 1430 112
= 4458 127
= 633 3227
imp 4460 89
all 4461
imp 4462 89
+ 3232 127
= 17 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4471 89
imp 3224 4472
imp 4473 89
imp 4474 89
imp 247 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 1058
imp 4484 89
imp 4485 89
imp 991 4486
imp 4487 89
imp 4488 89
imp 4459 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4457 4503
imp 4504 89
imp 4452 4505
imp 4506 89
imp 4507 89
imp 4447 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 1090
imp 4514 89
imp 4515 89
imp 1799 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 104
imp 4431 4525
all 4526
+ 761 435
s 4528
+ 4529 1
= 4530 435
imp 4531 89
all 4532
imp 4533 89
imp 4534 191
= 949 4528
imp 4536 89
all 4537
imp 4538 89
+ 1000 761
= 954 4540
+ 3042 992
= 169 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 286
all 4547
all 4548
+ 1422 1000
s 4550
* 4551 5
s 4552
= 963 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 435
= 17 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
imp 4566 89
imp 4549 4567
imp 4568 89
imp 4569 89
imp 247 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 1915
imp 4579 89
imp 4580 89
imp 4541 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4539 4595
imp 4596 89
imp 4535 4597
imp 4598 89
imp 4599 1938
imp 4600 89
imp 4601 89
imp 1871 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
all 4608
imp 4609 89
+ 794 51
+ 4611 583
= 302 4612
imp 4613 89
all 4614
imp 4615 89
+ 4432 435
= 302 4617
imp 4616 4618
+ 4612 1
= 4620 51
imp 4621 89
all 4622
imp 4623 89
imp 4624 191
imp 4625 89
imp 4619 4626
imp 4627 89
imp 4628 2627
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 1090
imp 4634 89
imp 4635 89
imp 1871 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 104
imp 4610 4645
all 4646
all 4647
spec 2990 17 3190
spec 4648 112 4649
spec 4527 1 4650
spec 4349 5 4651
mp 3960 4652 3190
mp 4270 4653 3190
subst 4239 1 5 4654 3190
subst 4195 4196 435 4197 4655
subst 4149 112 127 4153 4656
subst 4103 435 583 4107 4657
mp 4061 3190 4658
intro 4659
gen 4660
mp 3962 4050 4661
intro 4662
dne 4663
intro 4664
intro 4665
intro 4666
intro 4667
gen 4668
gen 4669
gen 4670
gen 4671
gen 4672
gen 4673
mp 3119 3877 4674
intro 4675
imp 2939 1090
imp 4677 89
imp 4678 89
imp 1871 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
s 1143
+ 4688 1
= 4689 583
imp 4690 89
all 4691
imp 4692 89
imp 4693 191
= 1391 1143
imp 4695 89
all 4696
imp 4697 89
+ 1102 794
= 1396 4699
+ 1167 1422
= 169 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 286
all 4706
all 4707
+ 992 1430
s 4709
* 4710 5
s 4711
= 963 4712
imp 4713 89
all 4714
imp 4715 89
* 1 4712
+ 4717 435
= 17 4718
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 4716 4723
imp 4724 89
imp 4725 89
imp 4708 4726
imp 4727 89
imp 4728 89
imp 247 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 1706
imp 4738 89
imp 4739 89
imp 4700 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 4698 4754
imp 4755 89
imp 4694 4756
imp 4757 89
imp 4758 1729
imp 4759 89
imp 4760 89
imp 1137 4761
imp 4762 89
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4758 1090
imp 4770 89
imp 4771 89
imp 1137 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 3589
imp 4769 4781
s 1138
+ 4783 1
= 4784 590
imp 4785 89
all 4786
imp 4787 89
imp 4788 191
= 1160 1138
imp 4790 89
all 4791
imp 4792 89
+ 1000 1102
= 1165 4794
+ 3042 1167
= 169 4796
imp 4797 89
all 4798
imp 4799 89
imp 4800 286
all 4801
all 4802
s 2882
* 4804 5
s 4805
= 963 4806
imp 4807 89
all 4808
imp 4809 89
* 1 4806
+ 4811 435
= 17 4812
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 4810 4817
imp 4818 89
imp 4819 89
imp 4803 4820
imp 4821 89
imp 4822 89
imp 247 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 3317
imp 4832 89
imp 4833 89
imp 4795 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4793 4848
imp 4849 89
imp 4789 4850
imp 4851 89
imp 4852 1938
imp 4853 89
imp 4854 89
imp 1647 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4852 1090
imp 4864 89
imp 4865 89
imp 1647 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 104
imp 4863 4875
all 4876
s 2880
+ 4878 1
= 4879 435
imp 4880 89
all 4881
imp 4882 89
imp 4883 191
= 949 2880
imp 4885 89
all 4886
imp 4887 89
= 954 2890
+ 3217 3042
= 169 4890
imp 4891 89
all 4892
imp 4893 89
imp 4894 286
all 4895
all 4896
s 4701
* 4898 5
s 4899
= 963 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 435
= 17 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
imp 4913 89
imp 4897 4914
imp 4915 89
imp 4916 89
imp 247 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 1915
imp 4926 89
imp 4927 89
imp 4889 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4888 4942
imp 4943 89
imp 4884 4944
imp 4945 89
imp 4946 1938
imp 4947 89
imp 4948 89
imp 1871 4949
imp 4950 89
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4946 1090
imp 4958 89
imp 4959 89
imp 1871 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 104
imp 4957 4969
all 4970
all 4971
spec 2867 2402 3190
spec 4972 17 4973
spec 4877 5 4974
spec 4782 1 4975
mp 2950 4976 3190
+ 3002 112
= 302 4978
imp 4979 89
all 4980
imp 4981 89
+ 51 2402
+ 112 51
+ 4984 17
= 4983 4985
imp 4982 4986
+ 4978 1
= 4988 51
imp 4989 89
all 4990
imp 4991 89
= 2402 0
imp 4992 4993
imp 4994 89
imp 4987 4995
imp 4996 89
+ 4432 590
= 302 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 2953
+ 4998 1
= 5004 51
imp 5005 89
all 5006
imp 5007 89
imp 5008 191
imp 5009 89
imp 5003 5010
imp 5011 89
imp 5012 1227
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 1938
imp 5018 89
imp 5019 89
imp 1137 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
+ 2996 127
= 302 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 4979
+ 5029 1
= 5035 51
imp 5036 89
all 5037
imp 5038 89
imp 5039 191
imp 5040 89
imp 5034 5041
imp 5042 89
= 736 583
imp 5044 89
all 5045
imp 5046 89
imp 5047 191
= 1391 112
imp 5049 89
all 5050
imp 5051 89
= 1396 583
imp 1525 1706
imp 5054 89
imp 5055 89
imp 5053 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
imp 5052 5070
imp 5071 89
imp 5048 5072
imp 5073 89
imp 5074 1938
imp 5075 89
imp 5076 89
imp 1137 5077
imp 5078 89
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5043 5085
imp 5028 5086
+ 4611 761
= 302 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 4999
+ 5088 1
= 5094 51
imp 5095 89
all 5096
imp 5097 89
imp 5098 191
imp 5099 89
imp 5093 5100
imp 5101 89
imp 5102 4331
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 1938
imp 5108 89
imp 5109 89
imp 1647 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 2959 89
all 5119
imp 5120 89
imp 5121 5030
+ 2958 1
= 5123 51
imp 5124 89
all 5125
imp 5126 89
imp 5127 191
imp 5128 89
imp 5122 5129
imp 5130 89
imp 4184 1938
imp 5132 89
imp 5133 89
imp 1647 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5131 5142
imp 5118 5143
all 5144
+ 1102 51
+ 5146 583
= 302 5147
imp 5148 89
all 5149
imp 5150 89
+ 4611 435
= 302 5152
imp 5151 5153
+ 5147 1
= 5155 51
imp 5156 89
all 5157
imp 5158 89
imp 5159 191
imp 5160 89
imp 5154 5161
imp 5162 89
imp 5163 2627
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 1938
imp 5169 89
imp 5170 89
imp 1871 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
+ 2951 112
= 302 5180
imp 5181 89
all 5182
imp 5183 89
+ 2957 17
= 302 5185
imp 5184 5186
+ 5180 1
= 5188 51
imp 5189 89
all 5190
imp 5191 89
imp 5192 191
imp 5193 89
imp 5187 5194
imp 5195 89
imp 5196 2685
imp 5179 5197
all 5198
all 5199
spec 2690 4984 3190
spec 5200 17 5201
spec 5145 1 5202
spec 5087 2402 5203
mp 2985 5204 3190
imp 4979 5043
= 8 5029
= 25 2958
imp 5208 89
all 5209
imp 5210 89
imp 5211 5207
= 5123 17
imp 5213 89
all 5214
imp 5215 89
imp 5216 191
imp 5217 89
imp 5212 5218
imp 5219 89
imp 5207 5220
all 5221
spec 2694 4985 3190
spec 5222 51 5223
spec 5206 2402 5224
+ 51 1846
= 5226 1
+ 51 4196
= 1 4978
= 4978 1
+ 51 112
+ 5231 17
+ 2736 112
= 5233 1
= 5226 302
+ 1 127
= 128 5236
spec 15 112 3190
spec 5237 17 5238
refl 4983
law 5240
subst 5235 2402 4196 5239 5241
+ 2736 1
+ 51 128
= 5243 5244
spec 3534 112 3535
spec 5245 17 5246
subst 5234 4983 5228 5242 5247
= 4978 3126
spec 5237 51 5238
refl 4985
law 5251
subst 5249 4984 5231 5250 5252
subst 5230 5232 5228 5248 5253
subst 5229 4985 5228 5254 5252
subst 5227 5228 4985 5255 5242
mp 4986 5225 5256
mp 4997 5205 5257
mp 4687 4977 5258
intro 5259
intro 5260
gen 5261
gen 5262
gen 5263
gen 5264
mp 2991 4676 5265
intro 5266
imp 1052 89
all 5268
spec 888 17 3190
imp 2840 89
all 5271
= 1384 17
imp 5273 89
all 5274
imp 5275 89
imp 5276 191
= 25 590
imp 5278 89
all 5279
imp 5280 89
= 1489 1102
imp 1421 1551
imp 5283 89
imp 5284 89
imp 5282 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5281 5299
imp 5300 89
imp 5277 5301
imp 5302 89
imp 5303 89
all 5304
imp 5305 89
spec 2396 127 3190
spec 5306 112 5307
= 127 1
imp 3648 1729
imp 5310 89
imp 5311 89
imp 1647 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 3725 3650
imp 5321 89
imp 5322 89
imp 1799 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
= 112 70
imp 1727 5332
imp 1990 5333
imp 5331 5334
= 3356 794
imp 5336 89
all 5337
imp 5338 89
imp 5339 191
= 4453 1102
imp 5341 89
all 5342
imp 5343 89
= 4458 992
imp 4483 1548
imp 5346 89
imp 5347 89
imp 3402 5348
imp 5349 89
imp 5350 89
imp 5345 5351
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 5344 5365
imp 5366 89
imp 5340 5367
imp 5368 89
= 583 59
imp 5370 89
imp 5369 5371
imp 5372 89
imp 5373 89
imp 1028 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 3648 1728
imp 1647 5383
imp 5382 5384
all 5385
+ 1001 1
= 5387 1102
imp 5388 89
all 5389
imp 5390 89
imp 5391 191
+ 1102 1
= 5393 1000
imp 5394 89
all 5395
imp 5396 89
+ 992 112
= 5398 1422
v n19
= 169 5400
imp 5401 89
all 5402
imp 5403 89
imp 5404 286
all 5405
all 5406
s 3217
* 5408 5
s 5409
= 963 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 435
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
imp 5423 89
imp 5407 5424
imp 5425 89
imp 5426 89
imp 247 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
= 633 3377
imp 5436 89
all 5437
imp 5438 89
+ 3382 127
= 17 5440
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
imp 5439 5445
imp 5446 89
imp 5447 89
imp 3374 5448
imp 5449 89
imp 5450 89
imp 247 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5459 1548
imp 5460 89
imp 5461 89
imp 5435 5462
imp 5463 89
imp 5464 89
imp 5399 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5397 5479
imp 5480 89
imp 5392 5481
imp 5482 89
imp 5483 1729
imp 5484 89
imp 5485 89
imp 1458 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 3725 1089
imp 1799 5495
imp 5494 5496
all 5497
all 5498
+ 1431 1
= 5500 583
imp 5501 89
all 5502
imp 5503 89
imp 5504 191
= 1391 1430
imp 5506 89
all 5507
imp 5508 89
= 1396 1167
v n20
= 169 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 286
all 5516
all 5517
s 3367
* 5519 5
s 5520
= 963 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 435
= 17 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
imp 5534 89
imp 5518 5535
imp 5536 89
imp 5537 89
imp 247 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 1706
imp 5547 89
imp 5548 89
imp 5510 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5509 5563
imp 5564 89
imp 5505 5565
imp 5566 89
imp 5567 1729
imp 5568 89
imp 5569 89
imp 1137 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
imp 3423 1089
imp 925 5579
imp 5578 5580
all 5581
all 5582
all 5583
spec 1830 435 3190
spec 5584 127 5585
spec 5499 17 5586
spec 5386 5 5587
spec 5335 1 5588
mp 5320 5589 3190
mp 1871 5590 3190
mp 2840 5591 3190
subst 3458 17 59 5592 3460
imp 3725 5371
imp 5594 89
imp 5595 89
imp 1799 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
= 127 70
imp 1727 5605
imp 1990 5606
imp 5604 5607
= 590 59
imp 5609 89
imp 5369 5610
imp 5611 89
imp 5612 89
imp 1028 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 3648 3649
imp 1647 5622
imp 5621 5623
all 5624
spec 5499 112 5586
spec 5625 5 5626
spec 5608 1 5627
mp 3661 5628 3190
mp 1871 5629 3190
mp 2840 5630 3190
subst 5309 59 17 5593 5631
mp 2993 3190 5632
intro 5633
gen 5634
mp 5272 5308 5635
intro 5636
dne 5637
mp 37 3190 5638
intro 5639
gen 5640
mp 5269 5270 5641
intro 5642
dne 5643
intro 5644
intro 5645
gen 5646
gen 5647
gen 5648
gen 5649
mp 2868 5267 5650
intro 5651
spec 888 1 3190
imp 2862 89
all 5654
imp 5655 89
imp 1696 89
all 5657
= 963 17
imp 5659 89
all 5660
imp 5661 89
imp 5662 191
= 25 435
imp 5664 89
all 5665
imp 5666 89
= 1489 761
imp 1775 1551
imp 5669 89
imp 5670 89
imp 5668 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5667 5685
imp 5686 89
imp 5663 5687
imp 5688 89
imp 5689 89
all 5690
imp 5691 89
spec 2396 17 3190
spec 5692 5 5693
imp 1727 1090
imp 5695 89
imp 5696 89
imp 1137 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
= 419 59
imp 5709 89
imp 2840 5710
imp 5711 89
imp 5712 89
imp 1871 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
spec 5706 59 3190
= 963 900
imp 5723 89
all 5724
imp 5725 89
+ 905 435
= 17 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 5726 5732
imp 5733 89
imp 5734 89
imp 898 5735
imp 5736 89
imp 5737 89
imp 247 5738
imp 5739 89
imp 5740 89
all 5741
imp 5742 89
imp 5743 89
all 5744
imp 5745 89
= 69 70
imp 5747 89
imp 1823 5748
imp 5749 89
imp 5750 89
imp 5746 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
spec 5719 5 3190
= 59 59
imp 5758 89
imp 1696 5759
imp 5760 89
imp 5761 89
imp 1371 5762
imp 5763 89
spec 5754 1 3190
mp 1371 3190 3190
mp 1696 3190 3190
refl 59
law 5768
mp 5758 5767 5769
intro 5770
mp 5761 5766 5771
intro 5772
mp 5764 5765 5773
intro 5774
mp 5756 5757 5775
intro 5776
mp 5721 5722 5777
intro 5778
mp 5708 3190 5779
intro 5780
gen 5781
mp 5658 5694 5782
intro 5783
dne 5784
mp 5656 3190 5785
intro 5786
gen 5787
mp 887 5653 5788
intro 5789
dne 5790
gen 5791
gen 5792
mp 2784 5652 5793
intro 5794
= 736 966
imp 5796 89
all 5797
imp 5798 89
+ 971 112
= 17 5800
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
imp 5799 5805
imp 5806 89
imp 5807 89
imp 962 5808
imp 5809 89
imp 5810 89
imp 247 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
= 1 17
+ 51 590
= 302 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 2697
+ 5821 1
= 5827 51
imp 5828 89
all 5829
imp 5830 89
imp 5831 191
imp 5832 89
imp 5826 5833
imp 5834 89
imp 5835 1227
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 1938
imp 5841 89
imp 5842 89
imp 1137 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
+ 51 761
= 302 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 5822
+ 5852 1
= 5858 51
imp 5859 89
all 5860
imp 5861 89
imp 5862 191
imp 5863 89
imp 5857 5864
imp 5865 89
imp 5866 4331
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 1729
imp 5872 89
imp 5873 89
imp 1647 5874
imp 5875 89
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5819 3589
imp 5882 5883
+ 51 794
= 302 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 5853
+ 5885 1
= 5891 51
imp 5892 89
all 5893
imp 5894 89
imp 5895 191
imp 5896 89
imp 5890 5897
imp 5898 89
imp 5899 4508
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5904 1938
imp 5905 89
imp 5906 89
imp 1799 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
= 736 1112
imp 5916 89
all 5917
imp 5918 89
+ 1117 112
= 17 5920
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
imp 5919 5925
imp 5926 89
imp 5927 89
imp 1109 5928
imp 5929 89
imp 5930 89
imp 247 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 104
imp 5915 5940
all 5941
spec 2731 112 3190
spec 5942 5 5943
spec 5884 1 5944
imp 2737 89
all 5946
imp 5947 89
= 302 5231
imp 5948 5949
= 5243 51
imp 5951 89
all 5952
imp 5953 89
imp 5954 191
imp 5955 89
imp 5950 5956
imp 5957 89
imp 5958 2549
imp 5959 89
imp 5960 89
all 5961
imp 5962 89
imp 5963 1729
imp 5964 89
imp 5965 89
imp 1371 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
subst 5974 17 112 3457 3190
mp 5851 5945 5975
mp 1052 5976 3190
refl 5
law 5978
subst 5820 5 1 5977 5979
subst 5819 1 5 5980 3190
mp 925 3190 5981
intro 5982
gen 5983
mp 5269 5270 5984
intro 5985
dne 5986
intro 5987
intro 5988
gen 5989
gen 5990
gen 5991
mp 2768 5795 5992
intro 5993
= 2785 583
imp 5995 89
all 5996
imp 5997 89
imp 5998 191
= 1391 583
imp 6000 89
all 6001
imp 6002 89
= 1396 794
imp 2819 1706
imp 6005 89
imp 6006 89
imp 6004 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 6003 6021
imp 6022 89
imp 5999 6023
imp 6024 89
imp 6025 1729
imp 6026 89
imp 6027 89
imp 1137 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 1052 3589
imp 6036 6037
= 1384 590
imp 6039 89
all 6040
imp 6041 89
imp 6042 191
= 1160 590
imp 6044 89
all 6045
imp 6046 89
= 1165 1102
imp 1421 3317
imp 6049 89
imp 6050 89
imp 6048 6051
imp 6052 89
imp 6053 89
all 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6047 6065
imp 6066 89
imp 6043 6067
imp 6068 89
imp 6069 1938
imp 6070 89
imp 6071 89
imp 1647 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 5819 104
imp 6080 6081
all 6082
spec 1952 17 3190
spec 6083 5 6084
spec 6038 1 6085
imp 5949 89
all 6087
imp 6088 89
+ 51 17
= 6090 6090
imp 6089 6091
+ 5231 1
= 6093 51
imp 6094 89
all 6095
imp 6096 89
imp 6097 2482
imp 6098 89
imp 6092 6099
imp 6100 89
imp 5840 1729
imp 6102 89
imp 6103 89
imp 1137 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 5074 1729
imp 6113 89
imp 6114 89
imp 1137 6115
imp 6116 89
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 5958 6123
imp 6112 6124
imp 5871 1938
imp 6126 89
imp 6127 89
imp 1647 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 2747 5142
imp 6136 6137
all 6138
= 302 6090
imp 6089 6140
imp 6097 191
imp 6142 89
imp 6141 6143
imp 6144 89
imp 6145 2685
imp 2728 6146
all 6147
all 6148
spec 2690 51 3190
spec 6149 17 6150
spec 6139 5 6151
spec 6125 17 6152
mp 2728 6153 3190
imp 5949 5958
= 8 2736
= 25 2701
imp 6157 89
all 6158
imp 6159 89
imp 6160 6156
= 2739 17
imp 6162 89
all 6163
imp 6164 89
imp 6165 191
imp 6166 89
imp 6161 6167
imp 6168 89
imp 6156 6169
all 6170
spec 2694 6090 3190
spec 6171 51 6172
spec 6155 17 6173
refl 6090
law 6175
mp 6091 6174 6176
mp 6101 6154 6177
mp 1949 6086 6178
mp 1336 6179 3190
intro 6180
intro 6181
gen 6182
gen 6183
gen 6184
mp 2732 5994 6185
intro 6186
imp 2458 89
all 6188
imp 5667 431
= 949 17
imp 6191 89
all 6192
imp 6193 89
imp 6194 191
imp 6195 89
imp 6190 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
spec 1962 17 3190
spec 6201 5 6202
imp 1749 1583
= 949 127
imp 6205 89
all 6206
imp 6207 89
imp 6208 191
imp 6209 89
imp 6204 6210
imp 6211 89
= 25 18
= 13 42
= 5 17
imp 6214 6215
spec 46 1 3190
spec 45 5 6217
spec 6216 17 6218
= 135 1
= 1 2402
refl 18
law 6222
subst 6221 18 112 3190 6223
mp 2454 3190 3190
intro 6225
intro 6226
mp 2457 3190 6227
intro 6228
dne 6229
spec 1584 5 3190
mp 2448 6231 3190
intro 6232
mp 1586 6230 6233
subst 6220 112 18 6224 6234
mp 6213 6219 6235
subst 6212 1 5 6236 3190
mp 2453 3190 6237
intro 6238
gen 6239
mp 6189 6203 6240
intro 6241
dne 6242
intro 6243
gen 6244
gen 6245
gen 6246
mp 2695 6187 6247
intro 6248
= 633 583
imp 6250 89
all 6251
imp 6252 89
imp 6253 191
= 1391 127
imp 6255 89
all 6256
imp 6257 89
= 1396 590
imp 1623 1706
imp 6260 89
imp 6261 89
imp 6259 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6258 6276
imp 6277 89
imp 6254 6278
imp 6279 89
imp 6280 1729
imp 6281 89
imp 6282 89
imp 1137 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
all 6289
imp 6290 89
imp 2632 89
all 6292
= 302 954
imp 6294 89
all 6295
imp 6296 89
+ 590 17
= 302 6298
imp 6297 6299
+ 954 1
= 6301 51
imp 6302 89
all 6303
imp 6304 89
imp 6305 191
imp 6306 89
imp 6300 6307
imp 6308 89
imp 6309 2437
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
spec 2446 127 3190
spec 6317 112 6318
= 963 590
imp 6320 89
all 6321
imp 6322 89
imp 6323 191
= 1160 435
imp 6325 89
all 6326
imp 6327 89
= 1165 761
imp 1775 3317
imp 6330 89
imp 6331 89
imp 6329 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6328 6346
imp 6347 89
imp 6324 6348
imp 6349 89
imp 6350 3650
imp 6351 89
imp 6352 89
imp 1647 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
all 6359
imp 6360 89
imp 5605 89
imp 6280 6362
imp 6363 89
imp 6364 89
imp 1990 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
spec 6359 5 3190
spec 6368 1 3190
mp 1871 3190 3190
= 6090 931
imp 930 6374
imp 938 2482
imp 6376 89
imp 6375 6377
imp 6378 89
imp 1158 2482
imp 1202 2490
imp 6381 89
imp 6382 89
imp 991 6383
imp 6384 89
imp 6385 89
imp 1166 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 1164 6400
imp 6401 89
imp 6380 6402
imp 6403 89
imp 6404 89
imp 1154 6405
imp 6406 89
imp 6407 89
all 6408
imp 6409 89
imp 2592 2626
imp 6410 6411
= 302 2880
imp 6413 89
all 6414
imp 6415 89
imp 6416 1139
+ 2880 1
= 6418 51
imp 6419 89
all 6420
imp 6421 89
imp 6422 191
imp 6423 89
imp 6417 6424
imp 6425 89
imp 4300 2482
imp 3701 2490
imp 6428 89
imp 6429 89
imp 991 6430
imp 6431 89
imp 6432 89
imp 4306 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 4305 6447
imp 6448 89
imp 6427 6449
imp 6450 89
imp 6451 89
imp 6426 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 1154 1226
imp 6457 6458
all 6459
+ 1102 127
= 302 6461
imp 6462 89
all 6463
imp 6464 89
= 302 1396
imp 6465 6466
+ 6461 1
= 6468 51
imp 6469 89
all 6470
imp 6471 89
imp 6472 191
imp 6473 89
imp 6467 6474
imp 6475 89
imp 6476 2515
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6466 89
all 6482
imp 6483 89
+ 761 17
= 302 6485
imp 6484 6486
+ 1396 1
= 6488 51
imp 6489 89
all 6490
imp 6491 89
imp 6492 191
imp 6493 89
imp 6487 6494
imp 6495 89
imp 6496 2436
imp 6481 6497
all 6498
all 6499
spec 2525 435 3190
spec 6500 127 6501
spec 6460 1 6502
spec 6412 17 6503
mp 2632 6504 3190
mp 6379 6505 3190
mp 2674 3190 6506
imp 6426 4331
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 3650
imp 6513 89
imp 6514 89
imp 1647 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
= 302 4699
imp 6524 89
all 6525
imp 6526 89
imp 6527 6413
+ 4699 1
= 6529 51
imp 6530 89
all 6531
imp 6532 89
imp 6533 191
imp 6534 89
imp 6528 6535
imp 6536 89
imp 6537 4508
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 5371
imp 6543 89
imp 6544 89
imp 1799 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 1232 5605
imp 1990 6554
imp 6553 6555
= 302 4794
imp 6557 89
all 6558
imp 6559 89
imp 6560 6524
+ 4794 1
= 6562 51
imp 6563 89
all 6564
imp 6565 89
imp 6566 191
imp 6567 89
imp 6561 6568
imp 6569 89
= 7 1102
imp 6571 89
all 6572
imp 6573 89
imp 6574 947
= 5393 5
imp 6576 89
all 6577
imp 6578 89
= 5398 127
imp 5459 1058
imp 6581 89
imp 6582 89
imp 991 6583
imp 6584 89
imp 6585 89
imp 6580 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6579 6600
imp 6601 89
imp 6575 6602
imp 6603 89
imp 6604 89
imp 6570 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 5610
imp 6611 89
imp 6612 89
imp 1028 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 6512 3649
imp 1647 6622
imp 6621 6623
all 6624
= 302 2890
imp 6626 89
all 6627
imp 6628 89
imp 6629 6557
+ 2890 1
= 6631 51
imp 6632 89
all 6633
imp 6634 89
imp 6635 191
imp 6636 89
imp 6630 6637
imp 6638 89
= 7 1000
imp 6640 89
all 6641
imp 6642 89
imp 6643 947
+ 1000 1
= 6645 5
imp 6646 89
all 6647
imp 6648 89
+ 1422 112
= 6650 127
= 633 5410
imp 6652 89
all 6653
imp 6654 89
+ 5415 127
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 6663 89
imp 5407 6664
imp 6665 89
imp 6666 89
imp 247 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 1058
imp 6676 89
imp 6677 89
imp 991 6678
imp 6679 89
imp 6680 89
imp 6651 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6649 6695
imp 6696 89
imp 6644 6697
imp 6698 89
imp 6699 89
imp 6639 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 1729
imp 6706 89
imp 6707 89
imp 1458 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6542 1089
imp 1799 6717
imp 6716 6718
all 6719
all 6720
+ 992 590
= 302 6722
imp 6723 89
all 6724
imp 6725 89
+ 1430 583
= 302 6727
imp 6726 6728
+ 6722 1
= 6730 51
imp 6731 89
all 6732
imp 6733 89
imp 6734 191
imp 6735 89
imp 6729 6736
imp 6737 89
imp 6738 1227
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 1729
imp 6744 89
imp 6745 89
imp 1137 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
+ 1000 435
= 302 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 6462
+ 6755 1
= 6761 51
imp 6762 89
all 6763
imp 6764 89
imp 6765 191
imp 6766 89
imp 6760 6767
imp 6768 89
imp 6769 1083
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 1089
imp 925 6775
imp 6754 6776
all 6777
all 6778
all 6779
spec 2578 435 3190
spec 6780 127 6781
spec 6721 112 6782
spec 6625 5 6783
spec 6556 1 6784
mp 6523 6785 3190
mp 1871 6786 3190
mp 2632 6787 3190
mp 1937 6507 6788
intro 6789
mp 2676 6373 6790
intro 6791
mp 2679 6372 6792
intro 6793
mp 6370 6371 6794
intro 6795
mp 6361 3190 6796
intro 6797
gen 6798
mp 6293 6319 6799
intro 6800
dne 6801
mp 6291 3190 6802
intro 6803
gen 6804
mp 5269 5270 6805
intro 6806
dne 6807
intro 6808
intro 6809
gen 6810
gen 6811
gen 6812
gen 6813
mp 2691 6249 6814
intro 6815
= 112 69
= 127 419
= 435 1
* 127 112
= 64 6820
= 2785 1112
imp 6822 89
all 6823
imp 6824 89
+ 1117 583
= 17 6826
imp 6827 89
all 6828
imp 6829 89
imp 6830 89
imp 6825 6831
imp 6832 89
imp 6833 89
imp 1109 6834
imp 6835 89
imp 6836 89
imp 247 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
= 736 1500
imp 6846 89
all 6847
imp 6848 89
+ 1505 112
= 17 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6849 6855
imp 6856 89
imp 6857 89
imp 1497 6858
imp 6859 89
imp 6860 89
imp 247 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 3589
imp 1525 6870
= 736 1598
imp 6872 89
all 6873
imp 6874 89
+ 1603 112
= 17 6876
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 6875 6881
imp 6882 89
imp 6883 89
imp 1595 6884
imp 6885 89
imp 6886 89
imp 247 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 6895 104
imp 1799 6896
all 6897
spec 1375 435 3190
spec 6898 5 6899
spec 6871 112 6900
mp 1137 6901 3190
mp 6845 6902 3190
subst 5820 5 112 6903 5979
* 127 1
= 6905 6820
= 1 5
= 112 0
imp 1158 6908
* 59 590
= 6910 17
imp 6911 89
imp 1052 6912
imp 6913 89
imp 6914 89
imp 1202 6915
imp 6916 89
imp 6917 89
imp 991 6918
imp 6919 89
imp 6920 89
imp 1166 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 1164 6935
imp 6936 89
imp 6909 6937
imp 6938 89
imp 6939 89
imp 1154 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6512 104
imp 6457 6946
imp 4451 2482
imp 4483 2490
imp 6949 89
imp 6950 89
imp 991 6951
imp 6952 89
imp 6953 89
imp 4459 6954
imp 6955 89
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 4457 6968
imp 6969 89
imp 6948 6970
imp 6971 89
imp 6972 89
imp 6537 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6542 104
imp 6978 6979
all 6980
+ 1000 127
= 302 6982
imp 6983 89
all 6984
imp 6985 89
= 302 1165
imp 6986 6987
+ 6982 1
= 6989 51
imp 6990 89
all 6991
imp 6992 89
imp 6993 191
imp 6994 89
imp 6988 6995
imp 6996 89
imp 6997 2515
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 6997 2549
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 7007 104
imp 7002 7008
all 7009
all 7010
spec 2559 583 3190
spec 7011 435 7012
spec 6981 1 7013
spec 6947 17 7014
mp 1232 7015 3190
mp 6945 7016 3190
refl 1
law 7018
subst 6907 1 17 7017 7019
refl 419
law 7021
subst 6906 17 1 7020 7022
subst 6821 112 5 6904 7023
subst 6819 59 419 7024 3190
intro 7025
mp 1728 3190 3190
intro 7027
intro 7028
mp 2561 3190 7029
intro 7030
dne 7031
mp 1728 7026 7032
intro 7033
mp 1232 3190 3190
intro 7035
intro 7036
mp 2561 3190 7037
intro 7038
dne 7039
mp 1232 7034 7040
intro 7041
mp 2562 3190 3190
intro 7043
intro 7044
mp 2564 3190 7045
intro 7046
dne 7047
mp 2562 7042 7048
intro 7049
mp 1137 3190 3190
intro 7051
intro 7052
mp 2564 3190 7053
intro 7054
dne 7055
mp 1137 7050 7056
intro 7057
mp 2565 7058 3190
mp 6818 3190 7059
intro 7060
gen 7061
mp 2567 3190 7062
intro 7063
dne 7064
mp 6817 3190 7065
intro 7066
gen 7067
mp 2570 3190 7068
intro 7069
dne 7070
intro 7071
intro 7072
intro 7073
gen 7074
gen 7075
gen 7076
gen 7077
gen 7078
mp 2579 6816 7079
intro 7080
imp 582 6908
= 954 435
imp 1028 6915
imp 7084 89
imp 7085 89
imp 1990 7086
imp 7087 89
imp 7088 89
imp 7083 7089
imp 7090 89
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 6194 7103
imp 7104 89
imp 7082 7105
imp 7106 89
imp 582 191
imp 1990 1915
imp 7109 89
imp 7110 89
imp 7083 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
all 7123
imp 7124 89
imp 6194 7125
imp 7126 89
imp 7108 7127
imp 7128 89
= 112 1
imp 7129 7130
imp 7107 7131
imp 5047 947
imp 1525 2605
imp 7134 89
imp 7135 89
imp 5053 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 5052 7150
imp 7151 89
imp 7133 7152
imp 7153 89
imp 5074 104
imp 7154 7155
all 7156
spec 1701 1 3190
spec 1700 112 7158
spec 7157 17 7159
spec 7132 5 7160
mp 2514 7161 3190
imp 946 2482
imp 1028 2490
imp 7164 89
imp 7165 89
imp 991 7166
imp 7167 89
imp 7168 89
imp 955 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 953 7183
imp 7184 89
imp 7163 7185
imp 7186 89
imp 7187 89
imp 942 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 2596 6908
imp 1458 6915
imp 7195 89
imp 7196 89
imp 991 7197
imp 7198 89
imp 7199 89
imp 2602 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 2601 7214
imp 7215 89
imp 7194 7216
imp 7217 89
imp 7218 89
imp 2592 7219
imp 7220 89
imp 7221 89
all 7222
imp 7223 89
imp 942 7187
imp 7224 7225
all 6412
+ 794 127
= 302 7228
imp 7229 89
all 7230
imp 7231 89
imp 7232 6294
+ 7228 1
= 7234 51
imp 7235 89
all 7236
imp 7237 89
imp 7238 191
imp 7239 89
imp 7233 7240
imp 7241 89
imp 7242 2515
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 6309 2436
imp 7247 7248
all 7249
all 7250
spec 2525 127 3190
spec 7251 112 7252
spec 7227 5 7253
spec 7226 1 7254
mp 7193 7255 3190
mp 2477 7256 3190
mp 2548 7162 7257
intro 7258
mp 2514 3190 3190
intro 7260
intro 7261
mp 2516 3190 7262
intro 7263
dne 7264
mp 2514 7259 7265
intro 7266
mp 2477 3190 3190
intro 7268
intro 7269
mp 2516 3190 7270
intro 7271
dne 7272
mp 2477 7267 7273
intro 7274
mp 2517 7275 3190
mp 37 3190 7276
intro 7277
gen 7278
mp 2519 3190 7279
intro 7280
dne 7281
intro 7282
intro 7283
gen 7284
gen 7285
gen 7286
gen 7287
mp 2560 7081 7288
intro 7289
= 169 127
imp 7291 89
all 7292
imp 7293 89
imp 7294 2482
= 128 17
imp 7296 89
all 7297
imp 7298 89
= 1750 435
imp 1990 2493
imp 7301 89
imp 7302 89
imp 7300 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7299 7317
imp 7318 89
imp 7295 7319
imp 7320 89
imp 946 6908
imp 991 7086
imp 7323 89
imp 7324 89
imp 955 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 953 7339
imp 7340 89
imp 7322 7341
imp 7342 89
= 3530 1846
imp 2467 7344
imp 2473 947
imp 7346 89
imp 7345 7347
imp 7348 89
= 3530 931
imp 930 7350
imp 938 947
imp 7352 89
imp 7351 7353
imp 7354 89
imp 942 104
imp 7355 7356
= 3530 926
imp 2582 7358
imp 2588 947
imp 7360 89
imp 7359 7361
imp 7362 89
imp 2592 104
imp 7363 7364
all 7365
= 113 1138
imp 7367 89
all 7368
imp 7369 89
= 18 1143
imp 7370 7371
= 1146 112
imp 7373 89
all 7374
imp 7375 89
imp 7376 947
imp 7377 89
imp 7372 7378
imp 7379 89
= 25 1143
imp 7370 7381
imp 7376 191
imp 7383 89
imp 7382 7384
imp 7385 89
imp 7386 104
imp 7380 7387
all 7388
all 7389
spec 2463 1846 3190
spec 7390 51 7391
spec 7366 1 7392
spec 7357 5 7393
mp 2477 7394 3190
mp 7349 7395 3190
subst 7343 1 5 7396 3190
intro 7397
mp 2514 7398 7265
intro 7399
mp 2477 7400 7273
intro 7401
mp 2517 7402 3190
mp 7321 3190 7403
intro 7404
gen 7405
mp 2519 3190 7406
intro 7407
dne 7408
intro 7409
intro 7410
gen 7411
gen 7412
gen 7413
gen 7414
mp 2526 7290 7415
intro 7416
imp 132 89
= 18 25
= 3126 13
imp 7420 891
all 7421
spec 46 5 3190
spec 7422 1 7423
spec 44 17 7424
= 2402 1
= 1 135
imp 953 89
imp 7428 3836
spec 206 112 3190
spec 7429 17 7430
mp 7418 7431 3190
mp 1586 6230 7432
refl 25
law 7434
subst 7427 25 112 7433 7435
mp 2449 3190 3190
intro 7437
intro 7438
mp 2452 3190 7439
intro 7440
dne 7441
mp 1586 7442 7432
subst 7426 112 25 7436 7443
mp 7419 7425 7444
mp 104 3190 7445
intro 7446
mp 2455 3190 3190
intro 7448
intro 7449
mp 2457 3190 7450
intro 7451
dne 7452
mp 132 7453 3190
subst 6907 1 0 7454 7019
mp 2450 3190 3190
intro 7456
intro 7457
mp 2452 3190 7458
intro 7459
dne 7460
mp 132 7461 3190
subst 3589 0 1 7455 7462
mp 104 3190 7463
intro 7464
mp 7418 7447 7465
intro 7466
dne 7467
intro 7468
intro 7469
gen 7470
gen 7471
gen 7472
gen 7473
mp 2464 7417 7474
intro 7475
imp 2403 89
all 7477
imp 7478 89
= 302 18
imp 7479 7480
+ 2402 1
= 7482 51
imp 7483 89
all 7484
imp 7485 89
imp 7486 191
imp 7487 89
imp 7481 7488
imp 7489 89
imp 7490 89
all 7491
= 25 1846
imp 7493 89
all 7494
imp 7495 89
= 8 2402
imp 7496 7497
= 2405 17
imp 7499 89
all 7500
imp 7501 89
imp 7502 191
imp 7503 89
imp 7498 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
spec 1962 8 3190
spec 7509 51 7510
imp 2554 89
all 7512
imp 7513 89
imp 811 191
= 1587 435
imp 1990 1675
imp 7517 89
imp 7518 89
imp 7516 7519
imp 7520 89
imp 7521 89
all 7522
imp 7523 89
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 117 7533
imp 7534 89
imp 7515 7535
imp 7536 89
imp 7537 89
all 7538
spec 2396 1 3190
spec 2395 5 7540
imp 1088 89
all 7542
imp 7543 89
spec 7542 1 3190
= 3530 2402
imp 2401 7546
imp 2409 947
imp 7548 89
imp 7547 7549
imp 7550 89
imp 7551 7538
imp 7552 89
spec 2552 5 3190
mp 7551 3190 3190
mp 7537 7555 3190
intro 7556
mp 7553 7554 7557
intro 7558
mp 2554 7545 7559
intro 7560
mp 7544 3190 7561
intro 7562
gen 7563
mp 7539 7541 7564
intro 7565
dne 7566
mp 7514 3190 7567
intro 7568
gen 7569
mp 7492 7511 7570
intro 7571
dne 7572
gen 7573
gen 7574
mp 2447 7476 7575
intro 7576
s 369
+ 7578 1
= 7579 17
imp 7580 89
all 7581
imp 7582 89
imp 7583 191
= 25 369
imp 7585 89
all 7586
imp 7587 89
= 1489 844
= 963 2278
imp 7590 89
all 7591
imp 7592 89
+ 2283 435
= 17 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 7593 7599
imp 7600 89
imp 7601 89
imp 2275 7602
imp 7603 89
imp 7604 89
imp 247 7605
imp 7606 89
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
all 7611
imp 7612 89
imp 7613 1551
imp 7614 89
imp 7615 89
imp 7589 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
all 7628
imp 7629 89
imp 7588 7630
imp 7631 89
imp 7584 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
all 7637
imp 2396 7638
all 7639
imp 311 191
= 25 0
imp 7642 89
all 7643
imp 7644 89
= 1489 0
= 963 234
imp 7647 89
all 7648
imp 7649 89
+ 239 435
= 17 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7650 7656
imp 7657 89
imp 7658 89
imp 289 7659
imp 7660 89
imp 7661 89
imp 247 7662
imp 7663 89
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 1551
imp 7671 89
imp 7672 89
imp 7646 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
all 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 7684 89
all 7685
imp 7686 89
imp 7645 7687
imp 7688 89
imp 7641 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
all 7694
ind 2396
imp 315 1964
imp 216 89
all 7698
imp 7699 89
= 1846 0
imp 7670 1999
imp 7702 89
imp 7703 89
imp 7701 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7700 7718
imp 7719 89
imp 7697 7720
imp 7721 89
spec 7692 0 3190
imp 315 7722
spec 2022 0 3190
spec 7724 1 7725
= 0 1
imp 7727 89
imp 7728 315
imp 97 7729
spec 210 0 3190
spec 7730 1 7731
spec 97 1 3190
mp 97 7732 7733
refl 0
law 7735
subst 191 0 1 3190 7736
mp 191 3190 7737
intro 7738
mp 7728 7734 7739
mp 315 7726 7740
mp 7722 7723 7741
intro 7742
mp 7694 3190 7743
intro 7744
imp 315 1844
imp 7670 1880
imp 7747 89
imp 7748 89
imp 7701 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7700 7763
imp 7764 89
imp 7746 7765
imp 7766 89
spec 7692 51 3190
subst 6907 1 0 3190 7019
spec 2078 0 3190
subst 7767 0 1 7769 7770
mp 7767 7768 7771
intro 7772
mp 7694 3190 7773
intro 7774
mp 192 7745 7775
intro 7776
dne 7777
gen 7778
mp 7695 7696 7779
spec 198 1 3190
mp 192 7781 3190
= 2328 112
imp 7783 89
all 7784
imp 7785 89
imp 7786 191
= 113 632
imp 7788 89
all 7789
imp 7790 89
= 1587 964
imp 2362 1675
imp 7793 89
imp 7794 89
imp 7792 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
imp 7800 89
all 7801
imp 7802 89
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7791 7809
imp 7810 89
imp 7787 7811
imp 7812 89
imp 7813 89
all 7814
imp 7815 89
= 633 17
imp 7817 89
all 7818
imp 7819 89
imp 7820 191
= 25 127
imp 7822 89
all 7823
imp 7824 89
= 1489 590
imp 1623 1551
imp 7827 89
imp 7828 89
imp 7826 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7825 7843
imp 7844 89
imp 7821 7845
imp 7846 89
imp 7847 89
all 7848
spec 5692 1 3190
= 2178 127
imp 7851 89
all 7852
imp 7853 89
imp 7854 191
= 128 634
imp 7856 89
all 7857
imp 7858 89
= 1750 1110
imp 2219 1802
imp 7861 89
imp 7862 89
imp 7860 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7859 7877
imp 7878 89
imp 7855 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
= 963 369
imp 7885 89
all 7886
imp 7887 89
imp 7888 191
= 2267 761
imp 1775 2306
imp 7891 89
imp 7892 89
imp 7890 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
all 7905
imp 7906 89
imp 2647 7907
imp 7908 89
imp 7889 7909
imp 7910 89
imp 7911 89
all 7912
= 2785 17
imp 7914 89
all 7915
imp 7916 89
imp 7917 191
= 25 583
imp 7919 89
all 7920
imp 7921 89
= 1489 794
imp 2819 1551
imp 7924 89
imp 7925 89
imp 7923 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7931 89
all 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7922 7940
imp 7941 89
imp 7918 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
spec 7947 6 3190
s 844
+ 7949 1
= 7950 435
imp 7951 89
all 7952
imp 7953 89
imp 7954 191
= 949 844
imp 7956 89
all 7957
imp 7958 89
= 954 1498
= 169 3050
imp 7961 89
all 7962
imp 7963 89
imp 7964 286
all 7965
all 7966
s 1431
* 7968 5
s 7969
= 963 7970
imp 7971 89
all 7972
imp 7973 89
* 1 7970
+ 7975 435
= 17 7976
imp 7977 89
all 7978
imp 7979 89
imp 7980 89
imp 7974 7981
imp 7982 89
imp 7983 89
imp 7967 7984
imp 7985 89
imp 7986 89
imp 247 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
all 7993
imp 7994 89
imp 7995 1915
imp 7996 89
imp 7997 89
imp 7960 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 7959 8012
imp 8013 89
imp 7955 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 7854 216
imp 1799 2225
imp 8021 89
imp 8022 89
imp 2219 8023
imp 8024 89
imp 8025 89
imp 7860 8026
imp 8027 89
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 7859 8040
imp 8041 89
imp 8020 8042
imp 8043 89
spec 8017 8 3190
= 7950 5
imp 8046 89
all 8047
imp 8048 89
= 18 0
imp 8049 8050
= 8 844
imp 8052 89
all 8053
imp 8054 89
= 1846 1498
* 59 926
= 8057 17
imp 8058 89
imp 1052 8059
imp 8060 89
imp 8061 89
imp 1871 8062
imp 8063 89
imp 8064 89
imp 7995 8065
imp 8066 89
imp 8067 89
imp 8056 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8055 8082
imp 8083 89
imp 8051 8084
imp 8085 89
subst 3454 112 168 3190 3456
= 963 112
imp 8088 89
all 8089
imp 8090 89
imp 8091 947
= 113 435
imp 8093 89
all 8094
imp 8095 89
= 1587 761
imp 1775 1650
imp 8098 89
imp 8099 89
imp 8097 8100
imp 8101 89
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8096 8114
imp 8115 89
imp 8092 8116
imp 8117 89
imp 3304 2482
= 128 583
imp 8120 89
all 8121
imp 8122 89
= 1750 794
imp 2819 2493
imp 8125 89
imp 8126 89
imp 8124 8127
imp 8128 89
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8123 8141
imp 8142 89
imp 8119 8143
imp 8144 89
= 2785 632
imp 8146 89
all 8147
imp 8148 89
imp 8149 191
= 2116 794
imp 2819 2155
imp 8152 89
imp 8153 89
imp 8151 8154
imp 8155 89
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
imp 6253 8168
imp 8169 89
imp 8150 8170
imp 8171 89
= 7950 632
imp 8173 89
all 8174
imp 8175 89
imp 8176 7642
= 633 844
imp 8178 89
all 8179
imp 8180 89
= 2116 1498
+ 583 127
* 59 8183
= 8184 17
imp 8185 89
imp 1052 8186
imp 8187 89
imp 8188 89
imp 2152 8189
imp 8190 89
imp 8191 89
imp 7995 8192
imp 8193 89
imp 8194 89
imp 8182 8195
imp 8196 89
imp 8197 89
all 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8181 8209
imp 8210 89
imp 8177 8211
imp 8212 89
imp 8172 8213
imp 8145 8214
imp 3132 947
imp 1421 1061
imp 8217 89
imp 8218 89
imp 3138 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
all 8231
imp 8232 89
imp 3137 8233
imp 8234 89
imp 8216 8235
imp 8236 89
= 1384 634
imp 8238 89
all 8239
imp 8240 89
imp 8241 191
+ 1110 112
= 8243 1102
= 633 2194
imp 8245 89
all 8246
imp 8247 89
+ 2199 127
= 17 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8248 8254
imp 8255 89
imp 8256 89
imp 2191 8257
imp 8258 89
imp 8259 89
imp 247 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 1548
imp 8269 89
imp 8270 89
imp 1421 8271
imp 8272 89
imp 8273 89
imp 8244 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 6323 8288
imp 8289 89
imp 8242 8290
imp 8291 89
s 964
+ 8293 1
= 8294 634
imp 8295 89
all 8296
imp 8297 89
imp 8298 216
= 963 964
imp 8300 89
all 8301
imp 8302 89
= 8243 1596
= 169 3225
imp 8305 89
all 8306
imp 8307 89
imp 8308 286
all 8309
all 8310
s 1175
* 8312 5
s 8313
= 963 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 435
= 17 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
imp 8327 89
imp 8311 8328
imp 8329 89
imp 8330 89
imp 247 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8268 2225
imp 8340 89
imp 8341 89
imp 8339 8342
imp 8343 89
imp 8344 89
imp 8304 8345
imp 8346 89
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8303 8359
imp 8360 89
imp 8299 8361
imp 8362 89
imp 8292 8363
imp 8237 8364
all 8365
= 3031 112
imp 8367 89
all 8368
imp 8369 89
imp 8370 947
= 113 761
imp 8372 89
all 8373
imp 8374 89
= 1587 1000
imp 3077 1650
imp 8377 89
imp 8378 89
imp 8376 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8375 8393
imp 8394 89
imp 8371 8395
imp 8396 89
= 3031 369
imp 8398 89
all 8399
imp 8400 89
imp 8401 191
= 2267 1000
imp 3077 2306
imp 8404 89
imp 8405 89
imp 8403 8406
imp 8407 89
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 8419 89
imp 4065 8420
imp 8421 89
imp 8402 8422
imp 8423 89
s 1110
+ 8425 1
= 8426 369
imp 8427 89
all 8428
imp 8429 89
imp 8430 216
= 736 1110
imp 8432 89
all 8433
imp 8434 89
= 2267 1001
= 169 3375
imp 8437 89
all 8438
imp 8439 89
imp 8440 286
all 8441
all 8442
s 3050
* 8444 5
s 8445
= 963 8446
imp 8447 89
all 8448
imp 8449 89
* 1 8446
+ 8451 435
= 17 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8450 8457
imp 8458 89
imp 8459 89
imp 8443 8460
imp 8461 89
imp 8462 89
imp 247 8463
imp 8464 89
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 2365
imp 8472 89
imp 8473 89
imp 8436 8474
imp 8475 89
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8435 8488
imp 8489 89
imp 8431 8490
imp 8491 89
imp 8424 8492
imp 8397 8493
all 8494
all 8495
spec 2391 127 3190
spec 8496 17 8497
spec 8366 5 8498
spec 8215 1 8499
mp 8118 8500 3190
mp 7911 8501 3190
subst 8086 168 112 8087 8502
mp 8044 8045 8503
intro 8504
mp 8019 3190 8505
intro 8506
gen 8507
mp 7913 7948 8508
intro 8509
dne 8510
mp 7884 3190 8511
intro 8512
gen 8513
mp 7849 7850 8514
intro 8515
dne 8516
mp 7816 3190 8517
intro 8518
gen 8519
mp 196 7782 8520
intro 8521
dne 8522
mp 7637 3190 8523
intro 8524
+ 270 1
= 8526 5
imp 8527 89
all 8528
imp 8529 89
imp 8530 1844
= 8 168
imp 8532 89
all 8533
imp 8534 89
= 1846 634
= 169 1596
imp 8537 89
all 8538
imp 8539 89
imp 8540 286
all 8541
all 8542
* 8425 5
s 8544
= 963 8545
imp 8546 89
all 8547
imp 8548 89
* 1 8545
+ 8550 435
= 17 8551
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 8549 8556
imp 8557 89
imp 8558 89
imp 8543 8559
imp 8560 89
imp 8561 89
imp 247 8562
imp 8563 89
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
all 8568
imp 8569 89
imp 8570 1880
imp 8571 89
imp 8572 89
imp 8536 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
all 8579
imp 8580 89
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
all 8585
imp 8586 89
imp 8535 8587
imp 8588 89
imp 8531 8589
imp 8590 89
spec 7635 51 3190
= 7579 5
imp 8593 89
all 8594
imp 8595 89
imp 8596 1844
= 8 369
imp 8598 89
all 8599
imp 8600 89
= 1846 844
imp 7613 1880
imp 8603 89
imp 8604 89
imp 8602 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
all 8617
imp 8618 89
imp 8601 8619
imp 8620 89
imp 8597 8621
imp 8622 89
spec 2078 6 3190
subst 8623 0 1 7769 8624
mp 8591 8592 8625
intro 8626
mp 7637 3190 8627
intro 8628
mp 192 8525 8629
intro 8630
dne 8631
gen 8632
intro 8633
gen 8634
mp 7640 7780 8635
mp 2397 7577 8636
intro 8637
imp 1581 89
imp 2993 89
= 17 112
imp 8641 89
imp 7130 89
= 633 5
imp 8644 89
all 8645
imp 8646 89
imp 8643 8647
imp 706 8648
spec 210 17 3190
spec 8649 112 8650
imp 3831 89
imp 8652 3836
spec 1379 112 3190
spec 8653 17 8654
mp 8639 8655 3190
mp 1586 8651 8656
subst 3458 17 112 3190 3460
mp 2993 3190 8658
intro 8659
mp 8642 8657 8660
imp 2182 8050
imp 2152 8062
imp 8663 89
imp 8664 89
imp 2219 8665
imp 8666 89
imp 8667 89
imp 2184 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
imp 638 8682
imp 8683 89
imp 8662 8684
imp 8685 89
imp 2110 947
imp 2152 1058
imp 8688 89
imp 8689 89
imp 1775 8690
imp 8691 89
imp 8692 89
imp 2117 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 2115 8707
imp 8708 89
imp 8687 8709
imp 8710 89
imp 1744 2482
imp 1775 2493
imp 8713 89
imp 8714 89
imp 1751 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
all 8727
imp 8728 89
imp 1749 8729
imp 8730 89
imp 8712 8731
imp 8732 89
= 3473 435
imp 2789 6908
imp 2819 7086
imp 8736 89
imp 8737 89
imp 2795 8738
imp 8739 89
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 2794 8752
imp 8753 89
imp 8735 8754
imp 8755 89
= 2785 634
imp 8757 89
all 8758
imp 8759 89
imp 8760 191
= 963 583
imp 8762 89
all 8763
imp 8764 89
= 8243 794
imp 2819 8271
imp 8767 89
imp 8768 89
imp 8766 8769
imp 8770 89
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
all 8781
imp 8782 89
imp 8765 8783
imp 8784 89
imp 8761 8785
imp 8786 89
= 7950 634
imp 8788 89
all 8789
imp 8790 89
= 113 0
imp 8791 8792
= 963 844
imp 8794 89
all 8795
imp 8796 89
= 8243 1498
+ 590 127
* 59 8799
= 8800 17
imp 8801 89
imp 1052 8802
imp 8803 89
imp 8804 89
imp 8268 8805
imp 8806 89
imp 8807 89
imp 7995 8808
imp 8809 89
imp 8810 89
imp 8798 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8822 89
all 8823
imp 8824 89
imp 8797 8825
imp 8826 89
imp 8793 8827
imp 8828 89
imp 8787 8829
imp 8756 8830
imp 8734 8831
= 3478 583
imp 1388 947
imp 1421 2605
imp 8835 89
imp 8836 89
imp 1397 8837
imp 8838 89
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
all 8849
imp 8850 89
imp 1395 8851
imp 8852 89
imp 8834 8853
imp 8854 89
= 1384 844
imp 8856 89
all 8857
imp 8858 89
imp 8859 191
= 2785 590
imp 8861 89
all 8862
imp 8863 89
+ 1498 112
= 8865 1102
= 633 7970
imp 8867 89
all 8868
imp 8869 89
+ 7975 127
= 17 8871
imp 8872 89
all 8873
imp 8874 89
imp 8875 89
imp 8870 8876
imp 8877 89
imp 8878 89
imp 7967 8879
imp 8880 89
imp 8881 89
imp 247 8882
imp 8883 89
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 1548
imp 8891 89
imp 8892 89
imp 1421 8893
imp 8894 89
imp 8895 89
imp 8866 8896
imp 8897 89
imp 8898 89
all 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
imp 8864 8910
imp 8911 89
imp 8860 8912
imp 8913 89
= 8294 844
imp 8915 89
all 8916
imp 8917 89
imp 8918 216
= 2785 964
imp 8920 89
all 8921
imp 8922 89
= 8865 1596
imp 8890 2225
imp 8925 89
imp 8926 89
imp 8339 8927
imp 8928 89
imp 8929 89
imp 8924 8930
imp 8931 89
imp 8932 89
all 8933
imp 8934 89
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8923 8944
imp 8945 89
imp 8919 8946
imp 8947 89
imp 8914 8948
imp 8855 8949
imp 8833 8950
all 8951
+ 844 17
= 8953 590
imp 3621 947
imp 3077 1205
imp 8956 89
imp 8957 89
imp 3627 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 3626 8972
imp 8973 89
imp 8955 8974
imp 8975 89
= 3031 964
imp 8977 89
all 8978
imp 8979 89
imp 8980 191
= 1384 761
imp 8982 89
all 8983
imp 8984 89
+ 1596 112
= 8986 1000
= 633 8314
imp 8988 89
all 8989
imp 8990 89
+ 8319 127
= 17 8992
imp 8993 89
all 8994
imp 8995 89
imp 8996 89
imp 8991 8997
imp 8998 89
imp 8999 89
imp 8311 9000
imp 9001 89
imp 9002 89
imp 247 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 1548
imp 9012 89
imp 9013 89
imp 3077 9014
imp 9015 89
imp 9016 89
imp 8987 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 8985 9031
imp 9032 89
imp 8981 9033
imp 9034 89
= 8426 964
imp 9036 89
all 9037
imp 9038 89
imp 9039 216
= 1384 1110
imp 9041 89
all 9042
imp 9043 89
= 8986 1001
imp 9011 2225
imp 9046 89
imp 9047 89
imp 8471 9048
imp 9049 89
imp 9050 89
imp 9045 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9044 9065
imp 9066 89
imp 9040 9067
imp 9068 89
imp 9035 9069
imp 8976 9070
imp 8954 9071
all 9072
all 9073
= 2080 761
imp 3210 947
imp 3252 2085
imp 9077 89
imp 9078 89
imp 3216 9079
imp 9080 89
imp 9081 89
all 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
all 9091
imp 9092 89
imp 3215 9093
imp 9094 89
imp 9076 9095
imp 9096 89
= 3206 632
imp 9098 89
all 9099
imp 9100 89
imp 9101 191
= 633 794
imp 9103 89
all 9104
imp 9105 89
= 2116 1430
imp 3252 2155
imp 9108 89
imp 9109 89
imp 9107 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9106 9124
imp 9125 89
imp 9102 9126
imp 9127 89
+ 2276 1
= 9129 632
imp 9130 89
all 9131
imp 9132 89
imp 9133 216
= 633 1498
imp 9135 89
all 9136
imp 9137 89
= 2116 1431
= 169 5408
imp 9140 89
all 9141
imp 9142 89
imp 9143 286
all 9144
all 9145
s 3225
* 9147 5
s 9148
= 963 9149
imp 9150 89
all 9151
imp 9152 89
* 1 9149
+ 9154 435
= 17 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9153 9160
imp 9161 89
imp 9162 89
imp 9146 9163
imp 9164 89
imp 9165 89
imp 247 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 2228
imp 9175 89
imp 9176 89
imp 9139 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 9188 89
all 9189
imp 9190 89
imp 9138 9191
imp 9192 89
imp 9134 9193
imp 9194 89
imp 9128 9195
imp 9097 9196
imp 9075 9197
all 9198
all 9199
all 9200
spec 2256 127 3190
spec 9201 112 9202
spec 9074 1 9203
spec 8952 17 9204
spec 8832 5 9205
mp 2263 9206 3190
mp 8733 9207 3190
mp 8711 9208 3190
mp 8686 3190 9209
intro 9210
gen 9211
mp 2265 8661 9212
intro 9213
dne 9214
mp 2386 3190 9215
intro 9216
imp 2182 191
imp 2219 2155
imp 9219 89
imp 9220 89
imp 2184 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 638 9235
imp 9236 89
imp 9218 9237
imp 9238 89
= 1 18
= 13 51
= 736 112
imp 9242 89
all 9243
imp 9244 89
imp 9245 1844
= 113 112
imp 9247 89
all 9248
imp 9249 89
= 1587 583
imp 1647 1877
imp 9252 89
imp 9253 89
imp 1525 9254
imp 9255 89
imp 9256 89
imp 9251 9257
imp 9258 89
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9250 9271
imp 9272 89
imp 9246 9273
imp 9274 89
imp 9245 947
imp 1525 1650
imp 9277 89
imp 9278 89
imp 9251 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
imp 9250 9293
imp 9294 89
imp 9276 9295
imp 9296 89
= 633 127
imp 9298 89
all 9299
imp 9300 89
imp 9301 2482
= 128 127
imp 9303 89
all 9304
imp 9305 89
= 1750 590
imp 1623 2493
imp 9308 89
imp 9309 89
imp 9307 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9306 9324
imp 9325 89
imp 9302 9326
imp 9327 89
imp 9301 191
imp 1623 1802
imp 9330 89
imp 9331 89
imp 9307 9332
imp 9333 89
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
all 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
imp 9306 9346
imp 9347 89
imp 9329 9348
imp 9349 89
imp 9350 3589
imp 9328 9351
imp 1906 947
imp 1775 1061
imp 9354 89
imp 9355 89
imp 1912 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
all 9368
imp 9369 89
imp 1911 9370
imp 9371 89
imp 9353 9372
imp 9373 89
imp 1936 104
imp 9374 9375
all 9376
= 2785 112
imp 9378 89
all 9379
imp 9380 89
imp 9381 947
= 113 583
imp 9383 89
all 9384
imp 9385 89
= 1587 794
imp 2819 1650
imp 9388 89
imp 9389 89
imp 9387 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 89
all 9402
imp 9403 89
imp 9386 9404
imp 9405 89
imp 9382 9406
imp 9407 89
imp 9381 191
imp 2819 1675
imp 9410 89
imp 9411 89
imp 9387 9412
imp 9413 89
imp 9414 89
all 9415
imp 9416 89
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
all 9421
imp 9422 89
imp 9423 89
all 9424
imp 9425 89
imp 9386 9426
imp 9427 89
imp 9409 9428
imp 9429 89
imp 9430 104
imp 9408 9431
all 9432
all 9433
spec 1701 17 3190
spec 9434 17 9435
spec 9377 5 9436
spec 9352 51 9437
subst 2514 112 17 3190 3190
mp 9297 9438 9439
spec 1901 17 3190
mp 9275 9440 9441
subst 5820 5 51 9442 5979
= 302 51
imp 2176 191
imp 2110 9445
imp 7944 191
imp 7917 9447
all 9448
spec 1576 112 3190
spec 9449 168 9450
spec 9446 1 9451
= 7 632
imp 9453 89
all 9454
imp 9455 89
spec 92 168 3190
subst 9456 17 112 3457 9457
mp 2261 9452 9458
mp 2327 9459 3190
subst 6907 1 0 9460 7019
add0 51
law 9462
subst 9444 0 1 9461 9463
subst 9241 51 5 9443 9464
refl 8
law 9466
subst 9240 8 51 9465 9467
imp 9456 1844
= 2116 127
imp 2152 1877
imp 9471 89
imp 9472 89
imp 991 9473
imp 9474 89
imp 9475 89
imp 9470 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
all 9482
imp 9483 89
imp 9484 89
all 9485
imp 9486 89
imp 9487 89
all 9488
imp 9489 89
imp 8647 9490
imp 9491 89
imp 9469 9492
imp 9493 89
= 369 193
refl 168
law 9496
subst 9495 17 112 3457 9497
spec 1901 168 3190
subst 9494 168 369 9498 9499
subst 9239 51 8 9468 9500
mp 2386 3190 9501
intro 9502
mp 8640 9217 9503
intro 9504
dne 9505
mp 2386 3190 9506
intro 9507
= 13 0
imp 1823 191
imp 1744 9510
spec 9449 17 9450
spec 9511 5 9512
mp 1581 9513 3190
mp 1671 9514 3190
subst 5820 5 0 9515 5979
= 2 0
= 113 369
imp 9518 89
all 9519
imp 9520 89
imp 706 3831
imp 1744 9522
= 2785 5
imp 9524 89
all 9525
imp 9526 89
imp 108 9527
imp 7917 9528
all 9529
spec 125 369 3190
spec 9530 17 9531
spec 9523 168 9532
mp 1581 9533 3190
spec 102 17 3190
mp 9521 9534 9535
mp 2261 9452 9536
mp 2327 9537 3190
subst 6907 1 0 9538 7019
add0 0
law 9540
subst 9517 0 1 9539 9541
subst 9509 0 5 9516 9542
subst 9240 8 0 9543 9467
= 2178 5
imp 9545 89
all 9546
imp 9547 89
imp 9548 1964
= 8 634
imp 9550 89
all 9551
imp 9552 89
= 1846 1110
imp 2219 1999
imp 9555 89
imp 9556 89
imp 9554 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 9562 89
all 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9553 9571
imp 9572 89
imp 9549 9573
imp 9574 89
imp 9548 9575
spec 2022 369 3190
spec 9576 168 9577
= 2178 6
imp 9579 89
all 9580
imp 9581 89
imp 3831 9582
spec 175 369 3190
spec 9583 17 9584
mp 1581 9585 3190
mp 2332 9578 9586
subst 9239 0 8 9544 9587
mp 2386 3190 9588
intro 9589
mp 8639 9508 9590
intro 9591
dne 9592
intro 9593
intro 9594
gen 9595
gen 9596
gen 9597
gen 9598
mp 2392 8638 9599
intro 9600
imp 5939 89
all 9602
spec 888 127 3190
imp 8791 8050
imp 8268 8062
imp 9606 89
imp 9607 89
imp 7995 9608
imp 9609 89
imp 9610 89
imp 8798 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 8797 9625
imp 9626 89
imp 9605 9627
imp 9628 89
imp 8918 4993
* 59 1143
= 9631 17
imp 9632 89
imp 1052 9633
imp 9634 89
imp 9635 89
imp 8890 9636
imp 9637 89
imp 9638 89
imp 8339 9639
imp 9640 89
imp 9641 89
imp 8924 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
all 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9653 89
all 9654
imp 9655 89
imp 8923 9656
imp 9657 89
imp 9630 9658
imp 9659 89
imp 9039 7701
* 59 1138
= 9662 17
imp 9663 89
imp 1052 9664
imp 9665 89
imp 9666 89
imp 9011 9667
imp 9668 89
imp 9669 89
imp 8471 9670
imp 9671 89
imp 9672 89
imp 9045 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9044 9687
imp 9688 89
imp 9661 9689
imp 9690 89
* 634 1
* 899 9692
* 9693 1846
* 964 17
= 9694 9695
* 1110 112
s 9697
+ 9698 1
= 9699 8545
imp 9700 89
all 9701
imp 9702 89
+ 8550 9697
= 17 9704
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
imp 9703 9709
imp 9710 89
imp 9711 89
imp 8543 9712
imp 9713 89
imp 9714 89
imp 247 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
* 1498 127
s 9724
+ 9725 1
= 9726 2278
imp 9727 89
all 9728
imp 9729 89
+ 2283 9724
= 17 9731
imp 9732 89
all 9733
imp 9734 89
imp 9735 89
imp 9730 9736
imp 9737 89
imp 9738 89
imp 2275 9739
imp 9740 89
imp 9741 89
imp 247 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
* 1596 435
s 9751
+ 9752 1
= 9753 2127
imp 9754 89
all 9755
imp 9756 89
+ 2132 9751
= 17 9758
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
imp 9757 9763
imp 9764 89
imp 9765 89
imp 2124 9766
imp 9767 89
imp 9768 89
imp 247 9769
imp 9770 89
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
all 9775
imp 9776 89
+ 844 634
= 9778 964
+ 964 844
= 9780 1110
* 1001 583
s 9782
+ 9783 1
= 9784 2194
imp 9785 89
all 9786
imp 9787 89
+ 2199 9782
= 17 9789
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 9788 9794
imp 9795 89
imp 9796 89
imp 2191 9797
imp 9798 89
imp 9799 89
imp 247 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
= 736 2278
imp 9809 89
all 9810
imp 9811 89
+ 2283 112
= 17 9813
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 9812 9818
imp 9819 89
imp 9820 89
imp 2275 9821
imp 9822 89
imp 9823 89
imp 247 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
* 9695 1
* 9833 931
= 9834 9697
= 9129 1110
imp 9836 89
all 9837
imp 9838 89
= 931 0
imp 9839 9840
= 3031 1498
imp 9842 89
all 9843
imp 9844 89
+ 1001 112
= 9846 1431
= 633 8446
imp 9848 89
all 9849
imp 9850 89
+ 8451 127
= 17 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9851 9857
imp 9858 89
imp 9859 89
imp 8443 9860
imp 9861 89
imp 9862 89
imp 247 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
* 59 2880
= 9872 17
imp 9873 89
imp 1052 9874
imp 9875 89
imp 9876 89
imp 9871 9877
imp 9878 89
imp 9879 89
imp 9174 9880
imp 9881 89
imp 9882 89
imp 9847 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
imp 9845 9897
imp 9898 89
imp 9841 9899
imp 9900 89
imp 9835 9901
imp 9832 9902
imp 9777 9903
imp 9808 9904
imp 9781 9905
+ 1110 964
= 9907 1498
* 1431 590
s 9909
+ 9910 1
= 9911 7970
imp 9912 89
all 9913
imp 9914 89
+ 7975 9909
= 17 9916
imp 9917 89
all 9918
imp 9919 89
imp 9920 89
imp 9915 9921
imp 9922 89
imp 9923 89
imp 7967 9924
imp 9925 89
imp 9926 89
imp 247 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
= 736 2127
imp 9936 89
all 9937
imp 9938 89
+ 2132 112
= 17 9940
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
imp 9939 9945
imp 9946 89
imp 9947 89
imp 2124 9948
imp 9949 89
imp 9950 89
imp 247 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
= 8057 9724
+ 2125 1
= 9961 1498
imp 9962 89
all 9963
imp 9964 89
= 926 0
imp 9965 9966
= 3206 1596
imp 9968 89
all 9969
imp 9970 89
+ 1431 112
= 9972 1175
= 169 5519
imp 9974 89
all 9975
imp 9976 89
imp 9977 286
all 9978
all 9979
s 3375
* 9981 5
s 9982
= 963 9983
imp 9984 89
all 9985
imp 9986 89
* 1 9983
+ 9988 435
= 17 9989
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9987 9994
imp 9995 89
imp 9996 89
imp 9980 9997
imp 9998 89
imp 9999 89
imp 247 10000
imp 10001 89
imp 10002 89
all 10003
imp 10004 89
imp 10005 89
all 10006
imp 10007 89
= 633 9149
imp 10009 89
all 10010
imp 10011 89
+ 9154 127
= 17 10013
imp 10014 89
all 10015
imp 10016 89
imp 10017 89
imp 10012 10018
imp 10019 89
imp 10020 89
imp 9146 10021
imp 10022 89
imp 10023 89
imp 247 10024
imp 10025 89
imp 10026 89
all 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
* 59 4699
= 10033 17
imp 10034 89
imp 1052 10035
imp 10036 89
imp 10037 89
imp 10032 10038
imp 10039 89
imp 10040 89
imp 10008 10041
imp 10042 89
imp 10043 89
imp 9973 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 9971 10058
imp 10059 89
imp 9967 10060
imp 10061 89
imp 9960 10062
imp 9959 10063
imp 8268 10064
imp 9935 10065
imp 9908 10066
all 10067
+ 1498 1110
= 10069 1596
= 736 2194
imp 10071 89
all 10072
imp 10073 89
+ 2199 112
= 17 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10074 10080
imp 10081 89
imp 10082 89
imp 2191 10083
imp 10084 89
imp 10085 89
imp 247 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 10093 89
+ 2192 1
= 10095 1596
imp 10096 89
all 10097
imp 10098 89
= 1143 0
imp 10099 10100
= 3356 1001
imp 10102 89
all 10103
imp 10104 89
+ 1175 112
= 10106 3050
s 5400
= 169 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 286
all 10113
all 10114
s 5408
* 10116 5
s 10117
= 963 10118
imp 10119 89
all 10120
imp 10121 89
* 1 10118
+ 10123 435
= 17 10124
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 10122 10129
imp 10130 89
imp 10131 89
imp 10115 10132
imp 10133 89
imp 10134 89
imp 247 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
= 633 9983
imp 10144 89
all 10145
imp 10146 89
+ 9988 127
= 17 10148
imp 10149 89
all 10150
imp 10151 89
imp 10152 89
imp 10147 10153
imp 10154 89
imp 10155 89
imp 9980 10156
imp 10157 89
imp 10158 89
imp 247 10159
imp 10160 89
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
all 10165
imp 10166 89
* 59 4794
= 10168 17
imp 10169 89
imp 1052 10170
imp 10171 89
imp 10172 89
imp 10167 10173
imp 10174 89
imp 10175 89
imp 10143 10176
imp 10177 89
imp 10178 89
imp 10107 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
all 10185
imp 10186 89
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
all 10191
imp 10192 89
imp 10105 10193
imp 10194 89
imp 10101 10195
imp 10196 89
imp 9632 10197
imp 10094 10198
imp 8890 10199
imp 8339 10200
imp 10070 10201
all 10202
all 10203
+ 7968 1
= 10205 1001
imp 10206 89
all 10207
imp 10208 89
= 1138 0
imp 10209 10210
= 5387 1431
imp 10212 89
all 10213
imp 10214 89
+ 3050 112
= 10216 3225
s 5511
= 169 10218
imp 10219 89
all 10220
imp 10221 89
imp 10222 286
all 10223
all 10224
s 5519
* 10226 5
s 10227
= 963 10228
imp 10229 89
all 10230
imp 10231 89
* 1 10228
+ 10233 435
= 17 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10232 10239
imp 10240 89
imp 10241 89
imp 10225 10242
imp 10243 89
imp 10244 89
imp 247 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
= 633 10118
imp 10254 89
all 10255
imp 10256 89
+ 10123 127
= 17 10258
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 10257 10263
imp 10264 89
imp 10265 89
imp 10115 10266
imp 10267 89
imp 10268 89
imp 247 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
all 10275
imp 10276 89
* 59 2890
= 10278 17
imp 10279 89
imp 1052 10280
imp 10281 89
imp 10282 89
imp 10277 10283
imp 10284 89
imp 10285 89
imp 10253 10286
imp 10287 89
imp 10288 89
imp 10217 10289
imp 10290 89
imp 10291 89
all 10292
imp 10293 89
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
all 10301
imp 10302 89
imp 10215 10303
imp 10304 89
imp 10211 10305
imp 10306 89
imp 9663 10307
imp 1052 10308
imp 9011 10309
imp 8471 10310
imp 9045 10311
all 10312
all 10313
all 10314
+ 8312 1
= 10316 1431
imp 10317 89
all 10318
imp 10319 89
imp 10320 1389
= 5500 1175
imp 10322 89
all 10323
imp 10324 89
+ 3225 112
= 10326 3375
v n21
s 10328
= 169 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 286
all 10334
all 10335
s 10108
* 10337 5
s 10338
= 963 10339
imp 10340 89
all 10341
imp 10342 89
* 1 10339
+ 10344 435
= 17 10345
imp 10346 89
all 10347
imp 10348 89
imp 10349 89
imp 10343 10350
imp 10351 89
imp 10352 89
imp 10336 10353
imp 10354 89
imp 10355 89
imp 247 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
= 633 10228
imp 10365 89
all 10366
imp 10367 89
+ 10233 127
= 17 10369
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 10368 10374
imp 10375 89
imp 10376 89
imp 10225 10377
imp 10378 89
imp 10379 89
imp 247 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 1464
imp 10389 89
imp 10390 89
imp 10364 10391
imp 10392 89
imp 10393 89
imp 10327 10394
imp 10395 89
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 89
all 10406
imp 10407 89
imp 10325 10408
imp 10409 89
imp 10321 10410
imp 10411 89
imp 1527 10412
imp 1052 10413
imp 9871 10414
imp 9174 10415
imp 9847 10416
all 10417
all 10418
all 10419
all 10420
= 1489 1175
+ 8444 1
= 10423 583
imp 10424 89
all 10425
imp 10426 89
imp 10427 1389
= 1391 3050
imp 10429 89
all 10430
imp 10431 89
= 1396 5408
v n22
s 10434
= 169 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 286
all 10440
all 10441
s 10218
* 10443 5
s 10444
= 963 10445
imp 10446 89
all 10447
imp 10448 89
* 1 10445
+ 10450 435
= 17 10451
imp 10452 89
all 10453
imp 10454 89
imp 10455 89
imp 10449 10456
imp 10457 89
imp 10458 89
imp 10442 10459
imp 10460 89
imp 10461 89
imp 247 10462
imp 10463 89
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
imp 10470 1467
imp 10471 89
imp 10472 89
imp 10433 10473
imp 10474 89
imp 10475 89
all 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10432 10487
imp 10488 89
imp 10428 10489
imp 10490 89
imp 1527 10491
imp 1052 10492
imp 1137 10493
imp 10008 10494
imp 10422 10495
all 10496
all 10497
all 10498
all 10499
all 10500
spec 1842 964 3190
spec 10501 844 10502
spec 10421 1846 10503
spec 10315 634 10504
spec 10204 9695 10505
spec 10068 899 10506
spec 9906 9692 10507
= 9780 1
+ 844 435
s 10510
+ 964 583
s 10512
= 10513 193
refl 10511
law 10515
subst 10514 10510 590 3190 10516
+ 51 3878
+ 51 10518
= 1 10513
= 10513 1
+ 10518 51
+ 51 3963
+ 10523 51
= 10524 1
+ 3878 51
+ 51 10526
+ 3963 51
+ 51 10528
= 10529 302
= 10528 1
+ 435 2696
+ 583 302
+ 51 1391
= 10533 10534
+ 590 8
+ 5 1160
= 10536 10537
all 10538
spec 34 435 3190
spec 10539 51 10540
spec 10535 583 10541
+ 435 2957
+ 583 2951
= 10544 1391
+ 1 590
= 1160 10546
spec 15 583 3190
spec 10547 51 10548
refl 10543
law 10550
subst 10545 2957 2696 10549 10551
+ 3963 1
+ 583 1160
= 10553 10554
+ 590 5
+ 10556 1
= 10557 10536
all 10558
spec 23 435 3190
spec 10559 583 10560
spec 10555 51 10561
subst 10531 10543 10532 10552 10562
subst 10531 10532 10518 10542 10563
refl 10527
law 10565
subst 10530 10526 10518 10564 10566
+ 10523 1
+ 51 10553
= 10568 10569
spec 3534 3878 3535
spec 10570 51 10571
subst 10525 10527 10519 10567 10572
s 10518
= 1 10524
+ 10518 0
s 10576
+ 10523 0
s 10578
= 10579 193
add0 10518
law 10581
refl 10577
law 10583
subst 10580 10576 10518 10582 10584
addS 10518 0
law 10586
subst 10525 10577 10574 10585 10587
refl 10522
law 10589
subst 10575 10522 10574 10588 10590
= 10512 1
+ 2696 435
+ 5821 583
= 10594 1
+ 51 926
+ 51 1143
= 10597 302
spec 10547 435 10548
refl 10596
law 10600
subst 10598 926 3878 10599 10601
+ 51 1160
= 5827 10603
spec 3534 583 3535
spec 10604 435 10605
subst 10595 10596 10518 10602 10606
+ 1 583
= 10512 10608
= 964 1
= 1 2951
= 2951 1
+ 583 0
s 10613
+ 590 0
s 10615
= 10616 193
add0 583
law 10618
refl 10614
law 10620
subst 10617 10613 583 10619 10621
addS 583 0
law 10623
subst 10612 10614 844 10622 10624
refl 2957
law 10626
subst 10611 2957 844 10625 10627
subst 10610 2957 2696 10549 10628
refl 10510
law 10630
subst 10609 844 2696 10629 10631
subst 10592 10593 10518 10607 10632
subst 10514 10510 10518 10633 10516
subst 10521 10574 10522 10591 10634
subst 10521 10522 10519 10573 10635
subst 10520 10511 10519 10636 10516
+ 2696 2701
+ 5821 2696
= 10639 1
+ 583 2701
+ 51 10641
+ 590 2696
+ 51 10643
= 10644 302
= 10643 1
+ 590 302
= 10647 10603
+ 761 8
+ 5 3671
= 10649 10650
all 10651
spec 34 583 3190
spec 10652 51 10653
spec 10648 435 10654
subst 10646 10596 10518 10602 10655
refl 10642
law 10657
subst 10645 10641 10518 10656 10658
spec 10604 2701 10605
subst 10640 10642 10519 10659 10660
+ 2696 634
+ 5821 844
= 10663 5827
= 844 1
= 1391 10608
spec 15 435 3190
spec 10666 51 10667
= 1 2957
= 2957 1
= 10614 193
add0 435
law 10672
refl 3546
law 10674
subst 10671 3545 435 10673 10675
addS 435 0
law 10677
subst 10670 3546 634 10676 10678
refl 2996
law 10680
subst 10669 2996 634 10679 10681
subst 10665 2996 2701 10668 10682
refl 10662
law 10684
subst 10664 634 2701 10683 10685
+ 1 844
= 9780 10687
refl 9778
law 10689
subst 10688 844 2696 10629 10690
subst 10509 10662 10638 10686 10691
subst 10509 10638 10519 10661 10692
subst 10509 10519 10511 10637 10693
subst 10509 10511 964 10517 10694
mp 9779 10508 10695
= 736 1003
imp 10697 89
all 10698
imp 10699 89
+ 1008 112
= 17 10701
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 10700 10706
imp 10707 89
imp 10708 89
imp 999 10709
imp 10710 89
imp 10711 89
imp 247 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
* 1001 112
s 10721
+ 10722 1
= 10723 2194
imp 10724 89
all 10725
imp 10726 89
+ 2199 10721
= 17 10728
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 10727 10733
imp 10734 89
imp 10735 89
imp 2191 10736
imp 10737 89
imp 10738 89
imp 247 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10720 10747
spec 884 590 3190
spec 10748 17 10749
mp 1623 10750 3190
mp 9777 10696 10751
* 1596 112
s 10753
+ 10754 1
= 10755 2127
imp 10756 89
all 10757
imp 10758 89
+ 2132 10753
= 17 10760
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 10759 10765
imp 10766 89
imp 10767 89
imp 2124 10768
imp 10769 89
imp 10770 89
imp 247 10771
imp 10772 89
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 6895 10779
spec 884 583 3190
spec 10780 5 10781
mp 1647 10782 3190
mp 9750 10752 10783
* 1498 112
s 10785
+ 10786 1
= 10787 2278
imp 10788 89
all 10789
imp 10790 89
+ 2283 10785
= 17 10792
imp 10793 89
all 10794
imp 10795 89
imp 10796 89
imp 10791 10797
imp 10798 89
imp 10799 89
imp 2275 10800
imp 10801 89
imp 10802 89
imp 247 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 89
all 10809
imp 10810 89
imp 6869 10811
spec 884 435 3190
spec 10812 1 10813
mp 5939 10814 3190
mp 9723 10784 10815
* 9695 899
* 10817 931
= 10818 1
* 5 9692
* 10820 127
* 844 10821
* 899 1
* 10823 112
* 634 10824
+ 10822 10825
* 17 899
* 10827 435
* 964 10828
* 9695 5
* 10830 127
* 844 10831
+ 10829 10832
= 10833 1
* 844 17
* 634 17
+ 10835 10836
* 964 112
* 844 112
+ 10838 10839
* 193 112
= 10840 10841
= 1 761
= 1 10512
subst 10844 10510 590 3190 10631
refl 590
law 10846
subst 10843 590 10510 10845 10847
= 10840 1
* 17 435
* 17 583
+ 10850 10851
+ 17 10852
+ 17 10853
* 10511 17
* 10513 112
= 1 10856
= 10856 1
* 10519 17
+ 51 10523
* 10860 112
= 10861 1
* 51 17
* 10518 17
+ 10863 10864
* 51 112
* 10523 112
+ 10866 10867
= 10868 1
+ 17 10864
+ 112 10867
= 10871 113
= 10867 1
* 3878 17
+ 10863 10874
* 3963 112
+ 10866 10876
= 10877 1
+ 17 10874
+ 112 10876
= 10880 113
= 10876 1
* 435 17
* 583 17
+ 10883 10884
* 583 112
* 590 112
+ 10886 10887
= 10888 1
+ 10850 10884
* 112 583
+ 10891 10887
+ 10891 1
= 10892 10893
* 590 1
* 1 590
= 10895 10896
spec 66 583 3190
spec 10897 17 10898
refl 10890
law 10900
subst 10894 10884 10851 10899 10901
+ 1 10887
= 10888 10903
* 583 1
* 1 583
= 10905 10906
spec 66 435 3190
spec 10907 17 10908
refl 10885
law 10910
subst 10904 10883 10850 10909 10911
subst 10889 10890 10852 10902 10912
* 3963 1
+ 10905 10895
= 10914 10915
* 10556 1
+ 10895 59
= 10917 10918
all 10919
spec 80 435 3190
spec 10920 583 10921
spec 10916 17 10922
subst 10882 10885 10852 10913 10923
refl 10879
law 10925
subst 10881 10874 10852 10924 10926
+ 1 10876
= 10877 10928
spec 56 17 3190
refl 10875
law 10931
subst 10929 10863 17 10930 10932
subst 10878 10879 10853 10927 10933
* 10523 1
+ 55 10914
= 10935 10936
* 3530 1
+ 55 59
= 10938 10939
all 10940
spec 80 51 3190
spec 10941 3878 10942
spec 10937 17 10943
subst 10873 10875 10853 10934 10944
refl 10870
law 10946
subst 10872 10864 10853 10945 10947
+ 1 10867
= 10868 10949
refl 10865
law 10951
subst 10950 10863 17 10930 10952
subst 10869 10870 10854 10948 10953
* 10860 1
+ 55 10935
= 10955 10956
spec 10941 10518 10942
spec 10957 17 10958
subst 10862 10865 10854 10954 10959
* 1 112
= 10856 10961
refl 10855
law 10963
subst 10962 10511 10519 10636 10964
subst 10858 10859 10854 10960 10965
subst 10857 10855 10854 10966 10964
+ 17 10851
+ 17 10850
+ 10968 10969
* 112 590
+ 112 10971
+ 112 10891
+ 10972 10973
= 10974 1
+ 10851 10969
+ 17 10976
+ 10971 10973
+ 112 10978
= 10979 113
= 10978 1
+ 10851 10850
+ 17 10982
+ 10971 10891
+ 112 10984
= 10985 113
+ 10971 1
+ 1 10971
= 10987 10988
spec 15 10851 3190
spec 10989 10850 10990
refl 10983
law 10992
subst 10986 10982 10852 10991 10993
+ 10971 113
+ 112 10987
= 10995 10996
* 127 761
+ 10998 8
+ 10998 1
+ 5 11000
= 10999 11001
all 11002
spec 34 10851 3190
spec 11003 17 11004
spec 10997 10850 11005
subst 10981 10983 10853 10994 11006
refl 10977
law 11008
subst 10980 10976 10853 11007 11009
+ 10972 1
= 11011 10996
+ 3519 1
+ 127 8
= 11013 11014
all 11015
spec 23 17 3190
spec 11016 10851 11017
spec 11012 10969 11018
subst 10975 10977 10854 11010 11019
+ 10968 10836
+ 10972 10839
= 11022 11011
= 10839 1
* 2701 17
* 2696 112
= 11026 1
+ 10863 10883
+ 10866 10886
= 11029 1
+ 17 10883
+ 112 10886
= 11032 113
refl 11031
law 11034
subst 11033 10883 10850 10909 11035
+ 1 10886
= 11029 11037
refl 11028
law 11039
subst 11038 10863 17 10930 11040
subst 11030 11031 10969 11036 11041
* 2696 1
+ 55 10905
= 11043 11044
spec 10941 435 10942
spec 11045 17 11046
subst 11027 11028 10969 11042 11047
= 10839 10961
refl 10836
law 11050
subst 11049 634 2701 10683 11051
subst 11024 11025 10969 11048 11052
refl 11021
law 11054
subst 11023 10836 10969 11053 11055
+ 1 10839
= 10840 11057
= 10838 1
* 2696 17
* 5821 112
= 11061 1
+ 10863 10884
+ 10866 10887
= 11064 1
+ 17 10884
+ 112 10887
= 11067 113
refl 11066
law 11069
subst 11068 10884 10851 10899 11070
= 11064 10903
refl 11063
law 11073
subst 11072 10863 17 10930 11074
subst 11065 11066 10968 11071 11075
* 5821 1
+ 55 10895
= 11077 11078
spec 10941 583 10942
spec 11079 17 11080
subst 11062 11063 10968 11076 11081
= 10838 10961
refl 10835
law 11084
subst 11083 844 2696 10629 11085
subst 11059 11060 10968 11082 11086
refl 10837
law 11088
subst 11058 10835 10968 11087 11089
subst 10849 11021 10970 11056 11090
subst 10849 10970 10854 11020 11091
subst 10849 10854 10855 10967 11092
subst 10842 10510 590 10848 11093
* 964 1
+ 11095 10832
= 11096 10840
= 1 10828
+ 583 634
= 11099 590
imp 3621 1389
imp 1202 1464
imp 11102 89
imp 11103 89
imp 3077 11104
imp 11105 89
imp 11106 89
imp 3627 11107
imp 11108 89
imp 11109 89
all 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
all 11119
imp 11120 89
imp 3626 11121
imp 11122 89
imp 11101 11123
imp 11124 89
= 435 0
imp 3669 11126
* 59 794
= 11128 17
imp 11129 89
imp 1052 11130
imp 11131 89
imp 11132 89
imp 3701 11133
imp 11134 89
imp 11135 89
imp 3252 11136
imp 11137 89
imp 11138 89
imp 3677 11139
imp 11140 89
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
all 11148
imp 11149 89
imp 11150 89
all 11151
imp 11152 89
imp 3675 11153
imp 11154 89
imp 11127 11155
imp 11156 89
+ 590 844
= 11158 761
= 2785 1003
imp 11160 89
all 11161
imp 11162 89
+ 1008 583
= 17 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
imp 11171 89
imp 999 11172
imp 11173 89
imp 11174 89
imp 247 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
* 70 435
= 11184 112
imp 9832 11185
imp 1623 11186
imp 11183 11187
imp 11159 11188
imp 11157 11189
= 583 0
imp 5339 11191
* 59 1102
= 11193 17
imp 11194 89
imp 1052 11195
imp 11196 89
imp 11197 89
imp 4483 11198
imp 11199 89
imp 11200 89
imp 3402 11201
imp 11202 89
imp 11203 89
imp 5345 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 5344 11218
imp 11219 89
imp 11192 11220
imp 11221 89
+ 761 964
= 11223 794
= 1384 1433
imp 11225 89
all 11226
imp 11227 89
+ 1438 590
= 17 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11228 11234
imp 11235 89
imp 11236 89
imp 1429 11237
imp 11238 89
imp 11239 89
imp 247 11240
imp 11241 89
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
= 2485 127
imp 9959 11249
imp 1028 11250
imp 11248 11251
imp 11224 11252
imp 11222 11253
all 11254
= 590 0
imp 5391 11256
* 59 1000
= 11258 17
imp 11259 89
imp 1052 11260
imp 11261 89
imp 11262 89
imp 5459 11263
imp 11264 89
imp 11265 89
imp 5435 11266
imp 11267 89
imp 11268 89
imp 5399 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 11282 89
imp 5397 11283
imp 11284 89
imp 11257 11285
imp 11286 89
+ 794 1110
= 11288 1102
imp 10094 6911
imp 1458 11290
imp 1421 11291
imp 11289 11292
imp 11287 11293
all 11294
all 11295
= 5500 1000
imp 11297 89
all 11298
imp 11299 89
= 761 0
imp 11300 11301
= 6645 1430
imp 11303 89
all 11304
imp 11305 89
= 6650 1167
* 59 1430
= 11308 17
imp 11309 89
imp 1052 11310
imp 11311 89
imp 11312 89
imp 6675 11313
imp 11314 89
imp 11315 89
imp 5546 11316
imp 11317 89
imp 11318 89
imp 11307 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11306 11333
imp 11334 89
imp 11302 11335
imp 11336 89
imp 1052 1460
imp 1202 11338
imp 3077 11339
imp 3627 11340
imp 11337 11341
all 11342
all 11343
all 11344
+ 1175 1
= 11346 1430
imp 11347 89
all 11348
imp 11349 89
imp 11350 1389
+ 1430 1
= 11352 992
imp 11353 89
all 11354
imp 11355 89
+ 1167 112
= 11357 3042
= 169 10328
imp 11359 89
all 11360
imp 11361 89
imp 11362 286
all 11363
all 11364
* 10108 5
s 11366
= 963 11367
imp 11368 89
all 11369
imp 11370 89
* 1 11367
+ 11372 435
= 17 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11371 11378
imp 11379 89
imp 11380 89
imp 11365 11381
imp 11382 89
imp 11383 89
imp 247 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
all 11390
imp 11391 89
= 633 5521
imp 11393 89
all 11394
imp 11395 89
+ 5526 127
= 17 11397
imp 11398 89
all 11399
imp 11400 89
imp 11401 89
imp 11396 11402
imp 11403 89
imp 11404 89
imp 5518 11405
imp 11406 89
imp 11407 89
imp 247 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 1464
imp 11417 89
imp 11418 89
imp 11392 11419
imp 11420 89
imp 11421 89
imp 11358 11422
imp 11423 89
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11356 11436
imp 11437 89
imp 11351 11438
imp 11439 89
imp 3701 1528
imp 3252 11441
imp 3677 11442
imp 11440 11443
all 11444
all 11445
all 11446
all 11447
+ 3050 1
= 11449 583
imp 11450 89
all 11451
imp 11452 89
imp 11453 1389
= 1391 1422
imp 11455 89
all 11456
imp 11457 89
= 1396 3217
= 169 10434
imp 11460 89
all 11461
imp 11462 89
imp 11463 286
all 11464
all 11465
* 10218 5
s 11467
= 963 11468
imp 11469 89
all 11470
imp 11471 89
* 1 11468
+ 11473 435
= 17 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11472 11479
imp 11480 89
imp 11481 89
imp 11466 11482
imp 11483 89
imp 11484 89
imp 247 11485
imp 11486 89
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11493 1467
imp 11494 89
imp 11495 89
imp 11459 11496
imp 11497 89
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11458 11510
imp 11511 89
imp 11454 11512
imp 11513 89
= 1489 992
imp 3402 1529
imp 11515 11516
imp 11514 11517
all 11518
all 11519
all 11520
all 11521
all 11522
spec 1538 590 3190
spec 11523 583 11524
spec 11448 127 11525
spec 11345 634 11526
spec 11296 17 11527
spec 11255 5 11528
spec 11190 9692 11529
mp 11125 11530 3190
= 11158 1
subst 10844 10510 10518 10633 10631
= 11158 1160
refl 11099
law 11535
subst 11534 634 2701 10683 11536
subst 11532 10641 10518 10656 11537
subst 11532 10518 10510 11533 11538
subst 11532 10510 590 3190 11539
mp 11100 11531 11540
mp 1623 11541 3190
mp 1647 11542 3190
mp 9723 11543 10815
refl 10821
law 11545
subst 11098 10821 17 11544 11546
* 844 1
+ 10838 11548
= 11549 10840
= 1 10831
= 10510 590
imp 8980 6908
imp 9011 6915
imp 11554 89
imp 11555 89
imp 3077 11556
imp 11557 89
imp 11558 89
imp 8987 11559
imp 11560 89
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
all 11568
imp 11569 89
imp 11570 89
all 11571
imp 11572 89
imp 8985 11573
imp 11574 89
imp 11553 11575
imp 11576 89
= 3206 1110
imp 11578 89
all 11579
imp 11580 89
imp 11581 1389
= 3031 794
imp 11583 89
all 11584
imp 11585 89
= 9846 1430
imp 9871 1464
imp 11588 89
imp 11589 89
imp 3252 11590
imp 11591 89
imp 11592 89
imp 11587 11593
imp 11594 89
imp 11595 89
all 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
all 11605
imp 11606 89
imp 11586 11607
imp 11608 89
imp 11582 11609
imp 11610 89
= 10512 761
* 9833 127
= 11613 112
imp 6869 11614
imp 9777 11615
imp 11183 11616
imp 11612 11617
imp 11611 11618
= 3356 1498
imp 11620 89
all 11621
imp 11622 89
imp 11623 11126
= 3206 1102
imp 11625 89
all 11626
imp 11627 89
= 9972 992
imp 10032 11133
imp 11630 89
imp 11631 89
imp 3402 11632
imp 11633 89
imp 11634 89
imp 11629 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11628 11649
imp 11650 89
imp 11624 11651
imp 11652 89
+ 1110 590
= 11654 794
= 1053 127
imp 6895 11656
imp 8268 11657
imp 11248 11658
imp 11655 11659
imp 11653 11660
all 11661
= 5387 1596
imp 11663 89
all 11664
imp 11665 89
imp 11666 11191
= 3356 1000
imp 11668 89
all 11669
imp 11670 89
= 10106 1422
imp 10167 11198
imp 11673 89
imp 11674 89
imp 5435 11675
imp 11676 89
imp 11677 89
imp 11672 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11671 11692
imp 11693 89
imp 11667 11694
imp 11695 89
+ 1498 761
= 11697 1102
imp 10720 2486
imp 8890 11699
imp 1421 11700
imp 11698 11701
imp 11696 11702
all 11703
all 11704
= 5500 1001
imp 11706 89
all 11707
imp 11708 89
imp 11709 11256
= 5387 1430
imp 11711 89
all 11712
imp 11713 89
= 10216 1167
imp 10277 11263
imp 11716 89
imp 11717 89
imp 5546 11718
imp 11719 89
imp 11720 89
imp 11715 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11714 11735
imp 11736 89
imp 11710 11737
imp 11738 89
imp 1052 6911
imp 9011 11740
imp 3077 11741
imp 8987 11742
imp 11739 11743
all 11744
all 11745
all 11746
= 11346 1431
imp 11748 89
all 11749
imp 11750 89
imp 11751 1389
= 5500 992
imp 11753 89
all 11754
imp 11755 89
= 10326 3042
imp 11392 10391
imp 11758 89
imp 11759 89
imp 11757 11760
imp 11761 89
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11756 11774
imp 11775 89
imp 11752 11776
imp 11777 89
imp 9871 1528
imp 3252 11779
imp 11587 11780
imp 11778 11781
all 11782
all 11783
all 11784
all 11785
spec 11523 844 11524
spec 11786 112 11787
spec 11747 435 11788
spec 11705 17 11789
spec 11662 899 11790
spec 11619 1 11791
mp 11577 11792 3190
mp 11552 11793 3190
mp 1623 11794 3190
mp 9750 11795 10783
mp 5939 11796 3190
refl 10824
law 11798
subst 11551 10824 17 11797 11799
subst 11550 17 10824 11800 11089
subst 11097 17 10821 11547 11801
subst 10834 10837 9695 11094 11802
* 5 112
* 1 11804
* 112 435
* 5 11806
* 1 11807
* 435 583
* 112 11809
* 5 11810
* 1 11811
* 5 10891
* 1 11813
* 5 127
* 1 11815
* 127 435
* 5 11817
* 1 11818
* 127 11809
* 5 11820
* 1 11821
* 127 583
* 5 11823
* 1 11824
+ 11822 11825
+ 11819 11826
+ 11816 11827
+ 11814 11828
+ 11812 11829
+ 11808 11830
+ 11805 11831
= 1 10833
+ 11812 11814
+ 11808 11834
+ 11805 11835
+ 11828 11836
* 5 10850
* 17 11809
* 5 11839
* 583 590
* 435 11841
* 17 11842
* 5 11843
* 435 590
* 17 11845
* 5 11846
+ 11844 11847
+ 11840 11848
+ 11838 11849
* 17 127
* 5 11851
* 17 11823
* 5 11853
* 127 11841
* 17 11855
* 5 11856
* 127 590
* 17 11858
* 5 11859
+ 11857 11860
+ 11854 11861
+ 11852 11862
+ 11850 11863
= 11864 1
+ 11814 11827
+ 11812 11866
+ 11808 11867
+ 11805 11868
+ 11816 11869
+ 11860 11849
+ 11857 11871
+ 11854 11872
+ 11852 11873
+ 11838 11874
= 11875 1
+ 11816 11868
+ 11805 11877
+ 11838 11873
+ 11852 11879
+ 11852 1
= 11880 11881
= 11879 1
+ 11816 11867
+ 11808 11884
+ 11838 11872
+ 11854 11886
+ 11854 1
= 11887 11888
= 11886 1
+ 11816 11866
+ 11812 11891
+ 11838 11871
+ 11857 11893
+ 11857 1
= 11894 11895
+ 11860 1
+ 11838 11897
+ 11838 1
+ 11860 11899
= 11898 11900
* 17 10891
+ 11902 8
+ 11902 1
+ 5 11904
= 11903 11905
all 11906
spec 34 11816 3190
spec 11907 11814 11908
spec 11901 11827 11909
refl 11892
law 11911
subst 11896 11891 11829 11910 11912
+ 11838 11895
+ 11857 11899
= 11914 11915
spec 11907 11812 11908
spec 11916 11866 11917
subst 11890 11892 11830 11913 11918
refl 11885
law 11920
subst 11889 11884 11830 11919 11921
+ 11838 11888
+ 11854 11899
= 11923 11924
spec 11907 11808 11908
spec 11925 11867 11926
subst 11883 11885 11831 11922 11927
refl 11878
law 11929
subst 11882 11877 11831 11928 11930
+ 11838 11881
+ 11852 11899
= 11932 11933
spec 11907 11805 11908
spec 11934 11868 11935
subst 11876 11878 11832 11931 11936
+ 11827 11836
+ 11816 11938
+ 11849 11863
+ 11838 11940
= 11941 11899
= 11940 1
+ 11814 11826
+ 11812 11944
+ 11808 11945
+ 11805 11946
+ 11819 11947
+ 11860 11848
+ 11857 11949
+ 11854 11950
+ 11852 11951
+ 11840 11952
= 11953 1
+ 11819 11946
+ 11805 11955
+ 11840 11951
+ 11852 11957
= 11958 11881
= 11957 1
+ 11819 11945
+ 11808 11961
+ 11840 11950
+ 11854 11963
= 11964 11888
= 11963 1
+ 11819 11944
+ 11812 11967
+ 11840 11949
+ 11857 11969
= 11970 11895
+ 11840 11897
+ 11840 1
+ 11860 11973
= 11972 11974
* 112 11841
* 17 11976
+ 11977 8
+ 11977 1
+ 5 11979
= 11978 11980
all 11981
spec 34 11819 3190
spec 11982 11814 11983
spec 11975 11826 11984
refl 11968
law 11986
subst 11971 11967 11866 11985 11987
+ 11840 11895
+ 11857 11973
= 11989 11990
spec 11982 11812 11983
spec 11991 11944 11992
subst 11966 11968 11867 11988 11993
refl 11962
law 11995
subst 11965 11961 11867 11994 11996
+ 11840 11888
+ 11854 11973
= 11998 11999
spec 11982 11808 11983
spec 12000 11945 12001
subst 11960 11962 11868 11997 12002
refl 11956
law 12004
subst 11959 11955 11868 12003 12005
+ 11840 11881
+ 11852 11973
= 12007 12008
spec 11982 11805 11983
spec 12009 11946 12010
subst 11954 11956 11869 12006 12011
+ 11826 11836
+ 11819 12013
+ 11848 11863
+ 11840 12015
= 12016 11973
= 12015 1
+ 11814 11825
+ 11812 12019
+ 11808 12020
+ 11805 12021
+ 11822 12022
+ 11860 11847
+ 11857 12024
+ 11854 12025
+ 11852 12026
+ 11844 12027
= 12028 1
+ 11822 12021
+ 11805 12030
+ 11844 12026
+ 11852 12032
= 12033 11881
= 12032 1
+ 11822 12020
+ 11808 12036
+ 11844 12025
+ 11854 12038
= 12039 11888
= 12038 1
+ 11822 12019
+ 11812 12042
+ 11844 12024
+ 11857 12044
= 12045 11895
+ 11844 11897
+ 11844 1
+ 11860 12048
= 12047 12049
* 590 761
* 583 12051
* 112 12052
* 17 12053
+ 12054 8
+ 12054 1
+ 5 12056
= 12055 12057
all 12058
spec 34 11822 3190
spec 12059 11814 12060
spec 12050 11825 12061
refl 12043
law 12063
subst 12046 12042 11944 12062 12064
+ 11844 11895
+ 11857 12048
= 12066 12067
spec 12059 11812 12060
spec 12068 12019 12069
subst 12041 12043 11945 12065 12070
refl 12037
law 12072
subst 12040 12036 11945 12071 12073
+ 11844 11888
+ 11854 12048
= 12075 12076
spec 12059 11808 12060
spec 12077 12020 12078
subst 12035 12037 11946 12074 12079
refl 12031
law 12081
subst 12034 12030 11946 12080 12082
+ 11844 11881
+ 11852 12048
= 12084 12085
spec 12059 11805 12060
spec 12086 12021 12087
subst 12029 12031 11947 12083 12088
+ 11825 11836
+ 11822 12090
+ 11847 11863
+ 11844 12092
= 12093 12048
= 12092 1
+ 11825 11835
+ 11805 12096
+ 11847 11862
+ 11852 12098
= 12099 11881
= 12098 1
+ 11825 11834
+ 11808 12102
+ 11847 11861
+ 11854 12104
= 12105 11888
= 12104 1
+ 11825 11814
+ 11812 12108
+ 11847 11860
+ 11857 12110
= 12111 11895
+ 11847 1
+ 1 11847
= 12113 12114
spec 15 11825 3190
spec 12115 11814 12116
refl 12109
law 12118
subst 12112 12108 12019 12117 12119
+ 11847 11895
+ 11857 12113
= 12121 12122
* 583 761
* 112 12124
* 17 12125
+ 12126 8
+ 12126 1
+ 5 12128
= 12127 12129
all 12130
spec 34 11825 3190
spec 12131 11812 12132
spec 12123 11814 12133
subst 12107 12109 12020 12120 12134
refl 12103
law 12136
subst 12106 12102 12020 12135 12137
+ 11847 11888
+ 11854 12113
= 12139 12140
spec 12131 11808 12132
spec 12141 11834 12142
subst 12101 12103 12021 12138 12143
refl 12097
law 12145
subst 12100 12096 12021 12144 12146
+ 11847 11881
+ 11852 12113
= 12148 12149
spec 12131 11805 12132
spec 12150 11835 12151
subst 12095 12097 12022 12147 12152
refl 12091
law 12154
subst 12094 12090 12022 12153 12155
+ 11848 1
+ 11844 12113
= 12157 12158
+ 12054 5
+ 12160 1
= 12161 12055
all 12162
spec 23 11822 3190
spec 12163 11825 12164
spec 12159 11836 12165
subst 12018 12091 12023 12156 12166
subst 12018 12023 11947 12089 12167
refl 12014
law 12169
subst 12017 12013 11947 12168 12170
+ 11849 1
+ 11840 12157
= 12172 12173
+ 11977 5
+ 12175 1
= 12176 11978
all 12177
spec 23 11819 3190
spec 12178 11826 12179
spec 12174 11836 12180
subst 11943 12014 11948 12171 12181
subst 11943 11948 11869 12012 12182
refl 11939
law 12184
subst 11942 11938 11869 12183 12185
+ 11850 1
+ 11838 12172
= 12187 12188
+ 11902 5
+ 12190 1
= 12191 11903
all 12192
spec 23 11816 3190
spec 12193 11827 12194
spec 12189 11836 12195
subst 11865 11939 11870 12186 12196
subst 11865 11870 11832 11937 12197
+ 11828 10825
+ 11850 10832
= 12200 12187
= 10832 1
+ 11805 11814
* 2701 12203
+ 11852 11860
* 2696 12205
= 12206 1
+ 11808 11812
+ 12203 12208
+ 11854 11857
+ 12205 12210
= 12211 1
+ 11814 12208
+ 11805 12213
+ 11860 12210
+ 11852 12215
= 12216 11881
= 12215 1
+ 11814 11812
+ 11808 12219
+ 11860 11857
+ 11854 12221
= 12222 11888
+ 1 11860
= 11897 12224
spec 15 11814 3190
spec 12225 11812 12226
refl 12220
law 12228
subst 12223 12219 11834 12227 12229
+ 11860 11888
+ 11854 11897
= 12231 12232
* 435 761
* 112 12234
* 17 12235
+ 12236 8
+ 12236 1
+ 5 12238
= 12237 12239
all 12240
spec 34 11814 3190
spec 12241 11808 12242
spec 12233 11812 12243
subst 12218 12220 11835 12230 12244
refl 12214
law 12246
subst 12217 12213 11835 12245 12247
+ 12205 1
+ 11852 11897
= 12249 12250
* 17 11806
+ 12252 5
+ 12253 1
+ 12252 8
= 12254 12255
all 12256
spec 23 11805 3190
spec 12257 11814 12258
spec 12251 12208 12259
subst 12212 12214 11836 12248 12260
* 51 12203
* 435 12203
+ 12262 12263
* 51 12205
* 583 12205
+ 12265 12266
= 12267 1
+ 12203 12263
+ 12205 12266
= 12270 12249
= 12266 1
* 435 11805
* 435 11814
+ 12273 12274
* 583 11852
* 583 11860
+ 12276 12277
= 12278 1
+ 11808 12274
+ 11854 12277
= 12281 11888
= 12277 1
* 435 11813
* 1 12284
* 583 11859
* 5 12286
= 12287 59
= 12286 1
* 435 10891
* 5 12290
* 583 11858
* 17 12292
= 12293 70
= 12292 1
* 11806 583
* 11823 1
* 127 10905
= 12297 12298
* 435 5
* 12300 1
* 435 59
= 12301 12302
all 12303
spec 86 112 3190
spec 12304 435 12305
spec 12299 583 12306
* 435 112
* 12308 583
* 583 127
* 12310 590
= 12311 10896
spec 10907 112 10908
refl 12309
law 12314
subst 12312 12308 11806 12313 12315
= 1 12311
* 12310 1
* 583 6905
= 12318 12319
* 590 5
* 12321 1
* 590 59
= 12322 12323
all 12324
spec 86 435 3190
spec 12325 112 12326
spec 12320 583 12327
subst 12317 12309 12290 12328 12315
subst 12295 12309 12296 12316 12329
subst 12295 12296 11810 12307 12330
refl 12291
law 12332
subst 12294 12290 11810 12331 12333
* 5 435
* 12335 10891
* 10851 1
* 17 10905
= 12337 12338
* 148 1
* 112 59
= 12340 12341
all 12342
spec 86 5 3190
spec 12343 435 12344
spec 12339 10891 12345
* 12300 10891
* 10884 11858
* 1 11858
= 12348 12349
spec 10907 5 10908
refl 12347
law 12352
subst 12350 12300 12335 12351 12353
= 1 12348
* 10884 1
* 583 70
= 12356 12357
spec 12325 5 12326
spec 12358 10891 12359
subst 12355 12347 12284 12360 12353
subst 12289 12347 12336 12354 12361
subst 12289 12336 12291 12346 12362
subst 12289 12291 11811 12334 12363
refl 12285
law 12365
subst 12288 12284 11811 12364 12366
* 1 435
* 12368 11813
* 5 583
* 12370 1
* 5 10905
= 12371 12372
spec 86 1 3190
spec 85 435 12374
spec 12373 11813 12375
* 435 1
* 12377 11813
* 583 5
* 12379 11859
* 1 11859
= 12380 12381
spec 10907 1 10908
refl 12378
law 12384
subst 12382 12377 12368 12383 12385
= 1 12380
* 12379 1
* 583 59
= 12388 12389
spec 12325 1 12326
spec 12390 11813 12391
subst 12387 12378 12274 12392 12385
subst 12283 12378 12369 12386 12393
subst 12283 12369 12285 12376 12394
subst 12283 12285 11812 12367 12395
refl 12280
law 12397
subst 12282 12274 11812 12396 12398
+ 1 12277
= 12278 12400
= 12276 1
* 435 11804
* 1 12403
* 583 11851
* 5 12405
= 12406 59
= 12405 1
* 5 12308
* 17 12310
= 12410 70
refl 12409
law 12412
subst 12411 12308 11806 12313 12413
* 12335 112
spec 12339 112 12345
* 12300 112
* 10884 127
* 1 127
= 12418 12419
refl 12417
law 12421
subst 12420 12300 12335 12351 12422
= 1 12418
spec 12358 112 12359
subst 12424 12417 12403 12425 12422
subst 12408 12417 12415 12423 12426
subst 12408 12415 12409 12416 12427
subst 12408 12409 11807 12414 12428
refl 12404
law 12430
subst 12407 12403 11807 12429 12431
* 12368 11804
spec 12373 11804 12375
* 12377 11804
* 12379 11851
* 1 11851
= 12436 12437
refl 12435
law 12439
subst 12438 12377 12368 12383 12440
= 1 12436
spec 12390 11804 12391
subst 12442 12435 12273 12443 12440
subst 12402 12435 12433 12441 12444
subst 12402 12433 12404 12434 12445
subst 12402 12404 11808 12432 12446
refl 12275
law 12448
subst 12401 12273 11808 12447 12449
subst 12279 12280 12208 12399 12450
* 583 11881
+ 12276 10905
= 12452 12453
* 590 8
+ 12321 10895
= 12455 12456
all 12457
spec 74 435 3190
spec 12458 11805 12459
spec 12454 11814 12460
subst 12272 12275 12208 12451 12461
refl 12269
law 12463
subst 12271 12263 12208 12462 12464
+ 1 12266
= 12267 12466
= 12265 1
* 51 11805
* 51 11814
+ 12469 12470
* 51 11852
* 51 11860
+ 12472 12473
= 12474 1
+ 11805 12470
+ 11852 12473
= 12477 11881
spec 56 11814 3190
refl 12476
law 12480
subst 12478 12470 11814 12479 12481
+ 1 12473
= 12474 12483
spec 56 11805 3190
refl 12471
law 12486
subst 12484 12469 11805 12485 12487
subst 12475 12476 12203 12482 12488
* 51 11881
+ 12472 55
= 12490 12491
* 51 8
+ 233 55
= 12493 12494
all 12495
spec 74 51 3190
spec 12496 11805 12497
spec 12492 11814 12498
subst 12468 12471 12203 12489 12499
refl 12264
law 12501
subst 12467 12262 12203 12500 12502
subst 12268 12269 12209 12465 12503
spec 11045 12203 11046
subst 12207 12264 12209 12504 12505
subst 12207 12209 11836 12261 12506
* 2701 10824
* 2696 10831
= 12509 11043
= 10831 1
* 1 12370
+ 64 12512
* 12513 112
* 5 17
* 17 590
* 5 12516
+ 12515 12517
* 12518 127
= 12519 1
* 64 112
* 12512 112
+ 12521 12522
* 12515 127
* 12517 127
+ 12524 12525
= 12526 1
+ 11805 12522
+ 11852 12525
= 12529 11881
= 12525 1
* 12370 112
* 1 12532
* 12516 127
* 5 12534
= 12535 59
= 12534 1
* 5 10886
* 590 127
* 17 12539
= 12540 70
spec 10897 112 10898
refl 12538
law 12543
subst 12541 10886 10891 12542 12544
* 12516 1
* 17 10895
= 12546 12547
spec 12343 583 12344
spec 12548 112 12549
subst 12537 12538 11813 12545 12550
refl 12533
law 12552
subst 12536 12532 11813 12551 12553
* 12517 1
* 5 12546
= 12555 12556
spec 85 12370 12374
spec 12557 112 12558
subst 12531 12533 11814 12554 12559
refl 12528
law 12561
subst 12530 12522 11814 12560 12562
+ 1 12525
= 12526 12564
* 12515 1
* 5 70
= 12566 12567
spec 85 5 12374
spec 12568 112 12569
refl 12523
law 12571
subst 12565 12521 11805 12570 12572
subst 12527 12528 12203 12563 12573
* 12518 1
+ 12566 12555
= 12575 12576
* 17 112
+ 12578 5
* 12579 1
* 12578 1
+ 12581 59
= 12580 12582
all 12583
spec 80 64 3190
spec 12584 12512 12585
spec 12577 112 12586
subst 12520 12523 12203 12574 12587
= 10831 12419
= 10830 1
+ 5 12370
* 12591 1
+ 17 12516
* 12593 5
= 12594 1
+ 59 12371
* 12516 5
+ 69 12597
= 12598 1
+ 64 12371
+ 12515 12597
+ 12515 1
= 12601 12602
= 12597 1
* 5 10906
* 5 590
* 17 12606
= 12607 1
* 64 583
spec 12568 583 12569
* 69 590
= 12611 10896
* 1 17
= 70 12613
spec 66 5 3190
spec 12614 1 12615
refl 2485
law 12617
subst 12612 59 64 12616 12618
= 1 12611
spec 12343 1 12344
spec 84 583 12621
subst 12620 2485 12605 12622 12618
subst 12608 2485 12609 12619 12623
subst 12608 12609 12512 12610 12624
* 17 12321
= 12626 70
spec 10897 1 10898
refl 12372
law 12629
subst 12627 10905 10906 12628 12630
spec 12548 1 12549
subst 12604 12372 12605 12631 12632
subst 12604 12605 12512 12625 12633
refl 12600
law 12635
subst 12603 12371 12512 12634 12636
+ 1 12597
= 12598 12638
refl 12596
law 12640
subst 12639 59 64 12616 12641
subst 12599 12600 12513 12637 12642
* 12593 1
+ 70 12546
= 12644 12645
* 135 1
+ 324 59
= 12647 12648
all 12649
spec 80 5 3190
spec 12650 12370 12651
spec 12646 1 12652
subst 12595 12596 12513 12643 12653
= 10830 64
= 9695 1
* 2696 5
* 5821 17
= 12658 1
+ 233 12379
* 590 17
+ 10863 12661
= 12662 1
+ 5 12379
+ 17 12661
= 12665 25
spec 10897 5 10898
refl 12664
law 12668
subst 12666 12379 12370 12667 12669
+ 1 12661
= 12662 12671
spec 56 5 3190
refl 12660
law 12674
subst 12672 233 5 12673 12675
subst 12663 12664 12591 12670 12676
spec 11079 5 11080
subst 12659 12660 12591 12677 12678
= 9695 12613
refl 899
law 12681
subst 12680 844 2696 10629 12682
subst 12656 12657 12591 12679 12683
refl 10823
law 12685
subst 12655 899 12591 12684 12686
subst 12590 12592 12513 12654 12687
subst 12589 10823 12513 12688 11799
subst 12511 12514 12203 12588 12689
refl 12508
law 12691
subst 12510 10824 12203 12690 12692
* 1 10831
= 10832 12694
refl 10825
law 12696
subst 12695 634 2701 10683 12697
subst 12202 12508 12204 12693 12698
subst 12202 12204 11836 12507 12699
refl 12199
law 12701
subst 12201 10825 11836 12700 12702
+ 1 10832
= 10833 12704
= 10829 1
+ 11816 11819
* 2696 12707
+ 11838 11840
* 5821 12709
= 12710 1
+ 12707 11826
+ 12709 1
+ 11838 11973
= 12713 12714
spec 12193 11819 12194
spec 12715 11826 12716
* 51 12707
* 583 12707
+ 12718 12719
* 51 12709
* 590 12709
+ 12721 12722
= 12723 1
+ 12707 12719
+ 12709 12722
= 12726 12713
= 12722 1
+ 11825 11822
spec 12115 11822 12116
* 583 11816
* 583 11819
+ 12731 12732
* 590 11838
* 590 11840
+ 12734 12735
= 12736 1
+ 11825 12732
+ 11847 12735
= 12739 12113
= 12735 1
* 583 11818
* 1 12742
* 590 11839
* 5 12744
= 12745 59
= 12744 1
* 583 11817
* 5 12748
* 590 11809
* 17 12750
= 12751 70
= 12750 1
* 583 435
* 127 12754
* 590 583
* 435 12756
= 12757 12377
spec 10897 435 10898
refl 12755
law 12760
subst 12758 12754 11809 12759 12761
* 11823 435
* 11845 1
* 435 10895
= 12764 12765
all 12390
spec 86 127 3190
spec 12767 583 12768
spec 12766 435 12769
* 12310 435
* 590 435
* 12772 583
= 12773 10906
spec 10897 127 10898
refl 12771
law 12776
subst 12774 12310 11823 12775 12777
= 1 12773
* 12772 1
* 590 12377
= 12780 12781
* 761 5
* 12783 1
* 761 59
= 12784 12785
all 12786
spec 86 583 3190
spec 12787 127 12788
spec 12782 435 12789
subst 12779 12771 12748 12790 12777
subst 12753 12771 12763 12778 12791
subst 12753 12763 12755 12770 12792
subst 12753 12755 11820 12762 12793
refl 12749
law 12795
subst 12752 12748 11820 12794 12796
* 12370 11817
spec 12548 11817 12549
* 12379 11817
* 12661 11809
* 1 11809
= 12801 12802
refl 12800
law 12804
subst 12803 12379 12370 12667 12805
= 1 12801
* 12661 1
* 590 70
= 12808 12809
spec 12787 5 12788
spec 12810 11817 12811
subst 12807 12800 12742 12812 12805
subst 12747 12800 12798 12806 12813
subst 12747 12798 12749 12799 12814
subst 12747 12749 11821 12797 12815
refl 12743
law 12817
subst 12746 12742 11821 12816 12818
* 10906 11818
* 12606 1
* 5 10895
= 12821 12822
spec 85 583 12374
spec 12823 11818 12824
* 10905 11818
* 12321 11839
* 1 11839
= 12827 12828
refl 12826
law 12830
subst 12829 10905 10906 12628 12831
= 1 12827
spec 12787 1 12788
spec 12324 11818 12834
subst 12833 12826 12732 12835 12831
subst 12741 12826 12820 12832 12836
subst 12741 12820 12743 12825 12837
subst 12741 12743 11822 12819 12838
refl 12738
law 12840
subst 12740 12732 11822 12839 12841
+ 1 12735
= 12736 12843
= 12734 1
* 583 11815
* 1 12846
* 590 10850
* 5 12848
= 12849 59
= 12848 1
* 5 12310
* 17 12772
= 12853 70
refl 12852
law 12855
subst 12854 12310 11823 12775 12856
* 12370 127
spec 12548 127 12549
* 12379 127
* 12661 435
= 12861 12368
refl 12860
law 12863
subst 12862 12379 12370 12667 12864
= 1 12861
spec 12810 127 12811
subst 12866 12860 12846 12867 12864
subst 12851 12860 12858 12865 12868
subst 12851 12858 12852 12859 12869
subst 12851 12852 11824 12857 12870
refl 12847
law 12872
subst 12850 12846 11824 12871 12873
* 10906 11815
spec 12823 11815 12824
* 10905 11815
* 12321 10850
* 1 10850
= 12878 12879
refl 12877
law 12881
subst 12880 10905 10906 12628 12882
= 1 12878
spec 12324 11815 12834
subst 12884 12877 12731 12885 12882
subst 12845 12877 12875 12883 12886
subst 12845 12875 12847 12876 12887
subst 12845 12847 11825 12874 12888
refl 12733
law 12890
subst 12844 12731 11825 12889 12891
subst 12737 12738 12729 12842 12892
* 590 11899
+ 12734 10895
= 12894 12895
* 761 8
* 761 1
+ 12783 12898
= 12897 12899
all 12900
spec 74 583 3190
spec 12901 11816 12902
spec 12896 11819 12903
subst 12728 12733 12729 12893 12904
subst 12728 12729 11826 12730 12905
refl 12725
law 12907
subst 12727 12719 11826 12906 12908
+ 1 12722
= 12723 12910
= 12721 1
* 51 11816
* 51 11819
+ 12913 12914
* 51 11838
* 51 11840
+ 12916 12917
= 12918 1
+ 11816 12914
+ 11838 12917
= 12921 11899
spec 56 11819 3190
refl 12920
law 12924
subst 12922 12914 11819 12923 12925
+ 1 12917
= 12918 12927
spec 56 11816 3190
refl 12915
law 12930
subst 12928 12913 11816 12929 12931
subst 12919 12920 12707 12926 12932
* 51 11899
+ 12916 55
= 12934 12935
spec 12496 11816 12497
spec 12936 11819 12937
subst 12912 12915 12707 12933 12938
refl 12720
law 12940
subst 12911 12718 12707 12939 12941
subst 12724 12725 12712 12909 12942
spec 11079 12707 11080
subst 12711 12720 12712 12943 12944
subst 12711 12712 11828 12717 12945
* 2696 10821
* 5821 10828
= 12948 11077
= 10828 1
* 1 12335
+ 64 12951
* 12952 127
* 5 10851
+ 12515 12954
* 12955 435
= 12956 1
* 64 127
* 12951 127
+ 12958 12959
* 12515 435
* 12954 435
+ 12961 12962
= 12963 1
+ 11816 12959
+ 11838 12962
= 12966 11899
= 12962 1
* 12335 127
* 1 12969
* 10851 435
* 5 12971
= 12972 59
= 12971 1
* 435 127
* 5 12975
* 17 12754
= 12977 70
spec 10907 127 10908
refl 12976
law 12980
subst 12978 12975 11817 12979 12981
spec 12339 127 12345
subst 12974 12976 11818 12982 12983
refl 12970
law 12985
subst 12973 12969 11818 12984 12986
* 12954 1
* 5 12337
= 12988 12989
spec 85 12335 12374
spec 12990 127 12991
subst 12968 12970 11819 12987 12992
refl 12965
law 12994
subst 12967 12959 11819 12993 12995
+ 1 12962
= 12963 12997
spec 12568 127 12569
refl 12960
law 13000
subst 12998 12958 11816 12999 13001
subst 12964 12965 12707 12996 13002
* 12955 1
+ 12566 12988
= 13004 13005
spec 12584 12951 12585
spec 13006 127 13007
subst 12957 12960 12707 13003 13008
= 10828 12368
= 10827 1
+ 1 12368
* 5 13012
* 17 12591
= 13014 1
* 5 12368
+ 59 13016
* 17 12370
+ 69 13018
= 13019 1
+ 64 13016
+ 12515 13018
= 13022 12602
= 13018 1
* 64 435
spec 12568 435 12569
* 69 583
= 13027 10906
refl 1053
law 13029
subst 13028 59 64 12616 13030
= 1 13027
spec 84 435 12621
subst 13032 1053 13016 13033 13030
subst 13024 1053 13025 13031 13034
subst 13024 13025 12951 13026 13035
refl 13021
law 13037
subst 13023 13016 12951 13036 13038
+ 1 13018
= 13019 13040
refl 13017
law 13042
subst 13041 59 64 12616 13043
subst 13020 13021 12952 13039 13044
* 112 8
+ 148 324
= 13046 13047
all 13048
spec 74 5 3190
spec 13049 1 13050
spec 72 12368 13051
subst 13015 13017 12952 13045 13052
= 10827 70
= 899 1
* 2701 1
= 12657 1
+ 55 12377
= 12660 1
+ 1 12377
= 12664 8
refl 13060
law 13062
subst 13061 12377 12368 12383 13063
+ 1 12379
= 12660 13065
spec 56 1 3190
refl 13058
law 13068
subst 13066 55 1 13067 13069
subst 13059 13060 13012 13064 13070
spec 11045 1 11046
subst 13057 13058 13012 13071 13072
= 899 64
refl 9692
law 13075
subst 13074 634 2701 10683 13076
subst 13055 13056 13012 13073 13077
refl 10820
law 13079
subst 13054 9692 13012 13078 13080
subst 13011 13013 12952 13053 13081
subst 13010 10820 12952 13082 11546
subst 12950 12953 12707 13009 13083
refl 12947
law 13085
subst 12949 10821 12707 13084 13086
* 1 10828
= 10829 13088
refl 10822
law 13090
subst 13089 844 2696 10629 13091
subst 12706 12947 12708 13087 13092
subst 12706 12708 11828 12946 13093
refl 10826
law 13095
subst 12705 10822 11828 13094 13096
subst 10834 12199 11837 12703 13097
subst 10834 11837 11832 12198 13098
subst 11833 10826 11832 13099 13096
* 5 11809
* 1 13101
+ 13102 12512
+ 12951 13103
+ 64 13104
+ 112 127
* 13105 13106
* 17 11841
* 5 13108
+ 13109 12517
+ 12954 13110
+ 12515 13111
+ 127 435
* 13112 13113
= 13114 1
+ 11805 11816
+ 13116 11868
+ 11852 11838
+ 13118 11873
= 13119 1
+ 13118 1
= 13121 11933
spec 12257 11816 12258
spec 13122 11868 13123
subst 13120 11878 11832 11931 13124
* 64 13106
* 13104 13106
+ 13126 13127
* 12515 13113
* 13111 13113
+ 13129 13130
= 13131 1
+ 13116 13127
+ 13118 13130
= 13134 13121
= 13130 1
+ 11808 11819
+ 13137 11945
+ 11854 11840
+ 13139 11950
= 13140 1
+ 13139 1
= 13142 11999
* 112 11845
* 17 13144
+ 13145 5
+ 13146 1
+ 13145 8
= 13147 13148
all 13149
spec 23 11808 3190
spec 13150 11819 13151
spec 13143 11945 13152
subst 13141 11962 11868 11997 13153
* 12951 13106
* 13103 13106
+ 13155 13156
* 12954 13113
* 13110 13113
+ 13158 13159
= 13160 1
+ 13137 13156
+ 13139 13159
= 13163 13142
= 13159 1
+ 11812 11822
+ 13166 12019
+ 11857 11844
+ 13168 12024
= 13169 1
+ 13168 1
= 13171 12067
* 435 12051
* 112 13173
* 17 13174
+ 13175 5
+ 13176 1
+ 13175 8
= 13177 13178
all 13179
spec 23 11812 3190
spec 13180 11822 13181
spec 13172 12019 13182
subst 13170 12043 11945 12065 13183
* 13102 13106
* 12512 13106
+ 13185 13186
* 13109 13113
* 12517 13113
+ 13188 13189
= 13190 1
+ 13166 13186
+ 13168 13189
= 13193 13171
= 13189 1
* 12512 127
+ 12522 13196
* 12517 435
+ 12525 13198
= 13199 1
+ 11814 13196
+ 11860 13198
= 13202 11897
= 13198 1
* 1 12858
* 12516 435
* 5 13206
= 13207 59
= 13206 1
subst 13209 12852 11824 12857 12859
refl 13205
law 13211
subst 13208 12858 11824 13210 13212
spec 12557 127 12558
subst 13204 13205 11825 13213 13214
refl 13201
law 13216
subst 13203 13196 11825 13215 13217
+ 1 13198
= 13199 13219
refl 13197
law 13221
subst 13220 12522 11814 12560 13222
subst 13200 13201 12019 13218 13223
* 12517 128
+ 12525 12555
= 13225 13226
* 112 761
* 17 13228
* 13229 8
* 13229 5
* 13229 1
+ 13231 13232
= 13230 13233
all 13234
spec 74 12512 3190
spec 13235 112 13236
spec 13227 127 13237
subst 13195 13197 12019 13224 13238
refl 13192
law 13240
subst 13194 13186 12019 13239 13241
+ 1 13189
= 13190 13243
= 13188 1
* 13102 112
* 13102 127
+ 13246 13247
* 13109 127
* 13109 435
+ 13249 13250
= 13251 1
+ 11812 13247
+ 11857 13250
= 13254 11895
= 13250 1
* 13101 127
* 1 13257
* 13108 435
* 5 13259
= 13260 59
= 13259 1
* 11809 127
* 5 13263
* 11841 435
* 17 13265
= 13266 70
= 13265 1
* 435 11823
* 583 11845
= 13270 1
* 11817 583
* 11809 1
* 435 10905
= 13273 13274
spec 12767 435 12768
spec 13275 583 13276
* 12975 583
* 12754 590
= 13279 10896
refl 13278
law 13281
subst 13280 12975 11817 12979 13282
= 1 13279
* 12754 1
* 583 12377
= 13285 13286
spec 12325 127 12326
spec 13287 583 13288
subst 13284 13278 13269 13289 13282
subst 13271 13278 13272 13283 13290
subst 13271 13272 11820 13277 13291
* 435 12310
* 583 12772
= 13294 10905
refl 13293
law 13296
subst 13295 12310 11823 12775 13297
* 11841 1
* 583 10895
= 13299 13300
spec 12325 583 12326
spec 13301 127 13302
subst 13268 13293 13269 13298 13303
subst 13268 13269 11820 13292 13304
refl 13264
law 13306
subst 13267 13263 11820 13305 13307
* 13108 1
* 17 13299
= 13309 13310
spec 12343 11809 12344
spec 13311 127 13312
subst 13262 13264 11821 13308 13313
refl 13258
law 13315
subst 13261 13257 11821 13314 13316
* 13109 1
* 5 13309
= 13318 13319
spec 85 13101 12374
spec 13320 127 13321
subst 13256 13258 11822 13317 13322
refl 13253
law 13324
subst 13255 13247 11822 13323 13325
+ 1 13250
= 13251 13327
= 13249 1
* 13101 112
* 1 13330
* 13108 127
* 5 13332
= 13333 59
= 13332 1
* 11809 112
* 5 13336
* 11841 127
* 17 13338
= 13339 70
= 13338 1
* 435 10886
* 583 12539
= 13343 10905
refl 13342
law 13345
subst 13344 10886 10891 12542 13346
spec 13301 112 13302
subst 13341 13342 12290 13347 13348
subst 13341 12290 11810 12331 13349
refl 13337
law 13351
subst 13340 13336 11810 13350 13352
spec 13311 112 13312
subst 13335 13337 11811 13353 13354
refl 13331
law 13356
subst 13334 13330 11811 13355 13357
spec 13320 112 13321
subst 13329 13331 11812 13358 13359
refl 13248
law 13361
subst 13328 13246 11812 13360 13362
subst 13252 13253 13166 13326 13363
* 13109 128
+ 13249 13318
= 13365 13366
* 112 12051
* 17 13368
* 13369 8
* 13369 5
* 13369 1
+ 13371 13372
= 13370 13373
all 13374
spec 74 13102 3190
spec 13375 112 13376
spec 13367 127 13377
subst 13245 13248 13166 13364 13378
refl 13187
law 13380
subst 13244 13185 13166 13379 13381
subst 13191 13192 13167 13242 13382
* 13110 1
+ 13318 12555
= 13384 13385
+ 13369 5
* 13387 1
+ 13372 59
= 13388 13389
all 13390
spec 80 13102 3190
spec 13391 12512 13392
spec 13386 13106 13393
subst 13165 13187 13167 13383 13394
subst 13165 13167 11945 13184 13395
refl 13162
law 13397
subst 13164 13156 11945 13396 13398
+ 1 13159
= 13160 13400
= 13158 1
* 12951 112
+ 13403 12959
* 12954 127
+ 13405 12962
= 13406 1
+ 11808 12959
+ 11854 12962
= 13409 11888
refl 13408
law 13411
subst 13410 12959 11819 12993 13412
= 13406 12997
= 13405 1
* 1 12415
* 10851 127
* 5 13417
= 13418 59
= 13417 1
subst 13420 12409 11807 12414 12416
refl 13416
law 13422
subst 13419 12415 11807 13421 13423
spec 12990 112 12991
subst 13415 13416 11808 13424 13425
refl 13404
law 13427
subst 13414 13403 11808 13426 13428
subst 13407 13408 13137 13413 13429
* 12954 128
+ 13405 12988
= 13431 13432
* 17 10971
* 13434 8
* 13434 5
* 13434 1
+ 13436 13437
= 13435 13438
all 13439
spec 74 12951 3190
spec 13440 112 13441
spec 13433 127 13442
subst 13402 13404 13137 13430 13443
refl 13157
law 13445
subst 13401 13155 13137 13444 13446
subst 13161 13162 13138 13399 13447
* 13111 1
+ 12988 13384
= 13449 13450
+ 13434 5
* 13452 1
+ 13437 59
= 13453 13454
all 13455
spec 80 12951 3190
spec 13456 13103 13457
spec 13451 13106 13458
subst 13136 13157 13138 13448 13459
subst 13136 13138 11868 13154 13460
refl 13133
law 13462
subst 13135 13127 11868 13461 13463
+ 1 13130
= 13131 13465
= 13129 1
+ 12521 12958
+ 12524 12961
= 13469 1
+ 11805 12958
+ 11852 12961
= 13472 11881
refl 13471
law 13474
subst 13473 12958 11816 12999 13475
+ 1 12961
= 13469 13477
refl 13468
law 13479
subst 13478 12521 11805 12570 13480
subst 13470 13471 13116 13476 13481
* 12515 128
+ 12524 12566
= 13483 13484
* 12578 8
* 12578 5
+ 13487 12581
= 13486 13488
all 13489
spec 74 64 3190
spec 13490 112 13491
spec 13485 127 13492
subst 13467 13468 13116 13482 13493
refl 13128
law 13495
subst 13466 13126 13116 13494 13496
subst 13132 13133 13117 13464 13497
* 13112 1
+ 12566 13449
= 13499 13500
spec 12584 13104 12585
spec 13501 13106 13502
subst 13115 13128 13117 13498 13503
subst 13115 13117 11832 13125 13504
* 13105 1846
* 13112 931
= 13507 13499
spec 3497 112 3498
refl 13506
law 13510
subst 13508 1846 13106 13509 13511
* 1 931
= 10818 13513
= 10817 1
* 12591 13012
* 12593 12591
= 13517 1
+ 12952 13103
+ 12955 1
+ 12954 1
+ 12515 13521
= 13520 13522
+ 12579 1
+ 12578 8
= 13524 13525
all 13526
spec 23 64 3190
spec 13527 12951 13528
spec 13523 13103 13529
* 12370 13012
+ 13013 13531
* 12516 12591
+ 13014 13533
= 13534 1
+ 12952 13531
+ 12955 13533
= 13537 13520
= 13533 1
+ 12512 13102
+ 12517 1
+ 1 12517
= 13541 13542
spec 15 12512 3190
spec 13543 13102 13544
* 12370 12368
+ 12371 13546
* 12516 12370
+ 12597 13548
= 13549 1
+ 12512 13546
+ 12517 13548
= 13552 13541
= 13548 1
* 5 12802
* 5 11841
* 17 13556
= 13557 1
* 64 11809
spec 12568 11809 12569
* 59 11809
* 69 11841
* 1 11841
= 13562 13563
refl 13561
law 13565
subst 13564 59 64 12616 13566
= 1 13562
spec 84 11809 12621
subst 13568 13561 13555 13569 13566
subst 13558 13561 13559 13567 13570
subst 13558 13559 13102 13560 13571
* 583 12368
* 5 13573
* 590 12370
* 17 13575
= 13576 70
= 13575 1
* 1 12754
* 5 12756
= 13580 59
refl 13579
law 13582
subst 13581 12754 11809 12759 13583
* 10906 435
spec 12823 435 12824
* 10905 435
* 12321 583
= 13588 10906
refl 13587
law 13590
subst 13589 10905 10906 12628 13591
= 1 13588
spec 12324 435 12834
subst 13593 13587 13573 13594 13591
subst 13578 13587 13585 13592 13595
subst 13578 13585 13579 13586 13596
subst 13578 13579 12802 13584 13597
refl 13574
law 13599
subst 13577 13573 12802 13598 13600
spec 12548 12368 12549
subst 13554 13574 13555 13601 13602
subst 13554 13555 13102 13572 13603
refl 13551
law 13605
subst 13553 13546 13102 13604 13606
+ 1 13548
= 13549 13608
refl 13547
law 13610
subst 13609 12371 12512 12634 13611
subst 13550 13551 13540 13607 13612
* 12516 8
+ 12597 12546
= 13614 13615
* 13228 8
* 13228 5
* 13228 1
+ 13618 13619
= 13617 13620
all 13621
spec 74 12370 3190
spec 13622 1 13623
spec 13616 12368 13624
subst 13539 13547 13540 13613 13625
subst 13539 13540 13103 13545 13626
refl 13536
law 13628
subst 13538 13531 13103 13627 13629
+ 1 13533
= 13534 13631
refl 13532
law 13633
subst 13632 13013 12952 13053 13634
subst 13535 13536 13519 13630 13635
spec 12646 13012 12652
subst 13518 13532 13519 13636 13637
subst 13518 13519 13105 13530 13638
* 12591 9692
* 12593 899
= 13641 12644
refl 13640
law 13643
subst 13642 9692 13012 13078 13644
* 1 899
= 10817 13646
refl 9693
law 13648
subst 13647 899 12591 12684 13649
subst 13515 13640 13516 13645 13650
subst 13515 13516 13105 13639 13651
refl 9694
law 13653
subst 13514 9693 13105 13652 13654
subst 10819 13506 13107 13512 13655
subst 10819 13107 11832 13505 13656
subst 10819 11832 10826 13100 13657
subst 10819 10826 9695 11803 13658
mp 9696 10816 13659
mp 9691 3190 13660
intro 13661
gen 13662
mp 9603 9604 13663
intro 13664
dne 13665
mp 9660 3190 13666
intro 13667
gen 13668
mp 9603 9604 13669
intro 13670
dne 13671
mp 9629 3190 13672
intro 13673
gen 13674
mp 9603 9604 13675
intro 13676
dne 13677
intro 13678
intro 13679
intro 13680
gen 13681
gen 13682
gen 13683
gen 13684
gen 13685
mp 2257 9601 13686
intro 13687
imp 251 1844
= 2 17
imp 13690 89
all 13691
imp 13692 89
= 2029 435
imp 1990 2057
imp 13695 89
imp 13696 89
imp 13694 13697
imp 13698 89
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
all 13706
imp 13707 89
imp 13708 89
all 13709
imp 13710 89
imp 13693 13711
imp 13712 89
imp 13689 13713
imp 13714 89
* 55 51
= 13716 1
+ 0 5
= 13718 5
+ 0 17
= 13720 17
= 13716 5
= 736 0
imp 13723 89
all 13724
imp 13725 89
imp 13726 1844
= 2 112
imp 13728 89
all 13729
imp 13730 89
= 2029 583
imp 1525 2057
imp 13733 89
imp 13734 89
imp 13732 13735
imp 13736 89
imp 13737 89
all 13738
imp 13739 89
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
all 13747
imp 13748 89
imp 13731 13749
imp 13750 89
imp 13727 13751
imp 13752 89
imp 13722 13753
imp 1336 13754
imp 301 13755
imp 1371 13756
imp 13721 13757
= 2029 112
= 633 0
imp 13760 89
all 13761
imp 13762 89
imp 13763 1844
= 2 127
imp 13765 89
all 13766
imp 13767 89
= 2029 590
imp 1623 2057
imp 13770 89
imp 13771 89
imp 13769 13772
imp 13773 89
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
all 13784
imp 13785 89
imp 13768 13786
imp 13787 89
imp 13764 13788
imp 13789 89
imp 1873 13790
imp 1052 13791
imp 2054 13792
imp 5746 13793
imp 13759 13794
all 13795
+ 0 127
= 13797 127
= 963 0
imp 13799 89
all 13800
imp 13801 89
imp 13802 1844
= 2 435
imp 13804 89
all 13805
imp 13806 89
= 2029 761
imp 1775 2057
imp 13809 89
imp 13810 89
imp 13808 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
imp 13807 13825
imp 13826 89
imp 13803 13827
imp 13828 89
imp 1873 13829
imp 5819 13830
imp 2054 13831
imp 991 13832
imp 13798 13833
all 13834
all 13835
= 2785 0
imp 13837 89
all 13838
imp 13839 89
imp 13840 1844
= 2 583
imp 13842 89
all 13843
imp 13844 89
= 2029 794
imp 2819 2057
imp 13847 89
imp 13848 89
imp 13846 13849
imp 13850 89
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
imp 13845 13863
imp 13864 89
imp 13841 13865
imp 13866 89
imp 1873 13867
imp 1052 13868
imp 2054 13869
imp 1990 13870
imp 13694 13871
all 13872
all 13873
all 13874
= 1384 0
imp 13876 89
all 13877
imp 13878 89
imp 13879 1389
= 2 590
imp 13881 89
all 13882
imp 13883 89
= 2029 1102
imp 2054 1464
imp 13886 89
imp 13887 89
imp 1421 13888
imp 13889 89
imp 13890 89
imp 13885 13891
imp 13892 89
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
all 13903
imp 13904 89
imp 13884 13905
imp 13906 89
imp 13880 13907
imp 13908 89
imp 1527 13909
imp 1052 13910
imp 2054 13911
imp 1525 13912
imp 13732 13913
all 13914
all 13915
all 13916
all 13917
imp 3035 1389
imp 3077 1467
imp 13920 89
imp 13921 89
imp 3041 13922
imp 13923 89
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
imp 13930 89
all 13931
imp 13932 89
imp 13933 89
all 13934
imp 13935 89
imp 3040 13936
imp 13937 89
imp 13919 13938
imp 13939 89
imp 1527 13940
imp 1052 13941
imp 1137 13942
imp 1623 13943
imp 7826 13944
all 13945
all 13946
all 13947
all 13948
all 13949
spec 1842 5 3190
spec 13950 0 13951
spec 13918 51 13952
spec 13875 5 13953
spec 13836 1 13954
spec 13796 51 13955
spec 13758 1 13956
spec 3 5 3190
mp 13719 13957 13958
mp 843 13959 3190
mp 301 13960 3190
mp 843 13961 3190
* 233 51
= 13963 1
spec 53 1 3190
= 13963 52
refl 13716
law 13967
subst 13966 55 1 13067 13968
subst 13964 52 1 13965 13969
mp 13717 13962 13970
mp 13715 3190 13971
intro 13972
gen 13973
mp 887 5653 13974
intro 13975
dne 13976
gen 13977
mp 2079 13688 13978
intro 13979
intro 7736
mp 1965 3190 13981
= 169 17
imp 13983 89
all 13984
imp 13985 89
spec 181 5 3190
= 736 5
imp 13988 89
all 13989
imp 13990 89
imp 108 13991
imp 1543 13992
imp 108 8647
imp 7820 13994
all 13995
spec 125 6 3190
spec 13996 1 13997
spec 13993 5 13998
mp 186 13999 3190
mp 204 14000 3190
mp 13986 13987 14001
intro 14002
dne 14003
intro 14004
mp 2017 13982 14005
intro 14006
intro 14007
gen 14008
gen 14009
mp 2023 13980 14010
intro 14011
imp 358 350
spec 206 5 3190
spec 14013 1 14014
mp 200 14015 3190
imp 6189 89
spec 6188 1 3190
intro 3190
mp 1954 3190 14019
mp 117 3190 3190
intro 14021
dne 14022
intro 14023
mp 1955 14020 14024
intro 14025
mp 1958 14018 14026
intro 14027
mp 14017 3190 14028
intro 14029
gen 14030
mp 203 14016 14031
intro 14032
dne 14033
mp 1961 3190 14034
intro 14035
+ 1 0
= 14037 5
imp 204 14038
imp 108 1964
imp 14040 89
imp 14039 14041
imp 14042 89
spec 1959 0 3190
+ 5 0
= 14045 1
spec 214 1 3190
spec 213 5 14047
mp 204 14048 3190
mp 108 14049 3190
add0 1
law 14051
subst 14046 1 5 14050 14052
intro 14053
mp 14039 3190 14054
mp 14040 14055 13981
intro 14056
mp 14043 14044 14057
intro 14058
mp 1961 3190 14059
intro 14060
mp 200 14036 14061
intro 14062
dne 14063
gen 14064
gen 14065
mp 1963 14012 14066
intro 14067
imp 9350 1089
imp 925 14069
imp 6036 14070
imp 6069 3650
imp 14072 89
imp 14073 89
imp 1647 14074
imp 14075 89
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
all 14080
imp 14081 89
imp 1936 1937
imp 1871 14083
imp 14082 14084
all 14085
= 3031 761
imp 14087 89
all 14088
imp 14089 89
imp 14090 191
= 3671 761
imp 14092 89
all 14093
imp 14094 89
= 3676 1000
imp 3077 3704
imp 14097 89
imp 14098 89
imp 14096 14099
imp 14100 89
imp 14101 89
all 14102
imp 14103 89
imp 14104 89
all 14105
imp 14106 89
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
all 14111
imp 14112 89
imp 14095 14113
imp 14114 89
imp 14091 14115
imp 14116 89
imp 14117 1729
imp 14118 89
imp 14119 89
imp 1799 14120
imp 14121 89
imp 14122 89
all 14123
imp 14124 89
imp 14125 89
all 14126
imp 14127 89
imp 6025 1089
imp 1137 14129
imp 14128 14130
all 14131
all 14132
= 3206 583
imp 14134 89
all 14135
imp 14136 89
imp 14137 191
= 1391 794
imp 14139 89
all 14140
imp 14141 89
= 1396 1430
imp 3252 1706
imp 14144 89
imp 14145 89
imp 14143 14146
imp 14147 89
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 14142 14160
imp 14161 89
imp 14138 14162
imp 14163 89
imp 14164 1729
imp 14165 89
imp 14166 89
imp 1137 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
all 14173
imp 14174 89
= 1384 127
imp 14176 89
all 14177
imp 14178 89
imp 14179 191
= 128 590
imp 14181 89
all 14182
imp 14183 89
= 1750 1102
imp 1421 1802
imp 14186 89
imp 14187 89
imp 14185 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
imp 14199 89
all 14200
imp 14201 89
imp 14184 14202
imp 14203 89
imp 14180 14204
imp 14205 89
imp 14206 1089
imp 925 14207
imp 14175 14208
all 14209
all 14210
all 14211
spec 1830 17 3190
spec 14212 17 14213
spec 14133 5 14214
spec 14086 1 14215
spec 14071 51 14216
mp 1949 14217 3190
mp 1336 14218 3190
mp 9275 14219 9441
subst 3589 52 1 13965 14220
intro 14221
intro 14222
gen 14223
gen 14224
gen 14225
mp 1953 14068 14226
intro 14227
imp 13986 1844
= 25 17
imp 14230 89
all 14231
imp 14232 89
= 1489 435
imp 1137 1877
imp 14235 89
imp 14236 89
imp 1990 14237
imp 14238 89
imp 14239 89
imp 14234 14240
imp 14241 89
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
all 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
imp 14233 14254
imp 14255 89
imp 14229 14256
imp 14257 89
* 52 51
= 14259 1
= 14045 5
+ 17 0
= 14262 17
= 1872 5
imp 14264 9275
imp 1275 14265
imp 1371 14266
imp 1371 14267
imp 14263 14268
+ 112 0
= 14270 112
imp 9301 1844
imp 1799 1877
imp 14273 89
imp 14274 89
imp 1623 14275
imp 14276 89
imp 14277 89
imp 9307 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
all 14290
imp 14291 89
imp 9306 14292
imp 14293 89
imp 14272 14294
imp 14295 89
imp 1873 14296
imp 1275 14297
imp 925 14298
imp 5746 14299
imp 14271 14300
all 14301
= 3543 127
imp 1906 1844
imp 1028 1877
imp 14305 89
imp 14306 89
imp 1775 14307
imp 14308 89
imp 14309 89
imp 1912 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
all 14322
imp 14323 89
imp 1911 14324
imp 14325 89
imp 14304 14326
imp 14327 89
imp 1873 14328
imp 1275 14329
imp 1871 14330
imp 991 14331
imp 14303 14332
all 14333
all 14334
imp 5998 1844
imp 1458 1877
imp 14337 89
imp 14338 89
imp 2819 14339
imp 14340 89
imp 14341 89
imp 6004 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
imp 6003 14356
imp 14357 89
imp 14336 14358
imp 14359 89
imp 1873 14360
imp 1052 14361
imp 1137 14362
imp 1990 14363
imp 14234 14364
all 14365
all 14366
all 14367
imp 6042 1389
imp 1421 11104
imp 14370 89
imp 14371 89
imp 6048 14372
imp 14373 89
imp 14374 89
all 14375
imp 14376 89
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
all 14381
imp 14382 89
imp 14383 89
all 14384
imp 14385 89
imp 6047 14386
imp 14387 89
imp 14369 14388
imp 14389 89
imp 1527 14390
imp 1052 14391
imp 1647 14392
imp 1525 14393
imp 9251 14394
all 14395
all 14396
all 14397
all 14398
spec 13950 5 13951
spec 14399 51 14400
spec 14368 0 14401
spec 14335 1 14402
spec 14302 1 14403
spec 14269 51 14404
add0 5
law 14406
mp 14261 14405 14407
mp 843 14408 3190
mp 843 14409 3190
mp 301 14410 3190
* 5 51
* 14412 51
= 14413 1
= 14413 52
refl 14259
law 14416
subst 14415 52 1 13965 14417
subst 14414 52 1 13965 14418
mp 14260 14411 14419
mp 14258 3190 14420
intro 14421
gen 14422
mp 887 5653 14423
intro 14424
dne 14425
gen 14426
mp 1902 14228 14427
intro 14428
spec 181 583 3190
= 3031 5
imp 14431 89
all 14432
imp 14433 89
imp 1164 14434
imp 3621 14435
= 3206 17
imp 14437 89
all 14438
imp 14439 89
= 3206 5
imp 14441 89
all 14442
imp 14443 89
imp 108 14444
imp 14440 14445
all 14446
spec 125 844 3190
spec 14447 435 14448
spec 14436 583 14449
mp 1388 14450 3190
spec 1393 112 3190
mp 1490 14452 3190
intro 14453
mp 1395 14451 14454
mp 6042 14430 14455
intro 14456
dne 14457
intro 14458
mp 1390 3190 14459
+ 761 583
= 14461 794
imp 6869 6912
imp 14463 89
imp 14464 89
imp 1028 14465
imp 14466 89
imp 14467 89
imp 2819 14468
imp 14469 89
imp 14470 89
imp 14462 14471
imp 14472 89
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
all 14477
imp 14478 89
imp 14479 89
all 14480
imp 14481 89
spec 1482 112 3190
+ 590 435
= 14484 761
= 1384 1003
imp 14486 89
all 14487
imp 14488 89
+ 1008 590
= 17 14490
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 14489 14495
imp 14496 89
imp 14497 89
imp 999 14498
imp 14499 89
imp 14500 89
imp 247 14501
imp 14502 89
imp 14503 89
all 14504
imp 14505 89
imp 14506 89
all 14507
imp 14508 89
imp 11249 89
imp 5939 14510
imp 14511 89
imp 14512 89
imp 1799 14513
imp 14514 89
imp 14515 89
imp 14509 14516
imp 14517 89
imp 14518 89
imp 14485 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
imp 14524 89
all 14525
imp 14526 89
spec 14480 17 3190
= 8183 590
= 2785 1598
imp 14530 89
all 14531
imp 14532 89
+ 1603 583
= 17 14534
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 14533 14539
imp 14540 89
imp 14541 89
imp 1595 14542
imp 14543 89
imp 14544 89
imp 247 14545
imp 14546 89
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
all 14551
imp 14552 89
imp 11185 89
imp 5819 14554
imp 14555 89
imp 14556 89
imp 1525 14557
imp 14558 89
imp 14559 89
imp 14553 14560
imp 14561 89
imp 14562 89
imp 14529 14563
imp 14564 89
imp 14565 89
all 14566
imp 14567 89
spec 14525 5 3190
spec 14566 1 3190
mp 1490 3190 3190
mp 1525 3190 3190
mp 1052 3190 3190
mp 1527 14573 3190
intro 14574
mp 1547 7051 14575
intro 14576
mp 1550 14572 14577
intro 14578
mp 1553 14571 14579
intro 14580
mp 1556 14570 14581
intro 14582
mp 14568 14569 14583
intro 14584
mp 14527 14528 14585
intro 14586
mp 14482 14483 14587
intro 14588
intro 14589
mp 1485 14460 14590
intro 14591
intro 14592
intro 14593
intro 14594
intro 14595
intro 14596
gen 14597
gen 14598
gen 14599
gen 14600
gen 14601
gen 14602
gen 14603
mp 1843 14429 14604
intro 14605
imp 1388 2482
imp 1458 2490
imp 14608 89
imp 14609 89
imp 1421 14610
imp 14611 89
imp 14612 89
imp 1397 14613
imp 14614 89
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14624 89
all 14625
imp 14626 89
imp 1395 14627
imp 14628 89
imp 14607 14629
imp 14630 89
imp 3648 104
imp 8976 14632
imp 3669 947
imp 3252 4309
imp 14635 89
imp 14636 89
imp 3677 14637
imp 14638 89
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 14647 89
imp 14648 89
all 14649
imp 14650 89
imp 3675 14651
imp 14652 89
imp 14634 14653
imp 14654 89
imp 3725 104
imp 14655 14656
all 14657
= 3356 112
imp 14659 89
all 14660
imp 14661 89
imp 14662 947
= 113 1102
imp 14664 89
all 14665
imp 14666 89
= 1587 992
imp 3402 1650
imp 14669 89
imp 14670 89
imp 14668 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
all 14683
imp 14684 89
imp 14667 14685
imp 14686 89
imp 14663 14687
imp 14688 89
imp 14662 191
imp 3402 1675
imp 14691 89
imp 14692 89
imp 14668 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
all 14705
imp 14706 89
imp 14667 14707
imp 14708 89
imp 14690 14709
imp 14710 89
imp 14711 104
imp 14689 14712
all 14713
all 14714
spec 1701 583 3190
spec 14715 435 14716
spec 14658 1 14717
spec 14633 17 14718
mp 1727 14719 3190
mp 14631 14720 3190
subst 6907 1 17 14721 7019
subst 6906 17 1 14722 7022
subst 6821 112 5 6904 14723
subst 6819 59 419 14724 3190
intro 14725
mp 1730 3190 7029
intro 14727
dne 14728
mp 1728 14726 14729
intro 14730
mp 1727 3190 3190
intro 14732
intro 14733
mp 1730 3190 14734
intro 14735
dne 14736
mp 1727 14731 14737
intro 14738
mp 1731 3190 3190
intro 14740
intro 14741
mp 1733 3190 14742
intro 14743
dne 14744
mp 1731 14739 14745
intro 14746
mp 1733 3190 7053
intro 14748
dne 14749
mp 1137 14747 14750
intro 14751
mp 1734 14752 3190
mp 6818 3190 14753
intro 14754
gen 14755
mp 1736 3190 14756
intro 14757
dne 14758
mp 6817 3190 14759
intro 14760
gen 14761
mp 1739 3190 14762
intro 14763
dne 14764
intro 14765
intro 14766
intro 14767
gen 14768
gen 14769
gen 14770
gen 14771
gen 14772
mp 1831 14606 14773
intro 14774
= 69 193
imp 14776 89
all 14777
= 59 0
imp 14779 89
spec 198 59 3190
imp 315 7728
spec 189 0 3190
spec 14782 59 14783
= 302 148
imp 14785 89
all 14786
imp 14787 89
imp 315 14788
imp 564 14789
spec 322 5 3190
spec 14790 1 14791
imp 6895 315
spec 1382 583 3190
spec 14793 5 14794
mp 1647 14795 3190
mp 311 14792 14796
imp 5819 315
spec 1382 112 3190
spec 14798 1 14799
mp 1052 14800 3190
mp 315 14797 14801
mp 319 14784 14802
= 1 69
subst 14804 59 0 3190 5769
mp 3160 14803 14805
intro 14806
mp 14780 14781 14807
= 583 435
* 583 193
* 435 193
= 14810 14811
* 590 193
= 14813 14810
= 590 583
imp 14814 14815
* 761 193
= 14817 221
= 761 5
imp 14818 14819
all 14820
spec 229 583 3190
spec 14821 435 14822
spec 14816 1 14823
= 10895 10905
* 590 419
= 14826 1
* 435 69
* 419 590
= 14829 1
* 69 435
* 419 583
= 14832 1
* 583 419
= 1 14834
= 14834 1
* 435 12515
* 583 12578
= 14838 1
* 5 10883
* 17 10886
= 14841 70
refl 14840
law 14843
subst 14842 10883 10850 10909 14844
* 12335 17
spec 12339 17 12345
* 12300 17
* 10884 112
= 14849 10961
refl 14848
law 14851
subst 14850 12300 12335 12351 14852
= 1 14849
spec 12358 17 12359
subst 14854 14848 14837 14855 14852
subst 14839 14848 14846 14853 14856
subst 14839 14846 14840 14847 14857
subst 14839 14840 11838 14845 14858
= 14834 10905
= 324 10961
spec 66 17 3190
spec 14861 5 14862
refl 14828
law 14864
subst 14860 69 12515 14863 14865
subst 14836 14837 11838 14859 14866
subst 14835 14828 11838 14867 14865
* 17 324
= 12581 14869
spec 12343 17 12344
spec 14870 435 14871
= 14832 10906
refl 14831
law 14874
subst 14873 69 12515 14863 14875
subst 14833 12961 11838 14872 14876
subst 14833 11838 14828 14868 14877
= 1 14832
= 8799 761
= 4528 794
* 324 583
= 14882 127
imp 5939 14883
imp 11183 14884
imp 11248 14885
imp 14881 14886
imp 11222 14887
+ 794 583
= 14889 1102
= 3031 1177
imp 14891 89
all 14892
imp 14893 89
+ 1182 761
= 17 14895
imp 14896 89
all 14897
imp 14898 89
imp 14899 89
imp 14894 14900
imp 14901 89
imp 14902 89
imp 1174 14903
imp 14904 89
imp 14905 89
imp 247 14906
imp 14907 89
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
all 14912
imp 14913 89
= 6910 435
imp 6869 14915
imp 1458 14916
imp 14914 14917
imp 14890 14918
imp 11287 14919
all 14920
+ 1102 590
= 14922 1000
imp 6895 1460
imp 1202 14924
imp 3077 14925
imp 14923 14926
imp 11337 14927
all 14928
all 14929
= 794 0
imp 11350 14931
* 59 992
= 14933 17
imp 14934 89
imp 1052 14935
imp 14936 89
imp 14937 89
imp 11416 14938
imp 14939 89
imp 14940 89
imp 11392 14941
imp 14942 89
imp 14943 89
imp 11358 14944
imp 14945 89
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
imp 14955 89
all 14956
imp 14957 89
imp 11356 14958
imp 14959 89
imp 14932 14960
imp 14961 89
imp 1052 11129
imp 3701 14963
imp 3252 14964
imp 3677 14965
imp 14962 14966
all 14967
all 14968
all 14969
= 11449 992
imp 14971 89
all 14972
imp 14973 89
imp 14974 1389
+ 992 1
= 14976 1422
imp 14977 89
all 14978
imp 14979 89
+ 3042 112
= 14981 3217
= 633 11367
imp 14983 89
all 14984
imp 14985 89
+ 11372 127
= 17 14987
imp 14988 89
all 14989
imp 14990 89
imp 14991 89
imp 14986 14992
imp 14993 89
imp 14994 89
imp 11365 14995
imp 14996 89
imp 14997 89
imp 247 14998
imp 14999 89
imp 15000 89
all 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
imp 15006 1464
imp 15007 89
imp 15008 89
imp 11493 15009
imp 15010 89
imp 15011 89
imp 14982 15012
imp 15013 89
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 14980 15026
imp 15027 89
imp 14975 15028
imp 15029 89
imp 4483 1528
imp 3402 15031
imp 5345 15032
imp 15030 15033
all 15034
all 15035
all 15036
all 15037
+ 3225 1
= 15039 583
imp 15040 89
all 15041
imp 15042 89
imp 15043 1389
= 1391 1167
imp 15045 89
all 15046
imp 15047 89
= 1396 3367
v n23
= 169 15050
imp 15051 89
all 15052
imp 15053 89
imp 15054 286
all 15055
all 15056
* 10329 5
s 15058
= 963 15059
imp 15060 89
all 15061
imp 15062 89
* 1 15059
+ 15064 435
= 17 15065
imp 15066 89
all 15067
imp 15068 89
imp 15069 89
imp 15063 15070
imp 15071 89
imp 15072 89
imp 15057 15073
imp 15074 89
imp 15075 89
imp 247 15076
imp 15077 89
imp 15078 89
all 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 15084 1467
imp 15085 89
imp 15086 89
imp 15049 15087
imp 15088 89
imp 15089 89
all 15090
imp 15091 89
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
all 15099
imp 15100 89
imp 15048 15101
imp 15102 89
imp 15044 15103
imp 15104 89
= 1489 1422
imp 5435 1529
imp 15106 15107
imp 15105 15108
all 15109
all 15110
all 15111
all 15112
all 15113
spec 1538 761 3190
spec 15114 590 15115
spec 15038 435 15116
spec 14970 127 15117
spec 14930 112 15118
spec 14921 17 15119
spec 14888 5 15120
mp 11157 15121 3190
mp 14880 15122 3190
mp 11183 15123 3190
mp 1623 15124 3190
mp 1871 15125 3190
subst 14879 14831 112 15126 14875
subst 5309 14831 14828 14878 15127
imp 3669 11191
imp 3701 11198
imp 15130 89
imp 15131 89
imp 3252 15132
imp 15133 89
imp 15134 89
imp 3677 15135
imp 15136 89
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
imp 3675 15149
imp 15150 89
imp 15129 15151
imp 15152 89
imp 5339 11256
imp 4483 11263
imp 15155 89
imp 15156 89
imp 3402 15157
imp 15158 89
imp 15159 89
imp 5345 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
imp 15165 89
all 15166
imp 15167 89
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
all 15172
imp 15173 89
imp 5344 15174
imp 15175 89
imp 15154 15176
imp 15177 89
* 324 590
= 15179 127
imp 5939 15180
imp 11183 15181
imp 11248 15182
imp 14881 15183
imp 15178 15184
imp 5391 11301
imp 5459 11313
imp 15187 89
imp 15188 89
imp 5435 15189
imp 15190 89
imp 15191 89
imp 5399 15192
imp 15193 89
imp 15194 89
all 15195
imp 15196 89
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
imp 5397 15206
imp 15207 89
imp 15186 15208
imp 15209 89
= 1459 435
imp 6869 15211
imp 1458 15212
imp 14914 15213
imp 14890 15214
imp 15210 15215
all 15216
imp 11300 14931
imp 6675 14938
imp 15219 89
imp 15220 89
imp 5546 15221
imp 15222 89
imp 15223 89
imp 11307 15224
imp 15225 89
imp 15226 89
all 15227
imp 15228 89
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
all 15236
imp 15237 89
imp 11306 15238
imp 15239 89
imp 15218 15240
imp 15241 89
imp 6895 11129
imp 1202 15243
imp 3077 15244
imp 14923 15245
imp 15242 15246
all 15247
all 15248
= 1102 0
imp 11350 15250
* 59 1422
= 15252 17
imp 15253 89
imp 1052 15254
imp 15255 89
imp 15256 89
imp 11416 15257
imp 15258 89
imp 15259 89
imp 11392 15260
imp 15261 89
imp 15262 89
imp 11358 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
all 15275
imp 15276 89
imp 11356 15277
imp 15278 89
imp 15251 15279
imp 15280 89
imp 1052 11194
imp 3701 15282
imp 3252 15283
imp 3677 15284
imp 15281 15285
all 15286
all 15287
all 15288
spec 15038 583 15116
spec 15289 127 15290
spec 15249 112 15291
spec 15217 17 15292
spec 15185 5 15293
mp 15153 15294 3190
mp 14880 15295 3190
mp 11183 15296 3190
mp 1623 15297 3190
mp 1871 15298 3190
subst 14830 112 14828 15128 15299
= 1 14829
* 12515 583
spec 14870 583 14871
= 14829 10896
refl 13027
law 15305
subst 15304 69 12515 14863 15306
subst 14830 15302 12954 15303 15307
subst 15301 13027 12954 15308 15306
* 583 12515
* 590 12578
= 15311 1
* 5 10884
* 17 10887
= 15314 70
refl 15313
law 15316
subst 15315 10884 10851 10899 15317
* 12370 17
spec 12548 17 12549
* 12379 17
* 12661 112
= 15322 10961
refl 15321
law 15324
subst 15323 12379 12370 12667 15325
= 1 15322
spec 12810 17 12811
subst 15327 15321 15310 15328 15325
subst 15312 15321 15319 15326 15329
subst 15312 15319 15313 15320 15330
subst 15312 15313 12954 15318 15331
= 14826 10895
* 583 69
refl 15334
law 15335
subst 15333 69 12515 14863 15336
subst 14827 15310 12954 15332 15337
subst 14827 12954 13027 15309 15338
subst 14827 13027 14828 15300 15339
subst 14825 69 193 3190 15340
mp 14812 14824 15341
mp 14809 3190 15342
intro 15343
gen 15344
mp 14778 14808 15345
intro 15346
dne 15347
mp 2992 3190 15348
intro 15349
gen 15350
mp 5269 5270 15351
intro 15352
dne 15353
mp 3125 3190 15354
intro 15355
gen 15356
mp 9603 9604 15357
intro 15358
dne 15359
mp 2993 3190 15360
intro 15361
gen 15362
mp 9603 9604 15363
intro 15364
dne 15365
mp 37 3190 15366
intro 15367
gen 15368
mp 1585 8656 15369
intro 15370
dne 15371
mp 104 3190 15372
intro 15373
spec 9511 1 9512
mp 1581 15375 3190
mp 1696 15376 3190
subst 6907 1 0 15377 7019
subst 3589 0 1 15378 9515
mp 104 3190 15379
intro 15380
mp 8639 15374 15381
intro 15382
dne 15383
intro 15384
intro 15385
gen 15386
gen 15387
gen 15388
gen 15389
mp 1702 14775 15390
intro 15391
mp 1544 3190 3190
intro 15393
intro 15394
mp 1571 3190 15395
intro 15396
dne 15397
mp 1543 15398 3190
intro 15399
intro 15400
gen 15401
gen 15402
gen 15403
mp 1577 15392 15404
intro 15405
mp 1485 3190 3190
intro 15407
intro 15408
mp 1487 3190 15409
intro 15410
dne 15411
mp 1395 15412 14454
= 14831 112
= 14832 127
* 6820 590
= 15416 435
* 12975 761
= 15418 583
* 12754 794
= 15420 1
= 3206 1177
imp 15422 89
all 15423
imp 15424 89
+ 1182 794
= 17 15426
imp 15427 89
all 15428
imp 15429 89
imp 15430 89
imp 15425 15431
imp 15432 89
imp 15433 89
imp 1174 15434
imp 15435 89
imp 15436 89
imp 247 15437
imp 15438 89
imp 15439 89
all 15440
imp 15441 89
imp 15442 89
all 15443
imp 15444 89
= 3356 3052
imp 15446 89
all 15447
imp 15448 89
+ 3057 1102
= 17 15450
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
imp 15449 15455
imp 15456 89
imp 15457 89
imp 3049 15458
imp 15459 89
imp 15460 89
imp 247 15461
imp 15462 89
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
all 15467
imp 15468 89
= 736 3052
imp 15470 89
all 15471
imp 15472 89
+ 3057 112
= 17 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15473 15479
imp 15480 89
imp 15481 89
imp 3049 15482
imp 15483 89
imp 15484 89
imp 247 15485
imp 15486 89
imp 15487 89
all 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
= 590 1
imp 15493 15494
imp 15469 15495
= 736 3227
imp 15497 89
all 15498
imp 15499 89
+ 3232 112
= 17 15501
imp 15502 89
all 15503
imp 15504 89
imp 15505 89
imp 15500 15506
imp 15507 89
imp 15508 89
imp 3224 15509
imp 15510 89
imp 15511 89
imp 247 15512
imp 15513 89
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
all 15518
imp 15519 89
imp 15520 104
imp 4483 15521
all 15522
spec 1375 1102 3190
spec 15523 583 15524
spec 15496 17 15525
mp 15445 15526 3190
mp 1421 15527 3190
subst 4104 583 17 15528 4106
* 12368 794
= 15530 112
= 3031 1433
imp 15532 89
all 15533
imp 15534 89
+ 1438 761
= 17 15536
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
imp 15535 15541
imp 15542 89
imp 15543 89
imp 1429 15544
imp 15545 89
imp 15546 89
imp 247 15547
imp 15548 89
imp 15549 89
all 15550
imp 15551 89
imp 15552 89
all 15553
imp 15554 89
= 736 1177
imp 15556 89
all 15557
imp 15558 89
+ 1182 112
= 17 15560
imp 15561 89
all 15562
imp 15563 89
imp 15564 89
imp 15559 15565
imp 15566 89
imp 15567 89
imp 1174 15568
imp 15569 89
imp 15570 89
imp 247 15571
imp 15572 89
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
all 15577
imp 15578 89
= 583 1
imp 15579 15580
imp 15445 15581
imp 15493 104
imp 3701 15583
all 15584
spec 1375 794 3190
spec 15585 435 15586
spec 15582 5 15587
mp 15555 15588 3190
mp 1458 15589 3190
subst 3469 435 5 15590 3471
* 70 794
= 15592 112
= 1384 1598
imp 15594 89
all 15595
imp 15596 89
+ 1603 590
= 17 15598
imp 15599 89
all 15600
imp 15601 89
imp 15602 89
imp 15597 15603
imp 15604 89
imp 15605 89
imp 1595 15606
imp 15607 89
imp 15608 89
imp 247 15609
imp 15610 89
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
all 15615
imp 15616 89
= 3031 1003
imp 15618 89
all 15619
imp 15620 89
+ 1008 761
= 17 15622
imp 15623 89
all 15624
imp 15625 89
imp 15626 89
imp 15621 15627
imp 15628 89
imp 15629 89
imp 999 15630
imp 15631 89
imp 15632 89
imp 247 15633
imp 15634 89
imp 15635 89
all 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 10720 6819
imp 15641 15642
= 736 1433
imp 15644 89
all 15645
imp 15646 89
+ 1438 112
= 17 15648
imp 15649 89
all 15650
imp 15651 89
imp 15652 89
imp 15647 15653
imp 15654 89
imp 15655 89
imp 1429 15656
imp 15657 89
imp 15658 89
imp 247 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 15664 89
all 15665
imp 15666 89
imp 15667 104
imp 1458 15668
all 15669
spec 1375 590 3190
spec 15670 127 15671
spec 15643 1 15672
mp 15617 15673 3190
imp 582 286
all 15675
all 15676
* 369 5
s 15678
= 633 15679
imp 15680 89
all 15681
imp 15682 89
* 1 15679
+ 15684 127
= 17 15685
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
imp 15683 15690
imp 15691 89
imp 15692 89
imp 15677 15693
imp 15694 89
imp 15695 89
imp 247 15696
imp 15697 89
imp 15698 89
all 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
+ 794 590
= 1396 15705
+ 1 761
= 5236 15707
= 127 761
imp 15708 15709
= 3496 13
= 435 5
imp 15711 15712
all 15713
spec 46 112 3190
spec 15714 590 15715
spec 15710 794 15716
= 6461 1
+ 1102 761
= 1 15719
refl 15705
law 15721
subst 15720 15705 1102 3190 15722
subst 15718 1102 15705 15723 3190
mp 15706 15717 15724
subst 15704 112 590 15725 3190
mp 6895 15674 15726
subst 4150 127 1 15727 4152
subst 15593 1 127 15728 3190
subst 15531 5 435 15591 15729
subst 15421 17 583 15529 15730
intro 15731
mp 1460 3190 3190
intro 15733
intro 15734
mp 1462 3190 15735
intro 15736
dne 15737
mp 1460 15732 15738
intro 15739
intro 14573
intro 15741
mp 1462 3190 15742
intro 15743
dne 15744
mp 1052 15740 15745
intro 15746
mp 1463 3190 3190
intro 15748
intro 15749
mp 1465 3190 15750
intro 15751
dne 15752
mp 1463 15747 15753
intro 15754
mp 1458 3190 3190
intro 15756
intro 15757
mp 1465 3190 15758
intro 15759
dne 15760
mp 1458 15755 15761
intro 15762
mp 1466 3190 3190
intro 15764
intro 15765
mp 1468 3190 15766
intro 15767
dne 15768
mp 1466 15763 15769
intro 15770
mp 1421 3190 3190
intro 15772
intro 15773
mp 1468 3190 15774
intro 15775
dne 15776
mp 1421 15771 15777
intro 15778
mp 1469 3190 3190
intro 15780
intro 15781
mp 1471 3190 15782
intro 15783
dne 15784
mp 1469 15779 15785
intro 15786
mp 1397 3190 3190
intro 15788
intro 15789
mp 1471 3190 15790
intro 15791
dne 15792
mp 1397 15787 15793
intro 15794
mp 1472 15795 3190
mp 15419 3190 15796
intro 15797
gen 15798
mp 1474 3190 15799
intro 15800
dne 15801
mp 15417 3190 15802
intro 15803
gen 15804
mp 1477 3190 15805
intro 15806
dne 15807
mp 15415 3190 15808
intro 15809
gen 15810
mp 1480 3190 15811
intro 15812
dne 15813
mp 15414 3190 15814
intro 15815
gen 15816
mp 1483 15413 15817
intro 15818
dne 15819
intro 15820
intro 15821
intro 15822
intro 15823
intro 15824
gen 15825
gen 15826
gen 15827
gen 15828
gen 15829
gen 15830
gen 15831
mp 1539 15406 15832
intro 15833
imp 1302 315
all 15835
imp 1382 15836
all 15837
imp 1275 315
all 15839
ind 1382
spec 1277 1 3190
mp 1275 15842 3190
subst 6907 1 51 15843 7019
spec 306 0 3190
subst 315 51 1 15844 15845
intro 15846
gen 15847
mp 15840 15841 15848
= 169 964
imp 15850 89
all 15851
imp 15852 89
imp 15853 286
all 15854
all 15855
* 2177 5
s 15857
= 736 15858
imp 15859 89
all 15860
imp 15861 89
* 1 15858
+ 15863 112
= 17 15864
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15862 15869
imp 15870 89
imp 15871 89
imp 15856 15872
imp 15873 89
imp 15874 89
imp 247 15875
imp 15876 89
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
all 15881
imp 15882 89
= 5 374
imp 15884 89
imp 1052 15885
imp 15886 89
imp 15887 89
all 15888
imp 15889 89
imp 15883 15890
spec 1346 5 3190
spec 15891 1 15892
mp 1302 15893 3190
subst 5820 5 1337 3190 5979
= 302 369
imp 15896 89
all 15897
imp 15898 89
= 302 632
imp 15900 89
all 15901
imp 15902 89
= 302 639
imp 15904 89
all 15905
imp 15906 89
imp 315 15907
imp 15903 15908
spec 322 168 3190
spec 15909 1 15910
spec 306 17 3190
mp 15899 15911 15912
imp 1052 315
spec 15914 1 3190
mp 1336 15915 3190
mp 315 15913 15916
subst 315 1337 5 15895 15917
intro 15918
mp 1338 3190 3190
intro 15920
intro 15921
mp 1340 3190 15922
intro 15923
dne 15924
mp 1338 15919 15925
intro 15926
mp 1336 3190 3190
intro 15928
intro 15929
mp 1340 3190 15930
intro 15931
dne 15932
mp 1336 15927 15933
intro 15934
mp 1341 15935 3190
mp 311 3190 15936
intro 15937
gen 15938
mp 1343 15894 15939
intro 15940
dne 15941
intro 15942
gen 15943
intro 15944
gen 15945
mp 15838 15849 15946
mp 1383 15834 15947
intro 15948
imp 204 89
spec 630 1 3190
spec 629 5 15951
mp 15950 15952 3190
mp 186 3190 15953
intro 15954
dne 15955
intro 15956
gen 15957
gen 15958
mp 1380 15949 15959
intro 15960
= 633 15858
imp 15962 89
all 15963
imp 15964 89
+ 15863 127
= 17 15966
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
imp 15965 15971
imp 15972 89
imp 15973 89
imp 15856 15974
imp 15975 89
imp 15976 89
imp 247 15977
imp 15978 89
imp 15979 89
all 15980
imp 15981 89
imp 15982 89
all 15983
imp 15984 89
imp 15883 104
imp 15985 15986
all 15987
all 15988
imp 1375 15989
all 15990
imp 1275 104
imp 2054 15992
all 15993
all 15994
ind 1375
spec 1277 5 3190
mp 2054 15997 3190
subst 3589 51 1 15844 15998
intro 15999
intro 16000
gen 16001
gen 16002
mp 15995 15996 16003
= 17 374
imp 16005 89
imp 1052 16006
imp 16007 89
imp 16008 89
all 16009
= 169 1110
imp 16011 89
all 16012
imp 16013 89
imp 16014 286
all 16015
all 16016
* 7949 5
s 16018
= 736 16019
imp 16020 89
all 16021
imp 16022 89
* 1 16019
+ 16024 112
= 17 16025
imp 16026 89
all 16027
imp 16028 89
imp 16029 89
imp 16023 16030
imp 16031 89
imp 16032 89
imp 16017 16033
imp 16034 89
imp 16035 89
imp 247 16036
imp 16037 89
imp 16038 89
all 16039
imp 16040 89
imp 16041 89
all 16042
imp 16043 89
= 5 642
imp 16045 89
imp 5819 16046
imp 16047 89
imp 16048 89
all 16049
imp 16050 89
imp 16044 16051
spec 1346 17 3190
spec 16052 5 16053
mp 15985 16054 3190
= 17 642
imp 16056 89
imp 5819 16057
imp 16058 89
imp 16059 89
all 16060
= 633 16019
imp 16062 89
all 16063
imp 16064 89
+ 16024 127
= 17 16066
imp 16067 89
all 16068
imp 16069 89
imp 16070 89
imp 16065 16071
imp 16072 89
imp 16073 89
imp 16017 16074
imp 16075 89
imp 16076 89
imp 247 16077
imp 16078 89
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
all 16083
imp 16084 89
= 169 1498
imp 16086 89
all 16087
imp 16088 89
imp 16089 286
all 16090
all 16091
* 8293 5
s 16093
= 736 16094
imp 16095 89
all 16096
imp 16097 89
* 1 16094
+ 16099 112
= 17 16100
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 16098 16105
imp 16106 89
imp 16107 89
imp 16092 16108
imp 16109 89
imp 16110 89
imp 247 16111
imp 16112 89
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
all 16117
imp 16118 89
= 5 9692
imp 16120 89
imp 5939 16121
imp 16122 89
imp 16123 89
all 16124
imp 16125 89
imp 16119 16126
spec 1346 112 3190
spec 16127 5 16128
mp 16085 16129 3190
= 10836 1
mp 16056 3190 3190
intro 16132
intro 16133
mp 16058 3190 16134
intro 16135
dne 16136
subst 3458 17 642 16137 3460
= 10836 9692
imp 5939 3589
imp 1990 16140
imp 6869 104
imp 1647 16142
all 16143
spec 16144 5 3190
spec 16141 1 16145
= 112 639
imp 16147 89
imp 1871 16148
intro 6373
intro 16150
mp 16149 3190 16151
intro 16152
dne 16153
mp 1871 16146 16154
mp 5819 3190 3190
intro 16156
intro 16157
mp 16058 3190 16158
intro 16159
dne 16160
mp 5819 16155 16161
refl 639
law 16163
subst 16139 5 1 16162 16164
subst 16131 642 17 16138 16165
mp 16147 3190 3190
intro 16167
intro 16168
mp 16149 3190 16169
intro 16170
dne 16171
subst 5309 639 17 16166 16172
mp 2993 3190 16173
intro 16174
gen 16175
mp 16061 16130 16176
intro 16177
dne 16178
mp 37 3190 16179
intro 16180
gen 16181
mp 16010 16055 16182
intro 16183
dne 16184
intro 16185
intro 16186
gen 16187
gen 16188
intro 16189
gen 16190
mp 15991 16004 16191
mp 1376 15961 16192
intro 16193
imp 16010 89
= 112 642
imp 16196 89
imp 5819 16197
imp 16198 89
imp 16199 89
all 16200
imp 16201 89
s 10836
= 7 16203
imp 16204 89
all 16205
imp 16206 89
* 1 16203
+ 16208 5
= 112 16209
imp 16210 89
all 16211
imp 16212 89
imp 16213 89
imp 16207 16214
imp 16215 89
imp 16216 89
all 16217
= 435 259
imp 16219 89
all 16220
imp 16221 89
imp 16222 89
imp 257 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
all 16228
spec 406 5 3190
spec 16229 1 16230
spec 404 112 16231
= 127 9692
imp 16233 89
imp 5939 16234
imp 16235 89
imp 16236 89
all 16237
imp 16238 89
spec 16237 1 3190
= 127 240
imp 16241 89
all 16242
imp 16243 89
imp 16244 89
imp 238 16245
imp 16246 89
= 583 259
imp 16248 89
all 16249
imp 16250 89
imp 16251 89
imp 257 16252
imp 16253 89
= 583 278
imp 16255 89
all 16256
imp 16257 89
imp 16258 89
imp 276 16259
imp 16260 89
imp 16254 16261
imp 895 16262
all 16263
all 16264
= 169 900
imp 16266 89
all 16267
imp 16268 89
+ 905 17
= 127 16270
imp 16271 89
all 16272
imp 16273 89
imp 16274 89
imp 16269 16275
imp 16276 89
imp 16277 89
imp 16265 16278
imp 16279 89
imp 16280 89
imp 16247 16281
imp 16282 89
imp 16283 89
all 16284
imp 16285 89
spec 5817 17 3190
s 10863
= 232 16288
imp 16289 89
all 16290
imp 16291 89
* 1 16288
+ 16293 51
= 112 16294
imp 16295 89
all 16296
imp 16297 89
imp 16298 89
imp 16292 16299
imp 16300 89
* 270 127
s 16302
= 269 16303
imp 16304 89
all 16305
imp 16306 89
* 1 16303
+ 16308 267
= 435 16309
imp 16310 89
all 16311
imp 16312 89
imp 16313 89
imp 16307 16314
imp 16315 89
imp 818 16316
imp 1306 16317
all 16318
all 16319
imp 16320 16217
imp 16321 89
imp 16322 89
imp 16301 16323
imp 16324 89
spec 16284 5 3190
mp 16301 3190 3190
= 7 455
imp 16328 89
all 16329
imp 16330 89
* 1 455
+ 16332 5
= 583 16333
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
imp 16331 16338
imp 16339 89
+ 15679 1
* 7578 435
s 16342
= 16341 16343
imp 16344 89
all 16345
imp 16346 89
* 1 16343
+ 16348 15678
= 583 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 16347 16354
imp 16355 89
imp 16340 16356
imp 8435 16357
* 270 583
s 16359
= 269 16360
imp 16361 89
all 16362
imp 16363 89
* 1 16360
+ 16365 267
= 590 16366
imp 16367 89
all 16368
imp 16369 89
imp 16370 89
imp 16364 16371
imp 16372 89
imp 599 16373
imp 16089 16374
all 16375
spec 16376 5 3190
spec 16358 1 16377
= 1160 964
imp 16379 89
all 16380
imp 16381 89
imp 4305 13991
imp 4065 16383
spec 13996 583 13997
spec 16384 844 16385
mp 1306 16386 3190
spec 102 583 3190
mp 16382 16387 16388
mp 15853 16378 16389
mp 818 16390 3190
intro 16391
intro 16392
gen 16393
gen 16394
mp 16320 3190 16395
mp 16216 16396 3190
intro 16397
mp 16322 16327 16398
intro 16399
mp 16325 16326 16400
intro 16401
mp 16286 16287 16402
intro 16403
mp 5819 3190 16404
+ 1311 1
* 2177 17
s 16407
= 16406 16408
imp 16409 89
all 16410
imp 16411 89
* 1 16408
+ 16413 1310
= 112 16414
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 16412 16419
imp 16420 89
= 633 16408
imp 16422 89
all 16423
imp 16424 89
+ 16413 127
= 112 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16425 16431
imp 16432 89
* 7949 112
s 16434
= 963 16435
imp 16436 89
all 16437
imp 16438 89
* 1 16435
+ 16440 435
= 127 16441
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
imp 16439 16446
imp 16447 89
= 7 16435
imp 16449 89
all 16450
imp 16451 89
+ 16440 5
= 127 16453
imp 16454 89
all 16455
imp 16456 89
imp 16457 89
imp 16452 16458
imp 16459 89
imp 16460 5309
imp 16448 16461
* 8293 127
s 16463
= 169 16464
imp 16465 89
all 16466
imp 16467 89
* 1 16464
+ 16469 17
= 435 16470
imp 16471 89
all 16472
imp 16473 89
imp 16474 89
imp 16468 16475
imp 16476 89
= 7 16464
imp 16478 89
all 16479
imp 16480 89
+ 16469 5
= 435 16482
imp 16483 89
all 16484
imp 16485 89
imp 16486 89
imp 16481 16487
imp 16488 89
imp 16489 104
imp 16477 16490
all 16491
= 169 455
imp 16493 89
all 16494
imp 16495 89
+ 16332 17
= 583 16497
imp 16498 89
all 16499
imp 16500 89
imp 16501 89
imp 16496 16502
imp 16503 89
imp 16340 104
imp 16504 16505
all 16506
all 16507
= 590 533
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
imp 531 16513
imp 16514 89
= 590 688
imp 16516 89
all 16517
imp 16518 89
imp 16519 89
imp 687 16520
imp 16521 89
imp 16522 104
imp 16515 16523
all 16524
all 16525
all 16526
spec 701 17 3190
spec 16527 5 16528
spec 16508 632 16529
spec 16492 112 16530
spec 16462 642 16531
mp 16433 16532 3190
= 963 634
imp 16534 89
all 16535
imp 16536 89
= 2785 844
imp 16538 89
all 16539
imp 16540 89
s 10839
= 7 16542
imp 16543 89
all 16544
imp 16545 89
* 1 16542
+ 16547 5
= 127 16548
imp 16549 89
all 16550
imp 16551 89
imp 16552 89
imp 16546 16553
imp 16554 89
+ 900 1
= 16556 16435
imp 16557 89
all 16558
imp 16559 89
+ 16440 899
= 127 16561
imp 16562 89
all 16563
imp 16564 89
imp 16565 89
imp 16560 16566
imp 16567 89
imp 16555 16568
imp 16541 16569
imp 15853 16317
all 16571
spec 16572 127 3190
spec 16570 1 16573
spec 92 632 3190
mp 16537 16574 16575
mp 16216 16576 3190
mp 16421 16533 16577
mp 16196 16405 16578
intro 16579
mp 16199 16240 16580
intro 16581
mp 16239 3190 16582
intro 16583
gen 16584
mp 16218 16232 16585
intro 16586
dne 16587
intro 16588
mp 1290 3190 3190
intro 16590
intro 16591
mp 1292 3190 16592
intro 16593
dne 16594
mp 1290 16589 16595
intro 16596
mp 851 3190 3190
intro 16598
intro 16599
mp 1292 3190 16600
intro 16601
dne 16602
mp 851 16597 16603
intro 16604
mp 1293 3190 3190
intro 16606
intro 16607
mp 1295 3190 16608
intro 16609
dne 16610
mp 1293 16605 16611
intro 16612
mp 247 3190 3190
intro 16614
intro 16615
mp 1295 3190 16616
intro 16617
dne 16618
mp 247 16613 16619
intro 16620
mp 1296 16621 3190
mp 16202 3190 16622
intro 16623
gen 16624
mp 1298 3190 16625
intro 16626
dne 16627
mp 16195 3190 16628
intro 16629
gen 16630
mp 1301 3190 16631
intro 16632
dne 16633
intro 16634
gen 16635
gen 16636
mp 1347 16194 16637
intro 16638
= 5 51
= 17 51
= 633 16288
imp 16642 89
all 16643
imp 16644 89
+ 16293 127
= 112 16646
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
imp 16645 16651
imp 16652 89
= 7 16288
imp 16654 89
all 16655
imp 16656 89
+ 16293 5
= 112 16658
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
imp 16657 16663
imp 16664 89
imp 16665 7130
imp 16653 16666
s 10866
= 169 16668
imp 16669 89
all 16670
imp 16671 89
* 1 16668
+ 16673 17
= 127 16674
imp 16675 89
all 16676
imp 16677 89
imp 16678 89
imp 16672 16679
imp 16680 89
= 7 16668
imp 16682 89
all 16683
imp 16684 89
+ 16673 5
= 127 16686
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16685 16691
imp 16692 89
imp 16693 104
imp 16681 16694
all 16695
= 583 533
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 531 16701
imp 16702 89
= 583 688
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 687 16708
imp 16709 89
imp 16710 104
imp 16703 16711
all 16712
all 16713
all 16714
spec 701 5 3190
spec 16715 1 16716
spec 699 0 16717
spec 16696 17 16718
spec 16667 51 16719
mp 1263 16720 3190
mp 247 16721 3190
intro 16722
mp 1263 3190 3190
intro 16724
intro 16725
mp 1265 3190 16726
intro 16727
dne 16728
mp 1263 16723 16729
intro 16730
mp 289 3190 3190
intro 16732
intro 16733
mp 1265 3190 16734
intro 16735
dne 16736
mp 289 16731 16737
intro 16738
mp 1266 3190 3190
intro 16740
intro 16741
mp 1268 3190 16742
intro 16743
dne 16744
mp 1266 16739 16745
intro 16746
mp 1268 3190 16616
intro 16748
dne 16749
mp 247 16747 16750
intro 16751
mp 1269 16752 3190
mp 16641 3190 16753
intro 16754
gen 16755
mp 1271 3190 16756
intro 16757
dne 16758
mp 16640 3190 16759
intro 16760
gen 16761
mp 1274 3190 16762
intro 16763
dne 16764
intro 16765
gen 16766
mp 1278 16639 16767
intro 16768
+ 127 761
= 302 16770
imp 16771 89
all 16772
imp 16773 89
+ 112 590
= 302 16775
imp 16774 16776
+ 16770 1
= 16778 51
imp 16779 89
all 16780
imp 16781 89
imp 16782 191
imp 16783 89
imp 16777 16784
imp 16785 89
imp 16786 4331
imp 16787 89
imp 16788 89
all 16789
imp 16790 89
imp 16791 1938
imp 16792 89
imp 16793 89
imp 1647 16794
imp 16795 89
imp 16796 89
all 16797
imp 16798 89
imp 16799 89
all 16800
imp 16801 89
subst 4150 127 17 3190 4152
= 302 8799
imp 16804 89
all 16805
imp 16806 89
= 302 1587
imp 16807 16808
+ 8799 1
= 16810 51
imp 16811 89
all 16812
imp 16813 89
imp 16814 191
imp 16815 89
imp 16809 16816
imp 16817 89
imp 16818 2549
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
imp 16823 1938
imp 16824 89
imp 16825 89
imp 1371 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
imp 16831 89
all 16832
imp 16833 89
subst 3454 112 5 3190 3456
subst 16834 5 112 16835 3190
subst 16802 17 127 16803 16836
intro 16837
intro 16838
intro 16839
gen 16840
gen 16841
gen 16842
gen 16843
gen 16844
mp 1251 16769 16845
intro 16846
imp 1302 89
all 16848
imp 16849 89
imp 888 16850
all 16851
imp 1275 89
all 16853
imp 16854 89
ind 888
spec 16853 51 3190
mp 301 16857 3190
intro 16858
mp 16855 16856 16859
imp 15883 89
all 16861
imp 16862 89
spec 16861 58 3190
* 634 112
s 16865
+ 16866 1
= 16867 15858
imp 16868 89
all 16869
imp 16870 89
+ 15863 16865
= 17 16872
imp 16873 89
all 16874
imp 16875 89
imp 16876 89
imp 16871 16877
imp 16878 89
imp 16879 89
imp 15856 16880
imp 16881 89
imp 16882 89
imp 247 16883
imp 16884 89
imp 16885 89
all 16886
imp 16887 89
imp 16888 89
all 16889
imp 16890 89
imp 1336 16891
spec 884 5 3190
spec 16892 1 16893
mp 843 16894 3190
mp 882 16864 16895
intro 16896
mp 16863 3190 16897
intro 16898
gen 16899
mp 887 3190 16900
intro 16901
dne 16902
intro 16903
gen 16904
mp 16852 16860 16905
mp 889 16847 16906
intro 16907
* 634 127
s 16909
+ 16910 1
= 16911 15858
imp 16912 89
all 16913
imp 16914 89
+ 15863 16909
= 17 16916
imp 16917 89
all 16918
imp 16919 89
imp 16920 89
imp 16915 16921
imp 16922 89
imp 16923 89
imp 15856 16924
imp 16925 89
imp 16926 89
imp 247 16927
imp 16928 89
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
all 16933
imp 16934 89
* 844 435
s 16936
+ 16937 1
= 16938 16019
imp 16939 89
all 16940
imp 16941 89
+ 16024 16936
= 17 16943
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
imp 16942 16948
imp 16949 89
imp 16950 89
imp 16017 16951
imp 16952 89
imp 16953 89
imp 247 16954
imp 16955 89
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
= 7 452
imp 16963 89
all 16964
imp 16965 89
* 1 452
+ 16967 5
= 583 16968
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16966 16973
imp 16974 89
imp 16975 266
imp 16014 16976
all 16977
all 16978
imp 16979 89
imp 16950 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 16985 89
all 16986
imp 599 266
imp 16089 16988
all 16989
all 16990
imp 16991 89
imp 16107 16992
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
all 16998
imp 16999 89
* 369 17
= 794 763
imp 17002 89
all 17003
imp 17004 89
imp 17005 89
imp 760 17006
imp 17007 89
imp 17008 266
imp 754 17009
all 17010
all 17011
imp 17012 89
imp 750 17013
imp 17014 89
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
all 17019
imp 17020 89
all 17021
all 17022
spec 786 5 3190
spec 17023 1 17024
spec 784 369 17025
spec 17000 17001 17026
* 964 583
s 17028
+ 17029 1
= 17030 16094
imp 17031 89
all 17032
imp 17033 89
+ 16099 17028
= 17 17035
imp 17036 89
all 17037
imp 17038 89
imp 17039 89
imp 17034 17040
imp 17041 89
imp 17042 89
imp 16092 17043
imp 17044 89
imp 17045 89
imp 247 17046
imp 17047 89
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
all 17052
imp 17053 89
* 1110 590
s 17055
+ 17056 1
= 17057 8545
imp 17058 89
all 17059
imp 17060 89
+ 8550 17055
= 17 17062
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 17061 17067
imp 17068 89
imp 17069 89
imp 8543 17070
imp 17071 89
imp 17072 89
imp 247 17073
imp 17074 89
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
all 17079
imp 17080 89
= 112 240
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
imp 238 17086
imp 17087 89
= 435 278
imp 17089 89
all 17090
imp 17091 89
imp 17092 89
imp 276 17093
imp 17094 89
imp 16225 17095
imp 16089 17096
all 17097
all 17098
= 112 17035
imp 17100 89
all 17101
imp 17102 89
imp 17103 89
imp 17034 17104
imp 17105 89
imp 17106 89
imp 17099 17107
imp 17108 89
imp 17109 89
imp 17088 17110
imp 17111 89
imp 17112 89
all 17113
imp 17114 89
spec 17079 5 3190
spec 17113 1 3190
= 232 16668
imp 17118 89
all 17119
imp 17120 89
+ 16673 51
= 127 17122
imp 17123 89
all 17124
imp 17125 89
imp 17126 89
imp 17121 17127
imp 17128 89
= 302 844
imp 17130 89
all 17131
imp 17132 89
= 302 964
imp 17134 89
all 17135
imp 17136 89
* 51 127
s 17138
= 7 17139
imp 17140 89
all 17141
imp 17142 89
* 1 17139
+ 17144 5
= 435 17145
imp 17146 89
all 17147
imp 17148 89
imp 17149 89
imp 17143 17150
imp 17151 89
imp 17152 16665
imp 17137 17153
spec 16978 0 3190
spec 17154 51 17155
spec 306 435 3190
mp 17133 17156 17157
mp 17129 17158 3190
mp 247 3190 17159
= 5 590
imp 17161 89
* 270 435
s 17163
= 269 17164
imp 17165 89
all 17166
imp 17167 89
* 1 17164
+ 17169 267
= 583 17170
imp 17171 89
all 17172
imp 17173 89
imp 17174 89
imp 17168 17175
imp 17176 89
= 8526 1110
imp 17178 89
all 17179
imp 17180 89
= 7579 1498
imp 17182 89
all 17183
imp 17184 89
* 7578 583
s 17186
= 7 17187
imp 17188 89
all 17189
imp 17190 89
* 1 17187
+ 17192 5
= 590 17193
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
imp 17191 17198
imp 17199 89
* 7578 127
s 17201
= 7 17202
imp 17203 89
all 17204
imp 17205 89
* 1 17202
+ 17207 5
= 435 17208
imp 17209 89
all 17210
imp 17211 89
imp 17212 89
imp 17206 17213
imp 17214 89
imp 17200 17215
imp 17185 17216
imp 770 16975
imp 8540 17218
all 17219
spec 17220 6 3190
spec 17217 58 17221
= 7579 6
imp 17223 89
all 17224
imp 17225 89
imp 13991 17226
spec 175 6 3190
spec 17227 590 17228
mp 895 17229 3190
mp 17181 17222 17230
= 736 794
imp 17232 89
all 17233
imp 17234 89
* 369 583
s 17236
= 7 17237
imp 17238 89
all 17239
imp 17240 89
* 1 17237
+ 17242 5
= 590 17243
imp 17244 89
all 17245
imp 17246 89
imp 17247 89
imp 17241 17248
imp 17249 89
= 16341 17187
imp 17251 89
all 17252
imp 17253 89
+ 17192 15678
= 590 17255
imp 17256 89
all 17257
imp 17258 89
imp 17259 89
imp 17254 17260
imp 17261 89
imp 17250 17262
imp 17235 17263
* 270 590
s 17265
= 269 17266
imp 17267 89
all 17268
imp 17269 89
* 1 17266
+ 17271 267
= 761 17272
imp 17273 89
all 17274
imp 17275 89
imp 17276 89
imp 17270 17277
imp 17278 89
imp 770 17279
imp 1106 17280
all 17281
spec 17282 5 3190
spec 17264 1 17283
mp 895 17284 3190
all 17220
imp 2272 804
all 17287
all 17288
= 736 1498
imp 17290 89
all 17291
imp 17292 89
imp 695 17250
imp 17293 17294
imp 17289 17295
* 168 794
s 17297
= 7 17298
imp 17299 89
all 17300
imp 17301 89
* 1 17298
+ 17303 5
= 1102 17304
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
imp 17302 17309
imp 17310 89
imp 17311 770
imp 2121 17312
all 17313
all 17314
imp 16975 770
imp 8540 17316
imp 17315 17317
all 17318
* 168 1102
s 17320
= 7 17321
imp 17322 89
all 17323
imp 17324 89
* 1 17321
+ 17326 5
= 1000 17327
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
imp 17325 17332
imp 17333 89
imp 17334 803
imp 582 17335
all 17336
all 17337
imp 599 803
imp 811 17339
imp 17338 17340
all 17341
all 17342
* 168 1000
s 17344
= 7 17345
imp 17346 89
all 17347
imp 17348 89
* 1 17345
+ 17350 5
= 1430 17351
imp 17352 89
all 17353
imp 17354 89
imp 17355 89
imp 17349 17356
imp 17357 89
= 1102 592
imp 17359 89
all 17360
imp 17361 89
imp 17362 89
imp 589 17363
imp 17364 89
imp 17358 17365
imp 582 17366
all 17367
all 17368
= 761 714
imp 17370 89
all 17371
imp 17372 89
imp 17373 89
imp 712 17374
imp 17375 89
imp 17376 17311
imp 811 17377
imp 17369 17378
all 17379
all 17380
all 17381
* 168 1430
s 17383
= 7 17384
imp 17385 89
all 17386
imp 17387 89
* 1 17384
+ 17389 5
= 992 17390
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 17388 17395
imp 17396 89
imp 17397 599
imp 582 17398
all 17399
all 17400
imp 818 17334
imp 811 17402
imp 17401 17403
all 17404
all 17405
all 17406
all 17407
= 1422 796
imp 17409 89
all 17410
imp 17411 89
imp 17412 89
imp 793 17413
imp 17414 89
imp 17415 599
imp 582 17416
all 17417
all 17418
= 1430 592
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
imp 589 17424
imp 17425 89
imp 818 17426
imp 811 17427
imp 17419 17428
all 17429
all 17430
all 17431
all 17432
all 17433
spec 827 435 3190
spec 17434 127 17435
spec 17408 112 17436
spec 17382 17 17437
spec 17343 964 17438
spec 17319 5 17439
spec 17296 1 17440
mp 17286 17441 3190
mp 16014 17442 3190
mp 266 17443 3190
mp 16975 17285 17444
mp 17177 17231 17445
intro 17446
= 25 761
imp 17448 89
all 17449
imp 17450 89
imp 3589 89
imp 17452 13991
imp 121 17453
spec 210 5 3190
spec 17454 590 17455
= 736 6
imp 17457 89
all 17458
imp 17459 89
imp 17460 121
spec 338 5 3190
spec 17461 590 17462
mp 16014 17463 3190
mp 17451 17456 17464
mp 17162 17465 3190
mp 895 17447 17466
mp 285 3190 17467
intro 17468
* 6 17
s 17470
+ 17471 1
s 6
* 17473 127
s 17474
= 17472 17475
imp 17476 89
all 17477
imp 17478 89
* 1 17475
+ 17480 17470
= 435 17481
imp 17482 89
all 17483
imp 17484 89
imp 17485 89
imp 17479 17486
imp 17487 89
subst 5820 5 590 3190 5979
+ 1500 1
* 2276 127
s 17491
= 17490 17492
imp 17493 89
all 17494
imp 17495 89
* 1 17492
+ 17497 1499
= 435 17498
imp 17499 89
all 17500
imp 17501 89
imp 17502 89
imp 17496 17503
imp 17504 89
= 7 9698
imp 17506 89
all 17507
imp 17508 89
* 1 9698
+ 17510 5
= 127 17511
imp 17512 89
all 17513
imp 17514 89
imp 17515 89
imp 17509 17516
imp 17517 89
= 1384 9698
imp 17519 89
all 17520
imp 17521 89
+ 17510 590
= 127 17523
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 17522 17528
imp 17529 89
= 3031 9725
imp 17531 89
all 17532
imp 17533 89
* 1 9725
+ 17535 761
= 435 17536
imp 17537 89
all 17538
imp 17539 89
imp 17540 89
imp 17534 17541
imp 17542 89
= 7 9725
imp 17544 89
all 17545
imp 17546 89
+ 17535 5
= 435 17548
imp 17549 89
all 17550
imp 17551 89
imp 17552 89
imp 17547 17553
imp 17554 89
imp 17555 15494
imp 17543 17556
= 169 9752
imp 17558 89
all 17559
imp 17560 89
* 1 9752
+ 17562 17
= 583 17563
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
imp 17561 17568
imp 17569 89
= 7 9752
imp 17571 89
all 17572
imp 17573 89
+ 17562 5
= 583 17575
imp 17576 89
all 17577
imp 17578 89
imp 17579 89
imp 17574 17580
imp 17581 89
imp 17582 104
imp 17570 17583
all 17584
= 169 17237
imp 17586 89
all 17587
imp 17588 89
+ 17242 17
= 590 17590
imp 17591 89
all 17592
imp 17593 89
imp 17594 89
imp 17589 17595
imp 17596 89
imp 17250 104
imp 17597 17598
all 17599
all 17600
= 761 533
imp 17602 89
all 17603
imp 17604 89
imp 17605 89
imp 531 17606
imp 17607 89
= 761 688
imp 17609 89
all 17610
imp 17611 89
imp 17612 89
imp 687 17613
imp 17614 89
imp 17615 104
imp 17608 17616
all 17617
all 17618
all 17619
spec 701 112 3190
spec 17620 17 17621
spec 17601 590 17622
spec 17585 583 17623
spec 17557 1 17624
* 1110 435
s 17626
= 1384 17627
imp 17628 89
all 17629
imp 17630 89
* 1 17627
+ 17632 590
= 583 17633
imp 17634 89
all 17635
imp 17636 89
imp 17637 89
imp 17631 17638
imp 17639 89
= 3031 1110
imp 17641 89
all 17642
imp 17643 89
= 3206 1498
imp 17645 89
all 17646
imp 17647 89
* 1498 583
s 17649
= 7 17650
imp 17651 89
all 17652
imp 17653 89
* 1 17650
+ 17655 5
= 590 17656
imp 17657 89
all 17658
imp 17659 89
imp 17660 89
imp 17654 17661
imp 17662 89
imp 17663 17555
imp 17648 17664
spec 17220 590 3190
spec 17665 583 17666
spec 92 964 3190
mp 17644 17667 17668
mp 17640 17669 3190
mp 17530 17625 17670
= 169 496
imp 17672 89
all 17673
imp 17674 89
* 1 496
+ 17676 17
= 435 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 17675 17682
imp 17683 89
subst 17684 5 590 3190 3190
mp 17518 17671 17685
subst 17505 583 1 17686 3190
subst 17488 590 5 17489 17687
mp 285 3190 17688
intro 17689
mp 17162 17469 17690
intro 17691
dne 17692
intro 17693
intro 17694
gen 17695
gen 17696
mp 16017 3190 17697
mp 16950 17698 3190
intro 17699
mp 16953 17160 17700
intro 17701
mp 16956 17117 17702
intro 17703
mp 17115 17116 17704
intro 17705
intro 17706
mp 16979 3190 3190
intro 17708
intro 17709
mp 16981 3190 17710
intro 17711
dne 17712
mp 16979 17707 17713
intro 17714
mp 16950 3190 3190
intro 17716
intro 17717
mp 16981 3190 17718
intro 17719
dne 17720
mp 16950 17715 17721
intro 17722
mp 16982 17723 3190
mp 17081 3190 17724
intro 17725
gen 17726
mp 16984 3190 17727
intro 17728
dne 17729
mp 17054 3190 17730
intro 17731
gen 17732
mp 16987 17027 17733
intro 17734
dne 17735
intro 17736
mp 750 3190 3190
intro 17738
intro 17739
mp 833 3190 17740
intro 17741
dne 17742
mp 750 17737 17743
intro 17744
mp 831 3190 3190
intro 17746
intro 17747
mp 833 3190 17748
intro 17749
dne 17750
mp 831 17745 17751
intro 17752
mp 834 3190 3190
intro 17754
intro 17755
mp 836 3190 17756
intro 17757
dne 17758
mp 834 17753 17759
intro 17760
mp 836 3190 16616
intro 17762
dne 17763
mp 247 17761 17764
intro 17765
mp 837 17766 3190
mp 16962 3190 17767
intro 17768
gen 17769
mp 839 3190 17770
intro 17771
dne 17772
mp 16935 3190 17773
intro 17774
gen 17775
mp 842 3190 17776
intro 17777
dne 17778
intro 17779
gen 17780
gen 17781
mp 885 16908 17782
intro 17783
* 369 590
s 17785
= 7 17786
imp 17787 89
all 17788
imp 17789 89
* 1 17786
+ 17791 5
= 761 17792
imp 17793 89
all 17794
imp 17795 89
imp 17796 89
imp 17790 17797
imp 17798 89
imp 17799 89
all 17800
imp 803 89
all 17802
imp 17803 89
= 1102 259
imp 17805 89
all 17806
imp 17807 89
imp 17808 89
imp 257 17809
imp 17810 89
imp 17811 89
all 17812
imp 17813 89
all 17814
spec 406 583 3190
spec 17815 435 17816
spec 17804 5 17817
= 169 17786
imp 17819 89
all 17820
imp 17821 89
+ 17791 17
= 761 17823
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
imp 17822 17828
imp 17829 89
* 632 761
s 17831
= 7 17832
imp 17833 89
all 17834
imp 17835 89
* 1 17832
+ 17837 5
= 794 17838
imp 17839 89
all 17840
imp 17841 89
imp 17842 89
imp 17836 17843
imp 17844 89
* 632 583
s 17846
= 169 17847
imp 17848 89
all 17849
imp 17850 89
* 1 17847
+ 17852 17
= 590 17853
imp 17854 89
all 17855
imp 17856 89
imp 17857 89
imp 17851 17858
imp 17859 89
= 7 17847
imp 17861 89
all 17862
imp 17863 89
+ 17852 5
= 590 17865
imp 17866 89
all 17867
imp 17868 89
imp 17869 89
imp 17864 17870
imp 17871 89
imp 17872 104
imp 17860 17873
* 634 590
s 17875
= 169 17876
imp 17877 89
all 17878
imp 17879 89
* 1 17876
+ 17881 17
= 761 17882
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 17880 17887
imp 17888 89
= 7 17876
imp 17890 89
all 17891
imp 17892 89
+ 17881 5
= 761 17894
imp 17895 89
all 17896
imp 17897 89
imp 17898 89
imp 17893 17899
imp 17900 89
imp 17901 104
imp 17889 17902
all 17903
* 369 761
s 17905
= 169 17906
imp 17907 89
all 17908
imp 17909 89
* 1 17906
+ 17911 17
= 794 17912
imp 17913 89
all 17914
imp 17915 89
imp 17916 89
imp 17910 17917
imp 17918 89
= 7 17906
imp 17920 89
all 17921
imp 17922 89
+ 17911 5
= 794 17924
imp 17925 89
all 17926
imp 17927 89
imp 17928 89
imp 17923 17929
imp 17930 89
imp 17931 104
imp 17919 17932
all 17933
all 17934
= 1102 533
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
imp 531 17940
imp 17941 89
= 1102 688
imp 17943 89
all 17944
imp 17945 89
imp 17946 89
imp 687 17947
imp 17948 89
imp 17949 104
imp 17942 17950
all 17951
all 17952
all 17953
spec 701 435 3190
spec 17954 127 17955
spec 17935 17 17956
spec 17904 1 17957
spec 17874 5 17958
imp 17845 17872
imp 2115 17960
imp 754 17312
all 17962
spec 17963 17 3190
spec 17961 1 17964
mp 2266 17965 3190
mp 17799 17966 3190
mp 16340 17959 17967
mp 16504 17968 3190
subst 17845 1 5 17969 3190
mp 17830 3190 17970
intro 17971
gen 17972
mp 17801 17818 17973
intro 17974
dne 17975
intro 17976
intro 17977
intro 17978
gen 17979
gen 17980
gen 17981
gen 17982
gen 17983
gen 17984
gen 17985
mp 828 17784 17986
intro 17987
imp 434 354
imp 315 17989
all 17990
+ 3521 1
= 17992 5
imp 17993 89
all 17994
imp 17995 89
imp 17996 89
imp 17991 17997
imp 17998 89
imp 17999 89
imp 315 18000
imp 18001 89
imp 18002 89
all 18003
+ 1587 1
= 18005 5
imp 18006 89
all 18007
imp 18008 89
imp 18009 89
imp 357 18010
imp 18011 89
imp 18012 89
imp 315 18013
imp 18014 89
imp 18015 89
all 18016
imp 18017 89
spec 367 113 3190
spec 18018 5 18019
imp 803 266
imp 1306 18021
all 18022
all 18023
imp 18024 89
imp 1359 18025
imp 18026 89
imp 18027 89
all 18028
imp 18029 89
imp 18030 89
all 18031
imp 18032 89
imp 770 721
imp 754 18034
all 18035
all 18036
imp 18037 89
all 18038
imp 3836 354
imp 315 18040
all 18041
imp 803 721
imp 1306 18043
all 18044
all 18045
imp 18046 89
all 18047
imp 18048 89
imp 2601 18049
imp 18042 18050
imp 315 18051
imp 17311 721
imp 582 18053
all 18054
all 18055
imp 18056 89
all 18057
imp 18058 89
imp 1164 18059
imp 357 18060
imp 315 18061
all 18062
= 1000 592
imp 18064 89
all 18065
imp 18066 89
imp 18067 89
imp 589 18068
imp 18069 89
imp 18070 721
imp 582 18071
all 18072
all 18073
imp 18074 89
all 18075
imp 18076 89
imp 4305 18077
imp 357 18078
imp 315 18079
all 18080
all 18081
spec 734 127 3190
spec 18082 112 18083
spec 18063 17 18084
spec 18052 1 18085
mp 315 18086 3190
mp 17991 18087 3190
= 949 3521
imp 18089 89
all 18090
imp 18091 89
= 1391 1587
imp 18093 89
all 18094
imp 18095 89
imp 18009 2601
imp 18096 18097
= 1160 17
imp 18099 89
all 18100
imp 18101 89
imp 108 1164
imp 18102 18103
all 18104
spec 125 127 3190
spec 18105 3519 18106
spec 18098 1 18107
= 3519 3519
spec 18090 5 3190
refl 3519
law 18111
mp 18109 18110 18112
intro 18113
mp 18092 18108 18114
mp 17996 18115 3190
mp 953 18088 18116
imp 17311 266
imp 895 18118
all 18119
all 18120
imp 18121 89
imp 5734 18122
imp 18123 89
imp 18124 89
all 18125
imp 18126 89
imp 18127 89
all 18128
imp 18129 89
= 633 16866
imp 18131 89
all 18132
imp 18133 89
* 1 16866
+ 18135 127
= 5 18136
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
imp 18134 18141
imp 18142 89
= 127 16968
imp 18144 89
all 18145
imp 18146 89
imp 18147 89
imp 16966 18148
imp 18149 89
= 112 16968
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
imp 16966 18155
imp 18156 89
imp 18150 18157
imp 1306 18158
all 18159
all 18160
imp 18161 89
imp 18143 18162
imp 18163 89
imp 18164 89
all 18165
imp 3836 487
imp 315 18167
all 18168
= 8 583
imp 18170 89
all 18171
imp 18172 89
imp 18173 568
imp 315 18174
all 18175
* 844 127
s 18177
= 169 18178
imp 18179 89
all 18180
imp 18181 89
* 1 18178
+ 18183 17
= 5 18184
imp 18185 89
all 18186
imp 18187 89
imp 18188 89
imp 18182 18189
imp 18190 89
= 435 592
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
imp 589 18196
imp 18197 89
imp 18198 606
imp 895 18199
all 18200
all 18201
imp 18202 89
imp 18191 18203
imp 18204 89
imp 18205 89
all 18206
imp 18207 89
imp 350 18208
imp 18176 18209
imp 564 18210
imp 350 439
imp 315 18212
all 18213
= 5 16497
imp 18215 89
all 18216
imp 18217 89
imp 18218 89
imp 16496 18219
imp 18220 89
= 583 763
imp 18222 89
all 18223
imp 18224 89
imp 18225 89
imp 760 18226
imp 18227 89
= 112 763
imp 18229 89
all 18230
imp 18231 89
imp 18232 89
imp 760 18233
imp 18234 89
imp 18228 18235
imp 582 18236
all 18237
all 18238
imp 18239 89
imp 18221 18240
imp 18241 89
imp 18242 89
all 18243
imp 18244 89
imp 434 18245
imp 18214 18246
imp 430 18247
all 18248
spec 622 1 3190
spec 621 5 18250
spec 18249 112 18251
spec 18211 17 18252
mp 311 18253 3190
mp 18169 18254 3190
= 18005 17
imp 18256 89
all 18257
imp 18258 89
= 113 1587
imp 18260 89
all 18261
imp 18262 89
= 128 8799
imp 18264 89
all 18265
imp 18266 89
= 16810 5
imp 18268 89
all 18269
imp 18270 89
imp 18271 706
imp 18267 18272
imp 108 953
imp 6194 18274
all 18275
spec 125 17 3190
spec 18276 3521 18277
spec 18273 5 18278
= 3451 3521
spec 18261 435 3190
= 113 3126
spec 15 17 3190
spec 18282 435 18283
mp 18280 18281 18284
intro 18285
mp 18263 18279 18286
mp 18259 18287 3190
mp 117 18255 18288
= 2785 966
imp 18290 89
all 18291
imp 18292 89
+ 971 583
= 17 18294
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
imp 18293 18299
imp 18300 89
imp 17334 266
imp 959 18302
all 18303
all 18304
imp 18305 89
imp 18301 18306
imp 18307 89
imp 18308 89
all 18309
imp 18310 89
imp 18311 89
all 18312
imp 18313 89
spec 18312 1 3190
imp 803 18157
imp 1306 18316
all 18317
all 18318
imp 18319 89
imp 18143 18320
imp 18321 89
spec 18125 17 3190
mp 18143 3190 3190
= 435 17243
imp 18325 89
all 18326
imp 18327 89
imp 18328 89
imp 17241 18329
imp 18330 89
= 127 17243
imp 18332 89
all 18333
imp 18334 89
imp 18335 89
imp 17241 18336
imp 18337 89
imp 18331 18338
imp 4065 18339
= 435 763
imp 18341 89
all 18342
imp 18343 89
imp 18344 89
imp 760 18345
imp 18346 89
imp 18228 18347
imp 959 18348
all 18349
spec 18350 5 3190
spec 18340 1 18351
mp 1306 18352 3190
* 369 794
s 18354
= 7 18355
imp 18356 89
all 18357
imp 18358 89
* 1 18355
+ 18360 5
= 1102 18361
imp 18362 89
all 18363
imp 18364 89
imp 18365 89
imp 18359 18366
imp 18367 89
imp 18368 18331
imp 4065 18369
imp 17334 18228
imp 959 18371
all 18372
spec 18373 5 3190
spec 18370 1 18374
mp 1306 18375 3190
mp 803 18376 3190
mp 18150 18353 18377
intro 18378
intro 18379
gen 18380
gen 18381
mp 18319 18324 18382
intro 18383
mp 18322 18323 18384
intro 18385
mp 18127 18315 18386
intro 18387
intro 18388
mp 18161 3190 3190
intro 18390
intro 18391
mp 18163 3190 18392
intro 18393
dne 18394
mp 18161 18389 18395
intro 18396
intro 18324
intro 18398
mp 18163 3190 18399
intro 18400
dne 18401
mp 18143 18397 18402
intro 18403
mp 18164 18404 3190
mp 18314 3190 18405
intro 18406
gen 18407
mp 18166 18289 18408
intro 18409
dne 18410
mp 18130 3190 18411
intro 18412
gen 18413
mp 18039 18117 18414
intro 18415
dne 18416
intro 18417
mp 17996 3190 3190
intro 18419
intro 18420
mp 17998 3190 18421
intro 18422
dne 18423
mp 17996 18418 18424
intro 18425
mp 17991 3190 3190
intro 18427
intro 18428
mp 17998 3190 18429
intro 18430
dne 18431
mp 17991 18426 18432
intro 18433
mp 17999 3190 3190
intro 18435
intro 18436
mp 18001 3190 18437
intro 18438
dne 18439
mp 17999 18434 18440
intro 18441
mp 315 3190 3190
intro 18443
intro 18444
mp 18001 3190 18445
intro 18446
dne 18447
mp 315 18442 18448
intro 18449
mp 18002 18450 3190
mp 18033 3190 18451
intro 18452
gen 18453
mp 18004 18020 18454
intro 18455
dne 18456
gen 18457
gen 18458
gen 18459
gen 18460
mp 787 17988 18461
intro 18462
imp 770 18157
imp 7294 18464
all 18465
all 18466
imp 18467 89
all 18468
imp 18469 89
imp 350 18470
all 18471
spec 18471 5 3190
spec 92 5 3190
mp 14233 18473 18474
intro 18475
= 169 632
imp 18477 89
all 18478
imp 18479 89
imp 18480 18464
all 18481
all 18482
imp 18483 89
all 18484
imp 18485 89
imp 494 18486
imp 18471 18487
all 18488
imp 251 722
all 18490
all 18491
imp 18492 89
all 18493
imp 18494 89
imp 13693 18495
ind 18471
= 0 259
imp 18498 89
all 18499
imp 18500 89
imp 18501 89
imp 257 18502
imp 18503 89
imp 16975 18504
imp 251 18505
all 18506
all 18507
spec 18493 0 3190
imp 97 13991
imp 13726 18510
spec 13996 0 13997
spec 18511 5 18512
mp 251 18513 3190
spec 97 5 3190
mp 13693 18514 18515
mp 13986 13987 18516
intro 18517
dne 18518
intro 18519
intro 18520
gen 18521
gen 18522
mp 18508 18509 18523
intro 18524
intro 18525
mp 18496 18497 18526
mp 350 3190 3190
= 169 634
imp 18529 89
all 18530
imp 18531 89
imp 803 606
imp 18532 18533
all 18534
all 18535
imp 18536 89
all 18537
imp 18538 89
imp 17250 89
all 18540
imp 770 89
all 18542
imp 18543 89
= 794 259
imp 18545 89
all 18546
imp 18547 89
imp 18548 89
imp 257 18549
imp 18550 89
imp 18551 89
all 18552
imp 18553 89
all 18554
spec 406 435 3190
spec 18555 127 18556
spec 18544 5 18557
imp 17311 18235
imp 848 18559
all 18560
all 18561
imp 18562 89
all 18563
imp 18564 89
* 632 435
s 18566
= 169 18567
imp 18568 89
all 18569
imp 18570 89
* 1 18567
+ 18572 17
= 5 18573
imp 18574 89
all 18575
imp 18576 89
imp 18577 89
imp 18571 18578
imp 18579 89
imp 18347 18235
imp 754 18581
all 18582
all 18583
imp 18584 89
imp 18580 18585
imp 18586 89
imp 18587 89
all 18588
= 302 435
imp 18590 89
all 18591
imp 18592 89
= 59 583
imp 18594 89
all 18595
imp 18596 89
imp 3836 18597
imp 315 18598
all 18599
* 634 583
s 18601
= 169 18602
imp 18603 89
all 18604
imp 18605 89
* 1 18602
+ 18607 17
= 5 18608
imp 18609 89
all 18610
imp 18611 89
imp 18612 89
imp 18606 18613
imp 18614 89
= 583 796
imp 18616 89
all 18617
imp 18618 89
imp 18619 89
imp 793 18620
imp 18621 89
= 112 796
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
imp 793 18627
imp 18628 89
imp 18622 18629
imp 1306 18630
all 18631
all 18632
imp 18633 89
imp 18615 18634
imp 18635 89
imp 18636 89
all 18637
imp 18638 89
imp 3836 18639
imp 18600 18640
imp 18593 18641
= 302 583
imp 18643 89
all 18644
imp 18645 89
= 59 590
imp 18647 89
all 18648
imp 18649 89
imp 350 18650
imp 315 18651
all 18652
= 5 17823
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
imp 17822 18658
imp 18659 89
= 590 17304
imp 18661 89
all 18662
imp 18663 89
imp 18664 89
imp 17302 18665
imp 18666 89
= 112 17304
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 17302 18672
imp 18673 89
imp 18667 18674
imp 582 18675
all 18676
all 18677
imp 18678 89
imp 18660 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18173 18684
imp 18653 18685
imp 18646 18686
all 18687
= 761 592
imp 18689 89
all 18690
imp 18691 89
imp 18692 89
imp 589 18693
imp 18694 89
imp 18695 606
imp 582 18696
all 18697
all 18698
imp 18699 89
imp 578 18700
imp 18701 89
imp 18702 89
all 18703
imp 18704 89
imp 350 18705
imp 571 18706
imp 564 18707
all 18708
all 18709
spec 622 5 3190
spec 18710 112 18711
spec 18688 17 18712
spec 18642 1 18713
mp 430 18714 3190
= 8 590
imp 18716 89
all 18717
imp 18718 89
imp 18719 18597
imp 315 18720
spec 18721 1 3190
mp 315 18722 3190
imp 953 108
imp 5667 18724
spec 125 1 3190
spec 124 112 18726
spec 18725 435 18727
mp 434 18728 3190
mp 8123 18729 3190
mp 18173 18723 18730
intro 18731
intro 18732
gen 18733
mp 442 18715 18734
= 1160 127
imp 18736 89
all 18737
imp 18738 89
imp 4305 108
imp 17451 18740
spec 124 583 18726
spec 18741 112 18742
* 632 590
s 18744
= 7 18745
imp 18746 89
all 18747
imp 18748 89
* 1 18745
+ 18750 5
= 761 18751
imp 18752 89
all 18753
imp 18754 89
imp 18755 89
imp 18749 18756
imp 18757 89
= 8 761
imp 18759 89
all 18760
imp 18761 89
imp 18758 18762
= 8 794
imp 18764 89
all 18765
imp 18766 89
imp 803 18767
all 18768
= 8 1102
imp 18770 89
all 18771
imp 18772 89
imp 17811 18773
all 18774
all 18775
spec 627 583 3190
spec 18776 435 18777
spec 18769 17 18778
spec 18763 1 18779
mp 17250 18780 3190
mp 18719 18743 18781
mp 18739 18782 3190
mp 434 18735 18783
imp 17334 18629
imp 15853 18785
all 18786
all 18787
imp 18788 89
all 18789
imp 18790 89
spec 18789 1 3190
= 5 435
imp 18793 89
= 583 17924
imp 18795 89
all 18796
imp 18797 89
imp 18798 89
imp 17923 18799
imp 18800 89
= 127 17924
imp 18802 89
all 18803
imp 18804 89
imp 18805 89
imp 17923 18806
imp 18807 89
imp 18801 18808
imp 4157 18809
= 435 17304
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
imp 17302 18815
imp 18816 89
imp 18667 18817
imp 895 18818
all 18819
spec 18820 5 3190
spec 18810 1 18821
mp 754 18822 3190
* 369 1102
s 18824
= 7 18825
imp 18826 89
all 18827
imp 18828 89
* 1 18825
+ 18830 5
= 1000 18831
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
imp 18829 18836
imp 18837 89
imp 18838 18801
imp 4157 18839
imp 17358 18667
imp 895 18841
all 18842
spec 18843 5 3190
spec 18840 1 18844
mp 754 18845 3190
mp 17311 18846 3190
mp 18347 18823 18847
intro 18848
spec 17454 435 17455
spec 17461 435 17462
mp 848 18851 3190
mp 7922 18850 18852
mp 18794 18853 3190
mp 754 18849 18854
mp 18235 3190 18855
intro 18856
* 6 761
s 18858
= 169 18859
imp 18860 89
all 18861
imp 18862 89
* 1 18859
+ 18864 17
= 127 18865
imp 18866 89
all 18867
imp 18868 89
imp 18869 89
imp 18863 18870
imp 18871 89
subst 5820 5 435 3190 5979
* 844 794
s 18874
= 7 18875
imp 18876 89
all 18877
imp 18878 89
* 1 18875
+ 18880 5
= 1102 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 18879 18886
imp 18887 89
* 964 761
s 18889
= 7 18890
imp 18891 89
all 18892
imp 18893 89
* 1 18890
+ 18895 5
= 127 18896
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
imp 18894 18901
imp 18902 89
= 633 18875
imp 18904 89
all 18905
imp 18906 89
+ 18880 127
= 1102 18908
imp 18909 89
all 18910
imp 18911 89
imp 18912 89
imp 18907 18913
imp 18914 89
* 964 1102
s 18916
= 963 18917
imp 18918 89
all 18919
imp 18920 89
* 1 18917
+ 18922 435
= 1000 18923
imp 18924 89
all 18925
imp 18926 89
imp 18927 89
imp 18921 18928
imp 18929 89
= 7 18917
imp 18931 89
all 18932
imp 18933 89
+ 18922 5
= 1000 18935
imp 18936 89
all 18937
imp 18938 89
imp 18939 89
imp 18934 18940
imp 18941 89
imp 18942 5309
imp 18930 18943
* 1110 1000
s 18945
= 169 18946
imp 18947 89
all 18948
imp 18949 89
* 1 18946
+ 18951 17
= 1430 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
imp 18950 18957
imp 18958 89
= 7 18946
imp 18960 89
all 18961
imp 18962 89
+ 18951 5
= 1430 18964
imp 18965 89
all 18966
imp 18967 89
imp 18968 89
imp 18963 18969
imp 18970 89
imp 18971 104
imp 18959 18972
all 18973
* 369 1430
s 18975
= 169 18976
imp 18977 89
all 18978
imp 18979 89
* 1 18976
+ 18981 17
= 992 18982
imp 18983 89
all 18984
imp 18985 89
imp 18986 89
imp 18980 18987
imp 18988 89
= 7 18976
imp 18990 89
all 18991
imp 18992 89
+ 18981 5
= 992 18994
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
imp 18993 18999
imp 19000 89
imp 19001 104
imp 18989 19002
all 19003
all 19004
= 1422 533
imp 19006 89
all 19007
imp 19008 89
imp 19009 89
imp 531 19010
imp 19011 89
= 1422 688
imp 19013 89
all 19014
imp 19015 89
imp 19016 89
imp 687 19017
imp 19018 89
imp 19019 104
imp 19012 19020
all 19021
all 19022
all 19023
spec 701 794 3190
spec 19024 761 19025
spec 19005 435 19026
spec 18974 112 19027
spec 18944 1 19028
mp 18915 19029 3190
mp 18888 19030 3190
subst 18903 112 1 19031 3190
intro 19032
* 6 1102
s 19034
= 169 19035
imp 19036 89
all 19037
imp 19038 89
* 1 19035
+ 19040 17
= 1000 19041
imp 19042 89
all 19043
imp 19044 89
imp 19045 89
imp 19039 19046
imp 19047 89
subst 3469 435 5 18873 3471
subst 19048 5 435 19049 3190
mp 18888 19033 19050
subst 18872 435 5 18873 19051
mp 18235 3190 19052
intro 19053
mp 18794 18857 19054
intro 19055
dne 19056
intro 19057
intro 19058
gen 19059
gen 19060
mp 18562 18792 19061
intro 19062
intro 19063
mp 18584 3190 3190
intro 19065
intro 19066
mp 18586 3190 19067
intro 19068
dne 19069
mp 18584 19064 19070
intro 19071
mp 18580 3190 3190
intro 19073
intro 19074
mp 18586 3190 19075
intro 19076
dne 19077
mp 18580 19072 19078
intro 19079
mp 18587 19080 3190
mp 18791 3190 19081
intro 19082
gen 19083
mp 18589 18784 19084
intro 19085
dne 19086
mp 18565 3190 19087
intro 19088
gen 19089
mp 18541 18558 19090
intro 19091
dne 19092
mp 18539 3190 19093
intro 19094
gen 19095
mp 18469 18528 19096
intro 19097
dne 19098
intro 19099
= 25 168
imp 19101 89
all 19102
imp 19103 89
imp 186 108
imp 19104 19105
spec 124 193 18726
spec 19106 17 19107
spec 102 1 3190
mp 102 19108 19109
mp 494 19110 3190
mp 350 19100 19111
intro 19112
intro 19113
gen 19114
mp 18489 18527 19115
mp 18472 18476 19116
intro 19117
intro 19118
intro 19119
gen 19120
gen 19121
gen 19122
gen 19123
mp 735 18463 19124
intro 19125
+ 541 5
= 19127 435
imp 19128 89
all 19129
imp 19130 89
imp 19131 89
imp 687 19132
imp 19133 89
+ 541 17
= 19135 435
imp 19136 89
all 19137
imp 19138 89
imp 19139 89
imp 531 19140
imp 19141 89
= 736 18567
imp 19143 89
all 19144
imp 19145 89
* 18567 1
+ 19147 112
= 19148 583
imp 19149 89
all 19150
imp 19151 89
imp 19152 89
imp 19146 19153
imp 19154 89
= 7 18567
imp 19156 89
all 19157
imp 19158 89
+ 19147 5
= 19160 583
imp 19161 89
all 19162
imp 19163 89
imp 19164 89
imp 19159 19165
imp 19166 89
imp 19167 3589
imp 19155 19168
* 18602 1
+ 19170 17
= 19171 590
imp 19172 89
all 19173
imp 19174 89
imp 19175 89
imp 18606 19176
imp 19177 89
= 7 18602
imp 19179 89
all 19180
imp 19181 89
+ 19170 5
= 19183 590
imp 19184 89
all 19185
imp 19186 89
imp 19187 89
imp 19182 19188
imp 19189 89
imp 19190 104
imp 19178 19191
all 19192
= 658 761
imp 19194 89
all 19195
imp 19196 89
imp 19197 89
imp 657 19198
imp 19199 89
= 375 761
imp 19201 89
all 19202
imp 19203 89
imp 19204 89
imp 373 19205
imp 19206 89
imp 19207 104
imp 19200 19208
all 19209
all 19210
spec 677 127 3190
spec 19211 252 19212
spec 19193 5 19213
spec 19169 1 19214
+ 18572 5
= 583 19216
imp 19217 89
all 19218
imp 19219 89
imp 19220 89
imp 19159 19221
imp 19222 89
imp 19223 19167
* 585 1
+ 19225 5
= 19226 590
imp 19227 89
all 19228
imp 19229 89
imp 19230 89
imp 589 19231
imp 19232 89
imp 599 19233
all 19234
= 761 259
imp 19236 89
all 19237
imp 19238 89
imp 19239 89
imp 257 19240
imp 19241 89
= 389 761
imp 19243 89
all 19244
imp 19245 89
imp 19246 89
imp 257 19247
imp 19248 89
imp 19242 19249
all 19250
all 19251
spec 682 127 3190
spec 19252 112 19253
spec 19235 17 19254
spec 19224 5 19255
mp 540 19256 3190
mp 19142 19215 19257
spec 19224 1 19255
mp 695 19259 3190
mp 19134 19258 19260
intro 19261
intro 19262
gen 19263
gen 19264
gen 19265
gen 19266
gen 19267
mp 702 19126 19268
intro 19269
mp 257 3190 3190
intro 19271
intro 19272
mp 265 3190 19273
intro 19274
dne 19275
mp 257 3190 19276
mp 263 3190 3190
intro 19278
intro 19279
mp 265 3190 19280
intro 19281
dne 19282
spec 19137 1 3190
* 499 5
+ 19285 17
= 19286 1
subst 4150 127 259 3190 4152
= 19286 42
= 541 532
spec 66 253 3190
spec 19290 1 19291
refl 389
law 19293
subst 19289 388 258 19292 19294
subst 19287 259 127 19288 19295
mp 390 19284 19296
intro 19297
mp 19139 3190 19298
intro 19299
gen 19300
mp 262 19283 19301
intro 19302
dne 19303
mp 393 19277 19304
intro 19305
intro 19306
gen 19307
gen 19308
gen 19309
gen 19310
mp 683 19270 19311
intro 19312
imp 644 89
all 19314
+ 639 17
= 640 19316
= 5236 3126
imp 19318 3125
spec 15714 17 15715
spec 19319 639 19320
+ 10836 127
= 19322 1
+ 9692 112
+ 10836 112
= 19324 19325
imp 350 3589
imp 121 19327
spec 214 5 3190
spec 19328 1 19329
= 736 634
imp 19331 89
all 19332
imp 19333 89
+ 1310 112
= 19335 583
+ 9692 127
= 19337 583
imp 19338 204
imp 19336 19339
imp 8181 19340
+ 899 127
= 19342 590
+ 11548 435
= 19344 590
imp 19345 204
imp 19343 19346
imp 8303 19347
all 19348
= 2785 1110
imp 19350 89
all 19351
imp 19352 89
+ 965 435
= 19354 761
+ 11095 17
= 19356 761
imp 19357 204
imp 19355 19358
imp 19353 19359
all 19360
all 19361
+ 1111 112
= 19363 794
* 1110 1
+ 19365 17
= 19366 794
imp 19367 204
imp 19364 19368
imp 9138 19369
all 19370
all 19371
all 19372
= 640 1102
= 643 1102
imp 19375 204
imp 19374 19376
imp 638 19377
all 19378
all 19379
all 19380
all 19381
spec 652 435 3190
spec 19382 127 19383
spec 19373 17 19384
spec 19362 112 19385
spec 19349 1 19386
spec 19341 5 19387
mp 19334 19388 3190
mp 644 19389 3190
mp 641 19390 3190
mp 108 19330 19391
= 19322 583
= 19324 583
imp 19394 350
imp 19393 19395
imp 8797 19396
+ 899 435
= 19398 590
+ 11548 127
= 19400 590
imp 19401 204
imp 19399 19402
imp 8923 19403
all 19404
+ 965 583
= 19406 761
imp 19407 19358
imp 9044 19408
all 19409
all 19410
spec 19373 112 19384
spec 19411 17 19412
spec 19405 5 19413
spec 19397 1 19414
mp 638 19415 3190
mp 641 19416 3190
mp 644 19417 3190
mp 204 19392 19418
subst 5820 5 1 19419 5979
subst 6907 1 5 19420 7019
refl 19316
law 19422
subst 19326 5 1 19421 19423
= 1 19335
refl 643
law 19426
subst 19425 643 435 3190 19427
subst 15580 643 19316 19424 19428
subst 19323 435 19316 19429 3190
mp 19317 19321 19430
mp 2993 3190 19431
intro 19432
gen 19433
mp 19315 3190 19434
intro 19435
dne 19436
mp 37 3190 19437
intro 19438
gen 19439
mp 661 3190 19440
intro 19441
dne 19442
intro 19443
mp 669 3190 3190
intro 19445
intro 19446
mp 671 3190 19447
intro 19448
dne 19449
mp 669 19444 19450
intro 19451
mp 373 3190 3190
intro 19453
intro 19454
mp 671 3190 19455
intro 19456
dne 19457
mp 373 19452 19458
intro 19459
mp 672 19460 3190
intro 19461
mp 662 3190 3190
intro 19463
intro 19464
mp 664 3190 19465
intro 19466
dne 19467
mp 662 19462 19468
intro 19469
mp 657 3190 3190
intro 19471
intro 19472
mp 664 3190 19473
intro 19474
dne 19475
mp 657 19470 19476
intro 19477
mp 665 19478 3190
intro 19479
intro 19480
gen 19481
gen 19482
gen 19483
gen 19484
mp 678 19313 19485
intro 19486
s 19322
+ 19488 1
= 19489 19322
imp 19490 89
all 19491
imp 19492 89
spec 181 640 3190
+ 19335 1
= 19495 19322
imp 19496 89
all 19497
imp 19498 89
= 19489 19335
imp 19500 89
all 19501
imp 19502 89
+ 10839 435
s 19504
+ 19505 1
+ 10835 127
= 19506 19507
imp 19508 89
all 19509
imp 19510 89
+ 19507 1
= 19512 5
imp 19513 89
all 19514
imp 19515 89
= 19506 5
imp 19517 89
all 19518
imp 19519 89
imp 19516 19520
imp 19511 19521
* 964 127
+ 19523 583
s 19524
+ 19525 1
= 19526 17
imp 19527 89
all 19528
imp 19529 89
= 19526 5
imp 19531 89
all 19532
imp 19533 89
imp 108 19534
imp 19530 19535
all 19536
s 640
spec 125 19538 3190
spec 19537 643 19539
spec 19522 640 19540
+ 10836 634
+ 19542 1
= 19543 19335
imp 19544 89
all 19545
imp 19546 89
= 19489 19542
imp 19548 89
all 19549
imp 19550 89
+ 10839 844
= 19506 19552
imp 19553 89
all 19554
imp 19555 89
+ 19552 1
= 19557 5
imp 19558 89
all 19559
imp 19560 89
imp 19561 19520
imp 19556 19562
+ 639 632
spec 19537 19564 19539
spec 19563 643 19565
+ 10836 632
+ 19567 1
= 19568 19542
imp 19569 89
all 19570
imp 19571 89
= 19489 19567
imp 19573 89
all 19574
imp 19575 89
+ 10839 634
= 19506 19577
imp 19578 89
all 19579
imp 19580 89
+ 19577 1
= 19582 5
imp 19583 89
all 19584
imp 19585 89
imp 19586 19520
imp 19581 19587
+ 639 369
spec 19537 19589 19539
spec 19588 19564 19590
= 19538 19589
= 19488 1
imp 19593 19520
spec 110 19538 3190
spec 19594 19589 19595
= 1 19567
addS 639 112
law 19598
refl 19589
law 19600
subst 19597 19589 19538 19599 19601
mp 19592 19596 19602
mp 19576 19591 19603
+ 10836 1
= 19605 10836
imp 19606 89
all 19607
imp 19608 89
+ 10839 1
= 19610 10839
imp 19611 89
all 19612
imp 19613 89
+ 10839 5
= 19582 19615
imp 19616 89
all 19617
imp 19618 89
imp 3831 19619
imp 19614 19620
+ 19523 1
= 19622 19523
imp 19623 89
all 19624
imp 19625 89
+ 19523 17
+ 19627 1
+ 19523 5
= 19628 19629
imp 19630 89
all 19631
imp 19632 89
imp 108 19633
imp 19626 19634
all 19635
+ 17626 1
= 19637 112
imp 19638 89
all 19639
imp 19640 89
+ 17626 17
+ 19642 1
= 19643 135
imp 19644 89
all 19645
imp 19646 89
imp 108 19647
imp 19641 19648
all 19649
all 19650
spec 144 639 3190
spec 19651 639 19652
spec 19636 369 19653
spec 19621 632 19654
spec 92 639 3190
mp 19609 19655 19656
mp 638 19657 3190
mp 19572 19604 19658
mp 19551 19566 19659
+ 1310 1
= 19661 19335
imp 19662 89
all 19663
imp 19664 89
= 19543 1310
imp 19666 89
all 19667
imp 19668 89
= 19557 10835
imp 19670 89
all 19671
imp 19672 89
+ 10835 1
= 19674 5
imp 19675 89
all 19676
imp 19677 89
imp 19678 19561
imp 19673 19679
+ 19523 964
+ 19681 1
= 19682 17
imp 19683 89
all 19684
imp 19685 89
= 19682 5
imp 19687 89
all 19688
imp 19689 89
imp 108 19690
imp 19686 19691
all 19692
spec 125 19564 3190
spec 19693 642 19694
spec 19680 643 19695
* 634 168
+ 19697 1
= 19698 1310
imp 19699 89
all 19700
imp 19701 89
= 19543 19697
imp 19703 89
all 19704
imp 19705 89
* 844 369
= 19557 19707
imp 19708 89
all 19709
imp 19710 89
+ 19707 1
= 19712 5
imp 19713 89
all 19714
imp 19715 89
imp 19716 19561
imp 19711 19717
* 632 6
spec 19693 19719 19694
spec 19718 642 19720
= 19564 19719
= 19542 1
imp 19723 19561
spec 110 19564 3190
spec 19724 19719 19725
= 1 19697
mulS 632 5
law 19728
refl 19719
law 19730
subst 19727 19719 19564 19729 19731
mp 19722 19726 19732
mp 19706 19721 19733
= 19712 899
imp 19735 89
all 19736
imp 19737 89
imp 13991 19738
imp 16541 19739
= 1384 964
imp 19741 89
all 19742
imp 19743 89
+ 9695 1
= 19745 965
imp 19746 89
all 19747
imp 19748 89
imp 108 19749
imp 19744 19750
all 19751
* 1110 17
+ 19753 1
= 19754 148
imp 19755 89
all 19756
imp 19757 89
imp 108 19758
imp 8370 19759
all 19760
all 19761
spec 157 632 3190
spec 19762 632 19763
spec 19752 6 19764
spec 19740 1 19765
mp 16537 19766 16575
mp 186 19767 3190
mp 19702 19734 19768
mp 19669 19696 19769
= 643 643
spec 19663 17 3190
mp 19771 19772 19427
intro 19773
mp 19665 19770 19774
mp 19547 19660 19775
mp 19503 19541 19776
= 643 640
= 19335 1
imp 19779 19516
spec 110 643 3190
spec 19780 640 19781
= 1 19322
refl 640
law 19784
subst 19783 640 435 3190 19785
subst 19779 435 640 19786 3190
mp 19778 19782 19787
mp 19499 19777 19788
mp 19493 19494 19789
intro 19790
mp 186 19791 15953
intro 19792
dne 19793
intro 19794
intro 19795
intro 19796
gen 19797
gen 19798
gen 19799
gen 19800
gen 19801
gen 19802
mp 653 19487 19803
intro 19804
imp 6907 89
spec 210 1 3190
spec 209 5 19807
mp 204 19808 14016
imp 3589 121
spec 110 5 3190
spec 19810 1 19811
subst 6907 1 5 3190 7019
mp 104 19812 19813
mp 108 3190 19814
intro 19815
mp 19806 19809 19816
intro 19817
gen 19818
gen 19819
mp 631 19805 19820
intro 19821
+ 5 258
= 19823 127
spec 5665 258 3190
* 5 499
+ 17 19826
= 19827 1
= 25 42
spec 15 5 3190
spec 19829 258 19830
subst 19828 259 127 19288 19831
mp 19824 19825 19832
intro 19833
mp 5667 3190 19834
intro 19835
gen 19836
mp 262 19283 19837
intro 19838
dne 19839
intro 19840
gen 19841
gen 19842
gen 19843
gen 19844
mp 628 19822 19845
intro 19846
* 6 435
s 19848
* 19849 1
* 18567 17
s 19851
= 19850 19852
imp 19853 89
all 19854
imp 19855 89
imp 2481 19856
all 19857
imp 19858 89
all 19859
imp 204 439
imp 315 19861
all 19862
* 6 583
s 19864
* 19865 1
* 17237 17
s 19867
= 19866 19868
imp 19869 89
all 19870
imp 19871 89
imp 494 19872
all 19873
imp 19874 89
all 19875
imp 19876 89
imp 19863 19877
imp 430 19878
spec 513 17 3190
spec 19879 5 19880
mp 564 19881 3190
mp 571 19882 3190
+ 18572 112
= 5 19884
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
imp 19146 19889
imp 19890 89
imp 770 18235
imp 754 19892
all 19893
all 19894
imp 19895 89
imp 19891 19896
imp 19897 89
imp 19898 89
all 19899
imp 19900 89
s 19285
* 498 435
+ 19903 17
* 19902 19904
+ 435 19905
= 19906 533
imp 19907 89
all 19908
imp 19909 89
imp 19910 89
imp 531 19911
imp 19912 89
* 18602 112
s 19914
* 18601 590
+ 19916 127
* 19915 19917
+ 590 19918
= 19919 592
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
imp 589 19924
imp 19925 89
imp 599 19926
imp 582 19927
all 19928
all 19929
imp 19930 89
imp 19913 19931
imp 19932 89
s 388
* 252 127
+ 19935 5
* 19934 19936
+ 127 19937
spec 19899 19938 3190
= 25 498
imp 19940 89
all 19941
imp 19942 89
imp 121 17460
spec 175 5 3190
spec 19944 252 19945
= 128 498
imp 19947 89
all 19948
imp 19949 89
imp 953 121
imp 8096 19951
imp 108 706
imp 7299 19953
all 19954
spec 125 5 3190
spec 19955 112 19956
spec 19952 252 19957
mp 7825 19958 3190
+ 17138 1
= 19960 498
imp 19961 89
all 19962
imp 19963 89
= 128 17138
imp 19965 89
all 19966
imp 19967 89
* 51 435
= 949 19969
imp 19970 89
all 19971
imp 19972 89
+ 19969 1
= 19974 5
imp 19975 89
all 19976
imp 19977 89
imp 19978 953
imp 19973 19979
= 1391 17
imp 19981 89
all 19982
imp 19983 89
imp 108 2601
imp 19984 19985
all 19986
spec 125 112 3190
spec 19987 10866 19988
spec 19980 252 19989
= 112 10866
imp 5309 953
spec 110 112 3190
spec 19992 10866 19993
= 1 17138
spec 56 112 3190
refl 10866
law 19997
subst 19995 10866 112 19996 19998
mp 19991 19994 19999
mp 19968 19990 20000
= 19974 639
imp 20002 89
all 20003
imp 20004 89
imp 953 20005
imp 15903 20006
= 302 634
imp 20008 89
all 20009
imp 20010 89
+ 10863 1
= 20012 1310
imp 20013 89
all 20014
imp 20015 89
imp 108 20016
imp 20011 20017
all 20018
= 20012 148
imp 20020 89
all 20021
imp 20022 89
imp 108 20023
imp 564 20024
all 20025
all 20026
spec 157 51 3190
spec 20027 168 20028
spec 20019 112 20029
spec 20007 112 20030
mp 15899 20031 15912
spec 92 112 3190
mp 9306 20032 20033
mp 19964 20001 20034
mp 19950 19959 20035
mp 19943 19946 20036
mp 531 3190 20037
* 1 19936
+ 20039 127
* 20040 253
+ 20041 5
= 19938 20042
spec 19908 20040 3190
s 541
* 20045 19904
+ 435 20046
* 1 19904
+ 20048 435
* 20049 499
+ 20050 17
= 20047 20051
s 19147
* 18566 583
+ 20054 5
* 20053 20055
+ 583 20056
* 1 20055
+ 20058 583
* 20059 18567
+ 20060 5
= 20057 20061
all 20062
s 19170
* 18601 17
+ 20065 5
* 20064 20066
+ 17 20067
* 1 20066
+ 20069 17
* 20070 18602
+ 20071 5
= 20068 20072
all 20073
all 20074
spec 526 252 3190
spec 20075 127 20076
spec 20063 5 20077
spec 20052 1 20078
mp 20043 20044 20079
intro 20080
mp 19910 20038 20081
intro 20082
mp 19913 3190 20083
= 19225 19918
imp 20085 89
all 20086
imp 20087 89
* 17786 1
= 20089 5
imp 20090 89
all 20091
imp 20092 89
+ 761 5
= 20094 17823
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 17822 20099
imp 20100 89
imp 20093 20101
imp 17830 20102
+ 20054 112
* 19852 20104
= 169 17832
imp 20106 89
all 20107
imp 20108 89
+ 17837 17
= 794 20110
imp 20111 89
all 20112
imp 20113 89
imp 20114 89
imp 20109 20115
imp 20116 89
* 17832 1
= 20118 5
imp 20119 89
all 20120
imp 20121 89
+ 794 5
= 20123 20110
imp 20124 89
all 20125
imp 20126 89
imp 20127 89
imp 20109 20128
imp 20129 89
imp 20122 20130
imp 20117 20131
all 20132
= 169 18355
imp 20134 89
all 20135
imp 20136 89
+ 18360 17
= 1102 20138
imp 20139 89
all 20140
imp 20141 89
imp 20142 89
imp 20137 20143
imp 20144 89
* 18355 1
= 20146 5
imp 20147 89
all 20148
imp 20149 89
+ 1102 5
= 20151 20138
imp 20152 89
all 20153
imp 20154 89
imp 20155 89
imp 20137 20156
imp 20157 89
imp 20150 20158
imp 20145 20159
all 20160
all 20161
= 1000 533
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
imp 531 20167
imp 20168 89
+ 1000 5
= 20170 533
imp 20171 89
all 20172
imp 20173 89
imp 20174 89
imp 531 20175
imp 20176 89
imp 545 20177
imp 20169 20178
all 20179
all 20180
all 20181
spec 559 583 3190
spec 20182 435 20183
spec 20162 5 20184
spec 20133 1 20185
spec 20103 20105 20186
mp 599 20187 3190
= 19225 19915
imp 20189 89
all 20190
imp 20191 89
* 844 590
s 20193
* 20194 127
s 20195
= 20089 20196
imp 20197 89
all 20198
imp 20199 89
* 20196 5
= 20089 20201
imp 20202 89
all 20203
imp 20204 89
imp 20200 20205
= 20118 17
imp 20207 89
all 20208
imp 20209 89
= 20118 69
imp 20211 89
all 20212
imp 20213 89
imp 20210 20214
all 20215
spec 335 19849 3190
spec 20216 19852 20217
spec 20206 20104 20218
* 6 590
s 20220
* 20221 1
= 20222 20196
imp 20223 89
all 20224
imp 20225 89
imp 2596 20226
spec 20227 5 3190
mp 582 20228 3190
mp 20192 20219 20229
mp 20088 20188 20230
intro 20231
intro 20232
gen 20233
gen 20234
mp 19930 20084 20235
intro 20236
mp 19933 19939 20237
intro 20238
mp 19901 3190 20239
intro 20240
gen 20241
mp 19860 19883 20242
intro 20243
dne 20244
intro 20245
intro 20246
intro 20247
gen 20248
gen 20249
gen 20250
gen 20251
mp 623 19847 20252
intro 20253
mp 531 3190 3190
intro 20255
intro 20256
mp 539 3190 20257
intro 20258
dne 20259
mp 531 3190 20260
mp 537 3190 3190
intro 20262
intro 20263
mp 539 3190 20264
intro 20265
dne 20266
+ 583 17
= 20268 19884
imp 20269 89
all 20270
imp 20271 89
= 19147 17
imp 20273 89
all 20274
+ 18607 127
= 1750 20276
imp 20277 89
all 20278
imp 20279 89
* 8 18567
+ 20281 112
= 20268 20282
spec 20278 8 3190
* 18 18602
+ 20285 127
= 3126 20286
* 5 18567
+ 20288 112
subst 4104 583 20289 3190 4106
* 17 18602
+ 20291 127
+ 20292 1
= 20293 20286
* 18602 5
= 1 20295
refl 19147
law 20297
subst 20296 19147 17 3190 20298
subst 3458 17 19147 20299 3460
+ 20292 20295
= 20301 1
* 1 11817
+ 12335 112
+ 11818 20304
+ 5 20305
+ 12368 20306
+ 20303 20307
+ 1 20308
= 1 20286
= 20286 1
+ 11818 12335
+ 5 20312
+ 12368 20313
+ 20303 20314
+ 1 20315
+ 20316 112
+ 11839 10851
+ 17 20318
+ 12370 20319
+ 13101 20320
+ 5 20321
+ 20322 127
= 20323 1
+ 20315 112
+ 1 20325
+ 20321 127
+ 5 20327
= 20328 8
= 20327 1
+ 20314 112
+ 20303 20331
+ 20320 127
+ 13101 20333
+ 13101 1
= 20334 20335
= 20333 1
+ 20313 112
+ 12368 20338
+ 20319 127
+ 12370 20340
+ 12370 1
= 20341 20342
= 20340 1
+ 20312 112
+ 5 20345
+ 20318 127
+ 17 20347
= 20348 25
+ 20318 1
+ 10851 1
+ 11839 20351
= 20350 20352
+ 11976 5
+ 20354 1
+ 11976 8
= 20355 20356
all 20357
spec 23 11818 3190
spec 20358 12335 20359
spec 20353 112 20360
refl 20346
law 20362
subst 20349 20345 20305 20361 20363
+ 20319 1
+ 17 20350
= 20365 20366
spec 3507 20312 3508
spec 20367 112 20368
subst 20344 20346 20306 20364 20369
refl 20339
law 20371
subst 20343 20338 20306 20370 20372
+ 20320 1
+ 12370 20365
= 20374 20375
+ 12516 5
+ 20377 1
+ 12516 8
= 20378 20379
all 20380
spec 23 12368 3190
spec 20381 20313 20382
spec 20376 112 20383
subst 20337 20339 20307 20373 20384
refl 20332
law 20386
subst 20336 20331 20307 20385 20387
+ 20321 1
+ 13101 20374
= 20389 20390
+ 13108 5
+ 20392 1
+ 13108 8
= 20393 20394
all 20395
spec 23 20303 3190
spec 20396 20314 20397
spec 20391 112 20398
subst 20330 20332 20308 20388 20399
refl 20326
law 20401
subst 20329 20325 20308 20400 20402
+ 20322 1
+ 5 20389
= 20404 20405
spec 23 1 3190
spec 22 20315 20407
spec 20406 112 20408
subst 20324 20326 20309 20403 20409
= 20286 5236
= 20285 1
+ 11817 435
+ 51 20413
* 13 20414
+ 11809 583
+ 51 20416
* 2994 20417
= 20418 1
+ 20303 12368
+ 1 20420
+ 20421 20313
+ 13101 12370
+ 5 20423
+ 20424 20319
= 20425 1
+ 20420 20313
+ 1 20427
+ 20423 20319
+ 5 20429
= 20430 8
+ 20423 1
+ 13101 20342
= 20432 20433
spec 20396 12368 20397
spec 20434 20313 20435
refl 20428
law 20437
subst 20431 20427 20315 20436 20438
+ 20424 1
+ 5 20432
= 20440 20441
spec 22 20420 20407
spec 20442 20313 20443
subst 20426 20428 20316 20439 20444
* 1 20414
* 5 20414
+ 20446 20447
* 5 20417
* 17 20417
+ 20449 20450
= 20451 1
+ 20421 20447
+ 20424 20450
= 20454 20440
= 20450 1
* 5 20413
+ 14412 20457
* 17 51
* 17 20416
+ 20459 20460
= 20461 1
+ 5 20457
+ 17 20460
= 20464 25
+ 11809 1
* 17 20466
+ 11839 70
= 20467 20468
spec 13049 11817 13050
spec 20469 435 20470
refl 20463
law 20472
subst 20465 20457 20312 20471 20473
+ 1 20460
= 20461 20475
spec 53 5 3190
refl 20458
law 20478
subst 20476 14412 5 20477 20479
subst 20462 20463 20313 20474 20480
* 17 302
+ 20459 70
= 20482 20483
spec 13049 51 13050
spec 20484 20413 20485
subst 20456 20458 20313 20481 20486
refl 20453
law 20488
subst 20455 20447 20313 20487 20489
+ 1 20450
= 20451 20491
= 20449 1
* 1 20413
+ 52 20494
* 5 20416
+ 14412 20496
= 20497 1
+ 1 20494
+ 5 20496
= 20500 8
* 5 20466
+ 13101 59
= 20502 20503
spec 74 1 3190
spec 73 11817 20505
spec 20504 435 20506
refl 20499
law 20508
subst 20501 20494 20420 20507 20509
+ 1 20496
= 20497 20511
refl 20495
law 20513
subst 20512 52 1 13965 20514
subst 20498 20499 20421 20510 20515
* 5 302
+ 14412 59
= 20517 20518
spec 73 51 20505
spec 20519 20413 20520
subst 20493 20495 20421 20516 20521
refl 20448
law 20523
subst 20492 20446 20421 20522 20524
subst 20452 20453 20422 20490 20525
* 2994 1
+ 59 70
= 20527 20528
spec 80 1 3190
spec 79 5 20530
spec 20529 20414 20531
subst 20419 20448 20422 20526 20532
subst 20419 20422 20316 20445 20533
* 13 18567
* 2994 18602
= 20536 20527
= 18602 1
+ 20413 51
+ 20416 51
= 20540 1
+ 11817 2701
+ 11809 302
+ 51 20466
= 20543 20544
+ 11841 8
+ 11841 1
+ 5 20547
= 20546 20548
all 20549
spec 34 11817 3190
spec 20550 51 20551
spec 20545 435 20552
+ 11817 2996
+ 11809 2957
= 20555 20466
refl 20554
law 20557
subst 20556 2996 2701 10668 20558
+ 20416 1
+ 11809 1391
= 20560 20561
+ 11841 5
+ 20563 1
= 20564 20546
all 20565
spec 23 11817 3190
spec 20566 435 20567
spec 20562 51 20568
subst 20541 20554 20542 20559 20569
subst 20541 20542 20414 20553 20570
s 20413
= 1 20540
+ 20413 0
s 20574
+ 20416 0
s 20576
= 20577 193
add0 20413
law 20579
refl 20575
law 20581
subst 20578 20574 20413 20580 20582
addS 20413 0
law 20584
subst 20541 20575 20572 20583 20585
refl 20539
law 20587
subst 20573 20539 20572 20586 20588
= 18602 193
= 18601 1
* 2736 435
* 2701 583
= 20593 1
+ 435 11817
spec 10666 11817 10667
+ 19969 11817
* 51 583
+ 20598 11809
+ 1 11809
= 20599 20600
spec 56 435 3190
refl 20597
law 20603
subst 20601 19969 435 20602 20604
= 13056 13058
spec 10941 127 10942
spec 20606 435 20607
subst 20594 20597 20595 20605 20608
subst 20594 20595 20413 20596 20609
= 18601 10906
refl 18566
law 20612
subst 20611 632 2736 3559 20613
subst 20591 20592 20413 20610 20614
refl 18567
law 20616
subst 20590 18566 20413 20615 20617
subst 20538 20572 20539 20589 20618
subst 20538 20539 20414 20571 20619
refl 20535
law 20621
subst 20537 18567 20414 20620 20622
= 20285 18607
spec 19829 1 19830
refl 20281
law 20626
subst 20624 8 13 20625 20627
subst 20412 20535 20415 20623 20628
subst 20412 20415 20316 20534 20629
refl 20282
law 20631
subst 20411 20281 20316 20630 20632
subst 20311 20317 20309 20410 20633
subst 20310 20282 20309 20634 20632
+ 20306 20421
+ 10851 127
+ 11839 20637
+ 17 20638
+ 20639 20424
= 20640 1
+ 12368 20305
+ 20303 20642
+ 1 20643
+ 5 20644
+ 12370 20638
+ 13101 20646
+ 5 20647
+ 17 20648
= 20649 1
+ 5 20643
+ 1 20651
+ 17 20647
+ 5 20653
= 20654 8
= 20653 1
+ 5 20642
+ 20303 20657
+ 17 20646
+ 13101 20659
= 20660 20335
+ 17 20342
+ 12370 25
= 20662 20663
spec 3489 12368 3490
spec 20664 20305 20665
refl 20658
law 20667
subst 20661 20657 20307 20666 20668
+ 17 20335
+ 13101 25
= 20670 20671
spec 3489 20303 3490
spec 20672 20642 20673
subst 20656 20658 20308 20669 20674
refl 20652
law 20676
subst 20655 20651 20308 20675 20677
spec 3489 1 3490
spec 32 20643 20679
subst 20650 20652 20309 20678 20680
+ 20305 20421
+ 5 20682
+ 20638 20424
+ 17 20684
= 20685 25
= 20684 1
+ 12368 20304
+ 20303 20688
+ 1 20689
+ 11818 20690
+ 12370 20637
+ 13101 20692
+ 5 20693
+ 11839 20694
= 20695 1
+ 11818 20689
+ 1 20697
+ 11839 20693
+ 5 20699
= 20700 8
= 20699 1
+ 11818 20688
+ 20303 20703
+ 11839 20692
+ 13101 20705
= 20706 20335
+ 11839 20342
+ 11839 1
+ 12370 20709
= 20708 20710
+ 11976 1
+ 5 20712
= 20356 20713
all 20714
spec 34 11818 3190
spec 20715 12368 20716
spec 20711 20304 20717
refl 20704
law 20719
subst 20707 20703 20642 20718 20720
+ 11839 20335
+ 13101 20709
= 20722 20723
spec 20715 20303 20716
spec 20724 20688 20725
subst 20702 20704 20643 20721 20726
refl 20698
law 20728
subst 20701 20697 20643 20727 20729
+ 11839 8
+ 5 20709
= 20731 20732
spec 20715 1 20716
spec 20733 20689 20734
subst 20696 20698 20644 20730 20735
+ 20304 20421
+ 11818 20737
+ 20637 20424
+ 11839 20739
= 20740 20709
= 20739 1
+ 12368 112
+ 20303 20743
+ 1 20744
+ 12335 20745
+ 12370 127
+ 13101 20747
+ 5 20748
+ 10851 20749
= 20750 1
+ 12335 20744
+ 1 20752
+ 10851 20748
+ 5 20754
= 20755 8
= 20754 1
+ 12335 20743
+ 20303 20758
+ 10851 20747
+ 13101 20760
= 20761 20335
+ 10851 20342
+ 12370 20351
= 20763 20764
+ 10971 8
+ 5 10987
= 20766 20767
all 20768
spec 34 12335 3190
spec 20769 12368 20770
spec 20765 112 20771
refl 20759
law 20773
subst 20762 20758 20688 20772 20774
+ 10851 20335
+ 13101 20351
= 20776 20777
spec 20769 20303 20770
spec 20778 20743 20779
subst 20757 20759 20689 20775 20780
refl 20753
law 20782
subst 20756 20752 20689 20781 20783
+ 10851 8
+ 5 20351
= 20785 20786
spec 20769 1 20770
spec 20787 20744 20788
subst 20751 20753 20690 20784 20789
+ 112 20421
+ 12335 20791
+ 127 20424
+ 10851 20793
= 20794 20351
= 20793 1
+ 112 20420
+ 1 20797
+ 127 20423
+ 5 20799
= 20800 8
= 20799 1
+ 112 12368
+ 20303 20803
+ 127 12370
+ 13101 20805
= 20806 20335
spec 5237 12368 5238
refl 20804
law 20809
subst 20807 20803 20743 20808 20810
+ 127 20335
+ 13101 128
= 20812 20813
+ 435 8
+ 5 949
= 20815 20816
all 20817
spec 34 112 3190
spec 20818 20303 20819
spec 20814 12368 20820
subst 20802 20804 20744 20811 20821
refl 20798
law 20823
subst 20801 20797 20744 20822 20824
+ 5 128
= 11014 20826
spec 20818 1 20819
spec 20827 20420 20828
subst 20796 20798 20745 20825 20829
refl 20792
law 20831
subst 20795 20791 20745 20830 20832
+ 20637 1
+ 10851 128
= 20834 20835
+ 10971 5
+ 20837 1
= 20838 20766
all 20839
spec 23 12335 3190
spec 20840 112 20841
spec 20836 20421 20842
subst 20742 20792 20746 20833 20843
subst 20742 20746 20690 20790 20844
refl 20738
law 20846
subst 20741 20737 20690 20845 20847
+ 20638 1
+ 11839 20834
= 20849 20850
spec 20358 20304 20359
spec 20851 20421 20852
subst 20687 20738 20691 20848 20853
subst 20687 20691 20644 20736 20854
refl 20683
law 20856
subst 20686 20682 20644 20855 20857
+ 20639 1
+ 17 20849
= 20859 20860
spec 3507 20305 3508
spec 20861 20421 20862
subst 20641 20683 20645 20858 20863
subst 20641 20645 20309 20681 20864
+ 20306 19147
+ 20639 20295
= 20867 20859
= 20295 1
* 20414 1
* 20417 5
= 20871 1
* 20413 1
+ 55 20873
* 20416 5
+ 233 20875
= 20876 1
+ 1 20873
+ 5 20875
= 20879 8
= 20875 1
* 11817 1
+ 20882 12377
* 11809 5
+ 20884 12379
= 20885 1
+ 20303 12377
+ 13101 12379
= 20888 20335
refl 20887
law 20890
subst 20889 12377 12368 12383 20891
= 20885 13065
= 20884 1
* 127 12368
* 435 12370
= 20896 1
* 12419 435
* 12335 1
* 5 12377
= 20899 20900
spec 85 127 12374
spec 20901 435 20902
* 6905 435
* 12300 583
= 20905 10906
= 12377 12368
spec 66 127 3190
spec 20907 1 20908
refl 20904
law 20910
subst 20906 6905 12419 20909 20911
= 1 20905
spec 12767 1 12768
spec 12303 435 20914
subst 20913 20904 20895 20915 20911
subst 20897 20904 20898 20912 20916
subst 20897 20898 20303 20903 20917
* 127 12377
* 435 12379
= 20920 12377
refl 20919
law 20922
subst 20921 12377 12368 12383 20923
spec 13275 1 13276
subst 20894 20919 20895 20924 20925
subst 20894 20895 20303 20918 20926
refl 20883
law 20928
subst 20893 20882 20303 20927 20929
subst 20886 20887 20420 20892 20930
* 20416 1
+ 13273 10905
= 20932 20933
* 20563 1
+ 13299 59
= 20935 20936
all 20937
spec 80 11817 3190
spec 20938 435 20939
spec 20934 1 20940
subst 20881 20883 20420 20931 20941
refl 20878
law 20943
subst 20880 20873 20420 20942 20944
+ 1 20875
= 20876 20946
refl 20874
law 20948
subst 20947 55 1 13067 20949
subst 20877 20878 20421 20945 20950
* 20417 1
+ 55 20932
= 20952 20953
spec 10941 20413 10942
spec 20954 1 20955
subst 20872 20874 20421 20951 20956
= 20295 64
subst 20958 18567 20414 20620 20298
subst 20869 20870 20421 20957 20959
refl 20866
law 20961
subst 20868 19147 20421 20960 20962
+ 1 20295
= 20301 20964
= 20292 1
= 20292 5236
= 20291 1
= 20291 70
refl 20288
law 20970
subst 20969 18567 20414 20620 20971
subst 20968 20447 20313 20487 20972
refl 20289
law 20974
subst 20967 20288 20313 20973 20975
subst 20966 20338 20306 20370 20976
+ 20289 19147
refl 20978
law 20979
subst 20965 20289 20306 20977 20980
subst 20302 20866 20636 20963 20981
subst 20302 20636 20309 20865 20982
subst 20302 20309 20282 20635 20983
subst 20294 19147 17 20300 20984
subst 20287 20289 583 20290 20985
mp 20283 20284 20986
intro 20987
mp 20280 3190 20988
intro 20989
gen 20990
mp 20275 3190 20991
intro 20992
dne 20993
mp 20272 3190 20994
intro 20995
gen 20996
mp 536 20267 20997
intro 20998
dne 20999
mp 550 20261 21000
intro 21001
intro 21002
intro 21003
gen 21004
gen 21005
gen 21006
gen 21007
gen 21008
mp 560 20254 21009
intro 21010
+ 6820 17
* 737 21012
+ 112 21013
= 21014 1
* 1 12578
* 112 112
* 17 21017
* 1 21018
+ 17 12578
+ 5 21020
+ 21019 21021
+ 21016 21022
+ 11805 21023
+ 64 21024
* 5 21012
+ 21026 112
* 21027 632
+ 21028 17
= 1 21029
= 21029 1
+ 21019 21020
+ 21016 21032
+ 11805 21033
+ 64 21034
+ 21035 5
* 112 127
* 5 21037
* 127 127
* 112 21039
* 5 21040
+ 112 21037
+ 21041 21042
+ 21038 21043
+ 11852 21044
+ 12515 21045
+ 21046 17
= 21047 1
+ 21034 5
+ 64 21049
+ 21045 17
+ 12515 21051
= 21052 12602
= 21051 1
+ 21033 5
+ 11805 21055
+ 21044 17
+ 11852 21057
= 21058 11881
= 21057 1
+ 21032 5
+ 21016 21061
+ 21043 17
+ 21038 21063
+ 21038 1
= 21064 21065
= 21063 1
+ 21020 5
+ 21019 21068
+ 21042 17
+ 21041 21070
+ 21041 1
= 21071 21072
= 21070 1
+ 5 12578
+ 17 21075
+ 112 25
+ 17 113
= 21077 21078
all 20827
spec 34 17 3190
spec 21080 5 21081
spec 21079 12578 21082
+ 17 12579
+ 21037 17
+ 112 21085
= 21086 113
+ 21037 1
+ 1 21037
= 21088 21089
spec 15 12578 3190
spec 21090 5 21091
refl 21084
law 21093
subst 21087 12579 21075 21092 21094
+ 21042 1
+ 112 21088
= 21096 21097
spec 11016 12578 11017
spec 21098 5 21099
subst 21074 21084 21076 21095 21100
subst 21074 21076 21021 21083 21101
refl 21069
law 21103
subst 21073 21068 21021 21102 21104
+ 21043 1
+ 21041 21096
= 21106 21107
* 435 435
* 127 21109
* 17 21110
+ 21111 5
+ 21112 1
+ 21111 8
= 21113 21114
all 21115
spec 23 21019 3190
spec 21116 21020 21117
spec 21108 5 21118
subst 21067 21069 21022 21105 21119
refl 21062
law 21121
subst 21066 21061 21022 21120 21122
+ 21044 1
+ 21038 21106
= 21124 21125
* 17 11817
+ 21127 5
+ 21128 1
+ 21127 8
= 21129 21130
all 21131
spec 23 21016 3190
spec 21132 21032 21133
spec 21126 5 21134
subst 21060 21062 21023 21123 21135
refl 21056
law 21137
subst 21059 21055 21023 21136 21138
+ 21045 1
+ 11852 21124
= 21140 21141
spec 12257 21033 12258
spec 21142 5 21143
subst 21054 21056 21024 21139 21144
refl 21050
law 21146
subst 21053 21049 21024 21145 21147
+ 21046 1
+ 12515 21140
= 21149 21150
spec 13527 21034 13528
spec 21151 5 21152
subst 21048 21050 21025 21148 21153
= 21029 42
= 21028 1
+ 21016 17
+ 64 21157
* 21158 5231
+ 21038 112
+ 12515 21160
* 21161 2736
= 21162 1
+ 64 11805
+ 21164 21033
+ 12515 11852
+ 21166 1
+ 12515 11881
= 21167 21168
spec 13527 11805 13528
spec 21169 21033 21170
* 64 5231
* 21157 5231
+ 21172 21173
* 12515 2736
* 21160 2736
+ 21175 21176
= 21177 1
+ 21164 21173
+ 21166 21176
= 21180 21167
= 21176 1
+ 21016 21019
+ 21183 21020
+ 21038 21041
+ 21185 1
+ 21038 21072
= 21186 21187
spec 21132 21019 21133
spec 21188 21020 21189
* 21016 5231
* 17 5231
+ 21191 21192
* 21038 2736
* 112 2736
+ 21194 21195
= 21196 1
+ 21183 21192
+ 21185 21195
= 21199 21186
= 21195 1
+ 20459 12578
* 112 51
+ 21203 21037
= 21204 21089
spec 53 17 3190
refl 21202
law 21207
subst 21205 20459 17 21206 21208
* 112 302
+ 21203 324
= 21210 21211
* 127 8
* 127 5
+ 21214 6905
= 21213 21215
all 21216
spec 74 17 3190
spec 21217 51 21218
spec 21212 112 21219
subst 21201 21202 21020 21209 21220
refl 21198
law 21222
subst 21200 21192 21020 21221 21223
+ 1 21195
= 21196 21225
= 21194 1
* 21016 51
* 21016 112
+ 21228 21229
* 21038 51
* 21038 127
+ 21231 21232
= 21233 1
+ 21016 21229
+ 21038 21232
= 21236 21065
= 21232 1
* 12578 112
* 1 21239
* 21037 127
* 5 21241
= 21242 59
* 21037 1
* 112 6905
= 21244 21245
* 21214 1
* 127 59
= 21247 21248
all 21249
spec 86 17 3190
spec 21250 112 21251
spec 21246 112 21252
refl 21240
law 21254
subst 21243 21239 21018 21253 21255
* 21038 1
* 5 21244
= 21257 21258
spec 85 12578 12374
spec 21259 112 21260
subst 21238 21240 21019 21256 21261
refl 21235
law 21263
subst 21237 21229 21019 21262 21264
+ 1 21232
= 21233 21266
spec 53 21016 3190
refl 21230
law 21269
subst 21267 21228 21016 21268 21270
subst 21234 21235 21183 21265 21271
* 21038 302
+ 21231 21257
= 21273 21274
* 21127 8
* 21127 5
* 21127 1
+ 21277 21278
= 21276 21279
all 21280
spec 74 21016 3190
spec 21281 51 21282
spec 21275 112 21283
subst 21227 21230 21183 21272 21284
refl 21193
law 21286
subst 21226 21191 21183 21285 21287
subst 21197 21198 21184 21224 21288
* 21160 1
+ 21257 324
= 21290 21291
* 21128 1
+ 21278 59
= 21293 21294
all 21295
spec 80 21016 3190
spec 21296 17 21297
spec 21292 5231 21298
subst 21182 21193 21184 21289 21299
subst 21182 21184 21033 21190 21300
refl 21179
law 21302
subst 21181 21173 21033 21301 21303
+ 1 21176
= 21177 21305
= 21175 1
* 64 51
+ 21308 12521
* 12515 51
+ 21310 12524
= 21311 1
+ 64 12521
+ 12515 12524
= 21314 12602
refl 21313
law 21316
subst 21315 12521 11805 12570 21317
+ 1 12524
= 21311 21319
spec 53 64 3190
refl 21309
law 21322
subst 21320 21308 64 21321 21323
subst 21312 21313 21164 21318 21324
* 12515 302
+ 21310 12566
= 21326 21327
spec 13490 51 13491
spec 21328 112 21329
subst 21307 21309 21164 21325 21330
refl 21174
law 21332
subst 21306 21172 21164 21331 21333
subst 21178 21179 21165 21304 21334
* 21161 1
+ 12566 21290
= 21336 21337
spec 12584 21157 12585
spec 21338 5231 21339
subst 21163 21174 21165 21335 21340
subst 21163 21165 21035 21171 21341
* 21158 369
* 21161 632
= 21344 21336
= 632 1
= 1 3002
= 3002 1
s 14270
= 3544 193
add0 112
law 21351
refl 21349
law 21353
subst 21350 14270 112 21352 21354
addS 112 0
law 21356
subst 21348 21349 369 21355 21357
refl 4984
law 21359
subst 21347 4984 369 21358 21360
subst 21346 4984 5231 5250 21361
refl 21343
law 21363
subst 21345 369 5231 21362 21364
* 1 632
= 21028 21366
= 21027 1
+ 64 21016
+ 21369 17
+ 12515 21038
+ 21371 1
+ 12515 21065
= 21372 21373
spec 13527 21016 13528
spec 21374 17 21375
= 21027 3126
= 21026 1
* 1 21075
* 5 25
+ 12515 59
= 21380 21381
spec 73 5 20505
spec 21382 12578 21383
= 21026 59
= 21012 1
= 21012 42
= 6905 12419
spec 66 112 3190
spec 21388 17 21389
refl 516
law 21391
subst 21387 419 12578 21390 21392
subst 21386 12579 21075 21092 21393
refl 519
law 21395
subst 21385 516 21075 21394 21396
subst 21378 21379 21369 21384 21397
refl 520
law 21399
subst 21377 519 21369 21398 21400
subst 21368 21370 21158 21376 21401
refl 521
law 21403
subst 21367 520 21158 21402 21404
subst 21156 21343 21159 21365 21405
subst 21156 21159 21035 21342 21406
refl 522
law 21408
subst 21155 521 21035 21407 21409
subst 21031 21036 21025 21154 21410
subst 21030 522 21025 21411 21409
+ 21019 21075
+ 21016 21413
+ 11805 21414
+ 64 21415
+ 17 21416
+ 17 21037
+ 21041 21418
+ 21038 21419
+ 11852 21420
+ 12515 21421
+ 112 21422
= 21423 1
+ 17 21415
+ 64 21425
+ 112 21421
+ 12515 21427
= 21428 12602
= 21427 1
+ 17 21414
+ 11805 21431
+ 112 21420
+ 11852 21433
= 21434 11881
= 21433 1
+ 17 21413
+ 21016 21437
+ 112 21419
+ 21038 21439
= 21440 21065
= 21439 1
+ 21019 21076
+ 112 21418
+ 21041 21444
= 21445 21072
refl 21443
law 21447
subst 21446 21076 21021 21083 21448
+ 112 21072
+ 21041 113
= 21450 21451
spec 21080 21019 21081
spec 21452 21075 21453
subst 21442 21443 21022 21449 21454
refl 21438
law 21456
subst 21441 21437 21022 21455 21457
+ 112 21065
+ 21038 113
= 21459 21460
spec 21080 21016 21081
spec 21461 21413 21462
subst 21436 21438 21023 21458 21463
refl 21432
law 21465
subst 21435 21431 21023 21464 21466
+ 112 11881
+ 11852 113
= 21468 21469
spec 21080 11805 21081
spec 21470 21414 21471
subst 21430 21432 21024 21467 21472
refl 21426
law 21474
subst 21429 21425 21024 21473 21475
+ 112 12602
+ 12515 113
= 21477 21478
spec 21080 64 21081
spec 21479 21415 21480
subst 21424 21426 21025 21476 21481
= 21014 113
= 21013 1
+ 1 10961
+ 51 21485
* 21486 21075
+ 5 11815
+ 51 21488
* 21489 21418
= 21490 1
+ 11805 21183
+ 64 21492
+ 21075 21493
+ 11852 21185
+ 12515 21495
+ 21418 21496
= 21497 1
+ 21019 12578
+ 21016 21499
+ 11805 21500
+ 64 21501
+ 5 21502
+ 21041 21037
+ 21038 21504
+ 11852 21505
+ 12515 21506
+ 17 21507
= 21508 1
+ 5 21501
+ 64 21510
+ 17 21506
+ 12515 21512
= 21513 12602
= 21512 1
+ 5 21500
+ 11805 21516
+ 17 21505
+ 11852 21518
= 21519 11881
= 21518 1
+ 5 21499
+ 21016 21522
+ 17 21504
+ 21038 21524
= 21525 21065
+ 17 21072
+ 21041 25
= 21527 21528
spec 3489 21019 3490
spec 21529 12578 21530
refl 21523
law 21532
subst 21526 21522 21413 21531 21533
+ 17 21065
+ 21038 25
= 21535 21536
spec 3489 21016 3490
spec 21537 21499 21538
subst 21521 21523 21414 21534 21539
refl 21517
law 21541
subst 21520 21516 21414 21540 21542
+ 17 11881
+ 11852 25
= 21544 21545
spec 3489 11805 3490
spec 21546 21500 21547
subst 21515 21517 21415 21543 21548
refl 21511
law 21550
subst 21514 21510 21415 21549 21551
+ 17 12602
+ 12515 25
= 21553 21554
spec 3489 64 3490
spec 21555 21501 21556
subst 21509 21511 21416 21552 21557
+ 12578 21493
+ 5 21559
+ 21037 21496
+ 17 21561
= 21562 25
= 21561 1
+ 12578 21492
+ 64 21565
+ 21037 21495
+ 12515 21567
= 21568 12602
= 21567 1
+ 12578 21183
+ 11805 21571
+ 21037 21185
+ 11852 21573
= 21574 11881
= 21573 1
+ 12578 21019
+ 21016 21577
+ 21037 21041
+ 21038 21579
= 21580 21065
spec 21090 21019 21091
refl 21578
law 21583
subst 21581 21577 21499 21582 21584
+ 21037 21065
+ 21038 21088
= 21586 21587
+ 11817 8
+ 11817 1
+ 5 21590
= 21589 21591
all 21592
spec 34 12578 3190
spec 21593 21016 21594
spec 21588 21019 21595
subst 21576 21578 21500 21585 21596
refl 21572
law 21598
subst 21575 21571 21500 21597 21599
+ 21037 11881
+ 11852 21088
= 21601 21602
spec 21593 11805 21594
spec 21603 21183 21604
subst 21570 21572 21501 21600 21605
refl 21566
law 21607
subst 21569 21565 21501 21606 21608
+ 21037 12602
+ 12515 21088
= 21610 21611
spec 21593 64 21594
spec 21612 21492 21613
subst 21564 21566 21502 21609 21614
refl 21560
law 21616
subst 21563 21559 21502 21615 21617
+ 21418 1
+ 17 21088
= 21619 21620
spec 3507 12578 3508
spec 21621 21493 21622
subst 21498 21560 21503 21618 21623
subst 21498 21503 21416 21558 21624
* 51 21075
* 21485 21075
+ 21626 21627
* 51 21418
* 21488 21418
+ 21629 21630
= 21631 1
+ 21075 21627
+ 21418 21630
= 21634 21619
= 21630 1
+ 11805 21019
+ 21369 21637
+ 11852 21041
+ 21371 21639
= 21640 1
+ 21016 21637
+ 64 21642
+ 21038 21639
+ 12515 21644
= 21645 12602
+ 21038 11881
+ 11852 21065
= 21647 21648
+ 21127 1
+ 5 21650
= 21130 21651
all 21652
spec 34 21016 3190
spec 21653 11805 21654
spec 21649 21019 21655
refl 21643
law 21657
subst 21646 21642 21492 21656 21658
spec 21374 21637 21375
subst 21641 21643 21493 21659 21660
* 10961 21075
+ 21379 21662
* 5 21418
* 11815 21418
+ 21664 21665
= 21666 1
+ 21369 21662
+ 21371 21665
= 21669 21372
= 21665 1
* 10961 5
* 10961 12578
+ 21672 21673
* 11815 17
* 11815 21037
+ 21675 21676
= 21677 1
+ 11805 21673
+ 11852 21676
= 21680 11881
= 21676 1
* 112 12578
* 1 21683
* 127 21037
* 5 21685
= 21686 59
= 21685 1
* 419 112
* 6820 127
= 21690 12419
refl 21689
law 21692
subst 21691 419 12578 21390 21693
= 1 21690
* 6820 1
* 127 324
= 21696 21697
spec 12304 17 12305
spec 21698 112 21699
subst 21695 21689 21683 21700 21693
subst 21688 21689 21239 21694 21701
subst 21688 21239 21018 21253 21702
refl 21684
law 21704
subst 21687 21683 21018 21703 21705
* 11815 1
* 5 6905
= 21707 21708
spec 85 112 12374
spec 21709 12578 21710
subst 21682 21684 21019 21706 21711
refl 21679
law 21713
subst 21681 21673 21019 21712 21714
+ 1 21676
= 21677 21716
= 21675 1
* 1 148
* 5 146
= 21720 59
spec 21388 5 21389
refl 21719
law 21723
subst 21721 148 11804 21722 21724
spec 21709 5 21710
subst 21718 21719 11805 21725 21726
refl 21674
law 21728
subst 21717 21672 11805 21727 21729
subst 21678 21679 21637 21715 21730
* 11815 25
+ 21675 21707
= 21732 21733
* 10850 8
* 10850 5
* 10850 1
+ 21736 21737
= 21735 21738
all 21739
spec 74 10961 3190
spec 21740 5 21741
spec 21734 12578 21742
subst 21671 21674 21637 21731 21743
refl 21668
law 21745
subst 21670 21662 21637 21744 21746
+ 1 21665
= 21666 21748
refl 21663
law 21750
subst 21749 21379 21369 21384 21751
subst 21667 21668 21638 21747 21752
* 21488 1
+ 59 21707
= 21754 21755
spec 79 10961 20530
spec 21756 21075 21757
subst 21636 21663 21638 21753 21758
subst 21636 21638 21493 21661 21759
refl 21633
law 21761
subst 21635 21627 21493 21760 21762
+ 1 21630
= 21631 21764
= 21629 1
* 51 12578
+ 233 21767
* 51 21037
+ 10863 21769
= 21770 1
+ 5 21767
+ 17 21769
= 21773 25
spec 56 12578 3190
refl 21772
law 21776
subst 21774 21767 12578 21775 21777
+ 1 21769
= 21770 21779
refl 21768
law 21781
subst 21780 233 5 12673 21782
subst 21771 21772 21075 21778 21783
* 51 25
+ 10863 55
= 21785 21786
spec 12496 5 12497
spec 21787 12578 21788
subst 21766 21768 21075 21784 21789
refl 21628
law 21791
subst 21765 21626 21075 21790 21792
subst 21632 21633 21494 21763 21793
* 21489 1
+ 55 21754
= 21795 21796
spec 10941 21485 10942
spec 21797 21075 21798
subst 21491 21628 21494 21794 21799
subst 21491 21494 21416 21625 21800
* 21486 516
* 21489 21012
= 21803 21795
refl 21802
law 21805
subst 21804 516 21075 21394 21806
* 1 21012
= 21013 21808
= 737 1
+ 21485 51
+ 21488 51
= 21812 1
+ 51 10961
+ 1 21814
+ 5 302
= 21816 3532
spec 34 1 3190
spec 33 51 21818
spec 21817 10961 21819
+ 10961 51
+ 1 21821
+ 11815 51
+ 5 21823
= 21824 8
+ 11815 1
+ 1 11815
= 21826 21827
spec 15 10961 3190
spec 21828 51 21829
refl 21822
law 21831
subst 21825 21821 21814 21830 21832
+ 21488 1
+ 5 21826
= 21834 21835
spec 22 10961 20407
spec 21836 51 21837
subst 21813 21822 21815 21833 21838
subst 21813 21815 21486 21820 21839
s 21485
= 1 21812
+ 21485 0
s 21843
+ 21488 0
s 21845
= 21846 193
add0 21485
law 21848
refl 21844
law 21850
subst 21847 21843 21485 21849 21851
addS 21485 0
law 21853
subst 21813 21844 21841 21852 21854
refl 21811
law 21856
subst 21842 21811 21841 21855 21857
= 737 193
= 639 1
* 5231 1
* 2736 5
= 21862 1
+ 55 324
+ 233 21214
= 21865 1
+ 1 324
+ 5 21214
= 21868 8
spec 21388 1 21389
refl 21867
law 21871
subst 21869 324 10961 21870 21872
+ 1 21214
= 21865 21874
refl 21864
law 21876
subst 21875 55 1 13067 21877
subst 21866 21867 21485 21873 21878
* 2736 1
+ 55 6905
= 21880 21881
spec 10941 112 10942
spec 21882 1 21883
subst 21863 21864 21485 21879 21884
= 639 64
refl 374
law 21887
subst 21886 369 5231 21362 21888
subst 21860 21861 21485 21885 21889
refl 515
law 21891
subst 21859 374 21485 21890 21892
subst 21810 21841 21811 21858 21893
subst 21810 21811 21486 21840 21894
refl 517
law 21896
subst 21809 515 21486 21895 21897
subst 21484 21802 21487 21807 21898
subst 21484 21487 21416 21801 21899
refl 518
law 21901
subst 21483 517 21416 21900 21902
subst 21015 21417 21025 21482 21903
subst 21015 21025 522 21412 21904
gen 21905
gen 21906
gen 21907
gen 21908
mp 527 21011 21909
intro 21910
imp 494 19856
all 21912
imp 21913 89
all 21914
imp 21915 89
imp 204 21916
all 21917
spec 21917 1 3190
spec 92 1 3190
mp 92 21919 21920
intro 21921
imp 373 19856
all 21923
imp 21924 89
all 21925
imp 21926 89
imp 450 21927
imp 21917 21928
all 21929
imp 2027 505
all 21931
imp 21932 89
all 21933
imp 21934 89
imp 97 21935
ind 21917
* 6 112
s 21938
* 21939 1
* 253 0
s 21941
= 21940 21942
imp 21943 89
all 21944
imp 21945 89
imp 2027 21946
all 21947
spec 21933 0 3190
spec 181 1 3190
imp 97 186
imp 251 21951
all 13993
spec 125 193 3190
spec 21953 0 21954
spec 21952 1 21955
mp 2027 21956 3190
mp 97 21957 7733
mp 180 21950 21958
intro 21959
dne 21960
intro 21961
gen 21962
mp 21948 21949 21963
intro 21964
intro 21965
mp 21936 21937 21966
spec 19106 5 19107
mp 102 21968 19109
mp 450 21969 3190
mp 204 3190 21970
* 18602 17
s 21972
= 19866 21973
imp 21974 89
all 21975
imp 21976 89
imp 9456 21977
all 21978
imp 21979 89
all 21980
imp 21981 89
* 455 5
= 21983 20053
imp 21984 89
all 21985
imp 21986 89
imp 21987 89
all 21988
* 585 5
= 21990 20064
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
all 21995
imp 21996 89
imp 2481 21997
imp 9306 21998
imp 18600 21999
imp 18593 22000
imp 18173 18650
imp 315 22002
all 22003
* 756 5
s 20089
= 22005 22006
imp 22007 89
all 22008
imp 22009 89
imp 22010 89
all 22011
imp 22012 89
imp 450 22013
imp 5667 22014
imp 22004 22015
imp 18646 22016
all 22017
= 302 590
imp 22019 89
all 22020
imp 22021 89
= 59 761
imp 22023 89
all 22024
imp 22025 89
imp 434 22026
imp 315 22027
all 22028
* 789 5
* 17906 1
s 22031
= 22030 22032
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 450 22039
imp 446 22040
imp 22029 22041
imp 22022 22042
all 22043
all 22044
spec 471 112 3190
spec 22045 17 22046
spec 22018 17 22047
spec 22001 5 22048
mp 430 22049 3190
mp 442 22050 3190
spec 92 17 3190
mp 9250 22051 22052
mp 811 22053 3190
= 7 634
imp 22055 89
all 22056
imp 22057 89
* 20194 17
s 22059
= 20222 22060
imp 22061 89
all 22062
imp 22063 89
imp 22058 22064
all 22065
imp 22066 89
all 22067
imp 22068 89
= 7 844
imp 22070 89
all 22071
imp 22072 89
* 18859 1
* 18890 17
s 22075
= 22074 22076
imp 22077 89
all 22078
imp 22079 89
imp 22073 22080
all 22081
imp 22082 89
all 22083
imp 22084 89
* 127 22060
+ 22086 17
* 20194 22087
s 22088
= 20222 22089
imp 22090 89
all 22091
imp 22092 89
imp 22058 22093
all 22094
* 17 20053
+ 22096 1
spec 22083 22097 3190
* 789 1
= 22099 5
imp 22100 89
all 22101
imp 22102 89
s 20295
* 19915 22104
* 112 22104
+ 22106 5
* 18602 22107
s 22108
= 1 22089
* 20194 1
s 22111
* 127 22112
+ 22113 1
* 20194 22114
s 22115
* 20196 22112
= 22116 22117
* 18890 1
s 22119
* 5 22120
+ 22121 1
* 18890 22122
s 22123
* 18890 5
s 22125
* 22126 22120
= 22124 22127
all 22128
spec 482 18602 3190
spec 22129 112 22130
spec 22118 5 22131
refl 22109
law 22133
subst 22110 22109 22105 22132 22134
imp 3454 89
* 20196 22060
= 20222 22137
imp 22138 89
all 22139
imp 22140 89
* 18890 435
s 22142
= 22099 22143
imp 22144 89
all 22145
imp 22146 89
* 22143 5
= 22099 22148
imp 22149 89
all 22150
imp 22151 89
imp 22147 22152
= 20146 17
imp 22154 89
all 22155
imp 22156 89
= 20146 69
imp 22158 89
all 22159
imp 22160 89
imp 22157 22161
all 22162
* 193 583
s 22164
spec 335 22165 3190
spec 22163 19915 22166
spec 22153 22104 22167
= 22074 22143
imp 22169 89
all 22170
imp 22171 89
imp 2596 22172
spec 22173 1 3190
spec 209 127 19807
spec 338 1 3190
spec 337 127 22176
mp 22058 22177 3190
mp 3836 22175 22178
mp 22136 22179 3190
mp 946 22174 22180
mp 20226 22168 22181
mp 22141 3190 22182
intro 22183
* 18890 112
s 22185
* 22143 22186
= 22074 22187
imp 22188 89
all 22189
imp 22190 89
subst 6907 1 127 3190 7019
* 844 761
s 22193
* 22194 1
= 22195 5
imp 22196 89
all 22197
imp 22198 89
* 22104 19915
= 1 22137
* 20196 1
* 1 20196
= 22202 22203
spec 66 19915 3190
spec 22204 22104 22205
refl 22105
law 22207
subst 22201 22105 22200 22206 22208
* 17876 1
= 22210 22060
imp 22211 89
all 22212
imp 22213 89
= 22195 22186
imp 22215 89
all 22216
imp 22217 89
* 22186 5
= 22195 22219
imp 22220 89
all 22221
imp 22222 89
imp 22218 22223
* 964 794
s 22225
* 22226 1
= 22227 17
imp 22228 89
all 22229
imp 22230 89
= 22227 69
imp 22232 89
all 22233
imp 22234 89
imp 22231 22235
all 22236
spec 335 17847 3190
spec 22237 22104 22238
spec 22224 19915 22239
* 17847 17
= 22241 22104
spec 22212 17 3190
mp 22242 22243 3190
intro 22244
mp 22214 22240 22245
subst 22199 22200 22105 22209 22246
subst 22191 127 1 22192 22247
mp 22141 3190 22248
intro 22249
mp 22136 22184 22250
intro 22251
dne 22252
subst 22103 22105 22109 22135 22253
intro 22254
gen 22255
mp 22095 22098 22256
intro 22257
mp 22085 3190 22258
intro 22259
gen 22260
mp 21986 3190 22261
intro 22262
dne 22263
mp 22069 3190 22264
intro 22265
gen 22266
mp 21989 22054 22267
intro 22268
dne 22269
mp 21982 3190 22270
intro 22271
gen 22272
mp 21915 21971 22273
intro 22274
dne 22275
intro 22276
intro 22277
gen 22278
mp 21930 21967 22279
mp 21918 21922 22280
intro 22281
intro 22282
gen 22283
gen 22284
mp 514 21911 22285
intro 22286
s 148
* 17 22288
+ 22289 5
* 112 22290
s 22291
= 22292 1
* 17 17
* 5 22294
* 1 22295
+ 12613 12515
+ 22296 22297
+ 51 22298
s 419
* 22300 22288
= 1 22301
= 22301 1
+ 51 12515
+ 51 12613
* 22304 22305
+ 51 12578
+ 51 11804
* 22307 22308
= 22309 1
+ 22296 12515
+ 22305 22311
* 5 21018
+ 22313 12578
+ 22308 22314
= 22315 1
+ 12613 22311
+ 51 22317
+ 11804 22314
+ 51 22319
= 22320 302
+ 22313 1
+ 11804 22322
+ 11804 1
+ 22313 22324
= 22323 22325
+ 11851 8
+ 11851 1
+ 5 22328
= 22327 22329
all 22330
spec 34 12613 3190
spec 22331 22296 22332
spec 22326 12515 22333
refl 22318
law 22335
subst 22321 22317 22298 22334 22336
+ 22308 1
+ 51 22324
= 22338 22339
spec 3534 12613 3535
spec 22340 22311 22341
subst 22316 22318 22299 22337 22342
* 51 22305
* 12515 22305
+ 22344 22345
* 51 22308
* 12578 22308
+ 22347 22348
= 22349 1
+ 22305 22345
+ 22308 22348
= 22352 22338
= 22348 1
+ 12515 22296
+ 12578 1
+ 1 12578
= 22356 22357
spec 15 12515 3190
spec 22358 22296 22359
* 12515 12613
+ 21310 22361
* 12578 51
* 12578 11804
+ 22363 22364
= 22365 1
+ 12515 22361
+ 12578 22364
= 22368 22356
= 22364 1
* 1 22294
* 5 22371
* 5 21017
* 17 22373
= 22374 1
* 64 22294
spec 12568 22294 12569
* 59 22294
* 69 21017
* 1 21017
= 22379 22380
refl 22378
law 22382
subst 22381 59 64 12616 22383
= 1 22379
spec 84 22294 12621
subst 22385 22378 22372 22386 22383
subst 22375 22378 22376 22384 22387
subst 22375 22376 22296 22377 22388
* 17 12613
* 5 22390
* 112 11804
* 17 22392
= 22393 70
= 22392 1
* 12613 17
* 11804 1
* 5 324
= 22397 22398
spec 85 17 12374
spec 22399 17 22400
* 70 17
* 148 112
= 22403 10961
spec 14861 1 14862
refl 22402
law 22406
subst 22404 70 12613 22405 22407
= 1 22403
spec 21250 1 21251
spec 12342 17 22410
subst 22409 22402 22390 22411 22407
subst 22395 22402 22396 22408 22412
subst 22395 22396 22371 22401 22413
refl 22391
law 22415
subst 22394 22390 22371 22414 22416
spec 14870 12613 14871
subst 22370 22391 22372 22417 22418
subst 22370 22372 22296 22389 22419
refl 22367
law 22421
subst 22369 22361 22296 22420 22422
+ 1 22364
= 22365 22424
spec 53 12515 3190
refl 22362
law 22427
subst 22425 21310 12515 22426 22428
subst 22366 22367 22355 22423 22429
* 12578 302
+ 22363 12581
= 22431 22432
* 21037 8
* 21037 5
+ 22435 21244
= 22434 22436
all 22437
spec 74 12515 3190
spec 22438 51 22439
spec 22433 12613 22440
subst 22354 22362 22355 22430 22441
subst 22354 22355 22311 22360 22442
refl 22351
law 22444
subst 22353 22345 22311 22443 22445
+ 1 22348
= 22349 22447
= 22347 1
* 51 51
* 51 12613
+ 22450 22451
* 51 11804
+ 22450 22453
= 22454 1
+ 51 22451
+ 51 22453
= 22457 302
spec 56 12613 3190
refl 22456
law 22460
subst 22458 22451 12613 22459 22461
+ 1 22453
= 22454 22463
spec 56 51 3190
refl 22452
law 22466
subst 22464 22450 51 22465 22467
subst 22455 22456 22305 22462 22468
* 51 302
+ 22450 55
= 22470 22471
spec 12496 51 12497
spec 22472 12613 22473
subst 22449 22452 22305 22469 22474
refl 22346
law 22476
subst 22448 22344 22305 22475 22477
subst 22350 22351 22312 22446 22478
* 22307 1
+ 55 12581
= 22480 22481
spec 10941 12515 10942
spec 22482 22305 22483
subst 22310 22346 22312 22479 22484
subst 22310 22312 22299 22343 22485
* 22304 473
* 22307 22288
= 22488 22480
= 22288 1
+ 12613 51
+ 1 11804
= 22324 22492
spec 15 12613 3190
spec 22493 51 22494
s 12613
+ 11804 51
= 1 22497
= 22497 1
+ 12613 0
s 22500
+ 11804 0
s 22502
= 22503 193
add0 12613
law 22505
refl 22501
law 22507
subst 22504 22500 12613 22506 22508
addS 12613 0
law 22510
subst 22499 22501 22496 22509 22511
refl 22491
law 22513
subst 22498 22491 22496 22512 22514
= 22288 193
refl 473
law 22517
subst 22516 70 12613 22405 22518
subst 22490 22496 22491 22515 22519
subst 22490 22491 22305 22495 22520
refl 22487
law 22522
subst 22489 473 22305 22521 22523
* 1 22288
= 22301 22525
= 22300 1
+ 12515 51
spec 22358 51 22359
s 12515
+ 12578 51
= 1 22531
= 22531 1
+ 12515 0
s 22534
+ 12578 0
s 22536
= 22537 193
add0 12515
law 22539
refl 22535
law 22541
subst 22538 22534 12515 22540 22542
addS 12515 0
law 22544
subst 22533 22535 22530 22543 22545
refl 22528
law 22547
subst 22532 22528 22530 22546 22548
= 22300 193
refl 478
law 22551
subst 22550 69 12515 14863 22552
subst 22527 22530 22528 22549 22553
subst 22527 22528 22304 22529 22554
refl 479
law 22556
subst 22526 478 22304 22555 22557
subst 22303 22487 22306 22524 22558
subst 22303 22306 22299 22486 22559
subst 22302 479 22299 22560 22557
+ 22298 51
+ 11804 12578
+ 22313 22563
+ 22564 51
= 22565 1
+ 51 22297
+ 22296 22567
+ 22313 302
+ 51 22322
= 22569 22570
* 17 21040
+ 22572 8
+ 22572 1
+ 5 22574
= 22573 22575
all 22576
spec 34 22296 3190
spec 22577 51 22578
spec 22571 22297 22579
+ 22297 51
+ 22296 22581
+ 22563 51
+ 22313 22583
= 22584 22322
= 22583 1
+ 12613 22304
+ 11804 302
= 22588 22339
spec 22331 51 22332
spec 22589 12515 22590
+ 12613 22528
+ 11804 22531
= 22593 22324
refl 22592
law 22595
subst 22594 22528 22304 22529 22596
+ 22563 1
+ 11804 22356
= 22598 22599
+ 11851 5
+ 22601 1
= 22602 22327
all 22603
spec 23 12613 3190
spec 22604 12515 22605
spec 22600 51 22606
subst 22586 22592 22587 22597 22607
subst 22586 22587 22567 22591 22608
refl 22582
law 22610
subst 22585 22581 22567 22609 22611
+ 22564 1
+ 22313 22598
= 22613 22614
+ 22572 5
+ 22616 1
= 22617 22573
all 22618
spec 23 22296 3190
spec 22619 22297 22620
spec 22615 51 22621
subst 22566 22582 22568 22612 22622
subst 22566 22568 22299 22580 22623
s 22298
= 1 22565
+ 22298 0
s 22627
+ 22564 0
s 22629
= 22630 193
add0 22298
law 22632
refl 22628
law 22634
subst 22631 22627 22298 22633 22635
addS 22298 0
law 22637
subst 22566 22628 22625 22636 22638
refl 22562
law 22640
subst 22626 22562 22625 22639 22641
= 22292 193
= 22291 1
* 1 12515
+ 22645 5
+ 1 22646
* 17 22647
* 5 12578
+ 22649 17
+ 5 22650
* 112 22651
= 22652 1
* 17 22646
+ 70 22654
* 112 22650
+ 148 22656
= 22657 1
+ 12613 22654
+ 11804 22656
= 22660 22324
= 22656 1
* 17 22645
+ 22663 69
* 112 22649
+ 22665 419
= 22666 1
+ 22296 69
+ 22313 419
= 22669 22322
refl 22668
law 22671
subst 22670 69 12515 14863 22672
+ 1 419
= 22666 22674
= 22665 1
* 17 12515
* 1 22677
* 5 21683
= 22679 59
= 21683 1
* 12515 17
spec 14870 17 14871
* 69 17
= 21689 10961
refl 22684
law 22686
subst 22685 69 12515 14863 22687
= 1 21689
* 419 1
* 112 70
= 22690 22691
spec 21250 5 21251
spec 22692 17 22693
subst 22689 22684 22677 22694 22687
subst 22681 22684 22682 22688 22695
subst 22681 22682 22295 22683 22696
refl 22678
law 22698
subst 22680 22677 22295 22697 22699
* 12613 12515
spec 22399 12515 22400
* 70 12515
* 148 12578
= 22704 21016
refl 22703
law 22706
subst 22705 70 12613 22405 22707
= 1 22704
spec 12342 12515 22410
subst 22709 22703 22663 22710 22707
subst 22676 22703 22701 22708 22711
subst 22676 22701 22678 22702 22712
subst 22676 22678 22296 22700 22713
refl 22664
law 22715
subst 22675 22663 22296 22714 22716
subst 22667 22668 22311 22673 22717
+ 22649 1
* 112 22719
+ 22665 324
= 22720 22721
spec 21217 22645 21218
spec 22722 5 22723
subst 22662 22664 22311 22718 22724
refl 22659
law 22726
subst 22661 22654 22311 22725 22727
+ 1 22656
= 22657 22729
refl 22655
law 22731
subst 22730 70 12613 22405 22732
subst 22658 22659 22317 22728 22733
spec 21217 1 21218
spec 13048 22646 22735
subst 22653 22655 22317 22734 22736
subst 22653 22317 22298 22334 22737
= 22291 324
= 22290 1
+ 22646 1
+ 22650 5
= 22742 1
+ 22645 13
+ 22649 8
+ 5 22719
= 22745 22746
* 17 21037
+ 22748 8
+ 22748 1
+ 5 22750
= 22749 22751
all 22752
spec 34 22645 3190
spec 22753 1 22754
spec 22747 5 22755
+ 22645 8
+ 22649 18
= 22758 22719
refl 22757
law 22760
subst 22759 8 13 20625 22761
+ 22650 1
+ 22649 25
= 22763 22764
+ 22748 5
+ 22766 1
= 22767 22749
all 22768
spec 23 22645 3190
spec 22769 5 22770
spec 22765 1 22771
subst 22743 22757 22744 22762 22772
subst 22743 22744 22647 22756 22773
= 22290 13
= 22289 1
* 5 22305
* 17 22308
= 22778 1
+ 5 22645
spec 19829 22645 19830
* 5 12613
+ 14412 22782
* 17 11804
+ 20459 22784
= 22785 1
+ 5 22782
+ 17 22784
= 22788 25
= 22784 1
* 64 17
spec 12568 17 12569
* 59 17
* 69 112
= 22794 10961
refl 22793
law 22796
subst 22795 59 64 12616 22797
= 1 22794
spec 84 17 12621
subst 22799 22793 22782 22800 22797
subst 22790 22793 22791 22798 22801
subst 22790 22791 22645 22792 22802
refl 22787
law 22804
subst 22789 22782 22645 22803 22805
+ 1 22784
= 22785 22807
refl 22783
law 22809
subst 22808 14412 5 20477 22810
subst 22786 22787 22780 22806 22811
spec 20484 12613 20485
subst 22779 22783 22780 22812 22813
subst 22779 22780 22646 22781 22814
= 22289 70
refl 474
law 22817
subst 22816 473 22305 22521 22818
subst 22776 22777 22646 22815 22819
refl 475
law 22821
subst 22775 474 22646 22820 22822
subst 22740 22741 22647 22774 22823
refl 476
law 22825
subst 22739 475 22647 22824 22826
subst 22644 22648 22298 22738 22827
refl 477
law 22829
subst 22643 476 22298 22828 22830
subst 22293 22625 22562 22642 22831
subst 22293 22562 22299 22624 22832
subst 22293 22299 479 22561 22833
gen 22834
gen 22835
gen 22836
mp 483 22287 22837
intro 22838
* 17237 5
* 17847 1
s 22841
= 22840 22842
imp 22843 89
all 22844
imp 22845 89
imp 22846 89
all 22847
imp 22848 89
= 58 435
imp 22850 89
all 22851
spec 18599 193 3190
spec 306 1 3190
mp 306 22853 22854
imp 706 186
imp 7294 22856
spec 21953 17 21954
spec 22857 112 22858
+ 193 5
= 22860 17
spec 492 5 3190
+ 6 17
= 22863 1
+ 51 13
+ 168 5
= 1 22866
= 22866 1
+ 6090 5
= 22869 1
+ 51 18
= 22871 302
refl 3532
law 22873
subst 22872 8 13 20625 22874
+ 6090 1
= 22876 3484
spec 3534 5 3535
spec 22877 1 22878
subst 22870 3532 22865 22875 22879
= 22866 13
= 168 1
+ 5 51
spec 19829 51 19830
+ 17 51
= 1 22885
= 22885 1
s 14045
s 14262
= 22889 193
refl 22888
law 22891
subst 22890 14045 5 14407 22892
addS 5 0
law 22894
subst 22887 22888 6 22893 22895
refl 22883
law 22897
subst 22886 22883 6 22896 22898
subst 22882 22883 3530 22884 22899
refl 7
law 22901
subst 22881 6 3530 22900 22902
subst 22868 3531 22865 22880 22903
subst 22867 7 22865 22904 22902
+ 302 5
spec 3534 1 3535
spec 3533 5 22907
= 22863 42
= 6 1
+ 1 51
spec 15 1 3190
spec 14 51 22912
= 1 22883
= 22883 1
s 14037
= 22888 193
refl 22916
law 22918
subst 22917 14037 1 14052 22919
addS 1 0
law 22921
subst 22915 22916 193 22920 22922
refl 22911
law 22924
subst 22914 22911 193 22923 22925
subst 22910 22911 302 22913 22926
refl 22860
law 22928
subst 22909 193 302 22927 22929
subst 22864 22906 22865 22908 22930
subst 22864 22865 7 22905 22931
subst 22864 7 17 3190 22932
mp 22861 22862 22933
intro 22934
mp 494 22859 22935
mp 1586 22936 3190
mp 2481 22855 22937
* 18745 5
s 22210
= 22939 22940
imp 22941 89
all 22942
imp 22943 89
imp 22944 89
all 22945
imp 22946 89
* 17237 1
* 17236 17236
* 17236 22949
s 22950
= 22948 22951
imp 22952 89
all 22953
= 302 17236
imp 22955 89
all 22956
imp 22957 89
spec 417 451 3190
spec 15909 435 15910
mp 15899 22960 15912
mp 18646 22961 3190
mp 22958 22959 22962
* 634 761
s 22964
* 22965 5
s 22195
= 22966 22967
imp 22968 89
all 22969
imp 22970 89
imp 22971 89
all 22972
imp 22973 89
* 632 17
* 632 18744
* 22975 22976
+ 22977 5
* 18745 22978
= 22979 22940
imp 22980 89
all 22981
imp 22982 89
* 369 17236
* 15678 22984
+ 22985 1
spec 22972 22986 3190
* 17237 22986
* 17847 22985
s 22989
= 22988 22990
spec 22981 22985 3190
= 22979 1
* 17237 22985
+ 22994 22948
* 18745 22977
+ 22996 22939
= 22997 1
+ 22994 22951
* 18744 18744
* 18744 23000
s 23001
+ 22996 23002
= 23003 1
* 584 22985
s 23005
+ 22994 23006
* 17785 22977
s 23008
+ 22996 23009
= 23010 1
+ 17237 584
* 23012 22985
s 23013
+ 18745 17785
* 23015 22977
s 23016
* 1 22977
s 23018
= 23017 23019
= 1 17876
= 17876 1
+ 369 168
* 23023 583
s 23024
+ 632 369
* 23026 590
s 23027
= 23028 1
+ 17236 584
s 23030
= 1 23015
+ 18745 1
+ 18744 1
s 23034
= 23033 23035
spec 11 17236 3190
spec 23036 584 23037
refl 23012
law 23039
subst 23032 23012 23031 23038 23040
= 23028 193
* 23026 1
+ 642 374
= 23043 23044
+ 634 5
* 23046 1
+ 9692 59
= 23047 23048
all 23049
spec 80 369 3190
spec 23050 168 23051
spec 23045 583 23052
refl 23025
law 23054
subst 23042 23024 23030 23053 23055
subst 23029 23031 23012 23041 23056
s 10896
= 17876 23058
s 2080
= 1 23026
addS 369 17
law 23062
refl 23023
law 23064
subst 23061 23023 23060 23063 23065
= 634 193
+ 632 112
= 1 23068
refl 2080
law 23070
subst 23069 2080 127 3190 23071
refl 632
law 23073
subst 23067 127 2080 23072 23074
subst 3540 23060 23023 23066 23075
refl 17847
law 23077
subst 23059 632 23023 23076 23078
subst 23022 23025 23012 23057 23079
subst 23021 17847 23012 23080 23078
refl 23014
law 23082
subst 23020 23012 17847 23081 23083
+ 22994 23005
s 23085
+ 22996 23008
s 23087
= 23088 193
= 1 23016
* 23015 1
* 18745 1
* 17785 1
+ 23092 23093
= 23091 23094
+ 22965 5
* 23096 1
* 22965 1
+ 23098 59
= 23097 23099
all 23100
spec 80 17237 3190
spec 23101 584 23102
spec 23095 22985 23103
refl 23013
law 23105
subst 23090 23013 23085 23104 23106
refl 23086
law 23108
subst 23089 23085 23013 23107 23109
addS 22994 23005
law 23111
subst 23011 23086 23014 23110 23112
subst 23011 23014 22990 23084 23113
+ 22996 193
= 23003 23115
= 1 23008
= 23008 1
* 168 15678
* 583 22984
* 23119 23120
* 590 22976
* 1 23122
= 23123 23001
* 369 22975
= 1 23125
= 23125 1
* 369 267
* 632 17001
= 23129 642
refl 23128
law 23131
subst 23130 267 583 3190 23132
+ 22649 11804
+ 12515 23134
+ 5 23135
= 1 23129
= 23129 1
+ 5 12515
* 5231 23139
* 2736 21020
= 23141 1
+ 23139 23134
+ 21020 1
+ 17 22356
= 23144 23145
spec 3507 12515 3508
spec 23146 23134 23147
* 51 23139
* 112 23139
+ 23149 23150
* 51 21020
* 127 21020
+ 23152 23153
= 23154 1
+ 23139 23150
+ 21020 23153
= 23157 23144
= 23153 1
+ 11804 22649
+ 1 11851
= 22328 23161
spec 15 11804 3190
spec 23162 22649 23163
* 112 12515
+ 148 23165
* 127 12578
+ 146 23167
= 23168 1
+ 11804 23165
+ 11851 23167
= 23171 22328
= 23167 1
* 5 419
* 17 6820
= 23175 70
refl 23174
law 23177
subst 23176 419 12578 21390 23178
* 11804 17
* 11851 1
* 17 6905
= 23181 23182
spec 12343 112 12344
spec 23183 17 23184
* 148 17
* 146 112
= 23187 10961
refl 23186
law 23189
subst 23188 148 11804 21722 23190
= 1 23187
* 146 1
* 127 70
= 23193 23194
spec 12304 5 12305
spec 23195 17 23196
subst 23192 23186 23165 23197 23190
subst 23173 23186 23180 23191 23198
subst 23173 23180 23174 23185 23199
subst 23173 23174 22649 23179 23200
refl 23170
law 23202
subst 23172 23165 22649 23201 23203
+ 1 23167
= 23168 23205
refl 23166
law 23207
subst 23206 148 11804 21722 23208
subst 23169 23170 23160 23204 23209
* 127 25
+ 146 6905
= 23211 23212
* 435 8
+ 12300 12377
= 23214 23215
all 23216
spec 74 112 3190
spec 23217 5 23218
spec 23213 12515 23219
subst 23159 23166 23160 23210 23220
subst 23159 23160 23134 23164 23221
refl 23156
law 23223
subst 23158 23150 23134 23222 23224
+ 1 23153
= 23154 23226
= 23152 1
* 51 12515
+ 233 23229
+ 10863 21767
= 23231 1
+ 5 23229
+ 17 21767
= 23234 25
spec 56 12515 3190
refl 23233
law 23237
subst 23235 23229 12515 23236 23238
+ 1 21767
= 23231 23240
refl 23230
law 23242
subst 23241 233 5 12673 23243
subst 23232 23233 23139 23239 23244
spec 21787 12515 21788
subst 23228 23230 23139 23245 23246
refl 23151
law 23248
subst 23227 23149 23139 23247 23249
subst 23155 23156 23143 23225 23250
spec 21882 23139 21883
subst 23142 23151 23143 23251 23252
subst 23142 23143 23136 23148 23253
* 5231 267
* 2736 17001
= 23256 21880
= 17001 1
* 6090 5
* 5231 17
= 23260 1
+ 233 69
+ 10863 419
= 23263 1
+ 5 69
+ 17 419
= 23266 25
refl 23265
law 23268
subst 23267 69 12515 14863 23269
= 23263 22674
refl 23262
law 23272
subst 23271 233 5 12673 23273
subst 23264 23265 23139 23270 23274
= 21861 21864
spec 10941 17 10942
spec 23276 5 23277
subst 23261 23262 23139 23275 23278
= 17001 12613
= 369 1
spec 18282 51 18283
= 1 4984
= 4984 1
= 21349 193
add0 17
law 23286
refl 22889
law 23288
subst 23285 14262 17 23287 23289
addS 17 0
law 23291
subst 23284 22889 168 23290 23292
refl 22885
law 23294
subst 23283 22885 168 23293 23295
subst 23281 22885 6090 23282 23296
refl 267
law 23298
subst 23280 168 6090 23297 23299
subst 23258 23259 23139 23279 23300
refl 23255
law 23302
subst 23257 267 23139 23301 23303
* 1 17001
= 23129 23305
subst 23306 369 5231 21362 23132
subst 23138 23255 23140 23304 23307
subst 23138 23140 23136 23254 23308
subst 23137 23128 23136 23309 23132
+ 5 11804
* 6090 23311
+ 17 11851
* 5231 23313
= 23314 1
+ 12515 22649
+ 23311 23316
+ 12578 22748
+ 23313 23318
= 23319 1
+ 11804 23316
+ 5 23321
+ 11851 23318
+ 17 23323
= 23324 25
= 23323 1
+ 12515 23160
+ 11851 22748
+ 12578 23328
= 23329 22356
refl 23327
law 23331
subst 23330 23160 23134 23164 23332
+ 11851 22356
+ 12578 22328
= 23334 23335
+ 11806 8
+ 11806 1
+ 5 23338
= 23337 23339
all 23340
spec 34 11804 3190
spec 23341 12515 23342
spec 23336 22649 23343
subst 23326 23327 23135 23333 23344
refl 23322
law 23346
subst 23325 23321 23135 23345 23347
+ 23313 1
+ 17 22328
= 23349 23350
spec 3507 11804 3508
spec 23351 23316 23352
subst 23320 23322 23136 23348 23353
* 51 23311
* 17 23311
+ 23355 23356
* 51 23313
* 112 23313
+ 23358 23359
= 23360 1
+ 23311 23356
+ 23313 23359
= 23363 23349
= 23359 1
+ 69 22784
* 112 11851
+ 419 23367
= 23368 1
+ 12515 22784
+ 12578 23367
= 23371 22356
= 23367 1
* 12515 112
spec 14870 112 14871
* 419 127
= 23376 12419
refl 22794
law 23378
subst 23377 69 12515 14863 23379
= 1 23376
spec 22692 112 22693
subst 23381 22794 22784 23382 23379
subst 23373 22794 23374 23380 23383
subst 23373 23374 22649 23375 23384
refl 23370
law 23386
subst 23372 22784 22649 23385 23387
+ 1 23367
= 23368 23389
refl 23366
law 23391
subst 23390 69 12515 14863 23392
subst 23369 23370 23316 23388 23393
* 112 25
+ 419 324
= 23395 23396
spec 21217 5 21218
spec 23397 11804 23398
subst 23365 23366 23316 23394 23399
refl 23362
law 23401
subst 23364 23356 23316 23400 23402
+ 1 23359
= 23360 23404
= 23358 1
+ 233 22453
* 51 11851
+ 10863 23408
= 23409 1
+ 5 22453
+ 17 23408
= 23412 25
spec 56 11804 3190
refl 23411
law 23415
subst 23413 22453 11804 23414 23416
+ 1 23408
= 23409 23418
refl 23407
law 23420
subst 23419 233 5 12673 23421
subst 23410 23411 23311 23417 23422
spec 21787 11804 21788
subst 23406 23407 23311 23423 23424
refl 23357
law 23426
subst 23405 23355 23311 23425 23427
subst 23361 23362 23317 23403 23428
spec 23276 23311 23277
subst 23315 23357 23317 23429 23430
subst 23315 23317 23136 23354 23431
* 6090 15678
* 5231 22975
= 23434 21861
= 22975 1
* 5231 5
* 2736 17
= 23438 1
+ 233 148
+ 10863 146
= 23441 1
+ 5 148
+ 17 146
= 23444 25
refl 23443
law 23446
subst 23445 148 11804 21722 23447
+ 1 146
= 23441 23449
refl 23440
law 23451
subst 23450 233 5 12673 23452
subst 23442 23443 23311 23448 23453
spec 21882 5 21883
subst 23439 23440 23311 23454 23455
= 22975 12613
refl 15678
law 23458
subst 23457 369 5231 21362 23459
subst 23436 23437 23311 23456 23460
refl 23433
law 23462
subst 23435 15678 23311 23461 23463
* 1 22975
= 23125 23465
refl 23119
law 23467
subst 23466 168 6090 23297 23468
subst 23127 23433 23312 23464 23469
subst 23127 23312 23136 23432 23470
subst 23127 23136 23128 23310 23471
subst 23127 23128 17236 23133 23472
subst 23126 23119 17236 23473 23468
* 18744 1
= 23475 23001
= 1 23122
= 23122 1
* 583 369
* 23479 17236
* 590 632
* 23481 18744
* 1 18744
= 23482 23483
spec 10897 369 10898
refl 23480
law 23486
subst 23484 23479 17236 23485 23487
= 1 23482
* 23481 1
* 590 642
= 23490 23491
spec 12787 369 12788
spec 23492 17236 23493
subst 23489 23480 23120 23494 23487
subst 23478 23480 22949 23488 23495
refl 23120
law 23497
subst 23477 23120 22949 23496 23498
refl 22950
law 23500
subst 23476 22949 23120 23499 23501
subst 23124 17236 23119 23474 23502
* 22975 1
* 17785 23504
* 23125 10895
= 23505 23506
* 17831 59
* 639 12898
= 23508 23509
all 23510
* 10836 59
* 1310 70
= 23512 23513
all 23514
all 23515
spec 425 168 3190
spec 23516 583 23517
spec 23511 15678 23518
spec 23507 22984 23519
subst 23118 23121 22950 23503 23520
refl 23005
law 23522
subst 23117 23005 22950 23521 23523
refl 22999
law 23525
subst 23116 22950 23005 23524 23526
subst 23004 23007 22990 23114 23527
+ 22996 1
= 22997 23529
refl 22995
law 23531
subst 23530 22948 22951 3190 23532
subst 22998 22999 22990 23528 23533
+ 22977 1
* 18745 23535
+ 22996 23092
= 23536 23537
* 22965 8
+ 22966 23098
= 23539 23540
all 23541
spec 74 17237 3190
spec 23542 22985 23543
spec 23538 1 23544
subst 22993 22995 22990 23534 23545
mp 22991 22992 23546
intro 23547
mp 22983 22987 23548
intro 23549
mp 22974 3190 23550
intro 23551
gen 23552
mp 22954 22963 23553
intro 23554
dne 23555
mp 22947 3190 23556
intro 23557
gen 23558
mp 22852 22938 23559
intro 23560
dne 23561
mp 22849 3190 23562
intro 23563
gen 23564
mp 449 3190 23565
intro 23566
dne 23567
intro 23568
intro 23569
intro 23570
intro 23571
gen 23572
gen 23573
gen 23574
gen 23575
mp 472 22839 23576
intro 23577
* 6820 69
= 23579 1
* 112 83
* 112 69
* 127 23582
= 23583 1
* 112 12567
* 146 148
= 1 23586
spec 23195 70 23196
refl 421
law 23589
subst 23587 421 23585 23588 23590
= 23583 6905
= 23582 1
* 17 148
= 1 23594
= 23594 1
= 23594 70
refl 12567
law 23598
subst 23597 70 12613 22405 23599
subst 23596 22782 22645 22803 23600
subst 23595 12567 22645 23601 23599
* 17 64
= 23165 1
* 1 69
= 23174 59
refl 23605
law 23607
subst 23606 69 12515 14863 23608
* 12613 5
spec 22399 5 22400
* 70 5
= 23186 12613
refl 23612
law 23614
subst 23613 70 12613 22405 23615
= 1 23186
spec 12342 5 22410
subst 23617 23612 23603 23618 23615
subst 23604 23612 23610 23616 23619
subst 23604 23610 23605 23611 23620
subst 23604 23605 22645 23609 23621
= 23582 324
refl 83
law 23624
subst 23623 59 64 12616 23625
subst 23593 23603 22645 23622 23626
subst 23593 22645 12567 23602 23627
refl 23581
law 23629
subst 23592 83 12567 23628 23630
subst 23584 23585 421 23591 23631
spec 21698 59 21699
subst 23580 23581 421 23632 23633
gen 23634
gen 23635
gen 23636
gen 23637
mp 426 23578 23638
intro 23639
spec 408 1 3190
mp 315 23641 3190
* 17 22294
s 23643
= 1337 23644
imp 23645 89
all 23646
imp 23647 89
s 59
* 6 23649
= 23650 412
spec 23646 23649 3190
s 64
* 193 23653
* 1 1
* 1 23655
s 23656
= 23654 23657
subst 5820 5 193 3190 5979
* 6 5
s 23660
* 17473 23661
= 23662 1
+ 23655 23656
+ 23655 23664
+ 23655 23665
+ 1 23666
+ 1 23667
+ 1 23668
+ 51 23669
+ 51 23670
* 193 193
* 193 23672
s 23673
* 6 6
* 6 23675
s 23676
= 1 23677
= 23677 1
+ 23670 51
+ 410 411
+ 410 23681
+ 410 23682
+ 5 23683
+ 5 23684
+ 5 23685
+ 51 23686
+ 23687 51
= 23688 1
+ 23669 51
+ 51 23690
+ 23686 51
+ 51 23692
= 23693 302
= 23692 1
+ 51 23668
+ 1 23696
spec 21817 23668 21819
+ 23668 51
+ 1 23699
+ 23685 51
+ 5 23701
= 23702 8
= 23701 1
+ 51 23667
+ 1 23705
spec 21817 23667 21819
+ 23667 51
+ 1 23708
+ 23684 51
+ 5 23710
= 23711 8
= 23710 1
+ 51 23666
+ 1 23714
spec 21817 23666 21819
+ 23666 51
+ 1 23717
+ 23683 51
+ 5 23719
= 23720 8
= 23719 1
+ 51 23665
+ 23655 23723
+ 410 302
+ 410 1
+ 51 23726
= 23725 23727
+ 22294 8
+ 22294 1
+ 5 23730
= 23729 23731
all 23732
spec 34 23655 3190
spec 23733 51 23734
spec 23728 23665 23735
+ 23665 51
+ 23655 23737
+ 23682 51
+ 410 23739
= 23740 23726
= 23739 1
+ 51 23664
+ 23655 23743
spec 23728 23664 23735
+ 23664 51
+ 23655 23746
+ 23681 51
+ 410 23748
= 23749 23726
= 23748 1
+ 51 23656
+ 23655 23752
spec 23728 23656 23735
+ 23656 51
+ 23655 23755
+ 411 51
+ 410 23757
= 23758 23726
+ 411 1
+ 1 411
= 23760 23761
spec 15 23656 3190
spec 23762 51 23763
refl 23756
law 23765
subst 23759 23755 23752 23764 23766
+ 23681 1
+ 410 23760
= 23768 23769
+ 22294 5
+ 23771 1
= 23772 23729
all 23773
spec 23 23655 3190
spec 23774 23656 23775
spec 23770 51 23776
subst 23751 23756 23753 23767 23777
subst 23751 23753 23743 23754 23778
refl 23747
law 23780
subst 23750 23746 23743 23779 23781
+ 23682 1
+ 410 23768
= 23783 23784
spec 23774 23664 23775
spec 23785 51 23786
subst 23742 23747 23744 23782 23787
subst 23742 23744 23723 23745 23788
refl 23738
law 23790
subst 23741 23737 23723 23789 23791
+ 23683 1
+ 410 23783
= 23793 23794
spec 23774 23665 23775
spec 23795 51 23796
subst 23722 23738 23724 23792 23797
subst 23722 23724 23714 23736 23798
refl 23718
law 23800
subst 23721 23717 23714 23799 23801
+ 23684 1
+ 5 23793
= 23803 23804
spec 22 23666 20407
spec 23805 51 23806
subst 23713 23718 23715 23802 23807
subst 23713 23715 23705 23716 23808
refl 23709
law 23810
subst 23712 23708 23705 23809 23811
+ 23685 1
+ 5 23803
= 23813 23814
spec 22 23667 20407
spec 23815 51 23816
subst 23704 23709 23706 23812 23817
subst 23704 23706 23696 23707 23818
refl 23700
law 23820
subst 23703 23699 23696 23819 23821
+ 23686 1
+ 5 23813
= 23823 23824
spec 22 23668 20407
spec 23825 51 23826
subst 23695 23700 23697 23822 23827
subst 23695 23697 23670 23698 23828
refl 23691
law 23830
subst 23694 23690 23670 23829 23831
+ 23687 1
+ 51 23823
= 23833 23834
spec 3534 23669 3535
spec 23835 51 23836
subst 23689 23691 23671 23832 23837
s 23670
= 1 23688
+ 23670 0
s 23841
+ 23687 0
s 23843
= 23844 193
add0 23670
law 23846
refl 23842
law 23848
subst 23845 23841 23670 23847 23849
addS 23670 0
law 23851
subst 23689 23842 23839 23850 23852
refl 23680
law 23854
subst 23840 23680 23839 23853 23855
= 23677 193
= 23676 1
+ 1 23655
+ 1 23859
+ 51 23860
* 302 23861
+ 5 410
+ 5 23863
+ 51 23864
* 3530 23865
= 23866 1
+ 1 23665
+ 23861 23868
+ 5 23682
+ 23865 23870
= 23871 1
+ 23860 23868
+ 51 23873
+ 23864 23870
+ 51 23875
= 23876 302
= 23875 1
+ 23859 23868
+ 1 23879
+ 23863 23870
+ 5 23881
= 23882 8
= 23881 1
+ 23655 23868
+ 1 23885
+ 410 23870
+ 5 23887
= 23888 8
+ 410 8
+ 5 23726
= 23890 23891
spec 23733 1 23734
spec 23892 23665 23893
refl 23886
law 23895
subst 23889 23885 23667 23894 23896
+ 23863 1
= 23898 23891
spec 22 23655 20407
spec 23899 23868 23900
subst 23884 23886 23668 23897 23901
refl 23880
law 23903
subst 23883 23879 23668 23902 23904
+ 23864 1
+ 5 23898
= 23906 23907
spec 22 23859 20407
spec 23908 23868 23909
subst 23878 23880 23669 23905 23910
refl 23874
law 23912
subst 23877 23873 23669 23911 23913
+ 23865 1
+ 51 23906
= 23915 23916
spec 3534 23860 3535
spec 23917 23868 23918
subst 23872 23874 23670 23914 23919
* 51 23861
* 1 23861
+ 23921 23922
* 51 23865
* 5 23865
+ 23924 23925
= 23926 1
+ 23861 23922
+ 23865 23925
= 23929 23915
= 23925 1
* 1 23860
+ 52 23932
* 5 23864
+ 14412 23934
= 23935 1
+ 1 23932
+ 5 23934
= 23938 8
= 23934 1
* 1 23859
+ 23655 23941
* 5 23863
+ 410 23943
= 23944 23726
* 5 8
+ 410 59
= 23946 23947
spec 73 1 20505
spec 23948 23655 23949
refl 23942
law 23951
subst 23945 23941 23664 23950 23952
spec 23948 23859 23949
subst 23940 23942 23665 23953 23954
refl 23937
law 23956
subst 23939 23932 23665 23955 23957
+ 1 23934
= 23935 23959
refl 23933
law 23961
subst 23960 52 1 13965 23962
subst 23936 23937 23868 23958 23963
spec 20519 23860 20520
subst 23931 23933 23868 23964 23965
refl 23928
law 23967
subst 23930 23922 23868 23966 23968
+ 1 23925
= 23926 23970
= 23924 1
* 51 23860
+ 22450 23973
* 51 23864
+ 22450 23975
= 23976 1
+ 51 23973
+ 51 23975
= 23979 302
= 23975 1
* 51 23859
+ 55 23982
* 51 23863
+ 233 23984
= 23985 1
+ 1 23982
+ 5 23984
= 23988 8
= 23984 1
* 51 23655
+ 55 23991
* 51 410
+ 233 23993
= 23994 1
+ 1 23991
+ 5 23993
= 23997 8
spec 56 23655 3190
refl 23996
law 24000
subst 23998 23991 23655 23999 24001
+ 1 23993
= 23994 24003
refl 23992
law 24005
subst 24004 55 1 13067 24006
subst 23995 23996 23859 24002 24007
spec 12496 1 12497
spec 12495 23655 24009
subst 23990 23992 23859 24008 24010
refl 23987
law 24012
subst 23989 23982 23859 24011 24013
+ 1 23984
= 23985 24015
refl 23983
law 24017
subst 24016 55 1 13067 24018
subst 23986 23987 23860 24014 24019
spec 12495 23859 24009
subst 23981 23983 23860 24020 24021
refl 23978
law 24023
subst 23980 23973 23860 24022 24024
+ 1 23975
= 23976 24026
refl 23974
law 24028
subst 24027 22450 51 22465 24029
subst 23977 23978 23861 24025 24030
spec 22472 23860 22473
subst 23972 23974 23861 24031 24032
refl 23923
law 24034
subst 23971 23921 23861 24033 24035
subst 23927 23928 23869 23969 24036
spec 10941 1 10942
spec 10940 23861 24038
subst 23867 23923 23869 24037 24039
subst 23867 23869 23670 23920 24040
* 302 23672
* 3530 23675
= 24043 10938
= 23675 1
* 302 302
* 3530 3530
= 24047 1
+ 302 23859
spec 3533 23859 22907
* 1 302
+ 22470 24051
* 51 3530
* 5 3530
+ 24053 24054
= 24055 1
+ 302 24051
+ 3530 24054
= 24058 3531
= 24054 1
+ 52 23655
+ 14412 410
+ 1 410
= 24062 24063
refl 24061
law 24065
subst 24064 52 1 13965 24066
spec 20519 1 20520
subst 24060 24061 23859 24067 24068
refl 24057
law 24070
subst 24059 24051 23859 24069 24071
+ 1 24054
= 24055 24073
= 24053 1
+ 22450 233
= 24076 1
+ 51 55
+ 51 233
= 24079 302
refl 24078
law 24081
subst 24080 55 1 13067 24082
+ 1 233
= 24076 24084
refl 22471
law 24086
subst 24085 22450 51 22465 24087
subst 24077 24078 302 24083 24088
spec 22472 1 22473
subst 24075 22471 302 24089 24090
refl 24052
law 24092
subst 24074 22470 302 24091 24093
subst 24056 24057 24049 24072 24094
spec 10940 302 24038
subst 24048 24052 24049 24095 24096
subst 24048 24049 23861 24050 24097
* 302 193
* 3530 6
= 24100 10938
refl 24099
law 24102
subst 24101 193 302 22927 24103
* 1 6
= 23675 24105
refl 23672
law 24107
subst 24106 193 302 22927 24108
subst 24045 24099 24046 24104 24109
subst 24045 24046 23861 24098 24110
refl 24042
law 24112
subst 24044 23672 23861 24111 24113
* 1 23675
= 23676 24115
refl 23673
law 24117
subst 24116 193 302 22927 24118
subst 23858 24042 23862 24114 24119
subst 23858 23862 23670 24041 24120
refl 23674
law 24122
subst 23857 23673 23670 24121 24123
subst 23679 23839 23680 23856 24124
subst 23679 23680 23671 23838 24125
subst 23678 23674 23671 24126 24123
+ 51 302
+ 51 23859
* 24128 24129
+ 51 3530
+ 51 23863
* 24131 24132
= 24133 1
+ 1 23868
+ 51 24135
+ 24129 24136
+ 5 23870
+ 51 24138
+ 24132 24139
= 24140 1
+ 23859 24136
+ 51 24142
+ 23863 24139
+ 51 24144
= 24145 302
= 24144 1
+ 23655 24136
+ 1 24148
+ 410 24139
+ 5 24150
= 24151 8
= 24150 1
+ 23655 24135
+ 51 24154
+ 410 24138
+ 51 24156
= 24157 302
= 24156 1
spec 23892 23868 23893
subst 24159 23886 23668 23897 24160
refl 24155
law 24162
subst 24158 24154 23668 24161 24163
spec 23728 24135 23735
subst 24153 24155 23696 24164 24165
refl 24149
law 24167
subst 24152 24148 23696 24166 24168
spec 23899 24136 23900
subst 24147 24149 23697 24169 24170
subst 24147 23697 23670 23698 24171
refl 24143
law 24173
subst 24146 24142 23670 24172 24174
+ 24132 1
+ 51 23898
= 24176 24177
spec 3534 23859 3535
spec 24178 24136 24179
subst 24141 24143 23671 24175 24180
* 51 24129
* 302 24129
+ 24182 24183
* 51 24132
* 3530 24132
+ 24185 24186
= 24187 1
+ 24129 24183
+ 24132 24186
= 24190 24176
= 24186 1
+ 1 23664
+ 24129 24193
+ 5 23681
+ 24132 24195
= 24196 1
+ 23859 24193
+ 51 24198
+ 23863 24195
+ 51 24200
= 24201 302
= 24200 1
+ 23655 24193
+ 1 24204
+ 410 24195
+ 5 24206
= 24207 8
spec 23892 23664 23893
refl 24205
law 24210
subst 24208 24204 23868 24209 24211
spec 23899 24193 23900
subst 24203 24205 24135 24212 24213
refl 24199
law 24215
subst 24202 24198 24135 24214 24216
spec 24178 24193 24179
subst 24197 24199 24136 24217 24218
* 1 24129
+ 24182 24220
* 5 24132
+ 24185 24222
= 24223 1
+ 24129 24220
+ 24132 24222
= 24226 24176
= 24222 1
+ 52 23941
+ 14412 23943
= 24230 1
+ 1 23941
+ 5 23943
= 24233 8
refl 24232
law 24235
subst 24234 23941 23664 23950 24236
+ 1 23943
= 24230 24238
refl 24229
law 24240
subst 24239 52 1 13965 24241
subst 24231 24232 24193 24237 24242
spec 20519 23859 20520
subst 24228 24229 24193 24243 24244
refl 24225
law 24246
subst 24227 24220 24193 24245 24247
+ 1 24222
= 24223 24249
= 24185 1
+ 22450 23982
+ 22450 23984
= 24253 1
+ 51 23982
+ 51 23984
= 24256 302
refl 24255
law 24258
subst 24257 23982 23859 24011 24259
= 24253 24015
refl 24252
law 24262
subst 24261 22450 51 22465 24263
subst 24254 24255 24129 24260 24264
spec 22472 23859 22473
subst 24251 24252 24129 24265 24266
refl 24221
law 24268
subst 24250 24182 24129 24267 24269
subst 24224 24225 24194 24248 24270
spec 10940 24129 24038
subst 24192 24221 24194 24271 24272
subst 24192 24194 24136 24219 24273
refl 24189
law 24275
subst 24191 24183 24136 24274 24276
+ 1 24186
= 24187 24278
refl 24184
law 24280
subst 24279 24182 24129 24267 24281
subst 24188 24189 24137 24277 24282
* 24131 1
+ 55 10938
= 24284 24285
spec 10941 302 10942
spec 24286 24129 24287
subst 24134 24184 24137 24283 24288
subst 24134 24137 23671 24181 24289
* 193 1
s 24291
* 24128 24292
* 24131 23661
= 24294 24284
= 23661 1
+ 23859 51
+ 23863 51
= 24298 1
+ 51 23655
+ 1 24300
spec 21817 23655 21819
+ 23655 51
+ 1 24303
+ 410 51
+ 5 24305
= 24306 8
= 23726 24063
spec 15 23655 3190
spec 24308 51 24309
refl 24304
law 24311
subst 24307 24303 24300 24310 24312
spec 23899 51 23900
subst 24299 24304 24301 24313 24314
subst 24299 24301 24129 24302 24315
s 23859
= 1 24298
+ 23859 0
s 24319
+ 23863 0
s 24321
= 24322 193
add0 23859
law 24324
refl 24320
law 24326
subst 24323 24319 23859 24325 24327
addS 23859 0
law 24329
subst 24299 24320 24317 24328 24330
refl 24297
law 24332
subst 24318 24297 24317 24331 24333
= 23661 193
= 23660 1
* 302 1
* 3530 5
= 24338 1
+ 55 23655
+ 233 410
= 24341 24063
refl 24340
law 24343
subst 24342 55 1 13067 24344
spec 10940 1 24038
subst 24339 24340 23859 24345 24346
= 23660 64
refl 24291
law 24349
subst 24348 193 302 22927 24350
subst 24336 24337 23859 24347 24351
refl 24292
law 24353
subst 24335 24291 23859 24352 24354
subst 24296 24317 24297 24334 24355
subst 24296 24297 24129 24316 24356
refl 24293
law 24358
subst 24295 24292 24129 24357 24359
* 1 23661
= 23662 24361
s 193
= 17473 1
+ 302 51
+ 3530 51
= 24366 1
+ 51 22911
+ 51 22883
= 24369 302
refl 24368
law 24371
subst 24370 22911 302 22913 24372
spec 3533 51 22907
subst 24367 24368 24128 24373 24374
s 302
= 1 24366
+ 302 0
s 24378
+ 3530 0
s 24380
= 24381 193
add0 302
law 24383
refl 24379
law 24385
subst 24382 24378 302 24384 24386
addS 302 0
law 24388
subst 24367 24379 24376 24387 24389
refl 24365
law 24391
subst 24377 24365 24376 24390 24392
= 17473 193
refl 24363
law 24395
subst 24394 193 302 22927 24396
subst 24364 24376 24365 24393 24397
subst 24364 24365 24128 24375 24398
* 24363 24292
refl 24400
law 24401
subst 24362 24363 24128 24399 24402
subst 23663 24293 24130 24360 24403
subst 23663 24130 23671 24290 24404
subst 23663 23671 23674 24127 24405
subst 23658 193 5 23659 24406
mp 23651 23652 24407
intro 24408
mp 23648 3190 24409
intro 24410
gen 24411
mp 196 23642 24412
intro 24413
dne 24414
intro 24415
gen 24416
mp 418 23640 24417
intro 24418
spec 14782 1 14783
mp 315 24420 3190
mp 7727 24421 7769
intro 24422
mp 192 7781 24423
intro 24424
gen 24425
mp 409 24419 24426
intro 24427
imp 396 89
all 24429
= 19127 17
imp 24431 89
all 24432
imp 24433 89
imp 24434 89
imp 687 24435
imp 24436 89
imp 24437 89
all 24438
imp 24439 89
* 193 5
spec 386 24441 3190
spec 24440 17 24442
imp 695 89
all 24444
imp 24445 89
spec 24444 1 3190
imp 19134 695
* 452 1
+ 24449 5
= 24450 583
imp 24451 89
all 24452
imp 24453 89
imp 24454 89
imp 16966 24455
imp 24456 89
imp 24457 16975
all 24458
= 389 590
imp 24460 89
all 24461
imp 24462 89
imp 24463 89
imp 257 24464
imp 24465 89
= 590 259
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
imp 257 24471
imp 24472 89
imp 24466 24473
all 24474
all 24475
spec 400 112 3190
spec 24476 17 24477
spec 24459 5 24478
spec 24448 1 24479
mp 396 24480 3190
mp 266 24447 24481
intro 24482
mp 24446 3190 24483
intro 24484
gen 24485
mp 24430 24443 24486
intro 24487
dne 24488
gen 24489
gen 24490
gen 24491
mp 407 24428 24492
intro 24493
mp 395 3190 19273
intro 24495
dne 24496
mp 257 3190 24497
mp 393 3190 3190
intro 24499
intro 24500
mp 395 3190 24501
intro 24502
dne 24503
spec 535 1 3190
= 1 19286
subst 24506 389 127 3190 19294
subst 6819 389 259 19295 24507
mp 260 24505 24508
intro 24509
mp 537 3190 24510
intro 24511
gen 24512
mp 392 24504 24513
intro 24514
dne 24515
mp 263 24498 24516
intro 24517
intro 24518
gen 24519
gen 24520
gen 24521
gen 24522
mp 401 24494 24523
intro 24524
= 375 168
imp 24526 89
all 24527
imp 24528 89
imp 24529 89
imp 373 24530
imp 24531 89
imp 24532 89
all 24533
imp 24534 89
imp 385 24535
all 24536
= 7 168
imp 24538 89
all 24539
imp 24540 89
+ 1337 5
= 24542 0
imp 24543 89
all 24544
imp 24545 89
imp 24546 89
imp 24541 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
ind 385
+ 58 0
= 24554 0
imp 24555 89
all 24556
imp 24557 89
imp 24558 89
imp 306 24559
imp 24560 89
spec 24550 0 3190
mp 306 3190 22854
* 193 0
+ 24564 0
= 24565 0
spec 24556 0 3190
* 6 0
+ 24568 0
= 24569 1
mul0 193
law 24571
add0 24564
law 24573
subst 24570 24564 0 24572 24574
mp 24566 24567 24575
intro 24576
mp 24558 24563 24577
intro 24578
mp 24561 24562 24579
intro 24580
mp 24552 24553 24581
+ 642 5
= 24583 369
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
imp 9456 24588
imp 24589 89
imp 24590 89
all 24591
imp 24592 89
mp 379 3190 3190
intro 24594
intro 24595
mp 381 3190 24596
intro 24597
dne 24598
+ 9692 5
= 24600 632
imp 24601 89
all 24602
imp 24603 89
imp 24604 89
imp 22058 24605
imp 24606 89
imp 24607 89
all 24608
imp 24609 89
= 6 369
imp 24611 89
= 8526 632
imp 24613 89
all 24614
imp 24615 89
+ 642 168
= 24617 369
imp 24618 89
all 24619
imp 24620 89
imp 24621 89
imp 24616 24622
imp 24623 89
spec 24608 6 3190
imp 22882 89
imp 24626 8596
imp 13991 24627
spec 210 6 3190
spec 24628 369 24629
mp 18480 24630 3190
mp 24612 24631 3190
mp 24616 3190 24632
+ 374 6
= 24634 168
spec 24619 1 3190
+ 639 168
= 24637 1
s 375
s 19316
= 24640 193
refl 24639
law 24642
subst 24641 375 17 3190 24643
addS 374 5
law 24645
subst 24638 24639 168 24644 24646
mp 24635 24636 24647
intro 24648
mp 24621 24633 24649
intro 24650
mp 24624 24625 24651
intro 24652
mp 24610 3190 24653
intro 24654
+ 642 0
= 24656 369
imp 24657 89
all 24658
imp 24659 89
imp 24660 89
imp 15903 24661
imp 24662 89
spec 24608 0 3190
spec 306 112 3190
mp 15903 3190 24665
* 369 193
+ 24667 0
= 24668 168
spec 24658 193 3190
+ 19719 0
= 24671 1
+ 374 369
= 19564 1
+ 64 1
+ 64 168
= 24675 24676
= 1 632
= 1 168
refl 6
law 24680
subst 24679 6 369 3190 24681
refl 369
law 24683
subst 24678 369 6 24682 24684
+ 58 6
refl 24686
law 24687
subst 24677 6 369 24685 24688
subst 24674 24634 168 24647 24689
mulS 369 1
law 24691
add0 24667
law 24693
subst 24672 24667 24673 24692 24694
subst 24672 24673 168 24690 24695
mp 24669 24670 24696
intro 24697
mp 24660 24666 24698
intro 24699
mp 24663 24664 24700
intro 24701
mp 24610 3190 24702
intro 24703
mp 24612 24655 24704
intro 24705
dne 24706
mp 24610 3190 24707
intro 24708
gen 24709
mp 378 24599 24710
intro 24711
dne 24712
intro 24713
mp 381 3190 19455
intro 24715
dne 24716
mp 373 24714 24717
mp 24593 3190 24718
intro 24719
gen 24720
mp 384 3190 24721
intro 24722
dne 24723
intro 24724
gen 24725
mp 24537 24582 24726
gen 24727
mp 387 24525 24728
intro 24729
imp 8601 354
imp 315 24731
all 24732
imp 24733 358
imp 24734 89
imp 24735 89
imp 315 24736
imp 24737 89
imp 24738 89
all 24739
imp 24740 89
imp 366 24741
all 24742
imp 7700 354
imp 315 24744
all 24745
imp 24746 200
imp 24747 89
imp 24748 89
imp 315 24749
imp 24750 89
imp 24751 89
all 24752
imp 24753 89
ind 366
= 59 168
imp 24756 89
all 24757
imp 24758 89
imp 7700 24759
imp 315 24760
all 24761
imp 102 89
imp 24762 24763
imp 24764 89
imp 24765 89
imp 306 24766
imp 24767 89
spec 24752 193 3190
= 302 0
imp 24770 89
all 24771
imp 24772 89
spec 181 0 3190
imp 108 315
imp 311 24775
all 24776
spec 125 51 3190
spec 24777 1 24778
spec 24776 0 24779
mp 315 24780 3190
mp 7700 24781 3190
mp 24773 24774 24782
intro 24783
dne 24784
intro 24785
intro 24786
gen 24787
mp 24762 3190 24788
mp 102 24789 19109
intro 24790
mp 24765 24563 24791
intro 24792
mp 24768 24769 24793
intro 24794
mp 24754 24755 24795
= 8 632
imp 24797 89
all 24798
imp 24799 89
imp 24800 354
imp 315 24801
all 24802
imp 706 89
imp 24803 24804
imp 24805 89
imp 24806 89
imp 315 24807
imp 24808 89
imp 24809 89
all 24810
imp 24811 89
* 5 168
= 302 24813
imp 24814 89
all 24815
imp 24816 89
* 17 369
= 59 24818
imp 24819 89
all 24820
imp 24821 89
imp 8601 24822
imp 315 24823
all 24824
= 113 24813
imp 24826 89
all 24827
imp 24828 89
imp 24829 89
imp 24825 24830
imp 24831 89
imp 24832 89
imp 24817 24833
imp 24834 89
spec 24810 24105 3190
= 302 168
imp 24837 89
all 24838
imp 24839 89
spec 322 1 3190
spec 321 6 24841
mp 315 24842 3190
spec 306 5 3190
mp 24840 24843 24844
mp 24817 3190 24845
imp 24679 89
= 70 112
imp 24848 89
all 24849
imp 24850 89
= 70 148
imp 24852 89
all 24853
imp 24854 89
imp 24851 24855
spec 335 1 3190
spec 334 5 24857
spec 24856 168 24858
imp 434 487
imp 315 24860
spec 24861 1 3190
mp 315 24862 3190
spec 337 17 22176
spec 209 168 19807
mp 8601 24865 3190
mp 24847 24866 3190
mp 373 24864 24867
mp 350 24863 24868
mp 354 24859 24869
mp 24822 3190 24870
intro 24871
= 64 24813
spec 24820 5 3190
= 12613 24818
subst 6907 1 168 3190 7019
* 1 369
= 374 24877
spec 66 168 3190
spec 24878 5 24879
subst 24875 168 1 24876 24880
mp 24873 24874 24881
intro 24882
mp 24822 3190 24883
intro 24884
mp 24847 24872 24885
intro 24886
dne 24887
intro 24888
intro 24889
gen 24890
mp 24825 3190 24891
= 8 24813
imp 24893 89
all 24894
imp 24895 89
spec 18276 1 18277
spec 19954 24105 24897
mp 121 24898 3190
spec 345 1 3190
spec 344 6 24900
mp 24840 24901 24844
mp 24896 24899 24902
mp 24829 24892 24903
intro 24904
mp 24832 24846 24905
intro 24906
mp 24835 24836 24907
intro 24908
intro 24909
mp 121 3190 3190
intro 24911
intro 24912
mp 359 3190 24913
intro 24914
dne 24915
mp 121 24910 24916
intro 24917
mp 357 3190 3190
intro 24919
intro 24920
mp 359 3190 24921
intro 24922
dne 24923
mp 357 24918 24924
intro 24925
mp 360 3190 3190
intro 24927
intro 24928
mp 362 3190 24929
intro 24930
dne 24931
mp 360 24926 24932
intro 24933
mp 362 3190 18445
intro 24935
dne 24936
mp 315 24934 24937
intro 24938
mp 363 24939 3190
mp 24812 3190 24940
intro 24941
gen 24942
mp 365 3190 24943
intro 24944
dne 24945
intro 24946
gen 24947
mp 24743 24796 24948
gen 24949
mp 368 24730 24950
intro 24951
+ 20459 1
= 24953 69
imp 24954 89
all 24955
imp 24956 89
= 25 20459
imp 24958 89
all 24959
imp 24960 89
= 113 21203
imp 24962 89
all 24963
imp 24964 89
+ 21203 1
= 24966 5
imp 24967 89
all 24968
imp 24969 89
imp 24970 121
imp 24965 24971
spec 19955 14412 19956
spec 24972 59 24973
= 5 14412
spec 19810 14412 19811
= 1 20459
refl 14412
law 24978
subst 24977 14412 5 20477 24979
mp 24975 24976 24980
mp 24961 24974 24981
= 24966 148
imp 24983 89
all 24984
imp 24985 89
imp 315 24986
imp 9250 24987
= 147 21214
imp 24989 89
all 24990
imp 24991 89
imp 108 24992
imp 9306 24993
all 24994
+ 10883 1
= 24996 148
imp 24997 89
all 24998
imp 24999 89
imp 108 25000
imp 2652 25001
all 25002
all 25003
spec 157 5 3190
spec 25004 5 25005
spec 24995 51 25006
spec 24988 1 25007
mp 14233 25008 18474
mp 315 25009 3190
mp 24957 24982 25010
intro 25011
gen 25012
gen 25013
mp 346 24952 25014
intro 25015
+ 22885 1
= 25017 22883
imp 25018 89
all 25019
imp 25020 89
= 11013 18
imp 25022 89
all 25023
imp 25024 89
imp 25025 7299
all 25026
spec 166 5 3190
spec 25027 1 25028
spec 164 51 25029
= 169 22883
imp 25031 89
all 25032
imp 25033 89
= 25017 168
imp 25035 89
all 25036
imp 25037 89
+ 4984 1
= 25039 369
imp 25040 89
all 25041
imp 25042 89
= 25039 5
imp 25044 89
all 25045
imp 25046 89
imp 13991 25047
imp 25043 25048
+ 3002 1
= 25050 17
imp 25051 89
all 25052
imp 25053 89
= 25050 5
imp 25055 89
all 25056
imp 25057 89
imp 108 25058
imp 25054 25059
all 25060
spec 125 22883 3190
spec 25061 6 25062
spec 25049 22911 25063
= 22883 6
imp 22887 25047
spec 110 22883 3190
spec 25066 6 25067
subst 24679 6 3530 22900 24681
subst 22887 3530 6 25069 22884
mp 25065 25068 25070
mp 25038 25064 25071
= 7 22883
imp 25073 89
all 25074
imp 25075 89
= 736 168
imp 25077 89
all 25078
imp 25079 89
imp 186 13991
imp 25080 25081
spec 13996 193 13997
spec 25082 22911 25083
mp 173 25084 3190
= 193 22911
imp 22910 186
spec 110 193 3190
spec 25087 22911 25088
subst 22914 22911 302 22913 22925
subst 22910 302 22911 25090 22927
mp 25086 25089 25091
mp 25076 25085 25092
mp 25034 25072 25093
mp 25021 25030 25094
intro 25095
gen 25096
gen 25097
mp 339 25016 25098
intro 25099
= 6905 419
imp 25101 89
all 25102
imp 25103 89
* 112 64
= 25105 69
spec 25102 64 3190
* 127 12515
= 25108 1
* 324 5
* 21214 17
= 25111 12613
refl 25110
law 25113
subst 25112 324 17 3190 25114
= 1 25111
spec 12304 1 12305
spec 21249 5 25117
subst 25116 25110 25105 25118 25114
subst 25109 25110 69 25115 25119
mp 25106 25107 25120
intro 25121
mp 25104 3190 25122
intro 25123
gen 25124
mp 327 3190 25125
intro 25126
dne 25127
intro 25128
gen 25129
gen 25130
gen 25131
mp 336 25100 25132
intro 25133
+ 22450 1
= 25135 69
imp 25136 89
all 25137
imp 25138 89
= 302 22450
imp 25140 89
all 25141
imp 25142 89
= 25135 5
imp 25144 89
all 25145
imp 25146 89
imp 25147 315
imp 25143 25148
spec 24777 22450 24778
spec 25149 59 25150
= 51 22450
= 51 1
imp 25153 315
spec 110 51 3190
spec 25154 22450 25155
= 1 22450
refl 22450
law 25158
subst 25157 22450 51 22465 25159
mp 25152 25156 25160
mp 25143 25151 25161
= 25135 148
imp 25163 89
all 25164
imp 25165 89
imp 315 25166
imp 564 25167
= 20012 21214
imp 25169 89
all 25170
imp 25171 89
imp 108 25172
imp 430 25173
all 25174
spec 20027 5 20028
spec 25175 51 25176
spec 25168 1 25177
mp 311 25178 3190
mp 315 25179 3190
mp 25139 25162 25180
intro 25181
intro 25182
gen 25183
gen 25184
mp 323 25134 25185
intro 25186
imp 97 306
spec 175 0 3190
spec 25188 1 25189
mp 97 25190 7733
gen 25191
mp 307 25187 25192
intro 25193
= 51 240
imp 25195 89
all 25196
imp 25197 89
imp 25198 89
imp 238 25199
imp 25200 89
= 51 259
imp 25202 89
all 25203
imp 25204 89
imp 25205 89
imp 257 25206
imp 25207 89
= 51 278
imp 25209 89
all 25210
imp 25211 89
imp 25212 89
imp 276 25213
imp 25214 89
imp 25208 25215
imp 251 25216
all 25217
all 25218
imp 25201 89
imp 25219 25220
imp 25221 89
imp 25222 89
imp 25201 25223
imp 25224 89
imp 25225 89
all 25226
imp 25227 89
spec 299 51 3190
s 22450
= 232 25230
imp 25231 89
all 25232
imp 25233 89
* 1 25230
+ 25235 51
= 51 25236
imp 25237 89
all 25238
imp 25239 89
imp 25240 89
imp 25234 25241
imp 25242 89
* 168 51
s 25244
= 7 25245
imp 25246 89
all 25247
imp 25248 89
* 1 25245
+ 25250 5
= 51 25251
imp 25252 89
all 25253
imp 25254 89
imp 25255 89
imp 25249 25256
imp 25257 89
* 270 51
s 25259
= 269 25260
imp 25261 89
all 25262
imp 25263 89
* 1 25260
+ 25265 267
= 51 25266
imp 25267 89
all 25268
imp 25269 89
imp 25270 89
imp 25264 25271
imp 25272 89
imp 25258 25273
imp 251 25274
all 25275
all 25276
imp 25243 89
imp 25277 25278
imp 25279 89
imp 25280 89
imp 25243 25281
imp 25282 89
spec 25226 51 3190
+ 231 0
= 25285 25230
spec 25232 0 3190
= 25285 1
+ 51 51
= 1 25230
= 25230 1
= 1 25289
= 25289 1
+ 51 0
s 25294
= 25295 193
refl 25295
law 25297
subst 25296 25294 51 9463 25298
addS 51 0
law 25300
subst 25293 25295 231 25299 25301
refl 25289
law 25303
subst 25292 25289 231 25302 25304
= 25230 193
refl 25230
law 25307
subst 25306 22450 51 22465 25308
subst 25291 231 25289 25305 25309
subst 25290 25230 25289 25310 25308
+ 25289 0
add0 25289
law 25313
= 25285 14037
refl 25285
law 25316
subst 25315 231 25289 25305 25317
subst 25288 25312 25289 25314 25318
subst 25288 25289 25230 25311 25319
mp 25286 25287 25320
intro 25321
mp 25234 3190 25322
* 0 25230
+ 25324 51
= 51 25325
spec 25238 0 3190
= 1 25325
= 25325 1
+ 0 51
spec 3 51 3190
= 25325 22911
= 25324 1
* 0 25289
spec 49 25289 3190
= 25324 48
refl 25324
law 25337
subst 25336 25230 25289 25310 25338
subst 25333 25334 0 25335 25339
refl 25325
law 25341
subst 25332 25324 0 25340 25342
subst 25329 25330 51 25331 25343
subst 25328 25325 51 25344 25342
mp 25326 25327 25345
intro 25346
mp 25240 25323 25347
intro 25348
mp 25243 3190 25349
mp 25277 3190 18523
mp 25243 25351 25349
intro 25352
mp 25280 25350 25353
intro 25354
mp 25283 25284 25355
intro 25356
mp 25228 25229 25357
intro 25358
mp 301 25194 25359
intro 25360
imp 117 89
= 221 220
* 112 193
= 220 25364
imp 25365 8641
imp 1586 25366
= 25364 221
imp 25368 891
imp 7299 25369
all 25370
spec 226 5 3190
spec 25371 17 25372
spec 25367 1 25373
imp 24804 434
spec 206 17 3190
spec 25375 5 25376
mp 25362 25377 3190
mp 446 25374 25378
* 112 6
= 1 25380
refl 220
law 25382
subst 25381 220 221 3190 25383
mp 25363 25379 25384
subst 5820 5 17 25385 5979
mp 37 3190 25386
intro 25387
= 25364 220
imp 25389 2993
imp 132 25390
* 127 193
= 25392 221
= 127 5
imp 25393 25394
imp 6194 25395
all 25396
spec 226 17 3190
spec 25397 5 25398
spec 25391 1 25399
mp 117 25400 3190
mp 222 25401 3190
mp 37 3190 25402
intro 25403
mp 25362 25388 25404
intro 25405
dne 25406
intro 25407
gen 25408
gen 25409
gen 25410
mp 230 25361 25411
intro 25412
= 24105 0
= 127 128
= 1 3543
refl 14270
law 25417
subst 25416 14270 112 21352 25418
subst 25415 0 1 7769 25419
subst 5309 113 17 3190 25420
intro 25421
= 24675 0
= 12602 0
imp 25424 191
spec 218 64 3190
spec 25425 1 25426
+ 12515 5
= 25428 1
= 1 24813
mulS 1 5
law 25431
refl 24105
law 25433
subst 25430 24105 24675 25432 25434
subst 25429 24105 0 3190 25435
mp 25423 25427 25436
mp 191 25422 25437
intro 25438
+ 25380 24105
+ 25380 0
= 25440 25441
+ 1 24813
= 25443 14037
= 24813 0
imp 25444 25445
+ 1 24818
= 25447 13
= 24818 5
imp 25448 25449
all 25450
spec 46 24105 3190
spec 25451 0 25452
spec 25446 25380 25453
* 127 168
+ 25455 24813
= 25456 1
* 113 6
* 3519 168
= 25459 1
* 17 6
* 112 168
= 25462 1
+ 25455 0
= 1 25464
add0 25380
law 25466
refl 25441
law 25468
subst 25465 25441 25380 25467 25469
= 1 25455
refl 25380
law 25472
subst 25471 25380 25461 3190 25473
subst 25463 25380 25441 25470 25474
* 1 168
= 25459 25476
refl 25458
law 25478
subst 25477 113 17 3190 25479
subst 25460 25461 25441 25475 25480
+ 11804 112
+ 64 25482
+ 1 25483
= 1 25459
* 3126 3530
* 3449 6090
= 25487 1
+ 1 64
+ 25489 25482
+ 23139 1
+ 5 12602
= 25491 25492
spec 22 64 20407
spec 25493 25482 25494
* 1 3530
* 112 3530
+ 25496 25497
* 5 6090
* 127 6090
+ 25499 25500
= 25501 1
+ 25489 25497
+ 23139 25500
= 25504 25491
= 25500 1
+ 112 11804
spec 5237 11804 5238
+ 21203 148
* 127 51
+ 25510 146
= 25511 1
+ 112 148
+ 127 146
= 25514 128
refl 25513
law 25516
subst 25515 148 11804 21722 25517
= 25511 23449
spec 53 112 3190
refl 25509
law 25521
subst 25519 21203 112 25520 25522
subst 25512 25513 25507 25518 25523
* 127 302
+ 25510 6905
= 25525 25526
spec 23217 51 23218
spec 25527 5 25528
subst 25506 25509 25507 25524 25529
subst 25506 25507 25482 25508 25530
refl 25503
law 25532
subst 25505 25497 25482 25531 25533
+ 1 25500
= 25501 25535
= 25499 1
+ 52 64
+ 14412 12515
+ 1 12515
= 25539 25540
refl 25538
law 25542
subst 25541 52 1 13965 25543
spec 20519 5 20520
subst 25537 25538 25489 25544 25545
refl 25498
law 25547
subst 25536 25496 25489 25546 25548
subst 25502 25503 25490 25534 25549
* 3449 1
+ 59 6905
= 25551 25552
spec 79 112 20530
spec 25553 3530 25554
subst 25488 25498 25490 25550 25555
subst 25488 25490 25484 25495 25556
* 3126 6
* 3449 168
= 25559 25551
refl 25558
law 25561
subst 25560 6 3530 22900 25562
spec 5237 1 5238
subst 25477 113 3126 25564 25479
subst 25460 25558 25486 25563 25565
subst 25460 25486 25484 25557 25566
subst 25485 25458 25484 25567 25479
+ 25482 25489
+ 11851 127
+ 25570 23139
= 25571 1
+ 64 112
+ 1 25573
+ 11804 25574
+ 12515 127
+ 5 25576
+ 11851 25577
= 25578 1
+ 11804 25573
+ 1 25580
+ 11851 25576
+ 5 25582
= 25583 8
+ 11851 12602
+ 12515 22328
= 25585 25586
spec 23341 64 23342
spec 25587 112 25588
refl 25581
law 25590
subst 25584 25580 25483 25589 25591
spec 23341 1 23342
spec 22330 25573 25593
subst 25579 25581 25484 25592 25594
+ 112 25489
+ 11804 25596
+ 127 23139
+ 11851 25598
= 25599 22328
= 25598 1
+ 112 64
+ 1 25602
+ 127 12515
+ 5 25604
= 25605 8
spec 5237 64 5238
refl 25603
law 25608
subst 25606 25602 25573 25607 25609
spec 20827 64 20828
subst 25601 25603 25574 25610 25611
refl 25597
law 25613
subst 25600 25596 25574 25612 25614
+ 25570 1
+ 11851 128
= 25616 25617
+ 11806 5
+ 25619 1
= 25620 23337
all 25621
spec 23 11804 3190
spec 25622 112 25623
spec 25618 25489 25624
subst 25572 25597 25575 25615 25625
subst 25572 25575 25484 25595 25626
+ 25482 24105
+ 25570 24813
= 25629 25616
= 24813 1
= 24813 59
subst 25632 6 3530 22900 25434
subst 25631 25496 25489 25546 25633
refl 25628
law 25635
subst 25630 24105 25489 25634 25636
= 25456 25443
= 25455 1
= 25455 6905
subst 25640 6 3530 22900 25473
subst 25639 25497 25482 25531 25641
refl 25440
law 25643
subst 25638 25380 25482 25642 25644
subst 25457 25628 25569 25637 25645
subst 25457 25569 25484 25627 25646
subst 25457 25484 25458 25568 25647
subst 25457 25458 25441 25481 25648
mp 25442 25454 25649
mp 25414 25439 25650
mp 2993 3190 25651
intro 25652
gen 25653
mp 116 3190 25654
intro 25655
dne 25656
intro 25657
intro 25658
gen 25659
gen 25660
gen 25661
mp 227 25413 25662
intro 25663
+ 5 193
= 25665 0
= 193 0
imp 25666 25667
imp 217 25668
all 25669
= 14037 0
imp 25671 1964
ind 217
mp 25672 25673 13981
= 9 0
nz 8
law 25676
s 18
= 25678 1
+ 17 6
= 1 25680
addS 5 1
law 25682
refl 25665
law 25684
subst 25681 25665 9 25683 25685
subst 25679 25665 0 3190 25686
mp 25675 25677 25687
intro 25688
dne 25689
intro 25690
intro 25691
gen 25692
mp 25670 25674 25693
gen 25694
mp 219 25664 25695
intro 25696
spec 17454 1 17455
mp 108 25698 3190
mp 187 25699 3190
mp 186 13999 25700
mp 204 25701 3190
mp 13986 13987 25702
intro 25703
dne 25704
intro 25705
intro 25706
gen 25707
gen 25708
mp 215 25697 25709
intro 25710
spec 1579 1 3190
= 3473 1
= 1 133
refl 135
law 25715
subst 25714 135 17 3190 25716
subst 3458 17 135 25717 3460
= 3473 128
+ 51 3126
+ 112 193
+ 127 6
= 1 25722
= 25722 1
+ 112 302
+ 127 3530
= 25726 1
+ 51 113
= 3520 302
refl 25728
law 25730
subst 25729 113 3126 25564 25731
+ 127 302
= 25733 5244
spec 20818 51 20819
spec 25734 1 25735
subst 25727 25728 25720 25732 25736
= 25722 128
refl 25721
law 25739
subst 25738 193 302 22927 25740
subst 25724 25725 25720 25737 25741
subst 25723 25721 25720 25742 25740
= 3516 1
spec 5245 1 5246
subst 25744 25728 25720 25732 25745
= 3473 13
refl 736
law 25748
subst 25747 369 5231 21362 25749
subst 25713 6093 25720 25746 25750
subst 25713 25720 25721 25743 25751
subst 25719 193 5 23659 25752
subst 25713 135 17 25718 25753
mp 1540 25712 25754
intro 25755
mp 1581 3190 25756
intro 25757
gen 25758
mp 196 7782 25759
intro 25760
dne 25761
mp 1543 3190 25762
intro 25763
= 112 113
= 1 14270
refl 14262
law 25767
subst 25766 14262 17 23287 25768
subst 25765 0 1 7769 25769
subst 7130 25 5 3190 25770
mp 37 3190 25771
intro 25772
dne 25773
mp 1543 3190 25774
intro 25775
mp 192 25764 25776
intro 25777
dne 25778
mp 1543 3190 25779
intro 25780
gen 25781
mp 107 3190 25782
intro 25783
dne 25784
intro 25785
intro 25786
gen 25787
gen 25788
mp 211 25711 25789
intro 25790
imp 1377 8535
all 25792
imp 206 25793
all 25794
imp 97 89
imp 25796 7700
all 25797
ind 206
mp 97 3190 7733
intro 25800
dne 25801
intro 25802
gen 25803
mp 25798 25799 25804
spec 175 1 3190
spec 174 17 25806
spec 25375 1 3190
= 633 6
imp 25809 89
all 25810
imp 25811 89
imp 706 25812
spec 175 17 3190
spec 25813 1 25814
mp 121 25815 3190
subst 8647 193 5 23659 25816
mp 1543 3190 25817
intro 25818
mp 358 25808 25819
mp 350 25807 25820
subst 24800 193 5 23659 25821
mp 7588 3190 25822
intro 25823
gen 25824
mp 196 7782 25825
intro 25826
dne 25827
mp 8535 3190 25828
intro 25829
spec 97 6 3190
subst 8601 0 1 7769 25831
mp 8535 3190 25832
intro 25833
mp 192 25830 25834
intro 25835
dne 25836
intro 25837
gen 25838
intro 25839
gen 25840
mp 25795 25805 25841
mp 207 25791 25842
intro 25843
imp 25667 89
= 6 193
imp 25846 89
all 25847
imp 25848 89
imp 25845 25849
imp 198 25850
all 25851
imp 1964 89
= 0 193
imp 25854 89
all 25855
imp 25856 89
imp 25853 25857
ind 198
mp 1964 3190 7736
intro 25860
dne 25861
intro 25862
mp 25858 25859 25863
= 193 193
spec 25847 1 3190
refl 193
law 25867
mp 25865 25866 25868
intro 25869
intro 25870
intro 25871
gen 25872
mp 25852 25864 25873
mp 199 25844 25874
intro 25875
spec 110 1 3190
spec 109 5 25877
subst 5820 5 1 3190 5979
mp 6907 25878 25879
mp 204 14000 25880
mp 13986 13987 25881
intro 25882
intro 25883
gen 25884
gen 25885
mp 190 25876 25886
intro 25887
nz 1
law 25889
= 25665 14045
+ 1 6
= 25892 14037
= 6 0
imp 25893 25894
+ 1 168
= 25896 13
= 168 5
imp 25897 25898
all 25899
spec 46 193 3190
spec 25900 0 25901
spec 25895 5 25902
= 25680 1
= 1 14262
refl 14045
law 25906
subst 25905 14045 5 14407 25907
subst 22868 5 14045 25908 3190
+ 17 3530
= 25910 1
spec 3485 1 3491
subst 25911 3532 22865 22875 25912
= 25680 25
subst 25914 193 302 22927 25685
subst 25904 21816 22865 25913 25915
subst 25904 22865 7 22905 25916
subst 25904 7 14045 25909 25917
mp 25891 25903 25918
mp 25667 25890 25919
mp 89 3190 25920
intro 25921
gen 25922
mp 179 3190 25923
intro 25924
dne 25925
intro 25926
gen 25927
mp 182 25888 25928
intro 25929
spec 25078 1 3190
+ 369 5
= 25932 193
subst 7427 25 5 3190 7435
subst 5820 5 25 25934 5979
= 25932 1
+ 51 42
s 25
s 135
= 1 25939
= 25939 1
+ 42 51
+ 5 112
+ 25943 51
= 25944 1
+ 1 6090
spec 21817 17 21819
+ 1 22885
+ 5 4984
= 25949 8
refl 25948
law 25951
subst 25950 22885 6090 23282 25952
+ 25943 1
= 25954 3487
spec 22 17 20407
spec 25955 51 25956
subst 25945 25948 25946 25953 25957
subst 25945 25946 25937 25947 25958
s 42
= 1 25944
+ 42 0
s 25962
+ 25943 0
s 25964
= 25965 193
add0 42
law 25967
refl 25963
law 25969
subst 25966 25962 42 25968 25970
addS 42 0
law 25972
subst 25945 25963 25960 25971 25973
refl 25942
law 25975
subst 25961 25942 25960 25974 25976
= 25939 193
spec 18282 1 18283
refl 25938
law 25980
subst 25978 25 42 25979 25981
subst 25941 25960 25942 25977 25982
subst 25941 25942 25937 25959 25983
subst 25940 25938 25937 25984 25981
+ 5231 5
= 25986 1
+ 51 135
= 25988 302
refl 3484
law 25990
subst 25989 25 42 25979 25991
= 6093 25728
spec 3534 17 3535
spec 25993 1 25994
subst 25987 3484 25937 25992 25995
= 25932 13
refl 169
law 25998
subst 25997 168 6090 23297 25999
subst 25936 22876 25937 25996 26000
subst 25936 25937 25938 25985 26001
subst 25933 25 5 25935 26002
mp 170 25931 26003
intro 26004
mp 25080 3190 26005
intro 26006
gen 26007
mp 107 3190 26008
intro 26009
dne 26010
intro 26011
gen 26012
gen 26013
mp 176 25930 26014
intro 26015
spec 130 1 3190
+ 113 5
= 26018 18
= 11013 113
= 3519 112
imp 26020 26021
= 17992 8
= 3521 5
imp 26023 26024
all 26025
spec 40 113 3190
spec 26026 17 26027
spec 26022 5 26028
+ 3519 17
= 26030 1
+ 1 25943
+ 133 5
= 1 26033
= 26033 1
+ 17 127
+ 26036 5
= 26037 1
+ 5 3126
spec 32 112 20679
+ 17 3519
= 26041 25
refl 3487
law 26043
subst 26042 113 3126 25564 26044
+ 26036 1
+ 17 128
= 26046 26047
spec 3507 112 3508
spec 26048 1 26049
subst 26038 3487 26039 26045 26050
subst 26038 26039 26032 26040 26051
= 26033 13
spec 5237 5 5238
refl 159
law 26055
subst 26053 135 25943 26054 26056
subst 26035 25954 26032 26052 26057
subst 26034 159 26032 26058 26056
+ 3126 5
+ 3449 17
= 26061 1
+ 1 135
+ 5 133
= 26064 8
refl 26063
law 26066
subst 26065 135 25943 26054 26067
+ 3449 1
= 26069 20826
spec 22 112 20407
spec 26070 5 26071
subst 26062 26063 26032 26068 26072
= 26030 42
refl 26018
law 26075
subst 26074 113 3126 25564 26076
subst 26031 26060 26032 26073 26077
subst 26031 26032 159 26059 26078
subst 26031 159 18 3190 26079
mp 26019 26029 26080
mp 114 26017 26081
intro 26082
mp 132 3190 26083
intro 26084
gen 26085
mp 162 3190 26086
intro 26087
dne 26088
intro 26089
gen 26090
gen 26091
gen 26092
mp 167 26016 26093
intro 26094
+ 12308 1
= 26096 146
imp 26097 89
all 26098
imp 26099 89
+ 12310 1
= 26101 12308
imp 26102 89
all 26103
imp 26104 89
+ 11804 6905
+ 12308 26106
= 26107 146
spec 26103 26106 3190
+ 11851 64
+ 12310 26110
= 26111 10961
= 1 20268
refl 546
law 26114
subst 26113 546 127 3190 26115
subst 4150 127 546 26116 4152
* 20268 5
+ 11851 26118
+ 12310 26119
* 20268 1
= 26120 26121
= 1 3519
refl 113
law 26124
subst 26123 113 17 3190 26125
subst 3458 17 113 26126 3460
= 26120 1
+ 11804 11806
+ 12368 26129
+ 64 26130
* 546 113
* 20268 3519
= 1 26133
= 26133 1
+ 5 435
* 26136 3126
+ 17 583
* 26138 3449
= 26139 1
+ 64 11804
+ 12368 11806
+ 26141 26142
+ 12515 11851
+ 12370 11823
+ 26144 26145
= 26146 1
+ 11804 26142
+ 64 26148
+ 11851 26145
+ 12515 26150
= 26151 12602
+ 11851 20342
+ 12370 22328
= 26153 26154
spec 23341 12368 23342
spec 26155 11806 26156
refl 26149
law 26158
subst 26152 26148 26130 26157 26159
+ 26144 1
= 26161 25586
spec 13527 11804 13528
spec 26162 26142 26163
subst 26147 26149 26131 26160 26164
* 5 3126
* 435 3126
+ 26166 26167
* 17 3449
* 583 3449
+ 26169 26170
= 26171 1
+ 26141 26167
+ 26144 26170
= 26174 26161
= 26170 1
+ 12377 12308
+ 12379 12310
= 26178 1
+ 12368 12308
+ 12370 12310
= 26181 20342
refl 26180
law 26183
subst 26182 12308 11806 12313 26184
+ 1 12310
= 26178 26186
refl 26177
law 26188
subst 26187 12377 12368 12383 26189
subst 26179 26180 26142 26185 26190
* 583 8
+ 12379 10905
= 26192 26193
spec 12458 1 12459
spec 26194 112 26195
subst 26176 26177 26142 26191 26196
refl 26173
law 26198
subst 26175 26167 26142 26197 26199
+ 1 26170
= 26171 26201
= 26169 1
+ 59 11804
+ 69 11851
= 26205 23161
refl 26204
law 26207
subst 26206 59 64 12616 26208
spec 72 112 13051
subst 26203 26204 26141 26209 26210
refl 26168
law 26212
subst 26202 26166 26141 26211 26213
subst 26172 26173 26143 26200 26214
* 26138 1
+ 70 10905
= 26216 26217
spec 12650 435 12651
spec 26218 3126 26219
subst 26140 26168 26143 26215 26220
subst 26140 26143 26131 26165 26221
* 26136 113
* 26138 3519
= 26224 26216
refl 26223
law 26226
subst 26225 113 3126 25564 26227
* 1 3519
= 26133 26229
spec 10666 5 10667
refl 26132
law 26232
subst 26230 546 26136 26231 26233
subst 26135 26223 26137 26228 26234
subst 26135 26137 26131 26222 26235
subst 26134 26132 26131 26236 26233
+ 12368 11804
+ 64 26238
+ 11806 26239
+ 12370 11851
+ 12515 26241
+ 11823 26242
= 26243 1
+ 11806 26238
+ 64 26245
+ 11823 26241
+ 12515 26247
= 26248 12602
= 26247 1
+ 11806 11804
+ 12368 26251
+ 11823 11851
+ 12370 26253
= 26254 20342
+ 11823 1
+ 1 11823
= 26256 26257
spec 15 11806 3190
spec 26258 11804 26259
refl 26252
law 26261
subst 26255 26251 26129 26260 26262
+ 11823 20342
+ 12370 26256
= 26264 26265
+ 11845 8
+ 11845 1
+ 5 26268
= 26267 26269
all 26270
spec 34 11806 3190
spec 26271 12368 26272
spec 26266 11804 26273
subst 26250 26252 26130 26263 26274
refl 26246
law 26276
subst 26249 26245 26130 26275 26277
+ 11823 12602
+ 12515 26256
= 26279 26280
spec 26271 64 26272
spec 26281 26238 26282
subst 26244 26246 26131 26278 26283
* 546 1
+ 11804 26285
+ 11806 26286
+ 11823 26119
= 26288 26256
= 26119 1
+ 64 12368
+ 11804 26291
+ 12515 12370
+ 11851 26293
= 26294 1
+ 11804 12368
+ 64 26296
+ 11851 12370
+ 12515 26298
= 26299 12602
spec 23162 12368 23163
refl 26297
law 26302
subst 26300 26296 26238 26301 26303
spec 25587 12368 25588
subst 26295 26297 26239 26304 26305
= 26119 22328
= 26118 1
* 26136 1
* 26138 5
= 26310 1
+ 59 12377
+ 69 12379
= 26313 1
+ 64 12377
+ 12515 12379
= 26316 12602
refl 26315
law 26318
subst 26317 12377 12368 12383 26319
= 26313 13065
refl 26312
law 26322
subst 26321 59 64 12616 26323
subst 26314 26315 26291 26320 26324
spec 26218 1 26219
subst 26311 26312 26291 26325 26326
= 26118 64
refl 26285
law 26329
subst 26328 546 26136 26231 26330
subst 26308 26309 26291 26327 26331
refl 26286
law 26333
subst 26307 26285 26291 26332 26334
subst 26290 26292 26239 26306 26335
refl 26287
law 26337
subst 26289 26286 26239 26336 26338
+ 1 26119
= 26120 26340
+ 12308 26286
refl 26342
law 26343
subst 26341 12308 11806 12313 26344
subst 26128 26287 26240 26339 26345
subst 26128 26240 26131 26284 26346
subst 26128 26131 26132 26237 26347
subst 26122 113 17 26127 26348
subst 26112 546 127 26117 26349
mp 26108 26109 26350
intro 26351
mp 26105 3190 26352
intro 26353
gen 26354
mp 116 3190 26355
intro 26356
dne 26357
mp 26100 3190 26358
intro 26359
gen 26360
mp 131 3190 26361
intro 26362
dne 26363
intro 26364
intro 26365
gen 26366
gen 26367
gen 26368
gen 26369
mp 158 26095 26370
intro 26371
+ 1489 1
= 26373 133
imp 26374 89
all 26375
imp 26376 89
+ 8183 1
= 26378 1489
imp 26379 89
all 26380
imp 26381 89
+ 1489 8
= 26383 133
spec 26380 8 3190
+ 8183 18
= 26386 3126
+ 20268 1
= 26386 26388
= 26386 1
+ 112 435
+ 5 26391
+ 1 26392
+ 546 113
+ 20268 3519
= 1 26395
= 26395 1
+ 26136 3126
+ 26138 3449
= 26399 1
+ 1 26391
+ 5 26401
spec 32 26391 20679
+ 435 3126
+ 5 26404
+ 583 3449
+ 17 26406
= 26407 25
= 26406 1
+ 1 1489
+ 5 8183
= 26411 8
spec 10666 112 10667
refl 26410
law 26414
subst 26412 1489 26391 26413 26415
+ 583 8
+ 5 1391
= 26417 26418
spec 10539 1 10540
spec 26419 112 26420
subst 26409 26410 26401 26416 26421
refl 26405
law 26423
subst 26408 26404 26401 26422 26424
+ 26138 1
+ 17 1391
= 26426 26427
spec 3507 435 3508
spec 26428 3126 26429
subst 26400 26405 26402 26425 26430
subst 26400 26402 26393 26403 26431
+ 26136 113
+ 26138 3519
= 26434 26426
refl 26433
law 26436
subst 26435 113 3126 25564 26437
+ 1 3519
= 26395 26439
refl 26394
law 26441
subst 26440 546 26136 26231 26442
subst 26397 26433 26398 26438 26443
subst 26397 26398 26393 26432 26444
subst 26396 26394 26393 26445 26442
+ 26391 13
+ 127 583
+ 26448 2994
= 26449 1
+ 1 26136
+ 112 26451
+ 5 26138
+ 127 26453
= 26454 1
+ 112 26136
+ 1 26456
+ 127 26138
+ 5 26458
= 26459 8
+ 127 25
= 26461 26047
spec 20818 5 20819
spec 26462 435 26463
refl 26457
law 26465
subst 26460 26456 26392 26464 26466
spec 20827 26136 20828
subst 26455 26457 26393 26467 26468
+ 435 13
+ 112 26470
+ 583 2994
+ 127 26472
= 26473 128
= 26472 1
+ 1 546
+ 5 20268
= 26477 8
refl 26476
law 26479
subst 26478 546 26136 26231 26480
spec 26419 5 26420
subst 26475 26476 26451 26481 26482
refl 26471
law 26484
subst 26474 26470 26451 26483 26485
+ 26448 1
+ 127 1391
= 26487 26488
+ 546 1
= 26490 20815
all 26491
spec 23 112 3190
spec 26492 435 26493
spec 26489 13 26494
subst 26450 26471 26452 26486 26495
subst 26450 26452 26393 26469 26496
+ 26391 8
+ 26448 18
= 26499 26487
refl 26498
law 26501
subst 26500 8 13 20625 26502
+ 1 18
= 26386 26504
refl 26383
law 26506
subst 26505 1489 26391 26413 26507
subst 26390 26498 26447 26503 26508
subst 26390 26447 26393 26497 26509
subst 26390 26393 26394 26446 26510
subst 26389 113 17 26127 26511
subst 26387 546 127 26117 26512
mp 26384 26385 26513
intro 26514
mp 26382 3190 26515
intro 26516
gen 26517
mp 116 3190 26518
intro 26519
dne 26520
mp 26377 3190 26521
intro 26522
gen 26523
mp 131 3190 26524
intro 26525
dne 26526
intro 26527
intro 26528
gen 26529
gen 26530
gen 26531
gen 26532
mp 145 26372 26533
intro 26534
= 11014 17
spec 2650 8 3190
+ 435 18
= 26538 1
= 26538 13
= 1 3521
subst 26541 3519 112 3190 18112
subst 3454 112 3519 26542 3456
+ 1 3449
+ 3521 5
= 1 26545
= 26545 1
+ 3451 5
= 26548 1
+ 5 5236
spec 32 127 20679
+ 17 546
= 26552 25
spec 3497 1 3498
refl 20826
law 26555
subst 26553 128 5236 26554 26556
spec 3505 1 3509
subst 26549 20826 26550 26557 26558
subst 26549 26550 26544 26551 26559
= 26545 13
refl 11013
law 26562
subst 26561 3519 3449 3524 26563
subst 26547 26069 26544 26560 26564
subst 26546 11013 26544 26565 26563
+ 127 13
+ 435 2994
= 26568 1
+ 5 3521
= 26570 8
refl 26439
law 26572
subst 26571 3519 3449 3524 26573
all 26419
spec 34 127 3190
spec 26575 1 26576
spec 20817 5 26577
subst 26569 26439 26544 26574 26578
= 26538 949
refl 11014
law 26581
subst 26580 8 13 20625 26582
subst 26539 26567 26544 26579 26583
subst 26539 26544 11013 26566 26584
subst 26540 3519 112 26543 26585
subst 26539 113 17 26127 26586
mp 26536 26537 26587
intro 26588
mp 2652 3190 26589
intro 26590
gen 26591
mp 116 3190 26592
intro 26593
dne 26594
mp 7299 3190 26595
intro 26596
gen 26597
mp 116 3190 26598
intro 26599
dne 26600
intro 26601
intro 26602
gen 26603
gen 26604
gen 26605
mp 126 26535 26606
intro 26607
spec 106 0 3190
= 14262 1
subst 26610 5 1 3190 14407
mp 14046 26609 26611
intro 26612
intro 26613
gen 26614
gen 26615
mp 111 26608 26616
intro 26617
= 22911 193
spec 100 51 3190
= 1 6
subst 26621 193 302 22927 25868
subst 22915 302 193 26622 22913
mp 26619 26620 26623
intro 26624
gen 26625
mp 103 26618 26626
intro 26627
spec 95 1 3190
spec 3 1 3190
mp 3 26629 26630
intro 26631
gen 26632
mp 98 26628 26633
intro 26634
= 14037 1
spec 90 0 3190
mp 26636 26637 14052
intro 26638
gen 26639
mp 93 26635 26640
intro 26641
* 69 193
* 17 221
= 26643 26644
imp 84 26645
all 26646
* 5 3590
= 1991 26648
ind 84
* 69 0
= 26651 1
* 5 0
* 17 0
= 26654 70
= 1 26653
refl 3590
law 26657
subst 26656 3590 0 3592 26658
refl 26653
law 26660
subst 26655 0 3590 26659 26661
= 1 26654
mul0 5
law 26664
subst 26663 26653 0 26665 26661
subst 7727 26653 26648 26662 26666
mul0 59
law 26668
subst 26652 0 26648 26667 26669
mp 26649 26650 26670
* 419 6
= 26672 1
+ 82 69
* 419 5
+ 26675 419
= 26676 1
+ 83 69
+ 23582 419
= 26679 1
+ 59 5
* 17 26681
+ 69 17
* 112 26683
= 26684 324
= 1 25461
mulS 5 1
law 26687
refl 221
law 26689
subst 26686 221 26681 26688 26690
refl 26682
law 26692
subst 26685 26681 221 26691 26693
= 1 26684
+ 69 1
* 112 26696
+ 23582 324
= 26697 26698
spec 21217 59 21218
spec 26699 5 26700
subst 26695 26682 26678 26701 26693
subst 26680 26682 26644 26694 26702
= 26676 22674
refl 26674
law 26705
subst 26704 82 83 3190 26706
subst 26677 26678 26644 26703 26707
mulS 69 1
law 26709
subst 26673 26674 26644 26708 26710
intro 26711
gen 26712
mp 26647 26671 26713
gen 26714
gen 26715
mp 87 26642 26716
intro 26717
* 2402 5
= 26719 1
* 1 18
* 5 2402
= 26722 1
+ 12613 64
+ 11804 12515
= 26725 1
+ 70 64
+ 148 12515
+ 148 1
= 26728 26729
spec 66 1 3190
spec 65 5 26731
refl 26727
law 26733
subst 26730 64 59 26732 26734
= 26725 25540
spec 65 17 26731
refl 26724
law 26738
subst 26736 12613 70 26737 26739
subst 26726 26727 77 26735 26740
* 5 113
+ 11804 59
= 26742 26743
spec 73 17 20505
spec 26744 5 26745
subst 26723 26724 77 26741 26746
* 2402 1
* 1 2402
= 26748 26749
spec 66 18 3190
spec 26750 1 26751
subst 26720 26721 77 26747 26752
gen 26753
gen 26754
gen 26755
mp 81 26718 26756
intro 26757
* 17 25665
+ 69 220
= 26759 26760
imp 72 26761
all 26762
* 5 14037
+ 59 26653
= 26764 26765
ind 72
* 17 14045
= 26768 1
= 69 1
+ 59 0
+ 69 0
= 26772 26696
refl 26771
law 26774
subst 26773 0 26653 26666 26775
= 1 26772
add0 59
law 26778
subst 26777 26771 59 26779 26775
subst 26770 26771 26765 26776 26780
= 26768 70
refl 26764
law 26783
subst 26782 14037 1 14052 26784
subst 26769 59 26765 26781 26785
mp 26766 26767 26786
* 112 25680
= 26788 1
* 17 9
* 112 25678
= 26791 1
+ 68 17
* 112 18
+ 26794 112
= 26795 1
+ 71 17
+ 419 148
+ 26798 112
= 26799 1
+ 70 17
+ 69 26801
+ 148 112
+ 419 26803
+ 419 1
= 26804 26805
mulS 17 1
law 26807
subst 25381 220 26801 26808 25383
refl 26802
law 26810
subst 26806 26801 220 26809 26811
+ 26798 1
+ 419 26729
= 26813 26814
+ 6820 5
+ 26816 1
+ 6820 8
= 26817 26818
all 26819
spec 23 69 3190
spec 26820 70 26821
spec 26815 17 26822
subst 26800 26802 26760 26812 26823
= 26795 3126
refl 26793
law 26826
subst 26825 68 71 3190 26827
subst 26796 26797 26760 26824 26828
mulS 17 8
law 26830
subst 26792 26793 26760 26829 26831
= 26788 324
refl 26759
law 26834
subst 26833 25665 9 25683 26835
subst 26789 26790 26760 26832 26836
intro 26837
gen 26838
mp 26763 26787 26839
gen 26840
gen 26841
mp 75 26758 26842
intro 26843
= 221 24441
imp 65 26845
all 26846
= 3590 48
ind 65
= 26653 1
* 0 5
= 1 26851
spec 49 1 3190
refl 48
law 26854
subst 26852 48 0 26853 26855
subst 26850 0 48 26856 3592
mp 26848 26849 26857
= 25461 1
= 26683 1
+ 64 5
= 1 17470
spec 62 1 3190
spec 61 5 26863
refl 24441
law 26865
subst 26862 24441 26861 26864 26866
= 26683 42
refl 26681
law 26869
subst 26868 59 64 3190 26870
subst 26860 26861 24441 26867 26871
subst 26859 26681 24441 26872 26688
intro 26873
gen 26874
mp 26847 26858 26875
gen 26876
mp 67 26844 26877
intro 26878
* 6 193
+ 221 193
= 26880 26881
imp 61 26882
all 26883
+ 3590 0
= 24564 26885
ind 61
= 24568 1
+ 26653 0
= 1 26889
add0 3590
law 26891
refl 26885
law 26893
subst 26890 26885 3590 26892 26894
subst 7727 3590 26885 26895 26659
subst 26888 0 26885 26896 24572
mp 26886 26887 26897
* 168 6
= 26899 1
+ 267 168
= 26901 1
+ 60 6
+ 69 5
+ 26904 168
= 26905 1
+ 60 5
s 26907
+ 26904 17
s 26909
= 26910 1
+ 26681 1
s 26912
+ 26683 5
s 26914
= 26915 1
+ 26681 193
+ 26683 6
= 26918 25892
refl 26917
law 26920
subst 26919 26681 221 26691 26921
= 1 26918
addS 26681 1
law 26924
subst 26923 26917 26913 26925 26921
subst 26916 26917 26881 26922 26926
= 26910 193
+ 26904 1
+ 26696 5
= 26929 26930
+ 516 1
+ 26805 5
= 26932 26933
all 26934
spec 29 59 3190
spec 26935 1 26936
spec 26931 5 26937
refl 26908
law 26939
subst 26928 26907 26912 26938 26940
subst 26911 26913 26881 26927 26941
addS 60 5
law 26943
subst 26906 26908 26881 26942 26944
= 26901 25896
subst 26946 58 60 3190 24688
subst 26902 26903 26881 26945 26947
mulS 6 1
law 26949
subst 26900 24686 26881 26948 26950
intro 26951
gen 26952
mp 26884 26898 26953
gen 26954
mp 63 26879 26955
intro 26956
* 51 193
= 26958 193
imp 56 26959
all 26960
* 51 0
= 26962 0
ind 56
mul0 51
law 26965
mp 26963 26964 26966
* 51 6
= 26968 1
+ 55 51
+ 233 51
= 26971 1
+ 55 0
s 26973
+ 233 0
s 26975
= 26976 1
s 55
= 234 193
refl 26978
law 26980
subst 26979 55 1 3190 26981
= 26976 193
add0 55
law 26984
refl 26974
law 26986
subst 26983 26973 55 26985 26987
subst 26977 26978 193 26982 26988
addS 55 0
law 26990
subst 26972 26974 193 26989 26991
mulS 51 1
law 26993
subst 26969 26970 193 26992 26994
intro 26995
gen 26996
mp 26961 26967 26997
mp 57 26957 26998
intro 26999
= 14412 1
+ 3590 1
+ 26653 5
= 27003 1
= 27003 13
refl 27002
law 27006
subst 27005 3590 0 3592 27007
subst 27004 2 1 26630 27008
mulS 1 0
law 27010
subst 27001 27002 1 27009 27011
gen 27012
mp 54 27000 27013
intro 27014
* 0 193
= 27016 0
imp 49 27017
all 27018
* 0 0
= 27020 0
ind 49
mul0 0
law 27023
mp 27021 27022 27024
* 0 6
= 27026 1
+ 48 0
+ 26851 0
= 27029 1
add0 48
law 27031
subst 27030 48 0 3190 27032
mulS 0 1
law 27034
subst 27027 27028 0 27033 27035
intro 27036
gen 27037
mp 27019 27025 27038
mp 50 27015 27039
intro 27040
= 113 25
imp 27042 2993
= 128 8
imp 27044 25394
all 27045
spec 40 17 3190
spec 27046 5 27047
spec 27043 1 27048
= 25943 1
spec 14 5 22912
subst 27050 13 8 27051 3190
subst 6220 42 8 27052 25979
mp 36 27049 27053
intro 27054
gen 27055
gen 27056
gen 27057
mp 47 27041 27058
intro 27059
+ 17 193
= 27061 25665
imp 27062 37
imp 38 27063
all 27064
= 14045 14037
imp 27066 104
ind 38
subst 26610 14037 1 14052 3190
subst 3589 14045 1 27069 25908
intro 27070
mp 27067 27068 27071
= 25938 9
inj 25 8
law 27074
+ 112 6
= 27076 1
subst 27077 25665 9 25683 3190
= 1 27076
addS 17 1
law 27080
refl 27061
law 27082
subst 27079 27061 25938 27081 27083
subst 25941 27061 9 27078 27084
mp 27073 27075 27085
mp 36 3190 27086
intro 27087
intro 27088
gen 27089
mp 27065 27072 27090
gen 27091
gen 27092
mp 41 27060 27093
intro 27094
+ 112 18
= 27096 1
+ 2402 5
= 27098 1
+ 2994 1
+ 4196 1
= 27101 21078
spec 3507 17 3508
spec 27102 1 27103
= 27098 13
spec 18282 5 18283
refl 19
law 27107
subst 27105 18 2994 27106 27108
subst 27099 27100 31 27104 27109
= 1 27098
= 7482 21077
spec 11016 5 11017
spec 27112 1 27113
subst 27111 19 20 27114 27108
subst 27097 19 31 27110 27115
gen 27116
gen 27117
gen 27118
mp 35 27095 27119
intro 27120
+ 17 13
+ 135 17
= 1 27123
spec 11016 1 11017
spec 3506 5 27125
refl 26
law 27127
subst 27124 26 27122 27126 27128
= 27096 113
refl 20
law 27131
subst 27130 8 13 20625 27132
subst 27097 27122 26 27129 27133
subst 27099 20 26 27134 27114
gen 27135
gen 27136
gen 27137
mp 30 27121 27138
intro 27139
+ 18 193
+ 17 25665
= 27141 27142
imp 21 27143
all 27144
+ 8 0
+ 5 14037
= 27146 27147
ind 21
+ 18 0
= 27150 1
= 1 14045
refl 14037
law 27153
subst 27152 14037 1 14052 27154
subst 7419 1 14037 27155 9467
add0 8
law 27157
subst 27151 8 27147 27156 27158
mp 27148 27149 27159
+ 2402 6
= 27161 1
s 19
s 27098
= 27164 1
s 20
s 27096
= 27167 1
+ 17 9
+ 112 25678
= 27170 113
refl 27169
law 27172
subst 27171 9 25665 25686 27173
= 1 27170
addS 17 8
law 27176
subst 27175 27169 27166 27177 27173
subst 27168 27169 27142 27174 27178
= 27164 193
refl 27163
law 27181
subst 27180 19 20 3190 27182
subst 27165 27166 27142 27179 27183
addS 18 1
law 27185
subst 27162 27163 27142 27184 27186
intro 27187
gen 27188
mp 27145 27160 27189
gen 27190
gen 27191
mp 24 27140 27192
intro 27193
= 25665 22860
imp 14 27195
all 27196
= 14037 2
ind 14
= 1 13718
refl 2
law 27201
subst 27200 2 1 26630 27202
subst 14046 1 2 27203 14052
mp 27198 27199 27204
s 13
= 1 22863
spec 11 1 3190
spec 10 5 27208
subst 27207 22860 27206 27209 22929
= 25678 193
refl 9
law 27212
subst 27211 8 13 3190 27213
subst 25679 27206 22860 27210 27214
subst 25904 9 22860 27215 25683
intro 27216
gen 27217
mp 27197 27205 27218
gen 27219
mp 16 27194 27220
intro 27221
+ 6 193
s 25665
= 27223 27224
imp 10 27225
all 27226
+ 193 0
= 27228 22916
ind 10
+ 6 0
= 27231 1
subst 25846 1 14037 27155 25868
add0 193
law 27234
subst 27232 193 22916 27233 27235
mp 27229 27230 27236
+ 168 6
= 27238 1
s 7
s 22866
= 27241 1
s 9
s 25678
= 27244 193
refl 27243
law 27246
subst 27245 9 25665 25686 27247
= 27241 193
refl 27240
law 27250
subst 27249 7 9 3190 27251
subst 27242 27243 27224 27248 27252
addS 6 1
law 27254
subst 27239 27240 27224 27253 27255
intro 27256
gen 27257
mp 27227 27237 27258
gen 27259
mp 12 27222 27260
intro 27261
+ 0 193
= 27263 193
imp 3 27264
all 27265
+ 0 0
= 27267 0
ind 3
mp 27268 27269 9541
+ 0 6
= 27271 1
s 2
s 13718
= 27274 193
refl 27273
law 27276
subst 27275 2 1 3190 27277
addS 0 1
law 27279
subst 27272 27273 193 27278 27280
intro 27281
gen 27282
mp 27266 27270 27283
mp 4 27262 27284"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 12
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 5
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 10 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 12 result11
    (link Peanis.Theory.pa target part11.rest 5 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (((∀ n0 : Nat, ((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n2 + n3)) → False)) → False) → (((Nat.succ 0) + n7) = (n2 + n3))) → ((((∀ n8 : Nat, ((((n2 + n3) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n3 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n3 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (n0 + n1)) → False)) → False) → (((Nat.succ 0) + n7) = (n0 + n1))) → ((((∀ n8 : Nat, ((((n0 + n1) + n8) = (Nat.succ 0)) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n8 : Nat, (((n1 + n8) = n7) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n1 + n8) = n7) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n7) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n1) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n6) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = ((Nat.succ 0) + n1)) → False)) → False) → (((Nat.succ 0) + n5) = ((Nat.succ 0) + n1))) → ((((∀ n6 : Nat, (((((Nat.succ 0) + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n5) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n5) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n2 = (n3 * n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n0 = n1) → ((n2 = n3) → ((n1 = (n4 + n3)) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = ((n4 + (Nat.succ 0)) + n3)) → False)) → False) → (((Nat.succ 0) + n8) = ((n4 + (Nat.succ 0)) + n3))) → ((((∀ n9 : Nat, (((((n4 + (Nat.succ 0)) + n3) + n9) = (Nat.succ 0)) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n8) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n8) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n8) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n5 = (n6 * n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n1) → ((n2 = n3) → ((n3 = ((n4 + n1) + (Nat.succ 0))) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n2) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n2 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n2 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((0 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∃ n1 : Nat, (∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ ((Nat.succ n4) * n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + ((Nat.succ n4) * n5))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n2) → ((n1 = n3) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n2 + n3))) → (((Nat.succ 0) + n7) = (n2 + n3))) ∧ ((∃ n8 : Nat, (((n2 + n3) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n3 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n3 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = (n0 + n1))) → (((Nat.succ 0) + n7) = (n0 + n1))) ∧ ((∃ n8 : Nat, (((n0 + n1) + n8) = (Nat.succ 0))) → (n7 = 0))) ∧ (((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (n6 = 0)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n7)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n1 + n8) = n7) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n7)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n7) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n7) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n1)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n1) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n1) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n6) = n9))))))))))))) ∧ (n4 = (n5 * n6)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((n0 = n1) → ((∃ n3 : Nat, (∃ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n3)))))))) ∧ ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = ((Nat.succ 0) + n1))) → (((Nat.succ 0) + n5) = ((Nat.succ 0) + n1))) ∧ ((∃ n6 : Nat, ((((Nat.succ 0) + n1) + n6) = (Nat.succ 0))) → (n5 = 0))) ∧ (((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n5)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n5)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n5) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n5) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))))) ∧ (n2 = (n3 * n4)))))) → (∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ ((Nat.succ n5) * n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + ((Nat.succ n5) * n6))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n2))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((n0 = n1) → ((n2 = n3) → ((n1 = (n4 + n3)) → ((∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = ((n4 + (Nat.succ 0)) + n3))) → (((Nat.succ 0) + n8) = ((n4 + (Nat.succ 0)) + n3))) ∧ ((∃ n9 : Nat, ((((n4 + (Nat.succ 0)) + n3) + n9) = (Nat.succ 0))) → (n8 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n8) + n9) = n3)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n8)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n8) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n8)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n8) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n8) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))))) ∧ (n5 = (n6 * n7)))))) → (∃ n6 : Nat, (∃ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))))))) ∧ ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n2)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (n5 = (n6 * n7)))))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((n0 = n1) → ((n2 = n3) → ((n3 = ((n4 + n1) + (Nat.succ 0))) → (∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)))))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n2)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n2 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n2 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (0 = (n5 * n6)))))))))))))))))) :=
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
