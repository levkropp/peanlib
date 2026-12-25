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
  peanis_table% "v n4
v n0
* 0 1
v n3
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
s 10
+ 11 1
v n1
* 10 13
s 14
= 12 15
imp 16 5
all 17
imp 18 5
v n2
* 1 15
+ 21 10
= 20 22
imp 23 5
all 24
imp 25 5
imp 26 5
imp 19 27
imp 28 5
s 20
+ 30 1
v n14
= 31 32
imp 33 5
all 34
imp 35 5
s 13
+ 37 1
* 30 3
s 39
= 38 40
imp 41 5
all 42
imp 43 5
* 1 40
+ 45 13
= 0 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 44 51
imp 52 5
v n12
* 13 54
s 55
+ 56 1
s 30
* 58 3
s 59
= 57 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 55
= 0 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
imp 53 73
imp 36 74
all 75
all 76
v n8
s 78
+ 79 1
s 54
* 81 13
s 82
= 80 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 78
= 20 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 96 5
imp 77 97
imp 98 5
imp 99 5
imp 29 100
imp 101 5
imp 102 5
all 103
imp 104 5
imp 105 5
all 106
imp 107 5
v n11
* 13 109
s 110
+ 111 1
= 112 60
imp 113 5
all 114
imp 115 5
+ 65 110
= 0 117
imp 118 5
all 119
imp 120 5
imp 121 5
imp 116 122
imp 123 5
imp 53 124
imp 36 125
all 126
all 127
v n7
s 129
+ 130 1
= 131 83
imp 132 5
all 133
imp 134 5
+ 88 129
= 20 136
imp 137 5
all 138
imp 139 5
imp 140 5
imp 135 141
imp 142 5
imp 143 5
imp 128 144
imp 145 5
imp 146 5
imp 29 147
imp 148 5
imp 149 5
all 150
imp 151 5
imp 152 5
all 153
imp 154 5
v n5
+ 156 1
v n6
= 157 158
imp 159 5
all 160
imp 161 5
+ 0 3
= 163 156
imp 162 164
+ 158 1
= 166 156
imp 167 5
all 168
imp 169 5
= 3 9
imp 170 171
imp 172 5
imp 165 173
imp 174 5
v n13
= 31 176
imp 177 5
all 178
imp 179 5
imp 180 74
all 181
all 182
s 156
+ 184 1
s 109
* 186 13
s 187
= 185 188
imp 189 5
all 190
imp 191 5
* 1 188
+ 193 156
= 20 194
imp 195 5
all 196
imp 197 5
imp 198 5
imp 192 199
imp 200 5
imp 201 5
imp 183 202
imp 203 5
imp 204 5
imp 29 205
imp 206 5
imp 207 5
all 208
imp 209 5
imp 210 5
all 211
imp 212 5
imp 180 125
all 214
all 215
s 0
+ 217 1
= 218 188
imp 219 5
all 220
imp 221 5
+ 193 0
= 20 223
imp 224 5
all 225
imp 226 5
imp 227 5
imp 222 228
imp 229 5
imp 230 5
imp 216 231
imp 232 5
imp 233 5
imp 29 234
imp 235 5
imp 236 5
all 237
imp 238 5
imp 239 5
all 240
imp 241 5
+ 20 1
= 243 3
imp 244 5
all 245
imp 246 5
+ 13 1
= 248 20
imp 247 249
+ 3 1
= 251 20
imp 252 5
all 253
imp 254 5
= 1 9
imp 255 256
imp 257 5
imp 250 258
imp 259 5
= 2 13
imp 261 5
all 262
imp 263 5
imp 260 264
imp 242 265
imp 213 266
imp 175 267
imp 155 268
imp 108 269
all 270
all 271
all 272
all 273
all 274
all 275
imp 8 276
all 277
all 278
all 279
all 280"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 7 17
imp 221 89
all 222
imp 223 89
imp 205 224
all 225
all 226
s 132
+ 228 1
v n5
s 230
= 229 231
imp 232 89
all 233
imp 234 89
* 228 5
+ 236 117
= 237 230
* 228 1
+ 239 17
= 240 230
imp 241 209
imp 238 242
imp 235 243
all 244
all 245
all 246
all 247
all 248
all 249
s 117
= 174 251
imp 252 89
all 253
imp 254 89
* 251 1
+ 256 17
= 257 132
imp 258 89
all 259
imp 260 89
imp 261 89
imp 255 262
imp 263 89
= 7 251
imp 265 89
all 266
imp 267 89
+ 256 5
= 269 132
imp 270 89
all 271
imp 272 89
imp 273 89
imp 268 274
imp 275 89
imp 276 109
imp 264 277
all 278
all 279
all 280
all 281
* 173 117
s 283
= 7 284
imp 285 89
all 286
imp 287 89
* 1 284
+ 289 5
= 132 290
imp 291 89
all 292
imp 293 89
imp 294 89
imp 288 295
imp 296 89
* 284 1
+ 298 5
= 299 132
imp 300 89
all 301
imp 302 89
imp 303 89
imp 288 304
imp 305 89
imp 297 306
all 307
all 308
all 309
all 310
* 251 132
s 312
= 174 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 17
= 230 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
= 7 313
imp 327 89
all 328
imp 329 89
+ 318 5
= 230 331
imp 332 89
all 333
imp 334 89
imp 335 89
imp 330 336
imp 337 89
imp 338 109
imp 326 339
all 340
all 341
all 342
all 343
all 344
s 51
+ 346 1
* 51 5
s 348
= 347 349
imp 350 89
all 351
imp 352 89
* 1 349
+ 354 51
= 17 355
imp 356 89
all 357
imp 358 89
imp 359 89
imp 353 360
imp 361 89
= 174 0
imp 363 89
all 364
imp 365 89
v n6
* 5 367
s 368
+ 369 1
s 173
* 371 117
s 372
= 370 373
imp 374 89
all 375
imp 376 89
* 1 373
+ 378 368
= 132 379
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
imp 297 386
imp 366 387
all 388
all 389
+ 251 1
= 391 349
imp 392 89
all 393
imp 394 89
+ 354 117
= 17 396
imp 397 89
all 398
imp 399 89
imp 400 89
imp 395 401
imp 402 89
imp 403 89
imp 390 404
imp 405 89
imp 406 89
imp 362 407
imp 408 89
imp 409 89
all 410
imp 411 89
imp 412 89
all 413
imp 414 89
= 1 51
imp 415 416
all 417
all 418
+ 51 1
= 420 6
imp 421 89
all 422
imp 423 89
all 424
= 269 17
imp 426 89
all 427
imp 428 89
imp 429 89
imp 268 430
imp 431 89
imp 432 89
all 433
imp 434 89
all 435
all 436
imp 306 297
all 438
all 439
all 440
all 441
imp 297 89
all 443
imp 444 89
all 445
all 446
all 447
s 367
= 174 449
imp 450 89
all 451
imp 452 89
v n7
* 5 454
s 455
+ 456 1
= 457 373
imp 458 89
all 459
imp 460 89
+ 378 455
= 132 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 461 467
imp 468 89
imp 297 469
imp 453 470
all 471
all 472
s 228
* 474 5
s 475
= 391 476
imp 477 89
all 478
imp 479 89
* 1 476
+ 481 117
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
imp 489 89
imp 473 490
imp 491 89
imp 492 89
imp 362 493
imp 494 89
imp 495 89
all 496
imp 497 89
imp 498 89
all 499
imp 500 89
= 174 454
imp 502 89
all 503
imp 504 89
v n8
* 5 506
s 507
+ 508 1
= 509 373
imp 510 89
all 511
imp 512 89
+ 378 507
= 132 514
imp 515 89
all 516
imp 517 89
imp 518 89
imp 513 519
imp 520 89
imp 297 521
imp 505 522
all 523
all 524
* 231 5
s 526
= 391 527
imp 528 89
all 529
imp 530 89
* 1 527
+ 532 117
= 17 533
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
imp 540 89
imp 525 541
imp 542 89
imp 543 89
imp 362 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 549 89
all 550
imp 551 89
* 1 117
= 5 553
imp 554 89
imp 552 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 501 560
all 561
all 562
all 563
v n9
* 5 565
s 566
+ 567 1
= 568 373
imp 569 89
all 570
imp 571 89
+ 378 566
= 132 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 572 578
imp 579 89
imp 297 580
imp 505 581
all 582
all 583
= 229 527
imp 585 89
all 586
imp 587 89
+ 532 132
= 17 589
imp 590 89
all 591
imp 592 89
imp 593 89
imp 588 594
imp 595 89
imp 596 89
imp 584 597
imp 598 89
imp 599 89
imp 362 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 605 89
all 606
imp 607 89
imp 552 113
imp 608 609
all 610
all 611
all 612
imp 113 613
all 614
all 615
= 8 0
imp 617 89
all 618
imp 619 89
imp 620 196
all 621
* 117 1
= 623 17
imp 624 89
all 625
imp 626 89
= 623 18
imp 628 89
all 629
imp 630 89
= 623 5
imp 632 89
all 633
imp 634 89
imp 631 635
imp 627 636
all 637
all 638
all 639
imp 631 627
imp 635 641
all 642
all 643
all 644
+ 17 153
+ 0 623
= 646 647
imp 648 89
all 649
imp 650 89
imp 651 89
all 652
imp 653 89
= 70 5
imp 655 89
all 656
imp 657 89
imp 654 658
all 659
all 660
+ 17 132
* 230 5
+ 662 663
+ 17 117
* 230 1
+ 665 666
= 664 667
imp 668 89
all 669
imp 670 89
imp 671 89
all 672
imp 673 89
+ 132 663
+ 117 666
= 675 676
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 674 683
all 684
all 685
all 686
all 687
* 132 5
+ 117 689
* 132 1
+ 17 691
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
all 697
imp 698 89
+ 17 689
+ 117 691
= 700 701
imp 702 89
all 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 699 708
all 709
all 710
all 711
imp 683 674
all 713
all 714
all 715
all 716
imp 658 654
all 718
all 719
+ 117 17
+ 721 691
= 690 722
imp 723 89
all 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 729 635
imp 635 729
imp 731 89
imp 730 732
imp 733 89
all 734
all 735
all 736
imp 122 110
= 25 117
imp 739 89
all 740
imp 741 89
imp 742 196
imp 743 89
imp 738 744
imp 745 89
= 691 5
imp 747 89
all 748
imp 749 89
imp 746 750
all 751
imp 699 752
all 753
all 754
all 755
+ 17 623
= 646 757
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
all 764
all 765
+ 117 663
+ 17 666
= 767 768
imp 769 89
all 770
imp 771 89
imp 772 89
all 773
imp 774 89
= 675 768
imp 776 89
all 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 775 782
imp 683 783
all 784
all 785
all 786
all 787
+ 151 663
* 117 17
+ 790 666
= 789 791
imp 792 89
all 793
imp 794 89
imp 795 89
all 796
imp 797 89
imp 683 798
all 799
all 800
all 801
all 802
* 17 132
+ 804 663
* 17 117
+ 806 666
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 683 814
all 815
all 816
all 817
all 818
* 367 5
+ 230 820
* 367 1
+ 132 822
= 821 823
imp 824 89
all 825
imp 826 89
imp 827 89
all 828
imp 829 89
+ 117 820
+ 17 822
= 831 832
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
* 230 117
+ 840 820
+ 151 822
= 841 842
imp 843 89
all 844
imp 845 89
imp 846 89
all 847
imp 848 89
imp 839 849
imp 830 850
all 851
all 852
all 853
all 854
all 855
* 454 5
+ 117 857
* 454 1
+ 17 859
= 858 860
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 552 867
imp 608 868
all 869
all 870
all 871
imp 699 872
all 873
all 874
all 875
imp 742 206
imp 122 196
imp 878 89
imp 877 879
imp 880 89
+ 132 69
+ 117 70
= 882 883
imp 884 89
all 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 881 890
all 891
imp 209 892
all 893
all 894
+ 367 1
= 896 454
imp 897 89
all 898
imp 899 89
+ 230 117
= 901 367
imp 900 902
+ 454 1
= 904 367
imp 905 89
all 906
imp 907 89
= 117 0
imp 908 909
imp 910 89
imp 903 911
imp 912 89
= 174 565
imp 914 89
all 915
imp 916 89
v n11
* 5 918
s 919
+ 920 1
= 921 373
imp 922 89
all 923
imp 924 89
+ 378 919
= 132 926
imp 927 89
all 928
imp 929 89
imp 930 89
imp 925 931
imp 932 89
imp 297 933
imp 917 934
all 935
all 936
+ 231 1
s 454
* 939 5
s 940
= 938 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 230
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 89
imp 937 955
imp 956 89
imp 957 89
imp 362 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
v n10
* 5 967
s 968
+ 969 1
= 970 373
imp 971 89
all 972
imp 973 89
+ 378 968
= 132 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 974 980
imp 981 89
imp 297 982
imp 917 983
all 984
all 985
= 229 941
imp 987 89
all 988
imp 989 89
+ 946 132
= 17 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 998 89
imp 986 999
imp 1000 89
imp 1001 89
imp 362 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 881 750
imp 1010 1011
imp 966 1012
imp 913 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
all 1020
* 5 230
s 1022
+ 1023 1
= 1024 373
imp 1025 89
all 1026
imp 1027 89
+ 378 1022
= 132 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1028 1034
imp 1035 89
imp 297 1036
imp 366 1037
all 1038
all 1039
imp 362 89
imp 1040 1041
imp 1042 89
imp 1043 89
imp 362 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
all 1052
= 420 17
imp 1054 89
all 1055
imp 1056 89
= 420 5
imp 1058 89
all 1059
imp 1060 89
= 420 69
imp 1062 89
all 1063
imp 1064 89
imp 1061 1065
imp 1057 1066
all 1067
all 1068
= 623 69
imp 1070 89
all 1071
imp 1072 89
imp 627 1073
all 1074
all 1075
all 1076
imp 178 113
all 1078
all 1079
= 25 69
imp 1081 89
all 1082
imp 1083 89
imp 1061 1084
all 1085
all 1086
= 8 117
imp 1088 89
all 1089
imp 1090 89
= 59 17
imp 1092 89
all 1093
imp 1094 89
imp 1091 1095
imp 1061 1096
all 1097
imp 126 89
imp 1098 1099
imp 1100 89
imp 1101 89
imp 1061 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
all 1107
all 1108
imp 1061 202
all 1110
* 5 5
* 5 1112
s 1113
= 58 1114
imp 1115 89
all 1116
imp 1117 89
imp 1061 1118
all 1119
* 790 59
* 153 70
= 1121 1122
all 1123
all 1124
all 1125
all 1126
= 420 132
imp 1128 89
all 1129
imp 1130 89
= 8 132
imp 1132 89
all 1133
imp 1134 89
= 59 230
imp 1136 89
all 1137
imp 1138 89
imp 1135 1139
imp 1061 1140
all 1141
* 173 230
s 1143
* 1144 5
* 251 230
s 1146
* 1147 1
s 1148
= 1145 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 224 1156
imp 742 1157
imp 1142 1158
imp 1131 1159
all 1160
all 1161
all 1162
all 1163
s 70
* 5 1165
+ 1166 1
* 17 1167
s 1168
s 69
* 1170 1165
= 1169 1171
all 1172
all 1173
all 1174
= 59 117
imp 1176 89
all 1177
imp 1178 89
imp 209 1179
imp 1061 1180
all 1181
= 7 117
imp 1183 89
all 1184
imp 1185 89
* 6 132
s 1187
* 1188 1
* 313 17
s 1190
= 1189 1191
imp 1192 89
all 1193
imp 1194 89
imp 1186 1195
all 1196
imp 1197 89
all 1198
imp 1199 89
imp 1182 1200
imp 1057 1201
all 1202
all 1203
s 256
+ 790 5
* 1205 1206
+ 17 1207
* 1 1206
+ 1209 17
* 1210 251
+ 1211 5
= 1208 1212
all 1213
all 1214
all 1215
all 1216
* 313 1
= 1218 5
imp 1219 89
all 1220
imp 1221 89
+ 230 5
= 1223 319
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 317 1228
imp 1229 89
imp 1222 1230
imp 326 1231
all 1232
all 1233
all 1234
all 1235
all 1236
= 420 117
imp 1238 89
all 1239
imp 1240 89
= 59 132
imp 1242 89
all 1243
imp 1244 89
imp 1091 1245
imp 1061 1246
all 1247
= 5 319
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
imp 317 1253
imp 1254 89
= 174 230
imp 1256 89
all 1257
imp 1258 89
* 173 367
s 1260
= 7 1261
imp 1262 89
all 1263
imp 1264 89
* 1 1261
+ 1266 5
= 454 1267
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
imp 1265 1272
imp 1273 89
= 117 1267
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1265 1279
imp 1280 89
imp 1274 1281
imp 1259 1282
all 1283
all 1284
imp 1285 89
imp 1255 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1091 1291
imp 1248 1292
imp 1241 1293
all 1294
all 1295
all 1296
all 1297
imp 297 1135
all 1299
all 1300
all 1301
all 1302
= 133 5
imp 1304 89
all 1305
imp 1306 89
* 173 132
s 1308
= 7 1309
imp 1310 89
all 1311
imp 1312 89
* 1 1309
+ 1314 5
= 117 1315
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
imp 1313 1320
imp 1321 89
imp 1274 1322
imp 1259 1323
all 1324
all 1325
imp 1326 89
all 1327
imp 1328 89
imp 1307 1329
imp 1098 1330
imp 1061 1331
all 1332
all 1333
all 1334
all 1335
s 236
= 391 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 117
= 17 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
= 174 367
imp 1351 89
all 1352
imp 1353 89
* 173 454
s 1355
= 7 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 5
= 506 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 297
imp 1354 1370
all 1371
all 1372
imp 1373 89
imp 1350 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
all 1382
all 1383
all 1384
all 1385
* 173 506
s 1387
= 7 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 5
= 565 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 1274
imp 1259 1402
all 1403
all 1404
= 174 117
imp 1406 89
all 1407
imp 1408 89
= 230 1315
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1313 1414
imp 1415 89
imp 1416 1274
imp 1409 1417
imp 1405 1418
all 1419
all 1420
all 1421
all 1422
all 1423
all 1424
all 1425
imp 1354 470
all 1427
all 1428
imp 1350 89
imp 1429 1430
imp 1431 89
imp 1432 89
imp 362 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
* 117 230
s 1442
+ 1443 1
= 1444 476
imp 1445 89
all 1446
imp 1447 89
+ 481 1442
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 473 1457
imp 1458 89
imp 1459 89
imp 362 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1441 1468
all 1469
all 1470
all 1471
imp 1441 89
all 1473
imp 1474 89
all 1475
all 1476
imp 525 597
imp 1478 89
imp 1479 89
imp 362 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 552 109
imp 1488 1489
all 1490
all 1491
all 1492
all 1493
imp 1354 581
all 1495
all 1496
imp 1497 1430
imp 1498 89
imp 1499 89
imp 362 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
+ 506 367
= 174 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 581
all 1514
all 1515
s 840
+ 1517 1
+ 367 132
s 1519
* 1520 5
s 1521
= 1518 1522
imp 1523 89
all 1524
imp 1525 89
* 1 1522
+ 1527 840
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1526 1533
imp 1534 89
imp 1535 89
imp 1516 1536
imp 1537 89
imp 1538 89
imp 362 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1508 1547
all 1548
all 1549
imp 1441 1550
all 1551
all 1552
all 1553
* 506 367
= 174 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 581
all 1560
all 1561
* 367 132
s 1563
* 1564 5
s 1565
= 391 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 117
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
imp 1579 89
imp 1562 1580
imp 1581 89
imp 1582 89
imp 362 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1441 1591
all 1592
all 1593
imp 1441 1594
all 1595
all 1596
all 1597
* 967 1
= 1599 565
imp 1600 89
all 1601
hyp
= 666 17
imp 1604 89
all 1605
imp 1606 89
= 118 132
imp 1608 89
all 1609
imp 1610 89
= 18 117
imp 1611 1612
= 5 0
imp 137 1614
imp 1615 89
imp 1613 1616
imp 1617 89
imp 1259 983
all 1619
all 1620
* 251 5
s 1622
= 938 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 230
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1621 1637
imp 1638 89
imp 1639 89
imp 362 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1259 934
all 1649
all 1650
+ 449 1
= 1652 1623
imp 1653 89
all 1654
imp 1655 89
+ 1628 367
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 1651 1665
imp 1666 89
imp 1667 89
imp 362 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
+ 230 132
= 1677 367
imp 900 1678
= 132 0
imp 908 1680
imp 1681 89
imp 1679 1682
imp 1683 89
= 904 506
imp 1685 89
all 1686
imp 1687 89
+ 367 230
= 1689 454
imp 1688 1690
+ 506 1
= 1692 454
imp 1693 89
all 1694
imp 1695 89
= 230 0
imp 1696 1697
imp 1698 89
imp 1691 1699
imp 1700 89
v n12
* 5 1702
s 1703
+ 1704 1
= 1705 373
imp 1706 89
all 1707
imp 1708 89
+ 378 1703
= 132 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 297 1717
imp 1354 1718
all 1719
all 1720
+ 939 1
= 1722 1337
imp 1723 89
all 1724
imp 1725 89
+ 1342 454
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1726 1732
imp 1733 89
imp 1734 89
imp 1721 1735
imp 1736 89
imp 1737 89
imp 362 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1354 934
all 1747
all 1748
= 1652 1337
imp 1750 89
all 1751
imp 1752 89
+ 1342 367
= 17 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
imp 1753 1759
imp 1760 89
imp 1761 89
imp 1749 1762
imp 1763 89
imp 1764 89
imp 362 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
= 133 230
imp 1774 89
all 1775
imp 1776 89
imp 1777 1608
+ 230 1
= 1779 132
imp 1780 89
all 1781
imp 1782 89
imp 1783 196
imp 1784 89
imp 1778 1785
imp 1786 89
= 822 5
imp 1788 89
all 1789
imp 1790 89
imp 1787 1791
imp 1773 1792
imp 1746 1793
imp 1701 1794
= 1692 565
imp 1796 89
all 1797
imp 1798 89
+ 454 367
= 1800 506
imp 1799 1801
+ 565 1
= 1803 506
imp 1804 89
all 1805
imp 1806 89
= 367 0
imp 1807 1808
imp 1809 89
imp 1802 1810
imp 1811 89
v n13
* 5 1813
s 1814
+ 1815 1
= 1816 373
imp 1817 89
all 1818
imp 1819 89
+ 378 1814
= 132 1821
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1820 1826
imp 1827 89
imp 297 1828
imp 505 1829
all 1830
all 1831
s 506
+ 1833 1
= 1834 527
imp 1835 89
all 1836
imp 1837 89
+ 532 506
= 17 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 1846 89
imp 1832 1847
imp 1848 89
imp 1849 89
imp 362 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 505 1718
all 1859
all 1860
imp 1861 597
imp 1862 89
imp 1863 89
imp 362 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 25 367
imp 1873 89
all 1874
imp 1875 89
= 8 230
imp 1876 1877
= 896 17
imp 1879 89
all 1880
imp 1881 89
imp 1882 196
imp 1883 89
imp 1878 1884
imp 1885 89
= 859 5
imp 1887 89
all 1888
imp 1889 89
imp 1886 1890
imp 1872 1891
imp 1858 1892
imp 1812 1893
all 1894
= 1803 967
imp 1896 89
all 1897
imp 1898 89
+ 506 454
= 1900 565
imp 1899 1901
+ 967 1
= 1903 565
imp 1904 89
all 1905
imp 1906 89
= 454 0
imp 1907 1908
imp 1909 89
imp 1902 1910
imp 1911 89
= 174 506
imp 1913 89
all 1914
imp 1915 89
v n14
* 5 1917
s 1918
+ 1919 1
= 1920 373
imp 1921 89
all 1922
imp 1923 89
+ 378 1918
= 132 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
imp 1924 1930
imp 1931 89
imp 297 1932
imp 1916 1933
all 1934
all 1935
* 449 5
s 1937
= 938 1938
imp 1939 89
all 1940
imp 1941 89
* 1 1938
+ 1943 230
= 17 1944
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
imp 1942 1949
imp 1950 89
imp 1951 89
imp 1936 1952
imp 1953 89
imp 1954 89
imp 362 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1916 1829
all 1964
all 1965
= 229 1938
imp 1967 89
all 1968
imp 1969 89
+ 1943 132
= 17 1971
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
imp 1970 1976
imp 1977 89
imp 1978 89
imp 1966 1979
imp 1980 89
imp 1981 89
imp 362 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
* 506 1
= 1991 5
imp 1992 89
all 1993
imp 1994 89
imp 881 1995
imp 1990 1996
imp 1963 1997
imp 1912 1998
all 1999
all 2000
= 1903 918
imp 2002 89
all 2003
imp 2004 89
+ 565 117
= 2006 967
imp 2005 2007
+ 918 1
= 2009 967
imp 2010 89
all 2011
imp 2012 89
imp 2013 909
imp 2014 89
imp 2008 2015
imp 2016 89
v n15
* 5 2018
s 2019
+ 2020 1
= 2021 373
imp 2022 89
all 2023
imp 2024 89
+ 378 2019
= 132 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 297 2033
imp 917 2034
all 2035
all 2036
imp 2037 955
imp 2038 89
imp 2039 89
imp 362 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 917 1933
all 2049
all 2050
imp 2051 999
imp 2052 89
imp 2053 89
imp 362 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 1011
imp 2048 2063
imp 2017 2064
all 2065
all 2066
all 2067
= 2009 1702
imp 2069 89
all 2070
imp 2071 89
+ 967 117
= 2073 918
imp 2072 2074
+ 1702 1
= 2076 918
imp 2077 89
all 2078
imp 2079 89
imp 2080 909
imp 2081 89
imp 2075 2082
imp 2083 89
v n16
* 5 2085
s 2086
+ 2087 1
= 2088 373
imp 2089 89
all 2090
imp 2091 89
+ 378 2086
= 132 2093
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
imp 2092 2098
imp 2099 89
imp 297 2100
imp 917 2101
all 2102
all 2103
imp 2104 955
imp 2105 89
imp 2106 89
imp 362 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2037 999
imp 2116 89
imp 2117 89
imp 362 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 1011
imp 2115 2127
imp 2084 2128
all 2129
all 2130
all 2131
all 2132
= 896 1813
imp 2134 89
all 2135
imp 2136 89
= 901 1702
imp 2137 2138
+ 1813 1
= 2140 367
imp 2141 89
all 2142
imp 2143 89
imp 2144 909
imp 2145 89
imp 2139 2146
imp 2147 89
v n17
* 5 2149
s 2150
+ 2151 1
= 2152 373
imp 2153 89
all 2154
imp 2155 89
+ 378 2150
= 132 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2156 2162
imp 2163 89
imp 297 2164
imp 917 2165
all 2166
all 2167
imp 2168 955
imp 2169 89
imp 2170 89
imp 362 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 1012
imp 2148 2180
all 2181
all 2182
all 2183
all 2184
all 2185
spec 1020 367 1603
spec 2186 230 2187
spec 2133 1 2188
spec 2068 132 2189
spec 2001 117 2190
spec 1895 17 2191
spec 1795 5 2192
mp 1684 2193 1603
imp 1721 1430
imp 2195 89
imp 2196 89
imp 362 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 1354 1829
all 2208
all 2209
imp 2210 1430
imp 2211 89
imp 2212 89
imp 362 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
spec 1476 367 1603
spec 2224 1 2225
imp 1832 541
imp 2227 89
imp 2228 89
imp 362 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
= 174 2018
imp 2238 89
all 2239
imp 2240 89
imp 2241 1933
all 2242
all 2243
s 1813
* 2245 5
s 2246
= 1722 2247
imp 2248 89
all 2249
imp 2250 89
* 1 2247
+ 2252 454
= 17 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
imp 2260 89
imp 2244 2261
imp 2262 89
imp 2263 89
imp 362 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
= 391 2247
imp 2273 89
all 2274
imp 2275 89
+ 2252 117
= 17 2277
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
imp 2276 2282
imp 2283 89
imp 2284 89
imp 2244 2285
imp 2286 89
imp 2287 89
imp 362 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
= 174 2085
imp 2297 89
all 2298
imp 2299 89
imp 2300 2034
all 2301
all 2302
s 1917
* 2304 5
s 2305
= 229 2306
imp 2307 89
all 2308
imp 2309 89
* 1 2306
+ 2311 132
= 17 2312
imp 2313 89
all 2314
imp 2315 89
imp 2316 89
imp 2310 2317
imp 2318 89
imp 2319 89
imp 2303 2320
imp 2321 89
imp 2322 89
imp 362 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
= 391 2306
imp 2332 89
all 2333
imp 2334 89
+ 2311 117
= 17 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2335 2341
imp 2342 89
imp 2343 89
imp 2303 2344
imp 2345 89
imp 2346 89
imp 362 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 109
imp 2331 2356
= 174 2149
imp 2358 89
all 2359
imp 2360 89
imp 2361 2101
all 2362
all 2363
s 2018
* 2365 5
s 2366
= 229 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 132
= 17 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 89
imp 2364 2381
imp 2382 89
imp 2383 89
imp 362 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
= 391 2367
imp 2393 89
all 2394
imp 2395 89
+ 2372 117
= 17 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2396 2402
imp 2403 89
imp 2404 89
imp 2364 2405
imp 2406 89
imp 2407 89
imp 362 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 109
imp 2392 2417
all 2418
imp 505 2165
all 2420
all 2421
imp 2422 597
imp 2423 89
imp 2424 89
imp 362 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2422 541
imp 2434 89
imp 2435 89
imp 362 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 109
imp 2433 2445
all 2446
all 2447
spec 1493 565 1603
spec 2448 967 2449
spec 2419 1 2450
spec 2357 132 2451
imp 1259 2034
all 2453
all 2454
= 229 1623
imp 2456 89
all 2457
imp 2458 89
+ 1628 132
= 17 2460
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2459 2465
imp 2466 89
imp 2467 89
imp 2455 2468
imp 2469 89
imp 2470 89
imp 362 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
* 918 5
* 2149 454
= 174 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 2034
all 2486
all 2487
* 2018 230
s 2489
* 2490 5
s 2491
= 391 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 117
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 89
imp 2488 2506
imp 2507 89
imp 2508 89
imp 362 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2237 2517
imp 1354 1933
all 2519
all 2520
imp 2521 1430
imp 2522 89
imp 2523 89
imp 362 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
v n18
* 2533 367
= 174 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 2101
all 2539
all 2540
* 2085 132
s 2542
* 2543 5
s 2544
= 391 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 117
= 17 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
imp 2558 89
imp 2541 2559
imp 2560 89
imp 2561 89
imp 362 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2532 2570
all 2571
imp 2300 1933
all 2573
all 2574
s 967
+ 2576 1
= 2577 2306
imp 2578 89
all 2579
imp 2580 89
+ 2311 967
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 2589 89
imp 2575 2590
imp 2591 89
imp 2592 89
imp 362 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2361 2034
all 2602
all 2603
imp 2604 2405
imp 2605 89
imp 2606 89
imp 362 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
v n19
* 2616 367
= 174 2617
imp 2618 89
all 2619
imp 2620 89
imp 2621 2165
all 2622
all 2623
* 2149 132
s 2625
* 2626 5
s 2627
= 391 2628
imp 2629 89
all 2630
imp 2631 89
* 1 2628
+ 2633 117
= 17 2634
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
imp 2632 2639
imp 2640 89
imp 2641 89
imp 2624 2642
imp 2643 89
imp 2644 89
imp 362 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 1441 2653
all 2654
all 2655
imp 2615 2656
imp 1354 2101
all 2658
all 2659
imp 2660 1430
imp 2661 89
imp 2662 89
imp 362 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
* 5 2533
s 2672
+ 2673 1
= 2674 373
imp 2675 89
all 2676
imp 2677 89
+ 378 2672
= 132 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2678 2684
imp 2685 89
imp 297 2686
imp 1559 2687
all 2688
all 2689
imp 2690 1580
imp 2691 89
imp 2692 89
imp 362 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 1441 2701
all 2702
all 2703
imp 2671 2704
all 2705
spec 1597 565 1603
spec 2706 918 2707
spec 2657 454 2708
mp 2601 2709 1603
spec 2572 5 2710
spec 2518 1 2711
mp 2205 2712 1603
subst 2479 2480 967 1603 2713
mp 2296 2452 2714
mp 2272 2715 1603
subst 2237 1 132 2716 1603
mp 1746 1603 2717
intro 2718
gen 2719
mp 2207 2226 2720
intro 2721
dne 2722
mp 1676 2194 2723
imp 1749 1430
imp 2725 89
imp 2726 89
imp 362 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2207 89
spec 1476 230 1603
spec 2738 1 2739
imp 1861 541
imp 2741 89
imp 2742 89
imp 362 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
all 2749
imp 2750 89
imp 2241 1829
all 2752
all 2753
= 1652 2247
imp 2755 89
all 2756
imp 2757 89
+ 2252 367
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 2754 2767
imp 2768 89
imp 2769 89
imp 362 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2754 2285
imp 2779 89
imp 2780 89
imp 362 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2575 2320
imp 2790 89
imp 2791 89
imp 362 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2575 2344
imp 2801 89
imp 2802 89
imp 362 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 109
imp 2800 2812
imp 2604 2381
imp 2814 89
imp 2815 89
imp 362 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2615 109
imp 2824 2825
all 2826
imp 505 2101
all 2828
all 2829
imp 2830 597
imp 2831 89
imp 2832 89
imp 362 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2830 541
imp 2842 89
imp 2843 89
imp 362 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 109
imp 2841 2853
all 2854
all 2855
spec 1493 506 1603
spec 2856 967 2857
spec 2827 1 2858
spec 2813 117 2859
imp 1259 1933
all 2861
all 2862
imp 2863 2468
imp 2864 89
imp 2865 89
imp 362 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2485 1933
all 2875
all 2876
imp 2877 2506
imp 2878 89
imp 2879 89
imp 362 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2751 2888
imp 2538 2034
all 2890
all 2891
imp 2892 2559
imp 2893 89
imp 2894 89
imp 362 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2221 2903
all 2904
imp 2300 1829
all 2906
all 2907
s 565
+ 2909 1
= 2910 2306
imp 2911 89
all 2912
imp 2913 89
+ 2311 565
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2914 2920
imp 2921 89
imp 2922 89
imp 2908 2923
imp 2924 89
imp 2925 89
imp 362 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2361 1933
all 2935
all 2936
imp 2937 2405
imp 2938 89
imp 2939 89
imp 362 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2621 2101
all 2949
all 2950
imp 2951 2642
imp 2952 89
imp 2953 89
imp 362 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 1441 2962
all 2963
all 2964
imp 2948 2965
imp 1354 2034
all 2967
all 2968
imp 2969 1430
imp 2970 89
imp 2971 89
imp 362 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 1559 2165
all 2981
all 2982
imp 2983 1580
imp 2984 89
imp 2985 89
imp 362 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 1441 2994
all 2995
all 2996
imp 2980 2997
all 2998
spec 1597 506 1603
spec 2999 918 3000
spec 2966 367 3001
mp 2934 3002 1603
spec 2905 5 3003
spec 2889 1 3004
mp 2735 3005 1603
subst 2874 2480 967 1603 3006
mp 2789 2860 3007
mp 2778 3008 1603
subst 2751 1 117 3009 1603
mp 1773 1603 3010
intro 3011
gen 3012
mp 2737 2740 3013
intro 3014
dne 3015
mp 1648 2724 3016
mp 1618 3017 1603
mp 1607 1603 3018
intro 3019
gen 3020
mp 1602 1603 3021
intro 3022
dne 3023
intro 3024
intro 3025
intro 3026
intro 3027
intro 3028
intro 3029
gen 3030
gen 3031
gen 3032
gen 3033
gen 3034
gen 3035
intro 3036
gen 3037
gen 3038
gen 3039
gen 3040
intro 3041
* 506 449
= 174 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 581
all 3048
all 3049
* 367 228
s 3051
* 3052 5
s 3053
= 391 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 117
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
imp 3067 89
imp 3050 3068
imp 3069 89
imp 3070 89
imp 362 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 501 3079
all 3080
imp 1593 3081
all 3082
* 454 0
= 174 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 522
all 3089
all 3090
* 230 0
s 3092
* 3093 5
s 3094
= 391 3095
imp 3096 89
all 3097
imp 3098 89
* 1 3095
+ 3100 117
= 17 3101
imp 3102 89
all 3103
imp 3104 89
imp 3105 89
imp 3099 3106
imp 3107 89
imp 3108 89
imp 3091 3109
imp 3110 89
imp 3111 89
imp 362 3112
imp 3113 89
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 415 3120
all 3121
ind 1593
* 506 0
= 174 3124
imp 3125 89
all 3126
imp 3127 89
imp 3128 581
all 3129
all 3130
* 367 0
s 3132
* 3133 5
s 3134
= 391 3135
imp 3136 89
all 3137
imp 3138 89
* 1 3135
+ 3140 117
= 17 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3139 3146
imp 3147 89
imp 3148 89
imp 3131 3149
imp 3150 89
imp 3151 89
imp 362 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
all 3158
imp 3159 89
= 1 5
imp 366 470
all 3162
all 3163
imp 3164 404
imp 3165 89
imp 3166 89
imp 362 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 416
spec 418 5 1603
spec 3176 1 3177
mp 415 3178 1603
refl 1
law 3180
subst 3161 1 51 3179 3181
imp 1259 581
all 3183
all 3184
= 347 1623
imp 3186 89
all 3187
imp 3188 89
+ 1628 51
= 17 3190
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3189 3195
imp 3196 89
imp 3197 89
imp 3185 3198
imp 3199 89
imp 3200 89
imp 362 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
* 17 0
* 117 0
= 1 3211
mul0 17
law 3213
refl 3210
law 3215
subst 3212 3210 0 3214 3216
spec 1052 117 1603
subst 3209 0 3210 3217 3218
subst 3160 51 1 3182 3219
intro 3220
gen 3221
mp 3122 3123 3222
= 174 939
imp 3224 89
all 3225
imp 3226 89
imp 3227 522
all 3228
all 3229
s 231
* 3231 5
s 3232
= 391 3233
imp 3234 89
all 3235
imp 3236 89
* 1 3233
+ 3238 117
= 17 3239
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
imp 3237 3244
imp 3245 89
imp 3246 89
imp 3230 3247
imp 3248 89
imp 3249 89
imp 362 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 1916 581
all 3259
all 3260
= 391 1938
imp 3262 89
all 3263
imp 3264 89
+ 1943 117
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
imp 3273 89
imp 3261 3274
imp 3275 89
imp 3276 89
imp 362 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
* 1 132
= 5 3286
imp 3287 89
imp 3285 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3258 3293
imp 453 581
all 3295
all 3296
imp 3297 490
imp 3298 89
imp 3299 89
imp 362 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 505 983
all 3309
all 3310
imp 3311 541
imp 3312 89
imp 3313 89
imp 362 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
* 1 230
= 5 3323
imp 3324 89
imp 3322 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3308 3330
all 3331
spec 563 17 1603
spec 3332 5 3333
spec 3294 1 3334
mp 501 3335 1603
* 565 939
= 174 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 983
all 3342
all 3343
* 454 231
s 3345
* 3346 5
s 3347
= 229 3348
imp 3349 89
all 3350
imp 3351 89
* 1 3348
+ 3353 132
= 17 3354
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
imp 3352 3359
imp 3360 89
imp 3361 89
imp 3344 3362
imp 3363 89
imp 3364 89
imp 362 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
* 967 1833
= 174 3374
imp 3375 89
all 3376
imp 3377 89
imp 3378 934
all 3379
all 3380
s 3043
* 3382 5
s 3383
= 391 3384
imp 3385 89
all 3386
imp 3387 89
* 1 3384
+ 3389 117
= 17 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 3388 3395
imp 3396 89
imp 3397 89
imp 3381 3398
imp 3399 89
imp 3400 89
imp 362 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
= 1 17
refl 5
law 3411
subst 3410 5 553 1603 3412
* 132 454
s 3414
+ 3415 1
= 3416 1623
imp 3417 89
all 3418
imp 3419 89
+ 1628 3414
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 3428 89
imp 1651 3429
imp 3430 89
imp 3431 89
imp 362 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
+ 151 132
* 132 173
+ 840 230
= 3443 1
+ 804 132
* 230 251
= 1 3446
= 3446 1
+ 51 17
* 132 3449
+ 51 117
* 230 3451
= 3452 1
+ 132 804
+ 1 230
= 1779 3455
spec 15 132 1603
spec 3456 804 3457
* 132 51
+ 3459 151
* 230 51
+ 3461 840
= 3462 1
+ 132 151
+ 230 840
= 3465 1779
= 666 3323
spec 66 132 1603
spec 3467 17 3468
refl 3464
law 3470
subst 3466 151 804 3469 3471
+ 1 840
= 3462 3473
spec 53 132 1603
refl 3460
law 3476
subst 3474 3459 132 3475 3477
subst 3463 3464 3454 3472 3478
* 230 420
+ 3461 666
= 3480 3481
* 367 8
+ 820 822
= 3483 3484
all 3485
spec 74 132 1603
spec 3486 51 3487
spec 3482 17 3488
subst 3453 3460 3454 3479 3489
subst 3453 3454 3445 3458 3490
= 3446 666
= 251 1
+ 17 51
+ 1 117
= 118 3495
spec 15 17 1603
spec 3496 51 3497
+ 117 51
= 1 3499
= 3499 1
+ 17 0
s 3502
+ 117 0
s 3504
= 3505 198
add0 17
law 3507
refl 3503
law 3509
subst 3506 3502 17 3508 3510
addS 17 0
law 3512
subst 3501 3503 173 3511 3513
refl 3494
law 3515
subst 3500 3494 173 3514 3516
subst 3493 3494 3449 3498 3517
refl 3442
law 3519
subst 3492 173 3449 3518 3520
subst 3448 3450 3445 3491 3521
subst 3447 3442 3445 3522 3520
= 3443 3455
refl 3441
law 3525
subst 3524 151 804 3469 3526
subst 3444 3445 3442 3523 3527
= 1652 941
imp 3529 89
all 3530
imp 3531 89
+ 946 367
= 17 3533
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 3540 89
imp 986 3541
imp 3542 89
imp 3543 89
imp 362 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
= 174 967
imp 3553 89
all 3554
imp 3555 89
imp 3556 934
all 3557
all 3558
* 1833 5
s 3560
= 391 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 117
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
imp 3574 89
imp 3559 3575
imp 3576 89
imp 3577 89
imp 362 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
* 967 506
+ 3587 967
= 174 3588
imp 3589 89
all 3590
imp 3591 89
imp 3592 934
all 3593
all 3594
* 132 117
s 3596
+ 3597 1
+ 1555 506
s 3599
* 3600 5
s 3601
= 3598 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 3596
= 17 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
imp 3615 89
imp 3595 3616
imp 3617 89
imp 3618 89
imp 362 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3586 3627
* 918 565
+ 3629 367
= 174 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 1718
all 3635
all 3636
* 565 454
+ 3638 132
s 3639
* 3640 5
s 3641
= 1518 3642
imp 3643 89
all 3644
imp 3645 89
* 1 3642
+ 3647 840
= 17 3648
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 3646 3653
imp 3654 89
imp 3655 89
imp 3637 3656
imp 3657 89
imp 3658 89
imp 362 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 2205 3667
all 3668
= 174 3638
imp 3670 89
all 3671
imp 3672 89
imp 3673 983
all 3674
all 3675
* 454 230
s 3677
* 3678 5
s 3679
= 391 3680
imp 3681 89
all 3682
imp 3683 89
* 1 3680
+ 3685 117
= 17 3686
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
imp 3684 3691
imp 3692 89
imp 3693 89
imp 3676 3694
imp 3695 89
imp 3696 89
imp 362 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
= 174 3587
imp 3706 89
all 3707
imp 3708 89
imp 3709 934
all 3710
all 3711
s 1555
* 3713 5
s 3714
= 391 3715
imp 3716 89
all 3717
imp 3718 89
* 1 3715
+ 3720 117
= 17 3721
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
imp 3719 3726
imp 3727 89
imp 3728 89
imp 3712 3729
imp 3730 89
imp 3731 89
imp 362 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
* 1702 967
+ 3741 367
= 174 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 1829
all 3747
all 3748
+ 3587 132
s 3750
* 3751 5
s 3752
= 1518 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 840
= 17 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
imp 3766 89
imp 3749 3767
imp 3768 89
imp 3769 89
imp 362 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 2221 3778
all 3779
all 3780
imp 3740 3781
imp 1513 1933
all 3783
all 3784
imp 3785 1536
imp 3786 89
imp 3787 89
imp 362 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 2532 3796
all 3797
all 3798
imp 2205 3799
all 3800
spec 1553 230 1603
spec 3801 151 3802
spec 3782 1 3803
imp 3285 3740
spec 3805 1 1603
mp 552 3806 1603
mp 3705 3804 3807
spec 3669 132 3808
spec 3628 117 3809
mp 3552 3810 1603
subst 3440 3441 3442 3528 3811
subst 3409 553 5 3413 3812
intro 3813
mp 554 1603 1603
intro 3815
intro 3816
mp 556 1603 3817
intro 3818
dne 3819
mp 554 3814 3820
intro 3821
mp 552 1603 1603
intro 3823
intro 3824
mp 556 1603 3825
intro 3826
dne 3827
mp 552 3822 3828
intro 3829
mp 557 3830 1603
mp 3373 1603 3831
intro 3832
gen 3833
mp 559 3336 3834
intro 3835
dne 3836
intro 3837
gen 3838
intro 3839
gen 3840
mp 3083 3223 3841
intro 3842
gen 3843
gen 3844
gen 3845
mp 1598 3042 3846
intro 3847
+ 506 449
= 174 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 581
all 3854
all 3855
+ 367 228
s 3857
* 3858 5
s 3859
= 1518 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 840
= 17 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
imp 3873 89
imp 3856 3874
imp 3875 89
imp 3876 89
imp 362 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3308 3885
all 3886
imp 1549 3887
all 3888
imp 366 522
all 3890
all 3891
imp 3892 404
imp 3893 89
imp 3894 89
imp 362 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
+ 454 0
= 174 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 522
all 3909
all 3910
+ 230 0
s 3912
* 3913 5
s 3914
= 3598 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 3596
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 89
imp 3911 3929
imp 3930 89
imp 3931 89
imp 362 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3903 3940
all 3941
ind 1549
+ 506 0
= 174 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 581
all 3949
all 3950
+ 367 0
s 3952
* 3953 5
s 3954
= 391 3955
imp 3956 89
all 3957
imp 3958 89
* 1 3955
+ 3960 117
= 17 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3959 3966
imp 3967 89
imp 3968 89
imp 3951 3969
imp 3970 89
imp 3971 89
imp 362 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
= 1 69
= 70 17
imp 366 581
all 3983
all 3984
imp 3985 404
imp 3986 89
imp 3987 89
imp 362 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 416
spec 418 117 1603
spec 3997 1 3998
mp 3903 3999 1603
subst 3161 1 51 4000 3181
spec 53 5 1603
subst 3982 51 1 4001 4002
refl 59
law 4004
subst 3981 59 5 4003 4005
imp 3185 1637
imp 4007 89
imp 4008 89
imp 362 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
= 1 3504
refl 3502
law 4019
subst 4018 3502 17 3508 4020
subst 4017 17 3502 4021 1603
subst 3980 5 59 4006 4022
intro 4023
gen 4024
mp 3942 3943 4025
imp 3227 983
all 4027
all 4028
imp 4029 3247
imp 4030 89
imp 4031 89
imp 362 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 1916 934
all 4041
all 4042
imp 4043 3274
imp 4044 89
imp 4045 89
imp 362 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
* 1 367
= 5 4055
imp 4056 89
imp 4054 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4040 4062
imp 453 934
all 4064
all 4065
imp 4066 490
imp 4067 89
imp 4068 89
imp 362 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
* 1 454
= 5 4078
imp 4079 89
imp 2751 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4077 4085
all 4086
spec 563 132 1603
spec 4087 5 4088
spec 4063 1 4089
mp 3308 4090 1603
+ 565 939
= 174 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 983
all 4097
all 4098
+ 1564 1
+ 454 231
s 4101
* 4102 5
s 4103
= 4100 4104
imp 4105 89
all 4106
imp 4107 89
* 1 4104
+ 4109 1563
= 17 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4108 4115
imp 4116 89
imp 4117 89
imp 4099 4118
imp 4119 89
imp 4120 89
imp 362 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
+ 967 1833
= 174 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 934
all 4135
all 4136
s 3849
* 4138 5
s 4139
= 391 4140
imp 4141 89
all 4142
imp 4143 89
* 1 4140
+ 4145 117
= 17 4146
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
imp 4144 4151
imp 4152 89
imp 4153 89
imp 4137 4154
imp 4155 89
imp 4156 89
imp 362 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
* 623 230
* 689 367
= 4167 1
* 117 3323
* 132 368
= 4170 691
subst 3410 5 3323 1603 3412
refl 4169
law 4173
subst 4171 3323 5 4172 4174
* 1 1442
= 1 4170
= 4170 1
* 553 230
* 5 132
* 4180 1
* 5 691
= 4181 4182
spec 86 1 1603
spec 85 117 4184
spec 4183 230 4185
= 4167 4055
= 691 3286
spec 66 117 1603
spec 4188 1 4189
refl 4166
law 4191
subst 4187 623 553 4190 4192
= 1 4167
* 689 1
* 132 59
= 4195 4196
* 663 1
* 230 59
= 4198 4199
all 4200
spec 86 117 1603
spec 4201 1 4202
spec 4197 230 4203
subst 4194 4166 4169 4204 4192
subst 4178 4166 4179 4193 4205
subst 4178 4179 4176 4186 4206
subst 4177 4169 4176 4207 4174
subst 4168 4179 4176 4186 4193
subst 4168 4176 4169 4208 4209
subst 4168 4169 153 4175 4210
* 454 132
* 4212 565
s 4213
+ 4214 1
= 4215 1623
imp 4216 89
all 4217
imp 4218 89
+ 1628 4213
= 17 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 89
imp 1651 4228
imp 4229 89
imp 4230 89
imp 362 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
s 138
+ 132 173
s 901
= 4242 1
+ 51 662
+ 230 251
= 1 4245
= 4245 1
+ 132 3449
+ 230 3451
= 4249 1
+ 51 138
+ 51 901
= 4252 420
spec 3456 17 3457
refl 4251
law 4255
subst 4253 138 662 4254 4256
+ 230 420
+ 51 1779
= 4258 4259
+ 367 8
+ 5 896
= 4261 4262
all 4263
spec 34 132 1603
spec 4264 51 4265
spec 4260 17 4266
subst 4250 4251 4244 4257 4267
= 4245 1779
refl 4241
law 4270
subst 4269 173 3449 3518 4271
subst 4247 4248 4244 4268 4272
subst 4246 4241 4244 4273 4271
+ 662 51
+ 117 230
+ 4276 51
= 4277 1
+ 51 132
+ 17 4279
+ 117 420
+ 51 118
= 4281 4282
+ 132 8
+ 5 133
= 4284 4285
all 4286
spec 34 17 1603
spec 4287 51 4288
spec 4283 132 4289
+ 132 51
+ 17 4291
+ 230 51
+ 117 4293
= 4294 118
spec 3456 51 3457
refl 4292
law 4297
subst 4295 4291 4279 4296 4298
+ 4276 1
+ 117 1779
= 4300 4301
+ 132 5
+ 4303 1
= 4304 4284
all 4305
spec 23 17 1603
spec 4306 132 4307
spec 4302 51 4308
subst 4278 4292 4280 4299 4309
subst 4278 4280 4244 4290 4310
s 662
= 1 4277
+ 662 0
s 4314
+ 4276 0
s 4316
= 4317 198
add0 662
law 4319
refl 4315
law 4321
subst 4318 4314 662 4320 4322
addS 662 0
law 4324
subst 4278 4315 4312 4323 4325
refl 4275
law 4327
subst 4313 4275 4312 4326 4328
= 4242 198
refl 4240
law 4331
subst 4330 138 662 4254 4332
subst 4243 4312 4275 4329 4333
subst 4243 4275 4244 4311 4334
subst 4243 4244 4241 4274 4335
+ 565 454
= 174 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 983
all 4342
all 4343
* 367 117
s 4345
+ 4346 1
+ 454 230
s 4348
* 4349 5
s 4350
= 4347 4351
imp 4352 89
all 4353
imp 4354 89
* 1 4351
+ 4356 4345
= 17 4357
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4355 4362
imp 4363 89
imp 4364 89
imp 4344 4365
imp 4366 89
imp 4367 89
imp 362 4368
imp 4369 89
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
+ 967 506
= 174 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 934
all 4382
all 4383
s 1509
* 4385 5
s 4386
= 391 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 117
= 17 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
imp 4400 89
imp 4384 4401
imp 4402 89
imp 4403 89
imp 362 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
s 4377
= 174 4413
imp 4414 89
all 4415
imp 4416 89
imp 4417 934
all 4418
all 4419
* 117 565
s 4421
+ 4422 1
s 4385
* 4424 5
s 4425
= 4423 4426
imp 4427 89
all 4428
imp 4429 89
* 1 4426
+ 4431 4421
= 17 4432
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
imp 4430 4437
imp 4438 89
imp 4439 89
imp 4420 4440
imp 4441 89
imp 4442 89
imp 362 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4412 4451
imp 453 1718
all 4453
all 4454
* 117 967
s 4456
+ 4457 1
= 4458 476
imp 4459 89
all 4460
imp 4461 89
+ 481 4456
= 17 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 4462 4468
imp 4469 89
imp 4470 89
imp 4455 4471
imp 4472 89
imp 4473 89
imp 362 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 2205 4482
all 4483
spec 1471 230 1603
spec 4484 138 4485
spec 4452 623 4486
* 454 117
s 4488
+ 4489 1
= 4490 4387
imp 4491 89
all 4492
imp 4493 89
+ 4392 4488
= 17 4495
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 4494 4500
imp 4501 89
imp 4502 89
imp 4384 4503
imp 4504 89
imp 4505 89
imp 362 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
imp 4054 4514
spec 4515 1 1603
mp 3322 4516 1603
mp 4376 4487 4517
subst 4239 4240 4241 4336 4518
subst 4165 4166 153 4211 4519
intro 4520
mp 3324 1603 1603
intro 4522
intro 4523
mp 3326 1603 4524
intro 4525
dne 4526
mp 3324 4521 4527
intro 4528
mp 3322 1603 1603
intro 4530
intro 4531
mp 3326 1603 4532
intro 4533
dne 4534
mp 3322 4529 4535
intro 4536
mp 3327 4537 1603
mp 4129 1603 4538
intro 4539
gen 4540
mp 3329 4091 4541
intro 4542
dne 4543
intro 4544
gen 4545
intro 4546
gen 4547
mp 3889 4026 4548
intro 4549
gen 4550
gen 4551
gen 4552
mp 1554 3848 4553
intro 4554
= 229 3233
imp 4556 89
all 4557
imp 4558 89
+ 3238 132
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4559 4565
imp 4566 89
imp 4567 89
imp 3230 4568
imp 4569 89
imp 4570 89
imp 362 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 3258 109
imp 4579 4580
all 4581
all 4582
imp 1492 4583
all 4584
= 229 349
imp 4586 89
all 4587
imp 4588 89
+ 354 132
= 17 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4589 4595
imp 4596 89
imp 4597 89
imp 3164 4598
imp 4599 89
imp 4600 89
imp 362 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 3175 109
imp 4609 4610
all 4611
all 4612
ind 1492
= 17 1
imp 3903 416
spec 418 17 1603
spec 4616 1 4617
mp 3175 4618 1603
subst 3161 1 51 4619 3181
spec 4616 5 4617
mp 4609 4621 1603
subst 4615 51 1 4620 4622
intro 4623
intro 4624
gen 4625
gen 4626
mp 4613 4614 4627
= 17 3286
imp 4629 89
imp 3285 4630
imp 4631 89
imp 4632 89
all 4633
= 174 1833
imp 4635 89
all 4636
imp 4637 89
imp 4638 581
all 4639
all 4640
s 449
* 4642 5
s 4643
= 391 4644
imp 4645 89
all 4646
imp 4647 89
* 1 4644
+ 4649 117
= 17 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4648 4655
imp 4656 89
imp 4657 89
imp 4641 4658
imp 4659 89
imp 4660 89
imp 362 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
all 4667
imp 4668 89
= 391 941
imp 4670 89
all 4671
imp 4672 89
+ 946 117
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 4681 89
imp 986 4682
imp 4683 89
imp 4684 89
imp 362 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 4693 3325
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4669 4698
imp 453 983
all 4700
all 4701
imp 4702 490
imp 4703 89
imp 4704 89
imp 362 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 505 934
all 4714
all 4715
imp 4716 541
imp 4717 89
imp 4718 89
imp 362 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 4727 4057
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4713 4732
all 4733
spec 563 117 1603
spec 4734 17 4735
spec 4699 5 4736
mp 4579 4737 1603
= 17 3323
imp 4739 89
imp 4693 4740
imp 4741 89
imp 4742 89
all 4743
= 229 4644
imp 4745 89
all 4746
imp 4747 89
+ 4649 132
= 17 4749
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4748 4754
imp 4755 89
imp 4756 89
imp 4641 4757
imp 4758 89
imp 4759 89
imp 362 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
= 174 2909
imp 4769 89
all 4770
imp 4771 89
imp 4772 983
all 4773
all 4774
s 939
* 4776 5
s 4777
= 391 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 117
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
imp 4791 89
imp 4775 4792
imp 4793 89
imp 4794 89
imp 362 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 3586 4057
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4803 4808
spec 4087 117 4088
spec 4809 5 4810
mp 4768 4811 1603
= 117 17
= 132 1
* 17 367
= 4815 1
= 1 117
mp 4739 1603 1603
intro 4818
intro 4819
mp 4741 1603 4820
intro 4821
dne 4822
refl 17
law 4824
subst 4817 17 3323 4823 4825
= 4815 4055
= 938 3561
imp 4828 89
all 4829
imp 4830 89
+ 3566 230
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 89
imp 3559 4840
imp 4841 89
imp 4842 89
imp 362 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 3586 4615
imp 4851 4852
= 174 918
imp 4854 89
all 4855
imp 4856 89
imp 4857 1718
all 4858
all 4859
* 2909 5
s 4861
= 229 4862
imp 4863 89
all 4864
imp 4865 89
* 1 4862
+ 4867 132
= 17 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
imp 4866 4873
imp 4874 89
imp 4875 89
imp 4860 4876
imp 4877 89
imp 4878 89
imp 362 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
= 391 4862
imp 4888 89
all 4889
imp 4890 89
+ 4867 117
= 17 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
imp 4891 4897
imp 4898 89
imp 4899 89
imp 4860 4900
imp 4901 89
imp 4902 89
imp 362 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 109
imp 4887 4912
all 4913
spec 4914 5 1603
spec 4853 1 4915
= 117 1022
imp 4917 89
imp 1010 4918
mp 1010 1603 1603
intro 4920
intro 4921
mp 4919 1603 4922
intro 4923
dne 4924
mp 1010 4916 4925
mp 4693 1603 1603
intro 4927
intro 4928
mp 4741 1603 4929
intro 4930
dne 4931
mp 4693 4926 4932
refl 1022
law 4934
subst 4827 5 1 4933 4935
subst 4816 3323 17 4826 4936
mp 4917 1603 1603
intro 4938
intro 4939
mp 4919 1603 4940
intro 4941
dne 4942
subst 4814 1022 17 4937 4943
mp 4813 1603 4944
intro 4945
gen 4946
mp 4744 4812 4947
intro 4948
dne 4949
mp 37 1603 4950
intro 4951
gen 4952
mp 4634 4738 4953
intro 4954
dne 4955
intro 4956
intro 4957
gen 4958
gen 4959
intro 4960
gen 4961
mp 4585 4628 4962
gen 4963
mp 1494 4555 4964
intro 4965
imp 501 89
all 4967
imp 4968 89
imp 1475 4969
all 4970
imp 415 89
all 4972
imp 4973 89
ind 1475
spec 4972 51 1603
spec 1052 1 1603
mp 1052 4976 4977
intro 4978
mp 4974 4975 4979
imp 3258 89
all 4981
imp 4982 89
* 1 17
spec 4981 4984 1603
* 117 367
s 4986
+ 4987 1
= 4988 3233
imp 4989 89
all 4990
imp 4991 89
+ 3238 4986
= 17 4993
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
imp 4992 4998
imp 4999 89
imp 5000 89
imp 3230 5001
imp 5002 89
imp 5003 89
imp 362 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 552 5012
* 117 454
s 5014
+ 5015 1
= 5016 476
imp 5017 89
all 5018
imp 5019 89
+ 481 5014
= 17 5021
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
imp 5020 5026
imp 5027 89
imp 5028 89
imp 3297 5029
imp 5030 89
imp 5031 89
imp 362 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 5037 89
all 5038
imp 5039 89
imp 1508 5040
all 5041
spec 1471 17 1603
spec 5042 5 5043
spec 5013 1 5044
mp 1441 5045 1603
mp 1468 4985 5046
intro 5047
mp 4983 1603 5048
intro 5049
gen 5050
mp 1474 1603 5051
intro 5052
dne 5053
intro 5054
gen 5055
mp 4971 4980 5056
gen 5057
mp 1477 4966 5058
intro 5059
* 132 367
s 5061
+ 5062 1
= 5063 3233
imp 5064 89
all 5065
imp 5066 89
+ 3238 5061
= 17 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5067 5073
imp 5074 89
imp 5075 89
imp 3230 5076
imp 5077 89
imp 5078 89
imp 362 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 89
all 5085
imp 5086 89
* 230 454
s 5088
+ 5089 1
= 5090 4644
imp 5091 89
all 5092
imp 5093 89
+ 4649 5088
= 17 5095
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
imp 5094 5100
imp 5101 89
imp 5102 89
imp 4641 5103
imp 5104 89
imp 5105 89
imp 362 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
= 7 1144
imp 5115 89
all 5116
imp 5117 89
* 1 1144
+ 5119 5
= 367 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
imp 5127 297
imp 4638 5128
all 5129
all 5130
imp 5131 89
imp 5102 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 1274 297
imp 4772 5140
all 5141
all 5142
imp 5143 89
imp 4791 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
all 5150
imp 5151 89
= 565 1362
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 1360 5157
imp 5158 89
imp 5159 297
imp 1354 5160
all 5161
all 5162
imp 5163 89
imp 1350 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
all 5172
all 5173
spec 1385 5 1603
spec 5174 1 5175
spec 1383 251 5176
spec 5152 804 5177
* 367 506
s 5179
+ 5180 1
= 5181 4778
imp 5182 89
all 5183
imp 5184 89
+ 4783 5179
= 17 5186
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
imp 5193 89
imp 4775 5194
imp 5195 89
imp 5196 89
imp 362 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
= 174 2576
imp 5206 89
all 5207
imp 5208 89
imp 5209 934
all 5210
all 5211
* 454 565
s 5213
+ 5214 1
s 1833
* 5216 5
s 5217
= 5215 5218
imp 5219 89
all 5220
imp 5221 89
* 1 5218
+ 5223 5213
= 17 5224
imp 5225 89
all 5226
imp 5227 89
imp 5228 89
imp 5222 5229
imp 5230 89
imp 5231 89
imp 5212 5232
imp 5233 89
imp 5234 89
imp 362 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
= 117 355
imp 5244 89
all 5245
imp 5246 89
imp 5247 89
imp 353 5248
imp 5249 89
= 230 290
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 288 5255
imp 5256 89
= 230 975
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
imp 974 5262
imp 5263 89
imp 5257 5264
imp 4772 5265
all 5266
all 5267
= 117 5186
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5185 5273
imp 5274 89
imp 5275 89
imp 5268 5276
imp 5277 89
imp 5278 89
imp 5250 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
spec 5241 5 1603
spec 5282 1 1603
* 51 117
s 5287
= 347 5288
imp 5289 89
all 5290
imp 5291 89
* 1 5288
+ 5293 51
= 132 5294
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 5292 5299
imp 5300 89
= 420 449
imp 5302 89
all 5303
imp 5304 89
= 420 939
imp 5306 89
all 5307
imp 5308 89
* 51 132
s 5310
= 7 5311
imp 5312 89
all 5313
imp 5314 89
* 1 5311
+ 5316 5
= 230 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 5315 5322
imp 5323 89
* 51 17
s 5325
= 7 5326
imp 5327 89
all 5328
imp 5329 89
* 1 5326
+ 5331 5
= 117 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5330 5337
imp 5338 89
imp 5324 5339
imp 5309 5340
spec 5130 0 1603
spec 5341 51 5342
spec 424 230 1603
mp 5305 5343 5344
mp 5301 5345 1603
mp 362 1603 5346
= 5 454
imp 5348 89
* 371 230
s 5350
= 568 5351
imp 5352 89
all 5353
imp 5354 89
* 1 5351
+ 5356 566
= 367 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5355 5362
imp 5363 89
+ 371 1
= 5365 1833
imp 5366 89
all 5367
imp 5368 89
s 251
+ 5370 1
= 5371 2909
imp 5372 89
all 5373
imp 5374 89
* 5370 367
s 5376
= 7 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 5
= 454 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
* 5370 132
s 5391
= 7 5392
imp 5393 89
all 5394
imp 5395 89
* 1 5392
+ 5397 5
= 230 5398
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
imp 5396 5403
imp 5404 89
imp 5390 5405
imp 5375 5406
* 1 506
imp 1369 5127
imp 5209 5409
all 5410
spec 5411 6 1603
spec 5407 5408 5412
= 391 5
imp 5414 89
all 5415
imp 5416 89
= 5371 6
imp 5418 89
all 5419
imp 5420 89
imp 5417 5421
spec 180 6 1603
spec 5422 454 5423
mp 1916 5424 1603
mp 5369 5413 5425
= 391 565
imp 5427 89
all 5428
imp 5429 89
* 251 367
s 5431
= 7 5432
imp 5433 89
all 5434
imp 5435 89
* 1 5432
+ 5437 5
= 454 5438
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
imp 5436 5443
imp 5444 89
= 970 5377
imp 5446 89
all 5447
imp 5448 89
+ 5382 968
= 454 5450
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
imp 5449 5455
imp 5456 89
imp 5445 5457
imp 5430 5458
* 371 454
s 5460
= 921 5461
imp 5462 89
all 5463
imp 5464 89
* 1 5461
+ 5466 919
= 506 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 1369 5474
imp 3556 5475
all 5476
spec 5477 5 1603
spec 5459 1 5478
mp 1916 5479 1603
all 5411
s 918
= 174 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 1402
all 5487
all 5488
= 391 2909
imp 5490 89
all 5491
imp 5492 89
imp 338 5445
imp 5493 5494
imp 5489 5495
s 1702
= 174 5497
imp 5498 89
all 5499
imp 5500 89
* 173 565
s 5502
= 7 5503
imp 5504 89
all 5505
imp 5506 89
* 1 5503
+ 5508 5
= 967 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5507 5514
imp 5515 89
imp 5516 1369
imp 5501 5517
all 5518
all 5519
imp 5127 1369
imp 5209 5521
imp 5520 5522
all 5523
* 173 967
s 5525
= 7 5526
imp 5527 89
all 5528
imp 5529 89
* 1 5526
+ 5531 5
= 918 5532
imp 5533 89
all 5534
imp 5535 89
imp 5536 89
imp 5530 5537
imp 5538 89
imp 5539 1401
imp 1259 5540
all 5541
all 5542
imp 1274 1401
imp 1409 5544
imp 5543 5545
all 5546
all 5547
* 173 918
s 5549
= 7 5550
imp 5551 89
all 5552
imp 5553 89
* 1 5550
+ 5555 5
= 1702 5556
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
imp 5554 5561
imp 5562 89
= 967 1267
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
imp 1265 5568
imp 5569 89
imp 5563 5570
imp 1259 5571
all 5572
all 5573
= 506 1315
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 1313 5579
imp 5580 89
imp 5581 5516
imp 1409 5582
imp 5574 5583
all 5584
all 5585
all 5586
* 173 1702
s 5588
= 7 5589
imp 5590 89
all 5591
imp 5592 89
* 1 5589
+ 5594 5
= 1813 5595
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 5593 5600
imp 5601 89
imp 5602 1274
imp 1259 5603
all 5604
all 5605
imp 1416 5539
imp 1409 5607
imp 5606 5608
all 5609
all 5610
all 5611
all 5612
= 1917 1394
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 1392 5618
imp 5619 89
imp 5620 1274
imp 1259 5621
all 5622
all 5623
= 1702 1267
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 1265 5629
imp 5630 89
imp 1416 5631
imp 1409 5632
imp 5624 5633
all 5634
all 5635
all 5636
all 5637
all 5638
spec 1425 230 1603
spec 5639 132 5640
spec 5613 117 5641
spec 5587 17 5642
spec 5548 939 5643
spec 5524 5 5644
spec 5496 1 5645
mp 5481 5646 1603
mp 4638 5647 1603
mp 297 5648 1603
mp 5127 5480 5649
mp 5364 5426 5650
intro 5651
= 25 506
imp 5653 89
all 5654
imp 5655 89
imp 4615 89
imp 5657 5417
imp 126 5658
spec 215 5 1603
spec 5659 454 5660
= 391 6
imp 5662 89
all 5663
imp 5664 89
imp 5665 126
spec 1079 5 1603
spec 5666 454 5667
mp 4638 5668 1603
mp 5656 5661 5669
mp 5349 5670 1603
mp 1916 5652 5671
mp 580 1603 5672
intro 5673
* 17 967
s 5675
+ 5676 1
s 6
* 5678 132
s 5679
= 5677 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 5675
= 230 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
subst 3410 5 454 1603 3412
s 2909
* 5695 132
s 5696
= 970 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 968
= 230 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
* 1833 117
s 5711
= 7 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 5
= 132 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
= 1722 5712
imp 5726 89
all 5727
imp 5728 89
+ 5717 454
= 132 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5729 5735
imp 5736 89
* 2909 132
s 5738
= 1834 5739
imp 5740 89
all 5741
imp 5742 89
* 1 5739
+ 5744 506
= 230 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5743 5750
imp 5751 89
= 7 5739
imp 5753 89
all 5754
imp 5755 89
+ 5744 5
= 230 5757
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 5756 5762
imp 5763 89
= 454 1
imp 5764 5765
imp 5752 5766
* 2576 230
s 5768
= 174 5769
imp 5770 89
all 5771
imp 5772 89
* 1 5769
+ 5774 17
= 367 5775
imp 5776 89
all 5777
imp 5778 89
imp 5779 89
imp 5773 5780
imp 5781 89
= 7 5769
imp 5783 89
all 5784
imp 5785 89
+ 5774 5
= 367 5787
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 5786 5792
imp 5793 89
imp 5794 109
imp 5782 5795
all 5796
= 174 5432
imp 5798 89
all 5799
imp 5800 89
+ 5437 17
= 454 5802
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
imp 5801 5807
imp 5808 89
imp 5445 109
imp 5809 5810
all 5811
all 5812
= 506 319
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
imp 317 5818
imp 5819 89
= 506 331
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 330 5825
imp 5826 89
imp 5827 109
imp 5820 5828
all 5829
all 5830
all 5831
spec 344 117 1603
spec 5832 17 5833
spec 5813 454 5834
spec 5797 367 5835
spec 5767 1 5836
* 1833 230
s 5838
= 1722 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 454
= 367 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
= 1834 1833
imp 5853 89
all 5854
imp 5855 89
= 2910 2909
imp 5857 89
all 5858
imp 5859 89
* 2909 367
s 5861
= 7 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 5
= 454 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
imp 5875 5764
imp 5860 5876
spec 5411 454 1603
spec 5877 367 5878
spec 97 939 1603
mp 5856 5879 5880
mp 5852 5881 1603
mp 5737 5837 5882
= 174 1188
imp 5884 89
all 5885
imp 5886 89
* 1 1188
+ 5888 17
= 230 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5887 5894
imp 5895 89
subst 5896 5 454 1603 1603
mp 5725 5883 5897
subst 5710 367 1 5898 1603
subst 5693 454 5 5694 5899
mp 580 1603 5900
intro 5901
mp 5349 5674 5902
intro 5903
dne 5904
intro 5905
intro 5906
gen 5907
gen 5908
mp 4641 1603 5909
mp 5102 5910 1603
intro 5911
mp 5105 5347 5912
intro 5913
mp 5108 5286 5914
intro 5915
mp 5284 5285 5916
intro 5917
intro 5918
mp 5131 1603 1603
intro 5920
intro 5921
mp 5133 1603 5922
intro 5923
dne 5924
mp 5131 5919 5925
intro 5926
mp 5102 1603 1603
intro 5928
intro 5929
mp 5133 1603 5930
intro 5931
dne 5932
mp 5102 5927 5933
intro 5934
mp 5134 5935 1603
mp 5243 1603 5936
intro 5937
gen 5938
mp 5136 1603 5939
intro 5940
dne 5941
mp 5205 1603 5942
intro 5943
gen 5944
mp 5139 5178 5945
intro 5946
dne 5947
intro 5948
mp 1350 1603 1603
intro 5950
intro 5951
mp 1431 1603 5952
intro 5953
dne 5954
mp 1350 5949 5955
intro 5956
mp 1429 1603 1603
intro 5958
intro 5959
mp 1431 1603 5960
intro 5961
dne 5962
mp 1429 5957 5963
intro 5964
mp 1432 1603 1603
intro 5966
intro 5967
mp 1434 1603 5968
intro 5969
dne 5970
mp 1432 5965 5971
intro 5972
mp 362 1603 1603
intro 5974
intro 5975
mp 1434 1603 5976
intro 5977
dne 5978
mp 362 5973 5979
intro 5980
mp 1435 5981 1603
mp 5114 1603 5982
intro 5983
gen 5984
mp 1437 1603 5985
intro 5986
dne 5987
mp 5087 1603 5988
intro 5989
gen 5990
mp 1440 1603 5991
intro 5992
dne 5993
intro 5994
gen 5995
gen 5996
gen 5997
mp 1472 5060 5998
intro 5999
* 251 454
s 6001
= 7 6002
imp 6003 89
all 6004
imp 6005 89
* 1 6002
+ 6007 5
= 506 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6006 6013
imp 6014 89
imp 6015 89
all 6016
imp 1401 89
all 6018
imp 6019 89
= 967 290
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 288 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
all 6030
spec 447 367 1603
spec 6031 230 6032
spec 6020 5 6033
= 174 6002
imp 6035 89
all 6036
imp 6037 89
+ 6007 17
= 506 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6038 6044
imp 6045 89
* 228 506
s 6047
= 7 6048
imp 6049 89
all 6050
imp 6051 89
* 1 6048
+ 6053 5
= 565 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6052 6059
imp 6060 89
= 174 1147
imp 6062 89
all 6063
imp 6064 89
* 1 1147
+ 6066 17
= 367 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6065 6072
imp 6073 89
= 7 1147
imp 6075 89
all 6076
imp 6077 89
+ 6066 5
= 367 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6078 6084
imp 6085 89
* 228 367
s 6087
= 174 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 17
= 454 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
= 7 6088
imp 6102 89
all 6103
imp 6104 89
+ 6093 5
= 454 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6105 6111
imp 6112 89
imp 6113 109
imp 6101 6114
* 231 454
s 6116
= 174 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 17
= 506 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
= 7 6117
imp 6131 89
all 6132
imp 6133 89
+ 6122 5
= 506 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6134 6140
imp 6141 89
imp 6142 109
imp 6130 6143
all 6144
* 251 506
s 6146
= 174 6147
imp 6148 89
all 6149
imp 6150 89
* 1 6147
+ 6152 17
= 565 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6151 6158
imp 6159 89
= 7 6147
imp 6161 89
all 6162
imp 6163 89
+ 6152 5
= 565 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 109
imp 6160 6173
all 6174
all 6175
= 967 319
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 317 6181
imp 6182 89
= 967 331
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 330 6188
imp 6189 89
imp 6190 109
imp 6183 6191
all 6192
all 6193
all 6194
spec 344 230 1603
spec 6195 132 6196
spec 6176 17 6197
spec 6145 1 6198
spec 6115 5 6199
= 391 132
imp 6201 89
all 6202
imp 6203 89
= 229 230
imp 6205 89
all 6206
imp 6207 89
imp 6061 6113
imp 6208 6209
imp 1354 5517
all 6211
spec 6212 17 1603
spec 6210 1 6213
mp 6204 6214 1603
mp 6015 6215 1603
mp 6086 6200 6216
mp 6074 6217 1603
subst 6061 1 5 6218 1603
mp 6046 1603 6219
intro 6220
gen 6221
mp 6017 6034 6222
intro 6223
dne 6224
intro 6225
intro 6226
intro 6227
gen 6228
gen 6229
gen 6230
gen 6231
gen 6232
gen 6233
gen 6234
mp 1426 6000 6235
intro 6236
imp 1135 1095
imp 1061 6238
all 6239
+ 230 17
+ 6241 1
= 6242 5
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
imp 6249 89
imp 1061 6250
imp 6251 89
imp 6252 89
all 6253
+ 367 117
+ 6255 1
= 6256 5
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 1098 6261
imp 6262 89
imp 6263 89
imp 1061 6264
imp 6265 89
imp 6266 89
all 6267
imp 6268 89
spec 1108 118 1603
spec 6269 5 6270
imp 1401 297
imp 505 6272
all 6273
all 6274
imp 6275 89
imp 596 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
all 6282
imp 6283 89
imp 1369 1322
imp 1354 6285
all 6286
all 6287
imp 6288 89
all 6289
= 1779 5
imp 6291 89
all 6292
imp 6293 89
imp 1877 89
all 6295
imp 6296 89
imp 6297 1095
imp 1061 6298
all 6299
= 896 5
imp 6301 89
all 6302
imp 6303 89
imp 1401 1322
imp 505 6305
all 6306
all 6307
imp 6308 89
all 6309
imp 6310 89
imp 6304 6311
imp 6300 6312
imp 1061 6313
= 904 5
imp 6315 89
all 6316
imp 6317 89
imp 5516 1322
imp 1259 6319
all 6320
all 6321
imp 6322 89
all 6323
imp 6324 89
imp 6318 6325
imp 1098 6326
imp 1061 6327
all 6328
= 1692 5
imp 6330 89
all 6331
imp 6332 89
= 918 1267
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
imp 1265 6338
imp 6339 89
imp 6340 1322
imp 1259 6341
all 6342
all 6343
imp 6344 89
all 6345
imp 6346 89
imp 6333 6347
imp 1098 6348
imp 1061 6349
all 6350
all 6351
spec 1335 132 1603
spec 6352 117 6353
spec 6329 17 6354
spec 6314 1 6355
mp 1061 6356 1603
mp 6240 6357 1603
= 1779 6241
imp 6359 89
all 6360
imp 6361 89
= 896 6255
imp 6363 89
all 6364
imp 6365 89
imp 6260 6304
imp 6366 6367
= 904 17
imp 6369 89
all 6370
imp 6371 89
imp 113 6318
imp 6372 6373
all 6374
spec 130 132 1603
spec 6375 4303 6376
spec 6368 1 6377
= 4303 4303
spec 6360 5 1603
refl 4303
law 6381
mp 6379 6380 6382
intro 6383
mp 6362 6378 6384
mp 6246 6385 1603
mp 6294 6358 6386
imp 5516 297
imp 1916 6388
all 6389
all 6390
imp 6391 89
imp 1951 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
* 231 117
s 6401
= 229 6402
imp 6403 89
all 6404
imp 6405 89
* 1 6402
+ 6407 132
= 5 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
= 132 5120
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 5118 6420
imp 6421 89
= 117 5120
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 5118 6427
imp 6428 89
imp 6422 6429
imp 505 6430
all 6431
all 6432
imp 6433 89
imp 6415 6434
imp 6435 89
imp 6436 89
all 6437
imp 6297 1179
imp 1061 6439
all 6440
= 8 367
imp 6442 89
all 6443
imp 6444 89
imp 6445 1245
imp 1061 6446
all 6447
* 449 132
s 6449
= 174 6450
imp 6451 89
all 6452
imp 6453 89
* 1 6450
+ 6455 17
= 5 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6454 6461
imp 6462 89
= 230 1267
imp 6464 89
all 6465
imp 6466 89
imp 6467 89
imp 1265 6468
imp 6469 89
imp 6470 1281
imp 1916 6471
all 6472
all 6473
imp 6474 89
imp 6463 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 1091 6480
imp 6448 6481
imp 1241 6482
imp 1091 1139
imp 1061 6484
all 6485
= 5 6067
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 6065 6491
imp 6492 89
= 367 1362
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 1360 6498
imp 6499 89
= 117 1362
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
imp 1360 6505
imp 6506 89
imp 6500 6507
imp 1259 6508
all 6509
all 6510
imp 6511 89
imp 6493 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 1135 6517
imp 6486 6518
imp 1131 6519
all 6520
spec 1297 1 1603
spec 1296 5 6522
spec 6521 117 6523
spec 6483 17 6524
mp 1057 6525 1603
mp 6441 6526 1603
= 6256 17
imp 6528 89
all 6529
imp 6530 89
= 118 6255
imp 6532 89
all 6533
imp 6534 89
+ 454 132
= 133 6536
imp 6537 89
all 6538
imp 6539 89
+ 6536 1
= 6541 5
imp 6542 89
all 6543
imp 6544 89
imp 6545 1307
imp 6540 6546
= 1779 17
imp 6548 89
all 6549
imp 6550 89
imp 113 6294
imp 6551 6552
all 6553
spec 130 17 1603
spec 6554 6241 6555
spec 6547 5 6556
+ 17 230
= 6558 6241
spec 6533 230 1603
spec 3496 230 3497
mp 6559 6560 6561
intro 6562
mp 6535 6557 6563
mp 6531 6564 1603
mp 122 6527 6565
imp 5539 297
imp 917 6567
all 6568
all 6569
imp 6570 89
imp 3540 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
spec 6577 1 1603
imp 1401 6429
imp 505 6581
all 6582
all 6583
imp 6584 89
imp 6415 6585
imp 6586 89
spec 6395 17 1603
mp 6415 1603 1603
= 391 506
imp 6590 89
all 6591
imp 6592 89
= 230 5438
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 5436 6598
imp 6599 89
= 132 5438
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 5436 6605
imp 6606 89
imp 6600 6607
imp 6593 6608
= 230 1362
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 1360 6614
imp 6615 89
imp 6500 6616
imp 917 6617
all 6618
spec 6619 5 1603
spec 6609 1 6620
mp 505 6621 1603
* 251 565
s 6623
= 7 6624
imp 6625 89
all 6626
imp 6627 89
* 1 6624
+ 6629 5
= 967 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6628 6635
imp 6636 89
imp 6637 6600
imp 6593 6638
imp 5539 6500
imp 917 6640
all 6641
spec 6642 5 1603
spec 6639 1 6643
mp 505 6644 1603
mp 1401 6645 1603
mp 6422 6622 6646
intro 6647
intro 6648
gen 6649
gen 6650
mp 6584 6589 6651
intro 6652
mp 6587 6588 6653
intro 6654
mp 6397 6580 6655
intro 6656
intro 6657
mp 6433 1603 1603
intro 6659
intro 6660
mp 6435 1603 6661
intro 6662
dne 6663
mp 6433 6658 6664
intro 6665
intro 6589
intro 6667
mp 6435 1603 6668
intro 6669
dne 6670
mp 6415 6666 6671
intro 6672
mp 6436 6673 1603
mp 6579 1603 6674
intro 6675
gen 6676
mp 6438 6566 6677
intro 6678
dne 6679
mp 6400 1603 6680
intro 6681
gen 6682
mp 6290 6387 6683
intro 6684
dne 6685
intro 6686
mp 6246 1603 1603
intro 6688
intro 6689
mp 6248 1603 6690
intro 6691
dne 6692
mp 6246 6687 6693
intro 6694
mp 6240 1603 1603
intro 6696
intro 6697
mp 6248 1603 6698
intro 6699
dne 6700
mp 6240 6695 6701
intro 6702
mp 6249 1603 1603
intro 6704
intro 6705
mp 6251 1603 6706
intro 6707
dne 6708
mp 6249 6703 6709
intro 6710
mp 1061 1603 1603
intro 6712
intro 6713
mp 6251 1603 6714
intro 6715
dne 6716
mp 1061 6711 6717
intro 6718
mp 6252 6719 1603
mp 6284 1603 6720
intro 6721
gen 6722
mp 6254 6271 6723
intro 6724
dne 6725
gen 6726
gen 6727
gen 6728
gen 6729
mp 1386 6237 6730
intro 6731
= 174 132
imp 6733 89
all 6734
imp 6735 89
imp 1369 6429
imp 6736 6737
all 6738
all 6739
imp 6740 89
all 6741
imp 6742 89
imp 1091 6743
all 6744
= 25 17
imp 6746 89
all 6747
imp 6748 89
spec 6744 5 1603
spec 97 5 1603
mp 6749 6750 6751
intro 6752
= 174 228
imp 6754 89
all 6755
imp 6756 89
imp 6757 6737
all 6758
all 6759
imp 6760 89
all 6761
imp 6762 89
imp 1186 6763
imp 6744 6764
all 6765
= 2 17
imp 6767 89
all 6768
imp 6769 89
imp 366 1323
all 6771
all 6772
imp 6773 89
all 6774
imp 6775 89
imp 6770 6776
ind 6744
= 0 290
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 288 6783
imp 6784 89
imp 5127 6785
imp 366 6786
all 6787
all 6788
spec 6774 0 1603
= 174 17
imp 6791 89
all 6792
imp 6793 89
spec 186 5 1603
= 391 0
imp 6796 89
all 6797
imp 6798 89
imp 102 5417
imp 6799 6800
= 229 17
imp 6802 89
all 6803
imp 6804 89
= 229 5
imp 6806 89
all 6807
imp 6808 89
imp 113 6809
imp 6805 6810
all 6811
spec 130 6 1603
spec 6812 0 6813
spec 6801 5 6814
mp 366 6815 1603
spec 102 5 1603
mp 6770 6816 6817
mp 6794 6795 6818
intro 6819
dne 6820
intro 6821
intro 6822
gen 6823
gen 6824
mp 6789 6790 6825
intro 6826
intro 6827
mp 6777 6778 6828
mp 1091 1603 1603
= 174 231
imp 6831 89
all 6832
imp 6833 89
imp 1401 1281
imp 6834 6835
all 6836
all 6837
imp 6838 89
all 6839
imp 6840 89
imp 5445 89
all 6842
imp 1369 89
all 6844
imp 6845 89
= 565 290
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 288 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
all 6856
spec 447 230 1603
spec 6857 132 6858
spec 6846 5 6859
imp 5516 6507
imp 453 6861
all 6862
all 6863
imp 6864 89
all 6865
imp 6866 89
* 228 230
s 6868
= 174 6869
imp 6870 89
all 6871
imp 6872 89
* 1 6869
+ 6874 17
= 5 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6873 6880
imp 6881 89
imp 6616 6507
imp 1354 6883
all 6884
all 6885
imp 6886 89
imp 6882 6887
imp 6888 89
imp 6889 89
all 6890
= 420 230
imp 6892 89
all 6893
imp 6894 89
= 59 367
imp 6896 89
all 6897
imp 6898 89
imp 6297 6899
imp 1061 6900
all 6901
* 231 367
s 6903
= 174 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 17
= 5 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
= 367 1394
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 1392 6922
imp 6923 89
= 117 1394
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 1392 6929
imp 6930 89
imp 6924 6931
imp 505 6932
all 6933
all 6934
imp 6935 89
imp 6917 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 6297 6941
imp 6902 6942
imp 6895 6943
= 420 367
imp 6945 89
all 6946
imp 6947 89
= 59 454
imp 6949 89
all 6950
imp 6951 89
imp 1091 6952
imp 1061 6953
all 6954
= 5 6039
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6038 6960
imp 6961 89
= 454 5509
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 5507 6967
imp 6968 89
= 117 5509
imp 6970 89
all 6971
imp 6972 89
imp 6973 89
imp 5507 6974
imp 6975 89
imp 6969 6976
imp 1259 6977
all 6978
all 6979
imp 6980 89
imp 6962 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
imp 6445 6986
imp 6955 6987
imp 6948 6988
all 6989
= 506 1267
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 1265 6995
imp 6996 89
imp 6997 1281
imp 1259 6998
all 6999
all 7000
imp 7001 89
imp 1255 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 1091 7007
imp 1248 7008
imp 1241 7009
all 7010
all 7011
spec 1297 5 1603
spec 7012 117 7013
spec 6990 17 7014
spec 6944 1 7015
mp 1131 7016 1603
= 8 454
imp 7018 89
all 7019
imp 7020 89
imp 7021 6899
imp 1061 7022
spec 7023 1 1603
mp 1061 7024 1603
= 133 367
imp 7026 89
all 7027
imp 7028 89
= 25 230
imp 7030 89
all 7031
imp 7032 89
imp 6294 113
imp 7033 7034
spec 130 1 1603
spec 129 117 7036
spec 7035 230 7037
mp 1135 7038 1603
mp 7029 7039 1603
mp 6445 7025 7040
intro 7041
intro 7042
gen 7043
mp 1142 7017 7044
= 904 132
imp 7046 89
all 7047
imp 7048 89
imp 6333 113
imp 5656 7050
spec 129 367 7036
spec 7051 117 7052
* 228 454
s 7054
= 7 7055
imp 7056 89
all 7057
imp 7058 89
* 1 7055
+ 7060 5
= 506 7061
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
imp 7059 7066
imp 7067 89
= 8 506
imp 7069 89
all 7070
imp 7071 89
imp 7068 7072
= 8 565
imp 7074 89
all 7075
imp 7076 89
imp 1401 7077
all 7078
= 8 967
imp 7080 89
all 7081
imp 7082 89
imp 6027 7083
all 7084
all 7085
spec 1302 367 1603
spec 7086 230 7087
spec 7079 17 7088
spec 7073 1 7089
mp 5445 7090 1603
mp 7021 7053 7091
mp 7049 7092 1603
mp 1135 7045 7093
imp 5539 6931
imp 3227 7095
all 7096
all 7097
imp 7098 89
all 7099
imp 7100 89
spec 7099 1 1603
= 5 230
imp 7103 89
= 391 454
imp 7105 89
all 7106
imp 7107 89
= 367 6165
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 6164 7113
imp 7114 89
= 132 6165
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 6164 7120
imp 7121 89
imp 7115 7122
imp 7108 7123
= 230 5509
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
imp 5507 7129
imp 7130 89
imp 6969 7131
imp 1916 7132
all 7133
spec 7134 5 1603
spec 7124 1 7135
mp 1354 7136 1603
* 251 967
s 7138
= 7 7139
imp 7140 89
all 7141
imp 7142 89
* 1 7139
+ 7144 5
= 918 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7143 7150
imp 7151 89
imp 7152 7115
imp 7108 7153
imp 5563 6969
imp 1916 7155
all 7156
spec 7157 5 1603
spec 7154 1 7158
mp 1354 7159 1603
mp 5516 7160 1603
mp 6616 7137 7161
intro 7162
spec 5659 230 5660
spec 5666 230 5667
mp 453 7165 1603
mp 1876 7164 7166
mp 7104 7167 1603
mp 1354 7163 7168
mp 6507 1603 7169
intro 7170
* 6 506
s 7172
= 174 7173
imp 7174 89
all 7175
imp 7176 89
* 1 7173
+ 7178 17
= 132 7179
imp 7180 89
all 7181
imp 7182 89
imp 7183 89
imp 7177 7184
imp 7185 89
subst 3410 5 230 1603 3412
* 449 565
s 7188
= 7 7189
imp 7190 89
all 7191
imp 7192 89
* 1 7189
+ 7194 5
= 967 7195
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
imp 7193 7200
imp 7201 89
* 939 506
s 7203
= 7 7204
imp 7205 89
all 7206
imp 7207 89
* 1 7204
+ 7209 5
= 132 7210
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
imp 7208 7215
imp 7216 89
= 229 7189
imp 7218 89
all 7219
imp 7220 89
+ 7194 132
= 967 7222
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 7221 7227
imp 7228 89
* 939 967
s 7230
= 938 7231
imp 7232 89
all 7233
imp 7234 89
* 1 7231
+ 7236 230
= 918 7237
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
imp 7235 7242
imp 7243 89
= 7 7231
imp 7245 89
all 7246
imp 7247 89
+ 7236 5
= 918 7249
imp 7250 89
all 7251
imp 7252 89
imp 7253 89
imp 7248 7254
imp 7255 89
imp 7256 4814
imp 7244 7257
* 1833 918
s 7259
= 174 7260
imp 7261 89
all 7262
imp 7263 89
* 1 7260
+ 7265 17
= 1702 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7264 7271
imp 7272 89
= 7 7260
imp 7274 89
all 7275
imp 7276 89
+ 7265 5
= 1702 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7277 7283
imp 7284 89
imp 7285 109
imp 7273 7286
all 7287
* 251 1702
s 7289
= 174 7290
imp 7291 89
all 7292
imp 7293 89
* 1 7290
+ 7295 17
= 1813 7296
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
imp 7294 7301
imp 7302 89
= 7 7290
imp 7304 89
all 7305
imp 7306 89
+ 7295 5
= 1813 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7307 7313
imp 7314 89
imp 7315 109
imp 7303 7316
all 7317
all 7318
= 1917 319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 317 7324
imp 7325 89
= 1917 331
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 330 7331
imp 7332 89
imp 7333 109
imp 7326 7334
all 7335
all 7336
all 7337
spec 344 565 1603
spec 7338 506 7339
spec 7319 230 7340
spec 7288 117 7341
spec 7258 1 7342
mp 7229 7343 1603
mp 7202 7344 1603
subst 7217 117 1 7345 1603
intro 7346
* 6 967
s 7348
= 174 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 17
= 918 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
= 1 367
refl 230
law 7364
subst 7363 230 5 7187 7365
subst 7362 5 230 7366 1603
mp 7202 7347 7367
subst 7186 230 5 7187 7368
mp 6507 1603 7369
intro 7370
mp 7104 7171 7371
intro 7372
dne 7373
intro 7374
intro 7375
gen 7376
gen 7377
mp 6864 7102 7378
intro 7379
intro 7380
mp 6886 1603 1603
intro 7382
intro 7383
mp 6888 1603 7384
intro 7385
dne 7386
mp 6886 7381 7387
intro 7388
mp 6882 1603 1603
intro 7390
intro 7391
mp 6888 1603 7392
intro 7393
dne 7394
mp 6882 7389 7395
intro 7396
mp 6889 7397 1603
mp 7101 1603 7398
intro 7399
gen 7400
mp 6891 7094 7401
intro 7402
dne 7403
mp 6867 1603 7404
intro 7405
gen 7406
mp 6843 6860 7407
intro 7408
dne 7409
mp 6841 1603 7410
intro 7411
gen 7412
mp 6742 6830 7413
intro 7414
dne 7415
intro 7416
= 25 173
imp 7418 89
all 7419
imp 7420 89
imp 191 113
imp 7421 7422
spec 129 198 7036
spec 7423 17 7424
spec 107 1 1603
mp 107 7425 7426
mp 1186 7427 1603
mp 1091 7417 7428
intro 7429
intro 7430
gen 7431
mp 6766 6829 7432
mp 6745 6753 7433
intro 7434
intro 7435
intro 7436
gen 7437
gen 7438
gen 7439
gen 7440
mp 1336 6732 7441
intro 7442
mp 294 1603 1603
intro 7444
intro 7445
mp 296 1603 7446
intro 7447
dne 7448
+ 5 289
= 7450 132
spec 7031 289 1603
* 5 313
+ 17 7453
= 7454 1
= 1 230
refl 132
law 7457
subst 7456 132 290 1603 7458
= 25 42
spec 15 5 1603
spec 7460 289 7461
subst 7455 290 132 7459 7462
mp 7451 7452 7463
intro 7464
mp 7033 1603 7465
intro 7466
gen 7467
mp 293 7449 7468
intro 7469
dne 7470
intro 7471
gen 7472
gen 7473
gen 7474
gen 7475
mp 1303 7443 7476
intro 7477
= 7 132
imp 7479 89
all 7480
imp 7481 89
* 6 230
s 7483
* 7484 1
* 6869 17
s 7486
= 7485 7487
imp 7488 89
all 7489
imp 7490 89
imp 7482 7491
all 7492
imp 7493 89
all 7494
imp 209 1139
imp 1061 7496
all 7497
* 6 367
s 7499
* 7500 1
* 5432 17
s 7502
= 7501 7503
imp 7504 89
all 7505
imp 7506 89
imp 1186 7507
all 7508
imp 7509 89
all 7510
imp 7511 89
imp 7498 7512
imp 1131 7513
spec 1203 17 1603
spec 7514 5 7515
mp 1241 7516 1603
mp 1248 7517 1603
= 391 6869
imp 7519 89
all 7520
imp 7521 89
+ 6874 117
= 5 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7522 7528
imp 7529 89
imp 1369 6507
imp 1354 7531
all 7532
all 7533
imp 7534 89
imp 7530 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
* 313 5
s 7541
* 312 230
+ 7543 17
* 7542 7544
+ 230 7545
= 7546 319
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 317 7551
imp 7552 89
* 6904 117
s 7554
* 6903 454
+ 7556 132
* 7555 7557
+ 454 7558
= 7559 1267
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 1265 7564
imp 7565 89
imp 1274 7566
imp 1259 7567
all 7568
all 7569
imp 7570 89
imp 7553 7571
imp 7572 89
s 298
* 283 132
+ 7575 5
* 7574 7576
+ 132 7577
spec 7538 7578 1603
= 25 312
imp 7580 89
all 7581
imp 7582 89
imp 126 5665
spec 180 5 1603
spec 7584 283 7585
= 133 312
imp 7587 89
all 7588
imp 7589 89
= 25 132
imp 7591 89
all 7592
imp 7593 89
= 118 230
imp 7595 89
all 7596
imp 7597 89
imp 6294 126
imp 7598 7599
= 133 17
imp 7601 89
all 7602
imp 7603 89
imp 113 1307
imp 7604 7605
all 7606
spec 130 5 1603
spec 7607 117 7608
spec 7600 283 7609
mp 7594 7610 1603
+ 5310 1
= 7612 312
imp 7613 89
all 7614
imp 7615 89
= 133 5310
imp 7617 89
all 7618
imp 7619 89
* 51 230
= 1779 7621
imp 7622 89
all 7623
imp 7624 89
+ 7621 1
= 7626 5
imp 7627 89
all 7628
imp 7629 89
imp 7630 6294
imp 7625 7631
imp 113 6304
imp 1882 7633
all 7634
spec 130 117 1603
spec 7635 5287 7636
spec 7632 283 7637
= 117 5287
imp 4814 6294
spec 115 117 1603
spec 7640 5287 7641
= 1 5310
spec 56 117 1603
refl 5287
law 7645
subst 7643 5287 117 7644 7646
mp 7639 7642 7647
mp 7620 7638 7648
= 133 132
imp 7650 89
all 7651
imp 7652 89
= 420 251
imp 7654 89
all 7655
imp 7656 89
= 420 228
imp 7658 89
all 7659
imp 7660 89
= 7626 236
imp 7662 89
all 7663
imp 7664 89
imp 6294 7665
imp 7661 7666
= 420 231
imp 7668 89
all 7669
imp 7670 89
+ 5325 1
= 7672 526
imp 7673 89
all 7674
imp 7675 89
imp 113 7676
imp 7671 7677
all 7678
= 7672 153
imp 7680 89
all 7681
imp 7682 89
imp 113 7683
imp 1241 7684
all 7685
all 7686
spec 162 51 1603
spec 7687 173 7688
spec 7679 117 7689
spec 7667 117 7690
spec 424 17 1603
mp 7657 7691 7692
spec 97 117 1603
mp 7653 7693 7694
mp 7616 7649 7695
mp 7590 7611 7696
mp 7583 7586 7697
mp 317 1603 7698
* 1 7576
+ 7700 132
* 7701 284
+ 7702 5
= 7578 7703
spec 7548 7701 1603
s 1218
* 7706 7544
+ 230 7707
* 1 7544
+ 7709 230
* 7710 313
+ 7711 17
= 7708 7712
* 6869 1
s 7714
* 6868 367
+ 7716 5
* 7715 7717
+ 367 7718
* 1 7717
+ 7720 367
* 7721 6869
+ 7722 5
= 7719 7723
all 7724
* 6904 1
s 7726
* 6903 17
+ 7728 5
* 7727 7729
+ 17 7730
* 1 7729
+ 7732 17
* 7733 6904
+ 7734 5
= 7731 7735
all 7736
all 7737
spec 1216 283 1603
spec 7738 132 7739
spec 7725 5 7740
spec 7713 1 7741
mp 7704 7705 7742
intro 7743
mp 7550 7699 7744
intro 7745
mp 7553 1603 7746
* 1261 1
= 7748 7558
imp 7749 89
all 7750
imp 7751 89
* 6002 1
= 7753 5
imp 7754 89
all 7755
imp 7756 89
+ 506 5
= 7758 6039
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 6038 7763
imp 7764 89
imp 7757 7765
imp 6046 7766
+ 7716 117
* 7487 7768
= 174 6048
imp 7770 89
all 7771
imp 7772 89
+ 6053 17
= 565 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7773 7779
imp 7780 89
* 6048 1
= 7782 5
imp 7783 89
all 7784
imp 7785 89
+ 565 5
= 7787 7774
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 7773 7792
imp 7793 89
imp 7786 7794
imp 7781 7795
all 7796
= 174 6624
imp 7798 89
all 7799
imp 7800 89
+ 6629 17
= 967 7802
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 7801 7807
imp 7808 89
* 6624 1
= 7810 5
imp 7811 89
all 7812
imp 7813 89
+ 967 5
= 7815 7802
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7801 7820
imp 7821 89
imp 7814 7822
imp 7809 7823
all 7824
all 7825
= 918 319
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 317 7831
imp 7832 89
+ 918 5
= 7834 319
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 317 7839
imp 7840 89
imp 1222 7841
imp 7833 7842
all 7843
all 7844
all 7845
spec 1236 367 1603
spec 7846 230 7847
spec 7826 5 7848
spec 7797 1 7849
spec 7767 7769 7850
mp 1274 7851 1603
= 7748 7555
imp 7853 89
all 7854
imp 7855 89
* 449 454
s 7857
* 7858 132
s 7859
= 7753 7860
imp 7861 89
all 7862
imp 7863 89
* 7860 5
= 7753 7865
imp 7866 89
all 7867
imp 7868 89
imp 7864 7869
= 7782 17
imp 7871 89
all 7872
imp 7873 89
= 7782 69
imp 7875 89
all 7876
imp 7877 89
imp 7874 7878
all 7879
spec 1076 7484 1603
spec 7880 7487 7881
spec 7870 7768 7882
= 7 367
imp 7884 89
all 7885
imp 7886 89
* 6 454
s 7888
* 7889 1
= 7890 7860
imp 7891 89
all 7892
imp 7893 89
imp 7887 7894
spec 7895 5 1603
mp 1259 7896 1603
mp 7856 7883 7897
mp 7752 7852 7898
intro 7899
intro 7900
gen 7901
gen 7902
mp 7570 7747 7903
intro 7904
mp 7573 7579 7905
intro 7906
mp 7540 1603 7907
intro 7908
gen 7909
mp 7495 7518 7910
intro 7911
dne 7912
intro 7913
intro 7914
intro 7915
gen 7916
gen 7917
gen 7918
gen 7919
mp 1298 7478 7920
intro 7921
mp 317 1603 1603
intro 7923
intro 7924
mp 325 1603 7925
intro 7926
dne 7927
mp 317 1603 7928
mp 323 1603 1603
intro 7930
intro 7931
mp 325 1603 7932
intro 7933
dne 7934
+ 367 17
= 7936 7523
imp 7937 89
all 7938
imp 7939 89
= 7714 17
imp 7941 89
all 7942
+ 454 117
+ 6909 132
= 7944 7945
imp 7946 89
all 7947
imp 7948 89
* 8 6869
+ 7950 117
= 7936 7951
spec 7947 8 1603
* 18 6904
+ 7954 132
= 3495 7955
* 5 6869
+ 7957 117
= 1 454
refl 367
law 7960
subst 7959 367 7958 1603 7961
* 17 6904
+ 7963 132
+ 7964 1
= 7965 7955
* 6904 5
= 1 7967
refl 7714
law 7969
subst 7968 7714 17 1603 7970
subst 4817 17 7714 7971 4825
+ 7964 7967
= 7973 1
* 132 230
* 1 7975
* 5 7975
+ 1022 117
+ 7977 7978
+ 5 7979
+ 3323 7980
+ 7976 7981
+ 1 7982
= 1 7955
= 7955 1
+ 7977 1022
+ 5 7986
+ 3323 7987
+ 7976 7988
+ 1 7989
+ 7990 117
* 230 367
* 5 7992
* 17 7992
+ 7994 4815
+ 17 7995
+ 368 7996
+ 7993 7997
+ 5 7998
+ 7999 132
= 8000 1
+ 7989 117
+ 1 8002
+ 7998 132
+ 5 8004
= 8005 8
= 8004 1
+ 7988 117
+ 7976 8008
+ 7997 132
+ 7993 8010
+ 7993 1
= 8011 8012
= 8010 1
+ 7987 117
+ 3323 8015
+ 7996 132
+ 368 8017
+ 368 1
= 8018 8019
= 8017 1
+ 7986 117
+ 5 8022
+ 7995 132
+ 17 8024
= 8025 25
+ 7995 1
+ 4815 1
+ 7994 8028
= 8027 8029
* 367 454
* 117 8031
+ 8032 5
+ 8033 1
+ 8032 8
= 8034 8035
all 8036
spec 23 7977 1603
spec 8037 1022 8038
spec 8030 117 8039
refl 8023
law 8041
subst 8026 8022 7979 8040 8042
+ 7996 1
+ 17 8027
= 8044 8045
+ 117 8
= 164 8047
all 8048
spec 23 5 1603
spec 8049 7986 8050
spec 8046 117 8051
subst 8021 8023 7980 8043 8052
refl 8016
law 8054
subst 8020 8015 7980 8053 8055
+ 7997 1
+ 368 8044
= 8057 8058
* 17 454
+ 8060 5
+ 8061 1
+ 8060 8
= 8062 8063
all 8064
spec 23 3323 1603
spec 8065 7987 8066
spec 8059 117 8067
subst 8014 8016 7981 8056 8068
refl 8009
law 8070
subst 8013 8008 7981 8069 8071
+ 7998 1
+ 7993 8057
= 8073 8074
* 17 8031
+ 8076 5
+ 8077 1
+ 8076 8
= 8078 8079
all 8080
spec 23 7976 1603
spec 8081 7988 8082
spec 8075 117 8083
subst 8007 8009 7982 8072 8084
refl 8003
law 8086
subst 8006 8002 7982 8085 8087
+ 7999 1
+ 5 8073
= 8089 8090
spec 23 1 1603
spec 22 7989 8092
spec 8091 117 8093
subst 8001 8003 7983 8088 8094
+ 1 132
= 7955 8096
= 7954 1
+ 7975 230
+ 51 8099
* 13 8100
+ 5 17
+ 7992 367
+ 51 8103
* 8102 8104
= 8105 1
+ 7976 3323
+ 1 8107
+ 8108 7987
+ 7993 368
+ 5 8110
+ 8111 7996
= 8112 1
+ 8107 7987
+ 1 8114
+ 8110 7996
+ 5 8116
= 8117 8
+ 8110 1
+ 7993 8019
= 8119 8120
spec 8081 3323 8082
spec 8121 7987 8122
refl 8115
law 8124
subst 8118 8114 7989 8123 8125
+ 8111 1
+ 5 8119
= 8127 8128
spec 22 8107 8092
spec 8129 7987 8130
subst 8113 8115 7990 8126 8131
* 1 8100
* 5 8100
+ 8133 8134
* 5 8104
* 17 8104
+ 8136 8137
= 8138 1
+ 8108 8134
+ 8111 8137
= 8141 8127
= 8137 1
* 5 51
* 5 8099
+ 8144 8145
* 17 51
* 17 8103
+ 8147 8148
= 8149 1
+ 5 8145
+ 17 8148
= 8152 25
+ 7992 1
* 17 8154
+ 7994 70
= 8155 8156
* 117 8
+ 153 623
= 8158 8159
all 8160
spec 74 5 1603
spec 8161 7975 8162
spec 8157 230 8163
refl 8151
law 8165
subst 8153 8145 7986 8164 8166
+ 1 8148
= 8149 8168
refl 8146
law 8170
subst 8169 8144 5 4002 8171
subst 8150 8151 7987 8167 8172
* 17 420
+ 8147 70
= 8174 8175
spec 8161 51 8162
spec 8176 8099 8177
subst 8143 8146 7987 8173 8178
refl 8140
law 8180
subst 8142 8134 7987 8179 8181
+ 1 8137
= 8138 8183
= 8136 1
* 1 8099
+ 52 8186
* 5 8103
+ 8144 8188
= 8189 1
+ 1 8186
+ 5 8188
= 8192 8
* 5 8154
+ 7993 59
= 8194 8195
spec 74 1 1603
spec 73 7975 8197
spec 8196 230 8198
refl 8191
law 8200
subst 8193 8186 8107 8199 8201
+ 1 8188
= 8189 8203
spec 53 1 1603
refl 8187
law 8206
subst 8204 52 1 8205 8207
subst 8190 8191 8108 8202 8208
* 5 420
+ 8144 59
= 8210 8211
spec 73 51 8197
spec 8212 8099 8213
subst 8185 8187 8108 8209 8214
refl 8135
law 8216
subst 8184 8133 8108 8215 8217
subst 8139 8140 8109 8182 8218
* 8102 1
+ 59 70
= 8220 8221
spec 80 1 1603
spec 79 5 8223
spec 8222 8100 8224
subst 8106 8135 8109 8219 8225
subst 8106 8109 7990 8132 8226
* 13 6869
* 8102 6904
= 8229 8220
= 6904 1
+ 8099 51
+ 8103 51
= 8233 1
+ 51 230
+ 7975 8235
+ 7992 420
+ 51 8154
= 8237 8238
+ 8031 8
+ 8031 1
+ 5 8241
= 8240 8242
all 8243
spec 34 7975 1603
spec 8244 51 8245
spec 8239 230 8246
+ 7975 4293
+ 367 51
+ 7992 8249
= 8250 8154
+ 1 367
= 896 8252
spec 15 230 1603
spec 8253 51 8254
refl 8248
law 8256
subst 8251 4293 8235 8255 8257
+ 8103 1
+ 7992 896
= 8259 8260
+ 8031 5
+ 8262 1
= 8263 8240
all 8264
spec 23 7975 1603
spec 8265 230 8266
spec 8261 51 8267
subst 8234 8248 8236 8258 8268
subst 8234 8236 8100 8247 8269
s 8099
= 1 8233
+ 8099 0
s 8273
+ 8103 0
s 8275
= 8276 198
add0 8099
law 8278
refl 8274
law 8280
subst 8277 8273 8099 8279 8281
addS 8099 0
law 8283
subst 8234 8274 8271 8282 8284
refl 8232
law 8286
subst 8272 8232 8271 8285 8287
= 6904 198
= 6903 1
* 4279 230
* 8235 367
= 8292 1
+ 230 7975
spec 8253 7975 8254
+ 7621 7975
* 51 367
+ 8297 7992
+ 1 7992
= 8298 8299
spec 56 230 1603
refl 8296
law 8302
subst 8300 7621 230 8301 8303
* 8235 1
+ 55 666
= 8305 8306
+ 51 5
* 8308 1
+ 55 59
= 8309 8310
all 8311
spec 80 51 1603
spec 8312 132 8313
spec 8307 230 8314
subst 8293 8296 8294 8304 8315
subst 8293 8294 8099 8295 8316
= 6903 4055
= 231 1
= 1 4293
= 4293 1
+ 132 0
s 8322
= 3913 198
add0 132
law 8325
refl 8323
law 8327
subst 8324 8322 132 8326 8328
addS 132 0
law 8330
subst 8321 8323 228 8329 8331
refl 4291
law 8333
subst 8320 4291 228 8332 8334
subst 8319 4291 4279 4296 8335
refl 6868
law 8337
subst 8318 228 4279 8336 8338
subst 8290 8291 8099 8317 8339
refl 6869
law 8341
subst 8289 6868 8099 8340 8342
subst 8231 8271 8232 8288 8343
subst 8231 8232 8100 8270 8344
refl 8228
law 8346
subst 8230 6869 8100 8345 8347
= 7954 6909
spec 7460 1 7461
refl 7950
law 8351
subst 8349 8 13 8350 8352
subst 8098 8228 8101 8348 8353
subst 8098 8101 7990 8227 8354
refl 7951
law 8356
subst 8097 7950 7990 8355 8357
subst 7985 7991 7983 8095 8358
subst 7984 7951 7983 8359 8357
+ 7980 8108
+ 4815 132
+ 7994 8362
+ 17 8363
+ 8364 8111
= 8365 1
+ 3323 7979
+ 7976 8367
+ 1 8368
+ 5 8369
+ 368 8363
+ 7993 8371
+ 5 8372
+ 17 8373
= 8374 1
+ 5 8368
+ 1 8376
+ 17 8372
+ 5 8378
= 8379 8
= 8378 1
+ 5 8367
+ 7976 8382
+ 17 8371
+ 7993 8384
= 8385 8012
+ 17 8019
+ 368 25
= 8387 8388
+ 5 118
= 8047 8390
all 8391
spec 34 5 1603
spec 8392 3323 8393
spec 8389 7979 8394
refl 8383
law 8396
subst 8386 8382 7981 8395 8397
+ 17 8012
+ 7993 25
= 8399 8400
spec 8392 7976 8393
spec 8401 8367 8402
subst 8381 8383 7982 8398 8403
refl 8377
law 8405
subst 8380 8376 7982 8404 8406
spec 8392 1 8393
spec 32 8368 8408
subst 8375 8377 7983 8407 8409
+ 7979 8108
+ 5 8411
+ 8363 8111
+ 17 8413
= 8414 25
= 8413 1
+ 3323 7978
+ 7976 8417
+ 1 8418
+ 7977 8419
+ 368 8362
+ 7993 8421
+ 5 8422
+ 7994 8423
= 8424 1
+ 7977 8418
+ 1 8426
+ 7994 8422
+ 5 8428
= 8429 8
= 8428 1
+ 7977 8417
+ 7976 8432
+ 7994 8421
+ 7993 8434
= 8435 8012
+ 7994 8019
+ 7994 1
+ 368 8438
= 8437 8439
+ 8032 1
+ 5 8441
= 8035 8442
all 8443
spec 34 7977 1603
spec 8444 3323 8445
spec 8440 7978 8446
refl 8433
law 8448
subst 8436 8432 8367 8447 8449
+ 7994 8012
+ 7993 8438
= 8451 8452
spec 8444 7976 8445
spec 8453 8417 8454
subst 8431 8433 8368 8450 8455
refl 8427
law 8457
subst 8430 8426 8368 8456 8458
+ 7994 8
+ 5 8438
= 8460 8461
spec 8444 1 8445
spec 8462 8418 8463
subst 8425 8427 8369 8459 8464
+ 7978 8108
+ 7977 8466
+ 8362 8111
+ 7994 8468
= 8469 8438
= 8468 1
+ 3323 117
+ 7976 8472
+ 1 8473
+ 1022 8474
+ 368 132
+ 7993 8476
+ 5 8477
+ 4815 8478
= 8479 1
+ 1022 8473
+ 1 8481
+ 4815 8477
+ 5 8483
= 8484 8
= 8483 1
+ 1022 8472
+ 7976 8487
+ 4815 8476
+ 7993 8489
= 8490 8012
+ 4815 8019
+ 368 8028
= 8492 8493
+ 5014 8
+ 5014 1
+ 5 8496
= 8495 8497
all 8498
spec 34 1022 1603
spec 8499 3323 8500
spec 8494 117 8501
refl 8488
law 8503
subst 8491 8487 8417 8502 8504
+ 4815 8012
+ 7993 8028
= 8506 8507
spec 8499 7976 8500
spec 8508 8472 8509
subst 8486 8488 8418 8505 8510
refl 8482
law 8512
subst 8485 8481 8418 8511 8513
+ 4815 8
+ 5 8028
= 8515 8516
spec 8499 1 8500
spec 8517 8473 8518
subst 8480 8482 8419 8514 8519
+ 117 8108
+ 1022 8521
+ 132 8111
+ 4815 8523
= 8524 8028
= 8523 1
+ 117 8107
+ 1 8527
+ 132 8110
+ 5 8529
= 8530 8
= 8529 1
+ 117 3323
+ 7976 8533
+ 132 368
+ 7993 8535
= 8536 8012
= 133 8096
spec 15 117 1603
spec 8538 3323 8539
refl 8534
law 8541
subst 8537 8533 8472 8540 8542
+ 132 8012
+ 7993 133
= 8544 8545
+ 230 8
+ 5 1779
= 8547 8548
all 8549
spec 34 117 1603
spec 8550 7976 8551
spec 8546 3323 8552
subst 8532 8534 8473 8543 8553
refl 8528
law 8555
subst 8531 8527 8473 8554 8556
spec 8550 1 8551
spec 4286 8107 8558
subst 8526 8528 8474 8557 8559
refl 8522
law 8561
subst 8525 8521 8474 8560 8562
+ 8362 1
+ 4815 133
= 8564 8565
+ 5014 5
+ 8567 1
= 8568 8495
all 8569
spec 23 1022 1603
spec 8570 117 8571
spec 8566 8108 8572
subst 8471 8522 8475 8563 8573
subst 8471 8475 8419 8520 8574
refl 8467
law 8576
subst 8470 8466 8419 8575 8577
+ 8363 1
+ 7994 8564
= 8579 8580
spec 8037 7978 8038
spec 8581 8108 8582
subst 8416 8467 8420 8578 8583
subst 8416 8420 8369 8465 8584
refl 8412
law 8586
subst 8415 8411 8369 8585 8587
+ 8364 1
+ 17 8579
= 8589 8590
spec 8049 7979 8050
spec 8591 8108 8592
subst 8366 8412 8370 8588 8593
subst 8366 8370 7983 8410 8594
+ 7980 7714
+ 8364 7967
= 8597 8589
= 7967 1
* 8100 1
* 8104 5
= 8601 1
* 8099 1
+ 55 8603
* 8103 5
+ 348 8605
= 8606 1
+ 1 8603
+ 5 8605
= 8609 8
= 8605 1
* 7975 1
+ 8612 666
* 7992 5
+ 8614 820
= 8615 1
+ 7976 666
+ 7993 820
= 8618 8012
= 822 4055
spec 66 230 1603
spec 8620 1 8621
refl 8617
law 8623
subst 8619 666 3323 8622 8624
+ 1 820
= 8615 8626
= 8614 1
* 132 3323
* 230 368
= 8630 1
* 3286 230
* 1022 1
* 5 666
= 8633 8634
spec 85 132 4184
spec 8635 230 8636
* 691 230
* 663 367
= 8639 4055
spec 3467 1 3468
refl 8638
law 8642
subst 8640 691 3286 8641 8643
= 1 8639
* 820 1
* 367 59
= 8646 8647
all 8648
spec 86 132 1603
spec 8649 1 8650
spec 4200 230 8651
subst 8645 8638 8629 8652 8643
subst 8631 8638 8632 8644 8653
subst 8631 8632 7976 8637 8654
* 132 666
* 230 820
= 8657 666
refl 8656
law 8659
subst 8658 666 3323 8622 8660
* 7992 1
* 230 822
= 8662 8663
spec 8649 230 8650
spec 8664 1 8665
subst 8628 8656 8629 8661 8666
subst 8628 8629 7976 8655 8667
refl 8613
law 8669
subst 8627 8612 7976 8668 8670
subst 8616 8617 8107 8625 8671
* 8103 1
+ 8662 822
= 8673 8674
* 8262 1
* 8031 1
+ 8677 59
= 8676 8678
all 8679
spec 80 7975 1603
spec 8680 230 8681
spec 8675 1 8682
subst 8611 8613 8107 8672 8683
refl 8608
law 8685
subst 8610 8603 8107 8684 8686
+ 1 8605
= 8606 8688
spec 56 1 1603
refl 8604
law 8691
subst 8689 55 1 8690 8692
subst 8607 8608 8108 8687 8693
* 8104 1
+ 55 8673
= 8695 8696
spec 8312 8099 8313
spec 8697 1 8698
subst 8602 8604 8108 8694 8699
= 7967 64
subst 8701 6869 8100 8345 7970
subst 8599 8600 8108 8700 8702
refl 8596
law 8704
subst 8598 7714 8108 8703 8705
+ 1 7967
= 7973 8707
= 7964 1
= 7964 8096
= 7963 1
= 7963 70
refl 7957
law 8713
subst 8712 6869 8100 8345 8714
subst 8711 8134 7987 8179 8715
refl 7958
law 8717
subst 8710 7957 7987 8716 8718
subst 8709 8015 7980 8053 8719
+ 7958 7714
refl 8721
law 8722
subst 8708 7958 7980 8720 8723
subst 7974 8596 8361 8706 8724
subst 7974 8361 7983 8595 8725
subst 7974 7983 7951 8360 8726
subst 7966 7714 17 7972 8727
subst 7956 7958 367 7962 8728
mp 7952 7953 8729
intro 8730
mp 7949 1603 8731
intro 8732
gen 8733
mp 7943 1603 8734
intro 8735
dne 8736
mp 7940 1603 8737
intro 8738
gen 8739
mp 322 7935 8740
intro 8741
dne 8742
mp 1227 7929 8743
intro 8744
intro 8745
intro 8746
gen 8747
gen 8748
gen 8749
gen 8750
gen 8751
mp 1237 7922 8752
intro 8753
+ 3596 17
* 1337 8755
+ 117 8756
= 8757 1
* 5 117
* 1 8759
* 1 806
* 117 117
* 17 8762
* 1 8763
+ 17 806
+ 5 8765
+ 8764 8766
+ 8761 8767
+ 8760 8768
+ 64 8769
* 5 8755
+ 8771 117
* 8772 228
+ 8773 17
= 1 8774
= 8774 1
+ 8764 8765
+ 8761 8777
+ 8760 8778
+ 64 8779
+ 8780 5
* 5 17
* 5 804
* 117 132
* 5 8784
* 132 132
* 117 8786
* 5 8787
+ 117 8784
+ 8788 8789
+ 8785 8790
+ 8783 8791
+ 8782 8792
+ 8793 17
= 8794 1
+ 8779 5
+ 64 8796
+ 8792 17
+ 8782 8798
+ 8782 1
= 8799 8800
= 8798 1
+ 8778 5
+ 8760 8803
+ 8791 17
+ 8783 8805
+ 8783 1
= 8806 8807
= 8805 1
+ 8777 5
+ 8761 8810
+ 8790 17
+ 8785 8812
+ 8785 1
= 8813 8814
= 8812 1
+ 8765 5
+ 8764 8817
+ 8789 17
+ 8788 8819
+ 8788 1
= 8820 8821
= 8819 1
+ 5 806
+ 17 8824
+ 117 25
+ 17 118
= 8826 8827
spec 4287 5 4288
spec 8828 806 8829
+ 806 5
+ 17 8831
+ 8784 17
+ 117 8833
= 8834 118
+ 8784 1
+ 1 8784
= 8836 8837
spec 15 806 1603
spec 8838 5 8839
refl 8832
law 8841
subst 8835 8831 8824 8840 8842
+ 8789 1
+ 117 8836
= 8844 8845
spec 4306 806 4307
spec 8846 5 8847
subst 8823 8832 8825 8843 8848
subst 8823 8825 8766 8830 8849
refl 8818
law 8851
subst 8822 8817 8766 8850 8852
+ 8790 1
+ 8788 8844
= 8854 8855
* 230 230
* 132 8857
* 17 8858
+ 8859 5
+ 8860 1
+ 8859 8
= 8861 8862
all 8863
spec 23 8764 1603
spec 8864 8765 8865
spec 8856 5 8866
subst 8816 8818 8767 8853 8867
refl 8811
law 8869
subst 8815 8810 8767 8868 8870
+ 8791 1
+ 8785 8854
= 8872 8873
* 17 7975
+ 8875 5
+ 8876 1
+ 8875 8
= 8877 8878
all 8879
spec 23 8761 1603
spec 8880 8777 8881
spec 8874 5 8882
subst 8809 8811 8768 8871 8883
refl 8804
law 8885
subst 8808 8803 8768 8884 8886
+ 8792 1
+ 8783 8872
= 8888 8889
* 17 1442
+ 8891 5
+ 8892 1
+ 8891 8
= 8893 8894
all 8895
spec 23 8760 1603
spec 8896 8778 8897
spec 8890 5 8898
subst 8802 8804 8769 8887 8899
refl 8797
law 8901
subst 8801 8796 8769 8900 8902
+ 8793 1
+ 8782 8888
= 8904 8905
+ 8831 1
+ 806 8
= 8907 8908
all 8909
spec 23 64 1603
spec 8910 8779 8911
spec 8906 5 8912
subst 8795 8797 8770 8903 8913
= 8774 42
= 8773 1
+ 8761 17
+ 64 8917
* 8918 3451
+ 8785 117
+ 8782 8920
* 8921 4279
= 8922 1
+ 64 8760
+ 8924 8778
+ 8782 8783
+ 8926 1
+ 8782 8807
= 8927 8928
spec 8910 8760 8911
spec 8929 8778 8930
* 64 3451
* 8917 3451
+ 8932 8933
* 8782 4279
* 8920 4279
+ 8935 8936
= 8937 1
+ 8924 8933
+ 8926 8936
= 8940 8927
= 8936 1
+ 8761 8764
+ 8943 8765
+ 8785 8788
+ 8945 1
+ 8785 8821
= 8946 8947
spec 8880 8764 8881
spec 8948 8765 8949
* 8761 3451
* 17 3451
+ 8951 8952
* 8785 4279
* 117 4279
+ 8954 8955
= 8956 1
+ 8943 8952
+ 8945 8955
= 8959 8946
= 8955 1
+ 8147 806
* 117 51
+ 8963 8784
= 8964 8837
spec 53 17 1603
refl 8962
law 8967
subst 8965 8147 17 8966 8968
* 117 420
+ 8963 623
= 8970 8971
* 132 8
+ 689 691
= 8973 8974
all 8975
spec 74 17 1603
spec 8976 51 8977
spec 8972 117 8978
subst 8961 8962 8765 8969 8979
refl 8958
law 8981
subst 8960 8952 8765 8980 8982
+ 1 8955
= 8956 8984
= 8954 1
* 8761 51
* 8761 117
+ 8987 8988
* 8785 51
* 8785 132
+ 8990 8991
= 8992 1
+ 8761 8988
+ 8785 8991
= 8995 8814
= 8991 1
* 806 117
* 1 8998
* 8784 132
* 5 9000
= 9001 59
* 8784 1
* 117 691
= 9003 9004
all 4197
spec 86 17 1603
spec 9006 117 9007
spec 9005 117 9008
refl 8999
law 9010
subst 9002 8998 8763 9009 9011
* 8785 1
* 5 9003
= 9013 9014
spec 85 806 4184
spec 9015 117 9016
subst 8997 8999 8764 9012 9017
refl 8994
law 9019
subst 8996 8988 8764 9018 9020
+ 1 8991
= 8992 9022
spec 53 8761 1603
refl 8989
law 9025
subst 9023 8987 8761 9024 9026
subst 8993 8994 8943 9021 9027
* 8785 420
+ 8990 9013
= 9029 9030
* 8875 8
* 8875 5
* 8875 1
+ 9033 9034
= 9032 9035
all 9036
spec 74 8761 1603
spec 9037 51 9038
spec 9031 117 9039
subst 8986 8989 8943 9028 9040
refl 8953
law 9042
subst 8985 8951 8943 9041 9043
subst 8957 8958 8944 8983 9044
* 8920 1
+ 9013 623
= 9046 9047
* 8876 1
+ 9034 59
= 9049 9050
all 9051
spec 80 8761 1603
spec 9052 17 9053
spec 9048 3451 9054
subst 8942 8953 8944 9045 9055
subst 8942 8944 8778 8950 9056
refl 8939
law 9058
subst 8941 8933 8778 9057 9059
+ 1 8936
= 8937 9061
= 8935 1
* 64 51
* 64 117
+ 9064 9065
* 8782 51
* 8782 132
+ 9067 9068
= 9069 1
+ 64 9065
+ 8782 9068
= 9072 8800
* 8782 1
* 5 70
= 9074 9075
spec 85 5 4184
spec 9076 117 9077
refl 9071
law 9079
subst 9073 9065 8760 9078 9080
+ 1 9068
= 9069 9082
spec 53 64 1603
refl 9066
law 9085
subst 9083 9064 64 9084 9086
subst 9070 9071 8924 9081 9087
* 8782 420
+ 9067 9074
= 9089 9090
* 806 8
* 806 5
* 806 1
+ 9093 9094
= 9092 9095
all 9096
spec 74 64 1603
spec 9097 51 9098
spec 9091 117 9099
subst 9063 9066 8924 9088 9100
refl 8934
law 9102
subst 9062 8932 8924 9101 9103
subst 8938 8939 8925 9060 9104
* 8921 1
+ 9074 9046
= 9106 9107
* 8831 1
+ 9094 59
= 9109 9110
all 9111
spec 80 64 1603
spec 9112 8917 9113
spec 9108 3451 9114
subst 8923 8934 8925 9105 9115
subst 8923 8925 8780 8931 9116
* 8918 251
* 8921 228
= 9119 9106
= 228 1
spec 8538 51 8539
= 1 4291
= 4291 1
= 8323 198
add0 117
law 9126
refl 3505
law 9128
subst 9125 3504 117 9127 9129
addS 117 0
law 9131
subst 9124 3505 251 9130 9132
refl 3499
law 9134
subst 9123 3499 251 9133 9135
subst 9121 3499 3451 9122 9136
refl 9118
law 9138
subst 9120 251 3451 9137 9139
* 1 228
= 8773 9141
= 8772 1
+ 64 8761
+ 9144 17
+ 8782 8785
+ 9146 1
+ 8782 8814
= 9147 9148
spec 8910 8761 8911
spec 9149 17 9150
= 8772 3495
= 8771 1
* 1 8824
* 5 25
+ 8782 59
= 9155 9156
spec 73 5 8197
spec 9157 806 9158
= 8771 59
= 8755 1
= 8755 42
spec 4188 17 4189
refl 1206
law 9164
subst 9162 790 806 9163 9165
subst 9161 8831 8824 8840 9166
refl 1209
law 9168
subst 9160 1206 8824 9167 9169
subst 9153 9154 9144 9159 9170
refl 1210
law 9172
subst 9152 1209 9144 9171 9173
subst 9143 9145 8918 9151 9174
refl 1211
law 9176
subst 9142 1210 8918 9175 9177
subst 8916 9118 8919 9140 9178
subst 8916 8919 8780 9117 9179
refl 1212
law 9181
subst 8915 1211 8780 9180 9182
subst 8776 8781 8770 8914 9183
subst 8775 1212 8770 9184 9182
+ 8764 8824
+ 8761 9186
+ 8760 9187
+ 64 9188
+ 17 9189
+ 17 8784
+ 8788 9191
+ 8785 9192
+ 8783 9193
+ 8782 9194
+ 117 9195
= 9196 1
+ 17 9188
+ 64 9198
+ 117 9194
+ 8782 9200
= 9201 8800
= 9200 1
+ 17 9187
+ 8760 9204
+ 117 9193
+ 8783 9206
= 9207 8807
= 9206 1
+ 17 9186
+ 8761 9210
+ 117 9192
+ 8785 9212
= 9213 8814
= 9212 1
+ 8764 8825
+ 117 9191
+ 8788 9217
= 9218 8821
refl 9216
law 9220
subst 9219 8825 8766 8830 9221
+ 117 8821
+ 8788 118
= 9223 9224
spec 4287 8764 4288
spec 9225 8824 9226
subst 9215 9216 8767 9222 9227
refl 9211
law 9229
subst 9214 9210 8767 9228 9230
+ 117 8814
+ 8785 118
= 9232 9233
spec 4287 8761 4288
spec 9234 9186 9235
subst 9209 9211 8768 9231 9236
refl 9205
law 9238
subst 9208 9204 8768 9237 9239
+ 117 8807
+ 8783 118
= 9241 9242
spec 4287 8760 4288
spec 9243 9187 9244
subst 9203 9205 8769 9240 9245
refl 9199
law 9247
subst 9202 9198 8769 9246 9248
+ 117 8800
+ 8782 118
= 9250 9251
spec 4287 64 4288
spec 9252 9188 9253
subst 9197 9199 8770 9249 9254
= 8757 118
= 8756 1
+ 1 553
+ 51 9258
* 9259 8824
+ 5 4180
+ 51 9261
* 9262 9191
= 9263 1
+ 8760 8943
+ 64 9265
+ 8824 9266
+ 8783 8945
+ 8782 9268
+ 9191 9269
= 9270 1
+ 8764 806
+ 8761 9272
+ 8760 9273
+ 64 9274
+ 5 9275
+ 8788 8784
+ 8785 9277
+ 8783 9278
+ 8782 9279
+ 17 9280
= 9281 1
+ 5 9274
+ 64 9283
+ 17 9279
+ 8782 9285
= 9286 8800
= 9285 1
+ 5 9273
+ 8760 9289
+ 17 9278
+ 8783 9291
= 9292 8807
= 9291 1
+ 5 9272
+ 8761 9295
+ 17 9277
+ 8785 9297
= 9298 8814
+ 17 8821
+ 8788 25
= 9300 9301
spec 8392 8764 8393
spec 9302 806 9303
refl 9296
law 9305
subst 9299 9295 9186 9304 9306
+ 17 8814
+ 8785 25
= 9308 9309
spec 8392 8761 8393
spec 9310 9272 9311
subst 9294 9296 9187 9307 9312
refl 9290
law 9314
subst 9293 9289 9187 9313 9315
+ 17 8807
+ 8783 25
= 9317 9318
spec 8392 8760 8393
spec 9319 9273 9320
subst 9288 9290 9188 9316 9321
refl 9284
law 9323
subst 9287 9283 9188 9322 9324
+ 17 8800
+ 8782 25
= 9326 9327
spec 8392 64 8393
spec 9328 9274 9329
subst 9282 9284 9189 9325 9330
+ 806 9266
+ 5 9332
+ 8784 9269
+ 17 9334
= 9335 25
= 9334 1
+ 806 9265
+ 64 9338
+ 8784 9268
+ 8782 9340
= 9341 8800
= 9340 1
+ 806 8943
+ 8760 9344
+ 8784 8945
+ 8783 9346
= 9347 8807
= 9346 1
+ 806 8764
+ 8761 9350
+ 8784 8788
+ 8785 9352
= 9353 8814
spec 8838 8764 8839
refl 9351
law 9356
subst 9354 9350 9272 9355 9357
+ 8784 8814
+ 8785 8836
= 9359 9360
+ 7975 8
+ 7975 1
+ 5 9363
= 9362 9364
all 9365
spec 34 806 1603
spec 9366 8761 9367
spec 9361 8764 9368
subst 9349 9351 9273 9358 9369
refl 9345
law 9371
subst 9348 9344 9273 9370 9372
+ 8784 8807
+ 8783 8836
= 9374 9375
spec 9366 8760 9367
spec 9376 8943 9377
subst 9343 9345 9274 9373 9378
refl 9339
law 9380
subst 9342 9338 9274 9379 9381
+ 8784 8800
+ 8782 8836
= 9383 9384
spec 9366 64 9367
spec 9385 9265 9386
subst 9337 9339 9275 9382 9387
refl 9333
law 9389
subst 9336 9332 9275 9388 9390
+ 9191 1
+ 17 8836
= 9392 9393
spec 8049 806 8050
spec 9394 9266 9395
subst 9271 9333 9276 9391 9396
subst 9271 9276 9189 9331 9397
* 51 8824
* 9258 8824
+ 9399 9400
* 51 9191
* 9261 9191
+ 9402 9403
= 9404 1
+ 8824 9400
+ 9191 9403
= 9407 9392
= 9403 1
+ 8760 8764
+ 9144 9410
+ 8783 8788
+ 9146 9412
= 9413 1
+ 8761 9410
+ 64 9415
+ 8785 9412
+ 8782 9417
= 9418 8800
+ 8785 8807
+ 8783 8814
= 9420 9421
+ 8875 1
+ 5 9423
= 8878 9424
all 9425
spec 34 8761 1603
spec 9426 8760 9427
spec 9422 8764 9428
refl 9416
law 9430
subst 9419 9415 9265 9429 9431
spec 9149 9410 9150
subst 9414 9416 9266 9432 9433
* 553 8824
+ 9154 9435
* 5 9191
* 4180 9191
+ 9437 9438
= 9439 1
+ 9144 9435
+ 9146 9438
= 9442 9147
= 9438 1
* 553 5
* 553 806
+ 9445 9446
* 4180 17
* 4180 8784
+ 9448 9449
= 9450 1
+ 8760 9446
+ 8783 9449
= 9453 8807
= 9449 1
* 117 806
* 1 9456
* 132 8784
* 5 9458
= 9459 59
= 9458 1
* 790 117
* 3596 132
= 9463 3286
refl 9462
law 9465
subst 9464 790 806 9163 9466
= 1 9463
* 3596 1
* 132 623
= 9469 9470
spec 4201 17 4202
spec 9471 117 9472
subst 9468 9462 9456 9473 9466
subst 9461 9462 8998 9467 9474
subst 9461 8998 8763 9009 9475
refl 9457
law 9477
subst 9460 9456 8763 9476 9478
spec 4183 806 4185
subst 9455 9457 8764 9479 9480
refl 9452
law 9482
subst 9454 9446 8764 9481 9483
+ 1 9449
= 9450 9485
= 9448 1
* 1 153
* 5 151
= 9489 59
spec 4188 5 4189
refl 9488
law 9492
subst 9490 153 8759 9491 9493
spec 4183 5 4185
subst 9487 9488 8760 9494 9495
refl 9447
law 9497
subst 9486 9445 8760 9496 9498
subst 9451 9452 9410 9484 9499
* 4180 25
+ 9448 4181
= 9501 9502
* 17 230
* 9504 8
* 9504 5
* 9504 1
+ 9506 9507
= 9505 9508
all 9509
spec 74 553 1603
spec 9510 5 9511
spec 9503 806 9512
subst 9444 9447 9410 9500 9513
refl 9441
law 9515
subst 9443 9435 9410 9514 9516
+ 1 9438
= 9439 9518
refl 9436
law 9520
subst 9519 9154 9144 9159 9521
subst 9440 9441 9411 9517 9522
* 9261 1
+ 59 4181
= 9524 9525
spec 79 553 8223
spec 9526 8824 9527
subst 9409 9436 9411 9523 9528
subst 9409 9411 9266 9434 9529
refl 9406
law 9531
subst 9408 9400 9266 9530 9532
+ 1 9403
= 9404 9534
= 9402 1
* 51 806
+ 348 9537
* 51 8784
+ 5325 9539
= 9540 1
+ 5 9537
+ 17 9539
= 9543 25
spec 56 806 1603
refl 9542
law 9546
subst 9544 9537 806 9545 9547
+ 1 9539
= 9540 9549
spec 56 5 1603
refl 9538
law 9552
subst 9550 348 5 9551 9553
subst 9541 9542 8824 9548 9554
* 51 25
+ 5325 55
= 9556 9557
* 51 8
+ 348 55
= 9559 9560
all 9561
spec 74 51 1603
spec 9562 5 9563
spec 9558 806 9564
subst 9536 9538 8824 9555 9565
refl 9401
law 9567
subst 9535 9399 8824 9566 9568
subst 9405 9406 9267 9533 9569
* 9262 1
+ 55 9524
= 9571 9572
spec 8312 9258 8313
spec 9573 8824 9574
subst 9264 9401 9267 9570 9575
subst 9264 9267 9189 9398 9576
* 9259 1206
* 9262 8755
= 9579 9571
refl 9578
law 9581
subst 9580 1206 8824 9167 9582
* 1 8755
= 8756 9584
= 1337 1
+ 9258 51
+ 9261 51
= 9588 1
+ 51 553
+ 1 9590
+ 5 420
+ 51 8
= 9592 9593
spec 34 1 1603
spec 33 51 9595
spec 9594 553 9596
+ 553 51
+ 1 9598
+ 4180 51
+ 5 9600
= 9601 8
+ 4180 1
+ 1 4180
= 9603 9604
spec 15 553 1603
spec 9605 51 9606
refl 9599
law 9608
subst 9602 9598 9590 9607 9609
+ 9261 1
+ 5 9603
= 9611 9612
spec 22 553 8092
spec 9613 51 9614
subst 9589 9599 9591 9610 9615
subst 9589 9591 9259 9597 9616
s 9258
= 1 9588
+ 9258 0
s 9620
+ 9261 0
s 9622
= 9623 198
add0 9258
law 9625
refl 9621
law 9627
subst 9624 9620 9258 9626 9628
addS 9258 0
law 9630
subst 9589 9621 9618 9629 9631
refl 9587
law 9633
subst 9619 9587 9618 9632 9634
= 1337 198
= 236 1
* 3451 1
* 4279 5
= 9639 1
+ 55 623
+ 348 689
= 9642 1
+ 1 623
+ 5 689
= 9645 8
refl 9644
law 9647
subst 9646 623 553 4190 9648
+ 1 689
= 9642 9650
refl 9641
law 9652
subst 9651 55 1 8690 9653
subst 9643 9644 9258 9649 9654
* 4279 1
+ 55 691
= 9656 9657
spec 8312 117 8313
spec 9658 1 9659
subst 9640 9641 9258 9655 9660
= 236 64
refl 256
law 9663
subst 9662 251 3451 9137 9664
subst 9637 9638 9258 9661 9665
refl 1205
law 9667
subst 9636 256 9258 9666 9668
subst 9586 9618 9587 9635 9669
subst 9586 9587 9259 9617 9670
refl 1207
law 9672
subst 9585 1205 9259 9671 9673
subst 9257 9578 9260 9583 9674
subst 9257 9260 9189 9577 9675
refl 1208
law 9677
subst 9256 1207 9189 9676 9678
subst 8758 9190 8770 9255 9679
subst 8758 8770 1212 9185 9680
gen 9681
gen 9682
gen 9683
gen 9684
mp 1217 8754 9685
intro 9686
imp 1186 7491
all 9688
imp 9689 89
all 9690
imp 9691 89
imp 209 9692
all 9693
spec 9693 1 1603
spec 97 1 1603
mp 97 9695 9696
intro 9697
imp 268 7491
all 9699
imp 9700 89
all 9701
imp 9702 89
imp 224 9703
imp 9693 9704
all 9705
= 7 0
imp 9707 89
all 9708
imp 9709 89
imp 9710 1195
all 9711
imp 9712 89
all 9713
imp 9714 89
imp 102 9715
ind 9693
* 6 117
s 9718
* 9719 1
* 284 0
s 9721
= 9720 9722
imp 9723 89
all 9724
imp 9725 89
imp 9710 9726
all 9727
spec 9713 0 1603
spec 186 1 1603
imp 102 191
imp 366 9731
= 391 17
imp 9733 89
all 9734
imp 9735 89
imp 113 5417
imp 9736 9737
all 9738
spec 130 198 1603
spec 9739 0 9740
spec 9732 1 9741
mp 9710 9742 1603
spec 102 1 1603
mp 102 9743 9744
mp 185 9730 9745
intro 9746
dne 9747
intro 9748
gen 9749
mp 9728 9729 9750
intro 9751
intro 9752
mp 9716 9717 9753
spec 7423 5 7424
mp 107 9755 7426
mp 224 9756 1603
mp 209 1603 9757
= 7 228
imp 9759 89
all 9760
imp 9761 89
* 6904 17
s 9763
= 7501 9764
imp 9765 89
all 9766
imp 9767 89
imp 9762 9768
all 9769
imp 9770 89
all 9771
imp 9772 89
* 1147 5
= 9774 7715
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
= 118 117
imp 9781 89
all 9782
imp 9783 89
* 1261 5
= 9785 7727
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 7482 9792
imp 7653 9793
imp 6902 9794
imp 6895 9795
imp 6445 6952
imp 1061 9797
all 9798
* 1356 5
s 7753
= 9800 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 224 9808
imp 7033 9809
imp 9799 9810
imp 6948 9811
all 9812
= 420 454
imp 9814 89
all 9815
imp 9816 89
= 59 506
imp 9818 89
all 9819
imp 9820 89
imp 1135 9821
imp 1061 9822
all 9823
* 1388 5
* 6147 1
s 9826
= 9825 9827
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 224 9834
imp 742 9835
imp 9824 9836
imp 9817 9837
all 9838
all 9839
spec 1163 117 1603
spec 9840 17 9841
spec 9813 17 9842
spec 9796 5 9843
mp 1131 9844 1603
mp 1142 9845 1603
spec 97 17 1603
mp 9784 9846 9847
mp 1409 9848 1603
= 7 231
imp 9850 89
all 9851
imp 9852 89
* 7858 17
s 9854
= 7890 9855
imp 9856 89
all 9857
imp 9858 89
imp 9853 9859
all 9860
imp 9861 89
all 9862
imp 9863 89
= 7 449
imp 9865 89
all 9866
imp 9867 89
* 7173 1
* 7204 17
s 9870
= 9869 9871
imp 9872 89
all 9873
imp 9874 89
imp 9868 9875
all 9876
imp 9877 89
all 9878
imp 9879 89
* 132 9855
+ 9881 17
* 7858 9882
s 9883
= 7890 9884
imp 9885 89
all 9886
imp 9887 89
imp 9853 9888
all 9889
* 17 7715
+ 9891 1
spec 9878 9892 1603
* 1388 1
= 9894 5
imp 9895 89
all 9896
imp 9897 89
s 7967
* 7555 9899
* 117 9899
+ 9901 5
* 6904 9902
s 9903
= 1 9884
* 7858 1
s 9906
* 132 9907
+ 9908 1
* 7858 9909
s 9910
* 7860 9907
= 9911 9912
* 7204 1
s 9914
* 5 9915
+ 9916 1
* 7204 9917
s 9918
* 7204 5
s 9920
* 9921 9915
= 9919 9922
all 9923
spec 1174 6904 1603
spec 9924 117 9925
spec 9913 5 9926
refl 9904
law 9928
subst 9905 9904 9900 9927 9929
= 1 132
imp 9931 89
* 7860 9855
= 7890 9933
imp 9934 89
all 9935
imp 9936 89
* 7204 230
s 9938
= 9894 9939
imp 9940 89
all 9941
imp 9942 89
* 9939 5
= 9894 9944
imp 9945 89
all 9946
imp 9947 89
imp 9943 9948
= 7810 17
imp 9950 89
all 9951
imp 9952 89
= 7810 69
imp 9954 89
all 9955
imp 9956 89
imp 9953 9957
all 9958
* 198 367
s 9960
spec 1076 9961 1603
spec 9959 7555 9962
spec 9949 9899 9963
= 7 230
imp 9965 89
all 9966
imp 9967 89
= 9869 9939
imp 9969 89
all 9970
imp 9971 89
imp 7887 9972
spec 9973 1 1603
spec 215 1 1603
spec 214 132 9975
spec 1079 1 1603
spec 1078 132 9977
mp 9853 9978 1603
mp 6297 9976 9979
mp 9932 9980 1603
mp 9968 9974 9981
mp 7894 9964 9982
mp 9937 1603 9983
intro 9984
* 7204 117
s 9986
* 9939 9987
= 9869 9988
imp 9989 89
all 9990
imp 9991 89
subst 3161 1 132 1603 3181
* 449 506
s 9994
* 9995 1
= 9996 5
imp 9997 89
all 9998
imp 9999 89
* 9899 7555
= 1 9933
* 7860 1
* 1 7860
= 10003 10004
spec 66 7555 1603
spec 10005 9899 10006
refl 9900
law 10008
subst 10002 9900 10001 10007 10009
* 6117 1
= 10011 9855
imp 10012 89
all 10013
imp 10014 89
= 9996 9987
imp 10016 89
all 10017
imp 10018 89
* 9987 5
= 9996 10020
imp 10021 89
all 10022
imp 10023 89
imp 10019 10024
* 939 565
s 10026
* 10027 1
= 10028 17
imp 10029 89
all 10030
imp 10031 89
= 10028 69
imp 10033 89
all 10034
imp 10035 89
imp 10032 10036
all 10037
spec 1076 6088 1603
spec 10038 9899 10039
spec 10025 7555 10040
* 6088 17
= 10042 9899
spec 10013 17 1603
mp 10043 10044 1603
intro 10045
mp 10015 10041 10046
subst 10000 10001 9900 10010 10047
subst 9992 132 1 9993 10048
mp 9937 1603 10049
intro 10050
mp 9932 9985 10051
intro 10052
dne 10053
subst 9898 9900 9904 9930 10054
intro 10055
gen 10056
mp 9890 9893 10057
intro 10058
mp 9880 1603 10059
intro 10060
gen 10061
mp 9777 1603 10062
intro 10063
dne 10064
mp 9864 1603 10065
intro 10066
gen 10067
mp 9780 9849 10068
intro 10069
dne 10070
mp 9773 1603 10071
intro 10072
gen 10073
mp 9691 9758 10074
intro 10075
dne 10076
intro 10077
intro 10078
gen 10079
mp 9706 9754 10080
mp 9694 9698 10081
intro 10082
intro 10083
gen 10084
gen 10085
mp 1204 9687 10086
intro 10087
s 153
* 17 10089
+ 10090 5
* 117 10091
s 10092
= 10093 1
* 17 17
* 5 10095
* 1 10096
+ 4984 8782
+ 10097 10098
+ 51 10099
s 790
* 10101 10089
= 1 10102
= 10102 1
+ 51 8782
+ 51 4984
* 10105 10106
+ 51 806
+ 51 8759
* 10108 10109
= 10110 1
+ 10097 8782
+ 10106 10112
* 5 8763
+ 10114 806
+ 10109 10115
= 10116 1
+ 4984 10112
+ 51 10118
+ 8759 10115
+ 51 10120
= 10121 420
+ 10114 1
+ 8759 10123
+ 8759 1
+ 10114 10125
= 10124 10126
+ 804 8
+ 804 1
+ 5 10129
= 10128 10130
all 10131
spec 34 4984 1603
spec 10132 10097 10133
spec 10127 8782 10134
refl 10119
law 10136
subst 10122 10118 10099 10135 10137
+ 10109 1
+ 51 10125
= 10139 10140
+ 8308 1
= 10142 9593
all 10143
spec 23 51 1603
spec 10144 4984 10145
spec 10141 10112 10146
subst 10117 10119 10100 10138 10147
* 51 10106
* 8782 10106
+ 10149 10150
* 51 10109
* 806 10109
+ 10152 10153
= 10154 1
+ 10106 10150
+ 10109 10153
= 10157 10139
= 10153 1
+ 8782 10097
+ 806 1
+ 1 806
= 10161 10162
spec 15 8782 1603
spec 10163 10097 10164
* 8782 4984
+ 9067 10166
* 806 51
* 806 8759
+ 10168 10169
= 10170 1
+ 8782 10166
+ 806 10169
= 10173 10161
= 10169 1
* 1 10095
* 5 10176
* 5 8762
* 17 10178
= 10179 1
* 64 10095
spec 9076 10095 9077
* 59 10095
* 69 8762
* 1 8762
= 10184 10185
= 70 4984
spec 66 5 1603
spec 10187 1 10188
refl 10183
law 10190
subst 10186 59 64 10189 10191
= 1 10184
* 153 1
* 117 59
= 10194 10195
all 10196
spec 86 5 1603
spec 10197 1 10198
spec 84 10095 10199
subst 10193 10183 10177 10200 10191
subst 10180 10183 10181 10192 10201
subst 10180 10181 10097 10182 10202
* 17 4984
* 5 10204
* 117 8759
* 17 10206
= 10207 70
= 10206 1
* 4984 17
* 8759 1
* 5 623
= 10211 10212
spec 85 17 4184
spec 10213 17 10214
* 70 17
* 153 117
= 10217 553
= 623 553
spec 66 17 1603
spec 10219 1 10220
refl 10216
law 10222
subst 10218 70 4984 10221 10223
= 1 10217
spec 9006 1 9007
spec 10196 17 10226
subst 10225 10216 10204 10227 10223
subst 10209 10216 10210 10224 10228
subst 10209 10210 10176 10215 10229
refl 10205
law 10231
subst 10208 10204 10176 10230 10232
* 17 623
= 9094 10234
spec 10197 17 10198
spec 10235 4984 10236
subst 10175 10205 10177 10233 10237
subst 10175 10177 10097 10203 10238
refl 10172
law 10240
subst 10174 10166 10097 10239 10241
+ 1 10169
= 10170 10243
spec 53 8782 1603
refl 10167
law 10246
subst 10244 9067 8782 10245 10247
subst 10171 10172 10160 10242 10248
* 806 420
+ 10168 9094
= 10250 10251
* 8784 8
* 8784 5
+ 10254 9003
= 10253 10255
all 10256
spec 74 8782 1603
spec 10257 51 10258
spec 10252 4984 10259
subst 10159 10167 10160 10249 10260
subst 10159 10160 10112 10165 10261
refl 10156
law 10263
subst 10158 10150 10112 10262 10264
+ 1 10153
= 10154 10266
= 10152 1
* 51 51
* 51 4984
+ 10269 10270
* 51 8759
+ 10269 10272
= 10273 1
+ 51 10270
+ 51 10272
= 10276 420
spec 56 4984 1603
refl 10275
law 10279
subst 10277 10270 4984 10278 10280
+ 1 10272
= 10273 10282
spec 56 51 1603
refl 10271
law 10285
subst 10283 10269 51 10284 10286
subst 10274 10275 10106 10281 10287
* 51 420
+ 10269 55
= 10289 10290
spec 9562 51 9563
spec 10291 4984 10292
subst 10268 10271 10106 10288 10293
refl 10151
law 10295
subst 10267 10149 10106 10294 10296
subst 10155 10156 10113 10265 10297
* 10108 1
+ 55 9094
= 10299 10300
spec 8312 8782 8313
spec 10301 10106 10302
subst 10111 10151 10113 10298 10303
subst 10111 10113 10100 10148 10304
* 10105 1165
* 10108 10089
= 10307 10299
= 10089 1
+ 4984 51
+ 1 8759
= 10125 10311
spec 15 4984 1603
spec 10312 51 10313
s 4984
+ 8759 51
= 1 10316
= 10316 1
+ 4984 0
s 10319
+ 8759 0
s 10321
= 10322 198
add0 4984
law 10324
refl 10320
law 10326
subst 10323 10319 4984 10325 10327
addS 4984 0
law 10329
subst 10318 10320 10315 10328 10330
refl 10310
law 10332
subst 10317 10310 10315 10331 10333
= 10089 198
refl 1165
law 10336
subst 10335 70 4984 10221 10337
subst 10309 10315 10310 10334 10338
subst 10309 10310 10106 10314 10339
refl 10306
law 10341
subst 10308 1165 10106 10340 10342
* 1 10089
= 10102 10344
= 10101 1
+ 8782 51
spec 10163 51 10164
s 8782
+ 806 51
= 1 10350
= 10350 1
+ 8782 0
s 10353
+ 806 0
s 10355
= 10356 198
add0 8782
law 10358
refl 10354
law 10360
subst 10357 10353 8782 10359 10361
addS 8782 0
law 10363
subst 10352 10354 10349 10362 10364
refl 10347
law 10366
subst 10351 10347 10349 10365 10367
= 10101 198
spec 10219 5 10220
refl 1170
law 10371
subst 10369 69 8782 10370 10372
subst 10346 10349 10347 10368 10373
subst 10346 10347 10105 10348 10374
refl 1171
law 10376
subst 10345 1170 10105 10375 10377
subst 10104 10306 10107 10343 10378
subst 10104 10107 10100 10305 10379
subst 10103 1171 10100 10380 10377
+ 10099 51
+ 8759 806
+ 10114 10383
+ 10384 51
= 10385 1
+ 51 10098
+ 10097 10387
+ 10114 420
+ 51 10123
= 10389 10390
* 17 8787
+ 10392 8
+ 10392 1
+ 5 10394
= 10393 10395
all 10396
spec 34 10097 1603
spec 10397 51 10398
spec 10391 10098 10399
+ 10098 51
+ 10097 10401
+ 10383 51
+ 10114 10403
= 10404 10123
= 10403 1
+ 4984 10105
+ 8759 420
= 10408 10140
spec 10132 51 10133
spec 10409 8782 10410
+ 4984 10347
+ 8759 10350
= 10413 10125
refl 10412
law 10415
subst 10414 10347 10105 10348 10416
+ 10383 1
+ 8759 10161
= 10418 10419
+ 804 5
+ 10421 1
= 10422 10128
all 10423
spec 23 4984 1603
spec 10424 8782 10425
spec 10420 51 10426
subst 10406 10412 10407 10417 10427
subst 10406 10407 10387 10411 10428
refl 10402
law 10430
subst 10405 10401 10387 10429 10431
+ 10384 1
+ 10114 10418
= 10433 10434
+ 10392 5
+ 10436 1
= 10437 10393
all 10438
spec 23 10097 1603
spec 10439 10098 10440
spec 10435 51 10441
subst 10386 10402 10388 10432 10442
subst 10386 10388 10100 10400 10443
s 10099
= 1 10385
+ 10099 0
s 10447
+ 10384 0
s 10449
= 10450 198
add0 10099
law 10452
refl 10448
law 10454
subst 10451 10447 10099 10453 10455
addS 10099 0
law 10457
subst 10386 10448 10445 10456 10458
refl 10382
law 10460
subst 10446 10382 10445 10459 10461
= 10093 198
= 10092 1
* 1 8782
+ 10465 5
+ 1 10466
* 17 10467
* 5 806
+ 10469 17
+ 5 10470
* 117 10471
= 10472 1
* 17 10466
+ 70 10474
* 117 10470
+ 153 10476
= 10477 1
+ 4984 10474
+ 8759 10476
= 10480 10125
= 10476 1
* 17 10465
+ 10483 69
* 117 10469
+ 10485 790
= 10486 1
+ 10097 69
+ 10114 790
= 10489 10123
refl 10488
law 10491
subst 10490 69 8782 10370 10492
+ 1 790
= 10486 10494
= 10485 1
* 17 8782
* 1 10497
* 5 9456
= 10499 59
= 9456 1
* 8782 17
spec 10235 17 10236
* 69 17
= 9462 553
refl 10504
law 10506
subst 10505 69 8782 10370 10507
= 1 9462
* 790 1
* 117 70
= 10510 10511
spec 9006 5 9007
spec 10512 17 10513
subst 10509 10504 10497 10514 10507
subst 10501 10504 10502 10508 10515
subst 10501 10502 10096 10503 10516
refl 10498
law 10518
subst 10500 10497 10096 10517 10519
* 4984 8782
spec 10213 8782 10214
* 70 8782
* 153 806
= 10524 8761
refl 10523
law 10526
subst 10525 70 4984 10221 10527
= 1 10524
spec 10196 8782 10226
subst 10529 10523 10483 10530 10527
subst 10496 10523 10521 10528 10531
subst 10496 10521 10498 10522 10532
subst 10496 10498 10097 10520 10533
refl 10484
law 10535
subst 10495 10483 10097 10534 10536
subst 10487 10488 10112 10493 10537
+ 10469 1
* 117 10539
+ 10485 623
= 10540 10541
spec 8976 10465 8977
spec 10542 5 10543
subst 10482 10484 10112 10538 10544
refl 10479
law 10546
subst 10481 10474 10112 10545 10547
+ 1 10476
= 10477 10549
refl 10475
law 10551
subst 10550 70 4984 10221 10552
subst 10478 10479 10118 10548 10553
spec 8976 1 8977
spec 8160 10466 10555
subst 10473 10475 10118 10554 10556
subst 10473 10118 10099 10135 10557
= 10092 623
= 10091 1
+ 10466 1
+ 10470 5
= 10562 1
+ 10465 13
+ 10469 8
+ 5 10539
= 10565 10566
* 17 8784
+ 10568 8
+ 10568 1
+ 5 10570
= 10569 10571
all 10572
spec 34 10465 1603
spec 10573 1 10574
spec 10567 5 10575
+ 10465 8
+ 10469 18
= 10578 10539
refl 10577
law 10580
subst 10579 8 13 8350 10581
+ 10470 1
+ 10469 25
= 10583 10584
+ 10568 5
+ 10586 1
= 10587 10569
all 10588
spec 23 10465 1603
spec 10589 5 10590
spec 10585 1 10591
subst 10563 10577 10564 10582 10592
subst 10563 10564 10467 10576 10593
= 10091 13
= 10090 1
* 5 10106
* 17 10109
= 10598 1
+ 5 10465
spec 7460 10465 7461
* 5 4984
+ 8144 10602
* 17 8759
+ 8147 10604
= 10605 1
+ 5 10602
+ 17 10604
= 10608 25
= 10604 1
* 64 17
spec 9076 17 9077
* 59 17
* 69 117
= 10614 553
refl 10613
law 10616
subst 10615 59 64 10189 10617
= 1 10614
spec 84 17 10199
subst 10619 10613 10602 10620 10617
subst 10610 10613 10611 10618 10621
subst 10610 10611 10465 10612 10622
refl 10607
law 10624
subst 10609 10602 10465 10623 10625
+ 1 10604
= 10605 10627
refl 10603
law 10629
subst 10628 8144 5 4002 10630
subst 10606 10607 10600 10626 10631
spec 8176 4984 8177
subst 10599 10603 10600 10632 10633
subst 10599 10600 10466 10601 10634
= 10090 70
refl 1166
law 10637
subst 10636 1165 10106 10340 10638
subst 10596 10597 10466 10635 10639
refl 1167
law 10641
subst 10595 1166 10466 10640 10642
subst 10560 10561 10467 10594 10643
refl 1168
law 10645
subst 10559 1167 10467 10644 10646
subst 10464 10468 10099 10558 10647
refl 1169
law 10649
subst 10463 1168 10099 10648 10650
subst 10094 10445 10382 10462 10651
subst 10094 10382 10100 10444 10652
subst 10094 10100 1171 10381 10653
gen 10654
gen 10655
gen 10656
mp 1175 10088 10657
intro 10658
* 5432 5
* 6088 1
s 10661
= 10660 10662
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
= 58 230
imp 10670 89
all 10671
spec 6901 198 1603
spec 424 1 1603
mp 424 10673 10674
imp 1307 191
imp 6736 10676
spec 9739 17 9740
spec 10677 117 10678
+ 198 5
= 10680 17
spec 1184 5 1603
+ 6 17
= 10683 1
+ 51 13
+ 173 5
= 1 10686
= 10686 1
+ 3449 5
= 10689 1
+ 51 18
= 10691 420
refl 9593
law 10693
subst 10692 8 13 8350 10694
+ 3449 1
+ 51 25
= 10696 10697
spec 10144 5 10145
spec 10698 1 10699
subst 10690 9593 10685 10695 10700
= 10686 13
= 173 1
+ 5 51
spec 7460 51 7461
= 1 3494
= 3494 1
+ 5 0
s 10708
= 3503 198
add0 5
law 10711
refl 10709
law 10713
subst 10710 10708 5 10712 10714
addS 5 0
law 10716
subst 10707 10709 6 10715 10717
refl 10704
law 10719
subst 10706 10704 6 10718 10720
subst 10703 10704 8308 10705 10721
refl 7
law 10723
subst 10702 6 8308 10722 10724
subst 10688 10142 10685 10701 10725
subst 10687 7 10685 10726 10724
+ 420 5
spec 10144 1 10145
spec 10143 5 10729
= 10683 42
= 6 1
+ 1 51
spec 15 1 1603
spec 14 51 10734
= 1 10704
= 10704 1
+ 1 0
s 10738
= 10709 198
add0 1
law 10741
refl 10739
law 10743
subst 10740 10738 1 10742 10744
addS 1 0
law 10746
subst 10737 10739 198 10745 10747
refl 10733
law 10749
subst 10736 10733 198 10748 10750
subst 10732 10733 420 10735 10751
refl 10680
law 10753
subst 10731 198 420 10752 10754
subst 10684 10728 10685 10730 10755
subst 10684 10685 7 10727 10756
subst 10684 7 17 1603 10757
mp 10681 10682 10758
intro 10759
mp 1186 10679 10760
mp 1611 10761 1603
mp 7482 10675 10762
* 7055 5
s 10011
= 10764 10765
imp 10766 89
all 10767
imp 10768 89
imp 10769 89
all 10770
imp 10771 89
* 5432 1
* 5431 5431
* 5431 10774
s 10775
= 10773 10776
imp 10777 89
all 10778
= 420 5431
imp 10780 89
all 10781
imp 10782 89
spec 1119 1143 1603
= 420 236
imp 10785 89
all 10786
imp 10787 89
imp 1061 10788
imp 7661 10789
spec 1068 173 1603
spec 10790 230 10791
mp 7657 10792 7692
mp 6948 10793 1603
mp 10783 10784 10794
* 231 506
s 10796
* 10797 5
s 9996
= 10798 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
* 228 17
* 228 7054
* 10807 10808
+ 10809 5
* 7055 10810
= 10811 10765
imp 10812 89
all 10813
imp 10814 89
* 251 5431
* 1622 10816
+ 10817 1
spec 10804 10818 1603
* 5432 10818
* 6088 10817
s 10821
= 10820 10822
spec 10813 10817 1603
= 10811 1
* 5432 10817
+ 10826 10773
* 7055 10809
+ 10828 10764
= 10829 1
+ 10826 10776
* 7054 7054
* 7054 10832
s 10833
+ 10828 10834
= 10835 1
* 1260 10817
s 10837
+ 10826 10838
* 6001 10809
s 10840
+ 10828 10841
= 10842 1
+ 5432 1260
* 10844 10817
s 10845
+ 7055 6001
* 10847 10809
s 10848
* 1 10809
s 10850
= 10849 10851
= 1 6117
= 6117 1
+ 251 173
* 10855 367
s 10856
+ 228 251
* 10858 454
s 10859
= 10860 1
+ 5431 1260
s 10862
= 1 10847
+ 7055 1
+ 7054 1
s 10866
= 10865 10867
spec 11 5431 1603
spec 10868 1260 10869
refl 10844
law 10871
subst 10864 10844 10863 10870 10872
= 10860 198
* 10858 1
+ 239 256
= 10875 10876
+ 231 5
* 10878 1
* 231 1
+ 10880 59
= 10879 10881
all 10882
spec 80 251 1603
spec 10883 173 10884
spec 10877 367 10885
refl 10857
law 10887
subst 10874 10856 10862 10886 10888
subst 10861 10863 10844 10873 10889
s 4078
= 6117 10891
+ 251 17
s 10893
= 1 10858
addS 251 17
law 10896
refl 10855
law 10898
subst 10895 10855 10894 10897 10899
= 231 198
+ 228 117
= 1 10902
refl 10893
law 10904
subst 10903 10893 132 1603 10905
refl 228
law 10907
subst 10901 132 10893 10906 10908
subst 8319 10894 10855 10900 10909
refl 6088
law 10911
subst 10892 228 10855 10910 10912
subst 10854 10857 10844 10890 10913
subst 10853 6088 10844 10914 10912
refl 10846
law 10916
subst 10852 10844 6088 10915 10917
+ 10826 10837
s 10919
+ 10828 10840
s 10921
= 10922 198
= 1 10848
* 10847 1
* 7055 1
* 6001 1
+ 10926 10927
= 10925 10928
+ 10797 5
* 10930 1
* 10797 1
+ 10932 59
= 10931 10933
all 10934
spec 80 5432 1603
spec 10935 1260 10936
spec 10929 10817 10937
refl 10845
law 10939
subst 10924 10845 10919 10938 10940
refl 10920
law 10942
subst 10923 10919 10845 10941 10943
addS 10826 10837
law 10945
subst 10843 10920 10846 10944 10946
subst 10843 10846 10822 10918 10947
+ 10828 198
= 10835 10949
= 1 10840
= 10840 1
* 173 1622
* 367 10816
* 10953 10954
* 454 10808
* 1 10956
= 10957 10833
* 251 10807
= 1 10959
= 10959 1
* 173 5
* 251 10962
* 251 17
* 228 10964
= 10965 239
refl 10963
law 10967
subst 10966 10962 367 1603 10968
+ 10469 8759
+ 8782 10970
+ 5 10971
= 1 10965
= 10965 1
+ 5 8782
* 3451 10975
* 4279 8765
= 10977 1
+ 10975 10970
+ 8765 1
+ 17 10161
= 10980 10981
spec 8049 8782 8050
spec 10982 10970 10983
* 51 10975
* 117 10975
+ 10985 10986
* 51 8765
* 132 8765
+ 10988 10989
= 10990 1
+ 10975 10986
+ 8765 10989
= 10993 10980
= 10989 1
+ 8759 10469
+ 1 804
= 10129 10997
spec 15 8759 1603
spec 10998 10469 10999
* 117 8782
+ 153 11001
* 132 806
+ 151 11003
= 11004 1
+ 8759 11001
+ 804 11003
= 11007 10129
= 11003 1
* 5 790
* 17 3596
= 11011 70
refl 11010
law 11013
subst 11012 790 806 9163 11014
* 8759 17
* 804 1
* 17 691
= 11017 11018
spec 10197 117 10198
spec 11019 17 11020
* 153 17
* 151 117
= 11023 553
refl 11022
law 11025
subst 11024 153 8759 9491 11026
= 1 11023
* 151 1
* 132 70
= 11029 11030
spec 4201 5 4202
spec 11031 17 11032
subst 11028 11022 11001 11033 11026
subst 11009 11022 11016 11027 11034
subst 11009 11016 11010 11021 11035
subst 11009 11010 10469 11015 11036
refl 11006
law 11038
subst 11008 11001 10469 11037 11039
+ 1 11003
= 11004 11041
refl 11002
law 11043
subst 11042 153 8759 9491 11044
subst 11005 11006 10996 11040 11045
* 132 25
+ 151 691
= 11047 11048
* 230 8
+ 663 666
= 11050 11051
all 11052
spec 74 117 1603
spec 11053 5 11054
spec 11049 8782 11055
subst 10995 11002 10996 11046 11056
subst 10995 10996 10970 11000 11057
refl 10992
law 11059
subst 10994 10986 10970 11058 11060
+ 1 10989
= 10990 11062
= 10988 1
* 51 8782
+ 348 11065
+ 5325 9537
= 11067 1
+ 5 11065
+ 17 9537
= 11070 25
spec 56 8782 1603
refl 11069
law 11073
subst 11071 11065 8782 11072 11074
+ 1 9537
= 11067 11076
refl 11066
law 11078
subst 11077 348 5 9551 11079
subst 11068 11069 10975 11075 11080
spec 9558 8782 9564
subst 11064 11066 10975 11081 11082
refl 10987
law 11084
subst 11063 10985 10975 11083 11085
subst 10991 10992 10979 11061 11086
spec 9658 10975 9659
subst 10978 10987 10979 11087 11088
subst 10978 10979 10972 10984 11089
* 3451 10962
* 4279 10964
= 11092 9656
= 10964 1
* 3449 5
* 3451 17
= 11096 1
+ 348 69
+ 5325 790
= 11099 1
+ 5 69
+ 17 790
= 11102 25
refl 11101
law 11104
subst 11103 69 8782 10370 11105
= 11099 10494
refl 11098
law 11108
subst 11107 348 5 9551 11109
subst 11100 11101 10975 11106 11110
= 9638 9641
spec 8312 17 8313
spec 11112 5 11113
subst 11097 11098 10975 11111 11114
= 10964 4984
refl 10962
law 11117
subst 11116 173 3449 3518 11118
subst 11094 11095 10975 11115 11119
refl 11091
law 11121
subst 11093 10962 10975 11120 11122
* 1 10964
= 10965 11124
subst 11125 251 3451 9137 10968
subst 10974 11091 10976 11123 11126
subst 10974 10976 10972 11090 11127
subst 10973 10963 10972 11128 10968
+ 5 8759
* 3449 11130
+ 17 804
* 3451 11132
= 11133 1
+ 8782 10469
+ 11130 11135
+ 806 10568
+ 11132 11137
= 11138 1
+ 8759 11135
+ 5 11140
+ 804 11137
+ 17 11142
= 11143 25
= 11142 1
+ 8782 10996
+ 804 10568
+ 806 11147
= 11148 10161
refl 11146
law 11150
subst 11149 10996 10970 11000 11151
+ 804 10161
+ 806 10129
= 11153 11154
+ 1442 8
+ 1442 1
+ 5 11157
= 11156 11158
all 11159
spec 34 8759 1603
spec 11160 8782 11161
spec 11155 10469 11162
subst 11145 11146 10971 11152 11163
refl 11141
law 11165
subst 11144 11140 10971 11164 11166
+ 11132 1
+ 17 10129
= 11168 11169
spec 8049 8759 8050
spec 11170 11135 11171
subst 11139 11141 10972 11167 11172
* 51 11130
* 17 11130
+ 11174 11175
* 51 11132
* 117 11132
+ 11177 11178
= 11179 1
+ 11130 11175
+ 11132 11178
= 11182 11168
= 11178 1
+ 69 10604
* 117 804
+ 790 11186
= 11187 1
+ 8782 10604
+ 806 11186
= 11190 10161
= 11186 1
* 8782 117
spec 10235 117 10236
* 790 132
= 11195 3286
refl 10614
law 11197
subst 11196 69 8782 10370 11198
= 1 11195
spec 10512 117 10513
subst 11200 10614 10604 11201 11198
subst 11192 10614 11193 11199 11202
subst 11192 11193 10469 11194 11203
refl 11189
law 11205
subst 11191 10604 10469 11204 11206
+ 1 11186
= 11187 11208
refl 11185
law 11210
subst 11209 69 8782 10370 11211
subst 11188 11189 11135 11207 11212
* 117 25
+ 790 623
= 11214 11215
spec 8976 5 8977
spec 11216 8759 11217
subst 11184 11185 11135 11213 11218
refl 11181
law 11220
subst 11183 11175 11135 11219 11221
+ 1 11178
= 11179 11223
= 11177 1
+ 348 10272
* 51 804
+ 5325 11227
= 11228 1
+ 5 10272
+ 17 11227
= 11231 25
spec 56 8759 1603
refl 11230
law 11234
subst 11232 10272 8759 11233 11235
+ 1 11227
= 11228 11237
refl 11226
law 11239
subst 11238 348 5 9551 11240
subst 11229 11230 11130 11236 11241
spec 9558 8759 9564
subst 11225 11226 11130 11242 11243
refl 11176
law 11245
subst 11224 11174 11130 11244 11246
subst 11180 11181 11136 11222 11247
spec 11112 11130 11113
subst 11134 11176 11136 11248 11249
subst 11134 11136 10972 11173 11250
* 3449 1622
* 3451 10807
= 11253 9638
= 10807 1
* 3451 5
* 4279 17
= 11257 1
+ 348 153
+ 5325 151
= 11260 1
+ 5 153
+ 17 151
= 11263 25
refl 11262
law 11265
subst 11264 153 8759 9491 11266
+ 1 151
= 11260 11268
refl 11259
law 11270
subst 11269 348 5 9551 11271
subst 11261 11262 11130 11267 11272
spec 9658 5 9659
subst 11258 11259 11130 11273 11274
= 10807 4984
refl 1622
law 11277
subst 11276 251 3451 9137 11278
subst 11255 11256 11130 11275 11279
refl 11252
law 11281
subst 11254 1622 11130 11280 11282
* 1 10807
= 10959 11284
refl 10953
law 11286
subst 11285 173 3449 3518 11287
subst 10961 11252 11131 11283 11288
subst 10961 11131 10972 11251 11289
subst 10961 10972 10963 11129 11290
subst 10961 10963 5431 10969 11291
subst 10960 10953 5431 11292 11287
* 7054 1
= 11294 10833
= 1 10956
= 10956 1
* 367 251
* 11298 5431
* 454 228
* 11300 7054
* 1 7054
= 11301 11302
= 859 4078
spec 66 367 1603
spec 11304 251 11305
refl 11299
law 11307
subst 11303 11298 5431 11306 11308
= 1 11301
* 11300 1
* 454 239
= 11311 11312
* 506 5
* 11314 1
* 506 59
= 11315 11316
all 11317
spec 86 367 1603
spec 11318 251 11319
spec 11313 5431 11320
subst 11310 11299 10954 11321 11308
subst 11297 11299 10774 11309 11322
refl 10954
law 11324
subst 11296 10954 10774 11323 11325
refl 10775
law 11327
subst 11295 10774 10954 11326 11328
subst 10958 5431 10953 11293 11329
* 10807 1
* 6001 11331
* 10959 859
= 11332 11333
* 6047 59
* 236 1991
= 11335 11336
all 11337
* 231 17
* 11339 59
* 526 70
= 11340 11341
all 11342
all 11343
spec 1126 173 1603
spec 11344 367 11345
spec 11338 1622 11346
spec 11334 10816 11347
subst 10952 10955 10775 11330 11348
refl 10837
law 11350
subst 10951 10837 10775 11349 11351
refl 10831
law 11353
subst 10950 10775 10837 11352 11354
subst 10836 10839 10822 10948 11355
+ 10828 1
= 10829 11357
refl 10827
law 11359
subst 11358 10773 10776 1603 11360
subst 10830 10831 10822 11356 11361
+ 10809 1
* 7055 11363
+ 10828 10926
= 11364 11365
* 10797 8
+ 10798 10932
= 11367 11368
all 11369
spec 74 5432 1603
spec 11370 10817 11371
spec 11366 1 11372
subst 10825 10827 10822 11362 11373
mp 10823 10824 11374
intro 11375
mp 10815 10819 11376
intro 11377
mp 10806 1603 11378
intro 11379
gen 11380
mp 10779 10795 11381
intro 11382
dne 11383
mp 10772 1603 11384
intro 11385
gen 11386
mp 10672 10763 11387
intro 11388
dne 11389
mp 10669 1603 11390
intro 11391
gen 11392
mp 223 1603 11393
intro 11394
dne 11395
intro 11396
intro 11397
intro 11398
intro 11399
gen 11400
gen 11401
gen 11402
gen 11403
mp 1164 10659 11404
intro 11405
* 3596 69
= 11407 1
* 117 83
* 117 69
* 132 11410
= 11411 1
* 117 9075
* 151 153
= 1 11414
spec 11031 70 11032
refl 1122
law 11417
subst 11415 1122 11413 11416 11418
= 11411 691
= 11410 1
* 17 153
= 1 11422
= 11422 1
= 11422 70
refl 9075
law 11426
subst 11425 70 4984 10221 11427
subst 11424 10602 10465 10623 11428
subst 11423 9075 10465 11429 11427
* 17 64
= 11001 1
* 1 69
= 11010 59
refl 11433
law 11435
subst 11434 69 8782 10370 11436
* 4984 5
spec 10213 5 10214
* 70 5
= 11022 4984
refl 11440
law 11442
subst 11441 70 4984 10221 11443
= 1 11022
spec 10196 5 10226
subst 11445 11440 11431 11446 11443
subst 11432 11440 11438 11444 11447
subst 11432 11438 11433 11439 11448
subst 11432 11433 10465 11437 11449
= 11410 623
refl 83
law 11452
subst 11451 59 64 10189 11453
subst 11421 11431 10465 11450 11454
subst 11421 10465 9075 11430 11455
refl 11409
law 11457
subst 11420 83 9075 11456 11458
subst 11412 11413 1122 11419 11459
spec 9471 59 9472
subst 11408 11409 1122 11460 11461
gen 11462
gen 11463
gen 11464
gen 11465
mp 1127 11406 11466
intro 11467
spec 1110 1 1603
mp 1061 11469 1603
* 173 1
* 17 10095
s 11472
= 11471 11473
imp 11474 89
all 11475
imp 11476 89
s 59
* 6 11478
= 11479 1114
spec 11475 11478 1603
s 64
* 198 11482
* 1 1
* 1 11484
s 11485
= 11483 11486
subst 3410 5 198 1603 3412
* 6 5
s 11489
* 5678 11490
= 11491 1
+ 11484 11485
+ 11484 11493
+ 11484 11494
+ 1 11495
+ 1 11496
+ 1 11497
+ 51 11498
+ 51 11499
* 198 198
* 198 11501
s 11502
* 6 6
* 6 11504
s 11505
= 1 11506
= 11506 1
+ 11499 51
+ 1112 1113
+ 1112 11510
+ 1112 11511
+ 5 11512
+ 5 11513
+ 5 11514
+ 51 11515
+ 11516 51
= 11517 1
+ 11498 51
+ 51 11519
+ 11515 51
+ 51 11521
= 11522 420
= 11521 1
+ 51 11497
+ 1 11525
spec 9594 11497 9596
+ 11497 51
+ 1 11528
+ 11514 51
+ 5 11530
= 11531 8
= 11530 1
+ 51 11496
+ 1 11534
spec 9594 11496 9596
+ 11496 51
+ 1 11537
+ 11513 51
+ 5 11539
= 11540 8
= 11539 1
+ 51 11495
+ 1 11543
spec 9594 11495 9596
+ 11495 51
+ 1 11546
+ 11512 51
+ 5 11548
= 11549 8
= 11548 1
+ 51 11494
+ 11484 11552
+ 1112 420
+ 1112 1
+ 51 11555
= 11554 11556
+ 10095 8
+ 10095 1
+ 5 11559
= 11558 11560
all 11561
spec 34 11484 1603
spec 11562 51 11563
spec 11557 11494 11564
+ 11494 51
+ 11484 11566
+ 11511 51
+ 1112 11568
= 11569 11555
= 11568 1
+ 51 11493
+ 11484 11572
spec 11557 11493 11564
+ 11493 51
+ 11484 11575
+ 11510 51
+ 1112 11577
= 11578 11555
= 11577 1
+ 51 11485
+ 11484 11581
spec 11557 11485 11564
+ 11485 51
+ 11484 11584
+ 1113 51
+ 1112 11586
= 11587 11555
+ 1113 1
+ 1 1113
= 11589 11590
spec 15 11485 1603
spec 11591 51 11592
refl 11585
law 11594
subst 11588 11584 11581 11593 11595
+ 11510 1
+ 1112 11589
= 11597 11598
+ 10095 5
+ 11600 1
= 11601 11558
all 11602
spec 23 11484 1603
spec 11603 11485 11604
spec 11599 51 11605
subst 11580 11585 11582 11596 11606
subst 11580 11582 11572 11583 11607
refl 11576
law 11609
subst 11579 11575 11572 11608 11610
+ 11511 1
+ 1112 11597
= 11612 11613
spec 11603 11493 11604
spec 11614 51 11615
subst 11571 11576 11573 11611 11616
subst 11571 11573 11552 11574 11617
refl 11567
law 11619
subst 11570 11566 11552 11618 11620
+ 11512 1
+ 1112 11612
= 11622 11623
spec 11603 11494 11604
spec 11624 51 11625
subst 11551 11567 11553 11621 11626
subst 11551 11553 11543 11565 11627
refl 11547
law 11629
subst 11550 11546 11543 11628 11630
+ 11513 1
+ 5 11622
= 11632 11633
spec 22 11495 8092
spec 11634 51 11635
subst 11542 11547 11544 11631 11636
subst 11542 11544 11534 11545 11637
refl 11538
law 11639
subst 11541 11537 11534 11638 11640
+ 11514 1
+ 5 11632
= 11642 11643
spec 22 11496 8092
spec 11644 51 11645
subst 11533 11538 11535 11641 11646
subst 11533 11535 11525 11536 11647
refl 11529
law 11649
subst 11532 11528 11525 11648 11650
+ 11515 1
+ 5 11642
= 11652 11653
spec 22 11497 8092
spec 11654 51 11655
subst 11524 11529 11526 11651 11656
subst 11524 11526 11499 11527 11657
refl 11520
law 11659
subst 11523 11519 11499 11658 11660
+ 11516 1
+ 51 11652
= 11662 11663
spec 10144 11498 10145
spec 11664 51 11665
subst 11518 11520 11500 11661 11666
s 11499
= 1 11517
+ 11499 0
s 11670
+ 11516 0
s 11672
= 11673 198
add0 11499
law 11675
refl 11671
law 11677
subst 11674 11670 11499 11676 11678
addS 11499 0
law 11680
subst 11518 11671 11668 11679 11681
refl 11509
law 11683
subst 11669 11509 11668 11682 11684
= 11506 198
= 11505 1
+ 1 11484
+ 1 11688
+ 51 11689
* 420 11690
+ 5 1112
+ 5 11692
+ 51 11693
* 8308 11694
= 11695 1
+ 1 11494
+ 11690 11697
+ 5 11511
+ 11694 11699
= 11700 1
+ 11689 11697
+ 51 11702
+ 11693 11699
+ 51 11704
= 11705 420
= 11704 1
+ 11688 11697
+ 1 11708
+ 11692 11699
+ 5 11710
= 11711 8
= 11710 1
+ 11484 11697
+ 1 11714
+ 1112 11699
+ 5 11716
= 11717 8
+ 1112 8
+ 5 11555
= 11719 11720
spec 11562 1 11563
spec 11721 11494 11722
refl 11715
law 11724
subst 11718 11714 11496 11723 11725
+ 11692 1
= 11727 11720
spec 22 11484 8092
spec 11728 11697 11729
subst 11713 11715 11497 11726 11730
refl 11709
law 11732
subst 11712 11708 11497 11731 11733
+ 11693 1
+ 5 11727
= 11735 11736
spec 22 11688 8092
spec 11737 11697 11738
subst 11707 11709 11498 11734 11739
refl 11703
law 11741
subst 11706 11702 11498 11740 11742
+ 11694 1
+ 51 11735
= 11744 11745
spec 10144 11689 10145
spec 11746 11697 11747
subst 11701 11703 11499 11743 11748
* 51 11690
* 1 11690
+ 11750 11751
* 51 11694
* 5 11694
+ 11753 11754
= 11755 1
+ 11690 11751
+ 11694 11754
= 11758 11744
= 11754 1
* 1 11689
+ 52 11761
* 5 11693
+ 8144 11763
= 11764 1
+ 1 11761
+ 5 11763
= 11767 8
= 11763 1
* 1 11688
+ 11484 11770
* 5 11692
+ 1112 11772
= 11773 11555
* 5 8
+ 1112 59
= 11775 11776
spec 73 1 8197
spec 11777 11484 11778
refl 11771
law 11780
subst 11774 11770 11493 11779 11781
spec 11777 11688 11778
subst 11769 11771 11494 11782 11783
refl 11766
law 11785
subst 11768 11761 11494 11784 11786
+ 1 11763
= 11764 11788
refl 11762
law 11790
subst 11789 52 1 8205 11791
subst 11765 11766 11697 11787 11792
spec 8212 11689 8213
subst 11760 11762 11697 11793 11794
refl 11757
law 11796
subst 11759 11751 11697 11795 11797
+ 1 11754
= 11755 11799
= 11753 1
* 51 11689
+ 10269 11802
* 51 11693
+ 10269 11804
= 11805 1
+ 51 11802
+ 51 11804
= 11808 420
= 11804 1
* 51 11688
+ 55 11811
* 51 11692
+ 348 11813
= 11814 1
+ 1 11811
+ 5 11813
= 11817 8
= 11813 1
* 51 11484
+ 55 11820
* 51 1112
+ 348 11822
= 11823 1
+ 1 11820
+ 5 11822
= 11826 8
spec 56 11484 1603
refl 11825
law 11829
subst 11827 11820 11484 11828 11830
+ 1 11822
= 11823 11832
refl 11821
law 11834
subst 11833 55 1 8690 11835
subst 11824 11825 11688 11831 11836
spec 9562 1 9563
spec 9561 11484 11838
subst 11819 11821 11688 11837 11839
refl 11816
law 11841
subst 11818 11811 11688 11840 11842
+ 1 11813
= 11814 11844
refl 11812
law 11846
subst 11845 55 1 8690 11847
subst 11815 11816 11689 11843 11848
spec 9561 11688 11838
subst 11810 11812 11689 11849 11850
refl 11807
law 11852
subst 11809 11802 11689 11851 11853
+ 1 11804
= 11805 11855
refl 11803
law 11857
subst 11856 10269 51 10284 11858
subst 11806 11807 11690 11854 11859
spec 10291 11689 10292
subst 11801 11803 11690 11860 11861
refl 11752
law 11863
subst 11800 11750 11690 11862 11864
subst 11756 11757 11698 11798 11865
spec 8312 1 8313
spec 8311 11690 11867
subst 11696 11752 11698 11866 11868
subst 11696 11698 11499 11749 11869
* 420 11501
* 8308 11504
= 11872 8309
= 11504 1
* 420 420
* 8308 8308
= 11876 1
+ 420 11688
spec 10143 11688 10729
* 1 420
+ 10289 11880
* 51 8308
* 5 8308
+ 11882 11883
= 11884 1
+ 420 11880
+ 8308 11883
= 11887 10142
= 11883 1
+ 52 11484
+ 8144 1112
+ 1 1112
= 11891 11892
refl 11890
law 11894
subst 11893 52 1 8205 11895
spec 8212 1 8213
subst 11889 11890 11688 11896 11897
refl 11886
law 11899
subst 11888 11880 11688 11898 11900
+ 1 11883
= 11884 11902
= 11882 1
+ 10269 348
= 11905 1
+ 51 55
+ 51 348
= 11908 420
refl 11907
law 11910
subst 11909 55 1 8690 11911
+ 1 348
= 11905 11913
refl 10290
law 11915
subst 11914 10269 51 10284 11916
subst 11906 11907 420 11912 11917
spec 10291 1 10292
subst 11904 10290 420 11918 11919
refl 11881
law 11921
subst 11903 10289 420 11920 11922
subst 11885 11886 11878 11901 11923
spec 8311 420 11867
subst 11877 11881 11878 11924 11925
subst 11877 11878 11690 11879 11926
* 420 198
* 8308 6
= 11929 8309
refl 11928
law 11931
subst 11930 198 420 10752 11932
* 1 6
= 11504 11934
refl 11501
law 11936
subst 11935 198 420 10752 11937
subst 11874 11928 11875 11933 11938
subst 11874 11875 11690 11927 11939
refl 11871
law 11941
subst 11873 11501 11690 11940 11942
* 1 11504
= 11505 11944
refl 11502
law 11946
subst 11945 198 420 10752 11947
subst 11687 11871 11691 11943 11948
subst 11687 11691 11499 11870 11949
refl 11503
law 11951
subst 11686 11502 11499 11950 11952
subst 11508 11668 11509 11685 11953
subst 11508 11509 11500 11667 11954
subst 11507 11503 11500 11955 11952
+ 51 420
+ 51 11688
* 11957 11958
+ 51 8308
+ 51 11692
* 11960 11961
= 11962 1
+ 1 11697
+ 51 11964
+ 11958 11965
+ 5 11699
+ 51 11967
+ 11961 11968
= 11969 1
+ 11688 11965
+ 51 11971
+ 11692 11968
+ 51 11973
= 11974 420
= 11973 1
+ 11484 11965
+ 1 11977
+ 1112 11968
+ 5 11979
= 11980 8
= 11979 1
+ 11484 11964
+ 51 11983
+ 1112 11967
+ 51 11985
= 11986 420
= 11985 1
spec 11721 11697 11722
subst 11988 11715 11497 11726 11989
refl 11984
law 11991
subst 11987 11983 11497 11990 11992
spec 11557 11964 11564
subst 11982 11984 11525 11993 11994
refl 11978
law 11996
subst 11981 11977 11525 11995 11997
spec 11728 11965 11729
subst 11976 11978 11526 11998 11999
subst 11976 11526 11499 11527 12000
refl 11972
law 12002
subst 11975 11971 11499 12001 12003
+ 11961 1
+ 51 11727
= 12005 12006
spec 10144 11688 10145
spec 12007 11965 12008
subst 11970 11972 11500 12004 12009
* 51 11958
* 420 11958
+ 12011 12012
* 51 11961
* 8308 11961
+ 12014 12015
= 12016 1
+ 11958 12012
+ 11961 12015
= 12019 12005
= 12015 1
+ 1 11493
+ 11958 12022
+ 5 11510
+ 11961 12024
= 12025 1
+ 11688 12022
+ 51 12027
+ 11692 12024
+ 51 12029
= 12030 420
= 12029 1
+ 11484 12022
+ 1 12033
+ 1112 12024
+ 5 12035
= 12036 8
spec 11721 11493 11722
refl 12034
law 12039
subst 12037 12033 11697 12038 12040
spec 11728 12022 11729
subst 12032 12034 11964 12041 12042
refl 12028
law 12044
subst 12031 12027 11964 12043 12045
spec 12007 12022 12008
subst 12026 12028 11965 12046 12047
* 1 11958
+ 12011 12049
* 5 11961
+ 12014 12051
= 12052 1
+ 11958 12049
+ 11961 12051
= 12055 12005
= 12051 1
+ 52 11770
+ 8144 11772
= 12059 1
+ 1 11770
+ 5 11772
= 12062 8
refl 12061
law 12064
subst 12063 11770 11493 11779 12065
+ 1 11772
= 12059 12067
refl 12058
law 12069
subst 12068 52 1 8205 12070
subst 12060 12061 12022 12066 12071
spec 8212 11688 8213
subst 12057 12058 12022 12072 12073
refl 12054
law 12075
subst 12056 12049 12022 12074 12076
+ 1 12051
= 12052 12078
= 12014 1
+ 10269 11811
+ 10269 11813
= 12082 1
+ 51 11811
+ 51 11813
= 12085 420
refl 12084
law 12087
subst 12086 11811 11688 11840 12088
= 12082 11844
refl 12081
law 12091
subst 12090 10269 51 10284 12092
subst 12083 12084 11958 12089 12093
spec 10291 11688 10292
subst 12080 12081 11958 12094 12095
refl 12050
law 12097
subst 12079 12011 11958 12096 12098
subst 12053 12054 12023 12077 12099
spec 8311 11958 11867
subst 12021 12050 12023 12100 12101
subst 12021 12023 11965 12048 12102
refl 12018
law 12104
subst 12020 12012 11965 12103 12105
+ 1 12015
= 12016 12107
refl 12013
law 12109
subst 12108 12011 11958 12096 12110
subst 12017 12018 11966 12106 12111
* 11960 1
+ 55 8309
= 12113 12114
spec 8312 420 8313
spec 12115 11958 12116
subst 11963 12013 11966 12112 12117
subst 11963 11966 11500 12010 12118
* 198 1
s 12120
* 11957 12121
* 11960 11490
= 12123 12113
= 11490 1
+ 11688 51
+ 11692 51
= 12127 1
+ 51 11484
+ 1 12129
spec 9594 11484 9596
+ 11484 51
+ 1 12132
+ 1112 51
+ 5 12134
= 12135 8
= 11555 11892
spec 15 11484 1603
spec 12137 51 12138
refl 12133
law 12140
subst 12136 12132 12129 12139 12141
spec 11728 51 11729
subst 12128 12133 12130 12142 12143
subst 12128 12130 11958 12131 12144
s 11688
= 1 12127
+ 11688 0
s 12148
+ 11692 0
s 12150
= 12151 198
add0 11688
law 12153
refl 12149
law 12155
subst 12152 12148 11688 12154 12156
addS 11688 0
law 12158
subst 12128 12149 12146 12157 12159
refl 12126
law 12161
subst 12147 12126 12146 12160 12162
= 11490 198
= 11489 1
* 420 1
* 8308 5
= 12167 1
+ 55 11484
+ 348 1112
= 12170 11892
refl 12169
law 12172
subst 12171 55 1 8690 12173
spec 8311 1 11867
subst 12168 12169 11688 12174 12175
= 11489 64
refl 12120
law 12178
subst 12177 198 420 10752 12179
subst 12165 12166 11688 12176 12180
refl 12121
law 12182
subst 12164 12120 11688 12181 12183
subst 12125 12146 12126 12163 12184
subst 12125 12126 11958 12145 12185
refl 12122
law 12187
subst 12124 12121 11958 12186 12188
* 1 11490
= 11491 12190
s 198
= 5678 1
+ 420 51
+ 8308 51
= 12195 1
+ 51 10733
+ 51 10704
= 12198 420
refl 12197
law 12200
subst 12199 10733 420 10735 12201
spec 10143 51 10729
subst 12196 12197 11957 12202 12203
s 420
= 1 12195
+ 420 0
s 12207
+ 8308 0
s 12209
= 12210 198
add0 420
law 12212
refl 12208
law 12214
subst 12211 12207 420 12213 12215
addS 420 0
law 12217
subst 12196 12208 12205 12216 12218
refl 12194
law 12220
subst 12206 12194 12205 12219 12221
= 5678 198
refl 12192
law 12224
subst 12223 198 420 10752 12225
subst 12193 12205 12194 12222 12226
subst 12193 12194 11957 12204 12227
* 12192 12121
refl 12229
law 12230
subst 12191 12192 11957 12228 12231
subst 11492 12122 11959 12189 12232
subst 11492 11959 11500 12119 12233
subst 11492 11500 11503 11956 12234
subst 11487 198 5 11488 12235
mp 11480 11481 12236
intro 12237
mp 11477 1603 12238
intro 12239
gen 12240
mp 201 11470 12241
intro 12242
dne 12243
intro 12244
gen 12245
mp 1120 11468 12246
intro 12247
spec 203 1 1603
= 0 1
imp 12250 89
imp 1061 12251
spec 194 0 1603
spec 12252 1 12253
mp 1061 12254 1603
subst 3161 1 0 1603 3181
mp 12250 12255 12256
intro 12257
mp 197 12249 12258
intro 12259
gen 12260
mp 1111 12248 12261
intro 12262
= 8 251
imp 12264 89
all 12265
imp 12266 89
imp 12267 1095
imp 1061 12268
all 12269
imp 12270 1099
imp 12271 89
imp 12272 89
imp 1061 12273
imp 12274 89
imp 12275 89
all 12276
imp 12277 89
imp 1107 12278
all 12279
imp 620 1095
imp 1061 12281
all 12282
imp 12283 205
imp 12284 89
imp 12285 89
imp 1061 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
ind 1107
= 59 173
imp 12293 89
all 12294
imp 12295 89
imp 620 12296
imp 1061 12297
all 12298
imp 107 89
imp 12299 12300
imp 12301 89
imp 12302 89
imp 424 12303
imp 12304 89
spec 12289 198 1603
mp 424 1603 10674
= 420 0
imp 12308 89
all 12309
imp 12310 89
spec 186 0 1603
imp 113 1061
imp 1057 12313
all 12314
spec 130 51 1603
spec 12315 1 12316
spec 12314 0 12317
mp 1061 12318 1603
mp 620 12319 1603
mp 12311 12312 12320
intro 12321
dne 12322
intro 12323
intro 12324
gen 12325
mp 12299 1603 12326
mp 107 12327 7426
intro 12328
mp 12302 12307 12329
intro 12330
mp 12305 12306 12331
intro 12332
mp 12291 12292 12333
= 8 228
imp 12335 89
all 12336
imp 12337 89
imp 12338 1095
imp 1061 12339
all 12340
imp 1307 89
imp 12341 12342
imp 12343 89
imp 12344 89
imp 1061 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
* 5 173
= 420 12351
imp 12352 89
all 12353
imp 12354 89
* 17 251
= 59 12356
imp 12357 89
all 12358
imp 12359 89
imp 12267 12360
imp 1061 12361
all 12362
= 118 12351
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12363 12368
imp 12369 89
imp 12370 89
imp 12355 12371
imp 12372 89
spec 12348 11934 1603
= 420 173
imp 12375 89
all 12376
imp 12377 89
spec 1068 1 1603
spec 1067 6 12379
mp 1061 12380 1603
spec 424 5 1603
mp 12378 12381 12382
mp 12355 1603 12383
= 1 173
imp 12385 89
= 70 117
imp 12387 89
all 12388
imp 12389 89
= 70 153
imp 12391 89
all 12392
imp 12393 89
imp 12390 12394
spec 1076 1 1603
spec 1075 5 12396
spec 12395 173 12397
imp 1135 1179
imp 1061 12399
spec 12400 1 1603
mp 1061 12401 1603
spec 1078 17 9977
spec 214 173 9975
mp 12267 12404 1603
mp 12386 12405 1603
mp 268 12403 12406
mp 1091 12402 12407
mp 1095 12398 12408
mp 12360 1603 12409
intro 12410
= 64 12351
spec 12358 5 1603
= 4984 12356
subst 3161 1 173 1603 3181
* 1 251
= 256 12416
spec 66 173 1603
spec 12417 5 12418
subst 12414 173 1 12415 12419
mp 12412 12413 12420
intro 12421
mp 12360 1603 12422
intro 12423
mp 12386 12411 12424
intro 12425
dne 12426
intro 12427
intro 12428
gen 12429
mp 12363 1603 12430
= 8 12351
imp 12432 89
all 12433
imp 12434 89
spec 6554 1 6555
spec 7606 11934 12436
mp 126 12437 1603
spec 1086 1 1603
spec 1085 6 12439
mp 12378 12440 12382
mp 12435 12438 12441
mp 12367 12431 12442
intro 12443
mp 12370 12384 12444
intro 12445
mp 12373 12374 12446
intro 12447
intro 12448
mp 126 1603 1603
intro 12450
intro 12451
mp 1100 1603 12452
intro 12453
dne 12454
mp 126 12449 12455
intro 12456
mp 1098 1603 1603
intro 12458
intro 12459
mp 1100 1603 12460
intro 12461
dne 12462
mp 1098 12457 12463
intro 12464
mp 1101 1603 1603
intro 12466
intro 12467
mp 1103 1603 12468
intro 12469
dne 12470
mp 1101 12465 12471
intro 12472
mp 1103 1603 6714
intro 12474
dne 12475
mp 1061 12473 12476
intro 12477
mp 1104 12478 1603
mp 12350 1603 12479
intro 12480
gen 12481
mp 1106 1603 12482
intro 12483
dne 12484
intro 12485
gen 12486
mp 12280 12334 12487
gen 12488
mp 1109 12263 12489
intro 12490
+ 8147 1
= 12492 69
imp 12493 89
all 12494
imp 12495 89
= 25 8147
imp 12497 89
all 12498
imp 12499 89
= 118 8963
imp 12501 89
all 12502
imp 12503 89
+ 8963 1
= 12505 5
imp 12506 89
all 12507
imp 12508 89
imp 12509 126
imp 12504 12510
spec 7607 8144 7608
spec 12511 59 12512
= 5 8144
imp 4615 126
spec 115 5 1603
spec 12515 8144 12516
= 1 8147
refl 8144
law 12519
subst 12518 8144 5 4002 12520
mp 12514 12517 12521
mp 12500 12513 12522
= 12505 153
imp 12524 89
all 12525
imp 12526 89
imp 1061 12527
imp 9784 12528
= 152 689
imp 12530 89
all 12531
imp 12532 89
imp 113 12533
imp 7653 12534
all 12535
= 1779 117
imp 12537 89
all 12538
imp 12539 89
* 230 17
+ 12541 1
= 12542 153
imp 12543 89
all 12544
imp 12545 89
imp 113 12546
imp 12540 12547
all 12548
all 12549
spec 162 5 1603
spec 12550 5 12551
spec 12536 51 12552
spec 12529 1 12553
mp 6749 12554 6751
mp 1061 12555 1603
mp 12496 12523 12556
intro 12557
gen 12558
gen 12559
mp 1087 12491 12560
intro 12561
+ 3494 1
= 12563 10704
imp 12564 89
all 12565
imp 12566 89
= 4304 18
imp 12568 89
all 12569
imp 12570 89
imp 12571 7604
all 12572
spec 171 5 1603
spec 12573 1 12574
spec 169 51 12575
= 174 10704
imp 12577 89
all 12578
imp 12579 89
= 12563 173
imp 12581 89
all 12582
imp 12583 89
+ 3499 1
= 12585 251
imp 12586 89
all 12587
imp 12588 89
= 12585 5
imp 12590 89
all 12591
imp 12592 89
imp 5417 12593
imp 12589 12594
+ 4291 1
= 12596 17
imp 12597 89
all 12598
imp 12599 89
= 12596 5
imp 12601 89
all 12602
imp 12603 89
imp 113 12604
imp 12600 12605
all 12606
spec 130 10704 1603
spec 12607 6 12608
spec 12595 10733 12609
= 10704 6
imp 10707 12593
spec 115 10704 1603
spec 12612 6 12613
refl 6
law 12615
subst 12385 6 8308 10722 12616
subst 10707 8308 6 12617 10705
mp 12611 12614 12618
mp 12584 12610 12619
= 7 10704
imp 12621 89
all 12622
imp 12623 89
= 391 173
imp 12625 89
all 12626
imp 12627 89
imp 191 5417
imp 12628 12629
spec 6812 198 6813
spec 12630 10733 12631
mp 178 12632 1603
= 198 10733
imp 10732 191
spec 115 198 1603
spec 12635 10733 12636
subst 10736 10733 420 10735 10750
subst 10732 420 10733 12638 10752
mp 12634 12637 12639
mp 12624 12633 12640
mp 12580 12620 12641
mp 12567 12576 12642
intro 12643
gen 12644
gen 12645
mp 1080 12562 12646
intro 12647
= 691 790
imp 12649 89
all 12650
imp 12651 89
* 117 64
= 12653 69
spec 12650 64 1603
* 132 8782
= 12656 1
* 623 5
* 689 17
= 12659 4984
refl 12658
law 12661
subst 12660 623 17 1603 12662
= 1 12659
spec 4197 5 4203
subst 12664 12658 12653 12665 12662
subst 12657 12658 69 12663 12666
mp 12654 12655 12667
intro 12668
mp 12652 1603 12669
intro 12670
gen 12671
mp 626 1603 12672
intro 12673
dne 12674
intro 12675
gen 12676
gen 12677
gen 12678
mp 1077 12648 12679
intro 12680
+ 10269 1
= 12682 69
imp 12683 89
all 12684
imp 12685 89
= 420 10269
imp 12687 89
all 12688
imp 12689 89
= 12682 5
imp 12691 89
all 12692
imp 12693 89
imp 12694 1061
imp 12690 12695
spec 12315 10269 12316
spec 12696 59 12697
= 51 10269
= 51 1
imp 12700 1061
spec 115 51 1603
spec 12701 10269 12702
= 1 10269
refl 10269
law 12705
subst 12704 10269 51 10284 12706
mp 12699 12703 12707
mp 12690 12698 12708
= 12682 153
imp 12710 89
all 12711
imp 12712 89
imp 1061 12713
imp 1241 12714
= 7672 689
imp 12716 89
all 12717
imp 12718 89
imp 113 12719
imp 1131 12720
all 12721
spec 7687 5 7688
spec 12722 51 12723
spec 12715 1 12724
mp 1057 12725 1603
mp 1061 12726 1603
mp 12686 12709 12727
intro 12728
intro 12729
gen 12730
gen 12731
mp 1069 12681 12732
intro 12733
= 51 355
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 353 12739
imp 12740 89
= 51 290
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 288 12746
imp 12747 89
s 4180
+ 12749 1
= 12750 373
imp 12751 89
all 12752
imp 12753 89
+ 378 4180
= 51 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12754 12760
imp 12761 89
imp 12748 12762
imp 366 12763
all 12764
all 12765
imp 12741 89
imp 12766 12767
imp 12768 89
imp 12769 89
imp 12741 12770
imp 12771 89
imp 12772 89
all 12773
imp 12774 89
spec 1050 51 1603
s 10269
= 347 12777
imp 12778 89
all 12779
imp 12780 89
* 1 12777
+ 12782 51
= 51 12783
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12781 12788
imp 12789 89
* 173 51
s 12791
= 7 12792
imp 12793 89
all 12794
imp 12795 89
* 1 12792
+ 12797 5
= 51 12798
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 12796 12803
imp 12804 89
s 8759
+ 12806 1
* 371 51
s 12808
= 12807 12809
imp 12810 89
all 12811
imp 12812 89
* 1 12809
+ 12814 8759
= 51 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12813 12820
imp 12821 89
imp 12805 12822
imp 366 12823
all 12824
all 12825
imp 12790 89
imp 12826 12827
imp 12828 89
imp 12829 89
imp 12790 12830
imp 12831 89
spec 12773 51 1603
+ 346 0
= 12834 12777
spec 12779 0 1603
= 12834 1
+ 51 51
= 1 12777
= 12777 1
= 1 12838
= 12838 1
+ 51 0
s 12843
= 12844 198
add0 51
law 12846
refl 12844
law 12848
subst 12845 12843 51 12847 12849
addS 51 0
law 12851
subst 12842 12844 346 12850 12852
refl 12838
law 12854
subst 12841 12838 346 12853 12855
= 12777 198
refl 12777
law 12858
subst 12857 10269 51 10284 12859
subst 12840 346 12838 12856 12860
subst 12839 12777 12838 12861 12859
+ 12838 0
add0 12838
law 12864
= 12834 10738
refl 12834
law 12867
subst 12866 346 12838 12856 12868
subst 12837 12863 12838 12865 12869
subst 12837 12838 12777 12862 12870
mp 12835 12836 12871
intro 12872
mp 12781 1603 12873
* 0 12777
+ 12875 51
= 51 12876
spec 12785 0 1603
= 1 12876
= 12876 1
+ 0 51
spec 3 51 1603
= 12876 10733
= 12875 1
* 0 12838
spec 49 12838 1603
= 12875 48
refl 12875
law 12888
subst 12887 12777 12838 12861 12889
subst 12884 12885 0 12886 12890
refl 12876
law 12892
subst 12883 12875 0 12891 12893
subst 12880 12881 51 12882 12894
subst 12879 12876 51 12895 12893
mp 12877 12878 12896
intro 12897
mp 12787 12874 12898
intro 12899
mp 12790 1603 12900
mp 12826 1603 6825
mp 12790 12902 12900
intro 12903
mp 12829 12901 12904
intro 12905
mp 12832 12833 12906
intro 12907
mp 12775 12776 12908
intro 12909
gen 12910
mp 1053 12734 12911
intro 12912
imp 900 89
= 666 5
imp 12915 89
all 12916
imp 12917 89
mp 878 1603 1603
intro 12919
intro 12920
mp 880 1603 12921
intro 12922
dne 12923
imp 3556 1718
all 12925
all 12926
= 1652 3561
imp 12928 89
all 12929
imp 12930 89
+ 3566 367
= 17 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12931 12937
imp 12938 89
imp 12939 89
imp 12927 12940
imp 12941 89
imp 12942 89
imp 362 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 3586 1307
imp 12951 12952
imp 4857 1829
all 12954
all 12955
imp 12956 4876
imp 12957 89
imp 12958 89
imp 362 12959
imp 12960 89
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
all 12965
imp 12966 89
imp 4911 113
imp 12967 12968
all 12969
imp 505 1933
all 12971
all 12972
imp 12973 597
imp 12974 89
imp 12975 89
imp 362 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
imp 12981 89
all 12982
imp 12983 89
imp 2237 113
imp 12984 12985
all 12986
all 12987
imp 505 2034
all 12989
all 12990
imp 12991 597
imp 12992 89
imp 12993 89
imp 362 12994
imp 12995 89
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
all 13000
imp 13001 89
imp 13002 609
all 13003
all 13004
all 13005
imp 6333 13006
spec 615 367 1603
spec 13007 230 13008
= 1722 367
imp 13010 89
all 13011
imp 13012 89
= 904 939
imp 13014 89
all 13015
imp 13016 89
= 1692 1833
imp 13018 89
all 13019
imp 13020 89
= 1834 5
imp 13022 89
all 13023
imp 13024 89
imp 13025 6333
imp 13021 13026
= 1803 17
imp 13028 89
all 13029
imp 13030 89
= 1803 5
imp 13032 89
all 13033
imp 13034 89
imp 113 13035
imp 13031 13036
all 13037
spec 130 367 1603
spec 13038 449 13039
spec 13027 230 13040
spec 107 367 1603
mp 13017 13041 13042
imp 6318 89
= 7 454
imp 13045 89
all 13046
imp 13047 89
imp 13044 13048
spec 226 230 1603
spec 13049 367 13050
mp 12914 13051 1603
mp 13013 13043 13052
mp 908 13009 13053
spec 12988 132 13054
spec 12970 17 13055
spec 12953 5 13056
mp 966 13057 1603
mp 1010 13058 1603
mp 122 12924 13059
subst 3161 1 0 13060 3181
spec 92 117 1603
subst 12918 0 1 13061 13062
mp 750 1603 13063
intro 13064
imp 1611 739
imp 137 196
imp 13067 89
imp 13066 13068
imp 13069 89
imp 13070 12918
+ 132 666
= 767 13072
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
+ 132 820
= 13080 832
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
imp 7604 123
imp 7594 196
imp 13089 89
imp 13088 13090
imp 13091 89
imp 13092 1791
all 13093
imp 13087 13094
imp 746 1890
all 13096
imp 867 13097
all 13098
spec 755 117 1603
spec 13099 5 13100
spec 13095 17 13101
= 821 832
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
+ 17 820
+ 230 822
= 13110 13111
imp 13112 89
all 13113
imp 13114 89
imp 13115 89
all 13116
imp 13117 89
imp 13109 13118
+ 17 857
+ 117 859
= 13120 13121
imp 13122 89
all 13123
imp 13124 89
imp 13125 89
all 13126
imp 13127 89
imp 867 13128
all 13129
spec 711 117 1603
spec 13130 17 13131
spec 13119 5 13132
imp 3586 13109
imp 12951 13134
imp 4911 867
imp 12967 13136
all 13137
+ 117 11314
+ 17 1991
= 13139 13140
imp 13141 89
all 13142
imp 13143 89
imp 13144 89
all 13145
imp 13146 89
imp 2237 13147
imp 12984 13148
all 13149
all 13150
+ 506 663
+ 454 666
= 13152 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
all 13158
imp 13159 89
+ 565 820
= 13161 832
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
* 565 5
+ 117 13169
* 565 1
+ 17 13171
= 13170 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 552 13179
imp 13002 13180
all 13181
all 13182
all 13183
imp 13168 13184
* 967 5
+ 117 13186
+ 17 1599
= 13187 13188
imp 13189 89
all 13190
imp 13191 89
imp 13192 89
all 13193
imp 13194 89
imp 552 13195
imp 608 13196
all 13197
all 13198
all 13199
imp 867 13200
all 13201
spec 875 117 1603
spec 13202 367 13203
spec 13185 230 13204
imp 1688 897
imp 1696 196
imp 13207 89
imp 13206 13208
imp 13209 89
+ 565 69
+ 506 70
= 13211 13212
imp 13213 89
all 13214
imp 13215 89
imp 13216 89
all 13217
imp 13218 89
imp 13210 13219
= 25 565
imp 13221 89
all 13222
imp 13223 89
imp 13224 7069
imp 13031 196
imp 13226 89
imp 13225 13227
imp 13228 89
+ 967 69
= 13230 883
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
all 13235
imp 13236 89
imp 13229 13237
all 13238
imp 7072 13239
spec 894 367 1603
spec 13240 230 13241
mp 900 13242 1603
spec 13220 117 13243
mp 913 13244 1603
mp 13160 13205 13245
spec 13151 132 13246
spec 13138 17 13247
spec 13135 5 13248
mp 966 13249 1603
mp 1010 13250 1603
mp 683 13133 13251
mp 13079 13102 13252
spec 13071 1 13253
mp 881 13254 1603
mp 750 1603 13255
intro 13256
mp 12914 13065 13257
intro 13258
dne 13259
intro 13260
intro 13261
intro 13262
intro 13263
gen 13264
gen 13265
gen 13266
gen 13267
gen 13268
gen 13269
gen 13270
mp 1021 12913 13271
intro 13272
* 5 0
+ 117 13274
+ 17 59
= 13275 13276
imp 13277 89
all 13278
imp 13279 89
spec 888 0 1603
* 1 0
+ 17 13282
+ 5 52
= 13283 13284
spec 13278 51 1603
= 13275 1
= 117 1
= 18 1
+ 17 8144
= 1 13290
= 13290 1
= 13290 25
refl 13284
law 13294
subst 13293 52 1 8205 13295
subst 13292 8 13 8350 13296
subst 13291 13284 13 13297 13295
subst 13289 13 13284 13298 8350
= 1 18
mp 877 1603 1603
intro 13301
intro 13302
mp 880 1603 13303
intro 13304
dne 13305
mp 742 13306 1603
refl 8
law 13308
subst 13300 8 17 13307 13309
subst 13288 8 13284 13299 13310
= 13275 118
mul0 1
law 13313
refl 13283
law 13315
subst 13312 13282 0 13314 13316
subst 13287 3502 17 3508 13317
subst 13287 17 13284 13311 13318
mp 13285 13286 13319
intro 13320
mp 13280 13281 13321
intro 13322
intro 13323
gen 13324
intro 13325
gen 13326
gen 13327
mp 895 13273 13328
intro 13329
imp 3227 581
all 13331
all 13332
imp 13333 4568
imp 13334 89
imp 13335 89
imp 362 13336
imp 13337 89
imp 13338 89
all 13339
imp 13340 89
imp 13341 89
all 13342
imp 13343 89
imp 3258 867
imp 13344 13345
all 13346
all 13347
imp 871 13348
all 13349
imp 3892 4598
imp 13351 89
imp 13352 89
imp 362 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
all 13359
imp 13360 89
imp 3175 839
imp 13361 13362
all 13363
all 13364
ind 871
spec 3997 5 3998
mp 13361 13367 1603
subst 3410 5 51 13368 3412
+ 51 857
= 13370 860
imp 13371 89
all 13372
imp 13373 89
imp 13374 89
all 13375
imp 13376 89
= 13120 860
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
all 13382
imp 13383 89
spec 765 132 1603
spec 13384 51 13385
subst 13377 51 1 4620 13386
subst 13128 51 5 13369 13387
intro 13388
intro 13389
gen 13390
gen 13391
mp 13365 13366 13392
imp 1916 983
all 13394
all 13395
imp 13396 3274
imp 13397 89
imp 13398 89
imp 362 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 13404 89
all 13405
imp 13406 89
imp 13407 4740
imp 13408 89
imp 13409 89
all 13410
imp 4638 983
all 13412
all 13413
imp 13414 4658
imp 13415 89
imp 13416 89
imp 362 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
imp 13422 89
all 13423
imp 13424 89
imp 937 4682
imp 13426 89
imp 13427 89
imp 362 13428
imp 13429 89
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
imp 13436 4057
imp 13437 89
imp 13438 89
all 13439
imp 13440 89
imp 13425 13441
spec 4087 17 4088
spec 13442 5 13443
mp 13344 13444 1603
+ 132 11314
+ 117 1991
= 13446 13447
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
all 13452
imp 13453 89
+ 230 13169
+ 132 13171
= 13455 13456
imp 13457 89
all 13458
imp 13459 89
imp 13460 89
all 13461
imp 13462 89
+ 17 13186
+ 230 1599
= 13464 13465
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
all 13470
imp 13471 89
refl 117
law 13473
subst 9931 117 368 1603 13474
* 132 565
+ 13476 13186
= 13477 13188
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
all 13482
imp 13483 89
subst 4817 17 3323 1603 4825
+ 506 13169
+ 454 13171
= 13486 13487
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
+ 132 13186
+ 117 1599
= 13495 13496
imp 13497 89
all 13498
imp 13499 89
imp 13500 89
all 13501
imp 13502 89
+ 565 13186
= 13504 13188
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
all 13509
imp 13510 89
+ 790 1599
= 13477 13512
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
all 13517
imp 13518 89
imp 13511 13519
imp 13503 13520
+ 230 2480
* 918 1
+ 132 13523
= 13522 13524
imp 13525 89
all 13526
imp 13527 89
imp 13528 89
all 13529
imp 13530 89
+ 117 2480
+ 17 13523
= 13532 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
all 13538
imp 13539 89
+ 840 2480
+ 151 13523
= 13541 13542
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13540 13549
imp 13531 13550
all 13551
* 1702 5
+ 367 13553
* 1702 1
+ 132 13555
= 13554 13556
imp 13557 89
all 13558
imp 13559 89
imp 13560 89
all 13561
imp 13562 89
+ 117 13553
+ 17 13555
= 13564 13565
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
all 13570
imp 13571 89
+ 4345 13553
+ 151 13555
= 13573 13574
imp 13575 89
all 13576
imp 13577 89
imp 13578 89
all 13579
imp 13580 89
imp 13572 13581
imp 13563 13582
all 13583
all 13584
* 1813 5
+ 230 13586
* 1813 1
+ 132 13588
= 13587 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
+ 117 13586
+ 17 13588
= 13597 13598
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
+ 840 13586
+ 151 13588
= 13606 13607
imp 13608 89
all 13609
imp 13610 89
imp 13611 89
all 13612
imp 13613 89
imp 13605 13614
imp 13596 13615
all 13616
all 13617
all 13618
spec 855 454 1603
spec 13619 5 13620
spec 13585 1 13621
spec 13552 367 13622
spec 13521 230 13623
imp 937 999
imp 13625 89
imp 13626 89
imp 362 13627
imp 13628 89
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
imp 12927 4840
imp 13636 89
imp 13637 89
imp 362 13638
imp 13639 89
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
all 13644
imp 13645 89
= 13495 13188
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
all 13651
imp 13652 89
imp 3586 13653
imp 13646 13654
imp 4911 13540
imp 12967 13656
all 13657
spec 13658 5 1603
spec 13655 1 13659
mp 13635 13660 1603
mp 4693 13661 1603
mp 13179 13624 13662
mp 13494 13663 1603
subst 13484 3323 17 13485 13664
subst 13472 368 117 13475 13665
intro 13666
mp 4739 13667 4823
intro 13668
mp 4693 13669 4932
intro 13670
mp 4742 13671 1603
mp 13463 1603 13672
intro 13673
gen 13674
mp 4744 4812 13675
intro 13676
dne 13677
intro 13678
mp 13408 1603 4820
intro 13680
dne 13681
mp 4739 13679 13682
intro 13683
mp 13407 1603 1603
intro 13685
intro 13686
mp 13408 1603 13687
intro 13688
dne 13689
mp 13407 13684 13690
intro 13691
mp 13409 13692 1603
mp 13454 1603 13693
intro 13694
gen 13695
mp 13411 13445 13696
intro 13697
dne 13698
intro 13699
intro 13700
gen 13701
gen 13702
intro 13703
gen 13704
mp 13350 13393 13705
intro 13706
gen 13707
gen 13708
gen 13709
mp 876 13330 13710
intro 13711
+ 3596 820
= 13713 842
imp 13714 89
all 13715
imp 13716 89
imp 13717 89
all 13718
imp 13719 89
+ 3596 822
= 841 13721
imp 13722 89
all 13723
imp 13724 89
imp 13725 89
all 13726
imp 13727 89
+ 1563 857
* 230 132
+ 13730 859
= 13729 13731
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
all 13736
imp 13737 89
+ 13730 857
= 13739 860
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
all 13744
imp 13745 89
= 13729 860
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
all 13751
imp 13752 89
imp 13746 13753
imp 13738 13754
+ 3677 11314
= 13756 13447
imp 13757 89
all 13758
imp 13759 89
imp 13760 89
all 13761
imp 13762 89
= 13756 13140
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 13147 13770
imp 13763 13771
all 13772
+ 132 13169
+ 117 13171
= 13774 13775
imp 13776 89
all 13777
imp 13778 89
imp 13779 89
all 13780
imp 13781 89
= 13774 13172
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
all 13787
imp 13788 89
imp 13179 13789
imp 13782 13790
all 13791
all 13792
spec 787 132 1603
spec 13793 153 13794
spec 13773 69 13795
spec 13755 70 13796
+ 367 857
+ 230 859
= 13798 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
all 13804
imp 13805 89
* 367 17
+ 13807 857
+ 12541 859
= 13808 13809
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
all 13814
imp 13815 89
imp 13806 13816
+ 454 11314
= 13818 13447
imp 13819 89
all 13820
imp 13821 89
imp 13822 89
all 13823
imp 13824 89
* 454 17
+ 13826 11314
+ 790 1991
= 13827 13828
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
imp 13825 13835
all 13836
+ 151 13169
+ 790 13171
= 13838 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
imp 13782 13846
all 13847
all 13848
spec 802 132 1603
spec 13849 117 13850
spec 13837 17 13851
spec 13817 5 13852
mp 830 13853 1603
mp 13728 13797 13854
+ 132 857
= 13856 13121
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
all 13861
imp 13862 89
+ 804 857
+ 806 859
= 13864 13865
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
all 13870
imp 13871 89
imp 13863 13872
+ 230 11314
= 13874 13447
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
all 13879
imp 13880 89
+ 9504 11314
+ 806 1991
= 13882 13883
imp 13884 89
all 13885
imp 13886 89
imp 13887 89
all 13888
imp 13889 89
imp 13881 13890
all 13891
+ 804 13169
+ 806 13171
= 13893 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13782 13901
all 13902
all 13903
spec 818 132 1603
spec 13904 5 13905
spec 13892 1 13906
spec 13873 17 13907
mp 839 13908 1603
mp 13720 13855 13909
intro 13910
intro 13911
gen 13912
gen 13913
gen 13914
gen 13915
gen 13916
mp 856 13712 13917
intro 13918
+ 1442 820
+ 8784 822
= 13920 13921
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
+ 5061 857
+ 7975 859
= 13929 13930
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
all 13935
imp 13936 89
* 367 790
+ 1442 13938
= 13939 13921
imp 13940 89
all 13941
imp 13942 89
spec 13935 69 1603
* 230 69
+ 804 13945
* 230 70
+ 806 13947
= 13946 13948
spec 13941 70 1603
= 13939 1
* 17 675
+ 230 13807
* 117 13953
= 13954 1
* 17 676
* 117 13080
= 13957 1
* 1 9504
+ 13959 806
* 367 153
+ 8784 13961
= 1 13962
= 13962 1
+ 806 13959
spec 8838 13959 8839
= 13962 8836
= 13961 1
* 230 4984
* 367 8759
= 13970 1
* 1 12541
* 5 4345
= 13973 59
spec 8620 17 8621
refl 13972
law 13976
subst 13974 12541 9504 13975 13977
* 3323 17
* 368 1
* 5 822
= 13980 13981
spec 85 230 4184
spec 13982 17 13983
* 666 17
* 820 117
= 13986 553
refl 13985
law 13988
subst 13987 666 3323 8622 13989
= 1 13986
* 857 1
* 454 59
= 13992 13993
all 13994
spec 86 230 1603
spec 13995 1 13996
spec 8648 17 13997
subst 13991 13985 13969 13998 13989
subst 13971 13985 13979 13990 13999
subst 13971 13979 13972 13984 14000
subst 13971 13972 13959 13978 14001
= 13961 822
refl 13947
law 14004
subst 14003 70 4984 10221 14005
subst 13968 13969 13959 14002 14006
refl 13948
law 14008
subst 13967 13947 13959 14007 14009
subst 13964 13965 13960 13966 14010
subst 13963 13948 13960 14011 14009
* 17 8472
* 117 8476
= 14014 1
* 17 3323
+ 14016 806
* 117 368
+ 14018 8784
= 14019 8837
= 14018 1
* 4984 230
spec 10213 230 10214
* 70 230
* 153 367
= 14025 4055
refl 14024
law 14027
subst 14026 70 4984 10221 14028
= 1 14025
spec 10196 230 10226
subst 14030 14024 14016 14031 14028
subst 14021 14024 14022 14029 14032
subst 14021 14022 13959 14023 14033
refl 14017
law 14035
subst 14020 14016 13959 14034 14036
* 117 8019
+ 14018 623
= 14038 14039
spec 8976 3323 8977
spec 14040 117 14041
subst 14015 14017 13960 14037 14042
= 13957 623
= 13080 1
= 13080 133
refl 676
law 14047
subst 14046 666 3323 8622 14048
subst 14045 8533 8472 8540 14049
refl 13956
law 14051
subst 14044 676 8472 14050 14052
subst 13958 14013 13960 14043 14053
subst 13958 13960 13948 14012 14054
= 13954 623
refl 13952
law 14057
subst 14056 675 676 1603 14058
subst 13955 13956 13948 14055 14059
* 5 9504
+ 14061 804
= 1 13954
+ 1022 132
* 17 14064
+ 4815 230
* 117 14066
= 14067 1
* 17 1022
+ 14069 804
* 117 4815
+ 14071 1442
+ 1 1442
= 14072 14073
= 14071 1
* 8782 230
spec 10235 230 10236
* 69 230
* 790 367
= 14079 4055
refl 14078
law 14081
subst 14080 69 8782 10370 14082
= 1 14079
spec 10512 230 10513
subst 14084 14078 14069 14085 14082
subst 14075 14078 14076 14083 14086
subst 14075 14076 14061 14077 14087
refl 14070
law 14089
subst 14074 14069 14061 14088 14090
* 117 8028
+ 14071 623
= 14092 14093
spec 8976 1022 8977
spec 14094 132 14095
subst 14068 14070 14062 14091 14096
= 13953 1
+ 132 1022
spec 3456 1022 3457
= 13953 1779
spec 8620 5 8621
refl 675
law 14103
subst 14101 663 1022 14102 14104
subst 14098 14099 14064 14100 14105
subst 14056 675 14064 14106 14058
subst 13955 14065 14062 14097 14107
subst 14063 13952 14062 14108 14058
+ 804 14061
= 11157 14073
spec 15 804 1603
spec 14111 14061 14112
= 13939 11157
= 13938 1
* 230 8782
* 367 806
= 14117 1
* 5 12541
* 17 4345
= 14120 70
refl 14119
law 14122
subst 14121 12541 9504 13975 14123
* 1022 17
* 4815 1
* 17 822
= 14126 14127
spec 10197 230 10198
spec 14128 17 14129
* 663 17
* 13807 117
= 14132 553
refl 14131
law 14134
subst 14133 663 1022 14102 14135
= 1 14132
* 13807 1
* 367 70
= 14138 14139
spec 13995 5 13996
spec 14140 17 14141
subst 14137 14131 14116 14142 14135
subst 14118 14131 14125 14136 14143
subst 14118 14125 14119 14130 14144
subst 14118 14119 14061 14124 14145
= 13938 822
refl 13945
law 14148
subst 14147 69 8782 10370 14149
subst 14115 14116 14061 14146 14150
refl 13946
law 14152
subst 14114 13945 14061 14151 14153
subst 13951 14110 14062 14113 14154
subst 13951 14062 13952 14109 14155
subst 13951 13952 13948 14060 14156
mp 13949 13950 14157
intro 14158
mp 13943 13944 14159
intro 14160
mp 13937 1603 14161
intro 14162
gen 14163
mp 679 1603 14164
intro 14165
dne 14166
mp 13928 1603 14167
intro 14168
gen 14169
mp 682 1603 14170
intro 14171
dne 14172
intro 14173
gen 14174
gen 14175
gen 14176
gen 14177
mp 819 13919 14178
intro 14179
+ 840 13938
= 14181 13721
imp 14182 89
all 14183
imp 14184 89
spec 13736 69 1603
+ 151 13945
+ 790 13947
= 14187 14188
spec 14183 70 1603
= 14181 1
* 675 17
* 13953 117
= 14193 1
* 676 17
* 13080 117
= 14196 1
+ 3596 13961
= 1 14198
= 14198 1
+ 1 13961
= 14198 14201
refl 14188
law 14203
subst 14202 790 806 9163 14204
subst 14200 13948 13965 14010 14205
subst 14200 13965 13960 13966 14206
subst 14199 14188 13960 14207 14204
* 8472 17
* 8476 117
= 14210 1
+ 13979 790
* 368 117
+ 14213 3596
= 14214 1
+ 13959 790
* 5 4986
+ 14217 3596
+ 14217 1
= 14218 14219
refl 14216
law 14221
subst 14220 790 806 9163 14222
+ 1 3596
= 14214 14224
= 14213 1
subst 14226 13972 13959 13978 13984
refl 14212
law 14228
subst 14225 13979 13959 14227 14229
subst 14215 14216 13960 14223 14230
* 8476 1
+ 13980 691
= 14232 14233
* 8061 1
* 8060 1
+ 14236 59
= 14235 14237
all 14238
spec 80 3323 1603
spec 14239 117 14240
spec 14234 17 14241
subst 14211 14212 13960 14231 14242
= 14196 553
refl 14195
law 14245
subst 14244 676 8472 14050 14246
subst 14197 14209 13960 14243 14247
subst 14197 13960 14188 14208 14248
= 14193 553
refl 14192
law 14251
subst 14250 675 676 1603 14252
subst 14194 14195 14188 14249 14253
= 1 14193
* 14064 17
* 14066 117
= 14257 1
+ 14125 151
* 4815 117
+ 14260 840
= 14261 1
+ 14061 151
* 17 4986
+ 14264 840
+ 14264 1
= 14265 14266
refl 14263
law 14268
subst 14267 151 804 3469 14269
= 14261 3473
= 14260 1
subst 14272 14119 14061 14124 14130
refl 14259
law 14274
subst 14271 14125 14061 14273 14275
subst 14262 14263 14062 14270 14276
* 14066 1
+ 14126 666
= 14278 14279
* 8567 1
* 5014 1
+ 14282 59
= 14281 14283
all 14284
spec 80 1022 1603
spec 14285 132 14286
spec 14280 17 14287
subst 14258 14259 14062 14277 14288
subst 14250 675 14064 14106 14252
subst 14194 14256 14062 14289 14290
subst 14255 14192 14062 14291 14252
+ 1 13938
= 14181 14293
refl 14187
law 14295
subst 14294 151 804 3469 14296
subst 14191 13946 14110 14154 14297
subst 14191 14110 14062 14113 14298
subst 14191 14062 14192 14292 14299
subst 14191 14192 14188 14254 14300
mp 14189 14190 14301
intro 14302
mp 14185 14186 14303
intro 14304
mp 13738 1603 14305
intro 14306
gen 14307
mp 679 1603 14308
intro 14309
dne 14310
mp 13728 1603 14311
intro 14312
gen 14313
mp 682 1603 14314
intro 14315
dne 14316
intro 14317
gen 14318
gen 14319
gen 14320
gen 14321
mp 803 14180 14322
intro 14323
+ 117 822
= 821 14325
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
all 14330
imp 14331 89
+ 132 859
= 13798 14333
imp 14334 89
all 14335
imp 14336 89
imp 14337 89
all 14338
imp 14339 89
+ 230 857
= 14341 14333
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
+ 230 1991
= 13818 14348
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
+ 367 13171
= 13486 14356
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
all 14361
imp 14362 89
* 506 138
+ 454 14364
= 14365 14348
imp 14366 89
all 14367
imp 14368 89
spec 14361 140 1603
* 454 140
+ 367 14371
* 454 25
+ 132 14373
= 14372 14374
spec 14367 25 1603
= 14365 1
+ 367 4488
+ 14378 857
* 506 132
+ 454 14380
* 506 17
+ 14381 14382
= 14383 1
+ 230 13826
+ 14385 857
* 506 117
+ 367 14387
+ 14388 14382
= 14389 1
+ 14341 13826
+ 367 14382
+ 14392 14387
= 14393 1
+ 14333 13826
+ 13874 14387
= 14396 1
+ 8060 132
+ 4078 14398
* 506 140
+ 230 14400
= 1 14401
= 14401 1
+ 4078 8060
+ 132 14404
* 117 506
+ 507 14406
+ 230 14407
= 14408 1
+ 132 8060
+ 4078 14410
+ 230 14406
+ 507 14412
+ 507 1
= 14413 14414
spec 3456 8060 3457
refl 14411
law 14417
subst 14415 14410 14398 14416 14418
+ 230 14414
+ 507 1779
= 14420 14421
spec 4264 4078 4265
spec 14422 8060 14423
subst 14409 14411 14399 14419 14424
= 14401 1779
= 14400 1
* 454 42
+ 5 117
* 506 14429
= 14430 1
+ 859 13826
+ 11314 14387
= 14433 1
+ 4078 13826
+ 507 14387
= 14436 14414
= 1991 5408
spec 66 454 1603
spec 14438 17 14439
refl 14435
law 14441
subst 14437 13826 8060 14440 14442
+ 1 14387
= 14433 14444
spec 14438 1 14439
refl 14432
law 14447
subst 14445 859 4078 14446 14448
subst 14434 14435 14404 14443 14449
* 506 8
+ 11314 1991
= 14451 14452
* 565 8
+ 13169 13171
= 14454 14455
all 14456
spec 74 454 1603
spec 14457 1 14458
spec 14453 17 14459
subst 14431 14432 14404 14450 14460
= 14400 1991
spec 3496 1 3497
refl 14373
law 14464
subst 14462 25 42 14463 14465
subst 14427 14428 14404 14461 14466
refl 14374
law 14468
subst 14426 14373 14404 14467 14469
subst 14403 14405 14399 14425 14470
subst 14402 14374 14399 14471 14469
+ 4078 132
+ 14473 8060
+ 507 230
+ 14475 14406
= 14476 1
+ 14475 1
= 14478 14421
* 17 565
+ 14480 5
+ 14481 1
+ 14480 8
= 14482 14483
all 14484
spec 23 4078 1603
spec 14485 132 14486
spec 14479 8060 14487
subst 14477 14411 14399 14419 14488
+ 14473 13826
+ 14475 14387
= 14491 14478
refl 14490
law 14493
subst 14492 13826 8060 14440 14494
= 14396 14444
= 13874 1
+ 132 4078
spec 3456 4078 3457
= 13874 1779
refl 14333
law 14501
subst 14500 859 4078 14446 14502
subst 14497 14498 14473 14499 14503
refl 14395
law 14505
subst 14496 14333 14473 14504 14506
subst 14397 14490 14474 14495 14507
subst 14397 14474 14399 14489 14508
subst 14397 14399 14374 14472 14509
= 14393 14444
refl 14391
law 14512
subst 14511 14341 14333 1603 14513
subst 14394 14395 14374 14510 14514
+ 8060 230
+ 455 14516
= 1 14393
+ 455 230
+ 14519 8060
* 17 506
+ 14521 367
+ 14522 14406
= 14523 1
+ 230 8060
+ 455 14525
+ 367 14406
+ 14521 14527
+ 14521 1
= 14528 14529
spec 8253 8060 8254
refl 14526
law 14532
subst 14530 14525 14516 14531 14533
+ 14522 1
+ 14521 896
= 14535 14536
+ 4421 5
+ 14538 1
+ 4421 8
= 14539 14540
all 14541
spec 23 455 1603
spec 14542 230 14543
spec 14537 8060 14544
subst 14524 14526 14517 14534 14545
+ 14519 13826
+ 14522 14387
= 14548 14535
refl 14547
law 14550
subst 14549 13826 8060 14440 14551
= 14392 1
+ 230 455
spec 8253 455 8254
= 14392 896
spec 14438 5 14439
refl 14341
law 14558
subst 14556 857 455 14557 14559
subst 14553 14554 14519 14555 14560
subst 14511 14341 14519 14561 14513
subst 14394 14547 14520 14552 14562
subst 14394 14520 14517 14546 14563
subst 14518 14391 14517 14564 14513
+ 14516 455
+ 14406 367
+ 14567 14521
= 14568 1
+ 8060 14519
+ 14406 14529
+ 14406 1
+ 14521 14572
= 14571 14573
+ 13476 8
+ 13476 1
+ 5 14576
= 14575 14577
all 14578
spec 34 8060 1603
spec 14579 455 14580
spec 14574 230 14581
+ 8060 14554
+ 367 14521
+ 14406 14584
= 14585 14572
refl 14583
law 14587
subst 14586 14554 14519 14555 14588
+ 14567 1
+ 14406 896
= 14590 14591
+ 13476 5
+ 14593 1
= 14594 14575
all 14595
spec 23 8060 1603
spec 14596 230 14597
spec 14592 455 14598
subst 14569 14583 14570 14589 14599
subst 14569 14570 14517 14582 14600
+ 14516 857
+ 14567 14382
= 14603 14590
refl 14602
law 14605
subst 14604 857 455 14557 14606
+ 1 14382
= 14389 14608
= 14388 1
= 14388 896
refl 14385
law 14612
subst 14611 13826 8060 14440 14613
subst 14610 14525 14516 14531 14614
refl 14386
law 14616
subst 14609 14385 14516 14615 14617
subst 14390 14602 14566 14607 14618
subst 14390 14566 14517 14601 14619
subst 14390 14517 14391 14565 14620
subst 14390 14391 14374 14515 14621
= 14383 14608
refl 14379
law 14624
subst 14623 14378 14385 1603 14625
subst 14384 14386 14374 14622 14626
+ 5014 367
+ 455 14628
= 1 14383
+ 14628 455
* 132 506
+ 14632 454
+ 14633 14521
= 14634 1
+ 455 367
+ 5014 14636
+ 14632 14529
+ 14632 1
+ 14521 14639
= 14638 14640
* 230 565
+ 14642 8
+ 14642 1
+ 5 14644
= 14643 14645
all 14646
spec 34 5014 1603
spec 14647 455 14648
spec 14641 367 14649
+ 367 455
+ 5014 14651
+ 454 14521
+ 14632 14653
= 14654 14639
+ 1 454
= 904 14656
spec 15 367 1603
spec 14657 455 14658
refl 14652
law 14660
subst 14655 14651 14636 14659 14661
+ 14633 1
+ 14632 904
= 14663 14664
+ 14642 5
+ 14666 1
= 14667 14643
all 14668
spec 23 5014 1603
spec 14669 367 14670
spec 14665 455 14671
subst 14635 14652 14637 14662 14672
subst 14635 14637 14629 14650 14673
+ 14628 857
+ 14633 14382
= 14676 14663
refl 14675
law 14678
subst 14677 857 455 14557 14679
= 14381 1
+ 367 5014
spec 14657 5014 14658
= 14381 904
spec 14438 117 14439
refl 14378
law 14686
subst 14684 4488 5014 14685 14687
subst 14681 14682 14628 14683 14688
subst 14623 14378 14628 14689 14625
subst 14384 14675 14631 14680 14690
subst 14384 14631 14629 14674 14691
subst 14630 14379 14629 14692 14625
+ 455 5014
+ 367 14694
+ 14521 14632
+ 454 14696
= 14697 1
+ 455 14682
+ 454 14632
+ 14521 14700
= 14701 14529
refl 14699
law 14703
subst 14702 14682 14628 14683 14704
+ 454 14529
+ 14521 904
= 14706 14707
+ 506 8
+ 5 1692
= 14709 14710
all 14711
spec 34 367 1603
spec 14712 455 14713
spec 14708 5014 14714
subst 14698 14699 14629 14705 14715
= 14365 904
= 14364 1
* 454 14429
* 506 662
= 14720 1
+ 857 4488
+ 14382 14380
= 14723 1
+ 455 4488
+ 14521 14380
= 14726 14529
refl 14725
law 14728
subst 14727 4488 5014 14685 14729
+ 1 14380
= 14723 14731
refl 14722
law 14733
subst 14732 857 455 14557 14734
subst 14724 14725 14694 14730 14735
* 506 25
+ 14382 1991
= 14737 14738
spec 14457 5 14458
spec 14739 117 14740
subst 14721 14722 14694 14736 14741
= 14364 1991
spec 8538 5 8539
refl 14371
law 14745
subst 14743 140 14429 14744 14746
subst 14718 14719 14694 14742 14747
refl 14372
law 14749
subst 14717 14371 14694 14748 14750
subst 14377 14695 14629 14716 14751
subst 14377 14629 14379 14693 14752
subst 14377 14379 14374 14627 14753
mp 14375 14376 14754
intro 14755
mp 14369 14370 14756
intro 14757
mp 14363 1603 14758
intro 14759
gen 14760
mp 14344 1603 14761
intro 14762
dne 14763
mp 14355 1603 14764
intro 14765
gen 14766
mp 14347 1603 14767
intro 14768
dne 14769
mp 14340 1603 14770
intro 14771
gen 14772
mp 679 1603 14773
intro 14774
dne 14775
mp 14332 1603 14776
intro 14777
gen 14778
mp 682 1603 14779
intro 14780
dne 14781
intro 14782
intro 14783
gen 14784
gen 14785
gen 14786
gen 14787
mp 788 14324 14788
intro 14789
+ 5 3210
+ 5 70
= 14791 14792
imp 14793 89
all 14794
imp 14795 89
spec 762 0 1603
+ 1 13274
= 14798 14798
spec 14794 0 1603
refl 14798
law 14801
mp 14799 14800 14802
intro 14803
mp 14796 14797 14804
intro 14805
gen 14806
gen 14807
mp 766 14790 14808
intro 14809
imp 122 89
mp 743 1603 1603
intro 14812
intro 14813
mp 745 1603 14814
intro 14815
dne 14816
imp 12342 1135
spec 211 17 1603
spec 14818 5 14819
mp 14811 14820 1603
mp 742 14817 14821
subst 3161 1 0 14822 3181
subst 12918 0 1 14823 13062
mp 750 1603 14824
intro 14825
+ 138 666
= 675 14827
imp 14828 89
all 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 14834 750
imp 750 14834
imp 14836 89
imp 14835 14837
+ 6241 822
= 821 14839
imp 14840 89
all 14841
imp 14842 89
imp 14843 89
all 14844
imp 14845 89
imp 14846 12918
imp 12918 14846
imp 14848 89
imp 14847 14849
imp 14850 89
+ 721 859
= 858 14852
imp 14853 89
all 14854
imp 14855 89
imp 14856 89
all 14857
imp 14858 89
imp 14859 1791
imp 1791 14859
imp 14861 89
imp 14860 14862
imp 14863 89
all 14864
spec 736 117 1603
spec 14865 17 14866
spec 14851 1 14867
mp 14835 1603 1603
intro 14869
intro 14870
mp 14838 14868 14871
intro 14872
dne 14873
= 1 140
mp 738 1603 1603
intro 14876
intro 14877
mp 745 1603 14878
intro 14879
dne 14880
mp 122 14881 1603
refl 25
law 14883
subst 14875 25 5 14882 14884
subst 13109 5 25 14885 1603
mp 14834 14874 14886
mp 750 1603 14887
intro 14888
mp 14811 14826 14889
intro 14890
dne 14891
intro 14892
gen 14893
intro 14894
gen 14895
gen 14896
gen 14897
mp 756 14810 14898
intro 14899
+ 0 691
= 700 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
all 14906
imp 14907 89
+ 17 663
+ 0 666
= 14909 14910
imp 14911 89
all 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 750
spec 660 17 1603
spec 14918 1 14919
+ 721 689
+ 3504 691
= 14921 14922
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
all 14927
imp 14928 89
+ 665 663
+ 3502 666
= 14930 14931
imp 14932 89
all 14933
imp 14934 89
imp 14935 89
all 14936
imp 14937 89
= 767 14910
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
all 14943
imp 14944 89
imp 14938 14945
+ 662 820
+ 665 822
= 14947 14948
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
all 14953
imp 14954 89
= 13080 14325
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
all 14960
imp 14961 89
imp 14955 14962
all 14963
+ 662 857
+ 665 859
= 14965 14966
imp 14967 89
all 14968
imp 14969 89
imp 14970 89
all 14971
imp 14972 89
imp 14973 13863
all 14974
all 14975
spec 687 17 1603
spec 14976 1 14977
spec 14964 0 14978
spec 14946 5 14979
+ 132 117
+ 14981 663
= 14982 768
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
= 1 3502
refl 10708
law 14991
subst 14990 10708 5 10712 14992
= 14909 13072
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
all 14998
imp 14999 89
imp 782 15000
= 13110 14325
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 839 15008
all 15009
spec 711 17 1603
spec 15010 5 15011
spec 15001 8 15012
mp 729 15013 1603
subst 15000 8 8 13309 15014
subst 14989 5 10708 14993 15015
mp 14929 14980 15016
mp 14908 14920 15017
intro 15018
mp 730 1603 15019
= 14921 701
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
+ 14981 666
= 14909 15028
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
imp 14989 15035
spec 15010 8 15011
spec 15036 5 15037
+ 8322 666
= 14909 15039
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 14945 14938
imp 14962 14955
all 15048
imp 13863 14973
all 15050
all 15051
spec 716 17 1603
spec 15052 1 15053
spec 15049 0 15054
spec 15047 5 15055
imp 750 14917
spec 719 17 1603
spec 15057 1 15058
mp 635 15059 1603
mp 14908 15056 15060
subst 15046 8 8 13309 15061
subst 14989 10708 5 10712 15062
mp 15027 15038 15063
intro 15064
mp 731 15020 15065
intro 15066
gen 15067
gen 15068
gen 15069
mp 737 14900 15070
intro 15071
= 690 14901
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
all 15077
imp 15078 89
+ 17 3211
= 15080 647
imp 15081 89
all 15082
imp 15083 89
spec 15077 0 1603
+ 0 70
= 14791 15086
spec 15082 1 1603
= 15080 1
= 153 1
+ 0 153
= 1 15091
= 15091 1
+ 0 4984
spec 3 4984 1603
= 15091 2
refl 15086
law 15097
subst 15096 70 4984 10221 15098
subst 15093 15094 4984 15095 15099
subst 15092 15086 4984 15100 15098
subst 15090 4984 15086 15101 10221
= 1 153
refl 70
law 15104
subst 15103 70 5 1603 15105
subst 4615 70 15086 15102 15106
= 15080 25
refl 14791
law 15109
subst 15108 3210 0 3214 15110
subst 15089 10708 5 10712 15111
subst 15089 5 15086 15107 15112
mp 15087 15088 15113
intro 15114
mp 15084 15085 15115
intro 15116
mp 15079 1603 15117
intro 15118
gen 15119
mp 657 1603 15120
intro 15121
dne 15122
intro 15123
gen 15124
gen 15125
mp 720 15072 15126
intro 15127
+ 4276 820
+ 117 132
+ 15130 822
= 15129 15131
imp 15132 89
all 15133
imp 15134 89
imp 15135 89
all 15136
imp 15137 89
+ 132 367
+ 15139 857
+ 132 230
+ 15141 859
= 15140 15142
imp 15143 89
all 15144
imp 15145 89
imp 15146 89
all 15147
imp 15148 89
+ 4276 13807
= 15150 15131
imp 15151 89
all 15152
imp 15153 89
spec 15147 5 1603
spec 15152 1 1603
= 15150 1
+ 17 675
+ 117 13953
= 15159 1
+ 17 676
+ 117 13080
= 15162 1
+ 3323 665
+ 15130 820
= 1 15165
= 15165 1
+ 665 3323
+ 15130 368
= 15169 1
+ 17 8472
+ 117 8019
+ 368 118
= 15172 15173
spec 4287 3323 4288
spec 15174 117 15175
+ 17 8533
+ 117 8535
= 15178 118
refl 15177
law 15180
subst 15179 8533 8472 8540 15181
+ 15130 1
+ 117 133
= 15183 15184
spec 4306 117 4307
spec 15185 3323 15186
subst 15170 15177 15171 15182 15187
subst 15170 15171 15164 15176 15188
= 15165 15183
refl 667
law 15191
subst 15190 666 3323 8622 15192
subst 15167 15168 15164 15189 15193
subst 15166 667 15164 15194 15192
= 15162 118
refl 15161
law 15197
subst 15196 676 8472 14050 15198
subst 15163 15171 15164 15176 15199
subst 15163 15164 667 15195 15200
= 15159 118
refl 15158
law 15203
subst 15202 675 676 1603 15204
subst 15160 15161 667 15201 15205
+ 1022 662
= 1 15159
+ 17 14064
+ 117 8028
+ 4815 118
= 15210 15211
spec 4287 1022 4288
spec 15212 132 15213
subst 15202 675 14064 14106 15204
subst 15160 15209 15207 15214 15215
subst 15208 15158 15207 15216 15204
+ 662 1022
+ 4276 4815
= 15219 1
+ 17 14099
+ 230 4815
+ 117 15222
= 15223 118
refl 15221
law 15225
subst 15224 14099 14064 14100 15226
spec 4302 1022 4308
subst 15220 15221 15209 15227 15228
subst 15220 15209 15207 15214 15229
= 15150 4300
refl 664
law 15232
subst 15231 663 1022 14102 15233
subst 15157 15218 15207 15230 15234
subst 15157 15207 15158 15217 15235
subst 15157 15158 667 15206 15236
mp 668 15156 15237
intro 15238
mp 15154 15155 15239
intro 15240
mp 15149 1603 15241
intro 15242
gen 15243
mp 679 1603 15244
intro 15245
dne 15246
mp 15138 1603 15247
intro 15248
gen 15249
mp 682 1603 15250
intro 15251
dne 15252
intro 15253
gen 15254
gen 15255
gen 15256
gen 15257
mp 717 15128 15258
intro 15259
= 13080 13111
imp 15261 89
all 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
spec 15265 1 1603
= 692 690
spec 13074 5 1603
+ 132 12541
= 1 15271
refl 690
law 15273
subst 15272 690 692 1603 15274
mp 15269 15270 15275
intro 15276
mp 13076 15268 15277
intro 15278
mp 15267 1603 15279
intro 15280
gen 15281
mp 695 1603 15282
intro 15283
dne 15284
mp 13079 1603 15285
intro 15286
gen 15287
mp 698 1603 15288
intro 15289
dne 15290
intro 15291
gen 15292
gen 15293
gen 15294
mp 712 15260 15295
intro 15296
= 13953 823
imp 15298 89
all 15299
imp 15300 89
spec 13804 5 1603
spec 15299 1 1603
= 15158 15161
+ 1 13953
+ 1 13080
= 15305 15306
= 13953 13080
imp 15307 15308
+ 1 14378
= 15310 13
= 14378 5
imp 15311 15312
all 15313
spec 46 675 1603
spec 15314 676 15315
spec 15309 17 15316
= 1 15162
subst 15318 15161 15164 15200 15198
subst 15167 15164 15161 15319 15194
subst 15157 667 15161 15320 1603
= 1 15150
subst 15322 664 15207 15235 15233
subst 15160 15207 664 15323 15216
subst 15160 664 15161 15321 15324
mp 15304 15317 15325
mp 677 15303 15326
intro 15327
mp 15301 15302 15328
intro 15329
mp 13806 1603 15330
intro 15331
gen 15332
mp 670 1603 15333
intro 15334
dne 15335
mp 830 1603 15336
intro 15337
gen 15338
mp 673 1603 15339
intro 15340
dne 15341
intro 15342
gen 15343
gen 15344
gen 15345
gen 15346
mp 688 15297 15347
intro 15348
= 691 117
imp 15350 89
all 15351
imp 15352 89
+ 117 151
= 691 15354
imp 15355 89
all 15356
imp 15357 89
= 691 151
imp 15359 89
all 15360
imp 15361 89
= 666 4303
imp 15363 89
all 15364
imp 15365 89
= 666 132
imp 15367 89
all 15368
imp 15369 89
imp 15366 15370
imp 12918 15371
= 822 18
imp 15373 89
all 15374
imp 15375 89
= 822 17
imp 15377 89
all 15378
imp 15379 89
imp 15376 15380
imp 1791 15381
all 15382
spec 644 117 1603
spec 15383 17 15384
spec 15372 153 15385
= 153 153
spec 15360 5 1603
refl 153
law 15389
mp 15387 15388 15390
intro 15391
mp 15362 15386 15392
= 623 646
spec 15356 1 1603
= 689 1
= 1 15354
refl 646
law 15398
subst 15397 646 647 1603 15399
+ 0 689
= 1 15401
= 15401 1
+ 0 553
spec 3 553 1603
= 15401 2
refl 647
law 15407
subst 15406 623 553 4190 15408
subst 15403 15404 553 15405 15409
subst 15402 647 553 15410 15408
subst 15396 553 647 15411 4190
subst 15396 647 646 15400 15412
mp 15394 15395 15413
intro 15414
mp 15358 15393 15415
mp 15353 1603 15416
intro 15417
gen 15418
mp 650 1603 15419
intro 15420
dne 15421
mp 627 1603 15422
intro 15423
gen 15424
mp 653 1603 15425
intro 15426
dne 15427
intro 15428
gen 15429
gen 15430
mp 661 15349 15431
intro 15432
= 623 8102
imp 15434 89
all 15435
imp 15436 89
= 691 17
imp 15438 89
all 15439
imp 15440 89
= 691 18
imp 15442 89
all 15443
imp 15444 89
imp 15445 750
imp 15441 15446
= 666 18
imp 15448 89
all 15449
imp 15450 89
imp 15451 12918
imp 1607 15452
all 15453
spec 639 17 1603
spec 15454 1 15455
spec 15447 5 15456
mp 635 15457 1603
subst 750 8 13 8350 1603
mp 15437 15458 15459
intro 15460
intro 15461
gen 15462
gen 15463
gen 15464
mp 645 15433 15465
intro 15466
= 691 721
imp 15468 89
all 15469
= 666 117
imp 15471 89
all 15472
imp 15473 89
+ 14981 1
= 15475 132
imp 15476 89
all 15477
imp 15478 89
= 17 0
subst 4817 17 0 1603 4825
spec 92 132 1603
subst 1791 0 17 15481 15482
intro 15483
= 118 0
imp 15485 89
all 15486
imp 15487 89
spec 621 17 1603
+ 0 132
= 15183 15490
imp 15491 89
all 15492
imp 15493 89
+ 0 5
= 4304 15495
imp 15496 89
all 15497
imp 15498 89
= 133 0
imp 15500 89
all 15501
imp 15502 89
imp 15499 15503
+ 1223 1
= 15505 18
imp 15506 89
all 15507
imp 15508 89
imp 15509 6551
all 15510
spec 171 17 1603
spec 15511 0 15512
spec 15504 117 15513
= 15475 15490
imp 15515 89
all 15516
imp 15517 89
= 15183 14981
imp 15519 89
all 15520
imp 15521 89
+ 15141 1
= 15523 1677
imp 15524 89
all 15525
imp 15526 89
+ 1677 1
= 15528 5
imp 15529 89
all 15530
imp 15531 89
= 15523 5
imp 15533 89
all 15534
imp 15535 89
imp 15532 15536
imp 15527 15537
+ 0 117
+ 230 367
+ 15540 1
= 15541 17
imp 15542 89
all 15543
imp 15544 89
= 15541 5
imp 15546 89
all 15547
imp 15548 89
imp 113 15549
imp 15545 15550
all 15551
spec 130 665 1603
spec 15552 721 15553
spec 15538 15539 15554
= 665 721
= 15130 1
imp 15557 15536
spec 115 665 1603
spec 15558 721 15559
= 1 14981
spec 8538 17 8539
refl 721
law 15563
subst 15561 721 665 15562 15564
mp 15556 15560 15565
mp 15522 15555 15566
= 133 15490
imp 15568 89
all 15569
imp 15570 89
= 15528 230
imp 15572 89
all 15573
imp 15574 89
imp 6294 15532
imp 15575 15576
+ 1689 1
= 15578 17
imp 15579 89
all 15580
imp 15581 89
= 15578 5
imp 15583 89
all 15584
imp 15585 89
imp 113 15586
imp 15582 15587
all 15588
spec 130 721 1603
spec 15589 117 15590
spec 15577 15539 15591
mp 15479 15592 1603
= 117 15539
spec 7640 15539 7641
= 1 15490
spec 3 117 1603
refl 15539
law 15598
subst 15596 15539 117 15597 15599
mp 15594 15595 15600
mp 15571 15593 15601
mp 15518 15567 15602
mp 15494 15514 15603
mp 15488 15489 15604
mp 15480 15484 15605
intro 15606
+ 663 1
= 15608 132
imp 15609 89
all 15610
imp 15611 89
= 15475 663
imp 15613 89
all 15614
imp 15615 89
= 15528 13807
imp 15617 89
all 15618
imp 15619 89
+ 13807 1
= 15621 5
imp 15622 89
all 15623
imp 15624 89
imp 15625 15532
imp 15620 15626
spec 15589 691 15590
spec 15627 117 15628
= 721 691
= 14981 1
imp 15631 15532
spec 115 721 1603
spec 15632 691 15633
= 1 663
refl 691
law 15636
subst 15635 691 721 1603 15637
mp 15630 15634 15638
mp 15616 15629 15639
= 12542 132
imp 15641 89
all 15642
imp 15643 89
= 15608 12541
imp 15645 89
all 15646
imp 15647 89
= 15621 4345
imp 15649 89
all 15650
imp 15651 89
+ 4345 1
= 15653 5
imp 15654 89
all 15655
imp 15656 89
imp 15657 15625
imp 15652 15658
+ 4488 1
= 15660 17
imp 15661 89
all 15662
imp 15663 89
= 15660 5
imp 15665 89
all 15666
imp 15667 89
imp 113 15668
imp 15664 15669
all 15670
spec 130 691 1603
spec 15671 689 15672
spec 15659 117 15673
= 1779 230
imp 15675 89
all 15676
imp 15677 89
= 896 367
imp 15679 89
all 15680
imp 15681 89
= 15621 820
imp 15683 89
all 15684
imp 15685 89
imp 113 15686
imp 15682 15687
= 904 454
imp 15689 89
all 15690
imp 15691 89
+ 13826 1
= 15693 857
imp 15694 89
all 15695
imp 15696 89
imp 113 15697
imp 15692 15698
all 15699
= 1692 117
imp 15701 89
all 15702
imp 15703 89
+ 14382 1
= 15705 153
imp 15706 89
all 15707
imp 15708 89
imp 113 15709
imp 15704 15710
all 15711
all 15712
spec 162 132 1603
spec 15713 132 15714
spec 15700 1 15715
spec 15688 5 15716
spec 97 132 1603
mp 15678 15717 15718
imp 1099 1091
spec 211 5 1603
spec 15720 1 15721
mp 205 15722 1603
mp 209 15719 15723
mp 15648 15674 15724
= 689 117
= 12541 1
imp 15727 15657
spec 115 689 1603
spec 15728 117 15729
mp 15726 15730 1603
mp 15644 15725 15731
mp 15612 15640 15732
mp 15479 15607 15733
mp 15474 1603 15734
intro 15735
= 822 132
imp 15737 89
all 15738
imp 15739 89
spec 15738 1 1603
= 13072 14981
= 8626 8096
= 820 132
imp 15743 15744
+ 1 13826
= 15746 13
= 13826 5
imp 15747 15748
all 15749
spec 46 666 1603
spec 15750 117 15751
spec 15745 132 15752
= 821 1
+ 12541 666
+ 4345 820
= 15756 1
* 230 25
* 367 140
= 15759 1
= 15759 822
refl 15758
law 15762
subst 15761 25 5 1603 15763
subst 15760 663 14981 1603 15764
= 1 15759
* 367 118
+ 4345 822
= 15767 15768
* 454 8
+ 857 859
= 15770 15771
all 15772
spec 74 230 1603
spec 15773 17 15774
spec 15769 1 15775
subst 15766 15758 15755 15776 15763
subst 15757 15758 14981 15765 15777
= 821 8626
= 1 4345
refl 12541
law 15781
subst 15780 12541 132 1603 15782
refl 13072
law 15784
subst 15779 132 12541 15783 15785
subst 15754 15755 14981 15778 15786
mp 15742 15753 15787
mp 15471 15741 15788
intro 15789
mp 15740 1603 15790
intro 15791
gen 15792
mp 112 1603 15793
intro 15794
dne 15795
mp 15474 1603 15796
intro 15797
mp 205 15736 15798
intro 15799
dne 15800
mp 15474 1603 15801
intro 15802
gen 15803
mp 15470 1603 15804
intro 15805
dne 15806
mp 15441 1603 15807
intro 15808
gen 15809
mp 626 1603 15810
intro 15811
dne 15812
intro 15813
intro 15814
gen 15815
gen 15816
gen 15817
mp 640 15467 15818
intro 15819
spec 219 1 1603
spec 218 0 15821
mp 620 15822 1603
mp 102 15823 9744
intro 15824
gen 15825
mp 622 15820 15826
intro 15827
imp 3258 113
imp 13344 15829
all 15830
all 15831
imp 612 15832
all 15833
imp 3175 113
imp 13361 15835
all 15836
all 15837
ind 612
spec 12515 1 12516
refl 51
law 15841
subst 12700 51 1 4620 15842
subst 3161 51 5 13369 15843
mp 109 15840 15844
intro 15845
intro 15846
gen 15847
gen 15848
mp 15838 15839 15849
+ 8060 1
= 15851 117
imp 15852 89
all 15853
imp 15854 89
= 133 8060
imp 15856 89
all 15857
imp 15858 89
= 1779 14406
imp 15860 89
all 15861
imp 15862 89
= 14572 5
imp 15864 89
all 15865
imp 15866 89
imp 15867 6294
imp 15863 15868
spec 7635 368 7636
spec 15869 17 15870
= 117 368
spec 7640 368 7641
mp 15872 15873 1603
mp 15859 15871 15874
= 8019 117
imp 15876 89
all 15877
imp 15878 89
= 15851 368
imp 15880 89
all 15881
imp 15882 89
= 14572 8060
imp 15884 89
all 15885
imp 15886 89
= 15851 5
imp 15888 89
all 15889
imp 15890 89
imp 15891 15867
imp 15887 15892
= 14576 17
imp 15894 89
all 15895
imp 15896 89
= 14576 5
imp 15898 89
all 15899
imp 15900 89
imp 113 15901
imp 15897 15902
all 15903
spec 130 368 1603
spec 15904 3323 15905
spec 15893 17 15906
= 14572 69
imp 15908 89
all 15909
imp 15910 89
imp 6333 15911
imp 122 15912
spec 12550 1 12551
spec 160 367 15914
spec 15913 230 15915
imp 3586 126
imp 13646 15917
spec 12970 5 1603
spec 15918 1 15919
mp 13635 15920 1603
mp 4693 15921 1603
mp 113 15916 15922
mp 908 15923 1603
mp 15883 15907 15924
= 3323 17
= 368 1
imp 15927 15891
spec 115 3323 1603
spec 15928 17 15929
mp 15926 15930 13485
mp 15879 15925 15931
mp 15855 15875 15932
intro 15933
mp 4739 15934 4823
intro 15935
mp 4693 15936 4932
intro 15937
mp 4742 15938 1603
mp 137 1603 15939
intro 15940
gen 15941
mp 4744 4812 15942
intro 15943
dne 15944
intro 15945
mp 4739 15946 13682
intro 15947
mp 13407 15948 13690
intro 15949
mp 13409 15950 1603
mp 122 1603 15951
intro 15952
gen 15953
mp 13411 13445 15954
intro 15955
dne 15956
intro 15957
intro 15958
gen 15959
gen 15960
intro 15961
gen 15962
mp 15834 15850 15963
intro 15964
gen 15965
gen 15966
mp 616 15828 15967
intro 15968
imp 4634 89
= 117 3323
imp 15971 89
imp 4693 15972
imp 15973 89
imp 15974 89
all 15975
imp 15976 89
s 11339
= 7 15978
imp 15979 89
all 15980
imp 15981 89
* 1 15978
+ 15983 5
= 117 15984
imp 15985 89
all 15986
imp 15987 89
imp 15988 89
imp 15982 15989
imp 15990 89
imp 15991 89
all 15992
imp 5257 89
all 15994
imp 15995 89
all 15996
spec 447 5 1603
spec 15997 1 15998
spec 445 117 15999
= 132 4055
imp 16001 89
imp 3586 16002
imp 16003 89
imp 16004 89
all 16005
imp 16006 89
spec 16005 1 1603
= 132 355
imp 16009 89
all 16010
imp 16011 89
imp 16012 89
imp 353 16013
imp 16014 89
= 367 290
imp 16016 89
all 16017
imp 16018 89
imp 16019 89
imp 288 16020
imp 16021 89
= 367 573
imp 16023 89
all 16024
imp 16025 89
imp 16026 89
imp 572 16027
imp 16028 89
imp 16022 16029
imp 1916 16030
all 16031
all 16032
= 174 1938
imp 16034 89
all 16035
imp 16036 89
+ 1943 17
= 132 16038
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 16037 16043
imp 16044 89
imp 16045 89
imp 16033 16046
imp 16047 89
imp 16048 89
imp 16015 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
spec 4691 17 1603
= 347 5326
imp 16056 89
all 16057
imp 16058 89
+ 5331 51
= 117 16060
imp 16061 89
all 16062
imp 16063 89
imp 16064 89
imp 16059 16065
imp 16066 89
* 371 132
s 16068
= 509 16069
imp 16070 89
all 16071
imp 16072 89
* 1 16069
+ 16074 507
= 230 16075
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
imp 16073 16080
imp 16081 89
imp 1416 16082
imp 505 16083
all 16084
all 16085
imp 16086 15992
imp 16087 89
imp 16088 89
imp 16067 16089
imp 16090 89
spec 16052 5 1603
mp 16067 1603 1603
= 391 1833
imp 16094 89
all 16095
imp 16096 89
* 5370 230
s 16098
= 568 16099
imp 16100 89
all 16101
imp 16102 89
* 1 16099
+ 16104 566
= 367 16105
imp 16106 89
all 16107
imp 16108 89
imp 16109 89
imp 16103 16110
imp 16111 89
imp 6086 16112
imp 16097 16113
* 371 367
s 16115
= 970 16116
imp 16117 89
all 16118
imp 16119 89
* 1 16116
+ 16121 968
= 454 16122
imp 16123 89
all 16124
imp 16125 89
imp 16126 89
imp 16120 16127
imp 16128 89
imp 1274 16129
imp 4772 16130
all 16131
spec 16132 5 1603
spec 16114 1 16133
imp 6333 5417
imp 6593 16135
spec 6812 367 6813
spec 16136 449 16137
mp 505 16138 1603
mp 13017 16139 13042
mp 3227 16134 16140
mp 1416 16141 1603
intro 16142
intro 16143
gen 16144
gen 16145
mp 16086 1603 16146
mp 15991 16147 1603
intro 16148
mp 16088 16093 16149
intro 16150
mp 16091 16092 16151
intro 16152
mp 16054 16055 16153
intro 16154
mp 4693 1603 16155
* 3231 17
s 16157
= 370 16158
imp 16159 89
all 16160
imp 16161 89
* 1 16158
+ 16163 368
= 117 16164
imp 16165 89
all 16166
imp 16167 89
imp 16168 89
imp 16162 16169
imp 16170 89
= 229 16158
imp 16172 89
all 16173
imp 16174 89
+ 16163 132
= 117 16176
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 16175 16181
imp 16182 89
* 4642 117
s 16184
= 938 16185
imp 16186 89
all 16187
imp 16188 89
* 1 16185
+ 16190 230
= 132 16191
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16189 16196
imp 16197 89
= 7 16185
imp 16199 89
all 16200
imp 16201 89
+ 16190 5
= 132 16203
imp 16204 89
all 16205
imp 16206 89
imp 16207 89
imp 16202 16208
imp 16209 89
imp 16210 4814
imp 16198 16211
* 4776 132
s 16213
= 174 16214
imp 16215 89
all 16216
imp 16217 89
* 1 16214
+ 16219 17
= 230 16220
imp 16221 89
all 16222
imp 16223 89
imp 16224 89
imp 16218 16225
imp 16226 89
= 7 16214
imp 16228 89
all 16229
imp 16230 89
+ 16219 5
= 230 16232
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
imp 16231 16237
imp 16238 89
imp 16239 109
imp 16227 16240
all 16241
imp 6086 109
imp 6074 16243
all 16244
all 16245
= 454 319
imp 16247 89
all 16248
imp 16249 89
imp 16250 89
imp 317 16251
imp 16252 89
= 454 331
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 330 16258
imp 16259 89
imp 16260 109
imp 16253 16261
all 16262
all 16263
all 16264
spec 344 17 1603
spec 16265 5 16266
spec 16246 228 16267
spec 16242 117 16268
spec 16212 3323 16269
mp 16183 16270 1603
= 938 231
imp 16272 89
all 16273
imp 16274 89
= 1652 449
imp 16276 89
all 16277
imp 16278 89
* 449 117
s 16280
= 7 16281
imp 16282 89
all 16283
imp 16284 89
* 1 16281
+ 16286 5
= 132 16287
imp 16288 89
all 16289
imp 16290 89
imp 16291 89
imp 16285 16292
imp 16293 89
= 457 16185
imp 16295 89
all 16296
imp 16297 89
+ 16190 455
= 132 16299
imp 16300 89
all 16301
imp 16302 89
imp 16303 89
imp 16298 16304
imp 16305 89
imp 16294 16306
imp 16279 16307
imp 3227 16083
all 16309
spec 16310 132 1603
spec 16308 1 16311
spec 97 228 1603
mp 16275 16312 16313
mp 15991 16314 1603
mp 16171 16271 16315
mp 15971 16156 16316
intro 16317
mp 15974 16008 16318
intro 16319
mp 16007 1603 16320
intro 16321
gen 16322
mp 15993 16000 16323
intro 16324
dne 16325
intro 16326
mp 489 1603 1603
intro 16328
intro 16329
mp 491 1603 16330
intro 16331
dne 16332
mp 489 16327 16333
intro 16334
mp 473 1603 1603
intro 16336
intro 16337
mp 491 1603 16338
intro 16339
dne 16340
mp 473 16335 16341
intro 16342
mp 492 1603 1603
intro 16344
intro 16345
mp 494 1603 16346
intro 16347
dne 16348
mp 492 16343 16349
intro 16350
mp 494 1603 5976
intro 16352
dne 16353
mp 362 16351 16354
intro 16355
mp 495 16356 1603
mp 15977 1603 16357
intro 16358
gen 16359
mp 497 1603 16360
intro 16361
dne 16362
mp 15970 1603 16363
intro 16364
gen 16365
mp 500 1603 16366
intro 16367
dne 16368
intro 16369
gen 16370
gen 16371
gen 16372
mp 564 15969 16373
intro 16374
imp 306 89
all 16376
+ 1218 5
= 16378 17
imp 16379 89
all 16380
imp 16381 89
imp 16382 89
imp 330 16383
imp 16384 89
imp 16385 89
all 16386
imp 16387 89
* 198 5
spec 436 16389 1603
spec 16388 17 16390
imp 338 89
all 16392
imp 16393 89
spec 16392 1 1603
= 16378 230
imp 16396 89
all 16397
imp 16398 89
imp 16399 89
imp 330 16400
imp 16401 89
imp 16402 338
* 1144 1
+ 16404 5
= 16405 367
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
imp 5118 16410
imp 16411 89
imp 16412 5127
all 16413
= 299 454
imp 16415 89
all 16416
imp 16417 89
imp 16418 89
imp 288 16419
imp 16420 89
= 454 290
imp 16422 89
all 16423
imp 16424 89
imp 16425 89
imp 288 16426
imp 16427 89
imp 16421 16428
all 16429
all 16430
spec 441 117 1603
spec 16431 17 16432
spec 16414 5 16433
spec 16403 1 16434
mp 306 16435 1603
mp 297 16395 16436
intro 16437
mp 16394 1603 16438
intro 16439
gen 16440
mp 16377 16391 16441
intro 16442
dne 16443
gen 16444
gen 16445
gen 16446
mp 448 16375 16447
intro 16448
mp 288 1603 1603
intro 16450
intro 16451
mp 305 1603 16452
intro 16453
dne 16454
mp 288 1603 16455
mp 303 1603 1603
intro 16457
intro 16458
mp 305 1603 16459
intro 16460
dne 16461
spec 321 1 1603
= 230 1
+ 7541 17
= 16465 42
= 1218 318
spec 66 284 1603
spec 16467 1 16468
refl 299
law 16470
subst 16466 298 289 16469 16471
= 1 16465
subst 16473 299 132 1603 16471
subst 16464 299 290 16472 16474
mp 291 16463 16475
intro 16476
mp 323 1603 16477
intro 16478
gen 16479
mp 302 16462 16480
intro 16481
dne 16482
mp 294 16456 16483
intro 16484
intro 16485
gen 16486
gen 16487
gen 16488
gen 16489
mp 442 16449 16490
intro 16491
= 269 173
imp 16493 89
all 16494
imp 16495 89
imp 16496 89
imp 268 16497
imp 16498 89
imp 16499 89
all 16500
imp 16501 89
imp 435 16502
all 16503
= 7 173
imp 16505 89
all 16506
imp 16507 89
+ 11471 5
= 16509 0
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
imp 16508 16514
imp 16515 89
imp 16516 89
all 16517
imp 16518 89
ind 435
+ 58 0
= 16521 0
imp 16522 89
all 16523
imp 16524 89
imp 16525 89
imp 424 16526
imp 16527 89
spec 16517 0 1603
* 198 0
+ 16530 0
= 16531 0
spec 16523 0 1603
* 6 0
+ 16534 0
= 16535 1
mul0 198
law 16537
add0 16530
law 16539
subst 16536 16530 0 16538 16540
mp 16532 16533 16541
intro 16542
mp 16525 12307 16543
intro 16544
mp 16528 16529 16545
intro 16546
mp 16519 16520 16547
+ 239 5
= 16549 251
imp 16550 89
all 16551
imp 16552 89
imp 16553 89
imp 9762 16554
imp 16555 89
imp 16556 89
all 16557
imp 16558 89
mp 429 1603 1603
intro 16560
intro 16561
mp 431 1603 16562
intro 16563
dne 16564
+ 10880 5
= 16566 228
imp 16567 89
all 16568
imp 16569 89
imp 16570 89
imp 9853 16571
imp 16572 89
imp 16573 89
all 16574
imp 16575 89
= 6 251
imp 16577 89
= 5365 228
imp 16579 89
all 16580
imp 16581 89
+ 239 173
= 16583 251
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
imp 16582 16588
imp 16589 89
spec 16574 6 1603
imp 10703 89
= 5371 5
imp 16593 89
all 16594
imp 16595 89
imp 16592 16596
imp 5417 16597
spec 215 6 1603
spec 16598 251 16599
mp 6757 16600 1603
mp 16578 16601 1603
mp 16582 1603 16602
+ 256 6
= 16604 173
spec 16585 1 1603
+ 236 173
= 16607 1
s 269
+ 236 17
s 16610
= 16611 198
refl 16609
law 16613
subst 16612 269 17 1603 16614
addS 256 5
law 16616
subst 16608 16609 173 16615 16617
mp 16605 16606 16618
intro 16619
mp 16587 16603 16620
intro 16621
mp 16590 16591 16622
intro 16623
mp 16576 1603 16624
intro 16625
+ 239 0
= 16627 251
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 7661 16632
imp 16633 89
spec 16574 0 1603
spec 424 117 1603
mp 7661 1603 16636
* 251 198
+ 16638 0
= 16639 173
spec 16629 198 1603
* 228 6
+ 16642 0
= 16643 1
+ 256 251
+ 236 228
= 16646 1
+ 64 1
+ 64 173
= 16648 16649
= 1 228
subst 12385 6 251 1603 12616
refl 251
law 16653
subst 16651 251 6 16652 16654
+ 58 6
refl 16656
law 16657
subst 16650 6 251 16655 16658
subst 16647 16604 173 16618 16659
mulS 251 1
law 16661
add0 16638
law 16663
subst 16644 16638 16645 16662 16664
subst 16644 16645 173 16660 16665
mp 16640 16641 16666
intro 16667
mp 16631 16637 16668
intro 16669
mp 16634 16635 16670
intro 16671
mp 16576 1603 16672
intro 16673
mp 16578 16626 16674
intro 16675
dne 16676
mp 16576 1603 16677
intro 16678
gen 16679
mp 428 16565 16680
intro 16681
dne 16682
intro 16683
mp 268 1603 1603
intro 16685
intro 16686
mp 431 1603 16687
intro 16688
dne 16689
mp 268 16684 16690
mp 16559 1603 16691
intro 16692
gen 16693
mp 434 1603 16694
intro 16695
dne 16696
intro 16697
gen 16698
mp 16504 16548 16699
gen 16700
mp 437 16492 16701
intro 16702
imp 102 424
spec 180 0 1603
spec 16704 1 16705
mp 102 16706 9744
gen 16707
mp 425 16703 16708
intro 16709
= 5 51
= 17 51
= 229 5326
imp 16713 89
all 16714
imp 16715 89
+ 5331 132
= 117 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16716 16722
imp 16723 89
imp 5339 13288
imp 16724 16725
= 174 5288
imp 16727 89
all 16728
imp 16729 89
+ 5293 17
= 132 16731
imp 16732 89
all 16733
imp 16734 89
imp 16735 89
imp 16730 16736
imp 16737 89
= 7 5288
imp 16739 89
all 16740
imp 16741 89
+ 5293 5
= 132 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16742 16748
imp 16749 89
imp 16750 109
imp 16738 16751
all 16752
= 367 319
imp 16754 89
all 16755
imp 16756 89
imp 16757 89
imp 317 16758
imp 16759 89
= 367 331
imp 16761 89
all 16762
imp 16763 89
imp 16764 89
imp 330 16765
imp 16766 89
imp 16767 109
imp 16760 16768
all 16769
all 16770
all 16771
spec 344 5 1603
spec 16772 1 16773
spec 342 0 16774
spec 16753 17 16775
spec 16726 51 16776
mp 403 16777 1603
mp 362 16778 1603
intro 16779
mp 403 1603 1603
intro 16781
intro 16782
mp 405 1603 16783
intro 16784
dne 16785
mp 403 16780 16786
intro 16787
mp 390 1603 1603
intro 16789
intro 16790
mp 405 1603 16791
intro 16792
dne 16793
mp 390 16788 16794
intro 16795
mp 406 1603 1603
intro 16797
intro 16798
mp 408 1603 16799
intro 16800
dne 16801
mp 406 16796 16802
intro 16803
mp 408 1603 5976
intro 16805
dne 16806
mp 362 16804 16807
intro 16808
mp 409 16809 1603
mp 16712 1603 16810
intro 16811
gen 16812
mp 411 1603 16813
intro 16814
dne 16815
mp 16711 1603 16816
intro 16817
gen 16818
mp 414 1603 16819
intro 16820
dne 16821
intro 16822
gen 16823
gen 16824
mp 419 16710 16825
intro 16826
+ 1218 17
= 16828 230
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 317 16833
imp 16834 89
+ 7714 117
= 16836 367
imp 16837 89
all 16838
imp 16839 89
imp 16840 89
imp 7522 16841
imp 16842 89
= 7 6869
imp 16844 89
all 16845
imp 16846 89
+ 7714 5
= 16848 367
imp 16849 89
all 16850
imp 16851 89
imp 16852 89
imp 16847 16853
imp 16854 89
imp 16855 4615
imp 16843 16856
+ 7726 17
= 16858 454
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 6908 16863
imp 16864 89
= 7 6904
imp 16866 89
all 16867
imp 16868 89
+ 7726 5
= 16870 454
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
imp 16869 16875
imp 16876 89
imp 16877 109
imp 16865 16878
all 16879
= 257 506
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
imp 255 16885
imp 16886 89
= 269 506
imp 16888 89
all 16889
imp 16890 89
imp 16891 89
imp 268 16892
imp 16893 89
imp 16894 109
imp 16887 16895
all 16896
all 16897
spec 281 132 1603
spec 16898 283 16899
spec 16880 5 16900
spec 16857 1 16901
+ 6874 5
= 367 16903
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 16847 16908
imp 16909 89
imp 16910 16855
+ 7748 5
= 16912 454
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 1265 16917
imp 16918 89
imp 1274 16919
all 16920
= 506 290
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 288 16926
imp 16927 89
= 299 506
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 288 16933
imp 16934 89
imp 16928 16935
all 16936
all 16937
spec 310 132 1603
spec 16938 117 16939
spec 16921 17 16940
spec 16911 5 16941
mp 326 16942 1603
mp 16835 16902 16943
spec 16911 1 16941
mp 338 16945 1603
mp 16402 16944 16946
intro 16947
intro 16948
gen 16949
gen 16950
gen 16951
gen 16952
gen 16953
mp 345 16827 16954
intro 16955
mp 296 1603 16452
intro 16957
dne 16958
mp 288 1603 16959
spec 16830 1 1603
= 16465 1
subst 16962 290 132 7459 16472
mp 300 16961 16963
intro 16964
mp 16832 1603 16965
intro 16966
gen 16967
mp 293 7449 16968
intro 16969
dne 16970
mp 303 16960 16971
intro 16972
intro 16973
gen 16974
gen 16975
gen 16976
gen 16977
mp 311 16956 16978
intro 16979
imp 241 89
all 16981
= 237 16610
= 8096 3495
= 132 117
imp 16984 16985
= 3455 13
= 230 5
imp 16987 16988
all 16989
spec 46 117 1603
spec 16990 17 16991
spec 16986 236 16992
+ 11339 132
= 16994 1
= 367 1
+ 10880 117
+ 11339 117
= 16997 16998
imp 1091 4615
imp 126 17000
spec 219 5 1603
spec 17001 1 17002
= 391 231
imp 17004 89
all 17005
imp 17006 89
= 229 449
imp 17008 89
all 17009
imp 17010 89
+ 526 117
= 17012 367
+ 10880 132
= 17014 367
imp 17015 209
imp 17013 17016
imp 17011 17017
= 938 939
imp 17019 89
all 17020
imp 17021 89
+ 1937 132
= 17023 454
* 449 1
+ 17025 230
= 17026 454
imp 17027 209
imp 17024 17028
imp 17022 17029
all 17030
= 1652 1833
imp 17032 89
all 17033
imp 17034 89
+ 940 230
= 17036 506
* 939 1
+ 17038 17
= 17039 506
imp 17040 209
imp 17037 17041
imp 17035 17042
all 17043
all 17044
= 229 2909
imp 17046 89
all 17047
imp 17048 89
+ 3560 117
= 17050 565
* 1833 1
+ 17052 17
= 17053 565
imp 17054 209
imp 17051 17055
imp 17049 17056
all 17057
all 17058
all 17059
= 237 967
= 240 967
imp 17062 209
imp 17061 17063
imp 235 17064
all 17065
all 17066
all 17067
all 17068
spec 249 230 1603
spec 17069 132 17070
spec 17060 17 17071
spec 17045 117 17072
spec 17031 1 17073
spec 17018 5 17074
mp 17007 17075 1603
mp 241 17076 1603
mp 238 17077 1603
mp 113 17003 17078
= 938 449
imp 17080 89
all 17081
imp 17082 89
= 16994 367
= 16997 367
imp 17085 1091
imp 17084 17086
imp 17083 17087
= 1652 939
imp 17089 89
all 17090
imp 17091 89
+ 1937 230
= 17093 454
+ 17025 132
= 17095 454
imp 17096 209
imp 17094 17097
imp 17092 17098
all 17099
= 1722 1833
imp 17101 89
all 17102
imp 17103 89
+ 940 367
= 17105 506
imp 17106 17041
imp 17104 17107
all 17108
all 17109
spec 17060 117 17071
spec 17110 17 17111
spec 17100 5 17112
spec 17088 1 17113
mp 235 17114 1603
mp 238 17115 1603
mp 241 17116 1603
mp 209 17079 17117
subst 3410 5 1 17118 3412
subst 3161 1 5 17119 3181
refl 16610
law 17121
subst 16999 5 1 17120 17122
= 1 17012
refl 240
law 17125
subst 17124 240 230 1603 17126
subst 16996 240 16610 17123 17127
subst 16995 230 16610 17128 1603
mp 16983 16993 17129
mp 4813 1603 17130
intro 17131
gen 17132
mp 16982 1603 17133
intro 17134
dne 17135
mp 37 1603 17136
intro 17137
gen 17138
mp 260 1603 17139
intro 17140
dne 17141
intro 17142
mp 273 1603 1603
intro 17144
intro 17145
mp 275 1603 17146
intro 17147
dne 17148
mp 273 17143 17149
intro 17150
mp 275 1603 16687
intro 17152
dne 17153
mp 268 17151 17154
intro 17155
mp 276 17156 1603
intro 17157
mp 261 1603 1603
intro 17159
intro 17160
mp 263 1603 17161
intro 17162
dne 17163
mp 261 17158 17164
intro 17165
mp 255 1603 1603
intro 17167
intro 17168
mp 263 1603 17169
intro 17170
dne 17171
mp 255 17166 17172
intro 17173
mp 264 17174 1603
intro 17175
intro 17176
gen 17177
gen 17178
gen 17179
gen 17180
mp 282 16980 17181
intro 17182
s 16994
+ 17184 1
= 17185 16994
imp 17186 89
all 17187
imp 17188 89
spec 186 237 1603
+ 17012 1
= 17191 16994
imp 17192 89
all 17193
imp 17194 89
= 17185 17012
imp 17196 89
all 17197
imp 17198 89
+ 16280 230
s 17200
+ 17201 1
* 449 17
+ 17203 132
= 17202 17204
imp 17205 89
all 17206
imp 17207 89
+ 17204 1
= 17209 5
imp 17210 89
all 17211
imp 17212 89
= 17202 5
imp 17214 89
all 17215
imp 17216 89
imp 17213 17217
imp 17208 17218
* 939 132
+ 17220 367
s 17221
+ 17222 1
= 17223 17
imp 17224 89
all 17225
imp 17226 89
= 17223 5
imp 17228 89
all 17229
imp 17230 89
imp 113 17231
imp 17227 17232
all 17233
s 237
spec 130 17235 1603
spec 17234 240 17236
spec 17219 237 17237
+ 11339 231
+ 17239 1
= 17240 17012
imp 17241 89
all 17242
imp 17243 89
= 17185 17239
imp 17245 89
all 17246
imp 17247 89
+ 16280 449
= 17202 17249
imp 17250 89
all 17251
imp 17252 89
+ 17249 1
= 17254 5
imp 17255 89
all 17256
imp 17257 89
imp 17258 17217
imp 17253 17259
spec 17234 16646 17236
spec 17260 240 17261
+ 11339 228
+ 17263 1
= 17264 17239
imp 17265 89
all 17266
imp 17267 89
= 17185 17263
imp 17269 89
all 17270
imp 17271 89
+ 16280 231
= 17202 17273
imp 17274 89
all 17275
imp 17276 89
+ 17273 1
= 17278 5
imp 17279 89
all 17280
imp 17281 89
imp 17282 17217
imp 17277 17283
+ 236 251
spec 17234 17285 17236
spec 17284 16646 17286
= 17235 17285
= 17184 1
imp 17289 17217
spec 115 17235 1603
spec 17290 17285 17291
= 1 17263
addS 236 117
law 17294
refl 17285
law 17296
subst 17293 17285 17235 17295 17297
mp 17288 17292 17298
mp 17272 17287 17299
+ 11339 1
= 17301 11339
imp 17302 89
all 17303
imp 17304 89
+ 16280 1
= 17306 16280
imp 17307 89
all 17308
imp 17309 89
= 938 5
imp 17311 89
all 17312
imp 17313 89
+ 16280 5
= 17278 17315
imp 17316 89
all 17317
imp 17318 89
imp 17314 17319
imp 17310 17320
+ 17220 1
= 17322 17220
imp 17323 89
all 17324
imp 17325 89
+ 17220 17
+ 17327 1
+ 17220 5
= 17328 17329
imp 17330 89
all 17331
imp 17332 89
imp 113 17333
imp 17326 17334
all 17335
+ 5838 1
= 17337 117
imp 17338 89
all 17339
imp 17340 89
+ 5838 17
+ 17342 1
= 17343 140
imp 17344 89
all 17345
imp 17346 89
imp 113 17347
imp 17341 17348
all 17349
all 17350
spec 149 236 1603
spec 17351 236 17352
spec 17336 251 17353
spec 17321 228 17354
spec 97 236 1603
mp 17305 17355 17356
mp 235 17357 1603
mp 17268 17300 17358
mp 17248 17262 17359
+ 526 1
= 17361 17012
imp 17362 89
all 17363
imp 17364 89
= 17240 526
imp 17366 89
all 17367
imp 17368 89
= 17254 17203
imp 17370 89
all 17371
imp 17372 89
+ 17203 1
= 17374 5
imp 17375 89
all 17376
imp 17377 89
imp 17378 17258
imp 17373 17379
+ 17220 939
+ 17381 1
= 17382 17
imp 17383 89
all 17384
imp 17385 89
= 17382 5
imp 17387 89
all 17388
imp 17389 89
imp 113 17390
imp 17386 17391
all 17392
spec 130 16646 1603
spec 17393 239 17394
spec 17380 240 17395
* 231 173
+ 17397 1
= 17398 526
imp 17399 89
all 17400
imp 17401 89
= 17240 17397
imp 17403 89
all 17404
imp 17405 89
* 449 251
= 17254 17407
imp 17408 89
all 17409
imp 17410 89
+ 17407 1
= 17412 5
imp 17413 89
all 17414
imp 17415 89
imp 17416 17258
imp 17411 17417
spec 17393 16642 17394
spec 17418 239 17419
= 16646 16642
= 17239 1
imp 17422 17258
spec 115 16646 1603
spec 17423 16642 17424
= 1 17397
mulS 228 5
law 17427
refl 16642
law 17429
subst 17426 16642 16646 17428 17430
mp 17421 17425 17431
mp 17406 17420 17432
= 17412 1937
imp 17434 89
all 17435
imp 17436 89
imp 5417 17437
imp 16279 17438
= 1722 939
imp 17440 89
all 17441
imp 17442 89
* 939 17
+ 17444 1
= 17445 940
imp 17446 89
all 17447
imp 17448 89
imp 113 17449
imp 17443 17450
all 17451
= 1834 117
imp 17453 89
all 17454
imp 17455 89
* 1833 17
+ 17457 1
= 17458 153
imp 17459 89
all 17460
imp 17461 89
imp 113 17462
imp 17456 17463
all 17464
all 17465
spec 162 228 1603
spec 17466 228 17467
spec 17452 6 17468
spec 17439 1 17469
mp 16275 17470 16313
mp 191 17471 1603
mp 17402 17433 17472
mp 17369 17396 17473
= 240 240
spec 17363 17 1603
mp 17475 17476 17126
intro 17477
mp 17365 17474 17478
mp 17244 17360 17479
mp 17199 17238 17480
= 240 237
= 17012 1
imp 17483 17213
spec 115 240 1603
spec 17484 237 17485
= 1 16994
refl 237
law 17488
subst 17487 237 230 1603 17489
subst 17483 230 237 17490 1603
mp 17482 17486 17491
mp 17195 17481 17492
mp 17189 17190 17493
intro 17494
imp 209 89
spec 226 1 1603
spec 225 5 17497
mp 17496 17498 1603
mp 191 17495 17499
intro 17500
dne 17501
intro 17502
intro 17503
intro 17504
gen 17505
gen 17506
gen 17507
gen 17508
gen 17509
gen 17510
mp 250 17183 17511
intro 17512
imp 3161 89
spec 214 5 9975
mp 209 17515 15723
subst 3161 1 5 1603 3181
mp 109 15840 17517
mp 113 1603 17518
intro 17519
mp 17514 17516 17520
intro 17521
gen 17522
gen 17523
mp 227 17513 17524
intro 17525
spec 6812 1 6813
spec 9738 5 17527
spec 5659 1 5660
mp 113 17529 1603
mp 192 17530 1603
mp 191 17528 17531
mp 209 17532 1603
mp 6794 6795 17533
intro 17534
dne 17535
intro 17536
intro 17537
gen 17538
gen 17539
mp 220 17526 17540
intro 17541
mp 197 12249 1603
= 229 117
imp 17544 89
all 17545
imp 17546 89
spec 17545 1 1603
+ 228 5
= 17549 1
= 1 138
refl 140
law 17552
subst 17551 140 17 1603 17553
subst 4817 17 140 17554 4825
= 17549 133
+ 51 3495
+ 117 198
+ 132 6
= 1 17559
= 17559 1
+ 132 8308
= 17562 1
+ 51 4303
= 17564 420
spec 8538 1 8539
refl 4282
law 17567
subst 17565 118 3495 17566 17568
+ 132 420
+ 51 133
= 17570 17571
spec 8550 51 8551
spec 17572 1 17573
subst 17563 4282 17557 17569 17574
= 17559 133
refl 17558
law 17577
subst 17576 198 420 10752 17578
subst 17561 4281 17557 17575 17579
subst 17560 17558 17557 17580 17578
+ 3451 1
+ 4279 5
= 17583 1
+ 4279 1
= 17585 17571
spec 10144 117 10145
spec 17586 1 17587
subst 17584 4282 17557 17569 17588
= 17549 13
refl 391
law 17591
subst 17590 251 3451 9137 17592
subst 17550 17582 17557 17589 17593
subst 17550 17557 17558 17581 17594
subst 17556 198 5 11488 17595
subst 17550 140 17 17555 17596
mp 9733 17548 17597
intro 17598
mp 17547 1603 17599
intro 17600
gen 17601
mp 201 17543 17602
intro 17603
dne 17604
mp 9736 1603 17605
intro 17606
= 117 118
subst 17608 0 1 12256 4021
subst 13288 25 5 1603 17609
mp 37 1603 17610
intro 17611
dne 17612
mp 9736 1603 17613
intro 17614
mp 197 17607 17615
intro 17616
dne 17617
mp 9736 1603 17618
intro 17619
gen 17620
mp 112 1603 17621
intro 17622
dne 17623
intro 17624
intro 17625
gen 17626
gen 17627
mp 216 17542 17628
intro 17629
imp 191 89
= 8 173
imp 17632 89
all 17633
imp 17634 89
imp 17631 17635
all 17636
imp 211 17637
all 17638
imp 102 89
imp 17640 620
all 17641
ind 211
mp 102 1603 9744
intro 17644
dne 17645
intro 17646
gen 17647
mp 17642 17643 17648
= 25 251
imp 17650 89
all 17651
imp 17652 89
spec 180 1 1603
spec 179 17 17654
spec 14818 1 1603
= 229 6
imp 17657 89
all 17658
imp 17659 89
imp 1307 17660
spec 180 17 1603
spec 17661 1 17662
mp 126 17663 1603
subst 6809 198 5 11488 17664
mp 9736 1603 17665
intro 17666
mp 1099 17656 17667
mp 1091 17655 17668
subst 12338 198 5 11488 17669
mp 17653 1603 17670
intro 17671
gen 17672
mp 201 17543 17673
intro 17674
dne 17675
mp 17635 1603 17676
intro 17677
spec 102 6 1603
subst 12267 0 1 12256 17679
mp 17635 1603 17680
intro 17681
mp 197 17678 17682
intro 17683
dne 17684
intro 17685
gen 17686
intro 17687
gen 17688
mp 17639 17649 17689
mp 212 17630 17690
intro 17691
= 198 0
imp 17693 89
= 6 198
imp 17695 89
all 17696
imp 17697 89
imp 17694 17698
imp 203 17699
all 17700
= 0 0
imp 17702 89
= 0 198
imp 17704 89
all 17705
imp 17706 89
imp 17703 17707
ind 203
refl 0
law 17710
mp 17702 1603 17711
intro 17712
dne 17713
intro 17714
mp 17708 17709 17715
= 198 198
spec 17696 1 1603
refl 198
law 17719
mp 17717 17718 17720
intro 17721
intro 17722
intro 17723
gen 17724
mp 17701 17716 17725
mp 204 17692 17726
intro 17727
mp 191 17528 1603
spec 115 1 1603
spec 114 5 17730
subst 3410 5 1 1603 3412
mp 3161 17731 17732
mp 209 17729 17733
mp 6794 6795 17734
intro 17735
intro 17736
gen 17737
gen 17738
mp 195 17728 17739
intro 17740
nz 1
law 17742
+ 5 198
= 17744 10708
+ 1 6
= 17746 10738
= 6 0
imp 17747 17748
+ 1 173
= 17750 13
= 173 5
imp 17751 17752
all 17753
spec 46 198 1603
spec 17754 0 17755
spec 17749 5 17756
+ 17 6
= 17758 1
subst 10688 5 10708 14993 1603
+ 17 8308
= 17761 1
+ 17 420
= 17763 10697
spec 8392 51 8393
spec 17764 1 17765
subst 17762 9593 10685 10695 17766
= 17758 25
refl 17744
law 17769
subst 17768 198 420 10752 17770
subst 17759 9592 10685 17767 17771
subst 17759 10685 7 10727 17772
subst 17759 7 10708 17760 17773
mp 17745 17757 17774
mp 17693 17743 17775
mp 89 1603 17776
intro 17777
gen 17778
mp 184 1603 17779
intro 17780
dne 17781
intro 17782
gen 17783
mp 187 17741 17784
intro 17785
spec 12626 1 1603
+ 251 5
= 17788 198
subst 14875 25 5 1603 14884
subst 3410 5 25 17790 3412
= 17788 1
+ 51 42
s 25
s 140
= 1 17795
= 17795 1
+ 42 51
+ 14429 51
= 17799 1
+ 1 3449
spec 9594 17 9596
+ 1 3494
+ 5 3499
= 17804 8
refl 17803
law 17806
subst 17805 3494 3449 3498 17807
+ 14429 1
= 17809 8390
spec 22 17 8092
spec 17810 51 17811
subst 17800 17803 17801 17808 17812
subst 17800 17801 17793 17802 17813
s 42
= 1 17799
+ 42 0
s 17817
+ 14429 0
s 17819
= 17820 198
add0 42
law 17822
refl 17818
law 17824
subst 17821 17817 42 17823 17825
addS 42 0
law 17827
subst 17800 17818 17815 17826 17828
refl 17798
law 17830
subst 17816 17798 17815 17829 17831
= 17795 198
refl 17794
law 17834
subst 17833 25 42 14463 17835
subst 17797 17815 17798 17832 17836
subst 17797 17798 17793 17814 17837
subst 17796 17794 17793 17838 17835
+ 3451 5
= 17840 1
+ 51 140
= 17842 420
refl 10697
law 17844
subst 17843 25 42 14463 17845
= 17582 4282
spec 10144 17 10145
spec 17847 1 17848
subst 17841 10697 17793 17846 17849
= 17788 13
refl 174
law 17852
subst 17851 173 3449 3518 17853
subst 17792 10696 17793 17850 17854
subst 17792 17793 17794 17839 17855
subst 17789 25 5 17791 17856
mp 175 17787 17857
intro 17858
mp 12628 1603 17859
intro 17860
gen 17861
mp 112 1603 17862
intro 17863
dne 17864
intro 17865
gen 17866
gen 17867
mp 181 17786 17868
intro 17869
spec 135 1 1603
+ 118 5
= 17872 18
= 4304 118
= 4303 117
imp 17874 17875
= 6242 8
= 6241 5
imp 17877 17878
all 17879
spec 40 118 1603
spec 17880 17 17881
spec 17876 5 17882
+ 4303 17
= 17884 1
+ 1 14429
+ 138 5
= 1 17887
= 17887 1
+ 662 5
= 17890 1
+ 5 3495
spec 32 117 8408
+ 17 4303
= 17894 25
refl 8390
law 17896
subst 17895 118 3495 17566 17897
+ 662 1
+ 17 133
= 17899 17900
spec 8049 117 8050
spec 17901 1 17902
subst 17891 8390 17892 17898 17903
subst 17891 17892 17886 17893 17904
= 17887 13
refl 164
law 17907
subst 17906 140 14429 14744 17908
subst 17889 17809 17886 17905 17909
subst 17888 164 17886 17910 17908
+ 3495 5
+ 5 132
+ 17913 17
= 17914 1
+ 1 140
+ 5 138
= 17917 8
refl 17916
law 17919
subst 17918 140 14429 14744 17920
+ 17913 1
= 17922 4285
spec 22 117 8092
spec 17923 5 17924
subst 17915 17916 17886 17921 17925
= 17884 42
refl 17872
law 17928
subst 17927 118 3495 17566 17929
subst 17885 17912 17886 17926 17930
subst 17885 17886 164 17911 17931
subst 17885 164 18 1603 17932
mp 17873 17883 17933
mp 119 17871 17934
intro 17935
mp 137 1603 17936
intro 17937
gen 17938
mp 167 1603 17939
intro 17940
dne 17941
intro 17942
gen 17943
gen 17944
gen 17945
mp 172 17870 17946
intro 17947
+ 840 1
= 17949 151
imp 17950 89
all 17951
imp 17952 89
+ 1563 1
= 17954 840
imp 17955 89
all 17956
imp 17957 89
+ 8759 691
+ 840 17959
= 17960 151
spec 17956 17959 1603
+ 804 64
+ 1563 17963
= 17964 553
= 1 7936
refl 1223
law 17967
subst 17966 1223 132 1603 17968
subst 7456 132 1223 17969 7458
* 7936 5
+ 804 17971
+ 1563 17972
* 7936 1
= 17973 17974
= 1 4303
refl 118
law 17977
subst 17976 118 17 1603 17978
subst 4817 17 118 17979 4825
= 17973 1
+ 8759 1442
+ 3323 17982
+ 64 17983
* 1223 118
* 7936 4303
= 1 17986
= 17986 1
+ 5 230
* 17989 3495
+ 17 367
* 17991 17913
= 17992 1
+ 64 8759
+ 3323 1442
+ 17994 17995
+ 8782 804
+ 368 5061
+ 17997 17998
= 17999 1
+ 8759 17995
+ 64 18001
+ 804 17998
+ 8782 18003
= 18004 8800
+ 804 8019
+ 368 10129
= 18006 18007
spec 11160 3323 11161
spec 18008 1442 18009
refl 18002
law 18011
subst 18005 18001 17983 18010 18012
+ 17997 1
+ 8782 10129
= 18014 18015
spec 8910 8759 8911
spec 18016 17995 18017
subst 18000 18002 17984 18013 18018
* 5 3495
* 230 3495
+ 18020 18021
* 17 17913
* 367 17913
+ 18023 18024
= 18025 1
+ 17994 18021
+ 17997 18024
= 18028 18014
= 18024 1
+ 666 840
+ 820 1563
= 18032 1
+ 3323 840
+ 368 1563
= 18035 8019
spec 8620 117 8621
refl 18034
law 18038
subst 18036 840 1442 18037 18039
+ 1 1563
= 18032 18041
refl 18031
law 18043
subst 18042 666 3323 8622 18044
subst 18033 18034 17995 18040 18045
spec 15773 1 15774
spec 3485 117 18047
subst 18030 18031 17995 18046 18048
refl 18027
law 18050
subst 18029 18021 17995 18049 18051
+ 1 18024
= 18025 18053
= 18023 1
+ 59 8759
+ 69 804
= 18057 10997
refl 18056
law 18059
subst 18058 59 64 10189 18060
spec 8161 1 8162
spec 72 117 18062
subst 18055 18056 17994 18061 18063
refl 18022
law 18065
subst 18054 18020 17994 18064 18066
subst 18026 18027 17996 18052 18067
* 17991 1
+ 70 822
= 18069 18070
* 140 1
+ 623 59
= 18072 18073
all 18074
spec 80 5 1603
spec 18075 230 18076
spec 18071 3495 18077
subst 17993 18022 17996 18068 18078
subst 17993 17996 17984 18019 18079
* 17989 118
* 17991 4303
= 18082 18069
refl 18081
law 18084
subst 18083 118 3495 17566 18085
* 1 4303
= 17986 18087
spec 8253 5 8254
refl 17985
law 18090
subst 18088 1223 17989 18089 18091
subst 17988 18081 17990 18086 18092
subst 17988 17990 17984 18080 18093
subst 17987 17985 17984 18094 18091
+ 3323 8759
+ 64 18096
+ 1442 18097
+ 368 804
+ 8782 18099
+ 5061 18100
= 18101 1
+ 1442 18096
+ 64 18103
+ 5061 18099
+ 8782 18105
= 18106 8800
= 18105 1
+ 1442 8759
+ 3323 18109
+ 5061 804
+ 368 18111
= 18112 8019
+ 5061 1
+ 1 5061
= 18114 18115
spec 15 1442 1603
spec 18116 8759 18117
refl 18110
law 18119
subst 18113 18109 17982 18118 18120
+ 5061 8019
+ 368 18114
= 18122 18123
+ 5088 8
+ 5088 1
+ 5 18126
= 18125 18127
all 18128
spec 34 1442 1603
spec 18129 3323 18130
spec 18124 8759 18131
subst 18108 18110 17983 18121 18132
refl 18104
law 18134
subst 18107 18103 17983 18133 18135
+ 5061 8800
+ 8782 18114
= 18137 18138
spec 18129 64 18130
spec 18139 18096 18140
subst 18102 18104 17984 18136 18141
* 1223 1
+ 8759 18143
+ 1442 18144
+ 5061 17972
= 18146 18114
= 17972 1
+ 64 3323
+ 8759 18149
+ 8782 368
+ 804 18151
= 18152 1
+ 8759 3323
+ 64 18154
+ 804 368
+ 8782 18156
= 18157 8800
spec 10998 3323 10999
refl 18155
law 18160
subst 18158 18154 18096 18159 18161
+ 804 8800
= 18163 18015
spec 11160 64 11161
spec 18164 3323 18165
subst 18153 18155 18097 18162 18166
= 17972 10129
= 17971 1
* 17989 1
* 17991 5
= 18171 1
+ 59 666
+ 69 820
= 18174 1
+ 64 666
+ 8782 820
= 18177 8800
refl 18176
law 18179
subst 18178 666 3323 8622 18180
= 18174 8626
refl 18173
law 18183
subst 18182 59 64 10189 18184
subst 18175 18176 18149 18181 18185
spec 18071 1 18077
subst 18172 18173 18149 18186 18187
= 17971 64
refl 18143
law 18190
subst 18189 1223 17989 18089 18191
subst 18169 18170 18149 18188 18192
refl 18144
law 18194
subst 18168 18143 18149 18193 18195
subst 18148 18150 18097 18167 18196
refl 18145
law 18198
subst 18147 18144 18097 18197 18199
+ 1 17972
= 17973 18201
+ 840 18144
refl 18203
law 18204
subst 18202 840 1442 18037 18205
subst 17981 18145 18098 18200 18206
subst 17981 18098 17984 18142 18207
subst 17981 17984 17985 18095 18208
subst 17975 118 17 17980 18209
subst 17965 1223 132 17970 18210
mp 17961 17962 18211
intro 18212
mp 17958 1603 18213
intro 18214
gen 18215
mp 121 1603 18216
intro 18217
dne 18218
mp 17953 1603 18219
intro 18220
gen 18221
mp 136 1603 18222
intro 18223
dne 18224
intro 18225
intro 18226
gen 18227
gen 18228
gen 18229
gen 18230
mp 163 17948 18231
intro 18232
+ 901 1
= 18234 138
imp 18235 89
all 18236
imp 18237 89
+ 1519 1
= 18239 901
imp 18240 89
all 18241
imp 18242 89
+ 901 8
= 18244 138
spec 18241 8 1603
+ 1519 18
= 18247 3495
+ 7936 1
= 18247 18249
= 18247 1
+ 5 4276
+ 1 18252
+ 1223 118
+ 7936 4303
= 1 18255
= 18255 1
+ 17989 3495
+ 17991 17913
= 18259 1
+ 1 4276
+ 5 18261
spec 32 4276 8408
+ 230 3495
+ 5 18264
+ 367 17913
+ 17 18266
= 18267 25
= 18266 1
+ 1 901
+ 5 1519
= 18271 8
spec 8253 117 8254
refl 18270
law 18274
subst 18272 901 4276 18273 18275
+ 454 8
+ 5 904
= 18277 18278
all 18279
spec 34 230 1603
spec 18280 1 18281
spec 4263 117 18282
subst 18269 18270 18261 18276 18283
refl 18265
law 18285
subst 18268 18264 18261 18284 18286
+ 17991 1
+ 17 896
= 18288 18289
spec 8049 230 8050
spec 18290 3495 18291
subst 18260 18265 18262 18287 18292
subst 18260 18262 18253 18263 18293
+ 17989 118
+ 17991 4303
= 18296 18288
refl 18295
law 18298
subst 18297 118 3495 17566 18299
+ 1 4303
= 18255 18301
refl 18254
law 18303
subst 18302 1223 17989 18089 18304
subst 18257 18295 18258 18300 18305
subst 18257 18258 18253 18294 18306
subst 18256 18254 18253 18307 18304
+ 4276 13
+ 15139 8102
= 18310 1
+ 1 17989
+ 117 18312
+ 5 17991
+ 132 18314
= 18315 1
+ 117 17989
+ 1 18317
+ 132 17991
+ 5 18319
= 18320 8
+ 132 25
= 18322 17900
spec 8550 5 8551
spec 18323 230 18324
refl 18318
law 18326
subst 18321 18317 18252 18325 18327
spec 4286 17989 8558
subst 18316 18318 18253 18328 18329
+ 230 13
+ 117 18331
+ 367 8102
+ 132 18333
= 18334 133
= 18333 1
+ 1 1223
+ 5 7936
= 18338 8
refl 18337
law 18340
subst 18339 1223 17989 18089 18341
spec 4263 5 18282
subst 18336 18337 18312 18342 18343
refl 18332
law 18345
subst 18335 18331 18312 18344 18346
+ 15139 1
+ 132 896
= 18348 18349
= 15505 8547
all 18351
spec 23 117 1603
spec 18352 230 18353
spec 18350 13 18354
subst 18311 18332 18313 18347 18355
subst 18311 18313 18253 18330 18356
+ 4276 8
+ 15139 18
= 18359 18348
refl 18358
law 18361
subst 18360 8 13 8350 18362
+ 1 18
= 18247 18364
refl 18244
law 18366
subst 18365 901 4276 18273 18367
subst 18251 18358 18309 18363 18368
subst 18251 18309 18253 18357 18369
subst 18251 18253 18254 18308 18370
subst 18250 118 17 17980 18371
subst 18248 1223 132 17970 18372
mp 18245 18246 18373
intro 18374
mp 18243 1603 18375
intro 18376
gen 18377
mp 121 1603 18378
intro 18379
dne 18380
mp 18238 1603 18381
intro 18382
gen 18383
mp 136 1603 18384
intro 18385
dne 18386
intro 18387
intro 18388
gen 18389
gen 18390
gen 18391
gen 18392
mp 150 18233 18393
intro 18394
= 4284 17
spec 12538 8 1603
+ 230 18
= 18398 1
= 18398 13
= 1 6241
subst 18401 4303 117 1603 6382
subst 9931 117 4303 18402 13474
+ 1 17913
+ 6241 5
= 1 18405
= 18405 1
+ 6558 5
= 18408 1
+ 5 8096
spec 32 132 8408
+ 17 1223
= 18412 25
spec 3456 1 3457
refl 4285
law 18415
subst 18413 133 8096 18414 18416
+ 6558 1
+ 17 1779
= 18418 18419
spec 8049 132 8050
spec 18420 1 18421
subst 18409 4285 18410 18417 18422
subst 18409 18410 18404 18411 18423
= 18405 13
spec 3456 5 3457
refl 4304
law 18427
subst 18425 4303 17913 18426 18428
subst 18407 17922 18404 18424 18429
subst 18406 4304 18404 18430 18428
+ 132 13
+ 230 8102
= 18433 1
+ 5 6241
= 18435 8
refl 18301
law 18437
subst 18436 4303 17913 18426 18438
spec 4264 1 4265
spec 8549 5 18440
subst 18434 18301 18404 18439 18441
= 18398 1779
refl 4284
law 18444
subst 18443 8 13 8350 18445
subst 18399 18432 18404 18442 18446
subst 18399 18404 4304 18431 18447
subst 18400 4303 117 18403 18448
subst 18399 118 17 17980 18449
mp 18396 18397 18450
intro 18451
mp 12540 1603 18452
intro 18453
gen 18454
mp 121 1603 18455
intro 18456
dne 18457
mp 7604 1603 18458
intro 18459
gen 18460
mp 121 1603 18461
intro 18462
dne 18463
intro 18464
intro 18465
gen 18466
gen 18467
gen 18468
mp 131 18395 18469
intro 18470
= 10708 1
spec 111 0 1603
= 3502 1
subst 18474 5 1 1603 10712
mp 18472 18473 18475
intro 18476
intro 18477
gen 18478
gen 18479
mp 116 18471 18480
intro 18481
= 10733 198
spec 105 51 1603
= 1 6
subst 18485 198 420 10752 17720
subst 10737 420 198 18486 10735
mp 18483 18484 18487
intro 18488
gen 18489
mp 108 18482 18490
intro 18491
spec 100 1 1603
spec 3 1 1603
mp 3 18493 18494
intro 18495
gen 18496
mp 103 18492 18497
intro 18498
= 10738 1
spec 95 0 1603
mp 18500 18501 10742
intro 18502
gen 18503
mp 98 18499 18504
intro 18505
= 13282 0
spec 90 0 1603
mp 18507 18508 13314
intro 18509
gen 18510
mp 93 18506 18511
intro 18512
* 69 198
* 5 198
* 17 18515
= 18514 18516
imp 84 18517
all 18518
* 59 0
* 5 13282
= 18520 18521
ind 84
* 69 0
= 18524 1
= 3210 70
= 1 13274
refl 13282
law 18528
subst 18527 13282 0 13314 18529
refl 13274
law 18531
subst 18526 0 13282 18530 18532
= 1 3210
mul0 5
law 18535
subst 18534 13274 0 18536 18532
subst 12250 13274 18521 18533 18537
mul0 59
law 18539
subst 18525 0 18521 18538 18540
mp 18522 18523 18541
* 790 6
= 18543 1
+ 82 69
* 790 5
+ 18546 790
= 18547 1
+ 83 69
+ 11410 790
= 18550 1
+ 59 5
* 17 18552
+ 69 17
* 117 18554
= 18555 623
* 17 6
= 1 18557
mulS 5 1
law 18559
refl 18515
law 18561
subst 18558 18515 18552 18560 18562
refl 18553
law 18564
subst 18556 18552 18515 18563 18565
= 1 18555
+ 69 1
* 117 18568
+ 11410 623
= 18569 18570
spec 8976 59 8977
spec 18571 5 18572
subst 18567 18553 18549 18573 18565
subst 18551 18553 18516 18566 18574
= 18547 10494
refl 18545
law 18577
subst 18576 82 83 1603 18578
subst 18548 18549 18516 18575 18579
mulS 69 1
law 18581
subst 18544 18545 18516 18580 18582
intro 18583
gen 18584
mp 18519 18542 18585
gen 18586
gen 18587
mp 87 18513 18588
intro 18589
* 721 5
= 18591 1
* 1 18
* 5 721
= 18594 1
+ 4984 64
+ 8759 8782
= 18597 1
+ 70 64
+ 153 8782
+ 153 1
= 18600 18601
spec 66 1 1603
spec 65 5 18603
refl 18599
law 18605
subst 18602 64 59 18604 18606
+ 1 8782
= 18597 18608
spec 65 17 18603
refl 18596
law 18611
subst 18609 4984 70 18610 18612
subst 18598 18599 77 18607 18613
* 5 118
+ 8759 59
= 18615 18616
spec 73 17 8197
spec 18617 5 18618
subst 18595 18596 77 18614 18619
* 721 1
* 1 721
= 18621 18622
spec 66 18 1603
spec 18623 1 18624
subst 18592 18593 77 18620 18625
gen 18626
gen 18627
gen 18628
mp 81 18590 18629
intro 18630
* 17 17744
* 17 198
+ 69 18633
= 18632 18634
imp 72 18635
all 18636
* 5 10738
+ 59 13274
= 18638 18639
ind 72
* 17 10708
= 18642 1
= 69 1
+ 59 0
+ 69 0
= 18646 18568
refl 18645
law 18648
subst 18647 0 13274 18537 18649
= 1 18646
add0 59
law 18652
subst 18651 18645 59 18653 18649
subst 18644 18645 18639 18650 18654
= 18642 70
refl 18638
law 18657
subst 18656 10738 1 10742 18658
subst 18643 59 18639 18655 18659
mp 18640 18641 18660
* 117 17758
= 18662 1
* 17 9
s 18
* 117 18665
= 18666 1
+ 68 17
* 117 18
+ 18669 117
= 18670 1
+ 71 17
+ 790 153
+ 18673 117
= 18674 1
+ 70 17
+ 69 18676
+ 153 117
+ 790 18678
+ 790 1
= 18679 18680
* 117 6
= 1 18682
mulS 17 1
law 18684
refl 18633
law 18686
subst 18683 18633 18676 18685 18687
refl 18677
law 18689
subst 18681 18676 18633 18688 18690
+ 18673 1
+ 790 18601
= 18692 18693
+ 3596 5
+ 18695 1
+ 3596 8
= 18696 18697
all 18698
spec 23 69 1603
spec 18699 70 18700
spec 18694 17 18701
subst 18675 18677 18634 18691 18702
= 18670 3495
refl 18668
law 18705
subst 18704 68 71 1603 18706
subst 18671 18672 18634 18703 18707
mulS 17 8
law 18709
subst 18667 18668 18634 18708 18710
= 18662 623
addS 5 1
law 18713
refl 18632
law 18715
subst 18712 17744 9 18714 18716
subst 18663 18664 18634 18711 18717
intro 18718
gen 18719
mp 18637 18661 18720
gen 18721
gen 18722
mp 75 18631 18723
intro 18724
= 18515 16389
imp 65 18726
all 18727
= 13282 48
ind 65
= 13274 1
* 0 5
= 1 18732
spec 49 1 1603
refl 48
law 18735
subst 18733 48 0 18734 18736
subst 18731 0 48 18737 13314
mp 18729 18730 18738
= 18557 1
= 18554 1
+ 64 5
* 6 17
= 1 18743
spec 62 1 1603
spec 61 5 18745
refl 16389
law 18747
subst 18744 16389 18742 18746 18748
= 18554 42
refl 18552
law 18751
subst 18750 59 64 1603 18752
subst 18741 18742 16389 18749 18753
subst 18740 18552 16389 18754 18560
intro 18755
gen 18756
mp 18728 18739 18757
gen 18758
mp 67 18725 18759
intro 18760
* 6 198
+ 18515 198
= 18762 18763
imp 61 18764
all 18765
+ 13282 0
= 16530 18767
ind 61
= 16534 1
+ 13274 0
= 1 18771
add0 13282
law 18773
refl 18767
law 18775
subst 18772 18767 13282 18774 18776
subst 12250 13282 18767 18777 18530
subst 18770 0 18767 18778 16538
mp 18768 18769 18779
* 173 6
= 18781 1
+ 10962 173
= 18783 1
+ 60 6
+ 69 5
+ 18786 173
= 18787 1
+ 60 5
s 18789
+ 18786 17
s 18791
= 18792 1
+ 18552 1
s 18794
+ 18554 5
s 18796
= 18797 1
+ 18552 198
+ 18554 6
= 18800 17746
refl 18799
law 18802
subst 18801 18552 18515 18563 18803
= 1 18800
addS 18552 1
law 18806
subst 18805 18799 18795 18807 18803
subst 18798 18799 18763 18804 18808
= 18792 198
+ 18786 1
+ 18568 5
= 18811 18812
+ 1206 1
+ 18680 5
= 18814 18815
all 18816
spec 29 59 1603
spec 18817 1 18818
spec 18813 5 18819
refl 18790
law 18821
subst 18810 18789 18794 18820 18822
subst 18793 18795 18763 18809 18823
addS 60 5
law 18825
subst 18788 18790 18763 18824 18826
= 18783 17750
subst 18828 58 60 1603 16658
subst 18784 18785 18763 18827 18829
mulS 6 1
law 18831
subst 18782 16656 18763 18830 18832
intro 18833
gen 18834
mp 18766 18780 18835
gen 18836
mp 63 18761 18837
intro 18838
* 51 198
= 18840 198
imp 56 18841
all 18842
* 51 0
= 18844 0
ind 56
mul0 51
law 18847
mp 18845 18846 18848
* 51 6
= 18850 1
+ 55 51
+ 348 51
= 18853 1
+ 55 0
s 18855
+ 348 0
s 18857
= 18858 1
s 55
= 349 198
refl 18860
law 18862
subst 18861 55 1 1603 18863
= 18858 198
add0 55
law 18866
refl 18856
law 18868
subst 18865 18855 55 18867 18869
subst 18859 18860 198 18864 18870
addS 55 0
law 18872
subst 18854 18856 198 18871 18873
mulS 51 1
law 18875
subst 18851 18852 198 18874 18876
intro 18877
gen 18878
mp 18843 18849 18879
mp 57 18839 18880
intro 18881
= 8144 1
+ 13282 1
+ 13274 5
= 18885 1
= 18885 13
refl 18884
law 18888
subst 18887 13282 0 13314 18889
subst 18886 2 1 18494 18890
mulS 1 0
law 18892
subst 18883 18884 1 18891 18893
gen 18894
mp 54 18882 18895
intro 18896
* 0 198
= 18898 0
imp 49 18899
all 18900
* 0 0
= 18902 0
ind 49
mul0 0
law 18905
mp 18903 18904 18906
* 0 6
= 18908 1
+ 48 0
+ 18732 0
= 18911 1
add0 48
law 18913
subst 18912 48 0 1603 18914
mulS 0 1
law 18916
subst 18909 18910 0 18915 18917
intro 18918
gen 18919
mp 18901 18907 18920
mp 50 18897 18921
intro 18922
= 118 25
imp 18924 4813
= 133 8
= 132 5
imp 18926 18927
all 18928
spec 40 17 1603
spec 18929 5 18930
spec 18925 1 18931
= 140 1
= 14429 1
spec 14 5 10734
subst 18934 13 8 18935 1603
subst 18933 42 8 18936 14463
mp 36 18932 18937
intro 18938
gen 18939
gen 18940
gen 18941
mp 47 18923 18942
intro 18943
+ 17 198
= 18945 17744
imp 18946 37
imp 38 18947
all 18948
= 10708 10738
imp 18950 109
ind 38
subst 18474 10738 1 10742 1603
subst 4615 10708 1 18953 14993
intro 18954
mp 18951 18952 18955
= 17794 9
inj 25 8
law 18958
+ 117 6
= 18960 1
subst 18961 17744 9 18714 1603
= 1 18960
addS 17 1
law 18964
refl 18945
law 18966
subst 18963 18945 17794 18965 18967
subst 17797 18945 9 18962 18968
mp 18957 18959 18969
mp 36 1603 18970
intro 18971
intro 18972
gen 18973
mp 18949 18956 18974
gen 18975
gen 18976
mp 41 18944 18977
intro 18978
+ 117 18
= 18980 1
+ 721 5
= 18982 1
+ 8102 1
+ 665 1
= 18985 8827
spec 8049 17 8050
spec 18986 1 18987
= 18982 13
spec 3496 5 3497
refl 19
law 18991
subst 18989 18 8102 18990 18992
subst 18983 18984 31 18988 18993
= 1 18982
+ 721 1
= 18996 8826
spec 4306 5 4307
spec 18997 1 18998
subst 18995 19 20 18999 18992
subst 18981 19 31 18994 19000
gen 19001
gen 19002
gen 19003
mp 35 18979 19004
intro 19005
+ 17 13
+ 140 17
= 1 19008
spec 4306 1 4307
spec 8048 5 19010
refl 26
law 19012
subst 19009 26 19007 19011 19013
= 18980 118
refl 20
law 19016
subst 19015 8 13 8350 19017
subst 18981 19007 26 19014 19018
subst 18983 20 26 19019 18999
gen 19020
gen 19021
gen 19022
mp 30 19006 19023
intro 19024
+ 18 198
+ 17 17744
= 19026 19027
imp 21 19028
all 19029
+ 8 0
+ 5 10738
= 19031 19032
ind 21
+ 18 0
= 19035 1
= 18 25
= 1 10708
refl 10738
law 19039
subst 19038 10738 1 10742 19040
subst 19037 1 10738 19041 13309
add0 8
law 19043
subst 19036 8 19032 19042 19044
mp 19033 19034 19045
+ 721 6
= 19047 1
s 19
s 18982
= 19050 1
s 20
s 18980
= 19053 1
+ 17 9
+ 117 18665
= 19056 118
= 1 17758
subst 19058 17744 9 18714 17770
refl 19055
law 19060
subst 19057 9 17744 19059 19061
= 1 19056
addS 17 8
law 19064
subst 19063 19055 19052 19065 19061
subst 19054 19055 19027 19062 19066
= 19050 198
refl 19049
law 19069
subst 19068 19 20 1603 19070
subst 19051 19052 19027 19067 19071
addS 18 1
law 19073
subst 19048 19049 19027 19072 19074
intro 19075
gen 19076
mp 19030 19046 19077
gen 19078
gen 19079
mp 24 19025 19080
intro 19081
= 17744 10680
imp 14 19083
all 19084
= 10738 2
ind 14
= 1 15495
refl 2
law 19089
subst 19088 2 1 18494 19090
subst 18472 1 2 19091 10742
mp 19086 19087 19092
= 18665 1
s 13
= 1 10683
spec 11 1 1603
spec 10 5 19097
subst 19096 10680 19095 19098 10754
= 18665 198
refl 9
law 19101
subst 19100 8 13 1603 19102
subst 19094 19095 10680 19099 19103
subst 17759 9 10680 19104 18714
intro 19105
gen 19106
mp 19085 19093 19107
gen 19108
mp 16 19082 19109
intro 19110
+ 6 198
s 17744
= 19112 19113
imp 10 19114
all 19115
+ 198 0
= 19117 10739
ind 10
+ 6 0
= 19120 1
subst 17695 1 10738 19041 17720
add0 198
law 19123
subst 19121 198 10739 19122 19124
mp 19118 19119 19125
+ 173 6
= 19127 1
s 7
s 10686
= 19130 1
s 9
s 18665
= 19133 198
refl 19132
law 19135
subst 19134 9 17744 19059 19136
= 19130 198
refl 19129
law 19139
subst 19138 7 9 1603 19140
subst 19131 19132 19113 19137 19141
addS 6 1
law 19143
subst 19128 19129 19113 19142 19144
intro 19145
gen 19146
mp 19116 19126 19147
gen 19148
mp 12 19111 19149
intro 19150
+ 0 198
= 19152 198
imp 3 19153
all 19154
+ 0 0
= 19156 0
ind 3
add0 0
law 19159
mp 19157 19158 19160
+ 0 6
= 19162 1
s 2
s 15495
= 19165 198
refl 19164
law 19167
subst 19166 2 1 1603 19168
addS 0 1
law 19170
subst 19163 19164 198 19169 19171
intro 19172
gen 19173
mp 19155 19161 19174
mp 4 19151 19175"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 7
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 7 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 * n4) = n1) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, (((n5 + n10) = n4) → False)) → False) → ((n5 + n6) = n4)) → ((((∀ n10 : Nat, (((n4 + n10) = n5) → False)) → False) → (n6 = 0)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, (((n8 + n10) = n7) → False)) → False) → ((n8 + n9) = n7)) → ((((∀ n10 : Nat, (((n7 + n10) = n8) → False)) → False) → (n9 = 0)) → False)) → False) → ((∀ n10 : Nat, (((n6 * n10) = n9) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 * n4) = n1)) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n4)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n5) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n5)))))))) → ((((∃ n10 : Nat, ((n5 + n10) = n4)) → ((n5 + n6) = n4)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n5)) → (n6 = 0))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n2)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n2))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n7)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) → ((((∃ n10 : Nat, ((n8 + n10) = n7)) → ((n8 + n9) = n7)) ∧ ((∃ n10 : Nat, ((n7 + n10) = n8)) → (n9 = 0))) → (∃ n10 : Nat, ((n6 * n10) = n9))))))))))))))))))) :=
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
