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
  peanis_table% "v n6
v n0
+ 0 1
v n7
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
v n3
+ 9 10
= 11 0
imp 8 12
+ 3 1
= 14 0
imp 15 5
all 16
imp 17 5
z
= 10 19
imp 18 20
imp 21 5
imp 13 22
imp 23 5
s 19
s 25
+ 26 1
v n1
* 25 28
s 29
= 27 30
imp 31 5
all 32
imp 33 5
v n2
* 1 30
+ 36 25
= 35 37
imp 38 5
all 39
imp 40 5
imp 41 5
imp 34 42
imp 43 5
s 35
+ 45 1
v n9
= 46 47
imp 48 5
all 49
imp 50 5
s 28
+ 52 1
* 45 10
s 54
= 53 55
imp 56 5
all 57
imp 58 5
v n4
* 1 55
+ 61 28
= 60 62
imp 63 5
all 64
imp 65 5
imp 66 5
imp 59 67
imp 68 5
v n11
* 28 70
s 71
+ 72 1
s 45
* 74 10
s 75
= 73 76
imp 77 5
all 78
imp 79 5
* 1 76
+ 81 71
= 60 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 80 87
imp 88 5
imp 69 89
imp 51 90
all 91
all 92
s 9
+ 94 1
s 3
* 96 28
s 97
= 95 98
imp 99 5
all 100
imp 101 5
* 1 98
+ 103 9
= 35 104
imp 105 5
all 106
imp 107 5
imp 108 5
imp 102 109
imp 110 5
imp 111 5
imp 93 112
imp 113 5
imp 114 5
imp 44 115
imp 116 5
imp 117 5
all 118
imp 119 5
imp 120 5
all 121
imp 122 5
v n10
* 28 124
s 125
+ 126 1
= 127 76
imp 128 5
all 129
imp 130 5
+ 81 125
= 60 132
imp 133 5
all 134
imp 135 5
imp 136 5
imp 131 137
imp 138 5
imp 69 139
imp 51 140
all 141
all 142
s 60
+ 144 1
= 145 98
imp 146 5
all 147
imp 148 5
+ 103 60
= 35 150
imp 151 5
all 152
imp 153 5
imp 154 5
imp 149 155
imp 156 5
imp 157 5
imp 143 158
imp 159 5
imp 160 5
imp 44 161
imp 162 5
imp 163 5
all 164
imp 165 5
imp 166 5
all 167
imp 168 5
+ 35 1
= 170 10
imp 171 5
all 172
imp 173 5
+ 28 1
= 175 35
imp 174 176
+ 10 1
= 178 35
imp 179 5
all 180
imp 181 5
= 1 19
imp 182 183
imp 184 5
imp 177 185
imp 186 5
* 60 1
= 188 28
imp 189 5
all 190
imp 191 5
imp 187 192
imp 169 193
imp 123 194
imp 24 195
all 196
all 197
all 198
all 199
all 200
all 201
all 202"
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
= 56 0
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
+ 129 17
+ 135 1
+ 114 5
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
* 129 17
+ 148 1
* 114 5
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 1
= 161 18
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 17
+ 170 1
= 171 6
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 7 5
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 1 0
imp 185 86
s 1
= 5 187
imp 188 86
all 189
imp 190 86
imp 186 191
all 192
imp 110 86
= 8 17
imp 195 86
all 196
imp 197 86
imp 194 198
all 199
all 200
imp 106 86
= 171 5
imp 203 86
all 204
imp 205 86
imp 202 206
imp 110 207
all 208
all 209
imp 198 106
imp 110 211
all 212
all 213
= 7 17
imp 215 86
all 216
imp 217 86
imp 194 218
all 219
all 220
s 129
+ 222 1
v n5
s 224
= 223 225
imp 226 86
all 227
imp 228 86
* 222 5
+ 230 114
= 231 224
* 222 1
+ 233 17
= 234 224
imp 235 198
imp 232 236
imp 229 237
all 238
all 239
all 240
all 241
all 242
all 243
s 114
= 171 245
imp 246 86
all 247
imp 248 86
* 245 1
+ 250 17
= 251 129
imp 252 86
all 253
imp 254 86
imp 255 86
imp 249 256
imp 257 86
= 7 245
imp 259 86
all 260
imp 261 86
+ 250 5
= 263 129
imp 264 86
all 265
imp 266 86
imp 267 86
imp 262 268
imp 269 86
imp 270 106
imp 258 271
all 272
all 273
all 274
all 275
* 170 114
s 277
= 7 278
imp 279 86
all 280
imp 281 86
* 1 278
+ 283 5
= 129 284
imp 285 86
all 286
imp 287 86
imp 288 86
imp 282 289
imp 290 86
* 278 1
+ 292 5
= 293 129
imp 294 86
all 295
imp 296 86
imp 297 86
imp 282 298
imp 299 86
imp 291 300
all 301
all 302
all 303
all 304
* 245 129
s 306
= 171 307
imp 308 86
all 309
imp 310 86
* 1 307
+ 312 17
= 224 313
imp 314 86
all 315
imp 316 86
imp 317 86
imp 311 318
imp 319 86
= 7 307
imp 321 86
all 322
imp 323 86
+ 312 5
= 224 325
imp 326 86
all 327
imp 328 86
imp 329 86
imp 324 330
imp 331 86
imp 332 106
imp 320 333
all 334
all 335
all 336
all 337
all 338
s 51
+ 340 1
* 51 5
s 342
= 341 343
imp 344 86
all 345
imp 346 86
* 1 343
+ 348 51
= 17 349
imp 350 86
all 351
imp 352 86
imp 353 86
imp 347 354
imp 355 86
= 171 0
imp 357 86
all 358
imp 359 86
v n6
* 5 361
s 362
+ 363 1
s 170
* 365 114
s 366
= 364 367
imp 368 86
all 369
imp 370 86
* 1 367
+ 372 362
= 129 373
imp 374 86
all 375
imp 376 86
imp 377 86
imp 371 378
imp 379 86
imp 291 380
imp 360 381
all 382
all 383
+ 245 1
= 385 343
imp 386 86
all 387
imp 388 86
+ 348 114
= 17 390
imp 391 86
all 392
imp 393 86
imp 394 86
imp 389 395
imp 396 86
imp 397 86
imp 384 398
imp 399 86
imp 400 86
imp 356 401
imp 402 86
imp 403 86
all 404
imp 405 86
imp 406 86
all 407
imp 408 86
= 1 51
imp 409 410
all 411
all 412
+ 51 1
= 414 6
imp 415 86
all 416
imp 417 86
all 418
= 263 17
imp 420 86
all 421
imp 422 86
imp 423 86
imp 262 424
imp 425 86
imp 426 86
all 427
imp 428 86
all 429
all 430
imp 300 291
all 432
all 433
all 434
all 435
imp 291 86
all 437
imp 438 86
all 439
all 440
all 441
s 361
= 171 443
imp 444 86
all 445
imp 446 86
v n7
* 5 448
s 449
+ 450 1
= 451 367
imp 452 86
all 453
imp 454 86
+ 372 449
= 129 456
imp 457 86
all 458
imp 459 86
imp 460 86
imp 455 461
imp 462 86
imp 291 463
imp 447 464
all 465
all 466
s 222
* 468 5
s 469
= 385 470
imp 471 86
all 472
imp 473 86
* 1 470
+ 475 114
= 17 476
imp 477 86
all 478
imp 479 86
imp 480 86
imp 474 481
imp 482 86
imp 483 86
imp 467 484
imp 485 86
imp 486 86
imp 356 487
imp 488 86
imp 489 86
all 490
imp 491 86
imp 492 86
all 493
imp 494 86
= 171 448
imp 496 86
all 497
imp 498 86
v n8
* 5 500
s 501
+ 502 1
= 503 367
imp 504 86
all 505
imp 506 86
+ 372 501
= 129 508
imp 509 86
all 510
imp 511 86
imp 512 86
imp 507 513
imp 514 86
imp 291 515
imp 499 516
all 517
all 518
* 225 5
s 520
= 385 521
imp 522 86
all 523
imp 524 86
* 1 521
+ 526 114
= 17 527
imp 528 86
all 529
imp 530 86
imp 531 86
imp 525 532
imp 533 86
imp 534 86
imp 519 535
imp 536 86
imp 537 86
imp 356 538
imp 539 86
imp 540 86
all 541
imp 542 86
imp 543 86
all 544
imp 545 86
* 1 114
= 5 547
imp 548 86
imp 546 549
imp 550 86
imp 551 86
all 552
imp 553 86
imp 495 554
all 555
all 556
all 557
v n9
* 5 559
s 560
+ 561 1
= 562 367
imp 563 86
all 564
imp 565 86
+ 372 560
= 129 567
imp 568 86
all 569
imp 570 86
imp 571 86
imp 566 572
imp 573 86
imp 291 574
imp 499 575
all 576
all 577
= 223 521
imp 579 86
all 580
imp 581 86
+ 526 129
= 17 583
imp 584 86
all 585
imp 586 86
imp 587 86
imp 582 588
imp 589 86
imp 590 86
imp 578 591
imp 592 86
imp 593 86
imp 356 594
imp 595 86
imp 596 86
all 597
imp 598 86
imp 599 86
all 600
imp 601 86
imp 546 110
imp 602 603
all 604
all 605
all 606
imp 110 607
all 608
all 609
= 8 0
imp 611 86
all 612
imp 613 86
imp 614 185
all 615
* 114 1
= 617 17
imp 618 86
all 619
imp 620 86
= 617 18
imp 622 86
all 623
imp 624 86
= 617 5
imp 626 86
all 627
imp 628 86
imp 625 629
imp 621 630
all 631
all 632
all 633
imp 625 621
imp 629 635
all 636
all 637
all 638
+ 17 150
+ 0 617
= 640 641
imp 642 86
all 643
imp 644 86
imp 645 86
all 646
imp 647 86
= 67 5
imp 649 86
all 650
imp 651 86
imp 648 652
all 653
all 654
+ 17 129
* 224 5
+ 656 657
+ 17 114
* 224 1
+ 659 660
= 658 661
imp 662 86
all 663
imp 664 86
imp 665 86
all 666
imp 667 86
+ 129 657
+ 114 660
= 669 670
imp 671 86
all 672
imp 673 86
imp 674 86
all 675
imp 676 86
imp 668 677
all 678
all 679
all 680
all 681
* 129 5
+ 114 683
* 129 1
+ 17 685
= 684 686
imp 687 86
all 688
imp 689 86
imp 690 86
all 691
imp 692 86
+ 17 683
+ 114 685
= 694 695
imp 696 86
all 697
imp 698 86
imp 699 86
all 700
imp 701 86
imp 693 702
all 703
all 704
all 705
imp 677 668
all 707
all 708
all 709
all 710
imp 652 648
all 712
all 713
+ 114 17
+ 715 685
= 684 716
imp 717 86
all 718
imp 719 86
imp 720 86
all 721
imp 722 86
imp 723 629
imp 629 723
imp 725 86
imp 724 726
imp 727 86
all 728
all 729
all 730
imp 119 107
= 25 114
imp 733 86
all 734
imp 735 86
imp 736 185
imp 737 86
imp 732 738
imp 739 86
= 685 5
imp 741 86
all 742
imp 743 86
imp 740 744
all 745
imp 693 746
all 747
all 748
all 749
+ 17 617
= 640 751
imp 752 86
all 753
imp 754 86
imp 755 86
all 756
imp 757 86
all 758
all 759
+ 114 657
+ 17 660
= 761 762
imp 763 86
all 764
imp 765 86
imp 766 86
all 767
imp 768 86
= 669 762
imp 770 86
all 771
imp 772 86
imp 773 86
all 774
imp 775 86
imp 769 776
imp 677 777
all 778
all 779
all 780
all 781
+ 148 657
* 114 17
+ 784 660
= 783 785
imp 786 86
all 787
imp 788 86
imp 789 86
all 790
imp 791 86
imp 677 792
all 793
all 794
all 795
all 796
* 17 129
+ 798 657
* 17 114
+ 800 660
= 799 801
imp 802 86
all 803
imp 804 86
imp 805 86
all 806
imp 807 86
imp 677 808
all 809
all 810
all 811
all 812
* 361 5
+ 224 814
* 361 1
+ 129 816
= 815 817
imp 818 86
all 819
imp 820 86
imp 821 86
all 822
imp 823 86
+ 114 814
+ 17 816
= 825 826
imp 827 86
all 828
imp 829 86
imp 830 86
all 831
imp 832 86
* 224 114
+ 834 814
+ 148 816
= 835 836
imp 837 86
all 838
imp 839 86
imp 840 86
all 841
imp 842 86
imp 833 843
imp 824 844
all 845
all 846
all 847
all 848
all 849
* 448 5
+ 114 851
* 448 1
+ 17 853
= 852 854
imp 855 86
all 856
imp 857 86
imp 858 86
all 859
imp 860 86
imp 546 861
imp 602 862
all 863
all 864
all 865
imp 693 866
all 867
all 868
all 869
imp 736 195
imp 119 185
imp 872 86
imp 871 873
imp 874 86
+ 129 66
+ 114 67
= 876 877
imp 878 86
all 879
imp 880 86
imp 881 86
all 882
imp 883 86
imp 875 884
all 885
imp 198 886
all 887
all 888
+ 361 1
= 890 448
imp 891 86
all 892
imp 893 86
imp 894 86
hyp
= 660 5
imp 897 86
all 898
imp 899 86
= 1 5
mp 872 896 896
intro 902
intro 903
mp 874 896 904
intro 905
dne 906
= 171 559
imp 908 86
all 909
imp 910 86
v n10
* 5 912
s 913
+ 914 1
= 915 367
imp 916 86
all 917
imp 918 86
+ 372 913
= 129 920
imp 921 86
all 922
imp 923 86
imp 924 86
imp 919 925
imp 926 86
imp 291 927
imp 911 928
all 929
all 930
s 448
* 932 5
s 933
= 223 934
imp 935 86
all 936
imp 937 86
* 1 934
+ 939 129
= 17 940
imp 941 86
all 942
imp 943 86
imp 944 86
imp 938 945
imp 946 86
imp 947 86
imp 931 948
imp 949 86
imp 950 86
imp 356 951
imp 952 86
imp 953 86
all 954
imp 955 86
imp 956 86
all 957
imp 958 86
v n11
* 5 960
s 961
+ 962 1
= 963 367
imp 964 86
all 965
imp 966 86
+ 372 961
= 129 968
imp 969 86
all 970
imp 971 86
imp 972 86
imp 967 973
imp 974 86
imp 291 975
imp 911 976
all 977
all 978
+ 225 1
= 980 934
imp 981 86
all 982
imp 983 86
+ 939 224
= 17 985
imp 986 86
all 987
imp 988 86
imp 989 86
imp 984 990
imp 991 86
imp 992 86
imp 979 993
imp 994 86
imp 995 86
imp 356 996
imp 997 86
imp 998 86
all 999
imp 1000 86
imp 1001 86
all 1002
imp 1003 86
= 171 912
imp 1005 86
all 1006
imp 1007 86
v n12
* 5 1009
s 1010
+ 1011 1
= 1012 367
imp 1013 86
all 1014
imp 1015 86
+ 372 1010
= 129 1017
imp 1018 86
all 1019
imp 1020 86
imp 1021 86
imp 1016 1022
imp 1023 86
imp 291 1024
imp 1008 1025
all 1026
all 1027
+ 443 1
s 500
* 1030 5
s 1031
= 1029 1032
imp 1033 86
all 1034
imp 1035 86
* 1 1032
+ 1037 361
= 17 1038
imp 1039 86
all 1040
imp 1041 86
imp 1042 86
imp 1036 1043
imp 1044 86
imp 1045 86
imp 1028 1046
imp 1047 86
imp 1048 86
imp 356 1049
imp 1050 86
imp 1051 86
all 1052
imp 1053 86
imp 1054 86
all 1055
imp 1056 86
imp 1008 976
all 1058
all 1059
= 385 1032
imp 1061 86
all 1062
imp 1063 86
+ 1037 114
= 17 1065
imp 1066 86
all 1067
imp 1068 86
imp 1069 86
imp 1064 1070
imp 1071 86
imp 1072 86
imp 1060 1073
imp 1074 86
imp 1075 86
imp 356 1076
imp 1077 86
imp 1078 86
all 1079
imp 1080 86
imp 1081 86
all 1082
imp 1083 86
= 130 5
imp 1085 86
all 1086
imp 1087 86
imp 1084 1088
imp 1057 1089
= 171 960
imp 1091 86
all 1092
imp 1093 86
v n13
* 5 1095
s 1096
+ 1097 1
= 1098 367
imp 1099 86
all 1100
imp 1101 86
+ 372 1096
= 129 1103
imp 1104 86
all 1105
imp 1106 86
imp 1107 86
imp 1102 1108
imp 1109 86
imp 291 1110
imp 1094 1111
all 1112
all 1113
s 559
* 1115 5
s 1116
= 223 1117
imp 1118 86
all 1119
imp 1120 86
* 1 1117
+ 1122 129
= 17 1123
imp 1124 86
all 1125
imp 1126 86
imp 1127 86
imp 1121 1128
imp 1129 86
imp 1130 86
imp 1114 1131
imp 1132 86
imp 1133 86
imp 356 1134
imp 1135 86
imp 1136 86
all 1137
imp 1138 86
imp 1139 86
all 1140
imp 1141 86
imp 1094 1025
all 1143
all 1144
= 385 1117
imp 1146 86
all 1147
imp 1148 86
+ 1122 114
= 17 1150
imp 1151 86
all 1152
imp 1153 86
imp 1154 86
imp 1149 1155
imp 1156 86
imp 1157 86
imp 1145 1158
imp 1159 86
imp 1160 86
imp 356 1161
imp 1162 86
imp 1163 86
all 1164
imp 1165 86
imp 1166 86
all 1167
imp 1168 86
imp 1169 110
imp 1142 1170
all 1171
v n14
* 5 1173
s 1174
+ 1175 1
= 1176 367
imp 1177 86
all 1178
imp 1179 86
+ 372 1174
= 129 1181
imp 1182 86
all 1183
imp 1184 86
imp 1185 86
imp 1180 1186
imp 1187 86
imp 291 1188
imp 499 1189
all 1190
all 1191
imp 1192 591
imp 1193 86
imp 1194 86
imp 356 1195
imp 1196 86
imp 1197 86
all 1198
imp 1199 86
imp 1200 86
all 1201
imp 1202 86
imp 499 1111
all 1204
all 1205
imp 1206 535
imp 1207 86
imp 1208 86
imp 356 1209
imp 1210 86
imp 1211 86
all 1212
imp 1213 86
imp 1214 86
all 1215
imp 1216 86
imp 1217 110
imp 1203 1218
all 1219
all 1220
+ 448 1
= 1222 361
imp 1223 86
all 1224
imp 1225 86
+ 500 1
= 1227 5
imp 1228 86
all 1229
imp 1230 86
v n15
* 5 1232
s 1233
+ 1234 1
= 1235 367
imp 1236 86
all 1237
imp 1238 86
+ 372 1233
= 129 1240
imp 1241 86
all 1242
imp 1243 86
imp 1244 86
imp 1239 1245
imp 1246 86
imp 291 1247
imp 499 1248
all 1249
all 1250
imp 1251 591
imp 1252 86
imp 1253 86
imp 356 1254
imp 1255 86
imp 1256 86
all 1257
imp 1258 86
imp 1259 86
all 1260
imp 1261 86
imp 1262 603
all 1263
all 1264
all 1265
imp 1231 1266
spec 609 361 896
spec 1267 224 1268
+ 932 1
= 1270 361
imp 1271 86
all 1272
imp 1273 86
= 1222 932
imp 1275 86
all 1276
imp 1277 86
= 1227 1030
imp 1279 86
all 1280
imp 1281 86
+ 1030 1
= 1283 5
imp 1284 86
all 1285
imp 1286 86
imp 1287 1231
imp 1282 1288
+ 559 1
= 1290 17
imp 1291 86
all 1292
imp 1293 86
= 1290 5
imp 1295 86
all 1296
imp 1297 86
imp 110 1298
imp 1294 1299
all 1300
spec 127 361 896
spec 1301 443 1302
spec 1289 224 1303
spec 104 361 896
mp 1278 1304 1305
= 1222 5
imp 1307 86
all 1308
imp 1309 86
imp 1310 86
= 7 448
imp 1312 86
all 1313
imp 1314 86
imp 1311 1315
spec 220 224 896
spec 1316 361 1317
mp 895 1318 896
mp 1274 1306 1319
mp 1226 1269 1320
spec 1221 129 1321
spec 1172 17 1322
spec 1090 5 1323
mp 1004 1324 896
mp 959 1325 896
mp 119 907 1326
refl 1
law 1328
subst 901 1 0 1327 1329
spec 89 114 896
subst 900 0 1 1330 1331
mp 744 896 1332
intro 1333
= 115 129
imp 1335 86
all 1336
imp 1337 86
imp 1338 733
imp 134 185
imp 1340 86
imp 1339 1341
imp 1342 86
imp 1343 900
+ 129 660
= 761 1345
imp 1346 86
all 1347
imp 1348 86
imp 1349 86
all 1350
imp 1351 86
+ 129 814
= 1353 826
imp 1354 86
all 1355
imp 1356 86
imp 1357 86
all 1358
imp 1359 86
= 130 17
imp 1361 86
all 1362
imp 1363 86
imp 1364 120
= 25 129
imp 1366 86
all 1367
imp 1368 86
imp 1369 185
imp 1370 86
imp 1365 1371
imp 1372 86
= 816 5
imp 1374 86
all 1375
imp 1376 86
imp 1373 1377
all 1378
imp 1360 1379
= 853 5
imp 1381 86
all 1382
imp 1383 86
imp 740 1384
all 1385
imp 861 1386
all 1387
spec 749 114 896
spec 1388 5 1389
spec 1380 17 1390
= 815 826
imp 1392 86
all 1393
imp 1394 86
imp 1395 86
all 1396
imp 1397 86
+ 17 814
+ 224 816
= 1399 1400
imp 1401 86
all 1402
imp 1403 86
imp 1404 86
all 1405
imp 1406 86
imp 1398 1407
+ 17 851
+ 114 853
= 1409 1410
imp 1411 86
all 1412
imp 1413 86
imp 1414 86
all 1415
imp 1416 86
imp 861 1417
all 1418
spec 705 114 896
spec 1419 17 1420
spec 1408 5 1421
imp 1084 1398
imp 1057 1423
imp 1169 861
imp 1142 1425
all 1426
* 500 5
+ 114 1428
* 500 1
+ 17 1430
= 1429 1431
imp 1432 86
all 1433
imp 1434 86
imp 1435 86
all 1436
imp 1437 86
imp 1217 1438
imp 1203 1439
all 1440
all 1441
+ 500 657
+ 448 660
= 1443 1444
imp 1445 86
all 1446
imp 1447 86
imp 1448 86
all 1449
imp 1450 86
+ 559 814
= 1452 826
imp 1453 86
all 1454
imp 1455 86
imp 1456 86
all 1457
imp 1458 86
* 559 5
+ 114 1460
* 559 1
+ 17 1462
= 1461 1463
imp 1464 86
all 1465
imp 1466 86
imp 1467 86
all 1468
imp 1469 86
imp 546 1470
imp 1262 1471
all 1472
all 1473
all 1474
imp 1459 1475
* 912 5
+ 114 1477
* 912 1
+ 17 1479
= 1478 1480
imp 1481 86
all 1482
imp 1483 86
imp 1484 86
all 1485
imp 1486 86
imp 546 1487
imp 602 1488
all 1489
all 1490
all 1491
imp 861 1492
all 1493
spec 869 114 896
spec 1494 361 1495
spec 1476 224 1496
+ 224 114
= 1498 361
imp 894 1499
= 114 0
imp 1226 1501
imp 1502 86
imp 1500 1503
imp 1504 86
= 1222 500
imp 1506 86
all 1507
imp 1508 86
imp 1509 891
= 1227 448
imp 1511 86
all 1512
imp 1513 86
imp 1514 185
imp 1515 86
imp 1510 1516
imp 1517 86
+ 559 66
+ 500 67
= 1519 1520
imp 1521 86
all 1522
imp 1523 86
imp 1524 86
all 1525
imp 1526 86
imp 1518 1527
= 8 500
imp 1529 86
all 1530
imp 1531 86
= 25 559
imp 1533 86
all 1534
imp 1535 86
imp 1536 1529
imp 1294 185
imp 1538 86
imp 1537 1539
imp 1540 86
+ 912 66
= 1542 877
imp 1543 86
all 1544
imp 1545 86
imp 1546 86
all 1547
imp 1548 86
imp 1541 1549
all 1550
imp 1532 1551
spec 888 361 896
spec 1552 224 1553
mp 894 1554 896
spec 1528 114 1555
mp 1505 1556 896
mp 1451 1497 1557
spec 1442 129 1558
spec 1427 17 1559
spec 1424 5 1560
mp 1004 1561 896
mp 959 1562 896
mp 677 1422 1563
mp 1352 1391 1564
spec 1344 1 1565
mp 875 1566 896
mp 744 896 1567
intro 1568
mp 895 1334 1569
intro 1570
dne 1571
intro 1572
intro 1573
intro 1574
intro 1575
gen 1576
gen 1577
gen 1578
gen 1579
gen 1580
gen 1581
gen 1582
intro 1583
* 5 0
+ 114 1585
+ 17 56
= 1586 1587
imp 1588 86
all 1589
imp 1590 86
spec 882 0 896
* 1 0
+ 17 1593
+ 5 52
= 1594 1595
spec 1589 51 896
= 1586 1
= 114 1
= 18 1
* 5 51
+ 17 1601
= 1 1602
= 1602 1
= 25 42
spec 15 5 896
spec 1605 1 1606
= 1602 25
spec 53 1 896
refl 1595
law 1610
subst 1608 52 1 1609 1611
subst 1604 8 13 1607 1612
subst 1603 1595 13 1613 1611
subst 1600 13 1595 1614 1607
= 1 18
mp 871 896 896
intro 1617
intro 1618
mp 874 896 1619
intro 1620
dne 1621
mp 736 1622 896
refl 8
law 1624
subst 1616 8 17 1623 1625
subst 1599 8 1595 1615 1626
+ 17 0
add0 17
law 1629
= 1586 115
mul0 1
law 1632
refl 1594
law 1634
subst 1631 1593 0 1633 1635
subst 1598 1628 17 1630 1636
subst 1598 17 1595 1627 1637
mp 1596 1597 1638
intro 1639
mp 1591 1592 1640
intro 1641
intro 1642
gen 1643
intro 1644
gen 1645
gen 1646
mp 889 1584 1647
intro 1648
= 171 932
imp 1650 86
all 1651
imp 1652 86
imp 1653 575
all 1654
all 1655
s 225
* 1657 5
s 1658
= 223 1659
imp 1660 86
all 1661
imp 1662 86
* 1 1659
+ 1664 129
= 17 1665
imp 1666 86
all 1667
imp 1668 86
imp 1669 86
imp 1663 1670
imp 1671 86
imp 1672 86
imp 1656 1673
imp 1674 86
imp 1675 86
imp 356 1676
imp 1677 86
imp 1678 86
all 1679
imp 1680 86
imp 1681 86
all 1682
imp 1683 86
imp 1653 516
all 1685
all 1686
= 385 1659
imp 1688 86
all 1689
imp 1690 86
+ 1664 114
= 17 1692
imp 1693 86
all 1694
imp 1695 86
imp 1696 86
imp 1691 1697
imp 1698 86
imp 1699 86
imp 1687 1700
imp 1701 86
imp 1702 86
imp 356 1703
imp 1704 86
imp 1705 86
all 1706
imp 1707 86
imp 1708 86
all 1709
imp 1710 86
imp 1711 861
imp 1684 1712
all 1713
all 1714
imp 865 1715
all 1716
imp 360 516
all 1718
all 1719
= 223 343
imp 1721 86
all 1722
imp 1723 86
+ 348 129
= 17 1725
imp 1726 86
all 1727
imp 1728 86
imp 1729 86
imp 1724 1730
imp 1731 86
imp 1732 86
imp 1720 1733
imp 1734 86
imp 1735 86
imp 356 1736
imp 1737 86
imp 1738 86
all 1739
imp 1740 86
imp 1741 86
all 1742
imp 1743 86
imp 360 464
all 1745
all 1746
imp 1747 398
imp 1748 86
imp 1749 86
imp 356 1750
imp 1751 86
imp 1752 86
all 1753
imp 1754 86
imp 1755 86
all 1756
imp 1757 86
imp 1758 833
imp 1744 1759
all 1760
all 1761
ind 865
= 1 17
imp 360 575
all 1765
all 1766
imp 1767 398
imp 1768 86
imp 1769 86
imp 356 1770
imp 1771 86
imp 1772 86
all 1773
imp 1774 86
imp 1775 86
all 1776
imp 1777 86
imp 1778 410
spec 412 114 896
spec 1779 5 1780
mp 1744 1781 896
refl 5
law 1783
subst 1764 5 51 1782 1784
+ 51 851
= 1786 854
imp 1787 86
all 1788
imp 1789 86
imp 1790 86
all 1791
imp 1792 86
imp 1720 398
imp 1794 86
imp 1795 86
imp 356 1796
imp 1797 86
imp 1798 86
all 1799
imp 1800 86
imp 1801 86
all 1802
imp 1803 86
imp 1804 410
spec 412 17 896
spec 1805 1 1806
mp 1758 1807 896
subst 901 1 51 1808 1329
= 1409 854
imp 1810 86
all 1811
imp 1812 86
imp 1813 86
all 1814
imp 1815 86
spec 759 129 896
spec 1816 51 1817
subst 1793 51 1 1809 1818
subst 1417 51 5 1785 1819
intro 1820
intro 1821
gen 1822
gen 1823
mp 1762 1763 1824
= 171 500
imp 1826 86
all 1827
imp 1828 86
imp 1829 928
all 1830
all 1831
* 443 5
s 1833
= 385 1834
imp 1835 86
all 1836
imp 1837 86
* 1 1834
+ 1839 114
= 17 1840
imp 1841 86
all 1842
imp 1843 86
imp 1844 86
imp 1838 1845
imp 1846 86
imp 1847 86
imp 1832 1848
imp 1849 86
imp 1850 86
imp 356 1851
imp 1852 86
imp 1853 86
all 1854
imp 1855 86
imp 1856 86
all 1857
imp 1858 86
* 1 224
= 17 1860
imp 1861 86
imp 1859 1862
imp 1863 86
imp 1864 86
all 1865
= 171 1030
imp 1867 86
all 1868
imp 1869 86
imp 1870 928
all 1871
all 1872
s 443
* 1874 5
s 1875
= 385 1876
imp 1877 86
all 1878
imp 1879 86
* 1 1876
+ 1881 114
= 17 1882
imp 1883 86
all 1884
imp 1885 86
imp 1886 86
imp 1880 1887
imp 1888 86
imp 1889 86
imp 1873 1890
imp 1891 86
imp 1892 86
imp 356 1893
imp 1894 86
imp 1895 86
all 1896
imp 1897 86
imp 1898 86
all 1899
imp 1900 86
= 385 934
imp 1902 86
all 1903
imp 1904 86
+ 939 114
= 17 1906
imp 1907 86
all 1908
imp 1909 86
imp 1910 86
imp 1905 1911
imp 1912 86
imp 1913 86
imp 979 1914
imp 1915 86
imp 1916 86
imp 356 1917
imp 1918 86
imp 1919 86
all 1920
imp 1921 86
imp 1922 86
all 1923
imp 1924 86
* 1 361
= 5 1926
imp 1927 86
imp 1925 1928
imp 1929 86
imp 1930 86
all 1931
imp 1932 86
imp 1901 1933
imp 447 976
all 1935
all 1936
imp 1937 484
imp 1938 86
imp 1939 86
imp 356 1940
imp 1941 86
imp 1942 86
all 1943
imp 1944 86
imp 1945 86
all 1946
imp 1947 86
imp 499 1025
all 1949
all 1950
imp 1951 535
imp 1952 86
imp 1953 86
imp 356 1954
imp 1955 86
imp 1956 86
all 1957
imp 1958 86
imp 1959 86
all 1960
imp 1961 86
* 1 448
= 5 1963
imp 1964 86
imp 1962 1965
imp 1966 86
imp 1967 86
all 1968
imp 1969 86
imp 1948 1970
all 1971
spec 557 129 896
spec 1972 17 1973
spec 1934 5 1974
mp 1684 1975 896
+ 129 1428
+ 114 1430
= 1977 1978
imp 1979 86
all 1980
imp 1981 86
imp 1982 86
all 1983
imp 1984 86
imp 931 1914
imp 1986 86
imp 1987 86
imp 356 1988
imp 1989 86
imp 1990 86
all 1991
imp 1992 86
imp 1993 86
all 1994
imp 1995 86
imp 1996 1862
imp 1997 86
imp 1998 86
all 1999
imp 1870 575
all 2001
all 2002
= 223 1876
imp 2004 86
all 2005
imp 2006 86
+ 1881 129
= 17 2008
imp 2009 86
all 2010
imp 2011 86
imp 2012 86
imp 2007 2013
imp 2014 86
imp 2015 86
imp 2003 2016
imp 2017 86
imp 2018 86
imp 356 2019
imp 2020 86
imp 2021 86
all 2022
imp 2023 86
imp 2024 86
all 2025
imp 2026 86
= 171 1115
imp 2028 86
all 2029
imp 2030 86
imp 2031 928
all 2032
all 2033
s 932
* 2035 5
s 2036
= 385 2037
imp 2038 86
all 2039
imp 2040 86
* 1 2037
+ 2042 114
= 17 2043
imp 2044 86
all 2045
imp 2046 86
imp 2047 86
imp 2041 2048
imp 2049 86
imp 2050 86
imp 2034 2051
imp 2052 86
imp 2053 86
imp 356 2054
imp 2055 86
imp 2056 86
all 2057
imp 2058 86
imp 2059 86
all 2060
imp 2061 86
imp 1084 1928
imp 2063 86
imp 2064 86
all 2065
imp 2066 86
imp 2062 2067
spec 1972 114 1973
spec 2068 5 2069
mp 2027 2070 896
+ 224 1460
+ 129 1462
= 2072 2073
imp 2074 86
all 2075
imp 2076 86
imp 2077 86
all 2078
imp 2079 86
+ 17 1477
+ 224 1479
= 2081 2082
imp 2083 86
all 2084
imp 2085 86
imp 2086 86
all 2087
imp 2088 86
= 1 129
refl 114
law 2091
subst 2090 114 362 896 2092
* 129 559
+ 2094 1477
= 2095 1480
imp 2096 86
all 2097
imp 2098 86
imp 2099 86
all 2100
imp 2101 86
= 1 114
refl 17
law 2104
subst 2103 17 1860 896 2105
+ 500 1460
+ 448 1462
= 2107 2108
imp 2109 86
all 2110
imp 2111 86
imp 2112 86
all 2113
imp 2114 86
+ 129 1477
+ 114 1479
= 2116 2117
imp 2118 86
all 2119
imp 2120 86
imp 2121 86
all 2122
imp 2123 86
+ 559 1477
= 2125 1480
imp 2126 86
all 2127
imp 2128 86
imp 2129 86
all 2130
imp 2131 86
+ 784 1479
= 2095 2133
imp 2134 86
all 2135
imp 2136 86
imp 2137 86
all 2138
imp 2139 86
imp 2132 2140
imp 2124 2141
* 960 5
+ 224 2143
* 960 1
+ 129 2145
= 2144 2146
imp 2147 86
all 2148
imp 2149 86
imp 2150 86
all 2151
imp 2152 86
+ 114 2143
+ 17 2145
= 2154 2155
imp 2156 86
all 2157
imp 2158 86
imp 2159 86
all 2160
imp 2161 86
+ 834 2143
+ 148 2145
= 2163 2164
imp 2165 86
all 2166
imp 2167 86
imp 2168 86
all 2169
imp 2170 86
imp 2162 2171
imp 2153 2172
all 2173
* 1009 5
+ 361 2175
* 1009 1
+ 129 2177
= 2176 2178
imp 2179 86
all 2180
imp 2181 86
imp 2182 86
all 2183
imp 2184 86
+ 114 2175
+ 17 2177
= 2186 2187
imp 2188 86
all 2189
imp 2190 86
imp 2191 86
all 2192
imp 2193 86
* 361 114
+ 2195 2175
+ 148 2177
= 2196 2197
imp 2198 86
all 2199
imp 2200 86
imp 2201 86
all 2202
imp 2203 86
imp 2194 2204
imp 2185 2205
all 2206
all 2207
* 1095 5
+ 224 2209
* 1095 1
+ 129 2211
= 2210 2212
imp 2213 86
all 2214
imp 2215 86
imp 2216 86
all 2217
imp 2218 86
+ 114 2209
+ 17 2211
= 2220 2221
imp 2222 86
all 2223
imp 2224 86
imp 2225 86
all 2226
imp 2227 86
+ 834 2209
+ 148 2211
= 2229 2230
imp 2231 86
all 2232
imp 2233 86
imp 2234 86
all 2235
imp 2236 86
imp 2228 2237
imp 2219 2238
all 2239
all 2240
all 2241
spec 849 448 896
spec 2242 5 2243
spec 2208 1 2244
spec 2174 361 2245
spec 2142 224 2246
imp 979 948
imp 2248 86
imp 2249 86
imp 356 2250
imp 2251 86
imp 2252 86
all 2253
imp 2254 86
imp 2255 86
all 2256
imp 2257 86
= 980 1032
imp 2259 86
all 2260
imp 2261 86
+ 1037 224
= 17 2263
imp 2264 86
all 2265
imp 2266 86
imp 2267 86
imp 2262 2268
imp 2269 86
imp 2270 86
imp 1028 2271
imp 2272 86
imp 2273 86
imp 356 2274
imp 2275 86
imp 2276 86
all 2277
imp 2278 86
imp 2279 86
all 2280
imp 2281 86
= 2116 1480
imp 2283 86
all 2284
imp 2285 86
imp 2286 86
all 2287
imp 2288 86
imp 1084 2289
imp 2282 2290
imp 1169 2162
imp 1142 2292
all 2293
spec 2294 5 896
spec 2291 1 2295
mp 2258 2296 896
mp 1996 2297 896
mp 1470 2247 2298
mp 2115 2299 896
subst 2102 1860 17 2106 2300
subst 2089 362 114 2093 2301
intro 2302
mp 1861 896 896
intro 2304
intro 2305
mp 1997 896 2306
intro 2307
dne 2308
mp 1861 2303 2309
intro 2310
mp 1996 896 896
intro 2312
intro 2313
mp 1997 896 2314
intro 2315
dne 2316
mp 1996 2311 2317
intro 2318
mp 1998 2319 896
mp 2080 896 2320
intro 2321
gen 2322
mp 2000 2071 2323
intro 2324
dne 2325
intro 2326
mp 1863 896 2306
intro 2328
dne 2329
mp 1861 2327 2330
intro 2331
mp 1859 896 896
intro 2333
intro 2334
mp 1863 896 2335
intro 2336
dne 2337
mp 1859 2332 2338
intro 2339
mp 1864 2340 896
mp 1985 896 2341
intro 2342
gen 2343
mp 1866 1976 2344
intro 2345
dne 2346
intro 2347
intro 2348
gen 2349
gen 2350
intro 2351
gen 2352
mp 1717 1825 2353
intro 2354
gen 2355
gen 2356
gen 2357
mp 870 1649 2358
intro 2359
* 129 114
+ 2361 814
= 2362 836
imp 2363 86
all 2364
imp 2365 86
imp 2366 86
all 2367
imp 2368 86
+ 2361 816
= 835 2370
imp 2371 86
all 2372
imp 2373 86
imp 2374 86
all 2375
imp 2376 86
* 361 129
+ 2378 851
* 224 129
+ 2380 853
= 2379 2381
imp 2382 86
all 2383
imp 2384 86
imp 2385 86
all 2386
imp 2387 86
+ 2380 851
= 2389 854
imp 2390 86
all 2391
imp 2392 86
imp 2393 86
all 2394
imp 2395 86
= 2379 854
imp 2397 86
all 2398
imp 2399 86
imp 2400 86
all 2401
imp 2402 86
imp 2396 2403
imp 2388 2404
* 448 224
+ 2406 1428
= 2407 1978
imp 2408 86
all 2409
imp 2410 86
imp 2411 86
all 2412
imp 2413 86
= 2407 1431
imp 2415 86
all 2416
imp 2417 86
imp 2418 86
all 2419
imp 2420 86
imp 1438 2421
imp 2414 2422
all 2423
+ 129 1460
+ 114 1462
= 2425 2426
imp 2427 86
all 2428
imp 2429 86
imp 2430 86
all 2431
imp 2432 86
= 2425 1463
imp 2434 86
all 2435
imp 2436 86
imp 2437 86
all 2438
imp 2439 86
imp 1470 2440
imp 2433 2441
all 2442
all 2443
spec 781 129 896
spec 2444 150 2445
spec 2424 66 2446
spec 2405 67 2447
+ 361 851
+ 224 853
= 2449 2450
imp 2451 86
all 2452
imp 2453 86
imp 2454 86
all 2455
imp 2456 86
* 361 17
+ 2458 851
* 224 17
+ 2460 853
= 2459 2461
imp 2462 86
all 2463
imp 2464 86
imp 2465 86
all 2466
imp 2467 86
imp 2457 2468
+ 448 1428
= 2470 1978
imp 2471 86
all 2472
imp 2473 86
imp 2474 86
all 2475
imp 2476 86
* 448 17
+ 2478 1428
+ 784 1430
= 2479 2480
imp 2481 86
all 2482
imp 2483 86
imp 2484 86
all 2485
imp 2486 86
imp 2477 2487
all 2488
+ 148 1460
+ 784 1462
= 2490 2491
imp 2492 86
all 2493
imp 2494 86
imp 2495 86
all 2496
imp 2497 86
imp 2433 2498
all 2499
all 2500
spec 796 129 896
spec 2501 114 2502
spec 2489 17 2503
spec 2469 5 2504
mp 824 2505 896
mp 2377 2448 2506
+ 129 851
= 2508 1410
imp 2509 86
all 2510
imp 2511 86
imp 2512 86
all 2513
imp 2514 86
+ 798 851
+ 800 853
= 2516 2517
imp 2518 86
all 2519
imp 2520 86
imp 2521 86
all 2522
imp 2523 86
imp 2515 2524
+ 224 1428
= 2526 1978
imp 2527 86
all 2528
imp 2529 86
imp 2530 86
all 2531
imp 2532 86
* 17 224
+ 2534 1428
+ 800 1430
= 2535 2536
imp 2537 86
all 2538
imp 2539 86
imp 2540 86
all 2541
imp 2542 86
imp 2533 2543
all 2544
+ 798 1460
+ 800 1462
= 2546 2547
imp 2548 86
all 2549
imp 2550 86
imp 2551 86
all 2552
imp 2553 86
imp 2433 2554
all 2555
all 2556
spec 812 129 896
spec 2557 5 2558
spec 2545 1 2559
spec 2525 17 2560
mp 833 2561 896
mp 2369 2507 2562
intro 2563
intro 2564
gen 2565
gen 2566
gen 2567
gen 2568
gen 2569
mp 850 2360 2570
intro 2571
* 114 224
+ 2573 814
* 114 129
+ 2575 816
= 2574 2576
imp 2577 86
all 2578
imp 2579 86
imp 2580 86
all 2581
imp 2582 86
* 129 361
+ 2584 851
* 129 224
+ 2586 853
= 2585 2587
imp 2588 86
all 2589
imp 2590 86
imp 2591 86
all 2592
imp 2593 86
* 361 784
+ 2573 2595
= 2596 2576
imp 2597 86
all 2598
imp 2599 86
spec 2592 66 896
* 224 66
+ 798 2602
* 224 67
+ 800 2604
= 2603 2605
spec 2598 67 896
= 2596 1
* 17 669
+ 224 2458
* 114 2610
= 2611 1
* 17 670
* 114 1353
= 2614 1
* 1 2534
+ 2616 800
* 361 150
+ 2575 2618
= 1 2619
= 2619 1
+ 800 2616
+ 2575 1
+ 1 2575
= 2623 2624
spec 15 800 896
spec 2625 2616 2626
= 2619 2623
= 2618 1
* 1 17
* 224 2630
* 5 114
* 361 2632
= 2633 1
* 1 2460
* 5 2195
= 2636 56
= 816 1926
spec 63 224 896
spec 2638 17 2639
refl 2635
law 2641
subst 2637 2460 2534 2640 2642
* 1860 17
* 362 1
* 5 816
= 2645 2646
spec 83 1 896
spec 82 224 2648
spec 2647 17 2649
* 660 17
* 814 114
= 2652 547
spec 2638 1 2639
refl 2651
law 2655
subst 2653 660 1860 2654 2656
= 1 2652
* 814 1
* 361 56
= 2659 2660
* 851 1
* 448 56
= 2662 2663
all 2664
spec 83 224 896
spec 2665 1 2666
spec 2661 17 2667
subst 2658 2651 2631 2668 2656
subst 2634 2651 2644 2657 2669
subst 2634 2644 2635 2650 2670
subst 2634 2635 2616 2643 2671
= 2618 816
= 617 547
spec 63 17 896
spec 2674 1 2675
refl 2604
law 2677
subst 2673 67 2630 2676 2678
subst 2629 2631 2616 2672 2679
refl 2605
law 2681
subst 2628 2604 2616 2680 2682
subst 2621 2622 2617 2627 2683
subst 2620 2605 2617 2684 2682
+ 1860 114
* 17 2686
+ 362 129
* 114 2688
= 2689 1
* 17 1860
+ 2691 800
* 114 362
+ 2693 2575
= 2694 2624
= 2693 1
* 2630 224
* 2632 1
* 5 617
= 2698 2699
spec 82 17 2648
spec 2700 224 2701
* 67 224
* 150 361
= 2704 1926
refl 2703
law 2706
subst 2705 67 2630 2676 2707
= 1 2704
* 150 1
* 114 56
= 2710 2711
* 683 1
* 129 56
= 2713 2714
all 2715
spec 83 17 896
spec 2716 1 2717
spec 2712 224 2718
subst 2709 2703 2691 2719 2707
subst 2696 2703 2697 2708 2720
subst 2696 2697 2616 2702 2721
refl 2692
law 2723
subst 2695 2691 2616 2722 2724
+ 362 1
* 114 2726
+ 2693 617
= 2727 2728
* 129 8
+ 683 685
= 2730 2731
all 2732
spec 71 17 896
spec 2733 1860 2734
spec 2729 114 2735
subst 2690 2692 2617 2725 2736
= 2614 617
= 1353 1
+ 114 1860
+ 1 129
= 130 2741
spec 15 114 896
spec 2742 1860 2743
= 1353 130
refl 670
law 2746
subst 2745 660 1860 2654 2747
subst 2739 2740 2686 2744 2748
refl 2613
law 2750
subst 2738 670 2686 2749 2751
subst 2615 2687 2617 2737 2752
subst 2615 2617 2605 2685 2753
= 2611 617
refl 2609
law 2756
subst 2755 669 670 896 2757
subst 2612 2613 2605 2754 2758
* 5 2534
+ 2760 798
= 1 2611
* 5 224
+ 2763 129
* 17 2764
* 17 361
+ 2766 224
* 114 2767
= 2768 1
* 17 2763
+ 2770 798
* 114 2766
+ 2772 2573
+ 1 2573
= 2773 2774
= 2772 1
* 5 17
* 2777 224
* 800 1
* 17 617
= 2779 2780
all 2712
spec 83 5 896
spec 2782 17 2783
spec 2781 224 2784
* 66 224
* 784 361
= 2787 1926
spec 2674 5 2675
refl 2786
law 2790
subst 2788 66 2777 2789 2791
= 1 2787
* 784 1
* 114 67
= 2794 2795
spec 2716 5 2717
spec 2796 224 2797
subst 2793 2786 2770 2798 2791
subst 2776 2786 2778 2792 2799
subst 2776 2778 2760 2785 2800
refl 2771
law 2802
subst 2775 2770 2760 2801 2803
+ 2766 1
* 114 2805
+ 2772 617
= 2806 2807
spec 2733 2763 2734
spec 2808 129 2809
subst 2769 2771 2761 2804 2810
= 2610 1
+ 129 2763
+ 224 1
+ 1 224
= 2814 2815
spec 15 129 896
spec 2816 2763 2817
= 2610 2814
spec 2638 5 2639
refl 669
law 2821
subst 2819 657 2763 2820 2822
subst 2812 2813 2764 2818 2823
subst 2755 669 2764 2824 2757
subst 2612 2765 2761 2811 2825
subst 2762 2609 2761 2826 2757
+ 798 2760
+ 2573 1
= 2829 2774
spec 15 798 896
spec 2830 2760 2831
= 2596 2829
= 2595 1
* 224 2777
* 361 800
= 2836 1
* 5 2460
* 17 2195
= 2839 67
refl 2838
law 2841
subst 2840 2460 2534 2640 2842
* 2763 17
* 2766 1
* 17 816
= 2845 2846
spec 2782 224 2783
spec 2847 17 2848
* 657 17
* 2458 114
= 2851 547
refl 2850
law 2853
subst 2852 657 2763 2820 2854
= 1 2851
* 2458 1
* 361 67
= 2857 2858
spec 2665 5 2666
spec 2859 17 2860
subst 2856 2850 2835 2861 2854
subst 2837 2850 2844 2855 2862
subst 2837 2844 2838 2849 2863
subst 2837 2838 2760 2843 2864
= 2595 816
refl 2602
law 2867
subst 2866 66 2777 2789 2868
subst 2834 2835 2760 2865 2869
refl 2603
law 2871
subst 2833 2602 2760 2870 2872
subst 2608 2828 2761 2832 2873
subst 2608 2761 2609 2827 2874
subst 2608 2609 2605 2759 2875
mp 2606 2607 2876
intro 2877
mp 2600 2601 2878
intro 2879
mp 2594 896 2880
intro 2881
gen 2882
mp 673 896 2883
intro 2884
dne 2885
mp 2583 896 2886
intro 2887
gen 2888
mp 676 896 2889
intro 2890
dne 2891
intro 2892
gen 2893
gen 2894
gen 2895
gen 2896
mp 813 2572 2897
intro 2898
+ 834 2595
= 2900 2370
imp 2901 86
all 2902
imp 2903 86
spec 2386 66 896
+ 148 2602
+ 784 2604
= 2906 2907
spec 2902 67 896
= 2900 1
* 669 17
* 2610 114
= 2912 1
* 670 17
* 1353 114
= 2915 1
+ 2361 2618
= 1 2917
= 2917 1
+ 1 2618
= 2917 2920
* 1 129
= 685 2922
spec 63 114 896
spec 2923 17 2924
refl 2907
law 2926
subst 2921 784 800 2925 2927
subst 2919 2605 2622 2683 2928
subst 2919 2622 2617 2627 2929
subst 2918 2907 2617 2930 2927
* 2686 17
* 2688 114
= 2933 1
+ 2644 784
* 362 114
+ 2936 2361
= 2937 1
+ 2616 784
* 114 361
* 5 2940
+ 2941 2361
+ 2941 1
= 2942 2943
refl 2939
law 2945
subst 2944 784 800 2925 2946
+ 1 2361
= 2937 2948
= 2936 1
subst 2950 2635 2616 2643 2650
refl 2935
law 2952
subst 2949 2644 2616 2951 2953
subst 2938 2939 2617 2947 2954
* 2688 1
+ 2645 685
= 2956 2957
* 17 448
+ 2959 5
* 2960 1
* 2959 1
+ 2962 56
= 2961 2963
all 2964
spec 77 1860 896
spec 2965 114 2966
spec 2958 17 2967
subst 2934 2935 2617 2955 2968
= 2915 547
refl 2914
law 2971
subst 2970 670 2686 2749 2972
subst 2916 2932 2617 2969 2973
subst 2916 2617 2907 2931 2974
= 2912 547
refl 2911
law 2977
subst 2976 669 670 896 2978
subst 2913 2914 2907 2975 2979
= 1 2912
* 2764 17
* 2767 114
= 2983 1
+ 2844 148
* 2766 114
+ 2986 834
= 2987 1
+ 2760 148
* 17 2940
+ 2990 834
+ 2990 1
= 2991 2992
= 660 1860
spec 63 129 896
spec 2994 17 2995
refl 2989
law 2997
subst 2993 148 798 2996 2998
+ 1 834
= 2987 3000
= 2986 1
subst 3002 2838 2760 2843 2849
refl 2985
law 3004
subst 3001 2844 2760 3003 3005
subst 2988 2989 2761 2999 3006
* 2767 1
+ 2845 660
= 3008 3009
* 114 448
+ 3011 5
* 3012 1
* 3011 1
+ 3014 56
= 3013 3015
all 3016
spec 77 2763 896
spec 3017 129 3018
spec 3010 17 3019
subst 2984 2985 2761 3007 3020
subst 2976 669 2764 2824 2978
subst 2913 2982 2761 3021 3022
subst 2981 2911 2761 3023 2978
+ 1 2595
= 2900 3025
refl 2906
law 3027
subst 3026 148 798 2996 3028
subst 2910 2603 2828 2873 3029
subst 2910 2828 2761 2832 3030
subst 2910 2761 2911 3024 3031
subst 2910 2911 2907 2980 3032
mp 2908 2909 3033
intro 3034
mp 2904 2905 3035
intro 3036
mp 2388 896 3037
intro 3038
gen 3039
mp 673 896 3040
intro 3041
dne 3042
mp 2377 896 3043
intro 3044
gen 3045
mp 676 896 3046
intro 3047
dne 3048
intro 3049
gen 3050
gen 3051
gen 3052
gen 3053
mp 797 2899 3054
intro 3055
+ 114 816
= 815 3057
imp 3058 86
all 3059
imp 3060 86
imp 3061 86
all 3062
imp 3063 86
+ 129 853
= 2449 3065
imp 3066 86
all 3067
imp 3068 86
imp 3069 86
all 3070
imp 3071 86
+ 224 851
= 3073 3065
imp 3074 86
all 3075
imp 3076 86
imp 3077 86
all 3078
+ 224 1430
= 2470 3080
imp 3081 86
all 3082
imp 3083 86
imp 3084 86
all 3085
imp 3086 86
+ 361 1462
= 2107 3088
imp 3089 86
all 3090
imp 3091 86
imp 3092 86
all 3093
imp 3094 86
* 500 135
+ 448 3096
= 3097 3080
imp 3098 86
all 3099
imp 3100 86
spec 3093 137 896
* 448 137
+ 361 3103
* 448 25
+ 129 3105
= 3104 3106
spec 3099 25 896
= 3097 1
* 448 114
+ 361 3110
+ 3111 851
* 500 129
+ 448 3113
* 500 17
+ 3114 3115
= 3116 1
+ 224 2478
+ 3118 851
* 500 114
+ 361 3120
+ 3121 3115
= 3122 1
+ 3073 2478
+ 361 3115
+ 3125 3120
= 3126 1
+ 3065 2478
+ 2526 3120
= 3129 1
+ 2959 129
+ 1963 3131
* 500 137
+ 224 3133
= 1 3134
= 3134 1
+ 1963 2959
+ 129 3137
* 114 500
+ 501 3139
+ 224 3140
= 3141 1
+ 129 2959
+ 1963 3143
+ 224 3139
+ 501 3145
+ 501 1
= 3146 3147
spec 2816 2959 2817
refl 3144
law 3150
subst 3148 3143 3131 3149 3151
+ 224 3147
+ 501 2814
= 3153 3154
+ 361 8
+ 5 890
= 3156 3157
all 3158
spec 34 129 896
spec 3159 1963 3160
spec 3155 2959 3161
subst 3142 3144 3132 3152 3162
= 3134 2814
= 3133 1
* 448 42
+ 5 114
* 500 3167
= 3168 1
+ 853 2478
+ 1428 3120
= 3171 1
+ 1963 2478
+ 501 3120
= 3174 3147
* 1 500
= 1430 3176
spec 63 448 896
spec 3177 17 3178
refl 3173
law 3180
subst 3175 2478 2959 3179 3181
+ 1 3120
= 3171 3183
spec 3177 1 3178
refl 3170
law 3186
subst 3184 853 1963 3185 3187
subst 3172 3173 3137 3182 3188
* 500 8
+ 1428 1430
= 3190 3191
* 559 8
+ 1460 1462
= 3193 3194
all 3195
spec 71 448 896
spec 3196 1 3197
spec 3192 17 3198
subst 3169 3170 3137 3189 3199
= 3133 1430
+ 1 114
= 115 3202
spec 15 17 896
spec 3203 1 3204
refl 3105
law 3206
subst 3201 25 42 3205 3207
subst 3165 3166 3137 3200 3208
refl 3106
law 3210
subst 3164 3105 3137 3209 3211
subst 3136 3138 3132 3163 3212
subst 3135 3106 3132 3213 3211
+ 1963 129
+ 3215 2959
+ 501 224
+ 3217 3139
= 3218 1
+ 3217 1
= 3220 3154
* 17 559
+ 3222 5
+ 3223 1
+ 3222 8
= 3224 3225
all 3226
spec 23 1963 896
spec 3227 129 3228
spec 3221 2959 3229
subst 3219 3144 3132 3152 3230
+ 3215 2478
+ 3217 3120
= 3233 3220
refl 3232
law 3235
subst 3234 2478 2959 3179 3236
= 3129 3183
= 2526 1
+ 129 1963
spec 2816 1963 2817
= 2526 2814
refl 3065
law 3243
subst 3242 853 1963 3185 3244
subst 3239 3240 3215 3241 3245
refl 3128
law 3247
subst 3238 3065 3215 3246 3248
subst 3130 3232 3216 3237 3249
subst 3130 3216 3132 3231 3250
subst 3130 3132 3106 3214 3251
= 3126 3183
refl 3124
law 3254
subst 3253 3073 3065 896 3255
subst 3127 3128 3106 3252 3256
+ 2959 224
+ 449 3258
= 1 3126
+ 449 224
+ 3261 2959
* 17 500
+ 3263 361
+ 3264 3139
= 3265 1
+ 224 2959
+ 449 3267
+ 361 3139
+ 3263 3269
+ 3263 1
= 3270 3271
+ 1 361
= 890 3273
spec 15 224 896
spec 3274 2959 3275
refl 3268
law 3277
subst 3272 3267 3258 3276 3278
+ 3264 1
+ 3263 890
= 3280 3281
* 114 559
+ 3283 5
+ 3284 1
+ 3283 8
= 3285 3286
all 3287
spec 23 449 896
spec 3288 224 3289
spec 3282 2959 3290
subst 3266 3268 3259 3279 3291
+ 3261 2478
+ 3264 3120
= 3294 3280
refl 3293
law 3296
subst 3295 2478 2959 3179 3297
= 3125 1
+ 224 449
spec 3274 449 3275
= 3125 890
spec 3177 5 3178
refl 3073
law 3304
subst 3302 851 449 3303 3305
subst 3299 3300 3261 3301 3306
subst 3253 3073 3261 3307 3255
subst 3127 3293 3262 3298 3308
subst 3127 3262 3259 3292 3309
subst 3260 3124 3259 3310 3255
+ 3258 449
+ 3139 361
+ 3313 3263
= 3314 1
+ 2959 3261
+ 3139 3271
+ 3139 1
+ 3263 3318
= 3317 3319
+ 2094 8
+ 2094 1
+ 5 3322
= 3321 3323
all 3324
spec 34 2959 896
spec 3325 449 3326
spec 3320 224 3327
+ 2959 3300
+ 361 3263
+ 3139 3330
= 3331 3318
refl 3329
law 3333
subst 3332 3300 3261 3301 3334
+ 3313 1
+ 3139 890
= 3336 3337
+ 2094 5
+ 3339 1
= 3340 3321
all 3341
spec 23 2959 896
spec 3342 224 3343
spec 3338 449 3344
subst 3315 3329 3316 3335 3345
subst 3315 3316 3259 3328 3346
+ 3258 851
+ 3313 3115
= 3349 3336
refl 3348
law 3351
subst 3350 851 449 3303 3352
+ 1 3115
= 3122 3354
= 3121 1
= 3121 890
refl 3118
law 3358
subst 3357 2478 2959 3179 3359
subst 3356 3267 3258 3276 3360
refl 3119
law 3362
subst 3355 3118 3258 3361 3363
subst 3123 3348 3312 3353 3364
subst 3123 3312 3259 3347 3365
subst 3123 3259 3124 3311 3366
subst 3123 3124 3106 3257 3367
= 3116 3354
refl 3112
law 3370
subst 3369 3111 3118 896 3371
subst 3117 3119 3106 3368 3372
+ 3011 361
+ 449 3374
= 1 3116
+ 3374 449
* 129 500
+ 3378 448
+ 3379 3263
= 3380 1
+ 449 361
+ 3011 3382
+ 3378 3271
+ 3378 1
+ 3263 3385
= 3384 3386
* 224 559
+ 3388 8
+ 3388 1
+ 5 3390
= 3389 3391
all 3392
spec 34 3011 896
spec 3393 449 3394
spec 3387 361 3395
+ 361 449
+ 3011 3397
+ 448 3263
+ 3378 3399
= 3400 3385
+ 1 448
= 1222 3402
spec 15 361 896
spec 3403 449 3404
refl 3398
law 3406
subst 3401 3397 3382 3405 3407
+ 3379 1
+ 3378 1222
= 3409 3410
+ 3388 5
+ 3412 1
= 3413 3389
all 3414
spec 23 3011 896
spec 3415 361 3416
spec 3411 449 3417
subst 3381 3398 3383 3408 3418
subst 3381 3383 3375 3396 3419
+ 3374 851
+ 3379 3115
= 3422 3409
refl 3421
law 3424
subst 3423 851 449 3303 3425
= 3114 1
+ 361 3011
spec 3403 3011 3404
= 3114 1222
spec 3177 114 3178
refl 3111
law 3432
subst 3430 3110 3011 3431 3433
subst 3427 3428 3374 3429 3434
subst 3369 3111 3374 3435 3371
subst 3117 3421 3377 3426 3436
subst 3117 3377 3375 3420 3437
subst 3376 3112 3375 3438 3371
+ 449 3011
+ 361 3440
+ 3263 3378
+ 448 3442
= 3443 1
+ 449 3428
+ 448 3378
+ 3263 3446
= 3447 3271
refl 3445
law 3449
subst 3448 3428 3374 3429 3450
+ 448 3271
+ 3263 1222
= 3452 3453
+ 500 8
+ 5 1227
= 3455 3456
all 3457
spec 34 361 896
spec 3458 449 3459
spec 3454 3011 3460
subst 3444 3445 3375 3451 3461
= 3097 1222
= 3096 1
* 448 3167
* 500 656
= 3466 1
+ 851 3110
+ 3115 3113
= 3469 1
+ 449 3110
+ 3263 3113
= 3472 3271
refl 3471
law 3474
subst 3473 3110 3011 3431 3475
+ 1 3113
= 3469 3477
refl 3468
law 3479
subst 3478 851 449 3303 3480
subst 3470 3471 3440 3476 3481
* 500 25
+ 3115 1430
= 3483 3484
spec 3196 5 3197
spec 3485 114 3486
subst 3467 3468 3440 3482 3487
= 3096 1430
spec 2742 5 2743
refl 3103
law 3491
subst 3489 137 3167 3490 3492
subst 3464 3465 3440 3488 3493
refl 3104
law 3495
subst 3463 3103 3440 3494 3496
subst 3109 3441 3375 3462 3497
subst 3109 3375 3112 3439 3498
subst 3109 3112 3106 3373 3499
mp 3107 3108 3500
intro 3501
mp 3101 3102 3502
intro 3503
mp 3095 896 3504
intro 3505
gen 3506
mp 3076 896 3507
intro 3508
dne 3509
mp 3087 896 3510
intro 3511
gen 3512
mp 3079 896 3513
intro 3514
dne 3515
mp 3072 896 3516
intro 3517
gen 3518
mp 673 896 3519
intro 3520
dne 3521
mp 3064 896 3522
intro 3523
gen 3524
mp 676 896 3525
intro 3526
dne 3527
intro 3528
intro 3529
gen 3530
gen 3531
gen 3532
gen 3533
mp 782 3056 3534
intro 3535
* 17 0
+ 5 3537
+ 5 67
= 3538 3539
imp 3540 86
all 3541
imp 3542 86
spec 756 0 896
+ 1 1585
= 3545 3545
spec 3541 0 896
refl 3545
law 3548
mp 3546 3547 3549
intro 3550
mp 3543 3544 3551
intro 3552
gen 3553
gen 3554
mp 760 3536 3555
intro 3556
imp 119 86
mp 737 896 896
intro 3559
intro 3560
mp 739 896 3561
intro 3562
dne 3563
imp 1088 86
= 8 129
imp 3566 86
all 3567
imp 3568 86
imp 3565 3569
spec 200 17 896
spec 3570 5 3571
mp 3558 3572 896
mp 736 3564 3573
subst 901 1 0 3574 1329
subst 900 0 1 3575 1331
mp 744 896 3576
intro 3577
+ 135 660
= 669 3579
imp 3580 86
all 3581
imp 3582 86
imp 3583 86
all 3584
imp 3585 86
imp 3586 744
imp 744 3586
imp 3588 86
imp 3587 3589
+ 224 17
+ 3591 816
= 815 3592
imp 3593 86
all 3594
imp 3595 86
imp 3596 86
all 3597
imp 3598 86
imp 3599 900
imp 900 3599
imp 3601 86
imp 3600 3602
imp 3603 86
+ 715 853
= 852 3605
imp 3606 86
all 3607
imp 3608 86
imp 3609 86
all 3610
imp 3611 86
imp 3612 1377
imp 1377 3612
imp 3614 86
imp 3613 3615
imp 3616 86
all 3617
spec 730 114 896
spec 3618 17 3619
spec 3604 1 3620
mp 3587 896 896
intro 3622
intro 3623
mp 3590 3621 3624
intro 3625
dne 3626
= 1 137
mp 732 896 896
intro 3629
intro 3630
mp 739 896 3631
intro 3632
dne 3633
mp 119 3634 896
refl 25
law 3636
subst 3628 25 5 3635 3637
subst 1398 5 25 3638 896
mp 3586 3627 3639
mp 744 896 3640
intro 3641
mp 3558 3578 3642
intro 3643
dne 3644
intro 3645
gen 3646
intro 3647
gen 3648
gen 3649
gen 3650
mp 750 3557 3651
intro 3652
+ 0 685
= 694 3654
imp 3655 86
all 3656
imp 3657 86
imp 3658 86
all 3659
imp 3660 86
+ 17 657
+ 0 660
= 3662 3663
imp 3664 86
all 3665
imp 3666 86
imp 3667 86
all 3668
imp 3669 86
imp 3670 744
spec 654 17 896
spec 3671 1 3672
+ 715 683
+ 114 0
+ 3675 685
= 3674 3676
imp 3677 86
all 3678
imp 3679 86
imp 3680 86
all 3681
imp 3682 86
+ 659 657
+ 1628 660
= 3684 3685
imp 3686 86
all 3687
imp 3688 86
imp 3689 86
all 3690
imp 3691 86
= 761 3663
imp 3693 86
all 3694
imp 3695 86
imp 3696 86
all 3697
imp 3698 86
imp 3692 3699
+ 656 814
+ 659 816
= 3701 3702
imp 3703 86
all 3704
imp 3705 86
imp 3706 86
all 3707
imp 3708 86
= 1353 3057
imp 3710 86
all 3711
imp 3712 86
imp 3713 86
all 3714
imp 3715 86
imp 3709 3716
all 3717
+ 656 851
+ 659 853
= 3719 3720
imp 3721 86
all 3722
imp 3723 86
imp 3724 86
all 3725
imp 3726 86
imp 3727 2515
all 3728
all 3729
spec 681 17 896
spec 3730 1 3731
spec 3718 0 3732
spec 3700 5 3733
+ 129 114
+ 3735 657
= 3736 762
imp 3737 86
all 3738
imp 3739 86
imp 3740 86
all 3741
imp 3742 86
+ 5 0
= 1 1628
add0 5
law 3746
refl 3744
law 3748
subst 3745 3744 5 3747 3749
= 3662 1345
imp 3751 86
all 3752
imp 3753 86
imp 3754 86
all 3755
imp 3756 86
imp 776 3757
= 1399 3057
imp 3759 86
all 3760
imp 3761 86
imp 3762 86
all 3763
imp 3764 86
imp 833 3765
all 3766
spec 705 17 896
spec 3767 5 3768
spec 3758 8 3769
mp 723 3770 896
subst 3757 8 8 1625 3771
subst 3743 5 3744 3750 3772
mp 3683 3734 3773
mp 3661 3673 3774
intro 3775
mp 724 896 3776
= 3674 695
imp 3778 86
all 3779
imp 3780 86
imp 3781 86
all 3782
imp 3783 86
+ 3735 660
= 3662 3785
imp 3786 86
all 3787
imp 3788 86
imp 3789 86
all 3790
imp 3791 86
imp 3743 3792
spec 3767 8 3768
spec 3793 5 3794
+ 129 0
+ 3796 660
= 3662 3797
imp 3798 86
all 3799
imp 3800 86
imp 3801 86
all 3802
imp 3803 86
imp 3699 3692
imp 3716 3709
all 3806
imp 2515 3727
all 3808
all 3809
spec 710 17 896
spec 3810 1 3811
spec 3807 0 3812
spec 3805 5 3813
imp 744 3670
spec 713 17 896
spec 3815 1 3816
mp 629 3817 896
mp 3661 3814 3818
subst 3804 8 8 1625 3819
subst 3743 3744 5 3747 3820
mp 3784 3795 3821
intro 3822
mp 725 3777 3823
intro 3824
gen 3825
gen 3826
gen 3827
mp 731 3653 3828
intro 3829
= 684 3654
imp 3831 86
all 3832
imp 3833 86
imp 3834 86
all 3835
imp 3836 86
* 114 0
+ 17 3838
= 3839 641
imp 3840 86
all 3841
imp 3842 86
spec 3835 0 896
+ 0 67
= 3538 3845
spec 3841 1 896
= 3839 1
= 17 1
= 150 1
+ 0 150
= 1 3851
= 3851 1
+ 0 2630
spec 3 2630 896
= 3851 2
refl 3845
law 3857
subst 3856 67 2630 2676 3858
subst 3853 3854 2630 3855 3859
subst 3852 3845 2630 3860 3858
subst 3850 2630 3845 3861 2676
= 1 150
refl 67
law 3864
subst 3863 67 5 896 3865
subst 3849 67 3845 3862 3866
= 3839 25
mul0 17
law 3869
refl 3538
law 3871
subst 3868 3537 0 3870 3872
subst 3848 3744 5 3747 3873
subst 3848 5 3845 3867 3874
mp 3846 3847 3875
intro 3876
mp 3843 3844 3877
intro 3878
mp 3837 896 3879
intro 3880
gen 3881
mp 651 896 3882
intro 3883
dne 3884
intro 3885
gen 3886
gen 3887
mp 714 3830 3888
intro 3889
+ 114 224
+ 3891 814
+ 114 129
+ 3893 816
= 3892 3894
imp 3895 86
all 3896
imp 3897 86
imp 3898 86
all 3899
imp 3900 86
+ 129 361
+ 3902 851
+ 129 224
+ 3904 853
= 3903 3905
imp 3906 86
all 3907
imp 3908 86
imp 3909 86
all 3910
imp 3911 86
+ 3891 2458
= 3913 3894
imp 3914 86
all 3915
imp 3916 86
spec 3910 5 896
spec 3915 1 896
= 3913 1
+ 17 669
+ 114 2610
= 3922 1
+ 17 670
+ 114 1353
= 3925 1
+ 1860 659
+ 3893 814
= 1 3928
= 3928 1
+ 659 1860
+ 3893 362
= 3932 1
+ 17 2686
+ 114 2726
+ 362 115
= 3935 3936
+ 129 8
+ 5 130
= 3938 3939
all 3940
spec 34 17 896
spec 3941 1860 3942
spec 3937 114 3943
+ 17 2740
+ 129 362
+ 114 3946
= 3947 115
refl 3945
law 3949
subst 3948 2740 2686 2744 3950
+ 3893 1
+ 114 130
= 3952 3953
+ 129 5
+ 3955 1
= 3956 3938
all 3957
spec 23 17 896
spec 3958 114 3959
spec 3954 1860 3960
subst 3933 3945 3934 3951 3961
subst 3933 3934 3927 3944 3962
= 3928 3952
refl 661
law 3965
subst 3964 660 1860 2654 3966
subst 3930 3931 3927 3963 3967
subst 3929 661 3927 3968 3966
= 3925 115
refl 3924
law 3971
subst 3970 670 2686 2749 3972
subst 3926 3934 3927 3944 3973
subst 3926 3927 661 3969 3974
= 3922 115
refl 3921
law 3977
subst 3976 669 670 896 3978
subst 3923 3924 661 3975 3979
+ 2763 656
= 1 3922
+ 17 2764
+ 114 2805
+ 2766 115
= 3984 3985
spec 3941 2763 3942
spec 3986 129 3987
subst 3976 669 2764 2824 3978
subst 3923 3983 3981 3988 3989
subst 3982 3921 3981 3990 3978
+ 656 2763
+ 3891 2766
= 3993 1
+ 17 2813
+ 224 2766
+ 114 3996
= 3997 115
refl 3995
law 3999
subst 3998 2813 2764 2818 4000
+ 3891 1
+ 114 2814
= 4002 4003
spec 3958 129 3959
spec 4004 2763 4005
subst 3994 3995 3983 4001 4006
subst 3994 3983 3981 3988 4007
= 3913 4002
refl 658
law 4010
subst 4009 657 2763 2820 4011
subst 3920 3992 3981 4008 4012
subst 3920 3981 3921 3991 4013
subst 3920 3921 661 3980 4014
mp 662 3919 4015
intro 4016
mp 3917 3918 4017
intro 4018
mp 3912 896 4019
intro 4020
gen 4021
mp 673 896 4022
intro 4023
dne 4024
mp 3901 896 4025
intro 4026
gen 4027
mp 676 896 4028
intro 4029
dne 4030
intro 4031
gen 4032
gen 4033
gen 4034
gen 4035
mp 711 3890 4036
intro 4037
= 1353 1400
imp 4039 86
all 4040
imp 4041 86
imp 4042 86
all 4043
imp 4044 86
spec 4043 1 896
= 686 684
spec 1347 5 896
+ 129 2460
= 1 4049
refl 684
law 4051
subst 4050 684 686 896 4052
mp 4047 4048 4053
intro 4054
mp 1349 4046 4055
intro 4056
mp 4045 896 4057
intro 4058
gen 4059
mp 689 896 4060
intro 4061
dne 4062
mp 1352 896 4063
intro 4064
gen 4065
mp 692 896 4066
intro 4067
dne 4068
intro 4069
gen 4070
gen 4071
gen 4072
mp 706 4038 4073
intro 4074
= 2610 817
imp 4076 86
all 4077
imp 4078 86
spec 2455 5 896
spec 4077 1 896
= 3921 3924
+ 1 2610
+ 1 1353
= 4083 4084
= 2610 1353
imp 4085 4086
+ 1 3111
= 4088 13
= 3111 5
imp 4089 4090
all 4091
spec 46 669 896
spec 4092 670 4093
spec 4087 17 4094
= 1 3925
subst 4096 3924 3927 3974 3972
subst 3930 3927 3924 4097 3968
subst 3920 661 3924 4098 896
= 1 3913
subst 4100 658 3981 4013 4011
subst 3923 3981 658 4101 3990
subst 3923 658 3924 4099 4102
mp 4082 4095 4103
mp 671 4081 4104
intro 4105
mp 4079 4080 4106
intro 4107
mp 2457 896 4108
intro 4109
gen 4110
mp 664 896 4111
intro 4112
dne 4113
mp 824 896 4114
intro 4115
gen 4116
mp 667 896 4117
intro 4118
dne 4119
intro 4120
gen 4121
gen 4122
gen 4123
gen 4124
mp 682 4075 4125
intro 4126
= 685 114
imp 4128 86
all 4129
imp 4130 86
+ 114 148
= 685 4132
imp 4133 86
all 4134
imp 4135 86
= 685 148
imp 4137 86
all 4138
imp 4139 86
= 660 3955
imp 4141 86
all 4142
imp 4143 86
= 660 129
imp 4145 86
all 4146
imp 4147 86
imp 4144 4148
imp 900 4149
= 816 18
imp 4151 86
all 4152
imp 4153 86
= 816 17
imp 4155 86
all 4156
imp 4157 86
imp 4154 4158
imp 1377 4159
all 4160
spec 638 114 896
spec 4161 17 4162
spec 4150 150 4163
= 150 150
spec 4138 5 896
refl 150
law 4167
mp 4165 4166 4168
intro 4169
mp 4140 4164 4170
= 617 640
spec 4134 1 896
= 683 1
= 1 4132
refl 640
law 4176
subst 4175 640 641 896 4177
+ 0 683
= 1 4179
= 4179 1
+ 0 547
spec 3 547 896
= 4179 2
spec 2923 1 2924
refl 641
law 4186
subst 4184 617 547 4185 4187
subst 4181 4182 547 4183 4188
subst 4180 641 547 4189 4187
subst 4174 547 641 4190 4185
subst 4174 641 640 4178 4191
mp 4172 4173 4192
intro 4193
mp 4136 4171 4194
mp 4131 896 4195
intro 4196
gen 4197
mp 644 896 4198
intro 4199
dne 4200
mp 621 896 4201
intro 4202
gen 4203
mp 647 896 4204
intro 4205
dne 4206
intro 4207
gen 4208
gen 4209
mp 655 4127 4210
intro 4211
+ 5 17
= 617 4213
imp 4214 86
all 4215
imp 4216 86
= 685 17
imp 4218 86
all 4219
imp 4220 86
= 685 18
imp 4222 86
all 4223
imp 4224 86
imp 4225 744
imp 4221 4226
= 660 17
imp 4228 86
all 4229
imp 4230 86
= 660 18
imp 4232 86
all 4233
imp 4234 86
imp 4235 900
imp 4231 4236
all 4237
spec 633 17 896
spec 4238 1 4239
spec 4227 5 4240
mp 629 4241 896
subst 744 8 13 1607 896
mp 4217 4242 4243
intro 4244
intro 4245
gen 4246
gen 4247
gen 4248
mp 639 4212 4249
intro 4250
= 685 715
imp 4252 86
all 4253
= 660 114
imp 4255 86
all 4256
imp 4257 86
+ 3735 1
= 4259 129
imp 4260 86
all 4261
imp 4262 86
= 17 0
subst 2103 17 0 896 2105
spec 89 129 896
subst 1377 0 17 4265 4266
intro 4267
= 115 0
imp 4269 86
all 4270
imp 4271 86
spec 615 17 896
+ 0 129
= 3952 4274
imp 4275 86
all 4276
imp 4277 86
+ 0 5
= 3956 4279
imp 4280 86
all 4281
imp 4282 86
= 130 0
imp 4284 86
all 4285
imp 4286 86
imp 4283 4287
+ 224 5
+ 4289 1
= 4290 18
imp 4291 86
all 4292
imp 4293 86
= 2814 17
imp 4295 86
all 4296
imp 4297 86
imp 4294 4298
all 4299
spec 168 17 896
spec 4300 0 4301
spec 4288 114 4302
= 4259 4274
imp 4304 86
all 4305
imp 4306 86
= 3952 3735
imp 4308 86
all 4309
imp 4310 86
+ 3904 1
+ 224 129
= 4312 4313
imp 4314 86
all 4315
imp 4316 86
+ 4313 1
= 4318 5
imp 4319 86
all 4320
imp 4321 86
= 4312 5
imp 4323 86
all 4324
imp 4325 86
imp 4322 4326
imp 4317 4327
+ 0 114
+ 224 361
+ 4330 1
= 4331 17
imp 4332 86
all 4333
imp 4334 86
= 4331 5
imp 4336 86
all 4337
imp 4338 86
imp 110 4339
imp 4335 4340
all 4341
spec 127 659 896
spec 4342 715 4343
spec 4328 4329 4344
= 659 715
= 3893 1
imp 4347 4326
spec 112 659 896
spec 4348 715 4349
= 1 3735
spec 2742 17 2743
refl 715
law 4353
subst 4351 715 659 4352 4354
mp 4346 4350 4355
mp 4311 4345 4356
= 130 4274
imp 4358 86
all 4359
imp 4360 86
= 4318 224
imp 4362 86
all 4363
imp 4364 86
= 2814 5
imp 4366 86
all 4367
imp 4368 86
imp 4369 4322
imp 4365 4370
+ 361 224
+ 4372 1
= 4373 17
imp 4374 86
all 4375
imp 4376 86
= 4373 5
imp 4378 86
all 4379
imp 4380 86
imp 110 4381
imp 4377 4382
all 4383
spec 127 715 896
spec 4384 114 4385
spec 4371 4329 4386
mp 4263 4387 896
= 114 4329
= 129 1
imp 4390 4369
spec 112 114 896
spec 4391 4329 4392
= 1 4274
spec 3 114 896
refl 4329
law 4396
subst 4394 4329 114 4395 4397
mp 4389 4393 4398
mp 4361 4388 4399
mp 4307 4357 4400
mp 4278 4303 4401
mp 4272 4273 4402
mp 4264 4268 4403
intro 4404
+ 657 1
= 4406 129
imp 4407 86
all 4408
imp 4409 86
= 4259 657
imp 4411 86
all 4412
imp 4413 86
= 4318 2458
imp 4415 86
all 4416
imp 4417 86
+ 2458 1
= 4419 5
imp 4420 86
all 4421
imp 4422 86
imp 4423 4322
imp 4418 4424
spec 4384 685 4385
spec 4425 114 4426
= 715 685
= 3735 1
imp 4429 4322
spec 112 715 896
spec 4430 685 4431
= 1 657
refl 685
law 4434
subst 4433 685 715 896 4435
mp 4428 4432 4436
mp 4414 4427 4437
+ 2460 1
= 4439 129
imp 4440 86
all 4441
imp 4442 86
= 4406 2460
imp 4444 86
all 4445
imp 4446 86
= 4419 2195
imp 4448 86
all 4449
imp 4450 86
+ 2195 1
= 4452 5
imp 4453 86
all 4454
imp 4455 86
imp 4456 4423
imp 4451 4457
+ 3110 1
= 4459 17
imp 4460 86
all 4461
imp 4462 86
= 4459 5
imp 4464 86
all 4465
imp 4466 86
imp 110 4467
imp 4463 4468
all 4469
spec 127 685 896
spec 4470 683 4471
spec 4458 114 4472
= 2814 224
imp 4474 86
all 4475
imp 4476 86
= 890 361
imp 4478 86
all 4479
imp 4480 86
= 4419 814
imp 4482 86
all 4483
imp 4484 86
imp 110 4485
imp 4481 4486
= 1222 448
imp 4488 86
all 4489
imp 4490 86
+ 2478 1
= 4492 851
imp 4493 86
all 4494
imp 4495 86
imp 110 4496
imp 4491 4497
all 4498
= 1227 114
imp 4500 86
all 4501
imp 4502 86
+ 3115 1
= 4504 150
imp 4505 86
all 4506
imp 4507 86
imp 110 4508
imp 4503 4509
all 4510
all 4511
spec 159 129 896
spec 4512 129 4513
spec 4499 1 4514
spec 4487 5 4515
spec 94 129 896
mp 4477 4516 4517
imp 123 86
= 8 114
imp 4520 86
all 4521
imp 4522 86
imp 4519 4523
spec 200 5 896
spec 4524 1 4525
mp 194 4526 896
mp 198 4518 4527
mp 4447 4473 4528
= 683 114
= 2460 1
imp 4531 4456
spec 112 683 896
spec 4532 114 4533
mp 4530 4534 896
mp 4443 4529 4535
mp 4410 4438 4536
mp 4263 4405 4537
mp 4258 896 4538
intro 4539
= 816 129
imp 4541 86
all 4542
imp 4543 86
spec 4542 1 896
= 1345 3735
+ 1 814
= 4547 2741
= 814 129
imp 4548 4549
+ 1 2478
= 4551 13
= 2478 5
imp 4552 4553
all 4554
spec 46 660 896
spec 4555 114 4556
spec 4550 129 4557
= 815 1
+ 2460 660
+ 2195 814
= 4561 1
* 224 25
* 361 137
= 4564 1
= 4564 816
refl 4563
law 4567
subst 4566 25 5 896 4568
subst 4565 657 3735 896 4569
= 1 4564
* 361 115
+ 2195 816
= 4572 4573
* 448 8
+ 851 853
= 4575 4576
all 4577
spec 71 224 896
spec 4578 17 4579
spec 4574 1 4580
subst 4571 4563 4560 4581 4568
subst 4562 4563 3735 4570 4582
= 815 4547
= 1 2195
refl 2460
law 4586
subst 4585 2460 129 896 4587
refl 1345
law 4589
subst 4584 129 2460 4588 4590
subst 4559 4560 3735 4583 4591
mp 4546 4558 4592
mp 4255 4545 4593
intro 4594
mp 4544 896 4595
intro 4596
gen 4597
mp 109 896 4598
intro 4599
dne 4600
mp 4258 896 4601
intro 4602
mp 194 4540 4603
intro 4604
dne 4605
mp 4258 896 4606
intro 4607
gen 4608
mp 4254 896 4609
intro 4610
dne 4611
mp 4221 896 4612
intro 4613
gen 4614
mp 620 896 4615
intro 4616
dne 4617
intro 4618
intro 4619
gen 4620
gen 4621
gen 4622
mp 634 4251 4623
intro 4624
spec 213 1 896
spec 212 0 4626
mp 614 4627 896
spec 99 1 896
mp 99 4628 4629
intro 4630
gen 4631
mp 616 4625 4632
intro 4633
imp 1711 110
imp 1684 4635
all 4636
all 4637
imp 606 4638
all 4639
imp 1758 110
imp 1744 4641
all 4642
all 4643
ind 606
imp 3849 123
spec 112 5 896
spec 4646 1 4647
= 51 1
refl 51
law 4650
subst 4649 51 1 1809 4651
subst 901 51 5 1785 4652
mp 106 4648 4653
intro 4654
intro 4655
gen 4656
gen 4657
mp 4644 4645 4658
+ 2959 1
= 4660 114
imp 4661 86
all 4662
imp 4663 86
= 130 2959
imp 4665 86
all 4666
imp 4667 86
= 2814 3139
imp 4669 86
all 4670
imp 4671 86
= 3318 5
imp 4673 86
all 4674
imp 4675 86
imp 4676 4369
imp 4672 4677
= 890 17
imp 4679 86
all 4680
imp 4681 86
= 890 5
imp 4683 86
all 4684
imp 4685 86
imp 110 4686
imp 4682 4687
all 4688
spec 127 114 896
spec 4689 362 4690
spec 4678 17 4691
= 114 362
spec 4391 362 4392
mp 4693 4694 896
mp 4668 4692 4695
= 2726 114
imp 4697 86
all 4698
imp 4699 86
= 4660 362
imp 4701 86
all 4702
imp 4703 86
= 3318 2959
imp 4705 86
all 4706
imp 4707 86
= 4660 5
imp 4709 86
all 4710
imp 4711 86
imp 4712 4676
imp 4708 4713
= 3322 17
imp 4715 86
all 4716
imp 4717 86
= 3322 5
imp 4719 86
all 4720
imp 4721 86
imp 110 4722
imp 4718 4723
all 4724
spec 127 362 896
spec 4725 1860 4726
spec 4714 17 4727
= 3318 66
imp 4729 86
all 4730
imp 4731 86
imp 1231 4732
imp 119 4733
= 2814 114
imp 4735 86
all 4736
imp 4737 86
= 4439 150
imp 4739 86
all 4740
imp 4741 86
imp 110 4742
imp 4738 4743
all 4744
all 4745
spec 159 5 896
spec 4746 1 4747
spec 157 361 4748
spec 4734 224 4749
imp 1084 123
imp 2282 4751
spec 1172 5 896
spec 4752 1 4753
mp 2258 4754 896
mp 1996 4755 896
mp 110 4750 4756
mp 1226 4757 896
mp 4704 4728 4758
= 1860 17
= 362 1
imp 4761 4712
spec 112 1860 896
spec 4762 17 4763
mp 4760 4764 2106
mp 4700 4759 4765
mp 4664 4696 4766
intro 4767
mp 1861 4768 2309
intro 4769
mp 1996 4770 2317
intro 4771
mp 1998 4772 896
mp 134 896 4773
intro 4774
gen 4775
mp 2000 2071 4776
intro 4777
dne 4778
intro 4779
mp 1861 4780 2330
intro 4781
mp 1859 4782 2338
intro 4783
mp 1864 4784 896
mp 119 896 4785
intro 4786
gen 4787
mp 1866 1976 4788
intro 4789
dne 4790
intro 4791
intro 4792
gen 4793
gen 4794
intro 4795
gen 4796
mp 4640 4659 4797
intro 4798
gen 4799
gen 4800
mp 610 4634 4801
intro 4802
imp 1829 575
all 4804
all 4805
imp 4806 1848
imp 4807 86
imp 4808 86
imp 356 4809
imp 4810 86
imp 4811 86
all 4812
imp 4813 86
imp 4814 86
all 4815
imp 4816 86
= 17 2922
imp 4818 86
imp 4817 4819
imp 4820 86
imp 4821 86
all 4822
imp 4823 86
= 114 1860
imp 4825 86
imp 1996 4826
imp 4827 86
imp 4828 86
all 4829
imp 4830 86
* 225 17
s 4832
= 7 4833
imp 4834 86
all 4835
imp 4836 86
* 1 4833
+ 4838 5
= 114 4839
imp 4840 86
all 4841
imp 4842 86
imp 4843 86
imp 4837 4844
imp 4845 86
imp 4846 86
all 4847
= 224 284
imp 4849 86
all 4850
imp 4851 86
imp 4852 86
imp 282 4853
imp 4854 86
imp 4855 86
all 4856
imp 4857 86
all 4858
spec 441 5 896
spec 4859 1 4860
spec 439 114 4861
= 129 1926
imp 4863 86
imp 1084 4864
imp 4865 86
imp 4866 86
all 4867
imp 4868 86
spec 4867 1 896
= 129 349
imp 4871 86
all 4872
imp 4873 86
imp 4874 86
imp 347 4875
imp 4876 86
= 361 284
imp 4878 86
all 4879
imp 4880 86
imp 4881 86
imp 282 4882
imp 4883 86
= 361 567
imp 4885 86
all 4886
imp 4887 86
imp 4888 86
imp 566 4889
imp 4890 86
imp 4884 4891
imp 1829 4892
all 4893
all 4894
= 171 1834
imp 4896 86
all 4897
imp 4898 86
+ 1839 17
= 129 4900
imp 4901 86
all 4902
imp 4903 86
imp 4904 86
imp 4899 4905
imp 4906 86
imp 4907 86
imp 4895 4908
imp 4909 86
imp 4910 86
imp 4877 4911
imp 4912 86
imp 4913 86
all 4914
imp 4915 86
spec 1994 17 896
* 51 17
s 4918
= 341 4919
imp 4920 86
all 4921
imp 4922 86
* 1 4919
+ 4924 51
= 114 4925
imp 4926 86
all 4927
imp 4928 86
imp 4929 86
imp 4923 4930
imp 4931 86
* 170 129
s 4933
= 7 4934
imp 4935 86
all 4936
imp 4937 86
* 1 4934
+ 4939 5
= 224 4940
imp 4941 86
all 4942
imp 4943 86
imp 4944 86
imp 4938 4945
imp 4946 86
* 365 129
s 4948
= 503 4949
imp 4950 86
all 4951
imp 4952 86
* 1 4949
+ 4954 501
= 224 4955
imp 4956 86
all 4957
imp 4958 86
imp 4959 86
imp 4953 4960
imp 4961 86
imp 4947 4962
imp 499 4963
all 4964
all 4965
imp 4966 4847
imp 4967 86
imp 4968 86
imp 4932 4969
imp 4970 86
spec 4914 5 896
mp 4932 896 896
= 385 1030
imp 4974 86
all 4975
imp 4976 86
* 245 224
s 4978
= 7 4979
imp 4980 86
all 4981
imp 4982 86
* 1 4979
+ 4984 5
= 361 4985
imp 4986 86
all 4987
imp 4988 86
imp 4989 86
imp 4983 4990
imp 4991 86
s 245
* 4993 224
s 4994
= 562 4995
imp 4996 86
all 4997
imp 4998 86
* 1 4995
+ 5000 560
= 361 5001
imp 5002 86
all 5003
imp 5004 86
imp 5005 86
imp 4999 5006
imp 5007 86
imp 4992 5008
imp 4977 5009
* 170 361
s 5011
= 7 5012
imp 5013 86
all 5014
imp 5015 86
* 1 5012
+ 5017 5
= 448 5018
imp 5019 86
all 5020
imp 5021 86
imp 5022 86
imp 5016 5023
imp 5024 86
* 365 361
s 5026
= 915 5027
imp 5028 86
all 5029
imp 5030 86
* 1 5027
+ 5032 913
= 448 5033
imp 5034 86
all 5035
imp 5036 86
imp 5037 86
imp 5031 5038
imp 5039 86
imp 5025 5040
imp 2031 5041
all 5042
spec 5043 5 896
spec 5010 1 5044
= 385 500
imp 5046 86
all 5047
imp 5048 86
= 385 5
imp 5050 86
all 5051
imp 5052 86
imp 1231 5053
imp 5049 5054
= 223 17
imp 5056 86
all 5057
imp 5058 86
= 223 5
imp 5060 86
all 5061
imp 5062 86
imp 110 5063
imp 5059 5064
all 5065
spec 127 6 896
spec 5066 361 5067
spec 5055 443 5068
mp 499 5069 896
mp 1278 5070 1305
mp 1653 5045 5071
mp 4947 5072 896
intro 5073
intro 5074
gen 5075
gen 5076
mp 4966 896 5077
mp 4846 5078 896
intro 5079
mp 4968 4973 5080
intro 5081
mp 4971 4972 5082
intro 5083
mp 4916 4917 5084
intro 5085
mp 1996 896 5086
* 1657 17
s 5088
= 364 5089
imp 5090 86
all 5091
imp 5092 86
* 1 5089
+ 5094 362
= 114 5095
imp 5096 86
all 5097
imp 5098 86
imp 5099 86
imp 5093 5100
imp 5101 86
= 223 5089
imp 5103 86
all 5104
imp 5105 86
+ 5094 129
= 114 5107
imp 5108 86
all 5109
imp 5110 86
imp 5111 86
imp 5106 5112
imp 5113 86
* 1874 114
s 5115
= 980 5116
imp 5117 86
all 5118
imp 5119 86
* 1 5116
+ 5121 224
= 129 5122
imp 5123 86
all 5124
imp 5125 86
imp 5126 86
imp 5120 5127
imp 5128 86
= 7 5116
imp 5130 86
all 5131
imp 5132 86
+ 5121 5
= 129 5134
imp 5135 86
all 5136
imp 5137 86
imp 5138 86
imp 5133 5139
imp 5140 86
imp 5141 4390
imp 5129 5142
* 2035 129
s 5144
= 171 5145
imp 5146 86
all 5147
imp 5148 86
* 1 5145
+ 5150 17
= 224 5151
imp 5152 86
all 5153
imp 5154 86
imp 5155 86
imp 5149 5156
imp 5157 86
= 7 5145
imp 5159 86
all 5160
imp 5161 86
+ 5150 5
= 224 5163
imp 5164 86
all 5165
imp 5166 86
imp 5167 86
imp 5162 5168
imp 5169 86
imp 5170 106
imp 5158 5171
all 5172
= 171 4979
imp 5174 86
all 5175
imp 5176 86
+ 4984 17
= 361 5178
imp 5179 86
all 5180
imp 5181 86
imp 5182 86
imp 5177 5183
imp 5184 86
imp 4992 106
imp 5185 5186
all 5187
all 5188
= 448 313
imp 5190 86
all 5191
imp 5192 86
imp 5193 86
imp 311 5194
imp 5195 86
= 448 325
imp 5197 86
all 5198
imp 5199 86
imp 5200 86
imp 324 5201
imp 5202 86
imp 5203 106
imp 5196 5204
all 5205
all 5206
all 5207
spec 338 17 896
spec 5208 5 5209
spec 5189 222 5210
spec 5173 114 5211
spec 5143 1860 5212
mp 5114 5213 896
= 980 225
imp 5215 86
all 5216
imp 5217 86
= 1029 443
imp 5219 86
all 5220
imp 5221 86
* 443 114
s 5223
= 7 5224
imp 5225 86
all 5226
imp 5227 86
* 1 5224
+ 5229 5
= 129 5230
imp 5231 86
all 5232
imp 5233 86
imp 5234 86
imp 5228 5235
imp 5236 86
= 451 5116
imp 5238 86
all 5239
imp 5240 86
+ 5121 449
= 129 5242
imp 5243 86
all 5244
imp 5245 86
imp 5246 86
imp 5241 5247
imp 5248 86
imp 5237 5249
imp 5222 5250
imp 1653 4963
all 5252
spec 5253 129 896
spec 5251 1 5254
spec 94 222 896
mp 5218 5255 5256
mp 4846 5257 896
mp 5102 5214 5258
mp 4825 5087 5259
intro 5260
mp 4828 4870 5261
intro 5262
mp 4869 896 5263
intro 5264
gen 5265
mp 4848 4862 5266
intro 5267
dne 5268
intro 5269
mp 483 896 896
intro 5271
intro 5272
mp 485 896 5273
intro 5274
dne 5275
mp 483 5270 5276
intro 5277
mp 467 896 896
intro 5279
intro 5280
mp 485 896 5281
intro 5282
dne 5283
mp 467 5278 5284
intro 5285
mp 486 896 896
intro 5287
intro 5288
mp 488 896 5289
intro 5290
dne 5291
mp 486 5286 5292
intro 5293
mp 356 896 896
intro 5295
intro 5296
mp 488 896 5297
intro 5298
dne 5299
mp 356 5294 5300
intro 5301
mp 489 5302 896
mp 4831 896 5303
intro 5304
gen 5305
mp 491 896 5306
intro 5307
dne 5308
mp 4824 896 5309
intro 5310
gen 5311
mp 494 896 5312
intro 5313
dne 5314
intro 5315
gen 5316
gen 5317
gen 5318
mp 558 4803 5319
intro 5320
imp 300 86
all 5322
* 307 1
+ 5324 5
= 5325 17
imp 5326 86
all 5327
imp 5328 86
imp 5329 86
imp 324 5330
imp 5331 86
imp 5332 86
all 5333
imp 5334 86
* 187 5
spec 430 5336 896
spec 5335 17 5337
imp 332 86
all 5339
imp 5340 86
spec 5339 1 896
= 5325 224
imp 5343 86
all 5344
imp 5345 86
imp 5346 86
imp 324 5347
imp 5348 86
imp 5349 332
* 170 224
s 5351
= 7 5352
imp 5353 86
all 5354
imp 5355 86
* 5352 1
+ 5357 5
= 5358 361
imp 5359 86
all 5360
imp 5361 86
imp 5362 86
imp 5356 5363
imp 5364 86
* 1 5352
+ 5366 5
= 361 5367
imp 5368 86
all 5369
imp 5370 86
imp 5371 86
imp 5356 5372
imp 5373 86
imp 5365 5374
all 5375
= 293 448
imp 5377 86
all 5378
imp 5379 86
imp 5380 86
imp 282 5381
imp 5382 86
= 448 284
imp 5384 86
all 5385
imp 5386 86
imp 5387 86
imp 282 5388
imp 5389 86
imp 5383 5390
all 5391
all 5392
spec 435 114 896
spec 5393 17 5394
spec 5376 5 5395
spec 5350 1 5396
mp 300 5397 896
mp 291 5342 5398
intro 5399
mp 5341 896 5400
intro 5401
gen 5402
mp 5323 5338 5403
intro 5404
dne 5405
gen 5406
gen 5407
gen 5408
mp 442 5321 5409
intro 5410
mp 282 896 896
intro 5412
intro 5413
mp 299 896 5414
intro 5415
dne 5416
mp 282 896 5417
mp 297 896 896
intro 5419
intro 5420
mp 299 896 5421
intro 5422
dne 5423
spec 315 1 896
= 224 1
* 307 5
+ 5427 17
= 5428 42
= 5324 312
spec 63 278 896
spec 5430 1 5431
refl 293
law 5433
subst 5429 292 283 5432 5434
= 1 5428
subst 5436 293 129 896 5434
subst 5426 293 284 5435 5437
mp 285 5425 5438
intro 5439
mp 317 896 5440
intro 5441
gen 5442
mp 296 5424 5443
intro 5444
dne 5445
mp 288 5418 5446
intro 5447
intro 5448
gen 5449
gen 5450
gen 5451
gen 5452
mp 436 5411 5453
intro 5454
= 263 170
imp 5456 86
all 5457
imp 5458 86
imp 5459 86
imp 262 5460
imp 5461 86
imp 5462 86
all 5463
imp 5464 86
imp 429 5465
all 5466
= 7 170
imp 5468 86
all 5469
imp 5470 86
* 170 1
+ 5472 5
= 5473 0
imp 5474 86
all 5475
imp 5476 86
imp 5477 86
imp 5471 5478
imp 5479 86
imp 5480 86
all 5481
imp 5482 86
ind 429
+ 55 0
= 5485 0
imp 5486 86
all 5487
imp 5488 86
imp 5489 86
imp 418 5490
imp 5491 86
spec 5481 0 896
spec 418 1 896
mp 418 896 5494
* 187 0
+ 5496 0
= 5497 0
spec 5487 0 896
* 6 0
+ 5500 0
= 5501 1
mul0 187
law 5503
add0 5496
law 5505
subst 5502 5496 0 5504 5506
mp 5498 5499 5507
intro 5508
mp 5489 5495 5509
intro 5510
mp 5492 5493 5511
intro 5512
mp 5483 5484 5513
= 7 222
imp 5515 86
all 5516
imp 5517 86
+ 233 5
= 5519 245
imp 5520 86
all 5521
imp 5522 86
imp 5523 86
imp 5518 5524
imp 5525 86
imp 5526 86
all 5527
imp 5528 86
mp 423 896 896
intro 5530
intro 5531
mp 425 896 5532
intro 5533
dne 5534
= 7 225
imp 5536 86
all 5537
imp 5538 86
* 225 1
+ 5540 5
= 5541 222
imp 5542 86
all 5543
imp 5544 86
imp 5545 86
imp 5539 5546
imp 5547 86
imp 5548 86
all 5549
imp 5550 86
= 6 245
imp 5552 86
+ 365 1
= 5554 222
imp 5555 86
all 5556
imp 5557 86
+ 233 170
= 5559 245
imp 5560 86
all 5561
imp 5562 86
imp 5563 86
imp 5558 5564
imp 5565 86
spec 5549 6 896
= 171 222
imp 5568 86
all 5569
imp 5570 86
= 170 1
imp 5572 86
+ 4993 1
= 5574 5
imp 5575 86
all 5576
imp 5577 86
imp 5573 5578
imp 5053 5579
spec 209 6 896
spec 5580 245 5581
mp 5571 5582 896
mp 5553 5583 896
mp 5558 896 5584
+ 250 6
= 5586 170
spec 5561 1 896
+ 230 170
= 5589 1
s 263
+ 230 17
s 5592
= 5593 187
refl 5591
law 5595
subst 5594 263 17 896 5596
addS 250 5
law 5598
subst 5590 5591 170 5597 5599
mp 5587 5588 5600
intro 5601
mp 5563 5585 5602
intro 5603
mp 5566 5567 5604
intro 5605
mp 5551 896 5606
intro 5607
= 414 222
imp 5609 86
all 5610
imp 5611 86
+ 233 0
= 5613 245
imp 5614 86
all 5615
imp 5616 86
imp 5617 86
imp 5612 5618
imp 5619 86
spec 5549 0 896
spec 418 114 896
mp 5612 896 5622
* 245 187
+ 5624 0
= 5625 170
spec 5615 187 896
* 222 6
+ 5628 0
= 5629 1
+ 250 245
+ 230 222
= 5632 1
+ 61 1
+ 61 170
= 5634 5635
= 1 222
= 1 170
refl 6
law 5639
subst 5638 6 245 896 5640
refl 245
law 5642
subst 5637 245 6 5641 5643
+ 55 6
refl 5645
law 5646
subst 5636 6 245 5644 5647
subst 5633 5586 170 5600 5648
mulS 245 1
law 5650
add0 5624
law 5652
subst 5630 5624 5631 5651 5653
subst 5630 5631 170 5649 5654
mp 5626 5627 5655
intro 5656
mp 5617 5623 5657
intro 5658
mp 5620 5621 5659
intro 5660
mp 5551 896 5661
intro 5662
mp 5553 5608 5663
intro 5664
dne 5665
mp 5551 896 5666
intro 5667
gen 5668
mp 422 5535 5669
intro 5670
dne 5671
intro 5672
mp 262 896 896
intro 5674
intro 5675
mp 425 896 5676
intro 5677
dne 5678
mp 262 5673 5679
mp 5529 896 5680
intro 5681
gen 5682
mp 428 896 5683
intro 5684
dne 5685
intro 5686
gen 5687
mp 5467 5514 5688
gen 5689
mp 431 5455 5690
intro 5691
imp 99 418
spec 177 0 896
spec 5693 1 5694
mp 99 5695 4629
gen 5696
mp 419 5692 5697
intro 5698
= 5 51
= 17 51
= 223 4919
imp 5702 86
all 5703
imp 5704 86
+ 4924 129
= 114 5706
imp 5707 86
all 5708
imp 5709 86
imp 5710 86
imp 5705 5711
imp 5712 86
= 7 4919
imp 5714 86
all 5715
imp 5716 86
+ 4924 5
= 114 5718
imp 5719 86
all 5720
imp 5721 86
imp 5722 86
imp 5717 5723
imp 5724 86
imp 5725 1599
imp 5713 5726
* 51 114
s 5728
= 171 5729
imp 5730 86
all 5731
imp 5732 86
* 1 5729
+ 5734 17
= 129 5735
imp 5736 86
all 5737
imp 5738 86
imp 5739 86
imp 5733 5740
imp 5741 86
= 7 5729
imp 5743 86
all 5744
imp 5745 86
+ 5734 5
= 129 5747
imp 5748 86
all 5749
imp 5750 86
imp 5751 86
imp 5746 5752
imp 5753 86
imp 5754 106
imp 5742 5755
all 5756
= 361 313
imp 5758 86
all 5759
imp 5760 86
imp 5761 86
imp 311 5762
imp 5763 86
= 361 325
imp 5765 86
all 5766
imp 5767 86
imp 5768 86
imp 324 5769
imp 5770 86
imp 5771 106
imp 5764 5772
all 5773
all 5774
all 5775
spec 338 5 896
spec 5776 1 5777
spec 336 0 5778
spec 5757 17 5779
spec 5727 51 5780
mp 397 5781 896
mp 356 5782 896
intro 5783
mp 397 896 896
intro 5785
intro 5786
mp 399 896 5787
intro 5788
dne 5789
mp 397 5784 5790
intro 5791
mp 384 896 896
intro 5793
intro 5794
mp 399 896 5795
intro 5796
dne 5797
mp 384 5792 5798
intro 5799
mp 400 896 896
intro 5801
intro 5802
mp 402 896 5803
intro 5804
dne 5805
mp 400 5800 5806
intro 5807
mp 402 896 5297
intro 5809
dne 5810
mp 356 5808 5811
intro 5812
mp 403 5813 896
mp 5701 896 5814
intro 5815
gen 5816
mp 405 896 5817
intro 5818
dne 5819
mp 5700 896 5820
intro 5821
gen 5822
mp 408 896 5823
intro 5824
dne 5825
intro 5826
gen 5827
gen 5828
mp 413 5699 5829
intro 5830
+ 5324 17
= 5832 224
imp 5833 86
all 5834
imp 5835 86
imp 5836 86
imp 311 5837
imp 5838 86
* 222 224
s 5840
= 385 5841
imp 5842 86
all 5843
imp 5844 86
* 5841 1
+ 5846 114
= 5847 361
imp 5848 86
all 5849
imp 5850 86
imp 5851 86
imp 5845 5852
imp 5853 86
= 7 5841
imp 5855 86
all 5856
imp 5857 86
+ 5846 5
= 5859 361
imp 5860 86
all 5861
imp 5862 86
imp 5863 86
imp 5858 5864
imp 5865 86
imp 5866 3849
imp 5854 5867
* 225 361
s 5869
= 171 5870
imp 5871 86
all 5872
imp 5873 86
* 5870 1
+ 5875 17
= 5876 448
imp 5877 86
all 5878
imp 5879 86
imp 5880 86
imp 5874 5881
imp 5882 86
= 7 5870
imp 5884 86
all 5885
imp 5886 86
+ 5875 5
= 5888 448
imp 5889 86
all 5890
imp 5891 86
imp 5892 86
imp 5887 5893
imp 5894 86
imp 5895 106
imp 5883 5896
all 5897
= 251 500
imp 5899 86
all 5900
imp 5901 86
imp 5902 86
imp 249 5903
imp 5904 86
= 263 500
imp 5906 86
all 5907
imp 5908 86
imp 5909 86
imp 262 5910
imp 5911 86
imp 5912 106
imp 5905 5913
all 5914
all 5915
spec 275 129 896
spec 5916 277 5917
spec 5898 5 5918
spec 5868 1 5919
* 1 5841
+ 5921 5
= 361 5922
imp 5923 86
all 5924
imp 5925 86
imp 5926 86
imp 5858 5927
imp 5928 86
imp 5929 5866
* 5012 1
+ 5931 5
= 5932 448
imp 5933 86
all 5934
imp 5935 86
imp 5936 86
imp 5016 5937
imp 5938 86
imp 5025 5939
all 5940
= 500 284
imp 5942 86
all 5943
imp 5944 86
imp 5945 86
imp 282 5946
imp 5947 86
= 293 500
imp 5949 86
all 5950
imp 5951 86
imp 5952 86
imp 282 5953
imp 5954 86
imp 5948 5955
all 5956
all 5957
spec 304 129 896
spec 5958 114 5959
spec 5941 17 5960
spec 5930 5 5961
mp 320 5962 896
mp 5839 5920 5963
spec 5930 1 5961
mp 332 5965 896
mp 5349 5964 5966
intro 5967
intro 5968
gen 5969
gen 5970
gen 5971
gen 5972
gen 5973
mp 339 5831 5974
intro 5975
mp 290 896 5414
intro 5977
dne 5978
mp 282 896 5979
mp 288 896 896
intro 5981
intro 5982
mp 290 896 5983
intro 5984
dne 5985
spec 5834 1 896
= 5428 1
= 1 224
refl 129
law 5990
subst 5989 129 284 896 5991
subst 5988 284 129 5992 5435
mp 294 5987 5993
intro 5994
mp 5836 896 5995
intro 5996
gen 5997
mp 287 5986 5998
intro 5999
dne 6000
mp 297 5980 6001
intro 6002
intro 6003
gen 6004
gen 6005
gen 6006
gen 6007
mp 305 5976 6008
intro 6009
imp 235 86
all 6011
= 114 17
= 231 5592
= 2741 3202
= 129 114
imp 6015 6016
= 2815 13
= 224 5
imp 6018 6019
all 6020
spec 46 114 896
spec 6021 17 6022
spec 6017 230 6023
+ 4832 129
= 6025 1
= 361 1
+ 5540 114
+ 4832 114
= 6028 6029
imp 4523 3849
imp 123 6031
spec 213 5 896
spec 6032 1 6033
= 385 225
imp 6035 86
all 6036
imp 6037 86
= 223 443
imp 6039 86
all 6040
imp 6041 86
+ 520 114
= 6043 361
+ 5540 129
= 6045 361
imp 6046 198
imp 6044 6047
imp 6042 6048
= 980 932
imp 6050 86
all 6051
imp 6052 86
+ 1833 129
= 6054 448
* 443 1
+ 6056 224
= 6057 448
imp 6058 198
imp 6055 6059
imp 6053 6060
all 6061
= 1029 1030
imp 6063 86
all 6064
imp 6065 86
+ 933 224
= 6067 500
* 932 1
+ 6069 17
= 6070 500
imp 6071 198
imp 6068 6072
imp 6066 6073
all 6074
all 6075
= 223 1115
imp 6077 86
all 6078
imp 6079 86
+ 1031 114
= 6081 559
* 1030 1
+ 6083 17
= 6084 559
imp 6085 198
imp 6082 6086
imp 6080 6087
all 6088
all 6089
all 6090
= 231 912
= 234 912
imp 6093 198
imp 6092 6094
imp 229 6095
all 6096
all 6097
all 6098
all 6099
spec 243 224 896
spec 6100 129 6101
spec 6091 17 6102
spec 6076 114 6103
spec 6062 1 6104
spec 6049 5 6105
mp 6038 6106 896
mp 235 6107 896
mp 232 6108 896
mp 110 6034 6109
= 980 443
imp 6111 86
all 6112
imp 6113 86
= 6025 361
= 6028 361
imp 6116 4523
imp 6115 6117
imp 6114 6118
= 1029 932
imp 6120 86
all 6121
imp 6122 86
+ 1833 224
= 6124 448
+ 6056 129
= 6126 448
imp 6127 198
imp 6125 6128
imp 6123 6129
all 6130
= 1270 1030
imp 6132 86
all 6133
imp 6134 86
+ 933 361
= 6136 500
imp 6137 6072
imp 6135 6138
all 6139
all 6140
spec 6091 114 6102
spec 6141 17 6142
spec 6131 5 6143
spec 6119 1 6144
mp 229 6145 896
mp 232 6146 896
mp 235 6147 896
mp 198 6110 6148
subst 1764 5 1 6149 1784
subst 901 1 5 6150 1329
refl 5592
law 6152
subst 6030 5 1 6151 6153
= 1 6043
refl 234
law 6156
subst 6155 234 224 896 6157
subst 6027 234 5592 6154 6158
subst 6026 224 5592 6159 896
mp 6014 6024 6160
mp 6013 896 6161
intro 6162
gen 6163
mp 6012 896 6164
intro 6165
dne 6166
mp 37 896 6167
intro 6168
gen 6169
mp 254 896 6170
intro 6171
dne 6172
intro 6173
mp 267 896 896
intro 6175
intro 6176
mp 269 896 6177
intro 6178
dne 6179
mp 267 6174 6180
intro 6181
mp 269 896 5676
intro 6183
dne 6184
mp 262 6182 6185
intro 6186
mp 270 6187 896
intro 6188
mp 255 896 896
intro 6190
intro 6191
mp 257 896 6192
intro 6193
dne 6194
mp 255 6189 6195
intro 6196
mp 249 896 896
intro 6198
intro 6199
mp 257 896 6200
intro 6201
dne 6202
mp 249 6197 6203
intro 6204
mp 258 6205 896
intro 6206
intro 6207
gen 6208
gen 6209
gen 6210
gen 6211
mp 276 6010 6212
intro 6213
s 6025
+ 6215 1
= 6216 6025
imp 6217 86
all 6218
imp 6219 86
spec 183 231 896
+ 6043 1
= 6222 6025
imp 6223 86
all 6224
imp 6225 86
= 6216 6043
imp 6227 86
all 6228
imp 6229 86
+ 5223 224
s 6231
+ 6232 1
* 443 17
+ 6234 129
= 6233 6235
imp 6236 86
all 6237
imp 6238 86
+ 6235 1
= 6240 5
imp 6241 86
all 6242
imp 6243 86
= 6233 5
imp 6245 86
all 6246
imp 6247 86
imp 6244 6248
imp 6239 6249
* 932 129
+ 6251 361
s 6252
+ 6253 1
= 6254 17
imp 6255 86
all 6256
imp 6257 86
= 6254 5
imp 6259 86
all 6260
imp 6261 86
imp 110 6262
imp 6258 6263
all 6264
s 231
spec 127 6266 896
spec 6265 234 6267
spec 6250 231 6268
+ 4832 225
+ 6270 1
= 6271 6043
imp 6272 86
all 6273
imp 6274 86
= 6216 6270
imp 6276 86
all 6277
imp 6278 86
+ 5223 443
= 6233 6280
imp 6281 86
all 6282
imp 6283 86
+ 6280 1
= 6285 5
imp 6286 86
all 6287
imp 6288 86
imp 6289 6248
imp 6284 6290
spec 6265 5632 6267
spec 6291 234 6292
+ 4832 222
+ 6294 1
= 6295 6270
imp 6296 86
all 6297
imp 6298 86
= 6216 6294
imp 6300 86
all 6301
imp 6302 86
+ 5223 225
= 6233 6304
imp 6305 86
all 6306
imp 6307 86
+ 6304 1
= 6309 5
imp 6310 86
all 6311
imp 6312 86
imp 6313 6248
imp 6308 6314
+ 230 245
spec 6265 6316 6267
spec 6315 5632 6317
= 6266 6316
= 6215 1
imp 6320 6248
spec 112 6266 896
spec 6321 6316 6322
= 1 6294
addS 230 114
law 6325
refl 6316
law 6327
subst 6324 6316 6266 6326 6328
mp 6319 6323 6329
mp 6303 6318 6330
+ 4832 1
= 6332 4832
imp 6333 86
all 6334
imp 6335 86
+ 5223 1
= 6337 5223
imp 6338 86
all 6339
imp 6340 86
= 980 5
imp 6342 86
all 6343
imp 6344 86
+ 5223 5
= 6309 6346
imp 6347 86
all 6348
imp 6349 86
imp 6345 6350
imp 6341 6351
+ 6251 1
= 6353 6251
imp 6354 86
all 6355
imp 6356 86
+ 6251 17
+ 6358 1
+ 6251 5
= 6359 6360
imp 6361 86
all 6362
imp 6363 86
imp 110 6364
imp 6357 6365
all 6366
* 1030 224
+ 6368 1
= 6369 114
imp 6370 86
all 6371
imp 6372 86
+ 6368 17
+ 6374 1
= 6375 137
imp 6376 86
all 6377
imp 6378 86
imp 110 6379
imp 6373 6380
all 6381
all 6382
spec 146 230 896
spec 6383 230 6384
spec 6367 245 6385
spec 6352 222 6386
spec 94 230 896
mp 6336 6387 6388
mp 229 6389 896
mp 6299 6331 6390
mp 6279 6293 6391
+ 520 1
= 6393 6043
imp 6394 86
all 6395
imp 6396 86
= 6271 520
imp 6398 86
all 6399
imp 6400 86
= 6285 6234
imp 6402 86
all 6403
imp 6404 86
+ 6234 1
= 6406 5
imp 6407 86
all 6408
imp 6409 86
imp 6410 6289
imp 6405 6411
+ 6251 932
+ 6413 1
= 6414 17
imp 6415 86
all 6416
imp 6417 86
= 6414 5
imp 6419 86
all 6420
imp 6421 86
imp 110 6422
imp 6418 6423
all 6424
spec 127 5632 896
spec 6425 233 6426
spec 6412 234 6427
* 225 170
+ 6429 1
= 6430 520
imp 6431 86
all 6432
imp 6433 86
= 6271 6429
imp 6435 86
all 6436
imp 6437 86
* 443 245
= 6285 6439
imp 6440 86
all 6441
imp 6442 86
+ 6439 1
= 6444 5
imp 6445 86
all 6446
imp 6447 86
imp 6448 6289
imp 6443 6449
spec 6425 5628 6426
spec 6450 233 6451
= 5632 5628
= 6270 1
imp 6454 6289
spec 112 5632 896
spec 6455 5628 6456
= 1 6429
mulS 222 5
law 6459
refl 5628
law 6461
subst 6458 5628 5632 6460 6462
mp 6453 6457 6463
mp 6438 6452 6464
= 6444 1833
imp 6466 86
all 6467
imp 6468 86
imp 5053 6469
imp 5222 6470
= 1270 932
imp 6472 86
all 6473
imp 6474 86
* 932 17
+ 6476 1
= 6477 933
imp 6478 86
all 6479
imp 6480 86
imp 110 6481
imp 6475 6482
all 6483
= 1283 114
imp 6485 86
all 6486
imp 6487 86
* 1030 17
+ 6489 1
= 6490 150
imp 6491 86
all 6492
imp 6493 86
imp 110 6494
imp 6488 6495
all 6496
all 6497
spec 159 222 896
spec 6498 222 6499
spec 6484 6 6500
spec 6471 1 6501
mp 5218 6502 5256
mp 206 6503 896
mp 6434 6465 6504
mp 6401 6428 6505
= 234 234
spec 6395 17 896
mp 6507 6508 6157
intro 6509
mp 6397 6506 6510
mp 6275 6392 6511
mp 6230 6269 6512
= 234 231
= 6043 1
imp 6515 6244
spec 112 234 896
spec 6516 231 6517
= 1 6025
refl 231
law 6520
subst 6519 231 224 896 6521
subst 6515 224 231 6522 896
mp 6514 6518 6523
mp 6226 6513 6524
mp 6220 6221 6525
intro 6526
imp 198 86
spec 220 1 896
spec 219 5 6529
mp 6528 6530 896
mp 206 6527 6531
intro 6532
dne 6533
intro 6534
intro 6535
intro 6536
gen 6537
gen 6538
gen 6539
gen 6540
gen 6541
gen 6542
mp 244 6214 6543
intro 6544
imp 901 86
spec 209 1 896
spec 208 5 6547
mp 198 6548 4527
subst 901 1 5 896 1329
mp 106 4648 6550
mp 110 896 6551
intro 6552
mp 6546 6549 6553
intro 6554
gen 6555
gen 6556
mp 221 6545 6557
intro 6558
= 171 17
imp 6560 86
all 6561
imp 6562 86
spec 183 5 896
= 385 17
imp 6565 86
all 6566
imp 6567 86
imp 110 5053
imp 6568 6569
spec 5066 1 5067
spec 6570 5 6571
imp 3849 86
imp 6573 5053
imp 123 6574
spec 209 5 896
spec 6575 1 6576
mp 110 6577 896
mp 202 6578 896
mp 206 6572 6579
mp 198 6580 896
mp 6563 6564 6581
intro 6582
dne 6583
intro 6584
intro 6585
gen 6586
gen 6587
mp 214 6559 6588
intro 6589
spec 192 1 896
mp 186 6591 896
= 223 114
imp 6593 86
all 6594
imp 6595 86
spec 6594 1 896
+ 222 5
= 6598 1
= 1 135
refl 137
law 6601
subst 6600 137 17 896 6602
subst 2103 17 137 6603 2105
= 6598 130
subst 1764 5 187 896 1784
+ 51 3202
+ 114 187
+ 129 6
= 1 6609
= 6609 1
+ 114 414
+ 51 5
+ 129 6613
= 6614 1
+ 51 115
+ 51 3955
= 6617 414
spec 2742 1 2743
refl 6616
law 6620
subst 6618 115 3202 6619 6621
+ 129 414
+ 51 130
= 6623 6624
+ 224 8
+ 5 2814
= 6626 6627
all 6628
spec 34 114 896
spec 6629 51 6630
spec 6625 1 6631
subst 6615 6616 6607 6622 6632
= 6609 130
= 6 1
+ 1 51
spec 15 1 896
spec 14 51 6637
+ 5 51
= 1 6639
= 6639 1
+ 1 0
s 6642
s 3744
= 6644 187
add0 1
law 6646
refl 6643
law 6648
subst 6645 6642 1 6647 6649
addS 1 0
law 6651
subst 6641 6643 187 6650 6652
refl 6636
law 6654
subst 6640 6636 187 6653 6655
subst 6635 6636 414 6638 6656
refl 6608
law 6658
subst 6634 187 414 6657 6659
subst 6611 6612 6607 6633 6660
subst 6610 6608 6607 6661 6659
+ 51 114
+ 6663 1
+ 51 129
+ 6665 5
= 6666 1
+ 6665 1
= 6668 6624
+ 6613 1
+ 51 8
= 6670 6671
all 6672
spec 23 51 896
spec 6673 114 6674
spec 6669 1 6675
subst 6667 6616 6607 6622 6676
= 6598 13
= 222 1
+ 114 51
spec 2742 51 2743
+ 129 51
= 1 6682
= 6682 1
s 3675
s 3796
= 6686 187
add0 114
law 6688
refl 6685
law 6690
subst 6687 3675 114 6689 6691
addS 114 0
law 6693
subst 6684 6685 245 6692 6694
refl 6680
law 6696
subst 6683 6680 245 6695 6697
subst 6679 6680 6663 6681 6698
refl 385
law 6700
subst 6678 245 6663 6699 6701
subst 6599 6664 6607 6677 6702
subst 6599 6607 6608 6662 6703
subst 6605 187 5 6606 6704
subst 6599 137 17 6604 6705
mp 6565 6597 6706
intro 6707
mp 6596 896 6708
intro 6709
gen 6710
mp 190 6592 6711
intro 6712
dne 6713
mp 6568 896 6714
intro 6715
= 114 115
subst 901 1 0 896 1329
= 1 3675
refl 1628
law 6720
subst 6719 1628 17 1630 6721
subst 6717 0 1 6718 6722
subst 1599 25 5 896 6723
mp 37 896 6724
intro 6725
dne 6726
mp 6568 896 6727
intro 6728
mp 186 6716 6729
intro 6730
dne 6731
mp 6568 896 6732
intro 6733
gen 6734
mp 109 896 6735
intro 6736
dne 6737
intro 6738
intro 6739
gen 6740
gen 6741
mp 210 6590 6742
intro 6743
imp 206 86
= 8 170
imp 6746 86
all 6747
imp 6748 86
imp 6745 6749
all 6750
imp 200 6751
all 6752
imp 99 86
imp 6754 614
all 6755
ind 200
mp 99 896 4629
intro 6758
dne 6759
intro 6760
gen 6761
mp 6756 6757 6762
= 25 245
imp 6764 86
all 6765
imp 6766 86
= 8 222
imp 6768 86
all 6769
imp 6770 86
spec 177 1 896
spec 176 17 6772
spec 3570 1 896
= 223 6
imp 6775 86
all 6776
imp 6777 86
imp 1088 6778
spec 177 17 896
spec 6779 1 6780
mp 123 6781 896
subst 5063 187 5 6606 6782
mp 6568 896 6783
intro 6784
mp 4519 6774 6785
mp 4523 6773 6786
subst 6771 187 5 6606 6787
mp 6767 896 6788
intro 6789
gen 6790
mp 190 6592 6791
intro 6792
dne 6793
mp 6749 896 6794
intro 6795
= 8 245
imp 6797 86
all 6798
imp 6799 86
spec 99 6 896
subst 6800 0 1 6718 6801
mp 6749 896 6802
intro 6803
mp 186 6796 6804
intro 6805
dne 6806
intro 6807
gen 6808
intro 6809
gen 6810
mp 6753 6763 6811
mp 201 6744 6812
intro 6813
= 187 0
imp 6815 86
= 6 187
imp 6817 86
all 6818
imp 6819 86
imp 6816 6820
imp 192 6821
all 6822
= 0 0
imp 6824 86
= 0 187
imp 6826 86
all 6827
imp 6828 86
imp 6825 6829
ind 192
refl 0
law 6832
mp 6824 896 6833
intro 6834
dne 6835
intro 6836
mp 6830 6831 6837
= 187 187
spec 6818 1 896
refl 187
law 6841
mp 6839 6840 6842
intro 6843
intro 6844
intro 6845
gen 6846
mp 6823 6838 6847
mp 193 6814 6848
intro 6849
nz 1
law 6851
+ 5 187
= 6853 3744
+ 1 6
= 6855 6642
= 6 0
imp 6856 6857
+ 1 170
= 6859 13
= 170 5
imp 6860 6861
all 6862
spec 46 187 896
spec 6863 0 6864
spec 6858 5 6865
+ 17 6
= 6867 1
+ 170 5
= 6869 1
subst 6870 5 3744 3750 896
+ 51 13
= 1 6869
+ 51 17
+ 6874 5
= 6875 1
+ 51 18
= 6877 414
refl 6671
law 6879
subst 6878 8 13 1607 6880
+ 6874 1
+ 51 25
= 6882 6883
spec 6673 5 6674
spec 6884 1 6885
subst 6876 6671 6872 6881 6886
= 6869 13
spec 1605 51 1606
+ 17 51
= 1 6890
= 6890 1
s 1628
= 6893 187
refl 6644
law 6895
subst 6894 3744 5 3747 6896
addS 5 0
law 6898
subst 6892 6644 6 6897 6899
refl 6639
law 6901
subst 6891 6639 6 6900 6902
subst 5572 6639 6613 6889 6903
refl 7
law 6905
subst 6888 6 6613 6904 6906
subst 6870 6670 6872 6887 6907
subst 6873 7 6872 6908 6906
+ 5 414
+ 17 6613
= 6911 1
+ 17 414
= 6913 6883
+ 114 8
+ 5 115
= 6915 6916
all 6917
spec 34 5 896
spec 6918 51 6919
spec 6914 1 6920
subst 6912 6671 6872 6881 6921
= 6867 25
refl 6853
law 6924
subst 6923 187 414 6657 6925
subst 6868 6910 6872 6922 6926
subst 6868 6872 7 6909 6927
subst 6868 7 3744 6871 6928
mp 6854 6866 6929
mp 6815 6852 6930
mp 86 896 6931
intro 6932
gen 6933
mp 181 896 6934
intro 6935
dne 6936
intro 6937
gen 6938
mp 184 6850 6939
intro 6940
= 385 170
imp 6942 86
all 6943
imp 6944 86
spec 6943 1 896
+ 245 5
= 6947 187
subst 3628 25 5 896 3637
subst 1764 5 25 6949 1784
= 6947 1
+ 51 42
s 25
s 137
= 1 6954
= 6954 1
+ 42 51
+ 3167 51
= 6958 1
+ 1 6874
= 6910 6671
spec 34 1 896
spec 33 51 6962
spec 6961 17 6963
+ 1 6890
+ 5 6680
= 6966 8
spec 3203 51 3204
refl 6965
law 6969
subst 6967 6890 6874 6968 6970
+ 3167 1
= 6972 6916
spec 23 1 896
spec 22 17 6974
spec 6973 51 6975
subst 6959 6965 6960 6971 6976
subst 6959 6960 6952 6964 6977
s 42
= 1 6958
+ 42 0
s 6981
+ 3167 0
s 6983
= 6984 187
add0 42
law 6986
refl 6982
law 6988
subst 6985 6981 42 6987 6989
addS 42 0
law 6991
subst 6959 6982 6979 6990 6992
refl 6957
law 6994
subst 6980 6957 6979 6993 6995
= 6954 187
refl 6953
law 6998
subst 6997 25 42 3205 6999
subst 6956 6979 6957 6996 7000
subst 6956 6957 6952 6978 7001
subst 6955 6953 6952 7002 6999
+ 6663 5
= 7004 1
+ 51 137
= 7006 414
refl 6883
law 7008
subst 7007 25 42 3205 7009
= 6664 6616
spec 6673 17 6674
spec 7011 1 7012
subst 7005 6883 6952 7010 7013
= 6947 13
= 245 1
= 1 6680
= 6680 1
= 6685 187
refl 6893
law 7020
subst 7019 1628 17 1630 7021
addS 17 0
law 7023
subst 7018 6893 170 7022 7024
refl 6890
law 7026
subst 7017 6890 170 7025 7027
subst 7016 6890 6874 6968 7028
refl 171
law 7030
subst 7015 170 6874 7029 7031
subst 6951 6882 6952 7014 7032
subst 6951 6952 6953 7003 7033
subst 6948 25 5 6950 7034
mp 172 6946 7035
intro 7036
mp 6945 896 7037
intro 7038
gen 7039
mp 109 896 7040
intro 7041
dne 7042
intro 7043
gen 7044
gen 7045
mp 178 6941 7046
intro 7047
spec 132 1 896
+ 115 5
= 7050 18
= 3956 115
= 3955 114
imp 7052 7053
+ 3591 1
= 7055 8
= 3591 5
imp 7056 7057
all 7058
spec 40 115 896
spec 7059 17 7060
spec 7054 5 7061
+ 3955 17
= 7063 1
+ 1 3167
+ 135 5
= 1 7066
= 7066 1
+ 656 5
= 7069 1
+ 5 3202
spec 6918 1 6919
spec 32 114 7072
+ 17 3955
= 7074 25
refl 6916
law 7076
subst 7075 115 3202 6619 7077
+ 656 1
+ 17 130
= 7079 7080
= 161 6915
all 7082
spec 23 5 896
spec 7083 114 7084
spec 7081 1 7085
subst 7070 6916 7071 7078 7086
subst 7070 7071 7065 7073 7087
= 7066 13
refl 161
law 7090
subst 7089 137 3167 3490 7091
subst 7068 6972 7065 7088 7092
subst 7067 161 7065 7093 7091
+ 3202 5
+ 5 129
+ 7096 17
= 7097 1
+ 1 137
+ 5 135
= 7100 8
refl 7099
law 7102
subst 7101 137 3167 3490 7103
+ 7096 1
= 7105 3939
spec 22 114 6974
spec 7106 5 7107
subst 7098 7099 7065 7104 7108
= 7063 42
refl 7050
law 7111
subst 7110 115 3202 6619 7112
subst 7064 7095 7065 7109 7113
subst 7064 7065 161 7094 7114
subst 7064 161 18 896 7115
mp 7051 7062 7116
mp 116 7049 7117
intro 7118
mp 134 896 7119
intro 7120
gen 7121
mp 164 896 7122
intro 7123
dne 7124
intro 7125
gen 7126
gen 7127
gen 7128
mp 169 7048 7129
intro 7130
+ 834 1
= 7132 148
imp 7133 86
all 7134
imp 7135 86
+ 2378 1
= 7137 834
imp 7138 86
all 7139
imp 7140 86
+ 2632 685
+ 834 7142
= 7143 148
spec 7139 7142 896
+ 798 61
+ 2378 7146
= 7147 547
+ 361 17
= 1 7149
refl 4289
law 7151
subst 7150 4289 129 896 7152
subst 5989 129 4289 7153 5991
* 7149 5
+ 798 7155
+ 2378 7156
* 7149 1
= 7157 7158
= 1 3955
refl 115
law 7161
subst 7160 115 17 896 7162
subst 2103 17 115 7163 2105
= 7157 1
+ 2632 2573
+ 1860 7166
+ 61 7167
* 4289 115
* 7149 3955
= 1 7170
= 7170 1
+ 5 224
* 7173 3202
+ 17 361
* 7175 7096
= 7176 1
+ 61 2632
+ 1860 2573
+ 7178 7179
+ 2777 798
+ 362 2584
+ 7181 7182
= 7183 1
+ 2632 7179
+ 61 7185
+ 798 7182
+ 2777 7187
+ 2777 1
= 7188 7189
+ 798 2726
+ 798 1
+ 362 7192
= 7191 7193
+ 2573 8
+ 5 2829
= 7195 7196
all 7197
spec 34 2632 896
spec 7198 1860 7199
spec 7194 2573 7200
refl 7186
law 7202
subst 7190 7185 7167 7201 7203
+ 7181 1
+ 2777 7192
= 7205 7206
+ 800 5
+ 7208 1
+ 800 8
= 7209 7210
all 7211
spec 23 61 896
spec 7212 2632 7213
spec 7207 7179 7214
subst 7184 7186 7168 7204 7215
* 5 3202
* 224 3202
+ 7217 7218
* 17 7096
* 361 7096
+ 7220 7221
= 7222 1
+ 7178 7218
+ 7181 7221
= 7225 7205
= 7221 1
+ 660 834
+ 814 2378
= 7229 1
+ 1860 834
+ 362 2378
= 7232 2726
spec 2638 114 2639
refl 7231
law 7235
subst 7233 834 2573 7234 7236
+ 1 2378
= 7229 7238
refl 7228
law 7240
subst 7239 660 1860 2654 7241
subst 7230 7231 7179 7237 7242
* 361 8
+ 814 816
= 7244 7245
spec 4578 1 4579
spec 7246 114 7247
subst 7227 7228 7179 7243 7248
refl 7224
law 7250
subst 7226 7218 7179 7249 7251
+ 1 7221
= 7222 7253
= 7220 1
+ 56 2632
+ 66 798
+ 1 798
= 7257 7258
= 67 2630
spec 63 5 896
spec 7260 1 7261
refl 7256
law 7263
subst 7259 56 61 7262 7264
* 114 8
+ 150 617
= 7266 7267
all 7268
spec 71 5 896
spec 7269 1 7270
spec 69 114 7271
subst 7255 7256 7178 7265 7272
refl 7219
law 7274
subst 7254 7217 7178 7273 7275
subst 7223 7224 7180 7252 7276
* 7175 1
+ 67 816
= 7278 7279
* 137 1
+ 617 56
= 7281 7282
all 7283
spec 77 5 896
spec 7284 224 7285
spec 7280 3202 7286
subst 7177 7219 7180 7277 7287
subst 7177 7180 7168 7216 7288
* 7173 115
* 7175 3955
= 7291 7278
refl 7290
law 7293
subst 7292 115 3202 6619 7294
* 1 3955
= 7170 7296
spec 3274 5 3275
refl 7169
law 7299
subst 7297 4289 7173 7298 7300
subst 7172 7290 7174 7295 7301
subst 7172 7174 7168 7289 7302
subst 7171 7169 7168 7303 7300
+ 1860 2632
+ 61 7305
+ 2573 7306
+ 362 798
+ 2777 7308
+ 2584 7309
= 7310 1
+ 2573 7305
+ 61 7312
+ 2584 7308
+ 2777 7314
= 7315 7189
= 7314 1
+ 2573 2632
+ 1860 7318
+ 2584 798
+ 362 7320
= 7321 2726
+ 2584 1
+ 1 2584
= 7323 7324
spec 15 2573 896
spec 7325 2632 7326
refl 7319
law 7328
subst 7322 7318 7166 7327 7329
+ 2584 2726
+ 362 7323
= 7331 7332
* 224 448
+ 7334 8
+ 7334 1
+ 5 7336
= 7335 7337
all 7338
spec 34 2573 896
spec 7339 1860 7340
spec 7333 2632 7341
subst 7317 7319 7167 7330 7342
refl 7313
law 7344
subst 7316 7312 7167 7343 7345
+ 2584 7189
+ 2777 7323
= 7347 7348
spec 7339 61 7340
spec 7349 7305 7350
subst 7311 7313 7168 7346 7351
* 4289 1
+ 2632 7353
+ 2573 7354
+ 2584 7156
= 7356 7323
= 7156 1
+ 61 1860
+ 2632 7359
+ 2777 362
+ 798 7361
= 7362 1
+ 2632 1860
+ 61 7364
+ 798 362
+ 2777 7366
= 7367 7189
= 7192 7258
spec 15 2632 896
spec 7369 1860 7370
refl 7365
law 7372
subst 7368 7364 7305 7371 7373
+ 798 7189
= 7375 7206
spec 7198 61 7199
spec 7376 1860 7377
subst 7363 7365 7306 7374 7378
= 7156 7192
= 7155 1
* 7173 1
* 7175 5
= 7383 1
+ 56 660
+ 66 814
= 7386 1
+ 61 660
+ 2777 814
= 7389 7189
refl 7388
law 7391
subst 7390 660 1860 2654 7392
= 7386 4547
refl 7385
law 7395
subst 7394 56 61 7262 7396
subst 7387 7388 7359 7393 7397
spec 7280 1 7286
subst 7384 7385 7359 7398 7399
= 7155 61
refl 7353
law 7402
subst 7401 4289 7173 7298 7403
subst 7381 7382 7359 7400 7404
refl 7354
law 7406
subst 7380 7353 7359 7405 7407
subst 7358 7360 7306 7379 7408
refl 7355
law 7410
subst 7357 7354 7306 7409 7411
+ 1 7156
= 7157 7413
+ 834 7354
refl 7415
law 7416
subst 7414 834 2573 7234 7417
subst 7165 7355 7307 7412 7418
subst 7165 7307 7168 7352 7419
subst 7165 7168 7169 7304 7420
subst 7159 115 17 7164 7421
subst 7148 4289 129 7154 7422
mp 7144 7145 7423
intro 7424
mp 7141 896 7425
intro 7426
gen 7427
mp 118 896 7428
intro 7429
dne 7430
mp 7136 896 7431
intro 7432
gen 7433
mp 133 896 7434
intro 7435
dne 7436
intro 7437
intro 7438
gen 7439
gen 7440
gen 7441
gen 7442
mp 160 7131 7443
intro 7444
+ 1498 1
= 7446 135
imp 7447 86
all 7448
imp 7449 86
+ 361 129
+ 7451 1
= 7452 1498
imp 7453 86
all 7454
imp 7455 86
+ 1498 8
= 7457 135
spec 7454 8 896
+ 7451 18
= 7460 3202
+ 7149 1
= 7460 7462
= 7460 1
+ 5 3891
+ 1 7465
+ 4289 115
+ 7149 3955
= 1 7468
= 7468 1
+ 7173 3202
+ 7175 7096
= 7472 1
+ 1 3891
+ 5 7474
spec 32 3891 7072
+ 224 3202
+ 5 7477
+ 361 7096
+ 17 7479
= 7480 25
= 7479 1
+ 1 1498
+ 5 7451
= 7484 8
spec 3274 114 3275
refl 7483
law 7487
subst 7485 1498 3891 7486 7488
+ 448 8
+ 5 1222
= 7490 7491
all 7492
spec 34 224 896
spec 7493 1 7494
spec 3158 114 7495
subst 7482 7483 7474 7489 7496
refl 7478
law 7498
subst 7481 7477 7474 7497 7499
+ 7175 1
+ 17 890
= 7501 7502
spec 7083 224 7084
spec 7503 3202 7504
subst 7473 7478 7475 7500 7505
subst 7473 7475 7466 7476 7506
+ 7173 115
+ 7175 3955
= 7509 7501
refl 7508
law 7511
subst 7510 115 3202 6619 7512
+ 1 3955
= 7468 7514
refl 7467
law 7516
subst 7515 4289 7173 7298 7517
subst 7470 7508 7471 7513 7518
subst 7470 7471 7466 7507 7519
subst 7469 7467 7466 7520 7517
+ 3891 13
+ 3902 4213
= 7523 1
+ 1 7173
+ 114 7525
+ 5 7175
+ 129 7527
= 7528 1
+ 114 7173
+ 1 7530
+ 129 7175
+ 5 7532
= 7533 8
+ 129 25
= 7535 7080
spec 6629 5 6630
spec 7536 224 7537
refl 7531
law 7539
subst 7534 7530 7465 7538 7540
spec 6629 1 6630
spec 3940 7173 7542
subst 7529 7531 7466 7541 7543
+ 224 13
+ 114 7545
+ 361 4213
+ 129 7547
= 7548 130
= 7547 1
+ 1 4289
+ 5 7149
= 7552 8
refl 7551
law 7554
subst 7553 4289 7173 7298 7555
spec 3158 5 7495
subst 7550 7551 7525 7556 7557
refl 7546
law 7559
subst 7549 7545 7525 7558 7560
+ 3902 1
+ 129 890
= 7562 7563
= 4290 6626
all 7565
spec 23 114 896
spec 7566 224 7567
spec 7564 13 7568
subst 7524 7546 7526 7561 7569
subst 7524 7526 7466 7544 7570
+ 3891 8
+ 3902 18
= 7573 7562
refl 7572
law 7575
subst 7574 8 13 1607 7576
+ 1 18
= 7460 7578
refl 7457
law 7580
subst 7579 1498 3891 7486 7581
subst 7464 7572 7522 7577 7582
subst 7464 7522 7466 7571 7583
subst 7464 7466 7467 7521 7584
subst 7463 115 17 7164 7585
subst 7461 4289 129 7154 7586
mp 7458 7459 7587
intro 7588
mp 7456 896 7589
intro 7590
gen 7591
mp 118 896 7592
intro 7593
dne 7594
mp 7450 896 7595
intro 7596
gen 7597
mp 133 896 7598
intro 7599
dne 7600
intro 7601
intro 7602
gen 7603
gen 7604
gen 7605
gen 7606
mp 147 7445 7607
intro 7608
= 3938 17
spec 4736 8 896
+ 224 18
= 7612 1
= 7612 13
= 1 3591
refl 3955
law 7616
subst 7615 3955 114 896 7617
subst 2090 114 3955 7618 2092
+ 1 7096
+ 3591 5
= 1 7621
= 7621 1
+ 17 224
+ 7624 5
= 7625 1
+ 5 2741
spec 32 129 7072
+ 17 4289
= 7629 25
spec 2816 1 2817
refl 3939
law 7632
subst 7630 130 2741 7631 7633
+ 7624 1
+ 17 2814
= 7635 7636
spec 7083 129 7084
spec 7637 1 7638
subst 7626 3939 7627 7634 7639
subst 7626 7627 7620 7628 7640
= 7621 13
spec 2816 5 2817
refl 3956
law 7644
subst 7642 3955 7096 7643 7645
subst 7623 7105 7620 7641 7646
subst 7622 3956 7620 7647 7645
+ 129 13
+ 224 4213
= 7650 1
+ 5 3591
= 7652 8
refl 7514
law 7654
subst 7653 3955 7096 7643 7655
spec 3159 1 3160
spec 6628 5 7657
subst 7651 7514 7620 7656 7658
= 7612 2814
refl 3938
law 7661
subst 7660 8 13 1607 7662
subst 7613 7649 7620 7659 7663
subst 7613 7620 3956 7648 7664
subst 7614 3955 114 7619 7665
subst 7613 115 17 7164 7666
mp 7610 7611 7667
intro 7668
mp 4738 896 7669
intro 7670
gen 7671
mp 118 896 7672
intro 7673
dne 7674
mp 1364 896 7675
intro 7676
gen 7677
mp 118 896 7678
intro 7679
dne 7680
intro 7681
intro 7682
gen 7683
gen 7684
gen 7685
mp 128 7609 7686
intro 7687
= 3744 1
spec 108 0 896
= 1628 1
subst 7691 5 1 896 3747
mp 7689 7690 7692
intro 7693
intro 7694
gen 7695
gen 7696
mp 113 7688 7697
intro 7698
= 6636 187
spec 102 51 896
= 1 6
subst 7702 187 414 6657 6842
subst 6641 414 187 7703 6638
mp 7700 7701 7704
intro 7705
gen 7706
mp 105 7699 7707
intro 7708
spec 97 1 896
spec 3 1 896
mp 3 7710 7711
intro 7712
gen 7713
mp 100 7709 7714
intro 7715
= 6642 1
spec 92 0 896
mp 7717 7718 6647
intro 7719
gen 7720
mp 95 7716 7721
intro 7722
= 1593 0
spec 87 0 896
mp 7724 7725 1633
intro 7726
gen 7727
mp 90 7723 7728
intro 7729
* 66 187
* 5 187
* 17 7732
= 7731 7733
imp 81 7734
all 7735
* 56 0
* 5 1593
= 7737 7738
ind 81
* 66 0
= 7741 1
= 0 1
= 3537 67
= 1 1585
refl 1593
law 7746
subst 7745 1593 0 1633 7747
refl 1585
law 7749
subst 7744 0 1593 7748 7750
= 1 3537
mul0 5
law 7753
subst 7752 1585 0 7754 7750
subst 7743 1585 7738 7751 7755
mul0 56
law 7757
subst 7742 0 7738 7756 7758
mp 7739 7740 7759
* 784 6
= 7761 1
+ 79 66
* 784 5
+ 7764 784
= 7765 1
+ 80 66
* 114 66
+ 7768 784
= 7769 1
+ 56 5
* 17 7771
+ 66 17
* 114 7773
= 7774 617
* 17 6
= 1 7776
mulS 5 1
law 7778
refl 7732
law 7780
subst 7777 7732 7771 7779 7781
refl 7772
law 7783
subst 7775 7771 7732 7782 7784
= 1 7774
+ 66 1
* 114 7787
+ 7768 617
= 7788 7789
spec 2733 56 2734
spec 7790 5 7791
subst 7786 7772 7767 7792 7784
subst 7770 7772 7733 7785 7793
+ 1 784
= 7765 7795
refl 7763
law 7797
subst 7796 79 80 896 7798
subst 7766 7767 7733 7794 7799
mulS 66 1
law 7801
subst 7762 7763 7733 7800 7802
intro 7803
gen 7804
mp 7736 7760 7805
gen 7806
gen 7807
mp 84 7730 7808
intro 7809
* 715 5
= 7811 1
* 1 18
* 5 715
= 7814 1
+ 2630 61
+ 2632 2777
= 7817 1
+ 67 61
+ 150 2777
+ 150 1
= 7820 7821
spec 63 1 896
spec 62 5 7823
refl 7819
law 7825
subst 7822 61 56 7824 7826
+ 1 2777
= 7817 7828
spec 62 17 7823
refl 7816
law 7831
subst 7829 2630 67 7830 7832
subst 7818 7819 74 7827 7833
* 5 115
+ 2632 56
= 7835 7836
spec 71 1 896
spec 70 17 7838
spec 7837 5 7839
subst 7815 7816 74 7834 7840
* 715 1
* 1 715
= 7842 7843
spec 63 18 896
spec 7844 1 7845
subst 7812 7813 74 7841 7846
gen 7847
gen 7848
gen 7849
mp 78 7810 7850
intro 7851
* 17 6853
* 17 187
+ 66 7854
= 7853 7855
imp 69 7856
all 7857
* 5 6642
+ 56 1585
= 7859 7860
ind 69
* 17 3744
= 7863 1
= 66 1
+ 56 0
+ 66 0
= 7867 7787
refl 7866
law 7869
subst 7868 0 1585 7755 7870
= 1 7867
add0 56
law 7873
subst 7872 7866 56 7874 7870
subst 7865 7866 7860 7871 7875
= 7863 67
refl 7859
law 7878
subst 7877 6642 1 6647 7879
subst 7864 56 7860 7876 7880
mp 7861 7862 7881
* 114 6867
= 7883 1
* 17 9
s 18
* 114 7886
= 7887 1
+ 65 17
* 114 18
+ 7890 114
= 7891 1
+ 68 17
+ 784 150
+ 7894 114
= 7895 1
+ 67 17
+ 66 7897
+ 150 114
+ 784 7899
+ 784 1
= 7900 7901
* 114 6
= 1 7903
mulS 17 1
law 7905
refl 7854
law 7907
subst 7904 7854 7897 7906 7908
refl 7898
law 7910
subst 7902 7897 7854 7909 7911
+ 7894 1
+ 784 7821
= 7913 7914
+ 2361 5
+ 7916 1
+ 2361 8
= 7917 7918
all 7919
spec 23 66 896
spec 7920 67 7921
spec 7915 17 7922
subst 7896 7898 7855 7912 7923
= 7891 3202
refl 7889
law 7926
subst 7925 65 68 896 7927
subst 7892 7893 7855 7924 7928
mulS 17 8
law 7930
subst 7888 7889 7855 7929 7931
= 7883 617
addS 5 1
law 7934
refl 7853
law 7936
subst 7933 6853 9 7935 7937
subst 7884 7885 7855 7932 7938
intro 7939
gen 7940
mp 7858 7882 7941
gen 7942
gen 7943
mp 72 7852 7944
intro 7945
= 7732 5336
imp 62 7947
all 7948
= 1593 48
ind 62
= 1585 1
* 0 5
= 1 7953
spec 49 1 896
refl 48
law 7956
subst 7954 48 0 7955 7957
subst 7952 0 48 7958 1633
mp 7950 7951 7959
= 7776 1
= 7773 1
+ 61 5
* 6 17
= 1 7964
spec 59 1 896
spec 58 5 7966
refl 5336
law 7968
subst 7965 5336 7963 7967 7969
= 7773 42
refl 7771
law 7972
subst 7971 56 61 896 7973
subst 7962 7963 5336 7970 7974
subst 7961 7771 5336 7975 7779
intro 7976
gen 7977
mp 7949 7960 7978
gen 7979
mp 64 7946 7980
intro 7981
* 6 187
+ 7732 187
= 7983 7984
imp 58 7985
all 7986
+ 1593 0
= 5496 7988
ind 58
= 5500 1
+ 1585 0
= 1 7992
add0 1593
law 7994
refl 7988
law 7996
subst 7993 7988 1593 7995 7997
subst 7743 1593 7988 7998 7748
subst 7991 0 7988 7999 5504
mp 7989 7990 8000
* 170 6
= 8002 1
* 170 5
+ 8004 170
= 8005 1
+ 57 6
+ 66 5
+ 8008 170
= 8009 1
+ 57 5
s 8011
+ 8008 17
s 8013
= 8014 1
+ 7771 1
s 8016
+ 7773 5
s 8018
= 8019 1
+ 7771 187
+ 7773 6
= 8022 6855
refl 8021
law 8024
subst 8023 7771 7732 7782 8025
= 1 8022
addS 7771 1
law 8028
subst 8027 8021 8017 8029 8025
subst 8020 8021 7984 8026 8030
= 8014 187
+ 8008 1
+ 7787 5
= 8033 8034
+ 784 5
+ 8036 1
+ 7901 5
= 8037 8038
all 8039
spec 29 56 896
spec 8040 1 8041
spec 8035 5 8042
refl 8012
law 8044
subst 8032 8011 8016 8043 8045
subst 8015 8017 7984 8031 8046
addS 57 5
law 8048
subst 8010 8012 7984 8047 8049
= 8005 6859
subst 8051 55 57 896 5647
subst 8006 8007 7984 8050 8052
mulS 6 1
law 8054
subst 8003 5645 7984 8053 8055
intro 8056
gen 8057
mp 7987 8001 8058
gen 8059
mp 60 7982 8060
intro 8061
= 1601 1
+ 1593 1
+ 1585 5
= 8065 1
= 8065 13
refl 8064
law 8068
subst 8067 1593 0 1633 8069
subst 8066 2 1 7711 8070
mulS 1 0
law 8072
subst 8063 8064 1 8071 8073
gen 8074
mp 54 8062 8075
intro 8076
* 0 187
= 8078 0
imp 49 8079
all 8080
* 0 0
= 8082 0
ind 49
mul0 0
law 8085
mp 8083 8084 8086
* 0 6
= 8088 1
+ 48 0
+ 7953 0
= 8091 1
add0 48
law 8093
subst 8092 48 0 896 8094
mulS 0 1
law 8096
subst 8089 8090 0 8095 8097
intro 8098
gen 8099
mp 8081 8087 8100
mp 50 8077 8101
intro 8102
= 115 25
imp 8104 6013
= 130 8
= 129 5
imp 8106 8107
all 8108
spec 40 17 896
spec 8109 5 8110
spec 8105 1 8111
= 137 1
= 3167 1
spec 14 5 6637
subst 8114 13 8 8115 896
subst 8113 42 8 8116 3205
mp 36 8112 8117
intro 8118
gen 8119
gen 8120
gen 8121
mp 47 8103 8122
intro 8123
+ 17 187
= 8125 6853
imp 8126 37
imp 38 8127
all 8128
= 3744 6642
imp 8130 106
ind 38
subst 7691 6642 1 6647 896
subst 3849 3744 1 8133 3750
intro 8134
mp 8131 8132 8135
= 6953 9
inj 25 8
law 8138
+ 114 6
= 8140 1
subst 8141 6853 9 7935 896
= 1 8140
addS 17 1
law 8144
refl 8125
law 8146
subst 8143 8125 6953 8145 8147
subst 6956 8125 9 8142 8148
mp 8137 8139 8149
mp 36 896 8150
intro 8151
intro 8152
gen 8153
mp 8129 8136 8154
gen 8155
gen 8156
mp 41 8124 8157
intro 8158
+ 114 18
= 8160 1
+ 715 5
= 8162 1
+ 4213 1
+ 659 1
+ 17 115
= 8165 8166
spec 7083 17 7084
spec 8167 1 8168
= 8162 13
spec 3203 5 3204
refl 19
law 8172
subst 8170 18 4213 8171 8173
subst 8163 8164 31 8169 8174
= 1 8162
+ 715 1
+ 114 25
= 8177 8178
spec 3958 5 3959
spec 8179 1 8180
subst 8176 19 20 8181 8173
subst 8161 19 31 8175 8182
gen 8183
gen 8184
gen 8185
mp 35 8159 8186
intro 8187
+ 17 13
+ 137 17
= 1 8190
spec 3958 1 3959
spec 7082 5 8192
refl 26
law 8194
subst 8191 26 8189 8193 8195
= 8160 115
refl 20
law 8198
subst 8197 8 13 1607 8199
subst 8161 8189 26 8196 8200
subst 8163 20 26 8201 8181
gen 8202
gen 8203
gen 8204
mp 30 8188 8205
intro 8206
+ 18 187
+ 17 6853
= 8208 8209
imp 21 8210
all 8211
+ 8 0
+ 5 6642
= 8213 8214
ind 21
+ 18 0
= 8217 1
= 18 25
= 1 3744
refl 6642
law 8221
subst 8220 6642 1 6647 8222
subst 8219 1 6642 8223 1625
add0 8
law 8225
subst 8218 8 8214 8224 8226
mp 8215 8216 8227
+ 715 6
= 8229 1
s 19
s 8162
= 8232 1
s 20
s 8160
= 8235 1
+ 17 9
+ 114 7886
= 8238 115
= 1 6867
subst 8240 6853 9 7935 6925
refl 8237
law 8242
subst 8239 9 6853 8241 8243
= 1 8238
addS 17 8
law 8246
subst 8245 8237 8234 8247 8243
subst 8236 8237 8209 8244 8248
= 8232 187
refl 8231
law 8251
subst 8250 19 20 896 8252
subst 8233 8234 8209 8249 8253
addS 18 1
law 8255
subst 8230 8231 8209 8254 8256
intro 8257
gen 8258
mp 8212 8228 8259
gen 8260
gen 8261
mp 24 8207 8262
intro 8263
+ 187 5
= 6853 8265
imp 14 8266
all 8267
= 6642 2
ind 14
= 1 4279
refl 2
law 8272
subst 8271 2 1 7711 8273
subst 7689 1 2 8274 6647
mp 8269 8270 8275
= 7886 1
s 13
+ 6 17
= 1 8279
spec 11 1 896
spec 10 5 8281
refl 8265
law 8283
subst 8280 8265 8278 8282 8284
= 7886 187
refl 9
law 8287
subst 8286 8 13 896 8288
subst 8277 8278 8265 8285 8289
subst 6868 9 8265 8290 7935
intro 8291
gen 8292
mp 8268 8276 8293
gen 8294
mp 16 8264 8295
intro 8296
+ 6 187
s 6853
= 8298 8299
imp 10 8300
all 8301
+ 187 0
= 8303 6643
ind 10
+ 6 0
= 8306 1
subst 6817 1 6642 8223 6842
add0 187
law 8309
subst 8307 187 6643 8308 8310
mp 8304 8305 8311
+ 170 6
= 8313 1
s 7
s 6869
= 8316 1
s 9
s 7886
= 8319 187
refl 8318
law 8321
subst 8320 9 6853 8241 8322
= 8316 187
refl 8315
law 8325
subst 8324 7 9 896 8326
subst 8317 8318 8299 8323 8327
addS 6 1
law 8329
subst 8314 8315 8299 8328 8330
intro 8331
gen 8332
mp 8302 8312 8333
gen 8334
mp 12 8297 8335
intro 8336
+ 0 187
= 8338 187
imp 3 8339
all 8340
+ 0 0
= 8342 0
ind 3
add0 0
law 8345
mp 8343 8344 8346
+ 0 6
= 8348 1
s 2
s 4279
= 8351 187
refl 8350
law 8353
subst 8352 2 1 896 8354
addS 0 1
law 8356
subst 8349 8350 187 8355 8357
intro 8358
gen 8359
mp 8341 8347 8360
mp 4 8337 8361"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part4.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 5 result4 bodyOk)))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n2) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, (((n5 + n7) = n4) → False)) → False) → ((n5 + n6) = n4)) → ((((∀ n7 : Nat, (((n4 + n7) = n5) → False)) → False) → (n6 = 0)) → False)) → False) → ((∀ n7 : Nat, (((n3 * n7) = n6) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n3 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n4)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n2)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n5)))))))) → ((((∃ n7 : Nat, ((n5 + n7) = n4)) → ((n5 + n6) = n4)) ∧ ((∃ n7 : Nat, ((n4 + n7) = n5)) → (n6 = 0))) → (∃ n7 : Nat, ((n3 * n7) = n6))))))))))))) :=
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
