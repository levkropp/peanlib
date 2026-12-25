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
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 12
+ 22 2
v n6
s 24
= 23 25
imp 26 8
all 27
imp 28 8
s 4
+ 30 2
v n3
* 22 32
s 33
= 31 34
imp 35 8
all 36
imp 37 8
v n4
* 2 34
+ 40 4
= 39 41
imp 42 8
all 43
imp 44 8
imp 45 8
imp 38 46
imp 47 8
s 1
+ 49 2
= 50 12
imp 51 8
all 52
imp 53 8
* 4 2
= 55 32
imp 56 8
all 57
imp 58 8
= 2 1
imp 60 8
= 2 12
imp 61 62
imp 59 63
all 64
imp 65 8
imp 54 66
imp 67 8
s 30
+ 69 2
s 22
* 71 32
s 72
= 70 73
imp 74 8
all 75
imp 76 8
* 2 73
+ 78 30
= 39 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 77 84
imp 85 8
imp 68 86
imp 68 8
= 31 73
imp 89 8
all 90
imp 91 8
+ 78 4
= 39 93
imp 94 8
all 95
imp 96 8
imp 97 8
imp 92 98
imp 99 8
imp 88 100
imp 101 8
imp 87 102
imp 103 8
imp 48 104
imp 29 105
all 106
all 107
s 32
+ 109 2
s 39
s 111
* 112 4
s 113
= 110 114
imp 115 8
all 116
imp 117 8
* 2 114
+ 119 32
= 12 120
imp 121 8
all 122
imp 123 8
imp 124 8
imp 118 125
imp 126 8
imp 127 8
imp 108 128
imp 129 8
imp 130 8
imp 21 131
imp 132 8
imp 133 8
all 134
imp 135 8
imp 136 8
all 137
imp 138 8
imp 139 62
all 140
imp 141 8
all 142
imp 143 8
all 144"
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
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
+ 51 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 0
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 184 0
imp 247 89
all 248
imp 249 89
* 183 127
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 142 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
s 51
+ 266 1
= 267 17
imp 268 89
all 269
imp 270 89
= 59 127
imp 272 89
all 273
imp 274 89
= 1 51
imp 276 89
= 1 17
imp 277 278
imp 275 279
all 280
imp 281 89
imp 271 282
imp 283 89
s 6
+ 285 1
s 183
* 287 127
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 6
= 142 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 284 302
imp 284 89
= 7 289
imp 305 89
all 306
imp 307 89
+ 294 5
= 142 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 304 316
imp 317 89
imp 303 318
imp 319 89
imp 265 320
imp 250 321
all 322
all 323
imp 246 89
imp 324 325
imp 326 89
imp 327 89
imp 246 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 267 233
imp 337 89
all 338
imp 339 89
+ 238 51
= 17 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
* 183 5
s 349
+ 350 1
= 351 289
imp 352 89
all 353
imp 354 89
+ 294 349
= 142 356
imp 357 89
all 358
imp 359 89
imp 360 89
imp 355 361
imp 362 89
imp 265 363
imp 250 364
all 365
all 366
imp 348 89
imp 367 368
imp 369 89
imp 370 89
imp 348 371
imp 372 89
imp 373 89
all 374
imp 375 89
imp 376 89
all 377
imp 378 89
= 231 6
imp 380 89
all 381
imp 382 89
all 383
= 231 17
imp 385 89
all 386
imp 387 89
= 231 5
imp 389 89
all 390
imp 391 89
= 231 69
imp 393 89
all 394
imp 395 89
imp 392 396
imp 388 397
all 398
all 399
* 127 1
= 401 17
imp 402 89
all 403
imp 404 89
= 401 69
imp 406 89
all 407
imp 408 89
imp 405 409
all 410
all 411
all 412
imp 188 123
all 414
all 415
= 25 69
imp 417 89
all 418
imp 419 89
imp 392 420
all 421
all 422
= 8 127
imp 424 89
all 425
imp 426 89
= 59 17
imp 428 89
all 429
imp 430 89
imp 427 431
imp 392 432
all 433
imp 136 89
imp 434 435
imp 436 89
imp 437 89
imp 392 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
s 127
= 7 446
imp 447 89
all 448
imp 449 89
* 446 1
+ 451 5
= 452 17
imp 453 89
all 454
imp 455 89
imp 456 89
imp 450 457
imp 458 89
imp 459 89
all 460
imp 461 89
all 462
all 463
* 252 1
+ 465 5
= 466 142
imp 467 89
all 468
imp 469 89
imp 470 89
imp 256 471
imp 472 89
imp 473 265
all 474
all 475
all 476
all 477
imp 265 89
all 479
imp 480 89
all 481
all 482
all 483
imp 392 212
all 485
* 5 5
* 5 487
s 488
= 58 489
imp 490 89
all 491
imp 492 89
imp 392 493
all 494
* 127 17
* 496 59
* 163 70
= 497 498
all 499
all 500
all 501
all 502
= 231 142
imp 504 89
all 505
imp 506 89
= 8 142
imp 508 89
all 509
imp 510 89
v n5
= 59 512
imp 513 89
all 514
imp 515 89
imp 511 516
imp 392 517
all 518
= 25 127
imp 520 89
all 521
imp 522 89
= 7 17
imp 524 89
all 525
imp 526 89
* 183 512
s 528
* 529 5
* 446 512
s 531
* 532 1
s 533
= 530 534
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 527 541
imp 523 542
imp 519 543
imp 507 544
all 545
all 546
all 547
all 548
s 70
* 5 550
+ 551 1
* 17 552
s 553
s 69
* 555 550
= 554 556
all 557
all 558
all 559
imp 219 275
imp 392 561
all 562
= 7 127
imp 564 89
all 565
imp 566 89
* 6 142
s 568
* 569 1
* 446 142
s 571
* 572 17
s 573
= 570 574
imp 575 89
all 576
imp 577 89
imp 567 578
all 579
imp 580 89
all 581
imp 582 89
imp 563 583
imp 388 584
all 585
all 586
s 451
+ 496 5
* 588 589
+ 17 590
* 1 589
+ 592 17
* 593 446
+ 594 5
= 591 595
all 596
all 597
all 598
all 599
= 184 572
imp 601 89
all 602
imp 603 89
* 1 572
+ 605 17
= 512 606
imp 607 89
all 608
imp 609 89
imp 610 89
imp 604 611
imp 612 89
* 572 1
= 614 5
imp 615 89
all 616
imp 617 89
+ 512 5
= 619 606
imp 620 89
all 621
imp 622 89
imp 623 89
imp 604 624
imp 625 89
imp 618 626
imp 613 627
all 628
all 629
all 630
all 631
all 632
= 231 127
imp 634 89
all 635
imp 636 89
= 59 142
imp 638 89
all 639
imp 640 89
imp 427 641
imp 392 642
all 643
= 5 606
imp 645 89
all 646
imp 647 89
imp 648 89
imp 604 649
imp 650 89
= 184 512
imp 652 89
all 653
imp 654 89
v n6
* 183 656
s 657
= 7 658
imp 659 89
all 660
imp 661 89
v n7
* 1 658
+ 664 5
= 663 665
imp 666 89
all 667
imp 668 89
imp 669 89
imp 662 670
imp 671 89
= 127 665
imp 673 89
all 674
imp 675 89
imp 676 89
imp 662 677
imp 678 89
imp 672 679
imp 655 680
all 681
all 682
imp 683 89
imp 651 684
imp 685 89
imp 686 89
all 687
imp 688 89
imp 427 689
imp 644 690
imp 637 691
all 692
all 693
all 694
all 695
imp 265 511
all 697
all 698
all 699
all 700
imp 215 527
all 702
all 703
s 142
+ 705 1
s 512
= 706 707
imp 708 89
all 709
imp 710 89
* 705 5
+ 712 127
= 713 512
* 705 1
+ 715 17
= 716 512
imp 717 219
imp 714 718
imp 711 719
all 720
all 721
all 722
all 723
all 724
all 725
= 184 446
imp 727 89
all 728
imp 729 89
+ 451 17
= 731 142
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
= 452 142
imp 739 89
all 740
imp 741 89
imp 742 89
imp 450 743
imp 744 89
imp 745 119
imp 738 746
all 747
all 748
all 749
all 750
imp 265 473
all 752
all 753
all 754
all 755
= 7 572
imp 757 89
all 758
imp 759 89
+ 605 5
= 512 761
imp 762 89
all 763
imp 764 89
imp 765 89
imp 760 766
imp 767 89
imp 768 119
imp 613 769
all 770
all 771
all 772
all 773
all 774
= 143 5
imp 776 89
all 777
imp 778 89
* 183 142
s 780
= 7 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 5
= 127 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
imp 672 794
imp 655 795
all 796
all 797
imp 798 89
all 799
imp 800 89
imp 779 801
imp 434 802
imp 392 803
all 804
all 805
all 806
all 807
+ 446 1
s 712
= 809 810
imp 811 89
all 812
imp 813 89
* 1 810
+ 815 127
= 17 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 814 821
imp 822 89
= 184 656
imp 824 89
all 825
imp 826 89
* 183 663
s 828
= 7 829
imp 830 89
all 831
imp 832 89
v n8
* 1 829
+ 835 5
= 834 836
imp 837 89
all 838
imp 839 89
imp 840 89
imp 833 841
imp 842 89
imp 843 265
imp 827 844
all 845
all 846
imp 847 89
imp 823 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 853 89
all 854
imp 855 89
all 856
all 857
all 858
all 859
* 183 834
s 861
= 7 862
imp 863 89
all 864
imp 865 89
v n9
* 1 862
+ 868 5
= 867 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 866 874
imp 875 89
imp 876 672
imp 655 877
all 878
all 879
= 184 127
imp 881 89
all 882
imp 883 89
= 512 787
imp 885 89
all 886
imp 887 89
imp 888 89
imp 785 889
imp 890 89
imp 891 672
imp 884 892
imp 880 893
all 894
all 895
all 896
all 897
all 898
all 899
all 900
imp 827 364
all 902
all 903
imp 823 89
imp 904 905
imp 906 89
imp 907 89
imp 348 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 913 89
all 914
imp 915 89
s 656
= 184 917
imp 918 89
all 919
imp 920 89
imp 921 364
all 922
all 923
* 705 127
s 925
+ 926 1
s 705
* 928 5
s 929
= 927 930
imp 931 89
all 932
imp 933 89
* 1 930
+ 935 925
= 17 936
imp 937 89
all 938
imp 939 89
imp 940 89
imp 934 941
imp 942 89
imp 943 89
imp 924 944
imp 945 89
imp 946 89
imp 348 947
imp 948 89
imp 949 89
all 950
imp 951 89
imp 952 89
all 953
imp 954 89
imp 916 955
all 956
all 957
imp 916 89
all 959
imp 960 89
all 961
= 267 5
imp 963 89
all 964
imp 965 89
= 1 5
imp 277 967
imp 431 968
all 969
imp 970 89
imp 966 971
imp 972 89
imp 973 89
imp 967 89
imp 975 89
imp 277 976
imp 977 89
imp 978 89
imp 431 979
imp 980 89
imp 981 89
all 982
imp 983 89
imp 974 984
imp 966 985
all 986
= 48 5
imp 988 89
all 989
imp 990 89
imp 991 206
all 992
= 70 5
imp 994 89
all 995
imp 996 89
= 5 0
imp 998 89
imp 207 999
imp 997 1000
all 1001
all 1002
imp 207 123
imp 997 1004
all 1005
all 1006
imp 527 89
imp 966 1008
imp 1009 89
imp 1010 89
imp 431 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 974 1016
imp 966 1017
all 1018
= 401 5
imp 1020 89
all 1021
imp 1022 89
imp 997 1023
imp 405 1024
all 1025
all 1026
all 1027
* 0 0
+ 1029 1
= 1030 0
imp 1031 89
all 1032
imp 1033 89
* 51 51
= 231 1035
imp 1036 89
all 1037
imp 1038 89
imp 1039 89
imp 1034 1040
imp 1041 89
imp 201 89
imp 1043 219
all 1044
all 1045
s 487
+ 1047 1
* 6 6
= 1048 1049
imp 1050 89
all 1051
imp 1052 89
all 1053
+ 487 1
= 1055 487
imp 1056 89
all 1057
imp 1058 89
imp 1053 89
imp 1059 1060
imp 1061 89
all 1062
= 1055 17
imp 1064 89
all 1065
imp 1066 89
= 184 1049
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1067 1072
imp 1073 89
= 1055 446
imp 1075 89
all 1076
imp 1077 89
s 446
+ 1079 1
= 1080 1049
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1078 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1074 1090
all 1091
all 1092
imp 1074 89
all 1094
imp 1095 89
all 1096
= 5 51
imp 1098 89
imp 202 974
imp 1099 1100
imp 997 1101
all 1102
all 1103
imp 201 974
imp 271 1105
imp 997 1106
all 1107
all 1108
= 706 127
imp 1110 89
all 1111
imp 1112 89
s 161
+ 1114 1
= 1115 163
imp 1116 89
all 1117
imp 1118 89
imp 123 1119
imp 388 1120
imp 1113 1121
all 1122
all 1123
all 1124
all 1125
= 7 487
imp 1127 89
all 1128
imp 1129 89
imp 966 1130
all 1131
imp 1074 527
imp 271 1133
all 1134
all 1135
all 1133
imp 966 1137
all 1138
* 17 17
+ 1140 1
= 1141 127
imp 1142 89
all 1143
imp 1144 89
= 1055 127
imp 1146 89
all 1147
imp 1148 89
= 809 1049
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1149 1154
imp 1155 89
imp 1156 123
imp 1145 1157
all 1158
all 1159
all 1160
all 1157
imp 431 89
imp 1162 1163
imp 966 1164
all 1165
imp 1166 89
imp 966 1167
imp 1168 89
imp 973 1169
imp 1169 973
imp 1171 89
imp 1170 1172
imp 1173 89
all 1174
imp 275 89
imp 219 1176
imp 966 1177
all 1178
imp 1179 284
imp 1071 1180
imp 271 1181
all 1182
all 1183
= 267 266
imp 1185 89
all 1186
imp 1187 89
= 59 266
imp 1189 89
all 1190
imp 1191 89
= 1 266
imp 277 1193
imp 1192 1194
all 1195
imp 1196 89
imp 1188 1197
imp 1198 89
imp 973 1163
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 277 1204
all 1205
= 809 233
imp 1207 89
all 1208
imp 1209 89
+ 238 127
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1210 1216
imp 1217 89
imp 1218 89
imp 367 1219
imp 1220 89
imp 1221 89
imp 348 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1230 276
all 1231
= 809 930
imp 1233 89
all 1234
imp 1235 89
+ 935 127
= 17 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1236 1242
imp 1243 89
imp 1244 89
imp 924 1245
imp 1246 89
imp 1247 89
imp 348 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
= 184 663
imp 1257 89
all 1258
imp 1259 89
imp 1260 364
all 1261
all 1262
* 707 5
s 1264
= 809 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 127
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1263 1279
imp 1280 89
imp 1281 89
imp 348 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
* 183 1
= 5 1291
imp 1292 89
imp 1290 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
imp 1256 1298
all 1299
all 1300
imp 916 392
all 1302
all 1303
imp 431 119
imp 997 1305
all 1306
all 1307
= 59 51
imp 1309 89
all 1310
imp 1311 89
imp 1312 276
all 1313
imp 1312 89
imp 973 1315
all 1316
= 8 0
imp 1318 89
all 1319
imp 1320 89
imp 1321 206
all 1322
= 401 18
imp 1324 89
all 1325
imp 1326 89
imp 1327 1023
imp 405 1328
all 1329
all 1330
all 1331
imp 916 997
imp 388 1333
all 1334
all 1335
imp 119 997
all 1337
all 1338
= 706 1265
imp 1340 89
all 1341
imp 1342 89
+ 1270 142
= 17 1344
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
imp 1343 1349
imp 1350 89
imp 1351 89
imp 1263 1352
imp 1353 89
imp 1354 89
imp 348 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1290 119
imp 1363 1364
all 1365
all 1366
all 1367
+ 834 656
= 184 1369
imp 1370 89
all 1371
imp 1372 89
imp 1373 364
all 1374
all 1375
+ 656 142
s 1377
* 1378 5
s 1379
= 809 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 127
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1393 89
imp 1376 1394
imp 1395 89
imp 1396 89
imp 348 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 1023
all 1406
all 1407
imp 916 1408
all 1409
all 1410
= 184 834
imp 1412 89
all 1413
imp 1414 89
imp 1415 364
all 1416
all 1417
* 917 5
s 1419
= 706 1420
imp 1421 89
all 1422
imp 1423 89
* 1 1420
+ 1425 142
= 17 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1424 1431
imp 1432 89
imp 1433 89
imp 1418 1434
imp 1435 89
imp 1436 89
imp 348 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1290 997
imp 1445 1446
all 1447
all 1448
imp 123 1449
all 1450
all 1451
imp 916 1023
all 1453
imp 123 1454
imp 388 1455
all 1456
all 1457
imp 123 974
imp 1459 89
imp 1460 89
all 1461
imp 1462 89
all 1463
imp 827 321
all 1465
all 1466
imp 1467 905
imp 1468 89
imp 1469 89
imp 246 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 921 321
all 1479
all 1480
imp 1481 1245
imp 1482 89
imp 1483 89
imp 246 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 304 1492
imp 1478 1493
all 1494
all 1495
= 1080 930
imp 1497 89
all 1498
imp 1499 89
+ 935 446
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 89
imp 1481 1509
imp 1510 89
imp 1511 89
imp 246 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 284 1520
imp 1478 1521
all 1522
all 1523
imp 1478 89
all 1525
imp 1526 89
all 1527
imp 324 1219
imp 1529 89
imp 1530 89
imp 246 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 206
all 1540
imp 1260 321
all 1542
all 1543
imp 1544 1279
imp 1545 89
imp 1546 89
imp 246 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
= 267 127
imp 1556 89
all 1557
imp 1558 89
= 1 127
imp 277 1560
imp 641 1561
all 1562
imp 1563 89
imp 1559 1564
imp 1565 89
imp 1566 209
imp 1566 89
imp 1568 119
imp 1569 89
imp 1567 1570
imp 1571 89
imp 1572 89
imp 1555 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1492 1578
all 1579
all 1580
imp 1544 1352
imp 1582 89
imp 1583 89
imp 246 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1555 119
imp 1592 1593
all 1594
all 1595
all 1596
s 663
= 184 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 321
all 1603
all 1604
s 707
* 1606 5
s 1607
= 809 1608
imp 1609 89
all 1610
imp 1611 89
* 1 1608
+ 1613 127
= 17 1614
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
imp 1612 1619
imp 1620 89
imp 1621 89
imp 1605 1622
imp 1623 89
imp 1624 89
imp 246 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
= 1 6
imp 1566 1634
imp 1568 967
imp 1636 89
imp 1635 1637
imp 1638 89
imp 1633 1639
imp 1592 1640
all 1641
all 1642
all 1643
imp 655 321
all 1645
all 1646
* 446 5
s 1648
= 706 1649
imp 1650 89
all 1651
imp 1652 89
* 1 1649
+ 1654 142
= 17 1655
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
imp 1653 1660
imp 1661 89
imp 1662 89
imp 1647 1663
imp 1664 89
imp 1665 89
imp 246 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 511 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 219 1680
imp 1592 1681
all 1682
all 1683
all 1684
imp 1633 123
imp 1592 1686
all 1687
all 1688
all 1689
imp 1415 321
all 1691
all 1692
imp 1693 1434
imp 1694 89
imp 1695 89
imp 246 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
+ 834 663
= 184 1705
imp 1706 89
all 1707
imp 1708 89
imp 1709 321
all 1710
all 1711
+ 656 512
s 1713
* 1714 5
s 1715
= 809 1716
imp 1717 89
all 1718
imp 1719 89
* 1 1716
+ 1721 127
= 17 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
imp 1720 1727
imp 1728 89
imp 1729 89
imp 1712 1730
imp 1731 89
imp 1732 89
imp 246 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 123
imp 1704 1742
all 1743
all 1744
all 1745
all 1746
imp 1555 123
imp 1704 1748
all 1749
all 1750
imp 123 1751
all 1752
all 1753
all 1675
imp 1755 89
all 1756
imp 523 216
imp 132 206
imp 1759 89
imp 1758 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
all 1765
all 1766
imp 1762 1758
all 1768
all 1769
all 1770
imp 1762 1759
all 1772
all 1773
all 1774
+ 51 17
= 1776 127
imp 507 1777
= 143 51
imp 1779 89
all 1780
imp 1781 89
= 17 0
imp 1782 1783
imp 1784 89
imp 1778 1785
imp 1786 89
= 706 1608
imp 1788 89
all 1789
imp 1790 89
+ 1613 142
= 17 1792
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
imp 1791 1797
imp 1798 89
imp 1799 89
imp 1605 1800
imp 1801 89
imp 1802 89
imp 246 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
= 809 1420
imp 1812 89
all 1813
imp 1814 89
+ 1425 127
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
imp 1823 89
imp 1693 1824
imp 1825 89
imp 1826 89
imp 246 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 119
imp 1811 1836
imp 1787 1837
all 1838
all 1839
all 1840
all 1841
hyp
spec 1756 1 1843
imp 1492 1560
all 1845
imp 1846 89
all 1847
imp 1848 89
imp 388 389
= 25 51
imp 1851 89
all 1852
imp 1853 89
imp 1854 206
imp 1855 89
imp 1850 1856
imp 1857 89
imp 1858 89
all 1859
spec 1766 1 1843
spec 1765 51 1861
= 1 142
imp 1492 1863
all 1864
imp 1865 89
all 1866
imp 1867 89
spec 1866 1 1843
+ 917 1
= 1870 1265
imp 1871 89
all 1872
imp 1873 89
+ 1270 656
= 17 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 1882 89
imp 1544 1883
imp 1884 89
imp 1885 89
imp 246 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
+ 51 5
= 1895 17
imp 637 1896
= 128 51
imp 1898 89
all 1899
imp 1900 89
imp 1901 998
imp 1902 89
imp 1897 1903
imp 1904 89
= 231 512
imp 1906 89
all 1907
imp 1908 89
+ 51 127
= 1910 142
imp 1909 1911
+ 512 1
= 1913 51
imp 1914 89
all 1915
imp 1916 89
= 127 0
imp 1917 1918
imp 1919 89
imp 1912 1920
imp 1921 89
s 834
= 184 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 321
all 1928
all 1929
s 917
* 1931 5
s 1932
= 706 1933
imp 1934 89
all 1935
imp 1936 89
* 1 1933
+ 1938 142
= 17 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1937 1944
imp 1945 89
imp 1946 89
imp 1930 1947
imp 1948 89
imp 1949 89
imp 246 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
= 184 867
imp 1959 89
all 1960
imp 1961 89
imp 1962 321
all 1963
all 1964
* 1598 5
s 1966
= 809 1967
imp 1968 89
all 1969
imp 1970 89
* 1 1967
+ 1972 127
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1971 1978
imp 1979 89
imp 1980 89
imp 1965 1981
imp 1982 89
imp 1983 89
imp 246 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 119
imp 1958 1993
imp 1922 1994
all 1995
= 231 656
imp 1997 89
all 1998
imp 1999 89
= 1776 512
imp 2000 2001
+ 656 1
= 2003 51
imp 2004 89
all 2005
imp 2006 89
imp 2007 1783
imp 2008 89
imp 2002 2009
imp 2010 89
v n10
= 184 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 321
all 2017
all 2018
* 1923 5
s 2020
= 809 2021
imp 2022 89
all 2023
imp 2024 89
* 1 2021
+ 2026 127
= 17 2027
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
imp 2025 2032
imp 2033 89
imp 2034 89
imp 2019 2035
imp 2036 89
imp 2037 89
imp 246 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 119
imp 1811 2047
imp 2011 2048
all 2049
all 2050
spec 1841 17 1843
spec 2051 5 2052
spec 1996 1 2053
spec 1838 127 2054
mp 1905 2055 1843
mp 1492 2056 1843
mp 1894 2057 1843
intro 2058
gen 2059
mp 1846 1869 2060
intro 2061
mp 1868 1843 2062
intro 2063
gen 2064
mp 1860 1862 2065
intro 2066
dne 2067
mp 1849 1843 2068
intro 2069
gen 2070
mp 1755 1844 2071
intro 2072
dne 2073
gen 2074
intro 2075
imp 1918 89
+ 707 1
= 2078 1967
imp 2079 89
all 2080
imp 2081 89
+ 1972 512
= 17 2083
imp 2084 89
all 2085
imp 2086 89
imp 2087 89
imp 2082 2088
imp 2089 89
imp 2090 89
imp 1965 2091
imp 2092 89
imp 2093 89
imp 246 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
= 17 1
imp 1992 2103
imp 2102 2104
= 706 2021
imp 2106 89
all 2107
imp 2108 89
+ 2026 142
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
imp 2019 2118
imp 2119 89
imp 2120 89
imp 246 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 2047
all 2130
spec 1596 127 1843
spec 2131 5 2132
spec 2105 1 2133
= 2078 1649
imp 2135 89
all 2136
imp 2137 89
+ 1654 512
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 1647 2147
imp 2148 89
imp 2149 89
imp 246 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
= 446 1
imp 1909 504
imp 1917 206
imp 2161 89
imp 2160 2162
imp 2163 89
imp 2164 2160
= 25 656
imp 2166 89
all 2167
imp 2168 89
= 8 512
imp 2169 2170
= 2003 17
imp 2172 89
all 2173
imp 2174 89
imp 2175 206
imp 2176 89
imp 2171 2177
imp 2178 89
imp 2179 2171
all 2180
spec 1770 127 1843
spec 2181 51 2182
spec 2165 17 2183
mp 1787 2184 1843
= 0 127
imp 2186 89
= 2 142
imp 2188 89
all 2189
imp 2190 89
= 0 1
imp 2192 89
imp 2193 392
imp 112 2194
spec 225 0 1843
spec 2195 127 2196
spec 112 127 1843
mp 2191 2197 2198
refl 0
law 2200
subst 206 0 127 1843 2201
mp 1918 1843 2202
intro 2203
mp 2187 2199 2204
mp 507 2185 2205
+ 17 51
+ 1 127
= 128 2208
spec 15 17 1843
spec 2209 51 2210
+ 127 51
= 1 2212
= 2212 1
+ 17 0
s 2215
+ 127 0
s 2217
= 2218 208
add0 17
law 2220
refl 2216
law 2222
subst 2219 2215 17 2221 2223
addS 17 0
law 2225
subst 2214 2216 183 2224 2226
refl 2207
law 2228
subst 2213 2207 183 2227 2229
subst 2159 2207 1776 2211 2230
subst 2159 1776 127 2206 2231
subst 2158 183 127 2232 1843
mp 1704 2134 2233
mp 1835 2234 1843
mp 119 1843 2235
intro 2236
spec 1540 1 1843
subst 1674 127 0 1843 1843
mp 1539 2238 2239
refl 1
law 2241
subst 967 1 0 2240 2242
= 184 51
imp 2244 89
all 2245
imp 2246 89
imp 2247 321
all 2248
all 2249
* 266 5
s 2251
= 231 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 0
= 17 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
imp 2265 89
imp 2250 2266
imp 2267 89
imp 2268 89
imp 246 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
= 706 2252
imp 2278 89
all 2279
imp 2280 89
+ 2257 142
= 17 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 2289 89
imp 2250 2290
imp 2291 89
imp 2292 89
imp 246 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
= 2078 2252
imp 2302 89
all 2303
imp 2304 89
+ 2257 512
= 17 2306
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
imp 2305 2311
imp 2312 89
imp 2313 89
imp 2250 2314
imp 2315 89
imp 2316 89
imp 246 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
= 809 2252
imp 2326 89
all 2327
imp 2328 89
+ 2257 127
= 17 2330
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
imp 2329 2335
imp 2336 89
imp 2337 89
imp 2250 2338
imp 2339 89
imp 2340 89
imp 246 2341
imp 2342 89
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 2103
imp 2325 2350
imp 2349 119
imp 2301 2352
all 2353
spec 1596 51 1843
spec 2354 5 2355
spec 2351 0 2356
= 184 707
imp 2358 89
all 2359
imp 2360 89
imp 2361 321
all 2362
all 2363
* 1079 5
s 2365
= 2078 2366
imp 2367 89
all 2368
imp 2369 89
* 1 2366
+ 2371 512
= 17 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2370 2377
imp 2378 89
imp 2379 89
imp 2364 2380
imp 2381 89
imp 2382 89
imp 246 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2164 2161
imp 2179 2176
all 2393
spec 1774 127 1843
spec 2394 51 2395
spec 2392 17 2396
mp 1787 2397 1843
= 8 51
imp 2399 89
all 2400
imp 2401 89
refl 127
law 2403
subst 1863 127 0 1843 2404
spec 112 51 1843
subst 2402 0 127 2405 2406
mp 1782 2398 2407
subst 2391 17 0 2408 1843
mp 2301 2357 2409
= 267 0
imp 2411 89
all 2412
imp 2413 89
imp 277 206
imp 102 2415
all 2416
imp 2417 89
imp 2414 2418
imp 2419 89
imp 2420 89
imp 2421 2349
imp 1539 2422
spec 1495 0 1843
spec 2423 0 2424
mp 336 2425 1843
= 267 51
imp 2427 89
all 2428
imp 2429 89
spec 196 51 1843
= 2 51
imp 2432 89
all 2433
imp 2434 89
imp 112 966
imp 2414 2436
imp 123 966
imp 271 2438
all 2439
spec 140 266 1843
spec 2440 0 2441
spec 2437 51 2442
mp 2414 1843 1843
intro 2444
intro 2445
mp 2419 1843 2446
intro 2447
dne 2448
mp 2414 2443 2449
mp 2435 2450 2406
mp 2430 2431 2451
intro 2452
mp 2421 2426 2453
mp 2277 2410 2454
subst 2103 0 1 2243 2455
mp 119 1843 2456
intro 2457
mp 2077 2237 2458
intro 2459
dne 2460
intro 2461
intro 2462
intro 2463
gen 2464
gen 2465
gen 2466
gen 2467
mp 1842 2076 2468
intro 2469
mp 1759 1843 1843
intro 2471
intro 2472
mp 1761 1843 2473
intro 2474
dne 2475
mp 132 2476 1843
intro 2477
intro 2478
gen 2479
gen 2480
gen 2481
mp 1775 2470 2482
intro 2483
mp 1758 1843 1843
intro 2485
intro 2486
mp 1761 1843 2487
intro 2488
dne 2489
mp 523 2490 1843
intro 2491
intro 2492
gen 2493
gen 2494
gen 2495
mp 1771 2484 2496
intro 2497
imp 435 427
spec 221 5 1843
spec 2499 1 2500
mp 215 2501 1843
= 128 142
imp 2503 89
all 2504
imp 2505 89
imp 2506 520
imp 147 206
imp 2508 89
imp 2507 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
spec 2512 1 1843
intro 1843
mp 1758 1843 2516
mp 132 1843 1843
intro 2518
dne 2519
intro 2520
mp 1759 2517 2521
intro 2522
mp 1762 2515 2523
intro 2524
mp 2514 1843 2525
intro 2526
gen 2527
mp 218 2502 2528
intro 2529
dne 2530
mp 1765 1843 2531
intro 2532
+ 1 0
= 2534 5
imp 219 2535
= 0 0
imp 123 2537
imp 2538 89
imp 2536 2539
imp 2540 89
spec 1763 0 1843
+ 5 0
= 2543 1
spec 229 1 1843
spec 228 5 2545
mp 219 2546 1843
mp 123 2547 1843
add0 1
law 2549
subst 2544 1 5 2548 2550
intro 2551
mp 2536 1843 2552
intro 2201
mp 2538 2553 2554
intro 2555
mp 2541 2542 2556
intro 2557
mp 1765 1843 2558
intro 2559
mp 215 2533 2560
intro 2561
dne 2562
gen 2563
gen 2564
mp 1767 2498 2565
intro 2566
+ 928 1
= 2568 1649
imp 2569 89
all 2570
imp 2571 89
+ 1654 705
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 89
imp 1647 2581
imp 2582 89
imp 2583 89
imp 246 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 1756 2595
all 2596
= 231 1649
imp 2598 89
all 2599
imp 2600 89
+ 1654 0
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 1647 2610
imp 2611 89
imp 2612 89
imp 246 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
ind 1756
spec 2622 0 1843
mp 336 2626 1843
intro 2627
mp 2624 2625 2628
+ 1606 1
= 2630 1649
imp 2631 89
all 2632
imp 2633 89
+ 1654 707
= 17 2635
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
imp 2634 2640
imp 2641 89
imp 2642 89
imp 1647 2643
imp 2644 89
imp 2645 89
imp 246 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
spec 1463 1 1843
+ 1931 1
= 2659 1649
imp 2660 89
all 2661
imp 2662 89
+ 1654 917
= 17 2664
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2663 2669
imp 2670 89
imp 2671 89
imp 1647 2672
imp 2673 89
imp 2674 89
imp 246 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
spec 1527 1 1843
s 1598
+ 2688 1
= 2689 1649
imp 2690 89
all 2691
imp 2692 89
+ 1654 1598
= 17 2694
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
imp 2693 2699
imp 2700 89
imp 2701 89
imp 1647 2702
imp 2703 89
imp 2704 89
imp 246 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
= 8 446
imp 2717 89
all 2718
imp 2719 89
imp 2720 2714
imp 2721 89
imp 2722 89
all 2723
= 706 6
imp 2725 89
all 2726
imp 2727 89
= 2568 1608
imp 2729 89
all 2730
imp 2731 89
+ 1613 705
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 1605 2741
imp 2742 89
imp 2743 89
imp 246 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
= 8 183
imp 2753 89
all 2754
imp 2755 89
= 8 705
imp 2757 89
all 2758
imp 2759 89
imp 2760 1675
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2756 2765
imp 2752 2766
= 8 707
imp 2768 89
all 2769
imp 2770 89
imp 2771 1675
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 219 2776
imp 1958 2777
all 2778
spec 1684 6 1843
spec 2779 208 2780
spec 2767 446 2781
= 1080 1608
imp 2783 89
all 2784
imp 2785 89
+ 1613 446
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
imp 2794 89
imp 1605 2795
imp 2796 89
imp 2797 89
imp 246 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 1566 2806
imp 1555 2807
spec 1523 5 1843
spec 2808 1 2809
mp 1478 2810 1843
mp 284 2811 1843
mp 1520 2782 2812
= 1913 5
imp 2814 89
all 2815
imp 2816 89
= 2078 6
imp 2818 89
all 2819
imp 2820 89
imp 2817 2821
spec 190 127 1843
spec 2822 1 2823
+ 1598 1
= 2825 1420
imp 2826 89
all 2827
imp 2828 89
+ 1425 663
= 17 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
imp 2829 2835
imp 2836 89
imp 2837 89
imp 1693 2838
imp 2839 89
imp 2840 89
imp 246 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 1555 2817
imp 2849 2850
= 706 1967
imp 2852 89
all 2853
imp 2854 89
+ 1972 142
= 17 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2855 2861
imp 2862 89
imp 2863 89
imp 1965 2864
imp 2865 89
imp 2866 89
imp 246 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 1835 123
imp 2875 2876
all 2877
imp 2129 1748
all 2879
all 2880
imp 779 2881
spec 1753 17 1843
spec 2882 5 2883
mp 132 2884 1843
spec 2878 127 2885
spec 2851 1 2886
mp 1894 2887 1843
mp 1478 2888 1843
mp 779 2824 2889
mp 2728 2813 2890
s 1923
+ 2892 1
= 2893 1649
imp 2894 89
all 2895
imp 2896 89
+ 1654 1923
= 17 2898
imp 2899 89
all 2900
imp 2901 89
imp 2902 89
imp 2897 2903
imp 2904 89
imp 2905 89
imp 1647 2906
imp 2907 89
imp 2908 89
imp 246 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
spec 2918 1 1843
mp 2713 1843 1843
intro 2922
intro 2923
mp 2721 1843 2924
intro 2925
dne 2926
mp 2713 2921 2927
intro 2928
mp 2920 1843 2929
intro 2930
gen 2931
mp 2724 2891 2932
intro 2933
dne 2934
mp 2716 1843 2935
intro 2936
gen 2937
mp 1526 2687 2938
intro 2939
dne 2940
intro 2941
mp 973 1843 1843
intro 2943
intro 2944
mp 1459 1843 2945
intro 2946
dne 2947
mp 973 2942 2948
intro 2949
mp 123 1843 1843
intro 2951
intro 2952
mp 1459 1843 2953
intro 2954
dne 2955
mp 123 2950 2956
intro 2957
mp 1460 2958 1843
mp 2686 1843 2959
intro 2960
gen 2961
mp 1462 2658 2962
intro 2963
dne 2964
mp 2657 1843 2965
intro 2966
gen 2967
mp 1755 1843 2968
intro 2969
dne 2970
intro 2971
gen 2972
mp 2597 2629 2973
mp 1757 2567 2974
intro 2975
+ 867 512
= 184 2977
imp 2978 89
all 2979
imp 2980 89
imp 2981 321
all 2982
all 2983
+ 663 127
s 2985
* 2986 5
s 2987
= 706 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 142
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
imp 3001 89
imp 2984 3002
imp 3003 89
imp 3004 89
imp 246 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 1870 2021
imp 3014 89
all 3015
imp 3016 89
+ 2026 656
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3017 3023
imp 3024 89
imp 3025 89
imp 2019 3026
imp 3027 89
imp 3028 89
imp 246 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
+ 2012 656
= 184 3038
imp 3039 89
all 3040
imp 3041 89
imp 3042 321
all 3043
all 3044
+ 834 142
s 3046
* 3047 5
s 3048
= 809 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 127
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 3045 3063
imp 3064 89
imp 3065 89
imp 246 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 779
imp 3037 3075
v n11
= 184 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 321
all 3082
all 3083
s 867
* 3085 5
s 3086
= 706 3087
imp 3088 89
all 3089
imp 3090 89
* 1 3087
+ 3092 142
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3091 3098
imp 3099 89
imp 3100 89
imp 3084 3101
imp 3102 89
imp 3103 89
imp 246 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
+ 3077 663
= 184 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 321
all 3118
all 3119
s 2977
* 3121 5
s 3122
= 809 3123
imp 3124 89
all 3125
imp 3126 89
* 1 3123
+ 3128 127
= 17 3129
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
imp 3127 3134
imp 3135 89
imp 3136 89
imp 3120 3137
imp 3138 89
imp 3139 89
imp 246 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 123
imp 3112 3149
all 3150
v n12
= 184 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 321
all 3157
all 3158
s 2012
* 3160 5
s 3161
= 706 3162
imp 3163 89
all 3164
imp 3165 89
* 1 3162
+ 3167 142
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3166 3173
imp 3174 89
imp 3175 89
imp 3159 3176
imp 3177 89
imp 3178 89
imp 246 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
+ 3152 663
= 184 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 321
all 3193
all 3194
+ 2012 512
s 3196
* 3197 5
s 3198
= 809 3199
imp 3200 89
all 3201
imp 3202 89
* 1 3199
+ 3204 127
= 17 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3203 3210
imp 3211 89
imp 3212 89
imp 3195 3213
imp 3214 89
imp 3215 89
imp 246 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 123
imp 3187 3225
all 3226
all 3227
spec 1746 142 1843
spec 3228 1 3229
spec 3151 17 3230
spec 3076 5 3231
mp 2102 3232 1843
= 1 619
refl 143
law 3235
subst 3234 143 127 1843 3236
subst 2158 127 143 3237 1843
mp 3013 3233 3238
mp 132 1843 3239
intro 3240
gen 3241
mp 146 1843 3242
intro 3243
dne 3244
intro 3245
intro 3246
gen 3247
gen 3248
intro 3249
gen 3250
gen 3251
mp 1754 2976 3252
intro 3253
+ 834 1598
= 184 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 321
all 3260
all 3261
+ 656 707
s 3263
* 3264 5
s 3265
= 809 3266
imp 3267 89
all 3268
imp 3269 89
* 1 3266
+ 3271 127
= 17 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3270 3277
imp 3278 89
imp 3279 89
imp 3262 3280
imp 3281 89
imp 3282 89
imp 246 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 123
imp 1704 3292
all 3293
all 3294
imp 1745 3295
all 3296
+ 663 0
= 184 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 321
all 3303
all 3304
+ 512 0
s 3306
* 3307 5
s 3308
= 809 3309
imp 3310 89
all 3311
imp 3312 89
* 1 3309
+ 3314 127
= 17 3315
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
imp 3313 3320
imp 3321 89
imp 3322 89
imp 3305 3323
imp 3324 89
imp 3325 89
imp 246 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 123
imp 1592 3335
all 3336
all 3337
ind 1745
imp 2103 136
spec 125 5 1843
spec 3340 1 3341
= 2078 1420
imp 3343 89
all 3344
imp 3345 89
+ 1425 512
= 17 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 89
imp 1693 3355
imp 3356 89
imp 3357 89
imp 246 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 1835 2103
imp 3366 3367
imp 2875 1993
all 3369
spec 1596 17 1843
spec 3370 5 3371
spec 3368 1 3372
mp 1592 3373 1843
subst 1674 2215 17 2221 1843
mp 1555 3374 3375
mp 119 3342 3376
intro 3377
intro 3378
gen 3379
gen 3380
mp 3338 3339 3381
+ 867 834
= 184 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 321
all 3388
all 3389
+ 663 656
s 3391
* 3392 5
s 3393
= 809 3394
imp 3395 89
all 3396
imp 3397 89
* 1 3394
+ 3399 127
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3398 3405
imp 3406 89
imp 3407 89
imp 3390 3408
imp 3409 89
imp 3410 89
imp 246 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
+ 127 17
spec 1527 3422 1843
= 143 17
imp 3424 89
all 3425
imp 3426 89
imp 123 779
imp 3427 3428
= 1913 17
imp 3430 89
all 3431
imp 3432 89
imp 123 2817
imp 3433 3434
all 3435
spec 140 17 1843
spec 3436 1 3437
spec 3429 5 3438
+ 2012 867
= 184 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 321
all 3445
all 3446
s 1705
* 3448 5
s 3449
= 809 3450
imp 3451 89
all 3452
imp 3453 89
* 1 3450
+ 3455 127
= 17 3456
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
imp 3454 3461
imp 3462 89
imp 3463 89
imp 3447 3464
imp 3465 89
imp 3466 89
imp 246 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 779
imp 3037 3476
+ 3077 2012
= 184 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 321
all 3483
all 3484
s 3383
* 3486 5
s 3487
= 809 3488
imp 3489 89
all 3490
imp 3491 89
* 1 3488
+ 3493 127
= 17 3494
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 3492 3499
imp 3500 89
imp 3501 89
imp 3485 3502
imp 3503 89
imp 3504 89
imp 246 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 123
imp 3112 3514
all 3515
spec 3516 17 1843
spec 3477 1 3517
mp 2102 3518 1843
mp 3419 3519 1843
mp 136 3439 3520
= 184 3486
imp 3522 89
all 3523
imp 3524 89
imp 3525 321
all 3526
all 3527
s 3392
* 3529 5
s 3530
= 706 3531
imp 3532 89
all 3533
imp 3534 89
* 1 3531
+ 3536 142
= 17 3537
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
imp 3535 3542
imp 3543 89
imp 3544 89
imp 3528 3545
imp 3546 89
imp 3547 89
imp 246 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
= 706 3450
imp 3557 89
all 3558
imp 3559 89
+ 3455 142
= 17 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 3568 89
imp 3447 3569
imp 3570 89
imp 3571 89
imp 246 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
s 3440
= 184 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 321
all 3586
all 3587
s 3448
* 3589 5
s 3590
= 809 3591
imp 3592 89
all 3593
imp 3594 89
* 1 3591
+ 3596 127
= 17 3597
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
imp 3595 3602
imp 3603 89
imp 3604 89
imp 3588 3605
imp 3606 89
imp 3607 89
imp 246 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 123
imp 3580 3617
= 706 3488
imp 3619 89
all 3620
imp 3621 89
+ 3493 142
= 17 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3622 3628
imp 3629 89
imp 3630 89
imp 3485 3631
imp 3632 89
imp 3633 89
imp 246 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
s 3478
= 184 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 321
all 3648
all 3649
s 3486
* 3651 5
s 3652
= 809 3653
imp 3654 89
all 3655
imp 3656 89
* 1 3653
+ 3658 127
= 17 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 3657 3664
imp 3665 89
imp 3666 89
imp 3650 3667
imp 3668 89
imp 3669 89
imp 246 3670
imp 3671 89
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 123
imp 3642 3679
all 3680
+ 142 127
spec 1689 3682 1843
spec 3681 1 3683
spec 3618 5 3684
mp 3419 3685 1843
+ 142 446
s 3682
+ 512 705
= 3689 1
+ 127 142
+ 51 3691
+ 512 142
s 3693
= 1 3694
= 3694 1
+ 3691 51
+ 142 512
+ 3698 51
= 3699 1
+ 51 142
+ 127 3701
+ 142 231
+ 51 143
= 3703 3704
+ 512 8
+ 5 1913
= 3706 3707
all 3708
spec 34 127 1843
spec 3709 51 3710
spec 3705 142 3711
+ 142 51
+ 127 3713
+ 512 51
+ 142 3715
= 3716 143
+ 1 512
= 1913 3718
spec 15 142 1843
spec 3719 51 3720
refl 3714
law 3722
subst 3717 3713 3701 3721 3723
+ 3698 1
+ 142 1913
= 3725 3726
+ 619 1
= 3728 3706
all 3729
spec 23 127 1843
spec 3730 142 3731
spec 3727 51 3732
subst 3700 3714 3702 3724 3733
subst 3700 3702 3692 3712 3734
s 3691
= 1 3699
+ 3691 0
s 3738
+ 3698 0
s 3740
= 3741 208
add0 3691
law 3743
refl 3739
law 3745
subst 3742 3738 3691 3744 3746
addS 3691 0
law 3748
subst 3700 3739 3736 3747 3749
refl 3697
law 3751
subst 3737 3697 3736 3750 3752
= 3694 208
spec 3719 127 3720
refl 3688
law 3756
subst 3754 3682 3691 3755 3757
subst 3696 3736 3697 3753 3758
subst 3696 3697 3692 3735 3759
subst 3695 3688 3692 3760 3757
+ 142 1910
+ 512 3701
= 3763 1
+ 51 3682
+ 51 3693
= 3766 231
refl 3765
law 3768
subst 3767 3682 3691 3755 3769
+ 512 231
+ 51 1913
= 3771 3772
+ 656 8
+ 5 2003
= 3774 3775
all 3776
spec 34 142 1843
spec 3777 51 3778
spec 3773 127 3779
subst 3764 3765 3692 3770 3780
= 3689 1913
= 705 1
+ 1 142
= 143 3784
spec 15 127 1843
spec 3785 51 3786
= 1 3713
= 3713 1
+ 142 0
s 3790
= 3791 208
add0 127
law 3793
refl 2218
law 3795
subst 3792 2217 127 3794 3796
addS 127 0
law 3798
subst 3789 2218 446 3797 3799
refl 2212
law 3801
subst 3788 2212 446 3800 3802
subst 3783 2212 1910 3787 3803
refl 3687
law 3805
subst 3782 446 1910 3804 3806
subst 3690 3762 3692 3781 3807
subst 3690 3692 3688 3761 3808
subst 2158 3687 3688 3809 1843
mp 3556 3686 3810
mp 219 3521 3811
mp 132 1843 3812
intro 3813
gen 3814
mp 3421 3423 3815
intro 3816
dne 3817
intro 3818
intro 3819
gen 3820
gen 3821
intro 3822
gen 3823
mp 3297 3382 3824
gen 3825
mp 1747 3254 3826
intro 3827
= 809 1933
imp 3829 89
all 3830
imp 3831 89
+ 1938 127
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3832 3838
imp 3839 89
imp 3840 89
imp 1930 3841
imp 3842 89
imp 3843 89
imp 246 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
= 267 142
imp 3853 89
all 3854
imp 3855 89
imp 277 1863
imp 516 3857
all 3858
imp 3859 89
imp 3856 3860
imp 3861 89
= 1 183
imp 3862 3863
imp 3862 89
imp 3865 278
imp 3866 89
imp 3864 3867
imp 3868 89
imp 3852 3869
imp 3366 3870
= 184 3085
imp 3872 89
all 3873
imp 3874 89
imp 3875 321
all 3876
all 3877
* 2688 5
s 3879
= 809 3880
imp 3881 89
all 3882
imp 3883 89
* 1 3880
+ 3885 127
= 17 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3884 3891
imp 3892 89
imp 3893 89
imp 3878 3894
imp 3895 89
imp 3896 89
imp 246 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
= 267 512
imp 3906 89
all 3907
imp 3908 89
= 59 656
imp 3910 89
all 3911
imp 3912 89
= 1 512
imp 277 3914
imp 3913 3915
all 3916
imp 3917 89
imp 3909 3918
imp 3919 89
imp 3920 1634
imp 3920 89
imp 3922 967
imp 3923 89
imp 3921 3924
imp 3925 89
imp 3905 3926
imp 2875 3927
all 3928
spec 1643 17 1843
spec 3929 5 3930
spec 3871 1 3931
mp 1592 3932 1843
mp 1633 3933 1843
mp 1636 1843 1843
intro 3935
intro 3936
mp 1638 3934 3937
intro 3938
dne 3939
mp 1568 3940 1843
subst 967 1 5 3941 2242
mp 119 3342 3942
mp 123 1843 3943
intro 3944
= 25 183
imp 3946 89
all 3947
imp 3948 89
= 128 446
imp 3950 89
all 3951
imp 3952 89
= 809 5
imp 3954 89
all 3955
imp 3956 89
imp 3957 136
imp 3953 3958
all 3429
spec 140 5 1843
spec 3960 6 3961
spec 3959 1 3962
spec 117 5 1843
mp 3949 3963 3964
= 6 1
= 183 1
imp 3967 3957
spec 125 6 1843
spec 3968 1 3969
mp 1635 1843 1843
intro 3971
intro 3972
mp 1638 3934 3973
intro 3974
dne 3975
mp 1566 3976 1843
subst 967 1 6 3977 2242
mp 3966 3970 3978
mp 201 3965 3979
mp 123 1843 3980
intro 3981
mp 1568 3945 3982
intro 3983
dne 3984
intro 3985
intro 3986
gen 3987
gen 3988
gen 3989
mp 1690 3828 3990
intro 3991
imp 219 2765
imp 1811 3993
all 3994
all 3995
imp 1684 3996
all 3997
= 706 233
imp 3999 89
all 4000
imp 4001 89
+ 238 142
= 17 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
imp 4002 4008
imp 4009 89
imp 4010 89
imp 324 4011
imp 4012 89
imp 4013 89
imp 246 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 1321 1675
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 219 4027
imp 4022 4028
all 4029
all 4030
ind 1684
= 2 0
imp 4033 89
all 4034
imp 4035 89
imp 1539 89
imp 4036 4037
imp 4038 89
spec 4025 0 1843
spec 107 0 1843
mp 4036 1843 4041
spec 228 0 2545
spec 1540 5 1843
mp 4022 4044 1843
subst 123 5 0 4045 1843
mp 1321 4043 4046
spec 112 1 1843
mp 112 4047 4048
subst 967 1 0 4049 2242
subst 1539 0 1 4050 1843
mp 1539 4042 4051
intro 4052
mp 4039 4040 4053
intro 4054
intro 4055
intro 4056
gen 4057
gen 4058
mp 4031 4032 4059
imp 1835 89
all 4061
spec 1527 17 1843
imp 2158 89
imp 2771 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
= 17 208
imp 3862 4070
imp 3865 2103
imp 4072 89
imp 4071 4073
= 2078 1933
imp 4075 89
all 4076
imp 4077 89
+ 1938 512
= 17 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4078 4084
imp 4085 89
imp 4086 89
imp 1930 4087
imp 4088 89
imp 4089 89
imp 246 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
= 184 3160
imp 4099 89
all 4100
imp 4101 89
imp 4102 321
all 4103
all 4104
* 2892 5
s 4106
= 809 4107
imp 4108 89
all 4109
imp 4110 89
* 1 4107
+ 4112 127
= 17 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
imp 4111 4118
imp 4119 89
imp 4120 89
imp 4105 4121
imp 4122 89
imp 4123 89
imp 246 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
= 267 656
imp 4133 89
all 4134
imp 4135 89
= 59 663
imp 4137 89
all 4138
imp 4139 89
= 1 656
imp 277 4141
imp 4140 4142
all 4143
imp 4144 89
imp 4136 4145
imp 4146 89
imp 4147 1634
imp 4147 89
imp 4149 967
imp 4150 89
imp 4148 4151
imp 4152 89
imp 4132 4153
imp 2129 4154
all 4155
spec 1643 127 1843
spec 4156 1 4157
spec 3928 17 4158
mp 1835 4159 1843
mp 4098 4160 1843
mp 4072 1843 1843
intro 4162
intro 4163
mp 4074 4161 4164
intro 4165
dne 4166
mp 3865 4167 1843
subst 136 17 1 4168 1843
mp 123 1843 4169
intro 4170
dne 4171
mp 4069 1843 4172
intro 4173
= 706 705
imp 4175 89
all 4176
imp 4177 89
imp 1958 89
imp 4178 4179
imp 4180 89
spec 4067 446 1843
spec 107 446 1843
mp 4178 1843 4183
= 127 1
= 25 6
imp 4186 89
all 4187
imp 4188 89
imp 427 2103
imp 136 4190
spec 229 5 1843
spec 4191 208 4192
mp 4071 1843 1843
intro 4194
intro 4195
mp 4074 4161 4196
intro 4197
dne 4198
mp 3862 4199 1843
subst 136 17 208 4200 1843
mp 4189 4193 4201
imp 435 567
spec 703 5 1843
spec 4203 1 4204
mp 215 4205 1843
mp 527 4202 4206
refl 5
law 4208
subst 278 5 208 4207 4209
subst 4185 208 5 4210 4200
subst 3905 17 5 4211 1843
mp 1958 4184 4212
intro 4213
mp 4181 4182 4214
intro 4215
mp 4069 1843 4216
intro 4217
mp 3865 4174 4218
intro 4219
dne 4220
mp 4069 1843 4221
intro 4222
imp 2170 89
all 4224
imp 4225 89
imp 4226 4064
imp 4227 89
imp 4228 89
all 4229
= 8 656
imp 4231 89
all 4232
imp 4233 89
imp 4234 1675
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 219 4239
imp 2875 4240
= 8 663
imp 4242 89
all 4243
imp 4244 89
imp 4245 1675
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 219 4250
imp 2129 4251
all 4252
spec 4253 1 1843
spec 4241 5 4254
mp 1835 4255 1843
mp 123 4256 1843
= 8 917
imp 4258 89
all 4259
imp 4260 89
= 1870 1649
imp 4262 89
all 4263
imp 4264 89
+ 1654 656
= 17 4266
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
imp 4265 4271
imp 4272 89
imp 4273 89
imp 1647 4274
imp 4275 89
imp 4276 89
imp 246 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4261 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
spec 4289 1 1843
= 1913 707
imp 4293 89
all 4294
imp 4295 89
= 2003 5
imp 4297 89
all 4298
imp 4299 89
imp 4300 123
imp 2169 4301
spec 140 1 1843
spec 139 142 4303
spec 4302 705 4304
mp 4226 4305 1843
spec 117 142 1843
mp 4296 4306 4307
mp 2771 1843 4308
mp 2158 4309 1843
intro 4310
mp 4066 4292 4311
intro 4312
intro 4313
mp 2158 1843 1843
intro 4315
intro 4316
mp 4227 1843 4317
intro 4318
dne 4319
mp 2158 4314 4320
intro 4321
mp 4226 1843 1843
intro 4323
intro 4324
mp 4227 1843 4325
intro 4326
dne 4327
mp 4226 4322 4328
intro 4329
mp 4228 4330 1843
mp 4291 1843 4331
intro 4332
gen 4333
mp 4230 4257 4334
intro 4335
dne 4336
mp 4069 1843 4337
intro 4338
mp 215 4223 4339
intro 4340
dne 4341
mp 4069 1843 4342
intro 4343
gen 4344
mp 4062 4063 4345
intro 4346
dne 4347
intro 4348
intro 4349
gen 4350
gen 4351
intro 4352
gen 4353
mp 3998 4060 4354
mp 1685 3992 4355
intro 4356
imp 3852 119
imp 1958 4358
= 706 3880
imp 4360 89
all 4361
imp 4362 89
+ 3885 142
= 17 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4363 4369
imp 4370 89
imp 4371 89
imp 3878 4372
imp 4373 89
imp 4374 89
imp 246 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 3905 119
imp 4383 4384
all 4385
spec 1596 183 1843
spec 4386 1 4387
spec 4359 6 4388
mp 1633 4389 1843
= 1080 1933
imp 4391 89
all 4392
imp 4393 89
+ 1938 446
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 1930 4403
imp 4404 89
imp 4405 89
imp 246 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 3862 4414
imp 1835 4415
spec 1523 17 1843
spec 4416 5 4417
mp 1592 4418 1843
mp 1566 4419 1843
mp 2752 4390 4420
intro 4421
mp 1635 1843 4422
spec 4359 5 4388
mp 1633 4424 1843
imp 3865 3852
imp 1835 4426
spec 1495 17 1843
spec 4427 5 4428
mp 1592 4429 1843
mp 1568 4430 1843
mp 1811 4425 4431
intro 4432
mp 1636 4423 4433
intro 4434
intro 4435
intro 4436
gen 4437
gen 4438
gen 4439
mp 1644 4357 4440
intro 4441
imp 1633 119
imp 1811 4443
all 4444
all 4445
imp 1596 4446
all 4447
imp 1539 119
imp 4022 4449
all 4450
all 4451
ind 1596
mp 1539 2238 1843
subst 967 1 0 4454 2242
subst 2103 0 1 4455 4045
intro 4456
intro 4457
gen 4458
gen 4459
mp 4452 4453 4460
imp 4074 89
imp 4462 89
imp 1835 4463
imp 4464 89
imp 4465 89
all 4466
imp 3920 209
imp 3922 119
imp 4469 89
imp 4468 4470
imp 4471 89
imp 4472 89
imp 1992 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 3852 4478
spec 1580 17 1843
spec 4479 5 4480
mp 1811 4481 1843
imp 3920 4070
imp 3922 2103
imp 4484 89
imp 4483 4485
imp 4486 89
imp 4487 89
imp 1992 4488
imp 4489 89
imp 4490 89
all 4491
imp 4147 209
imp 4149 119
imp 4494 89
imp 4493 4495
imp 4496 89
imp 4497 89
imp 2046 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 3905 4503
spec 1580 127 1843
spec 4504 5 4505
mp 1958 4506 1843
= 127 17
= 142 1
mp 4484 1843 1843
intro 4510
intro 4511
mp 4486 1843 4512
intro 4513
dne 4514
mp 3922 4515 1843
refl 17
law 4517
subst 1560 17 1 4516 4518
= 2078 2021
imp 4520 89
all 4521
imp 4522 89
+ 2026 512
= 17 4524
imp 4525 89
all 4526
imp 4527 89
imp 4528 89
imp 4523 4529
imp 4530 89
imp 4531 89
imp 2019 4532
imp 4533 89
imp 4534 89
imp 246 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 2046 2103
imp 4543 4544
= 809 3087
imp 4546 89
all 4547
imp 4548 89
+ 3092 127
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 89
imp 3084 4558
imp 4559 89
imp 4560 89
imp 246 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4569 119
imp 3112 4570
all 4571
spec 4572 5 1843
spec 4545 1 4573
mp 2875 4574 1843
mp 1992 4575 1843
subst 2103 1 17 4519 4576
= 127 6
imp 3920 4578
= 127 5
imp 3922 4580
imp 4581 89
imp 4579 4582
mp 4581 1843 1843
intro 4584
intro 4585
mp 4583 1843 4586
intro 4587
dne 4588
mp 3922 4589 1843
subst 4509 5 17 4577 4590
mp 4508 1843 4591
intro 4592
mp 4483 1843 1843
intro 4594
intro 4595
mp 4486 1843 4596
intro 4597
dne 4598
mp 3920 4599 1843
subst 1560 17 208 4600 4518
= 183 208
refl 6
law 4603
subst 4602 5 1 4576 4604
subst 3967 208 17 4601 4605
mp 4579 1843 1843
intro 4607
intro 4608
mp 4583 1843 4609
intro 4610
dne 4611
mp 3920 4612 1843
subst 4509 6 17 4606 4613
mp 4508 1843 4614
intro 4615
mp 3922 4593 4616
intro 4617
dne 4618
intro 4619
mp 4487 1843 1843
intro 4621
intro 4622
mp 4489 1843 4623
intro 4624
dne 4625
mp 4487 4620 4626
intro 4627
mp 1992 1843 1843
intro 4629
intro 4630
mp 4489 1843 4631
intro 4632
dne 4633
mp 1992 4628 4634
intro 4635
mp 4490 4636 1843
mp 4508 1843 4637
intro 4638
gen 4639
mp 4492 4507 4640
intro 4641
dne 4642
intro 4643
mp 4462 1843 1843
intro 4645
intro 4646
mp 4464 1843 4647
intro 4648
dne 4649
mp 4462 4644 4650
intro 4651
mp 1835 1843 1843
intro 4653
intro 4654
mp 4464 1843 4655
intro 4656
dne 4657
mp 1835 4652 4658
intro 4659
mp 4465 4660 1843
mp 37 1843 4661
intro 4662
gen 4663
mp 4467 4482 4664
intro 4665
dne 4666
intro 4667
intro 4668
gen 4669
gen 4670
intro 4671
gen 4672
mp 4448 4461 4673
mp 1597 4442 4674
intro 4675
imp 4467 89
= 127 208
imp 3920 4678
imp 3922 4185
imp 4680 89
imp 4679 4681
imp 4682 89
imp 4683 89
imp 1992 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
* 707 17
s 4690
= 7 4691
imp 4692 89
all 4693
imp 4694 89
* 1 4691
+ 4696 5
= 127 4697
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
imp 4695 4702
imp 4703 89
imp 4704 89
all 4705
= 512 258
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 256 4711
imp 4712 89
imp 4713 89
all 4714
imp 4715 89
all 4716
spec 483 5 1843
spec 4717 1 4718
spec 481 127 4719
= 142 208
imp 4147 4721
imp 4149 4509
imp 4723 89
imp 4722 4724
imp 4725 89
imp 4726 89
imp 2046 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
spec 4730 1 1843
= 142 239
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 237 4738
imp 4739 89
= 656 258
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
imp 256 4745
imp 4746 89
= 656 295
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
imp 293 4752
imp 4753 89
imp 284 4754
= 656 309
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 308 4760
imp 4761 89
imp 304 4762
imp 4763 89
imp 4755 4764
imp 4765 89
imp 4747 4766
imp 1415 4767
all 4768
all 4769
= 184 1420
imp 4771 89
all 4772
imp 4773 89
+ 1425 17
= 142 4775
imp 4776 89
all 4777
imp 4778 89
imp 4779 89
imp 4774 4780
imp 4781 89
imp 4782 89
imp 4770 4783
imp 4784 89
imp 4785 89
imp 4740 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
spec 1990 17 1843
* 51 17
s 4793
= 231 4794
imp 4795 89
all 4796
imp 4797 89
* 1 4794
+ 4799 0
= 127 4800
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
imp 4798 4805
imp 4806 89
* 287 142
s 4808
= 286 4809
imp 4810 89
all 4811
imp 4812 89
* 1 4809
+ 4814 6
= 512 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4813 4820
imp 4821 89
imp 284 4822
= 7 4809
imp 4824 89
all 4825
imp 4826 89
+ 4814 5
= 512 4828
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 304 4835
imp 4836 89
imp 4823 4837
imp 4838 89
imp 891 4839
imp 1260 4840
all 4841
all 4842
imp 4843 4705
imp 4844 89
imp 4845 89
imp 4807 4846
imp 4847 89
spec 4789 5 1843
mp 4807 1843 1843
= 809 1923
imp 4851 89
all 4852
imp 4853 89
= 7 532
imp 4855 89
all 4856
imp 4857 89
* 1 532
+ 4859 5
= 656 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
* 1079 512
s 4868
= 286 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 6
= 656 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
imp 1566 4882
= 7 4869
imp 4884 89
all 4885
imp 4886 89
+ 4874 5
= 656 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 1568 4895
imp 4896 89
imp 4883 4897
imp 4898 89
imp 4867 4899
imp 4854 4900
* 287 656
s 4902
= 286 4903
imp 4904 89
all 4905
imp 4906 89
* 1 4903
+ 4908 6
= 663 4909
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 4907 4914
imp 4915 89
imp 284 4916
= 7 4903
imp 4918 89
all 4919
imp 4920 89
+ 4908 5
= 663 4922
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 304 4929
imp 4930 89
imp 4917 4931
imp 4932 89
imp 672 4933
imp 3875 4934
all 4935
spec 4936 5 1843
spec 4901 1 4937
+ 663 1
= 4939 1598
imp 4940 89
all 4941
imp 4942 89
= 809 834
imp 4944 89
all 4945
imp 4946 89
+ 834 1
= 4948 5
imp 4949 89
all 4950
imp 4951 89
imp 4952 3957
imp 4947 4953
= 706 17
imp 4955 89
all 4956
imp 4957 89
= 706 5
imp 4959 89
all 4960
imp 4961 89
imp 123 4962
imp 4958 4963
all 4964
spec 140 6 1843
spec 4965 656 4966
spec 4954 917 4967
mp 1260 4968 1843
spec 117 656 1843
mp 4943 4969 4970
mp 1602 4938 4971
mp 891 4972 1843
intro 4973
intro 4974
gen 4975
gen 4976
mp 4843 1843 4977
mp 4704 4978 1843
intro 4979
mp 4845 4850 4980
intro 4981
mp 4848 4849 4982
intro 4983
mp 4791 4792 4984
intro 4985
mp 1992 1843 4986
* 1606 17
s 4988
= 286 4989
imp 4990 89
all 4991
imp 4992 89
* 1 4989
+ 4994 6
= 127 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4993 5000
imp 5001 89
= 706 4989
imp 5003 89
all 5004
imp 5005 89
+ 4994 142
= 127 5007
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
imp 5006 5012
imp 5013 89
* 1931 127
s 5015
= 2078 5016
imp 5017 89
all 5018
imp 5019 89
* 1 5016
+ 5021 512
= 142 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5020 5027
imp 5028 89
= 7 5016
imp 5030 89
all 5031
imp 5032 89
+ 5021 5
= 142 5034
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5033 5039
imp 5040 89
imp 5041 4509
imp 5029 5042
* 2688 142
s 5044
= 184 5045
imp 5046 89
all 5047
imp 5048 89
* 1 5045
+ 5050 17
= 512 5051
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 5049 5056
imp 5057 89
= 7 5045
imp 5059 89
all 5060
imp 5061 89
+ 5050 5
= 512 5063
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
imp 5062 5068
imp 5069 89
imp 5070 119
imp 5058 5071
all 5072
= 184 532
imp 5074 89
all 5075
imp 5076 89
+ 4859 17
= 656 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5077 5083
imp 5084 89
imp 4867 119
imp 5085 5086
all 5087
all 5088
= 663 606
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 604 5094
imp 5095 89
= 663 761
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 760 5101
imp 5102 89
imp 5103 119
imp 5096 5104
all 5105
all 5106
all 5107
spec 774 17 1843
spec 5108 5 5109
spec 5089 705 5110
spec 5073 127 5111
spec 5043 208 5112
mp 5014 5113 1843
imp 3920 5002
= 7 4989
imp 5116 89
all 5117
imp 5118 89
+ 4994 5
= 127 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5119 5125
imp 5126 89
imp 3922 5127
imp 5128 89
imp 5115 5129
= 2078 707
imp 5131 89
all 5132
imp 5133 89
= 1870 917
imp 5135 89
all 5136
imp 5137 89
* 917 127
s 5139
= 7 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 5
= 142 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
= 286 5016
imp 5154 89
all 5155
imp 5156 89
+ 5021 6
= 142 5158
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 5157 5163
imp 5164 89
imp 4147 5165
imp 4149 5041
imp 5167 89
imp 5166 5168
imp 5169 89
imp 5153 5170
imp 5138 5171
imp 1602 4840
all 5173
spec 5174 142 1843
spec 5172 1 5175
spec 107 705 1843
mp 5134 5176 5177
mp 4704 5178 1843
mp 5115 1843 1843
intro 5180
intro 5181
mp 5130 5179 5182
intro 5183
dne 5184
mp 3920 5185 1843
mp 5002 5114 5186
intro 5187
mp 4679 1843 5188
spec 5043 1 5112
mp 5014 5190 1843
mp 5128 1843 1843
intro 5192
intro 5193
mp 5130 5179 5194
intro 5195
dne 5196
mp 3922 5197 1843
mp 5127 5191 5198
intro 5199
mp 4680 5189 5200
intro 5201
mp 4683 4987 5202
intro 5203
mp 4686 4733 5204
intro 5205
mp 4732 1843 5206
intro 5207
gen 5208
mp 4706 4720 5209
intro 5210
dne 5211
intro 5212
mp 1244 1843 1843
intro 5214
intro 5215
mp 1482 1843 5216
intro 5217
dne 5218
mp 1244 5213 5219
intro 5220
mp 1481 1843 1843
intro 5222
intro 5223
mp 1482 1843 5224
intro 5225
dne 5226
mp 1481 5221 5227
intro 5228
mp 1483 1843 1843
intro 5230
intro 5231
mp 1485 1843 5232
intro 5233
dne 5234
mp 1483 5229 5235
intro 5236
mp 246 1843 1843
intro 5238
intro 5239
mp 1485 1843 5240
intro 5241
dne 5242
mp 246 5237 5243
intro 5244
mp 1486 5245 1843
mp 4689 1843 5246
intro 5247
gen 5248
mp 1488 1843 5249
intro 5250
dne 5251
mp 4677 1843 5252
intro 5253
gen 5254
mp 1491 1843 5255
intro 5256
dne 5257
intro 5258
gen 5259
gen 5260
mp 1581 4676 5261
intro 5262
= 706 4794
imp 5264 89
all 5265
imp 5266 89
+ 4799 142
= 127 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5267 5273
imp 5274 89
= 7 4794
imp 5276 89
all 5277
imp 5278 89
+ 4799 5
= 127 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 4185
imp 5275 5288
* 51 127
s 5290
= 184 5291
imp 5292 89
all 5293
imp 5294 89
* 1 5291
+ 5296 17
= 142 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5295 5302
imp 5303 89
= 7 5291
imp 5305 89
all 5306
imp 5307 89
+ 5296 5
= 142 5309
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
imp 5308 5314
imp 5315 89
imp 5316 119
imp 5304 5317
all 5318
= 656 606
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
imp 604 5324
imp 5325 89
= 656 761
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 760 5331
imp 5332 89
imp 5333 119
imp 5326 5334
all 5335
all 5336
all 5337
spec 774 5 1843
spec 5338 1 5339
spec 772 0 5340
spec 5319 17 5341
spec 5289 0 5342
mp 1218 5343 1843
mp 246 5344 1843
intro 5345
mp 1218 1843 1843
intro 5347
intro 5348
mp 1529 1843 5349
intro 5350
dne 5351
mp 1218 5346 5352
intro 5353
mp 324 1843 1843
intro 5355
intro 5356
mp 1529 1843 5357
intro 5358
dne 5359
mp 324 5354 5360
intro 5361
mp 1530 1843 1843
intro 5363
intro 5364
mp 1532 1843 5365
intro 5366
dne 5367
mp 1530 5362 5368
intro 5369
mp 1532 1843 5240
intro 5371
dne 5372
mp 246 5370 5373
intro 5374
mp 1533 5375 1843
mp 1783 1843 5376
intro 5377
gen 5378
mp 1535 1843 5379
intro 5380
dne 5381
mp 998 1843 5382
intro 5383
gen 5384
mp 1538 1843 5385
intro 5386
dne 5387
intro 5388
gen 5389
mp 1541 5263 5390
intro 5391
imp 1492 89
all 5393
imp 5394 89
imp 1527 5395
all 5396
all 4037
imp 5398 89
ind 1527
spec 4037 0 1843
mp 336 5401 1843
intro 5402
mp 5399 5400 5403
imp 1633 89
all 5405
imp 5406 89
spec 5405 1 1843
imp 1568 1633
imp 1555 5409
spec 1495 5 1843
spec 5410 1 5411
mp 1478 5412 1843
mp 304 5413 1843
mp 1492 5408 5414
intro 5415
mp 5407 1843 5416
intro 5417
spec 5405 208 1843
mp 1520 5419 2812
intro 5420
mp 5407 1843 5421
intro 5422
mp 304 5418 5423
intro 5424
dne 5425
mp 5407 1843 5426
intro 5427
gen 5428
mp 1526 1843 5429
intro 5430
dne 5431
intro 5432
gen 5433
mp 5397 5404 5434
mp 1528 5392 5435
intro 5436
= 2630 1933
imp 5438 89
all 5439
imp 5440 89
+ 1938 707
= 17 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
imp 5441 5447
imp 5448 89
imp 5449 89
imp 1930 5450
imp 5451 89
imp 5452 89
imp 246 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
= 7 529
imp 5462 89
all 5463
imp 5464 89
* 1 529
+ 5466 5
= 656 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 89
imp 5465 5472
imp 5473 89
imp 5474 265
imp 1927 5475
all 5476
all 5477
imp 5478 89
imp 5449 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
all 5485
imp 672 265
imp 3875 5487
all 5488
all 5489
imp 5490 89
imp 3893 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
= 867 836
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 833 5504
imp 5505 89
imp 5506 265
imp 827 5507
all 5508
all 5509
imp 5510 89
imp 823 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
all 5519
all 5520
spec 859 5 1843
spec 5521 1 5522
spec 857 446 5523
spec 5499 183 5524
= 2659 3880
imp 5526 89
all 5527
imp 5528 89
+ 3885 917
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
imp 3878 5538
imp 5539 89
imp 5540 89
imp 246 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
= 2689 4107
imp 5550 89
all 5551
imp 5552 89
+ 4112 1598
= 17 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5553 5559
imp 5560 89
imp 5561 89
imp 4105 5562
imp 5563 89
imp 5564 89
imp 246 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 4147 5449
imp 4149 4086
imp 5575 89
imp 5574 5576
imp 5577 89
= 127 239
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 237 5583
imp 5584 89
= 512 295
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 293 5590
imp 5591 89
imp 284 5592
= 512 309
imp 5594 89
all 5595
imp 5596 89
imp 5597 89
imp 308 5598
imp 5599 89
imp 304 5600
imp 5601 89
imp 5593 5602
imp 5603 89
imp 4713 5604
imp 3875 5605
all 5606
all 5607
= 127 5530
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5529 5613
imp 5614 89
imp 5615 89
imp 5608 5616
imp 5617 89
imp 5618 89
imp 5585 5619
imp 5620 89
imp 5621 89
all 5622
imp 5623 89
spec 5571 5 1843
spec 5622 1 1843
= 231 5291
imp 5627 89
all 5628
imp 5629 89
+ 5296 0
= 142 5631
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 5630 5636
imp 5637 89
= 231 917
imp 5639 89
all 5640
imp 5641 89
= 231 1598
imp 5643 89
all 5644
imp 5645 89
* 51 142
s 5647
= 7 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 5
= 512 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
imp 5661 5287
imp 5646 5662
spec 5477 0 1843
spec 5663 0 5664
spec 383 512 1843
mp 5642 5665 5666
mp 5638 5667 1843
mp 246 1843 5668
= 5 663
imp 5670 89
* 287 512
s 5672
= 286 5673
imp 5674 89
all 5675
imp 5676 89
* 1 5673
+ 5678 6
= 656 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5677 5684
imp 5685 89
+ 287 1
= 5687 1923
imp 5688 89
all 5689
imp 5690 89
= 1080 3085
imp 5692 89
all 5693
imp 5694 89
* 1079 656
s 5696
= 7 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 5
= 663 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
* 1079 142
s 5711
= 7 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 5
= 512 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
imp 5710 5725
imp 5695 5726
imp 843 5474
imp 4102 5728
all 5729
spec 5730 6 1843
spec 5727 208 5731
= 1080 6
imp 5733 89
all 5734
imp 5735 89
imp 3957 5736
spec 190 6 1843
spec 5737 663 5738
mp 1415 5739 1843
mp 5691 5732 5740
imp 284 5686
= 7 5673
imp 5743 89
all 5744
imp 5745 89
+ 5678 5
= 656 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 304 5754
imp 5755 89
imp 5742 5756
= 809 867
imp 5758 89
all 5759
imp 5760 89
* 446 656
s 5762
= 7 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 5
= 663 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
= 286 5697
imp 5777 89
all 5778
imp 5779 89
+ 5702 6
= 663 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5780 5786
imp 5787 89
imp 1566 5788
imp 1568 5710
imp 5790 89
imp 5789 5791
imp 5792 89
imp 5776 5793
imp 5761 5794
* 287 663
s 5796
= 286 5797
imp 5798 89
all 5799
imp 5800 89
* 1 5797
+ 5802 6
= 834 5803
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
imp 5801 5808
imp 5809 89
imp 284 5810
= 7 5797
imp 5812 89
all 5813
imp 5814 89
+ 5802 5
= 834 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5815 5821
imp 5822 89
imp 304 5823
imp 5824 89
imp 5811 5825
imp 5826 89
imp 843 5827
imp 2016 5828
all 5829
spec 5830 5 1843
spec 5795 1 5831
mp 1415 5832 1843
all 5730
s 3077
= 184 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 877
all 5840
all 5841
= 809 3085
imp 5843 89
all 5844
imp 5845 89
imp 768 5776
imp 5846 5847
imp 5842 5848
s 3152
= 184 5850
imp 5851 89
all 5852
imp 5853 89
* 183 867
s 5855
= 7 5856
imp 5857 89
all 5858
imp 5859 89
* 1 5856
+ 5861 5
= 2012 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5860 5867
imp 5868 89
imp 5869 843
imp 5854 5870
all 5871
all 5872
imp 5474 843
imp 4102 5874
imp 5873 5875
all 5876
* 183 2012
s 5878
= 7 5879
imp 5880 89
all 5881
imp 5882 89
* 1 5879
+ 5884 5
= 3077 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5883 5890
imp 5891 89
imp 5892 876
imp 655 5893
all 5894
all 5895
imp 672 876
imp 884 5897
imp 5896 5898
all 5899
all 5900
* 183 3077
s 5902
= 7 5903
imp 5904 89
all 5905
imp 5906 89
* 1 5903
+ 5908 5
= 3152 5909
imp 5910 89
all 5911
imp 5912 89
imp 5913 89
imp 5907 5914
imp 5915 89
= 2012 665
imp 5917 89
all 5918
imp 5919 89
imp 5920 89
imp 662 5921
imp 5922 89
imp 5916 5923
imp 655 5924
all 5925
all 5926
= 834 787
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 785 5932
imp 5933 89
imp 5934 5869
imp 884 5935
imp 5927 5936
all 5937
all 5938
all 5939
* 183 3152
s 5941
= 7 5942
imp 5943 89
all 5944
imp 5945 89
v n13
* 1 5942
+ 5948 5
= 5947 5949
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
imp 5946 5954
imp 5955 89
imp 5956 672
imp 655 5957
all 5958
all 5959
imp 891 5892
imp 884 5961
imp 5960 5962
all 5963
all 5964
all 5965
all 5966
v n14
= 5968 869
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 866 5973
imp 5974 89
imp 5975 672
imp 655 5976
all 5977
all 5978
= 3152 665
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 662 5984
imp 5985 89
imp 891 5986
imp 884 5987
imp 5979 5988
all 5989
all 5990
all 5991
all 5992
all 5993
spec 900 512 1843
spec 5994 142 5995
spec 5967 127 5996
spec 5940 17 5997
spec 5901 1598 5998
spec 5877 5 5999
spec 5849 1 6000
mp 5834 6001 1843
mp 1927 6002 1843
mp 265 6003 1843
mp 5474 5833 6004
mp 5742 1843 1843
intro 6006
intro 6007
mp 5757 6005 6008
intro 6009
dne 6010
mp 284 6011 1843
mp 5686 5741 6012
intro 6013
mp 303 1843 6014
spec 5727 1 5731
mp 5691 6016 5740
mp 5755 1843 1843
intro 6018
intro 6019
mp 5757 6005 6020
intro 6021
dne 6022
mp 304 6023 1843
mp 5754 6017 6024
intro 6025
mp 317 6015 6026
intro 6027
intro 6028
= 25 834
imp 6030 89
all 6031
imp 6032 89
imp 2103 89
imp 6034 3957
imp 136 6035
spec 225 5 1843
spec 6036 663 6037
= 809 6
imp 6039 89
all 6040
imp 6041 89
imp 6042 136
spec 415 5 1843
spec 6043 663 6044
mp 1927 6045 1843
mp 6033 6038 6046
mp 5671 6047 1843
mp 1415 6029 6048
mp 320 1843 6049
intro 6050
* 285 142
s 6052
= 5687 6053
imp 6054 89
all 6055
imp 6056 89
* 1 6053
+ 6058 183
= 512 6059
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
imp 6057 6064
imp 6065 89
imp 973 6066
= 184 6053
imp 6068 89
all 6069
imp 6070 89
+ 6058 17
= 512 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
imp 974 6079
imp 6080 89
imp 6067 6081
imp 6082 89
subst 278 5 663 1843 4209
= 267 867
imp 6085 89
all 6086
imp 6087 89
= 59 2012
imp 6089 89
all 6090
imp 6091 89
= 1 867
imp 277 6093
imp 6092 6094
all 6095
imp 6096 89
imp 6088 6097
imp 6098 89
s 3085
* 6100 142
s 6101
= 286 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 6
= 512 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
imp 6099 6115
imp 6099 89
= 7 6102
imp 6118 89
all 6119
imp 6120 89
+ 6107 5
= 512 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
imp 6117 6129
imp 6130 89
imp 6116 6131
imp 6132 89
* 1923 127
s 6134
= 7 6135
imp 6136 89
all 6137
imp 6138 89
* 1 6135
+ 6140 5
= 142 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6139 6146
imp 6147 89
= 2825 6135
imp 6149 89
all 6150
imp 6151 89
+ 6140 663
= 142 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6152 6158
imp 6159 89
+ 1923 1
* 3085 142
s 6162
= 6161 6163
imp 6164 89
all 6165
imp 6166 89
* 1 6163
+ 6168 834
= 512 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6167 6174
imp 6175 89
= 7 6163
imp 6177 89
all 6178
imp 6179 89
+ 6168 5
= 512 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6180 6186
imp 6187 89
= 663 1
imp 6188 6189
imp 6176 6190
* 3160 512
s 6192
= 184 6193
imp 6194 89
all 6195
imp 6196 89
* 1 6193
+ 6198 17
= 656 6199
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6197 6204
imp 6205 89
= 7 6193
imp 6207 89
all 6208
imp 6209 89
+ 6198 5
= 656 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6210 6216
imp 6217 89
imp 6218 119
imp 6206 6219
all 6220
= 184 5763
imp 6222 89
all 6223
imp 6224 89
+ 5768 17
= 663 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6225 6231
imp 6232 89
imp 5776 119
imp 6233 6234
all 6235
all 6236
= 834 606
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 604 6242
imp 6243 89
= 834 761
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 760 6249
imp 6250 89
imp 6251 119
imp 6244 6252
all 6253
all 6254
all 6255
spec 774 127 1843
spec 6256 17 6257
spec 6237 663 6258
spec 6221 656 6259
spec 6191 1 6260
* 1923 512
s 6262
= 2825 6263
imp 6264 89
all 6265
imp 6266 89
* 1 6263
+ 6268 663
= 656 6269
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
imp 6267 6274
imp 6275 89
= 6161 1923
imp 6277 89
all 6278
imp 6279 89
+ 3085 1
= 6281 3085
imp 6282 89
all 6283
imp 6284 89
* 3085 656
s 6286
= 7 6287
imp 6288 89
all 6289
imp 6290 89
* 1 6287
+ 6292 5
= 663 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6291 6298
imp 6299 89
imp 6300 6188
imp 6285 6301
spec 5730 663 1843
spec 6302 656 6303
spec 107 1598 1843
mp 6280 6304 6305
mp 6276 6306 1843
mp 6160 6261 6307
= 184 569
imp 6309 89
all 6310
imp 6311 89
* 1 569
+ 6313 17
= 512 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6312 6319
imp 6320 89
subst 6321 5 663 1843 1843
mp 6148 6308 6322
subst 6133 656 1 6323 1843
subst 6083 663 5 6084 6324
mp 320 1843 6325
intro 6326
mp 5671 6051 6327
intro 6328
dne 6329
intro 6330
intro 6331
gen 6332
gen 6333
mp 1930 1843 6334
mp 5449 6335 1843
intro 6336
mp 5452 5669 6337
intro 6338
mp 5455 5626 6339
intro 6340
mp 5624 5625 6341
intro 6342
intro 6343
mp 5574 1843 2516
mp 4147 1843 1843
intro 6346
dne 6347
intro 6348
mp 5575 6345 6349
intro 6350
mp 5578 6344 6351
intro 6352
mp 5478 1843 1843
intro 6354
intro 6355
mp 5480 1843 6356
intro 6357
dne 6358
mp 5478 6353 6359
intro 6360
mp 5449 1843 1843
intro 6362
intro 6363
mp 5480 1843 6364
intro 6365
dne 6366
mp 5449 6361 6367
intro 6368
mp 5481 6369 1843
mp 5573 1843 6370
intro 6371
gen 6372
mp 5483 1843 6373
intro 6374
dne 6375
mp 5549 1843 6376
intro 6377
gen 6378
mp 5486 5525 6379
intro 6380
dne 6381
intro 6382
mp 823 1843 1843
intro 6384
intro 6385
mp 1468 1843 6386
intro 6387
dne 6388
mp 823 6383 6389
intro 6390
mp 1467 1843 1843
intro 6392
intro 6393
mp 1468 1843 6394
intro 6395
dne 6396
mp 1467 6391 6397
intro 6398
mp 1469 1843 1843
intro 6400
intro 6401
mp 1471 1843 6402
intro 6403
dne 6404
mp 1469 6399 6405
intro 6406
mp 1471 1843 5240
intro 6408
dne 6409
mp 246 6407 6410
intro 6411
mp 1472 6412 1843
mp 5461 1843 6413
intro 6414
gen 6415
mp 1474 1843 6416
intro 6417
dne 6418
mp 2752 1843 6419
intro 6420
gen 6421
mp 1477 1843 6422
intro 6423
dne 6424
intro 6425
intro 6426
gen 6427
gen 6428
mp 1524 5437 6429
intro 6430
imp 4086 5479
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
spec 5499 17 5524
= 1870 3880
imp 6440 89
all 6441
imp 6442 89
+ 3885 656
= 17 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6443 6449
imp 6450 89
imp 6451 89
imp 3878 6452
imp 6453 89
imp 6454 89
imp 246 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
= 2825 4107
imp 6464 89
all 6465
imp 6466 89
+ 4112 663
= 17 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6475 89
imp 4105 6476
imp 6477 89
imp 6478 89
imp 246 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
= 127 6444
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 6443 6492
imp 6493 89
imp 6494 89
imp 5608 6495
imp 6496 89
imp 6497 89
imp 5585 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
spec 6485 5 1843
spec 6501 1 1843
mp 4086 6335 1843
intro 6506
mp 4089 5669 6507
intro 6508
mp 4092 6505 6509
intro 6510
mp 6503 6504 6511
intro 6512
intro 6513
mp 5574 1843 6349
mp 5575 6515 2516
intro 6516
mp 5578 6514 6517
intro 6518
mp 6432 1843 6356
intro 6520
dne 6521
mp 5478 6519 6522
intro 6523
mp 4086 1843 1843
intro 6525
intro 6526
mp 6432 1843 6527
intro 6528
dne 6529
mp 4086 6524 6530
intro 6531
mp 6433 6532 1843
mp 6487 1843 6533
intro 6534
gen 6535
mp 6435 1843 6536
intro 6537
dne 6538
mp 6463 1843 6539
intro 6540
gen 6541
mp 6438 6439 6542
intro 6543
dne 6544
intro 6545
mp 823 6546 6389
intro 6547
mp 1467 6548 6397
intro 6549
mp 1469 6550 6405
intro 6551
mp 246 6552 6410
intro 6553
mp 1472 6554 1843
mp 4098 1843 6555
intro 6556
gen 6557
mp 1474 1843 6558
intro 6559
dne 6560
mp 1811 1843 6561
intro 6562
gen 6563
mp 1477 1843 6564
intro 6565
dne 6566
intro 6567
intro 6568
gen 6569
gen 6570
mp 1496 6431 6571
intro 6572
spec 961 1 1843
imp 136 974
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
= 59 2207
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
imp 973 6584
imp 6585 89
imp 6586 89
all 6587
+ 1 51
= 6589 51
imp 6590 89
spec 1205 6589 1843
imp 392 2193
spec 204 0 1843
spec 6593 1 6594
imp 1290 392
spec 1303 5 1843
spec 6596 1 6597
mp 916 6598 1843
mp 392 6595 6599
subst 967 1 0 1843 2242
mp 2192 6600 6601
intro 6602
+ 0 51
= 6589 6604
= 8 2
imp 6606 998
spec 40 1 1843
spec 39 0 6608
spec 6607 51 6609
+ 5 51
= 6611 1
= 1 6604
spec 3 51 1843
refl 6604
law 6615
subst 6613 6604 51 6614 6616
subst 6612 51 6604 6617 1843
mp 6605 6610 6618
mp 206 6603 6619
intro 6620
mp 6591 6592 6621
imp 779 974
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
spec 6625 1 1843
imp 427 89
spec 221 1 1843
spec 220 17 6630
spec 1316 1 1843
mp 973 6632 1843
= 70 127
imp 6634 89
all 6635
imp 6636 89
= 70 150
imp 6638 89
all 6639
imp 6640 89
imp 6641 997
imp 6637 6642
spec 1331 1 1843
spec 1330 5 6644
spec 6643 51 6645
imp 1418 1824
imp 6647 89
imp 6648 89
imp 348 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
all 6655
imp 6656 89
imp 6657 997
spec 1457 1 1843
spec 1456 17 6659
= 231 266
imp 6661 89
all 6662
imp 6663 89
imp 966 392
imp 6664 6665
imp 123 392
imp 388 6667
all 6668
spec 140 51 1843
spec 6669 266 6670
spec 6666 1 6671
spec 117 51 1843
mp 6664 6672 6673
mp 966 1843 1843
intro 6675
intro 6676
mp 972 1843 6677
intro 6678
dne 6679
mp 966 6674 6680
mp 392 6660 6681
mp 427 6682 1843
spec 6658 5 6683
mp 1363 6684 1843
mp 431 6646 6685
mp 6583 6686 1843
mp 1312 6633 6687
intro 6688
mp 6629 6631 6689
mp 136 1843 6690
mp 973 6691 1843
intro 6692
mp 6576 6628 6693
intro 6694
intro 6695
mp 6583 1843 1843
intro 6697
intro 6698
mp 6585 1843 6699
intro 6700
dne 6701
mp 6583 6696 6702
intro 6703
mp 6585 1843 2945
intro 6705
dne 6706
mp 973 6704 6707
intro 6708
mp 6586 6709 1843
mp 6627 1843 6710
intro 6711
gen 6712
mp 6588 6622 6713
intro 6714
dne 6715
mp 6579 1843 6716
intro 6717
gen 6718
mp 960 6574 6719
intro 6720
dne 6721
gen 6722
mp 1464 6573 6723
intro 6724
imp 6657 89
all 6726
spec 961 17 1843
* 142 1
= 6729 17
imp 6730 89
all 6731
imp 6732 89
= 6729 5
imp 6734 89
all 6735
imp 6736 89
* 512 1
= 6738 17
imp 6739 89
all 6740
imp 6741 89
= 6738 5
imp 6743 89
all 6744
imp 6745 89
imp 997 6746
imp 6742 6747
* 656 1
= 6749 17
imp 6750 89
all 6751
imp 6752 89
= 6749 5
imp 6754 89
all 6755
imp 6756 89
imp 997 6757
imp 6753 6758
all 6759
spec 1027 127 1843
spec 6760 1 6761
spec 6748 5 6762
imp 1962 364
all 6764
all 6765
imp 6766 1981
imp 6767 89
imp 6768 89
imp 348 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 6746
imp 1909 6778
spec 1335 127 1843
spec 6779 1 6780
mp 507 6781 1843
mp 6657 6782 1843
mp 6737 6763 6783
imp 6766 2864
imp 6785 89
imp 6786 89
imp 348 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 6658
imp 2016 364
all 6797
all 6798
imp 6799 2118
imp 6800 89
imp 6801 89
imp 348 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6777 997
imp 6810 6811
all 6812
imp 3081 364
all 6814
all 6815
imp 6816 3101
imp 6817 89
imp 6818 89
imp 348 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 1446
all 6828
all 6829
imp 2817 6830
spec 1451 127 1843
spec 6831 17 6832
mp 147 6833 1843
spec 6813 1 6834
spec 6796 5 6835
mp 6657 6836 1843
mp 1363 6837 1843
mp 431 6784 6838
mp 6733 1843 6839
intro 6840
gen 6841
mp 6727 6728 6842
intro 6843
dne 6844
intro 6845
gen 6846
intro 6847
intro 6848
gen 6849
gen 6850
mp 1458 6725 6851
intro 6852
imp 2981 364
all 6854
all 6855
imp 6856 3002
imp 6857 89
imp 6858 89
imp 348 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 3042 364
all 6868
all 6869
imp 6870 3063
imp 6871 89
imp 6872 89
imp 348 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 6737
+ 3077 656
= 184 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 364
all 6888
all 6889
+ 867 142
s 6891
* 6892 5
s 6893
= 809 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 127
= 17 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
imp 6907 89
imp 6890 6908
imp 6909 89
imp 6910 89
imp 348 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6919 6746
all 6920
imp 6766 2091
imp 6922 89
imp 6923 89
imp 348 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6799 2035
imp 6933 89
imp 6934 89
imp 348 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
+ 3152 656
= 184 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 364
all 6949
all 6950
+ 2012 142
s 6952
* 6953 5
s 6954
= 809 6955
imp 6956 89
all 6957
imp 6958 89
* 1 6955
+ 6960 127
= 17 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6959 6966
imp 6967 89
imp 6968 89
imp 6951 6969
imp 6970 89
imp 6971 89
imp 348 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 6980 1023
all 6981
all 6982
imp 6943 6983
spec 1410 142 1843
spec 6984 17 6985
mp 6932 6986 1843
spec 6921 1 6987
spec 6882 5 6988
imp 655 364
all 6990
all 6991
imp 6992 2147
imp 6993 89
imp 6994 89
imp 348 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
subst 7003 127 143 3237 1843
mp 6867 6989 7004
mp 405 1843 7005
intro 7006
gen 7007
mp 146 1843 7008
intro 7009
dne 7010
intro 7011
intro 7012
gen 7013
gen 7014
intro 7015
gen 7016
gen 7017
mp 1452 6853 7018
intro 7019
+ 834 917
= 184 7021
imp 7022 89
all 7023
imp 7024 89
imp 7025 364
all 7026
all 7027
+ 656 705
s 7029
* 7030 5
s 7031
= 809 7032
imp 7033 89
all 7034
imp 7035 89
* 1 7032
+ 7037 127
= 17 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
imp 7045 89
imp 7028 7046
imp 7047 89
imp 7048 89
imp 348 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 7057 1023
all 7058
imp 1407 7059
all 7060
imp 3302 364
all 7062
all 7063
imp 7064 3323
imp 7065 89
imp 7066 89
imp 348 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
all 7073
imp 7074 89
imp 7075 997
all 7076
ind 1407
imp 2103 1023
spec 1338 5 1843
spec 7079 1 7080
imp 1418 3355
imp 7082 89
imp 7083 89
imp 348 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 6657 2103
imp 7092 7093
imp 6777 119
imp 6795 7095
all 7096
spec 1367 17 1843
spec 7097 5 7098
spec 7094 1 7099
mp 1363 7100 1843
imp 6992 1663
imp 7102 89
imp 7103 89
imp 348 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
subst 7112 2215 17 2221 1843
mp 1290 7101 7113
mp 119 7081 7114
intro 7115
gen 7116
mp 7077 7078 7117
+ 867 663
= 184 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 364
all 7124
all 7125
+ 663 512
s 7127
* 7128 5
s 7129
= 809 7130
imp 7131 89
all 7132
imp 7133 89
* 1 7130
+ 7135 127
= 17 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
imp 7143 89
imp 7126 7144
imp 7145 89
imp 7146 89
imp 348 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
all 7153
imp 7154 89
s 148
* 7156 1
= 5 7157
imp 7158 89
imp 7155 7159
imp 7160 89
imp 7161 89
all 7162
s 1369
= 184 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 364
all 7169
all 7170
s 1378
* 7172 5
s 7173
= 809 7174
imp 7175 89
all 7176
imp 7177 89
* 1 7174
+ 7179 127
= 17 7180
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 7178 7185
imp 7186 89
imp 7187 89
imp 7171 7188
imp 7189 89
imp 7190 89
imp 348 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
s 7119
= 184 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 364
all 7205
all 7206
s 7128
* 7208 5
s 7209
= 809 7210
imp 7211 89
all 7212
imp 7213 89
* 1 7210
+ 7215 127
= 17 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7214 7221
imp 7222 89
imp 7223 89
imp 7207 7224
imp 7225 89
imp 7226 89
imp 348 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
+ 2012 834
= 184 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 364
all 7241
all 7242
* 7164 5
s 7244
= 809 7245
imp 7246 89
all 7247
imp 7248 89
* 1 7245
+ 7250 127
= 17 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
imp 7258 89
imp 7243 7259
imp 7260 89
imp 7261 89
imp 348 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
+ 512 127
s 7271
* 7272 1
= 5 7273
imp 7274 89
imp 7270 7275
imp 7276 89
imp 7277 89
all 7278
imp 7279 89
imp 7235 7280
spec 1300 150 1843
spec 7281 1 7282
+ 127 6
s 150
+ 142 183
= 7286 1
+ 5 127
+ 51 7288
= 1 7156
= 7156 1
+ 7288 51
+ 17 142
+ 7293 51
= 7294 1
+ 5 1910
+ 17 231
+ 51 25
= 7297 7298
+ 127 8
+ 5 128
= 7300 7301
all 7302
spec 34 5 1843
spec 7303 51 7304
spec 7299 127 7305
+ 5 2212
+ 17 3713
= 7308 25
refl 7307
law 7310
subst 7309 2212 1910 3787 7311
+ 7293 1
+ 17 143
= 7313 7314
= 174 7300
all 7316
spec 23 5 1843
spec 7317 127 7318
spec 7315 51 7319
subst 7295 7307 7296 7312 7320
subst 7295 7296 7289 7306 7321
s 7288
= 1 7294
+ 7288 0
s 7325
+ 7293 0
s 7327
= 7328 208
add0 7288
law 7330
refl 7326
law 7332
subst 7329 7325 7288 7331 7333
addS 7288 0
law 7335
subst 7295 7326 7323 7334 7336
refl 7292
law 7338
subst 7324 7292 7323 7337 7339
= 7156 208
spec 3785 5 3786
refl 7285
law 7343
subst 7341 150 7288 7342 7344
subst 7291 7323 7292 7340 7345
subst 7291 7292 7289 7322 7346
subst 7290 7285 7289 7347 7344
+ 127 1895
+ 142 1776
= 7350 1
+ 51 150
+ 51 148
= 7353 231
refl 7352
law 7355
subst 7354 150 7288 7342 7356
spec 3705 5 3711
subst 7351 7352 7289 7357 7358
= 7286 143
= 25 42
spec 15 5 1843
spec 7361 51 7362
= 1 2207
= 2207 1
s 2543
= 2216 208
add0 5
law 7368
refl 7366
law 7370
subst 7367 2543 5 7369 7371
addS 5 0
law 7373
subst 7365 7366 6 7372 7374
refl 6611
law 7376
subst 7364 6611 6 7375 7377
subst 3967 6611 1895 7363 7378
refl 7284
law 7380
subst 7360 6 1895 7379 7381
subst 7287 7349 7289 7359 7382
subst 7287 7289 7285 7348 7383
subst 7112 7284 7285 7384 1843
mp 7199 7283 7385
subst 278 5 7157 1843 4209
* 1 7156
* 5 7272
= 7389 1
* 1 17
* 1 142
+ 7391 7392
+ 1 7393
* 7272 5
= 1 7395
= 7395 1
+ 51 7293
* 7398 1
+ 127 512
+ 51 7400
* 7401 5
= 7402 1
* 7293 1
+ 55 7404
* 7400 5
+ 232 7406
= 7407 1
+ 1 7404
+ 5 7406
= 7410 8
= 7406 1
+ 70 6729
* 512 5
+ 163 7414
= 7415 1
+ 7391 6729
* 5 127
+ 7418 7414
+ 7418 1
= 7419 7420
* 1 512
= 6738 7422
spec 66 142 1843
spec 7423 1 7424
refl 7417
law 7426
subst 7421 6729 7392 7425 7427
+ 1 7414
= 7415 7429
* 1 127
= 401 7431
spec 66 17 1843
spec 7432 1 7433
refl 7413
law 7435
subst 7430 70 7391 7434 7436
subst 7416 7417 7393 7428 7437
* 7400 1
+ 401 6738
= 7439 7440
+ 142 5
* 7442 1
+ 6729 59
= 7443 7444
all 7445
spec 80 17 1843
spec 7446 142 7447
spec 7441 1 7448
subst 7412 7413 7393 7438 7449
refl 7409
law 7451
subst 7411 7404 7393 7450 7452
+ 1 7406
= 7407 7454
spec 56 1 1843
refl 7405
law 7457
subst 7455 55 1 7456 7458
subst 7408 7409 7394 7453 7459
* 7401 1
+ 55 7439
= 7461 7462
* 1895 1
+ 55 59
= 7464 7465
all 7466
spec 80 51 1843
spec 7467 7293 7468
spec 7463 1 7469
subst 7403 7405 7394 7460 7470
= 7395 64
= 7272 1
+ 7400 51
= 7474 1
+ 17 3701
+ 127 231
+ 51 128
= 7477 7478
+ 142 8
+ 5 143
= 7480 7481
all 7482
spec 34 17 1843
spec 7483 51 7484
spec 7479 142 7485
+ 127 3715
= 7487 128
refl 7308
law 7489
subst 7488 3713 3701 3721 7490
+ 7400 1
+ 127 1913
= 7492 7493
+ 7442 1
= 7495 7480
all 7496
spec 23 17 1843
spec 7497 142 7498
spec 7494 51 7499
subst 7475 7308 7476 7491 7500
subst 7475 7476 7398 7486 7501
s 7293
= 1 7474
+ 7400 0
s 7505
= 7506 208
add0 7293
law 7508
refl 7328
law 7510
subst 7507 7327 7293 7509 7511
addS 7293 0
law 7513
subst 7475 7328 7503 7512 7514
refl 7294
law 7516
subst 7504 7294 7503 7515 7517
= 7272 208
spec 3719 17 3720
refl 7156
law 7521
subst 7519 148 7293 7520 7522
subst 7473 7503 7294 7518 7523
subst 7473 7294 7398 7502 7524
refl 7157
law 7526
subst 7472 7156 7398 7525 7527
subst 7397 7399 7394 7471 7528
subst 7396 7157 7394 7529 7527
* 1 7398
* 5 7401
= 7532 1
* 1 7293
+ 52 7534
* 5 51
* 5 7400
+ 7536 7537
= 7538 1
+ 1 7534
+ 5 7537
= 7541 8
* 5 128
+ 7418 59
= 7543 7544
spec 74 1 1843
spec 73 17 7546
spec 7545 142 7547
refl 7540
law 7549
subst 7542 7534 7393 7548 7550
+ 1 7537
= 7538 7552
spec 53 1 1843
refl 7535
law 7555
subst 7553 52 1 7554 7556
subst 7539 7540 7394 7551 7557
* 5 231
+ 7536 59
= 7559 7560
spec 73 51 7546
spec 7561 7293 7562
subst 7533 7535 7394 7558 7563
= 7389 59
refl 7388
law 7566
subst 7565 7156 7398 7525 7567
subst 7390 7531 7394 7564 7568
subst 7390 7394 7157 7530 7569
= 6738 69
imp 7571 89
all 7572
imp 7573 89
imp 6742 7574
= 6749 69
imp 7576 89
all 7577
imp 7578 89
imp 6753 7579
all 7580
spec 412 127 1843
spec 7581 1 7582
spec 7575 7156 7583
imp 7270 6746
spec 7585 1 1843
mp 7155 7586 1843
mp 6737 7584 7587
subst 6746 7388 7157 7570 7588
subst 6746 7157 5 7387 7589
intro 7590
mp 7158 1843 1843
intro 7592
intro 7593
mp 7160 1843 7594
intro 7595
dne 7596
mp 7158 7591 7597
intro 7598
mp 7155 1843 1843
intro 7600
intro 7601
mp 7160 1843 7602
intro 7603
dne 7604
mp 7155 7599 7605
intro 7606
mp 7161 7607 1843
mp 6733 1843 7608
intro 7609
gen 7610
mp 7163 7386 7611
intro 7612
dne 7613
intro 7614
gen 7615
intro 7616
gen 7617
mp 7061 7118 7618
intro 7619
gen 7620
gen 7621
mp 1411 7020 7622
intro 7623
imp 1602 364
all 7625
all 7626
imp 7627 1800
imp 7628 89
imp 7629 89
imp 348 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7627 1622
imp 7639 89
imp 7640 89
imp 348 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 119
imp 7638 7650
all 7651
all 7652
imp 1367 7653
all 7654
imp 367 4011
imp 7656 89
imp 7657 89
imp 348 7658
imp 7659 89
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 1230 119
imp 7666 7667
all 7668
all 7669
ind 1367
spec 1231 1 1843
mp 1230 7672 1843
subst 967 1 51 7673 2242
spec 1231 5 1843
mp 7666 7675 1843
subst 2103 51 1 7674 7676
intro 7677
intro 7678
gen 7679
gen 7680
mp 7670 7671 7681
= 17 451
imp 7683 89
imp 6657 7684
imp 7685 89
imp 7686 89
all 7687
imp 1927 364
all 7689
all 7690
imp 7691 3841
imp 7692 89
imp 7693 89
imp 348 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
= 5 715
imp 7703 89
imp 6777 7704
imp 7705 89
imp 7706 89
all 7707
imp 7708 89
imp 7702 7709
spec 1300 17 1843
spec 7710 5 7711
mp 7638 7712 1843
= 17 715
imp 7714 89
imp 6777 7715
imp 7716 89
imp 7717 89
all 7718
imp 7691 1947
imp 7720 89
imp 7721 89
imp 348 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 3875 364
all 7731
all 7732
imp 7733 3894
imp 7734 89
imp 7735 89
imp 348 7736
imp 7737 89
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
all 7742
imp 7743 89
* 707 1
= 5 7745
imp 7746 89
imp 6943 7747
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7744 7752
spec 1300 127 1843
spec 7753 5 7754
mp 7730 7755 1843
= 4690 1
mp 7714 1843 1843
intro 7758
intro 7759
mp 7716 1843 7760
intro 7761
dne 7762
subst 1560 17 715 7763 4518
= 4690 7745
imp 6799 4532
imp 7766 89
imp 7767 89
imp 348 7768
imp 7769 89
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
all 7774
imp 7775 89
imp 6943 2103
imp 7776 7777
imp 6816 4558
imp 7779 89
imp 7780 89
imp 348 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 119
imp 6827 7790
all 7791
spec 7792 5 1843
spec 7778 1 7793
= 127 712
imp 7795 89
imp 6795 7796
mp 6795 1843 1843
intro 7798
intro 7799
mp 7797 1843 7800
intro 7801
dne 7802
mp 6795 7794 7803
mp 6777 1843 1843
intro 7805
intro 7806
mp 7716 1843 7807
intro 7808
dne 7809
mp 6777 7804 7810
refl 712
law 7812
subst 7765 5 1 7811 7813
subst 7757 715 17 7764 7814
mp 7795 1843 1843
intro 7816
intro 7817
mp 7797 1843 7818
intro 7819
dne 7820
subst 4509 712 17 7815 7821
mp 4508 1843 7822
intro 7823
gen 7824
mp 7719 7756 7825
intro 7826
dne 7827
mp 37 1843 7828
intro 7829
gen 7830
mp 7688 7713 7831
intro 7832
dne 7833
intro 7834
intro 7835
gen 7836
gen 7837
intro 7838
gen 7839
mp 7655 7682 7840
mp 1368 7624 7841
intro 7842
spec 92 5 1843
subst 1023 5 1 1843 7844
intro 7845
gen 7846
gen 7847
mp 1339 7843 7848
intro 7849
imp 4070 89
all 7851
spec 485 5 1843
mp 388 7853 1843
= 17 58
imp 7855 89
imp 916 7856
imp 7857 89
imp 7858 89
all 7859
imp 2361 364
all 7861
all 7862
= 706 2366
imp 7864 89
all 7865
imp 7866 89
+ 2371 142
= 17 7868
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 7867 7873
imp 7874 89
imp 7875 89
imp 7863 7876
imp 7877 89
imp 7878 89
imp 348 7879
imp 7880 89
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
spec 1300 1 1843
spec 1299 5 7888
subst 7003 17 208 1843 1843
mp 7887 7889 7890
= 6729 127
imp 7892 89
all 7893
imp 7894 89
spec 7893 1 1843
* 142 5
= 7897 1
subst 1560 17 58 1843 4518
= 7897 64
refl 401
law 7901
subst 7900 127 6 1843 7902
subst 7898 58 17 7899 7903
mp 402 7896 7904
intro 7905
intro 7906
mp 7855 1843 1843
intro 7908
intro 7909
mp 7857 1843 7910
intro 7911
dne 7912
mp 7855 7907 7913
intro 7914
mp 916 1843 1843
intro 7916
intro 7917
mp 7857 1843 7918
intro 7919
dne 7920
mp 916 7915 7921
intro 7922
mp 7858 7923 1843
mp 7895 1843 7924
intro 7925
gen 7926
mp 7860 7891 7927
intro 7928
dne 7929
mp 405 1843 7930
intro 7931
gen 7932
mp 7852 7854 7933
intro 7934
dne 7935
intro 7936
intro 7937
gen 7938
gen 7939
mp 1336 7850 7940
intro 7941
= 6729 3422
imp 7943 89
all 7944
= 6738 127
imp 7946 89
all 7947
imp 7948 89
+ 3682 1
= 7950 142
imp 7951 89
all 7952
imp 7953 89
subst 1560 17 0 1843 4518
spec 102 142 1843
subst 6757 0 17 7955 7956
intro 7957
= 128 0
imp 7959 89
all 7960
imp 7961 89
spec 1322 17 1843
+ 3691 1
+ 0 142
= 7964 7965
imp 7966 89
all 7967
imp 7968 89
+ 0 5
= 7495 7970
imp 7971 89
all 7972
imp 7973 89
= 143 0
imp 7975 89
all 7976
imp 7977 89
imp 7974 7978
= 3728 18
imp 7980 89
all 7981
imp 7982 89
imp 7983 3433
all 7984
spec 181 17 1843
spec 7985 0 7986
spec 7979 127 7987
= 7950 7965
imp 7989 89
all 7990
imp 7991 89
= 7964 3682
imp 7993 89
all 7994
imp 7995 89
= 3725 3693
imp 7997 89
all 7998
imp 7999 89
+ 3693 1
= 8001 5
imp 8002 89
all 8003
imp 8004 89
= 3725 5
imp 8006 89
all 8007
imp 8008 89
imp 8005 8009
imp 8000 8010
+ 0 127
+ 512 656
+ 8013 1
= 8014 17
imp 8015 89
all 8016
imp 8017 89
= 8014 5
imp 8019 89
all 8020
imp 8021 89
imp 123 8022
imp 8018 8023
all 8024
+ 17 127
spec 140 8026 1843
spec 8025 3422 8027
spec 8011 8012 8028
= 8026 3422
= 3691 1
imp 8031 8009
spec 125 8026 1843
spec 8032 3422 8033
= 1 3682
spec 3785 17 3786
refl 3422
law 8037
subst 8035 3422 8026 8036 8038
mp 8030 8034 8039
mp 7996 8029 8040
= 143 7965
imp 8042 89
all 8043
imp 8044 89
= 8001 512
imp 8046 89
all 8047
imp 8048 89
imp 2817 8005
imp 8049 8050
+ 1713 1
= 8052 17
imp 8053 89
all 8054
imp 8055 89
= 8052 5
imp 8057 89
all 8058
imp 8059 89
imp 123 8060
imp 8056 8061
all 8062
spec 140 3422 1843
spec 8063 127 8064
spec 8051 8012 8065
mp 7954 8066 1843
= 127 8012
imp 4509 2817
spec 125 127 1843
spec 8069 8012 8070
= 1 7965
spec 3 127 1843
refl 8012
law 8074
subst 8072 8012 127 8073 8075
mp 8068 8071 8076
mp 8045 8067 8077
mp 7992 8041 8078
mp 7969 7988 8079
mp 7962 7963 8080
mp 1783 7958 8081
intro 8082
+ 7414 1
= 8084 142
imp 8085 89
all 8086
imp 8087 89
= 7950 7414
imp 8089 89
all 8090
imp 8091 89
* 656 17
= 8001 8093
imp 8094 89
all 8095
imp 8096 89
+ 8093 1
= 8098 5
imp 8099 89
all 8100
imp 8101 89
imp 8102 8005
imp 8097 8103
spec 8063 6729 8064
spec 8104 127 8105
= 3422 6729
= 3682 1
imp 8108 8005
spec 125 3422 1843
spec 8109 6729 8110
= 1 7414
refl 6729
law 8113
subst 8112 6729 3422 1843 8114
mp 8107 8111 8115
mp 8092 8106 8116
* 512 17
+ 8118 1
= 8119 142
imp 8120 89
all 8121
imp 8122 89
= 8084 8118
imp 8124 89
all 8125
imp 8126 89
* 656 127
= 8098 8128
imp 8129 89
all 8130
imp 8131 89
+ 8128 1
= 8133 5
imp 8134 89
all 8135
imp 8136 89
imp 8137 8102
imp 8132 8138
* 663 127
+ 8140 1
= 8141 17
imp 8142 89
all 8143
imp 8144 89
= 8141 5
imp 8146 89
all 8147
imp 8148 89
imp 123 8149
imp 8145 8150
all 8151
spec 140 6729 1843
spec 8152 7897 8153
spec 8139 127 8154
= 1913 512
imp 8156 89
all 8157
imp 8158 89
= 2003 656
imp 8160 89
all 8161
imp 8162 89
* 656 5
= 8098 8164
imp 8165 89
all 8166
imp 8167 89
imp 123 8168
imp 8163 8169
= 4939 663
imp 8171 89
all 8172
imp 8173 89
* 663 17
+ 8175 1
* 663 5
= 8176 8177
imp 8178 89
all 8179
imp 8180 89
imp 123 8181
imp 8174 8182
all 8183
= 4948 127
imp 8185 89
all 8186
imp 8187 89
* 834 17
+ 8189 1
= 8190 163
imp 8191 89
all 8192
imp 8193 89
imp 123 8194
imp 8188 8195
all 8196
all 8197
spec 172 142 1843
spec 8198 142 8199
spec 8184 1 8200
spec 8170 5 8201
spec 107 142 1843
mp 8159 8202 8203
mp 219 8204 2502
mp 8127 8155 8205
= 7897 127
= 8118 1
imp 8208 8137
spec 125 7897 1843
spec 8209 127 8210
mp 8207 8211 1843
mp 8123 8206 8212
mp 8088 8117 8213
mp 7954 8083 8214
mp 7949 1843 8215
intro 8216
= 6749 142
imp 8218 89
all 8219
imp 8220 89
spec 8219 1 1843
+ 142 6738
= 8223 3682
+ 1 8164
= 8225 3784
= 8164 142
imp 8226 8227
+ 1 8175
= 8229 13
= 8175 5
imp 8230 8231
all 8232
spec 46 6738 1843
spec 8233 127 8234
spec 8228 142 8235
+ 512 8164
= 8237 1
+ 8118 6738
+ 8128 8164
= 8240 1
* 512 25
* 656 150
= 8243 1
= 8243 6749
refl 8242
law 8246
subst 8245 25 5 1843 8247
subst 8244 7414 3682 1843 8248
= 1 8243
* 656 128
+ 8128 6749
= 8251 8252
* 663 8
* 663 1
+ 8177 8255
= 8254 8256
all 8257
spec 74 512 1843
spec 8258 17 8259
spec 8253 1 8260
subst 8250 8242 8239 8261 8247
subst 8241 8242 3682 8249 8262
= 8237 8225
= 1 8128
refl 8118
law 8266
subst 8265 8118 142 1843 8267
refl 8223
law 8269
subst 8264 142 8118 8268 8270
subst 8238 8239 3682 8263 8271
mp 8224 8236 8272
mp 7946 8222 8273
intro 8274
mp 8221 1843 8275
intro 8276
gen 8277
mp 122 1843 8278
intro 8279
dne 8280
mp 7949 1843 8281
intro 8282
mp 215 8217 8283
intro 8284
dne 8285
mp 7949 1843 8286
intro 8287
gen 8288
mp 7945 1843 8289
intro 8290
dne 8291
mp 6733 1843 8292
intro 8293
gen 8294
mp 404 1843 8295
intro 8296
dne 8297
intro 8298
intro 8299
gen 8300
gen 8301
gen 8302
mp 1332 7942 8303
intro 8304
mp 1321 4043 1843
mp 112 8306 4048
intro 8307
gen 8308
mp 1323 8305 8309
intro 8310
= 51 1
imp 8312 89
imp 966 8313
spec 204 51 1843
spec 8314 1 8315
mp 966 8316 6680
subst 967 1 51 1843 2242
mp 8312 8317 8318
intro 8319
spec 1313 1 1843
mp 1312 8321 1843
mp 276 8320 8322
intro 8323
intro 8324
gen 8325
mp 1317 8311 8326
intro 8327
spec 1307 1 1843
spec 1306 51 8329
mp 1312 8330 1843
spec 97 1 1843
mp 97 8331 8332
intro 8333
gen 8334
mp 1314 8328 8335
intro 8336
spec 4191 1 4192
imp 207 136
imp 1023 8339
spec 1006 5 1843
spec 8340 1 8341
mp 997 8342 1843
mp 207 8343 1843
mp 123 8338 8344
spec 1006 1 1843
spec 1005 5 8346
mp 431 8347 1843
mp 999 8348 1843
mp 219 8345 8349
mp 119 1843 8350
intro 8351
subst 278 5 0 1843 4209
subst 119 0 5 8353 1843
intro 8354
= 48 17
imp 8356 89
all 8357
imp 8358 89
spec 992 5 1843
subst 275 1 0 1843 1843
mp 8359 8360 8361
mp 998 8355 8362
subst 967 1 5 8363 2242
mp 119 1843 8364
intro 8365
mp 207 8352 8366
intro 8367
dne 8368
mp 119 1843 8369
intro 8370
subst 2103 0 1 6601 1843
intro 8372
spec 992 1 1843
subst 431 5 0 1843 1843
mp 991 8374 8375
mp 206 8373 8376
mp 119 1843 8377
intro 8378
mp 999 8371 8379
intro 8380
dne 8381
intro 8382
intro 8383
gen 8384
gen 8385
mp 1308 8337 8386
intro 8387
imp 1256 392
all 8389
imp 1303 8390
all 8391
imp 1230 392
all 8393
ind 1303
spec 383 0 1843
subst 392 51 1 7674 8396
intro 8397
gen 8398
mp 8394 8395 8399
= 5 451
imp 8401 89
imp 6657 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 7649 8407
spec 1300 5 1843
spec 8408 1 8409
mp 1256 8410 1843
subst 278 5 1291 1843 4209
= 231 446
imp 8413 89
all 8414
imp 8415 89
= 231 705
imp 8417 89
all 8418
imp 8419 89
= 231 712
imp 8421 89
all 8422
imp 8423 89
imp 392 8424
imp 8420 8425
spec 399 183 1843
spec 8426 1 8427
spec 383 17 1843
mp 8416 8428 8429
imp 6657 392
spec 8431 1 1843
mp 1290 8432 1843
mp 392 8430 8433
subst 392 1291 5 8412 8434
intro 8435
mp 1292 1843 1843
intro 8437
intro 8438
mp 1294 1843 8439
intro 8440
dne 8441
mp 1292 8436 8442
intro 8443
mp 1290 1843 1843
intro 8445
intro 8446
mp 1294 1843 8447
intro 8448
dne 8449
mp 1290 8444 8450
intro 8451
mp 1295 8452 1843
mp 388 1843 8453
intro 8454
gen 8455
mp 1297 8411 8456
intro 8457
dne 8458
intro 8459
gen 8460
intro 8461
gen 8462
mp 8392 8400 8463
mp 1304 8388 8464
intro 8465
imp 7688 89
= 127 715
imp 8468 89
imp 6777 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
= 142 7745
imp 8475 89
imp 6943 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
spec 8479 1 1843
= 142 341
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 340 8487
imp 8488 89
= 656 356
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 355 8494
imp 8495 89
imp 4747 8496
imp 1415 8497
all 8498
all 8499
imp 8500 4783
imp 8501 89
imp 8502 89
imp 8489 8503
imp 8504 89
imp 8505 89
all 8506
imp 8507 89
spec 6775 17 1843
= 267 4794
imp 8510 89
all 8511
imp 8512 89
+ 4799 51
= 127 8514
imp 8515 89
all 8516
imp 8517 89
imp 8518 89
imp 8513 8519
imp 8520 89
= 351 4809
imp 8522 89
all 8523
imp 8524 89
+ 4814 349
= 512 8526
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 8525 8531
imp 8532 89
imp 891 8533
imp 1260 8534
all 8535
all 8536
imp 8537 4705
imp 8538 89
imp 8539 89
imp 8521 8540
imp 8541 89
spec 8506 5 1843
mp 8521 1843 1843
+ 1649 1
= 8545 4869
imp 8546 89
all 8547
imp 8548 89
+ 4874 1648
= 656 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8549 8555
imp 8556 89
imp 4867 8557
imp 4854 8558
= 351 4903
imp 8560 89
all 8561
imp 8562 89
+ 4908 349
= 663 8564
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 8563 8569
imp 8570 89
imp 672 8571
imp 3875 8572
all 8573
spec 8574 5 1843
spec 8559 1 8575
mp 1602 8576 4971
mp 891 8577 1843
intro 8578
intro 8579
gen 8580
gen 8581
mp 8537 1843 8582
mp 4704 8583 1843
intro 8584
mp 8539 8544 8585
intro 8586
mp 8542 8543 8587
intro 8588
mp 8508 8509 8589
intro 8590
mp 6777 1843 8591
+ 1265 1
= 8593 4989
imp 8594 89
all 8595
imp 8596 89
+ 4994 1264
= 127 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8597 8603
imp 8604 89
spec 5043 715 5112
mp 5014 8606 1843
+ 1420 1
= 8608 5016
imp 8609 89
all 8610
imp 8611 89
+ 5021 1419
= 142 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8612 8618
imp 8619 89
imp 5153 8620
imp 5138 8621
imp 1602 8534
all 8623
spec 8624 142 1843
spec 8622 1 8625
mp 5134 8626 5177
mp 4704 8627 1843
mp 8605 8607 8628
mp 8468 8592 8629
intro 8630
mp 8471 8482 8631
intro 8632
mp 8481 1843 8633
intro 8634
gen 8635
mp 4706 4720 8636
intro 8637
dne 8638
intro 8639
mp 1246 1843 5216
intro 8641
dne 8642
mp 1244 8640 8643
intro 8644
mp 924 1843 1843
intro 8646
intro 8647
mp 1246 1843 8648
intro 8649
dne 8650
mp 924 8645 8651
intro 8652
mp 1247 1843 1843
intro 8654
intro 8655
mp 1249 1843 8656
intro 8657
dne 8658
mp 1247 8653 8659
intro 8660
mp 348 1843 1843
intro 8662
intro 8663
mp 1249 1843 8664
intro 8665
dne 8666
mp 348 8661 8667
intro 8668
mp 1250 8669 1843
mp 8474 1843 8670
intro 8671
gen 8672
mp 1252 1843 8673
intro 8674
dne 8675
mp 8467 1843 8676
intro 8677
gen 8678
mp 1255 1843 8679
intro 8680
dne 8681
intro 8682
gen 8683
gen 8684
mp 1301 8466 8685
intro 8686
= 17 51
spec 5289 51 5342
mp 1218 8689 1843
mp 348 8690 1843
intro 8691
mp 1220 1843 5349
intro 8693
dne 8694
mp 1218 8692 8695
intro 8696
mp 367 1843 1843
intro 8698
intro 8699
mp 1220 1843 8700
intro 8701
dne 8702
mp 367 8697 8703
intro 8704
mp 1221 1843 1843
intro 8706
intro 8707
mp 1223 1843 8708
intro 8709
dne 8710
mp 1221 8705 8711
intro 8712
mp 1223 1843 8664
intro 8714
dne 8715
mp 348 8713 8716
intro 8717
mp 1224 8718 1843
mp 8688 1843 8719
intro 8720
gen 8721
mp 1226 1843 8722
intro 8723
dne 8724
mp 1098 1843 8725
intro 8726
gen 8727
mp 1229 1843 8728
intro 8729
dne 8730
intro 8731
gen 8732
mp 1232 8687 8733
intro 8734
imp 527 1205
all 8736
all 8737
= 7 6
imp 8739 89
all 8740
imp 8741 89
= 7 183
imp 8743 89
all 8744
imp 8745 89
imp 8746 1205
spec 8737 208 1843
spec 8747 1 8748
spec 107 208 1843
mp 8742 8749 8750
gen 8751
intro 8752
all 8747
imp 8737 8754
all 8755
= 7 0
imp 8757 89
all 8758
imp 8759 89
imp 8760 1205
all 8761
ind 8737
spec 196 1 1843
imp 112 201
imp 250 8765
= 809 17
imp 8767 89
all 8768
imp 8769 89
imp 123 3957
imp 8770 8771
all 8772
spec 140 208 1843
spec 8773 0 8774
spec 8766 1 8775
mp 8760 8776 1843
mp 112 8777 4048
mp 195 8764 8778
intro 8779
dne 8780
intro 8781
gen 8782
mp 8762 8763 8783
spec 1018 1 1843
imp 8313 966
imp 392 8786
spec 225 51 1843
spec 8787 1 8788
spec 2195 1 2196
mp 112 8790 4048
subst 206 0 1 1843 2201
mp 206 1843 8792
intro 8793
mp 2193 8791 8794
mp 392 8789 8795
refl 51
law 8797
subst 276 51 1 1843 8798
mp 276 1843 8799
intro 8800
mp 8313 8796 8801
mp 966 8785 8802
mp 974 8803 1843
imp 973 1176
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 567 1205
spec 8810 1 1843
mp 527 8811 1843
mp 966 8316 1843
mp 8312 8813 8318
intro 8814
mp 277 8812 8815
imp 641 89
imp 973 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
spec 8820 1 1843
imp 1023 997
imp 6637 8824
spec 1027 1 1843
spec 1026 5 8826
spec 8825 17 8827
mp 431 8828 1843
mp 6637 8829 1843
mp 275 2943 8830
intro 8831
mp 8806 8823 8832
intro 8833
intro 8834
mp 431 1843 1843
intro 8836
intro 8837
mp 1200 1843 8838
intro 8839
dne 8840
mp 431 8835 8841
intro 8842
mp 1200 1843 2945
intro 8844
dne 8845
mp 973 8843 8846
intro 8847
mp 1201 8848 1843
mp 8822 1843 8849
intro 8850
gen 8851
mp 1203 8816 8852
intro 8853
dne 8854
intro 8855
mp 527 1843 1843
intro 8857
intro 8858
mp 1009 1843 8859
intro 8860
dne 8861
mp 527 8856 8862
intro 8863
mp 1009 1843 6677
intro 8865
dne 8866
mp 966 8864 8867
intro 8868
mp 1010 1843 1843
intro 8870
intro 8871
mp 1012 1843 8872
intro 8873
dne 8874
mp 1010 8869 8875
intro 8876
mp 1012 1843 8838
intro 8878
dne 8879
mp 431 8877 8880
intro 8881
mp 1013 8882 1843
mp 8809 1843 8883
intro 8884
gen 8885
mp 1015 8804 8886
intro 8887
dne 8888
mp 1204 1843 8889
intro 8890
imp 92 89
imp 973 8892
imp 8893 89
spec 1202 1 1843
spec 92 1 1843
mp 92 2943 8896
intro 8897
mp 8894 8895 8898
intro 8899
mp 1204 1843 8900
intro 8901
mp 974 8891 8902
intro 8903
dne 8904
mp 1204 1843 8905
intro 8906
* 266 1
= 8908 5
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 1199 8913
imp 8914 89
spec 1202 266 1843
mp 1199 1843 1843
spec 102 266 1843
subst 8912 0 1 6601 8918
mp 8912 8917 8919
intro 8920
mp 8915 8916 8921
intro 8922
mp 1204 1843 8923
intro 8924
mp 207 8907 8925
intro 8926
dne 8927
intro 8928
intro 8929
= 7 142
imp 8931 89
all 8932
imp 8933 89
imp 8934 1205
spec 8935 1 1843
imp 136 201
imp 884 8937
spec 8773 5 8774
spec 8938 17 8939
mp 527 8940 1843
spec 6043 17 6044
mp 730 8942 1843
mp 523 8941 8943
mp 567 8936 8944
intro 8945
gen 8946
mp 8737 8930 8947
intro 8948
gen 8949
intro 8950
gen 8951
mp 8756 8784 8952
mp 8738 8753 8953
mp 1206 8735 8954
intro 8955
imp 1192 89
imp 2402 8957
imp 966 8958
all 8959
s 266
+ 8961 1
* 266 266
= 8962 8963
imp 8964 89
all 8965
imp 8966 89
= 8962 1049
imp 8968 89
all 8969
imp 8970 89
imp 219 8957
imp 966 8972
all 8973
imp 8974 1199
imp 8971 8975
imp 1188 8976
spec 1183 266 1843
spec 8977 51 8978
+ 266 0
= 8980 266
spec 1186 0 1843
= 8980 1
+ 51 51
= 1 8984
= 8984 1
+ 51 0
s 8987
= 8988 208
add0 51
law 8990
refl 8988
law 8992
subst 8989 8987 51 8991 8993
addS 51 0
law 8995
subst 8986 8988 266 8994 8996
refl 8984
law 8998
subst 8985 8984 266 8997 8999
refl 266
law 9001
subst 1193 266 8984 9000 9002
+ 8984 0
add0 8984
law 9005
= 8980 2534
refl 8980
law 9008
subst 9007 266 8984 9000 9009
subst 8983 9004 8984 9006 9010
subst 8983 8984 266 9003 9011
mp 8981 8982 9012
intro 9013
mp 1188 8979 9014
+ 8961 51
= 9016 8963
spec 8965 51 1843
= 9016 1
+ 51 8984
+ 51 9020
= 1 8963
= 8963 1
* 8984 8984
= 9024 1
+ 8984 8984
+ 8984 1
+ 51 231
= 9027 9028
+ 1895 1
+ 51 8
= 9030 9031
all 9032
spec 23 51 1843
spec 9033 51 9034
spec 9029 8984 9035
* 51 8984
+ 9037 9037
= 9038 1
+ 8984 9037
= 9040 9027
= 9037 1
+ 1035 1035
= 9043 1
+ 51 1035
= 9045 231
spec 56 51 1843
refl 9045
law 9048
subst 9046 1035 51 9047 9049
+ 1 1035
= 9043 9051
refl 9043
law 9053
subst 9052 1035 51 9047 9054
subst 9044 9045 8984 9050 9055
* 51 231
+ 1035 55
= 9057 9058
* 51 8
+ 232 55
= 9060 9061
all 9062
spec 74 51 1843
spec 9063 51 9064
spec 9059 51 9065
subst 9042 9043 8984 9056 9066
refl 9040
law 9068
subst 9041 9037 8984 9067 9069
+ 1 9037
= 9038 9071
refl 9038
law 9073
subst 9072 9037 8984 9067 9074
subst 9039 9040 9026 9070 9075
* 8984 1
+ 55 55
= 9077 9078
spec 7467 51 7468
spec 9079 8984 9080
subst 9025 9038 9026 9076 9081
subst 9025 9026 9021 9036 9082
* 8984 266
= 9084 9077
refl 9084
law 9086
subst 9085 266 8984 9000 9087
* 1 266
= 8963 9089
refl 8963
law 9091
subst 9090 266 8984 9000 9092
subst 9023 9084 9024 9088 9093
subst 9023 9024 9021 9083 9094
subst 9022 8963 9021 9095 9092
+ 9020 51
= 9097 1
+ 8984 51
+ 51 9099
= 9100 231
spec 9029 51 9035
refl 9100
law 9103
subst 9101 9099 9020 9102 9104
+ 9020 1
+ 51 9027
= 9106 9107
spec 9033 8984 9034
spec 9108 51 9109
subst 9098 9100 9021 9105 9110
= 9016 6589
= 8961 1
s 8984
= 1 9099
= 9099 1
s 9004
= 9117 208
refl 9117
law 9119
subst 9118 9004 8984 9006 9120
addS 8984 0
law 9122
subst 9116 9117 9114 9121 9123
refl 9099
law 9125
subst 9115 9099 9114 9124 9126
= 8961 208
refl 8961
law 9129
subst 9128 266 8984 9000 9130
subst 9113 9114 9099 9127 9131
subst 9113 9099 9020 9102 9132
refl 9016
law 9134
subst 9112 8961 9020 9133 9135
subst 9019 9097 9021 9111 9136
subst 9019 9021 8963 9096 9137
mp 9017 9018 9138
intro 9139
mp 8967 9015 9140
spec 2440 1 2441
spec 2439 51 9142
mp 966 9143 1843
mp 2402 9144 1843
mp 2430 2431 9145
intro 9146
intro 9147
intro 9148
gen 9149
mp 8960 9141 9150
mp 1199 8956 9151
intro 9152
= 1055 142
imp 9154 89
all 9155
imp 9156 89
= 706 1049
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 9157 9162
imp 9163 89
imp 9164 123
all 9165
imp 9166 1176
imp 966 9167
all 9168
imp 9169 89
imp 271 9170
imp 9171 89
imp 284 9172
imp 9172 284
imp 9174 89
imp 9173 9175
spec 1174 5 1843
mp 9174 1843 1843
intro 9178
intro 9179
mp 9176 9177 9180
intro 9181
dne 9182
mp 271 1843 1843
imp 427 8817
imp 966 9185
spec 9186 1 1843
mp 966 9187 1843
imp 3957 89
imp 9189 427
spec 1045 5 1843
spec 9190 1 9191
imp 9164 89
all 9193
spec 1096 17 1843
= 706 142
imp 9196 89
all 9197
imp 9198 89
spec 196 127 1843
* 446 446
+ 9201 1
= 9202 142
imp 9203 89
all 9204
imp 9205 89
= 706 9201
imp 9207 89
all 9208
imp 9209 89
* 705 705
= 2078 9211
imp 9212 89
all 9213
imp 9214 89
+ 9211 1
= 9216 5
imp 9217 89
all 9218
imp 9219 89
= 2078 5
imp 9221 89
all 9222
imp 9223 89
imp 9220 9224
imp 9215 9225
= 1870 17
imp 9227 89
all 9228
imp 9229 89
= 1870 5
imp 9231 89
all 9232
imp 9233 89
imp 123 9234
imp 9230 9235
all 9236
* 183 183
spec 140 446 1843
spec 9237 9238 9239
spec 9226 127 9240
mp 9210 9241 1843
= 9202 487
imp 9243 89
all 9244
imp 9245 89
= 9216 1140
imp 9247 89
all 9248
imp 9249 89
= 1141 5
imp 9251 89
all 9252
imp 9253 89
imp 9254 9220
imp 9250 9255
* 707 707
+ 9257 1
= 9258 17
imp 9259 89
all 9260
imp 9261 89
= 9258 5
imp 9263 89
all 9264
imp 9265 89
imp 123 9266
imp 9262 9267
all 9268
* 1 1
spec 140 9238 1843
spec 9269 9270 9271
spec 9256 127 9272
= 9216 69
imp 9274 89
all 9275
imp 9276 89
imp 4962 9277
imp 4958 9278
= 2078 127
imp 9280 89
all 9281
imp 9282 89
+ 4690 1
= 9284 163
imp 9285 89
all 9286
imp 9287 89
imp 123 9288
imp 9283 9289
all 9290
= 1870 127
imp 9292 89
all 9293
imp 9294 89
* 917 17
+ 9296 1
= 9297 163
imp 9298 89
all 9299
imp 9300 89
imp 123 9301
imp 9295 9302
all 9303
all 9304
spec 172 183 1843
spec 9305 1 9306
spec 9291 183 9307
spec 9279 1 9308
imp 136 4962
imp 1113 9310
= 2078 17
imp 9312 89
all 9313
imp 9314 89
imp 123 9224
imp 9315 9316
all 9317
spec 140 183 1843
spec 9318 5 9319
spec 9311 1 9320
mp 8770 9321 1843
= 1055 512
imp 9323 89
all 9324
imp 9325 89
= 2078 1049
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
imp 9326 9331
imp 9332 89
imp 9333 136
spec 9334 1 1843
mp 9164 9335 1843
mp 123 9322 9336
mp 3957 9309 9337
mp 3957 9338 9337
mp 9246 9273 9339
mp 9157 1843 1843
intro 9341
intro 9342
mp 9163 1843 9343
intro 9344
dne 9345
mp 9157 9340 9346
mp 9206 9242 9347
mp 9199 9200 9348
mp 89 1843 9349
intro 9350
gen 9351
mp 9194 9195 9352
intro 9353
dne 9354
intro 9355
mp 1043 9192 9356
mp 219 9188 9357
mp 275 9358 1843
intro 9359
intro 9360
intro 9361
gen 9362
mp 9169 9184 9363
intro 9364
mp 9172 9183 9365
intro 9366
intro 9367
intro 9368
gen 9369
gen 9370
mp 1184 9153 9371
intro 9372
mp 966 1843 6680
imp 1156 89
all 9375
spec 1096 5 1843
imp 3957 974
imp 1559 9378
imp 1023 9379
spec 1108 5 1843
spec 9380 17 9381
mp 6637 9382 1843
mp 271 9383 1843
= 809 183
imp 9385 89
all 9386
imp 9387 89
imp 201 3957
imp 9388 9389
spec 4965 208 4966
spec 9390 17 9391
imp 136 6042
spec 190 5 1843
spec 9393 1 9394
imp 9164 136
spec 9396 1 1843
mp 1156 9397 1843
mp 123 9395 9398
mp 188 9392 9399
imp 9164 8934
spec 1138 17 1843
mp 1559 1843 1843
intro 9403
intro 9404
mp 1565 1843 9405
intro 9406
dne 9407
mp 1559 9402 9408
spec 9401 1 9409
mp 1156 9410 1843
mp 567 9400 9411
mp 884 9384 9412
mp 1566 9413 1843
mp 89 1843 9414
intro 9415
gen 9416
mp 9376 9377 9417
intro 9418
dne 9419
intro 9420
intro 9421
intro 9422
gen 9423
mp 1166 9374 9424
intro 9425
intro 9426
mp 1170 1843 9427
mp 966 8785 1843
mp 974 9429 1843
imp 9333 123
all 9431
imp 9432 8817
imp 966 9433
spec 9434 1 1843
imp 1783 89
spec 1002 1 1843
spec 1001 17 9437
= 64 17
spec 273 5 1843
* 5 17
= 9441 1
= 1 69
= 70 7391
spec 66 5 1843
spec 9444 1 9445
refl 59
law 9447
subst 9443 59 64 9446 9448
subst 9442 59 17 1843 9449
mp 9439 9440 9450
intro 9451
mp 275 9438 9452
= 0 17
spec 6593 17 6594
spec 6666 17 6671
mp 6664 9456 6673
mp 1559 9457 1843
mp 637 9455 9458
mp 9454 9459 7955
intro 9460
mp 9436 9453 9461
mp 206 9462 8792
intro 9463
mp 2193 8791 9464
mp 392 8789 9465
= 5 17
imp 3957 6034
spec 204 5 1843
spec 9468 17 9469
mp 884 9470 1843
= 70 17
spec 53 5 1843
subst 9472 51 1 8318 9473
subst 9443 59 5 9474 9448
subst 2103 59 17 1843 9475
mp 9467 9471 9476
intro 9477
mp 276 9478 8799
intro 9479
mp 8313 9466 9480
mp 966 9435 9481
= 1141 142
imp 9483 89
all 9484
imp 9485 89
* 127 127
+ 9487 1
= 9488 512
imp 9489 89
all 9490
imp 9491 89
imp 9492 9334
= 1141 656
imp 9494 89
all 9495
imp 9496 89
= 1055 656
imp 9498 89
all 9499
imp 9500 89
= 1870 1049
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9501 9506
imp 9507 89
imp 9508 123
imp 9497 9509
all 9510
spec 1160 127 1843
spec 9511 5 9512
spec 9493 1 9513
+ 496 1
= 9515 142
imp 9516 89
all 9517
imp 9518 89
= 1141 496
imp 9520 89
all 9521
imp 9522 89
* 142 127
= 9488 9524
imp 9525 89
all 9526
imp 9527 89
+ 9524 1
= 9529 5
imp 9530 89
all 9531
imp 9532 89
= 9488 5
imp 9534 89
all 9535
imp 9536 89
imp 9533 9537
imp 9528 9538
* 142 142
+ 9540 1
= 9541 17
imp 9542 89
all 9543
imp 9544 89
= 9541 5
imp 9546 89
all 9547
imp 9548 89
imp 123 9549
imp 9545 9550
all 9551
spec 140 487 1843
spec 9552 69 9553
spec 9539 127 9554
= 25 17
imp 9556 89
all 9557
imp 9558 89
= 9488 7897
imp 9560 89
all 9561
imp 9562 89
imp 136 9563
imp 2506 9564
= 143 512
imp 9566 89
all 9567
imp 9568 89
= 162 7414
imp 9570 89
all 9571
imp 9572 89
imp 123 9573
imp 9569 9574
all 9575
= 1913 127
imp 9577 89
all 9578
imp 9579 89
= 8119 163
imp 9581 89
all 9582
imp 9583 89
imp 123 9584
imp 9580 9585
all 9586
all 9587
spec 172 5 1843
spec 9588 17 9589
spec 9576 5 9590
spec 9565 5 9591
imp 132 89
imp 779 89
imp 9594 511
spec 221 17 1843
spec 9595 5 9596
mp 9593 9597 1843
mp 523 9592 9598
spec 107 5 1843
mp 9559 9599 9600
mp 9523 9555 9601
= 69 127
= 496 1
imp 9604 9533
spec 125 69 1843
spec 9605 127 9606
mp 9603 9607 1843
mp 9519 9602 9608
mp 9486 9514 9609
mp 9164 9610 1843
intro 9611
gen 9612
mp 9166 9482 9613
mp 275 9614 9452
mp 89 1843 9615
intro 9616
all 9396
spec 9434 5 1843
mp 271 9619 1843
= 9488 142
imp 9621 89
all 9622
imp 9623 89
= 9541 512
imp 9625 89
all 9626
imp 9627 89
imp 9333 779
imp 9628 9629
spec 9511 17 9512
spec 9630 1 9631
= 9488 496
imp 9633 89
all 9634
imp 9635 89
= 9541 9524
imp 9637 89
all 9638
imp 9639 89
imp 9533 9549
imp 9640 9641
* 512 512
+ 9643 1
= 9644 17
imp 9645 89
all 9646
imp 9647 89
= 9644 5
imp 9649 89
all 9650
imp 9651 89
imp 123 9652
imp 9648 9653
all 9654
spec 140 1140 1843
spec 9655 69 9656
spec 9642 127 9657
= 128 127
imp 9659 89
all 9660
imp 9661 89
= 143 142
imp 9663 89
all 9664
imp 9665 89
= 9541 7897
imp 9667 89
all 9668
imp 9669 89
imp 779 9670
imp 9666 9671
= 8119 7414
imp 9673 89
all 9674
imp 9675 89
imp 123 9676
imp 8159 9677
all 9678
= 2003 127
imp 9680 89
all 9681
imp 9682 89
= 8098 163
imp 9684 89
all 9685
imp 9686 89
imp 123 9687
imp 9683 9688
all 9689
all 9690
spec 172 17 1843
spec 9691 17 9692
spec 9679 17 9693
spec 9672 5 9694
spec 107 17 1843
mp 9662 9695 9696
mp 132 9697 1843
mp 9636 9658 9698
mp 9519 9699 9608
mp 9624 9632 9700
mp 9164 9701 1843
intro 9702
gen 9703
mp 9618 9620 9704
mp 6637 9705 1843
mp 89 1843 9706
intro 9707
mp 215 9617 9708
intro 9709
dne 9710
mp 89 1843 9711
intro 9712
gen 9713
mp 430 1843 9714
intro 9715
dne 9716
intro 9717
mp 527 9718 8862
intro 9719
mp 966 9720 8867
intro 9721
mp 1010 9722 8875
intro 9723
mp 431 9724 8880
intro 9725
mp 1013 9726 1843
mp 89 1843 9727
intro 9728
gen 9729
mp 1015 9430 9730
intro 9731
dne 9732
intro 9733
dne 9734
intro 9735
mp 1166 1843 1843
intro 9737
intro 9738
mp 1168 1843 9739
intro 9740
dne 9741
mp 1166 9736 9742
intro 9743
mp 1168 1843 6677
intro 9745
dne 9746
mp 966 9744 9747
intro 9748
mp 1169 9749 1843
intro 9750
mp 1171 9428 9751
intro 9752
gen 9753
mp 1175 9373 9754
intro 9755
spec 1045 1 1843
spec 1044 5 9757
= 809 127
imp 9759 89
all 9760
imp 9761 89
spec 196 17 1843
+ 1049 1
= 9764 127
imp 9765 89
all 9766
imp 9767 89
= 706 9238
imp 9769 89
all 9770
imp 9771 89
+ 9238 1
= 9773 5
imp 9774 89
all 9775
imp 9776 89
imp 9777 4962
imp 9772 9778
* 208 208
spec 9318 9780 9319
spec 9779 17 9781
mp 1153 1843 1843
intro 9783
intro 9784
mp 1155 1843 9785
intro 9786
dne 9787
mp 1153 9782 9788
= 9764 1140
imp 9790 89
all 9791
imp 9792 89
= 9773 9487
imp 9794 89
all 9795
imp 9796 89
imp 9537 9777
imp 9797 9798
= 9202 17
imp 9800 89
all 9801
imp 9802 89
= 9202 5
imp 9804 89
all 9805
imp 9806 89
imp 123 9807
imp 9803 9808
all 9809
spec 140 9780 1843
spec 9810 487 9811
spec 9799 17 9812
= 9773 163
imp 9814 89
all 9815
imp 9816 89
imp 201 9817
imp 884 9818
= 809 142
imp 9820 89
all 9821
imp 9822 89
* 446 17
+ 9824 1
= 9825 7897
imp 9826 89
all 9827
imp 9828 89
imp 123 9829
imp 9823 9830
all 9831
* 705 17
+ 9833 1
= 9834 163
imp 9835 89
all 9836
imp 9837 89
imp 123 9838
imp 1113 9839
all 9840
all 9841
spec 172 208 1843
spec 9842 5 9843
spec 9832 208 9844
spec 9819 5 9845
mp 527 9846 1843
mp 527 9847 1843
mp 9793 9813 9848
mp 1145 9849 1843
mp 9768 9789 9850
mp 9762 9763 9851
intro 9852
mp 1008 9758 9853
intro 9854
intro 9855
gen 9856
gen 9857
gen 9858
mp 1161 9756 9859
intro 9860
imp 1156 567
imp 1559 9862
spec 1135 5 1843
spec 9863 1 9864
mp 271 9865 1843
mp 1074 9866 1843
intro 9867
gen 9868
intro 9869
gen 9870
mp 1139 9861 9871
intro 9872
= 184 17
imp 9874 89
all 9875
imp 9876 89
spec 196 5 1843
= 1141 17
imp 9879 89
all 9880
imp 9881 89
= 184 1140
imp 9883 89
all 9884
imp 9885 89
= 809 9487
imp 9887 89
all 9888
imp 9889 89
imp 9537 3957
imp 9890 9891
spec 4965 487 4966
spec 9892 5 9893
spec 1131 5 1843
mp 271 9895 1843
mp 9886 9894 9896
= 1141 487
imp 9898 89
all 9899
imp 9900 89
= 9488 1140
imp 9902 89
all 9903
imp 9904 89
imp 9254 9537
imp 9905 9906
spec 9552 9270 9553
spec 9907 5 9908
= 9488 69
imp 9910 89
all 9911
imp 9912 89
imp 136 9913
imp 132 9914
spec 9588 1 9589
spec 170 5 9916
spec 9915 1 9917
mp 123 9918 1843
mp 123 9919 1843
mp 9901 9909 9920
mp 1067 1843 1843
intro 9922
intro 9923
mp 1073 1843 9924
intro 9925
dne 9926
mp 1067 9921 9927
mp 9882 9897 9928
mp 9877 9878 9929
intro 9930
mp 215 4205 9931
intro 9932
intro 9933
gen 9934
gen 9935
mp 1136 9873 9936
intro 9937
+ 233 1
= 9939 487
imp 9940 89
all 9941
imp 9942 89
= 7 233
imp 9944 89
all 9945
imp 9946 89
= 184 4794
imp 9948 89
all 9949
imp 9950 89
+ 4794 1
= 9952 5
imp 9953 89
all 9954
imp 9955 89
imp 9956 201
imp 9951 9957
s 55
spec 8773 9959 8774
spec 9958 9270 9960
= 208 9959
imp 3966 201
spec 125 208 1843
spec 9963 9959 9964
= 1 233
= 233 1
spec 15 1 1843
spec 14 51 9968
= 1 6611
s 2534
= 7366 208
refl 9971
law 9973
subst 9972 2534 1 2550 9974
addS 1 0
law 9976
subst 6612 9971 208 9975 9977
refl 6589
law 9979
subst 9970 6589 208 9978 9980
= 233 208
refl 9959
law 9983
subst 9982 55 1 7456 9984
subst 9967 208 6589 9981 9985
subst 9967 6589 231 9969 9986
subst 9966 9959 231 9987 9984
subst 3966 6589 231 9969 9981
subst 3966 231 9959 9988 9989
mp 9962 9965 9990
mp 9947 9961 9991
= 9952 1140
imp 9993 89
all 9994
imp 9995 89
imp 9254 9956
imp 9996 9997
+ 5291 1
= 9999 17
imp 10000 89
all 10001
imp 10002 89
= 9999 5
imp 10004 89
all 10005
imp 10006 89
imp 123 10007
imp 10003 10008
all 10009
spec 140 9959 1843
spec 10010 9270 10011
spec 9998 9270 10012
= 9952 69
imp 10014 89
all 10015
imp 10016 89
imp 123 10017
imp 388 10018
imp 271 10019
= 9952 163
imp 10021 89
all 10022
imp 10023 89
imp 123 10024
imp 388 10025
imp 1559 10026
all 10027
all 10028
spec 1125 51 1843
spec 10029 1 10030
spec 10028 1 10031
spec 10020 1 10032
mp 966 10033 1843
mp 966 6674 1843
mp 392 10034 10035
spec 107 1 1843
mp 107 10036 10037
mp 9943 10013 10038
= 9270 9270
= 487 1
imp 10041 9254
spec 125 9270 1843
spec 10042 9270 10043
refl 9270
law 10045
mp 10040 10044 10046
mp 1059 10039 10047
mp 9943 9992 10048
intro 10049
gen 10050
mp 1132 9938 10051
intro 10052
= 1115 9833
imp 10054 89
all 10055
imp 10056 89
* 512 127
s 10058
+ 10059 1
* 707 127
= 10060 10061
imp 10062 89
all 10063
imp 10064 89
+ 10061 1
= 10066 5
imp 10067 89
all 10068
imp 10069 89
= 10060 5
imp 10071 89
all 10072
imp 10073 89
imp 10070 10074
imp 10065 10075
* 656 142
s 10077
+ 10078 1
= 10079 17
imp 10080 89
all 10081
imp 10082 89
= 10079 5
imp 10084 89
all 10085
imp 10086 89
imp 123 10087
imp 10083 10088
all 10089
s 163
spec 140 10091 1843
spec 10090 1648 10092
spec 10076 70 10093
+ 161 51
+ 10095 1
= 10096 9833
imp 10097 89
all 10098
imp 10099 89
= 1115 10095
imp 10101 89
all 10102
imp 10103 89
+ 10058 51
= 10060 10105
imp 10106 89
all 10107
imp 10108 89
+ 10105 1
= 10110 5
imp 10111 89
all 10112
imp 10113 89
imp 10114 10074
imp 10109 10115
+ 163 51
spec 10090 10117 10092
spec 10116 1648 10118
= 10091 10117
= 1114 1
imp 10121 10074
spec 125 10091 1843
spec 10122 10117 10123
+ 51 7418
= 1 10095
= 10095 1
+ 7418 51
* 17 142
+ 10129 1
+ 1 10129
= 10130 10131
spec 15 7418 1843
spec 10132 51 10133
= 10095 6589
= 6729 7392
spec 66 127 1843
spec 10136 5 10137
refl 10117
law 10139
subst 10135 163 7418 10138 10140
subst 10127 10128 10125 10134 10141
subst 10126 10117 10125 10142 10140
s 7418
+ 10129 51
= 1 10145
= 10145 1
+ 7418 0
s 10148
+ 10129 0
s 10150
= 10151 208
add0 7418
law 10153
refl 10149
law 10155
subst 10152 10148 7418 10154 10156
addS 7418 0
law 10158
subst 10147 10149 10144 10157 10159
refl 10128
law 10161
subst 10146 10128 10144 10160 10162
= 1114 208
refl 10091
law 10165
subst 10164 163 7418 10138 10166
subst 10121 10144 10128 10163 10167
subst 10121 10128 10125 10134 10168
subst 10121 10125 10117 10143 10169
mp 10120 10124 10170
mp 10104 10119 10171
+ 161 17
+ 10173 1
= 10174 9833
imp 10175 89
all 10176
imp 10177 89
= 10096 10173
imp 10179 89
all 10180
imp 10181 89
+ 10058 127
= 10110 10183
imp 10184 89
all 10185
imp 10186 89
+ 10183 1
= 10188 5
imp 10189 89
all 10190
imp 10191 89
imp 10192 10114
imp 10187 10193
+ 10077 51
+ 10195 1
= 10196 17
imp 10197 89
all 10198
imp 10199 89
= 10196 5
imp 10201 89
all 10202
imp 10203 89
imp 123 10204
imp 10200 10205
all 10206
+ 163 5
spec 140 10117 1843
spec 10207 10208 10209
spec 10194 1648 10210
= 162 161
imp 10212 89
all 10213
imp 10214 89
+ 10058 1
= 10216 10058
imp 10217 89
all 10218
imp 10219 89
+ 10058 5
= 10110 10221
imp 10222 89
all 10223
imp 10224 89
imp 392 10225
imp 10220 10226
+ 10077 1
= 10228 10077
imp 10229 89
all 10230
imp 10231 89
+ 10077 17
+ 10233 1
+ 10077 5
= 10234 10235
imp 10236 89
all 10237
imp 10238 89
imp 123 10239
imp 10232 10240
all 10241
* 663 512
+ 10243 1
= 10244 127
imp 10245 89
all 10246
imp 10247 89
+ 10243 17
+ 10249 1
= 10250 150
imp 10251 89
all 10252
imp 10253 89
imp 123 10254
imp 10248 10255
all 10256
all 10257
spec 159 163 1843
spec 10258 163 10259
spec 10242 51 10260
spec 10227 5 10261
spec 107 163 1843
mp 10215 10262 10263
mp 388 10264 1843
mp 10182 10211 10265
= 10208 1648
= 10173 1
imp 10268 10192
spec 125 10208 1843
spec 10269 1648 10270
+ 5 7418
= 1 9833
= 9833 1
* 1910 5
* 3701 17
= 10276 1
+ 232 163
+ 4793 161
= 10279 1
+ 5 163
+ 17 161
= 10282 25
refl 10281
law 10284
subst 10283 163 7418 10138 10285
+ 1 161
= 10279 10287
spec 56 5 1843
refl 10278
law 10290
subst 10288 232 5 10289 10291
subst 10280 10281 10272 10286 10292
* 3701 1
+ 55 6729
= 10294 10295
spec 7467 127 7468
spec 10296 5 10297
subst 10277 10278 10272 10293 10298
= 9833 7391
refl 1648
law 10301
subst 10300 446 1910 3804 10302
subst 10274 10275 10272 10299 10303
subst 10273 1648 10272 10304 10302
+ 7418 5
spec 10132 5 10133
= 10173 42
refl 10208
law 10309
subst 10308 163 7418 10138 10310
subst 10268 10306 10272 10307 10311
subst 10268 10272 1648 10305 10312
mp 10267 10271 10313
mp 10178 10266 10314
mp 10100 10172 10315
mp 10057 10094 10316
= 2078 142
imp 10318 89
all 10319
imp 10320 89
= 10066 7897
imp 10322 89
all 10323
imp 10324 89
imp 136 10325
imp 10321 10326
= 1870 512
imp 10328 89
all 10329
imp 10330 89
= 9297 7414
imp 10332 89
all 10333
imp 10334 89
imp 123 10335
imp 10331 10336
all 10337
= 2825 127
imp 10339 89
all 10340
imp 10341 89
* 1598 17
+ 10343 1
= 10344 163
imp 10345 89
all 10346
imp 10347 89
imp 123 10348
imp 10342 10349
all 10350
all 10351
spec 172 446 1843
spec 10352 17 10353
spec 10338 5 10354
spec 10327 1 10355
mp 1113 10356 1843
mp 123 10357 1843
mp 9838 10317 10358
intro 10359
intro 10360
intro 10361
gen 10362
gen 10363
gen 10364
gen 10365
mp 1126 10053 10366
intro 10367
imp 8688 89
imp 6034 974
imp 10369 10370
imp 1023 10371
spec 1103 5 1843
spec 10372 1 10373
mp 997 10374 1843
= 51 5
spec 8314 5 8315
mp 271 10377 1843
subst 278 5 51 1843 4209
mp 10376 10378 10379
intro 10380
mp 1099 10375 10381
spec 9468 1 9469
mp 201 10383 1843
mp 202 10382 10384
intro 10385
intro 10386
intro 10387
gen 10388
gen 10389
mp 1109 10368 10390
intro 10391
mp 970 1843 1843
intro 10393
intro 10394
mp 972 1843 10395
intro 10396
dne 10397
spec 969 5 10398
mp 997 10399 1843
mp 1099 10400 1843
mp 119 1843 10401
intro 10402
intro 10403
intro 10404
intro 10405
gen 10406
gen 10407
mp 1104 10392 10408
intro 10409
= 1055 183
imp 10411 89
all 10412
imp 10413 89
= 5687 1049
imp 10415 89
all 10416
imp 10417 89
imp 10418 89
imp 10414 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 1096 10424
all 10425
= 1055 0
imp 10427 89
all 10428
imp 10429 89
= 231 1049
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10430 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
ind 1096
spec 10438 0 1843
mp 1042 10442 1843
intro 10443
mp 10440 10441 10444
= 1055 705
imp 10446 89
all 10447
imp 10448 89
= 2568 1049
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10449 10454
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 1156 10459
spec 1092 5 1843
spec 10460 1 10461
mp 1074 10462 1843
mp 1090 1843 10463
intro 10464
gen 10465
mp 1095 1843 10466
intro 10467
dne 10468
intro 10469
gen 10470
mp 10426 10445 10471
mp 1097 10410 10472
intro 10473
= 9764 183
imp 10475 89
all 10476
imp 10477 89
* 285 285
= 5687 10479
imp 10480 89
all 10481
imp 10482 89
imp 10483 89
imp 10478 10484
imp 10485 89
spec 1088 208 1843
* 287 287
= 7 10488
imp 10489 89
all 10490
imp 10491 89
imp 10492 89
imp 9777 10493
imp 10494 89
= 8 9238
imp 10496 89
all 10497
imp 10498 89
= 1049 1
imp 10499 10500
imp 9777 10501
spec 229 9780 1843
spec 10502 6 10503
= 1080 5
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10509 2720
spec 1045 6 1843
spec 10510 9780 10511
mp 10419 10512 1843
mp 10478 10504 10513
mp 1071 1843 1843
intro 10515
intro 10516
mp 1073 1843 10517
intro 10518
dne 10519
mp 1071 10514 10520
spec 1062 208 1843
subst 10495 9780 6 10521 10522
mp 10486 10487 10523
intro 10524
mp 1090 1843 10525
intro 10526
spec 1088 1 1843
imp 136 9254
imp 1145 10529
= 9488 17
imp 10531 89
all 10532
imp 10533 89
imp 123 9537
imp 10534 10535
all 10536
spec 140 9270 1843
spec 10537 5 10538
spec 10530 6 10539
mp 1067 10540 9927
mp 3949 10541 3964
mp 10414 1843 10542
mp 10418 10543 1843
intro 10544
mp 10421 10528 10545
intro 10546
mp 1090 1843 10547
intro 10548
mp 10419 10527 10549
intro 10550
dne 10551
intro 10552
gen 10553
gen 10554
mp 1093 10474 10555
intro 10556
spec 107 9270 1843
mp 1059 1843 10558
spec 1053 1 1843
mp 1053 10559 10560
intro 10561
gen 10562
mp 1063 10557 10563
intro 10564
s 9270
+ 1 1
+ 10566 10567
= 10568 9780
spec 1051 10567 1843
+ 5 5
+ 1047 10571
= 10572 1
+ 1 9270
+ 1 10574
+ 51 10575
= 1 1049
* 231 231
* 1895 1895
= 10579 1
+ 231 10574
spec 9033 1 9034
spec 9032 10574 10582
* 1 231
+ 9057 10584
* 51 1895
* 5 1895
+ 10586 10587
= 10588 1
+ 231 10584
+ 1895 10587
= 10591 9030
= 10587 1
+ 52 9270
+ 7536 487
+ 1 487
= 10595 10596
refl 10594
law 10598
subst 10597 52 1 7554 10599
spec 7561 1 7562
subst 10593 10594 10574 10600 10601
refl 10590
law 10603
subst 10592 10584 10574 10602 10604
+ 1 10587
= 10588 10606
= 10586 1
+ 1035 232
= 10609 1
+ 51 55
+ 51 232
= 10612 231
refl 10611
law 10614
subst 10613 55 1 7456 10615
+ 1 232
= 10609 10617
refl 9058
law 10619
subst 10618 1035 51 9047 10620
subst 10610 10611 231 10616 10621
spec 9059 1 9065
subst 10608 9058 231 10622 10623
refl 10585
law 10625
subst 10607 9057 231 10624 10626
subst 10589 10590 10581 10605 10627
spec 7467 1 7468
spec 7466 231 10629
subst 10580 10585 10581 10628 10630
subst 10580 10581 10576 10583 10631
* 231 208
* 1895 6
= 10634 7464
refl 10633
law 10636
subst 10635 208 231 9989 10637
* 1 6
= 1049 10639
refl 9780
law 10641
subst 10640 208 231 9989 10642
subst 10500 10633 10578 10638 10643
subst 10500 10578 10576 10632 10644
subst 10577 9780 10576 10645 10642
+ 51 9270
+ 10647 10567
+ 51 487
+ 10649 10571
= 10650 1
+ 9270 10567
+ 51 10652
+ 487 10571
+ 51 10654
= 10655 231
= 10654 1
+ 9270 1
+ 1 10658
+ 487 5
+ 5 10660
= 10661 8
= 1055 10596
spec 15 9270 1843
spec 10663 1 10664
refl 10659
law 10666
subst 10662 10658 10574 10665 10667
+ 487 8
+ 5 1055
= 10669 10670
+ 1140 8
+ 5 1141
= 10672 10673
all 10674
spec 34 9270 1843
spec 10675 1 10676
spec 10671 1 10677
subst 10657 10659 10575 10668 10678
refl 10653
law 10680
subst 10656 10652 10575 10679 10681
+ 10649 1
+ 51 1055
= 10683 10684
spec 9033 9270 9034
spec 10685 10567 10686
subst 10651 10653 10576 10682 10687
+ 1 10571
= 10572 10689
= 1047 1
+ 9270 51
spec 10663 51 10664
+ 487 51
= 1 10694
= 10694 1
+ 9270 0
s 10697
+ 487 0
s 10699
= 10700 208
add0 9270
law 10702
refl 10698
law 10704
subst 10701 10697 9270 10703 10705
addS 9270 0
law 10707
subst 10696 10698 10566 10706 10708
refl 10692
law 10710
subst 10695 10692 10566 10709 10711
subst 10691 10692 10647 10693 10712
refl 10568
law 10714
subst 10690 10566 10647 10713 10715
subst 10573 10648 10576 10688 10716
subst 10573 10576 9780 10646 10717
mp 10569 10570 10718
intro 10719
gen 10720
mp 1054 10565 10721
intro 10722
imp 219 89
spec 703 1 1843
spec 702 5 10725
mp 10724 10726 1843
mp 201 1843 10727
intro 10728
dne 10729
intro 10730
gen 10731
gen 10732
mp 1046 10723 10733
intro 10734
+ 1029 0
= 10736 0
spec 1032 0 1843
= 10736 1
+ 0 0
add0 0
law 10741
= 10736 2534
mul0 0
law 10744
refl 10736
law 10746
subst 10743 1029 0 10745 10747
subst 10739 10740 0 10742 10748
mp 10737 10738 10749
intro 10750
mp 1034 1843 10751
= 8987 1035
spec 1037 0 1843
= 8987 1
= 1 1035
refl 1035
law 10757
subst 10756 1035 51 9047 10758
subst 10755 51 1035 10759 8991
mp 10753 10754 10760
intro 10761
mp 1039 10752 10762
intro 10763
mp 1042 10735 10764
intro 10765
* 142 59
= 10767 17
spec 7947 59 1843
* 512 69
= 10770 1
* 7897 1
* 8118 5
= 10773 1
= 10773 64
refl 10772
law 10776
subst 10775 7897 127 1843 10777
subst 10774 401 17 1843 10778
= 1 10773
* 8118 1
* 512 70
= 10781 10782
* 8164 1
* 656 59
= 10784 10785
all 10786
spec 86 142 1843
spec 10787 5 10788
spec 10783 1 10789
subst 10780 10772 10767 10790 10777
subst 10771 10772 17 10779 10791
mp 10768 10769 10792
intro 10793
mp 7949 1843 10794
intro 10795
gen 10796
mp 404 1843 10797
intro 10798
dne 10799
mp 6733 1843 10800
intro 10801
gen 10802
mp 404 1843 10803
intro 10804
dne 10805
intro 10806
intro 10807
gen 10808
gen 10809
gen 10810
mp 1028 10766 10811
intro 10812
spec 986 1 1843
mp 966 10814 1843
mp 974 10815 1843
imp 567 89
imp 966 10817
imp 10818 89
imp 10819 89
imp 275 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
spec 10823 1 1843
spec 1001 5 9437
mp 431 10827 1843
= 0 5
spec 6593 5 6594
spec 6666 5 6671
mp 6664 10831 6673
mp 271 10832 1843
mp 388 10830 10833
mp 10829 10834 8353
intro 10835
mp 999 10828 10836
mp 206 10837 8792
intro 10838
mp 2193 8791 10839
mp 392 8789 10840
mp 8313 10841 8801
mp 966 1843 10842
spec 225 1 1843
spec 224 5 10844
mp 999 8348 10836
mp 219 10845 10846
mp 975 10847 1843
mp 527 10843 10848
intro 10849
mp 1010 8836 10850
intro 10851
mp 1013 10826 10852
intro 10853
intro 10854
mp 975 1843 1843
intro 10856
intro 10857
mp 977 1843 10858
intro 10859
dne 10860
mp 975 10855 10861
intro 10862
mp 277 1843 1843
intro 10864
intro 10865
mp 977 1843 10866
intro 10867
dne 10868
mp 277 10863 10869
intro 10870
mp 978 1843 1843
intro 10872
intro 10873
mp 980 1843 10874
intro 10875
dne 10876
mp 978 10871 10877
intro 10878
mp 980 1843 8838
intro 10880
dne 10881
mp 431 10879 10882
intro 10883
mp 981 10884 1843
mp 10825 1843 10885
intro 10886
gen 10887
mp 983 10816 10888
intro 10889
dne 10890
intro 10891
intro 10892
gen 10893
mp 1019 10813 10894
intro 10895
+ 163 1
= 10897 17
imp 10898 89
all 10899
imp 10900 89
= 128 163
imp 10902 89
all 10903
imp 10904 89
= 143 161
imp 10906 89
all 10907
imp 10908 89
= 162 5
imp 10910 89
all 10911
imp 10912 89
imp 10913 779
imp 10909 10914
spec 3436 70 3437
spec 10915 5 10916
= 143 7897
imp 10918 89
all 10919
imp 10920 89
imp 392 10921
spec 422 17 1843
spec 10922 1 10923
mp 392 10924 8795
mp 10905 10917 10925
= 163 1
imp 10927 10913
spec 125 70 1843
spec 10928 5 10929
mp 994 10930 1843
mp 10901 10926 10931
intro 10932
* 17 0
mul0 17
law 10935
= 163 401
refl 70
law 10938
subst 10937 1 0 1843 10939
subst 10927 10934 0 10936 10940
= 1 163
subst 10942 70 5 1843 10939
subst 2103 70 0 10941 10943
mp 998 1843 10944
intro 10945
mp 207 10933 10946
mp 132 1843 10947
intro 10948
gen 10949
mp 996 1843 10950
intro 10951
dne 10952
intro 10953
intro 10954
gen 10955
gen 10956
mp 1007 10896 10957
intro 10958
mp 206 1843 8376
intro 10960
intro 10961
intro 10962
gen 10963
gen 10964
mp 1003 10959 10965
intro 10966
spec 49 1 1843
* 0 5
= 1 10969
refl 48
law 10971
subst 10970 48 5 1843 10972
subst 2103 48 0 10968 10973
mp 998 1843 10974
intro 10975
gen 10976
mp 990 1843 10977
intro 10978
dne 10979
intro 10980
gen 10981
mp 993 10967 10982
intro 10983
imp 278 89
imp 10985 89
imp 277 10986
imp 10987 89
imp 10988 89
imp 275 10989
imp 10990 89
imp 10991 89
all 10992
imp 10993 89
spec 10992 1 1843
mp 975 10864 1843
intro 10996
mp 978 8836 10997
intro 10998
mp 981 10995 10999
intro 11000
mp 10994 1843 11001
intro 11002
dne 11003
intro 11004
intro 11005
gen 11006
mp 970 6675 11007
intro 11008
mp 973 1843 11009
intro 11010
dne 11011
intro 11012
intro 11013
gen 11014
mp 987 10984 11015
intro 11016
imp 1256 89
all 11018
imp 11019 89
imp 961 11020
all 11021
imp 1230 89
all 11023
imp 11024 89
ind 961
spec 11023 51 1843
mp 379 11027 1843
intro 11028
mp 11025 11026 11029
imp 7649 89
all 11031
imp 11032 89
spec 11031 58 1843
s 10061
+ 11035 1
= 11036 1608
imp 11037 89
all 11038
imp 11039 89
+ 1613 10061
= 17 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 11040 11046
imp 11047 89
imp 11048 89
imp 7627 11049
imp 11050 89
imp 11051 89
imp 348 11052
imp 11053 89
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
all 11058
imp 11059 89
imp 1290 11060
spec 957 5 1843
spec 11061 1 11062
mp 916 11063 1843
mp 955 11034 11064
intro 11065
mp 11033 1843 11066
intro 11067
gen 11068
mp 960 1843 11069
intro 11070
dne 11071
intro 11072
gen 11073
mp 11022 11030 11074
mp 962 11017 11075
intro 11076
* 707 142
s 11078
+ 11079 1
= 11080 1608
imp 11081 89
all 11082
imp 11083 89
+ 1613 11078
= 17 11085
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 11084 11090
imp 11091 89
imp 11092 89
imp 7627 11093
imp 11094 89
imp 11095 89
imp 348 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
all 11102
imp 11103 89
* 917 512
s 11105
+ 11106 1
= 11107 1933
imp 11108 89
all 11109
imp 11110 89
+ 1938 11105
= 17 11112
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 11111 11117
imp 11118 89
imp 11119 89
imp 7691 11120
imp 11121 89
imp 11122 89
imp 348 11123
imp 11124 89
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
all 11129
imp 11130 89
imp 11119 5479
imp 11132 89
imp 11133 89
all 11134
imp 11135 89
imp 11136 89
all 11137
spec 5499 9824 5524
* 1598 656
s 11140
+ 11141 1
= 11142 3880
imp 11143 89
all 11144
imp 11145 89
+ 3885 11140
= 17 11147
imp 11148 89
all 11149
imp 11150 89
imp 11151 89
imp 11146 11152
imp 11153 89
imp 11154 89
imp 7733 11155
imp 11156 89
imp 11157 89
imp 348 11158
imp 11159 89
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
all 11164
imp 11165 89
imp 4102 364
all 11167
all 11168
* 1923 663
s 11170
+ 11171 1
= 11172 4107
imp 11173 89
all 11174
imp 11175 89
+ 4112 11170
= 17 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11176 11182
imp 11183 89
imp 11184 89
imp 11169 11185
imp 11186 89
imp 11187 89
imp 348 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
= 127 341
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 340 11201
imp 11202 89
= 512 356
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 355 11208
imp 11209 89
imp 4713 11210
imp 3875 11211
all 11212
all 11213
= 127 11147
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 11146 11219
imp 11220 89
imp 11221 89
imp 11214 11222
imp 11223 89
imp 11224 89
imp 11203 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
spec 11194 5 1843
spec 11228 1 1843
= 267 5291
imp 11233 89
all 11234
imp 11235 89
+ 5296 51
= 142 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11236 11242
imp 11243 89
spec 5663 51 5664
mp 5642 11245 5666
mp 11244 11246 1843
mp 348 1843 11247
= 351 5673
imp 11249 89
all 11250
imp 11251 89
+ 5678 349
= 656 11253
imp 11254 89
all 11255
imp 11256 89
imp 11257 89
imp 11252 11258
imp 11259 89
spec 5727 58 5731
mp 5691 11261 5740
= 8545 5697
imp 11263 89
all 11264
imp 11265 89
+ 5702 1648
= 663 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 11266 11272
imp 11273 89
imp 5776 11274
imp 5761 11275
= 351 5797
imp 11277 89
all 11278
imp 11279 89
+ 5802 349
= 834 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11280 11286
imp 11287 89
imp 843 11288
imp 2016 11289
all 11290
spec 11291 5 1843
spec 11276 1 11292
mp 1415 11293 1843
mp 5474 11294 6004
mp 11260 11262 11295
intro 11296
mp 1415 11297 6048
mp 363 1843 11298
intro 11299
* 6 17
s 11301
+ 11302 1
= 11303 6053
imp 11304 89
all 11305
imp 11306 89
+ 6058 11301
= 512 11308
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
imp 11307 11313
imp 11314 89
+ 3087 1
= 11316 6102
imp 11317 89
all 11318
imp 11319 89
+ 6107 3086
= 512 11321
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 11320 11326
imp 11327 89
subst 11328 656 1 6323 1843
subst 11315 663 5 6084 11329
mp 363 1843 11330
intro 11331
mp 5671 11300 11332
intro 11333
dne 11334
intro 11335
intro 11336
gen 11337
gen 11338
mp 7691 1843 11339
mp 11119 11340 1843
intro 11341
mp 11122 11248 11342
intro 11343
mp 11125 11232 11344
intro 11345
mp 11230 11231 11346
intro 11347
intro 11348
mp 11132 1843 6356
intro 11350
dne 11351
mp 5478 11349 11352
intro 11353
mp 11119 1843 1843
intro 11355
intro 11356
mp 11132 1843 11357
intro 11358
dne 11359
mp 11119 11354 11360
intro 11361
mp 11133 11362 1843
mp 11196 1843 11363
intro 11364
gen 11365
mp 11135 1843 11366
intro 11367
dne 11368
mp 11166 1843 11369
intro 11370
gen 11371
mp 11138 11139 11372
intro 11373
dne 11374
intro 11375
mp 906 1843 6386
intro 11377
dne 11378
mp 823 11376 11379
intro 11380
mp 904 1843 1843
intro 11382
intro 11383
mp 906 1843 11384
intro 11385
dne 11386
mp 904 11381 11387
intro 11388
mp 907 1843 1843
intro 11390
intro 11391
mp 909 1843 11392
intro 11393
dne 11394
mp 907 11389 11395
intro 11396
mp 909 1843 8664
intro 11398
dne 11399
mp 348 11397 11400
intro 11401
mp 910 11402 1843
mp 11131 1843 11403
intro 11404
gen 11405
mp 912 1843 11406
intro 11407
dne 11408
mp 11104 1843 11409
intro 11410
gen 11411
mp 915 1843 11412
intro 11413
dne 11414
intro 11415
gen 11416
gen 11417
mp 958 11077 11418
intro 11419
* 446 663
s 11421
= 7 11422
imp 11423 89
all 11424
imp 11425 89
* 1 11422
+ 11427 5
= 834 11428
imp 11429 89
all 11430
imp 11431 89
imp 11432 89
imp 11426 11433
imp 11434 89
imp 11435 89
all 11436
imp 876 89
all 11438
imp 11439 89
= 2012 258
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 256 11445
imp 11446 89
imp 11447 89
all 11448
imp 11449 89
all 11450
spec 483 656 1843
spec 11451 512 11452
spec 11440 5 11453
= 184 11422
imp 11455 89
all 11456
imp 11457 89
+ 11427 17
= 834 11459
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 11458 11464
imp 11465 89
* 705 834
s 11467
= 7 11468
imp 11469 89
all 11470
imp 11471 89
* 1 11468
+ 11473 5
= 867 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11472 11479
imp 11480 89
* 705 656
s 11482
= 184 11483
imp 11484 89
all 11485
imp 11486 89
* 1 11483
+ 11488 17
= 663 11489
imp 11490 89
all 11491
imp 11492 89
imp 11493 89
imp 11487 11494
imp 11495 89
= 7 11483
imp 11497 89
all 11498
imp 11499 89
+ 11488 5
= 663 11501
imp 11502 89
all 11503
imp 11504 89
imp 11505 89
imp 11500 11506
imp 11507 89
imp 11508 119
imp 11496 11509
* 707 663
s 11511
= 184 11512
imp 11513 89
all 11514
imp 11515 89
* 1 11512
+ 11517 17
= 834 11518
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
imp 11516 11523
imp 11524 89
= 7 11512
imp 11526 89
all 11527
imp 11528 89
+ 11517 5
= 834 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11529 11535
imp 11536 89
imp 11537 119
imp 11525 11538
all 11539
* 446 834
s 11541
= 184 11542
imp 11543 89
all 11544
imp 11545 89
* 1 11542
+ 11547 17
= 867 11548
imp 11549 89
all 11550
imp 11551 89
imp 11552 89
imp 11546 11553
imp 11554 89
= 7 11542
imp 11556 89
all 11557
imp 11558 89
+ 11547 5
= 867 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11567 119
imp 11555 11568
all 11569
all 11570
= 2012 606
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 604 11576
imp 11577 89
= 2012 761
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 760 11583
imp 11584 89
imp 11585 119
imp 11578 11586
all 11587
all 11588
all 11589
spec 774 512 1843
spec 11590 142 11591
spec 11571 17 11592
spec 11540 1 11593
spec 11510 5 11594
= 706 512
imp 11596 89
all 11597
imp 11598 89
imp 11481 11508
imp 11599 11600
imp 827 5870
all 11602
spec 11603 17 1843
spec 11601 1 11604
mp 9823 11605 1843
mp 11435 11606 1843
mp 4867 11595 11607
mp 5085 11608 1843
subst 11481 1 5 11609 1843
mp 11466 1843 11610
intro 11611
gen 11612
mp 11437 11454 11613
intro 11614
dne 11615
intro 11616
intro 11617
intro 11618
gen 11619
gen 11620
gen 11621
gen 11622
gen 11623
gen 11624
gen 11625
mp 901 11420 11626
intro 11627
imp 511 431
imp 392 11629
all 11630
+ 512 17
+ 11632 1
= 11633 5
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
imp 11640 89
imp 392 11641
imp 11642 89
imp 11643 89
all 11644
+ 656 127
+ 11646 1
= 11647 5
imp 11648 89
all 11649
imp 11650 89
imp 11651 89
imp 434 11652
imp 11653 89
imp 11654 89
imp 392 11655
imp 11656 89
imp 11657 89
all 11658
imp 11659 89
spec 444 128 1843
spec 11660 5 11661
imp 876 265
imp 1260 11663
all 11664
all 11665
imp 11666 89
imp 1351 11667
imp 11668 89
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
all 11673
imp 11674 89
imp 843 794
imp 827 11676
all 11677
all 11678
imp 11679 89
all 11680
imp 4226 431
imp 392 11682
all 11683
imp 876 794
imp 1260 11685
all 11686
all 11687
imp 11688 89
all 11689
imp 11690 89
imp 4300 11691
imp 11684 11692
imp 392 11693
= 4939 5
imp 11695 89
all 11696
imp 11697 89
imp 5869 794
imp 655 11699
all 11700
all 11701
imp 11702 89
all 11703
imp 11704 89
imp 11698 11705
imp 434 11706
imp 392 11707
all 11708
= 3077 665
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 662 11714
imp 11715 89
imp 11716 794
imp 655 11717
all 11718
all 11719
imp 11720 89
all 11721
imp 11722 89
imp 4952 11723
imp 434 11724
imp 392 11725
all 11726
all 11727
spec 807 142 1843
spec 11728 127 11729
spec 11709 17 11730
spec 11694 1 11731
mp 392 11732 1843
mp 11631 11733 1843
= 1913 11632
imp 11735 89
all 11736
imp 11737 89
= 2003 11646
imp 11739 89
all 11740
imp 11741 89
imp 11651 4300
imp 11742 11743
= 4939 17
imp 11745 89
all 11746
imp 11747 89
imp 123 11698
imp 11748 11749
all 11750
spec 140 142 1843
spec 11751 7442 11752
spec 11744 1 11753
= 7442 7442
spec 11736 5 1843
refl 7442
law 11757
mp 11755 11756 11758
intro 11759
mp 11738 11754 11760
mp 11637 11761 1843
mp 2817 11734 11762
imp 5869 265
imp 1415 11764
all 11765
all 11766
imp 11767 89
imp 3354 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
= 706 11035
imp 11777 89
all 11778
imp 11779 89
* 1 11035
+ 11781 142
= 5 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11780 11787
imp 11788 89
= 142 5467
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 5465 11794
imp 11795 89
= 127 5467
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 5465 11801
imp 11802 89
imp 11796 11803
imp 1260 11804
all 11805
all 11806
imp 11807 89
imp 11789 11808
imp 11809 89
imp 11810 89
all 11811
imp 4226 275
imp 392 11813
all 11814
imp 4234 641
imp 392 11816
all 11817
* 917 142
s 11819
= 184 11820
imp 11821 89
all 11822
imp 11823 89
* 1 11820
+ 11825 17
= 5 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11824 11831
imp 11832 89
= 512 665
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
imp 662 11838
imp 11839 89
imp 11840 679
imp 1415 11841
all 11842
all 11843
imp 11844 89
imp 11833 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 427 11850
imp 11818 11851
imp 637 11852
imp 427 516
imp 392 11854
all 11855
= 5 5078
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
imp 5077 11861
imp 11862 89
= 656 836
imp 11864 89
all 11865
imp 11866 89
imp 11867 89
imp 833 11868
imp 11869 89
= 127 836
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 833 11875
imp 11876 89
imp 11870 11877
imp 655 11878
all 11879
all 11880
imp 11881 89
imp 11863 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
imp 511 11887
imp 11856 11888
imp 507 11889
all 11890
spec 695 1 1843
spec 694 5 11892
spec 11891 127 11893
spec 11853 17 11894
mp 388 11895 1843
mp 11815 11896 1843
= 11647 17
imp 11898 89
all 11899
imp 11900 89
= 128 11646
imp 11902 89
all 11903
imp 11904 89
+ 663 142
= 143 11906
imp 11907 89
all 11908
imp 11909 89
+ 11906 1
= 11911 5
imp 11912 89
all 11913
imp 11914 89
imp 11915 779
imp 11910 11916
spec 3436 11632 3437
spec 11917 5 11918
+ 17 512
= 11920 11632
spec 11903 512 1843
spec 2209 512 2210
mp 11921 11922 11923
intro 11924
mp 11905 11919 11925
mp 11901 11926 1843
mp 132 11897 11927
= 1870 1967
imp 11929 89
all 11930
imp 11931 89
+ 1972 656
= 17 11933
imp 11934 89
all 11935
imp 11936 89
imp 11937 89
imp 11932 11938
imp 11939 89
imp 5892 265
imp 1962 11941
all 11942
all 11943
imp 11944 89
imp 11940 11945
imp 11946 89
imp 11947 89
all 11948
imp 11949 89
imp 11950 89
all 11951
imp 11952 89
spec 11951 1 1843
imp 876 11803
imp 1260 11955
all 11956
all 11957
imp 11958 89
imp 11789 11959
imp 11960 89
spec 11771 17 1843
mp 11789 1843 1843
= 512 5769
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
imp 5767 11968
imp 11969 89
= 142 5769
imp 11971 89
all 11972
imp 11973 89
imp 11974 89
imp 5767 11975
imp 11976 89
imp 11970 11977
imp 4947 11978
= 512 836
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 833 11984
imp 11985 89
imp 11870 11986
imp 1962 11987
all 11988
spec 11989 5 1843
spec 11979 1 11990
mp 1260 11991 1843
* 446 867
s 11993
= 7 11994
imp 11995 89
all 11996
imp 11997 89
* 1 11994
+ 11999 5
= 2012 12000
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 11998 12005
imp 12006 89
imp 12007 11970
imp 4947 12008
imp 5892 11870
imp 1962 12010
all 12011
spec 12012 5 1843
spec 12009 1 12013
mp 1260 12014 1843
mp 876 12015 1843
mp 11796 11992 12016
intro 12017
intro 12018
gen 12019
gen 12020
mp 11958 11963 12021
intro 12022
mp 11961 11962 12023
intro 12024
mp 11773 11954 12025
intro 12026
intro 12027
mp 11807 1843 1843
intro 12029
intro 12030
mp 11809 1843 12031
intro 12032
dne 12033
mp 11807 12028 12034
intro 12035
intro 11963
intro 12037
mp 11809 1843 12038
intro 12039
dne 12040
mp 11789 12036 12041
intro 12042
mp 11810 12043 1843
mp 11953 1843 12044
intro 12045
gen 12046
mp 11812 11928 12047
intro 12048
dne 12049
mp 11776 1843 12050
intro 12051
gen 12052
mp 11681 11763 12053
intro 12054
dne 12055
intro 12056
mp 11637 1843 1843
intro 12058
intro 12059
mp 11639 1843 12060
intro 12061
dne 12062
mp 11637 12057 12063
intro 12064
mp 11631 1843 1843
intro 12066
intro 12067
mp 11639 1843 12068
intro 12069
dne 12070
mp 11631 12065 12071
intro 12072
mp 11640 1843 1843
intro 12074
intro 12075
mp 11642 1843 12076
intro 12077
dne 12078
mp 11640 12073 12079
intro 12080
mp 392 1843 1843
intro 12082
intro 12083
mp 11642 1843 12084
intro 12085
dne 12086
mp 392 12081 12087
intro 12088
mp 11643 12089 1843
mp 11675 1843 12090
intro 12091
gen 12092
mp 11645 11662 12093
intro 12094
dne 12095
gen 12096
gen 12097
gen 12098
gen 12099
mp 860 11628 12100
intro 12101
= 184 142
imp 12103 89
all 12104
imp 12105 89
imp 843 11803
imp 12106 12107
all 12108
all 12109
imp 12110 89
all 12111
imp 12112 89
imp 427 12113
all 12114
spec 12114 5 1843
mp 9559 12116 9600
intro 12117
= 184 705
imp 12119 89
all 12120
imp 12121 89
imp 12122 12107
all 12123
all 12124
imp 12125 89
all 12126
imp 12127 89
imp 567 12128
imp 12114 12129
all 12130
= 2 17
imp 12132 89
all 12133
imp 12134 89
imp 250 795
all 12136
all 12137
imp 12138 89
all 12139
imp 12140 89
imp 12135 12141
ind 12114
= 0 258
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 256 12148
imp 12149 89
imp 5474 12150
imp 250 12151
all 12152
all 12153
spec 12139 0 1843
= 809 0
imp 12156 89
all 12157
imp 12158 89
imp 112 3957
imp 12159 12160
spec 4965 0 4966
spec 12161 5 12162
mp 250 12163 1843
spec 112 5 1843
mp 12135 12164 12165
mp 9877 9878 12166
intro 12167
dne 12168
intro 12169
intro 12170
gen 12171
gen 12172
mp 12154 12155 12173
intro 12174
intro 12175
mp 12142 12143 12176
mp 427 1843 1843
imp 876 679
imp 2361 12179
all 12180
all 12181
imp 12182 89
all 12183
imp 12184 89
imp 5776 89
all 12186
imp 843 89
all 12188
imp 12189 89
= 867 258
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 256 12195
imp 12196 89
imp 12197 89
all 12198
imp 12199 89
all 12200
spec 483 512 1843
spec 12201 142 12202
spec 12190 5 12203
imp 5869 11877
imp 921 12205
all 12206
all 12207
imp 12208 89
all 12209
imp 12210 89
* 705 512
s 12212
= 184 12213
imp 12214 89
all 12215
imp 12216 89
* 1 12213
+ 12218 17
= 5 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
imp 11986 11877
imp 827 12227
all 12228
all 12229
imp 12230 89
imp 12226 12231
imp 12232 89
imp 12233 89
all 12234
imp 4226 3913
imp 392 12236
all 12237
* 707 656
s 12239
= 184 12240
imp 12241 89
all 12242
imp 12243 89
* 1 12240
+ 12245 17
= 5 12246
imp 12247 89
all 12248
imp 12249 89
imp 12250 89
imp 12244 12251
imp 12252 89
= 656 869
imp 12254 89
all 12255
imp 12256 89
imp 12257 89
imp 866 12258
imp 12259 89
= 127 869
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 866 12265
imp 12266 89
imp 12260 12267
imp 1260 12268
all 12269
all 12270
imp 12271 89
imp 12253 12272
imp 12273 89
imp 12274 89
all 12275
imp 12276 89
imp 4226 12277
imp 12238 12278
imp 1909 12279
imp 427 4140
imp 392 12281
all 12282
= 5 11459
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 11458 12288
imp 12289 89
= 663 5862
imp 12291 89
all 12292
imp 12293 89
imp 12294 89
imp 5860 12295
imp 12296 89
= 127 5862
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 5860 12302
imp 12303 89
imp 12297 12304
imp 655 12305
all 12306
all 12307
imp 12308 89
imp 12290 12309
imp 12310 89
imp 12311 89
all 12312
imp 12313 89
imp 4234 12314
imp 12283 12315
imp 2000 12316
all 12317
= 834 665
imp 12319 89
all 12320
imp 12321 89
imp 12322 89
imp 662 12323
imp 12324 89
imp 12325 679
imp 655 12326
all 12327
all 12328
imp 12329 89
imp 651 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 427 12335
imp 644 12336
imp 637 12337
all 12338
all 12339
spec 695 5 1843
spec 12340 127 12341
spec 12318 17 12342
spec 12280 1 12343
mp 507 12344 1843
imp 4245 3913
imp 392 12346
spec 12347 1 1843
mp 392 12348 1843
= 143 656
imp 12350 89
all 12351
imp 12352 89
= 25 512
imp 12354 89
all 12355
imp 12356 89
imp 2817 123
imp 12357 12358
spec 139 127 4303
spec 12359 512 12360
mp 511 12361 1843
mp 12353 12362 1843
mp 4234 12349 12363
intro 12364
intro 12365
gen 12366
mp 519 12345 12367
= 4939 142
imp 12369 89
all 12370
imp 12371 89
imp 4952 123
imp 6033 12373
spec 139 656 4303
spec 12374 127 12375
* 705 663
s 12377
= 7 12378
imp 12379 89
all 12380
imp 12381 89
* 1 12378
+ 12383 5
= 834 12384
imp 12385 89
all 12386
imp 12387 89
imp 12388 89
imp 12382 12389
imp 12390 89
= 8 834
imp 12392 89
all 12393
imp 12394 89
imp 12391 12395
= 8 867
imp 12397 89
all 12398
imp 12399 89
imp 876 12400
all 12401
= 8 2012
imp 12403 89
all 12404
imp 12405 89
imp 11447 12406
all 12407
all 12408
spec 700 656 1843
spec 12409 512 12410
spec 12402 17 12411
spec 12396 1 12412
mp 5776 12413 1843
mp 4245 12376 12414
mp 12372 12415 1843
mp 511 12368 12416
imp 5892 12267
imp 1602 12418
all 12419
all 12420
imp 12421 89
all 12422
imp 12423 89
spec 12422 1 1843
= 5 512
imp 12426 89
= 809 663
imp 12428 89
all 12429
imp 12430 89
= 656 11560
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 11559 12436
imp 12437 89
= 142 11560
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
imp 11559 12443
imp 12444 89
imp 12438 12445
imp 12431 12446
= 512 5862
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 5860 12452
imp 12453 89
imp 12297 12454
imp 1415 12455
all 12456
spec 12457 5 1843
spec 12447 1 12458
mp 827 12459 1843
* 446 2012
s 12461
= 7 12462
imp 12463 89
all 12464
imp 12465 89
* 1 12462
+ 12467 5
= 3077 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12466 12473
imp 12474 89
imp 12475 12438
imp 12431 12476
imp 5916 12297
imp 1415 12478
all 12479
spec 12480 5 1843
spec 12477 1 12481
mp 827 12482 1843
mp 5869 12483 1843
mp 11986 12460 12484
intro 12485
spec 6036 512 6037
spec 6043 512 6044
mp 921 12488 1843
mp 2169 12487 12489
mp 12427 12490 1843
mp 827 12486 12491
mp 11877 1843 12492
intro 12493
* 6 834
s 12495
= 184 12496
imp 12497 89
all 12498
imp 12499 89
* 1 12496
+ 12501 17
= 142 12502
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 12500 12507
imp 12508 89
subst 278 5 512 1843 4209
* 917 867
s 12511
= 7 12512
imp 12513 89
all 12514
imp 12515 89
* 1 12512
+ 12517 5
= 2012 12518
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 12516 12523
imp 12524 89
* 1598 834
s 12526
= 7 12527
imp 12528 89
all 12529
imp 12530 89
* 1 12527
+ 12532 5
= 142 12533
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 12531 12538
imp 12539 89
= 706 12512
imp 12541 89
all 12542
imp 12543 89
+ 12517 142
= 2012 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12544 12550
imp 12551 89
* 1598 2012
s 12553
= 2078 12554
imp 12555 89
all 12556
imp 12557 89
* 1 12554
+ 12559 512
= 3077 12560
imp 12561 89
all 12562
imp 12563 89
imp 12564 89
imp 12558 12565
imp 12566 89
= 7 12554
imp 12568 89
all 12569
imp 12570 89
+ 12559 5
= 3077 12572
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
imp 12571 12577
imp 12578 89
imp 12579 4509
imp 12567 12580
* 1923 3077
s 12582
= 184 12583
imp 12584 89
all 12585
imp 12586 89
* 1 12583
+ 12588 17
= 3152 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12587 12594
imp 12595 89
= 7 12583
imp 12597 89
all 12598
imp 12599 89
+ 12588 5
= 3152 12601
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12600 12606
imp 12607 89
imp 12608 119
imp 12596 12609
all 12610
* 446 3152
s 12612
= 184 12613
imp 12614 89
all 12615
imp 12616 89
* 1 12613
+ 12618 17
= 5947 12619
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 12617 12624
imp 12625 89
= 7 12613
imp 12627 89
all 12628
imp 12629 89
+ 12618 5
= 5947 12631
imp 12632 89
all 12633
imp 12634 89
imp 12635 89
imp 12630 12636
imp 12637 89
imp 12638 119
imp 12626 12639
all 12640
all 12641
= 5968 606
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 604 12647
imp 12648 89
= 5968 761
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 760 12654
imp 12655 89
imp 12656 119
imp 12649 12657
all 12658
all 12659
all 12660
spec 774 867 1843
spec 12661 834 12662
spec 12642 512 12663
spec 12611 127 12664
spec 12581 1 12665
mp 12552 12666 1843
mp 12525 12667 1843
subst 12540 127 1 12668 1843
intro 12669
* 6 2012
s 12671
= 184 12672
imp 12673 89
all 12674
imp 12675 89
* 1 12672
+ 12677 17
= 3077 12678
imp 12679 89
all 12680
imp 12681 89
imp 12682 89
imp 12676 12683
imp 12684 89
refl 512
law 12686
subst 4141 512 5 12510 12687
subst 12685 5 512 12688 1843
mp 12525 12670 12689
subst 12509 512 5 12510 12690
mp 11877 1843 12691
intro 12692
mp 12427 12494 12693
intro 12694
dne 12695
intro 12696
intro 12697
gen 12698
gen 12699
mp 12208 12425 12700
intro 12701
intro 12702
mp 12230 1843 1843
intro 12704
intro 12705
mp 12232 1843 12706
intro 12707
dne 12708
mp 12230 12703 12709
intro 12710
mp 12226 1843 1843
intro 12712
intro 12713
mp 12232 1843 12714
intro 12715
dne 12716
mp 12226 12711 12717
intro 12718
mp 12233 12719 1843
mp 12424 1843 12720
intro 12721
gen 12722
mp 12235 12417 12723
intro 12724
dne 12725
mp 12211 1843 12726
intro 12727
gen 12728
mp 12187 12204 12729
intro 12730
dne 12731
mp 12185 1843 12732
intro 12733
gen 12734
mp 12112 12178 12735
intro 12736
dne 12737
intro 12738
imp 201 123
imp 3949 12740
spec 139 208 4303
spec 12741 17 12742
spec 117 1 1843
mp 117 12743 12744
mp 567 12745 1843
mp 427 12739 12746
intro 12747
intro 12748
gen 12749
mp 12131 12177 12750
mp 12115 12118 12751
intro 12752
intro 12753
intro 12754
gen 12755
gen 12756
gen 12757
gen 12758
mp 808 12102 12759
intro 12760
+ 614 5
= 12762 512
imp 12763 89
all 12764
imp 12765 89
imp 12766 89
imp 760 12767
imp 12768 89
+ 614 17
= 12770 512
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 604 12775
imp 12776 89
= 809 12213
imp 12778 89
all 12779
imp 12780 89
* 12213 1
+ 12782 127
= 12783 656
imp 12784 89
all 12785
imp 12786 89
imp 12787 89
imp 12781 12788
imp 12789 89
= 7 12213
imp 12791 89
all 12792
imp 12793 89
+ 12782 5
= 12795 656
imp 12796 89
all 12797
imp 12798 89
imp 12799 89
imp 12794 12800
imp 12801 89
imp 12802 2103
imp 12790 12803
* 12240 1
+ 12805 17
= 12806 663
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12244 12811
imp 12812 89
= 7 12240
imp 12814 89
all 12815
imp 12816 89
+ 12805 5
= 12818 663
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
imp 12817 12823
imp 12824 89
imp 12825 119
imp 12813 12826
all 12827
= 731 834
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
imp 730 12833
imp 12834 89
= 452 834
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 450 12840
imp 12841 89
imp 12842 119
imp 12835 12843
all 12844
all 12845
spec 750 142 1843
spec 12846 251 12847
spec 12828 5 12848
spec 12804 1 12849
+ 12218 5
= 656 12851
imp 12852 89
all 12853
imp 12854 89
imp 12855 89
imp 12794 12856
imp 12857 89
imp 12858 12802
* 658 1
+ 12860 5
= 12861 663
imp 12862 89
all 12863
imp 12864 89
imp 12865 89
imp 662 12866
imp 12867 89
imp 672 12868
all 12869
= 834 258
imp 12871 89
all 12872
imp 12873 89
imp 12874 89
imp 256 12875
imp 12876 89
= 466 834
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 256 12882
imp 12883 89
imp 12877 12884
all 12885
all 12886
spec 755 142 1843
spec 12887 127 12888
spec 12870 17 12889
spec 12859 5 12890
mp 613 12891 1843
mp 12777 12850 12892
spec 12859 1 12890
mp 768 12894 1843
mp 12769 12893 12895
intro 12896
intro 12897
gen 12898
gen 12899
gen 12900
gen 12901
gen 12902
mp 775 12761 12903
intro 12904
mp 256 1843 1843
intro 12906
intro 12907
mp 264 1843 12908
intro 12909
dne 12910
mp 256 1843 12911
mp 262 1843 1843
intro 12913
intro 12914
mp 264 1843 12915
intro 12916
dne 12917
spec 12772 1 1843
* 572 5
+ 12920 17
= 12921 1
refl 142
law 12923
subst 3914 142 258 1843 12924
= 12921 42
= 614 605
spec 66 252 1843
spec 12927 1 12928
refl 466
law 12930
subst 12926 465 257 12929 12931
subst 12922 258 142 12925 12932
mp 467 12919 12933
intro 12934
mp 12774 1843 12935
intro 12936
gen 12937
mp 261 12918 12938
intro 12939
dne 12940
mp 470 12912 12941
intro 12942
intro 12943
gen 12944
gen 12945
gen 12946
gen 12947
mp 756 12905 12948
intro 12949
imp 717 89
all 12951
+ 712 17
= 713 12953
= 3784 2208
= 142 127
imp 12955 12956
= 3718 13
= 512 5
imp 12958 12959
all 12960
spec 46 127 1843
spec 12961 17 12962
spec 12957 712 12963
+ 4690 142
= 12965 1
= 656 1
+ 7745 127
+ 4690 127
= 12968 12969
= 809 707
imp 12971 89
all 12972
imp 12973 89
= 706 917
imp 12975 89
all 12976
imp 12977 89
+ 1264 127
= 12979 656
+ 7745 142
= 12981 656
imp 12982 219
imp 12980 12983
imp 12978 12984
= 2078 1598
imp 12986 89
all 12987
imp 12988 89
+ 1419 142
= 12990 663
* 917 1
+ 12992 512
= 12993 663
imp 12994 219
imp 12991 12995
imp 12989 12996
all 12997
= 1870 1923
imp 12999 89
all 13000
imp 13001 89
+ 1966 512
= 13003 834
* 1598 1
+ 13005 17
= 13006 834
imp 13007 219
imp 13004 13008
imp 13002 13009
all 13010
all 13011
= 706 3085
imp 13013 89
all 13014
imp 13015 89
+ 2020 127
= 13017 867
* 1923 1
+ 13019 17
= 13020 867
imp 13021 219
imp 13018 13022
imp 13016 13023
all 13024
all 13025
all 13026
= 713 2012
= 716 2012
imp 13029 219
imp 13028 13030
imp 711 13031
all 13032
all 13033
all 13034
all 13035
spec 725 512 1843
spec 13036 142 13037
spec 13027 17 13038
spec 13012 127 13039
spec 12998 1 13040
spec 12985 5 13041
mp 12974 13042 1843
mp 717 13043 1843
mp 714 13044 1843
mp 123 8338 13045
= 2078 917
imp 13047 89
all 13048
imp 13049 89
= 12965 656
= 12968 656
imp 13052 427
imp 13051 13053
imp 13050 13054
= 1870 1598
imp 13056 89
all 13057
imp 13058 89
+ 1419 512
= 13060 663
+ 12992 142
= 13062 663
imp 13063 219
imp 13061 13064
imp 13059 13065
all 13066
= 2825 1923
imp 13068 89
all 13069
imp 13070 89
+ 1966 656
= 13072 834
imp 13073 13008
imp 13071 13074
all 13075
all 13076
spec 13027 127 13038
spec 13077 17 13078
spec 13067 5 13079
spec 13055 1 13080
mp 711 13081 1843
mp 714 13082 1843
mp 717 13083 1843
mp 219 13046 13084
subst 278 5 1 13085 4209
subst 967 1 5 13086 2242
refl 12953
law 13088
subst 12970 5 1 13087 13089
= 1 12979
refl 716
law 13092
subst 13091 716 512 1843 13093
subst 12967 716 12953 13090 13094
subst 12966 512 12953 13095 1843
mp 12954 12964 13096
mp 4508 1843 13097
intro 13098
gen 13099
mp 12952 1843 13100
intro 13101
dne 13102
mp 37 1843 13103
intro 13104
gen 13105
mp 734 1843 13106
intro 13107
dne 13108
intro 13109
mp 742 1843 1843
intro 13111
intro 13112
mp 744 1843 13113
intro 13114
dne 13115
mp 742 13110 13116
intro 13117
mp 450 1843 1843
intro 13119
intro 13120
mp 744 1843 13121
intro 13122
dne 13123
mp 450 13118 13124
intro 13125
mp 745 13126 1843
intro 13127
mp 735 1843 1843
intro 13129
intro 13130
mp 737 1843 13131
intro 13132
dne 13133
mp 735 13128 13134
intro 13135
mp 730 1843 1843
intro 13137
intro 13138
mp 737 1843 13139
intro 13140
dne 13141
mp 730 13136 13142
intro 13143
mp 738 13144 1843
intro 13145
intro 13146
gen 13147
gen 13148
gen 13149
gen 13150
mp 751 12950 13151
intro 13152
s 12965
+ 13154 1
= 13155 12965
imp 13156 89
all 13157
imp 13158 89
spec 196 713 1843
+ 12979 1
= 13161 12965
imp 13162 89
all 13163
imp 13164 89
= 13155 12979
imp 13166 89
all 13167
imp 13168 89
+ 5139 512
s 13170
+ 13171 1
+ 9296 142
= 13172 13173
imp 13174 89
all 13175
imp 13176 89
+ 13173 1
= 13178 5
imp 13179 89
all 13180
imp 13181 89
= 13172 5
imp 13183 89
all 13184
imp 13185 89
imp 13182 13186
imp 13177 13187
* 1598 142
+ 13189 656
s 13190
+ 13191 1
= 13192 17
imp 13193 89
all 13194
imp 13195 89
= 13192 5
imp 13197 89
all 13198
imp 13199 89
imp 123 13200
imp 13196 13201
all 13202
s 713
spec 140 13204 1843
spec 13203 716 13205
spec 13188 713 13206
+ 4690 707
+ 13208 1
= 13209 12979
imp 13210 89
all 13211
imp 13212 89
= 13155 13208
imp 13214 89
all 13215
imp 13216 89
+ 5139 917
= 13172 13218
imp 13219 89
all 13220
imp 13221 89
+ 13218 1
= 13223 5
imp 13224 89
all 13225
imp 13226 89
imp 13227 13186
imp 13222 13228
+ 712 705
spec 13203 13230 13205
spec 13229 716 13231
+ 4690 705
+ 13233 1
= 13234 13208
imp 13235 89
all 13236
imp 13237 89
= 13155 13233
imp 13239 89
all 13240
imp 13241 89
+ 5139 707
= 13172 13243
imp 13244 89
all 13245
imp 13246 89
+ 13243 1
= 13248 5
imp 13249 89
all 13250
imp 13251 89
imp 13252 13186
imp 13247 13253
+ 712 446
spec 13203 13255 13205
spec 13254 13230 13256
= 13204 13255
= 13154 1
imp 13259 13186
spec 125 13204 1843
spec 13260 13255 13261
= 1 13233
addS 712 127
law 13264
refl 13255
law 13266
subst 13263 13255 13204 13265 13267
mp 13258 13262 13268
mp 13242 13257 13269
= 9284 4690
imp 13271 89
all 13272
imp 13273 89
+ 5139 1
= 13275 5139
imp 13276 89
all 13277
imp 13278 89
+ 5139 5
= 13248 13280
imp 13281 89
all 13282
imp 13283 89
imp 9224 13284
imp 13279 13285
+ 13189 1
= 13287 13189
imp 13288 89
all 13289
imp 13290 89
+ 13189 17
+ 13292 1
+ 13189 5
= 13293 13294
imp 13295 89
all 13296
imp 13297 89
imp 123 13298
imp 13291 13299
all 13300
+ 6262 1
= 13302 127
imp 13303 89
all 13304
imp 13305 89
+ 6262 17
+ 13307 1
= 13308 150
imp 13309 89
all 13310
imp 13311 89
imp 123 13312
imp 13306 13313
all 13314
all 13315
spec 159 712 1843
spec 13316 712 13317
spec 13301 446 13318
spec 13286 705 13319
spec 107 712 1843
mp 13274 13320 13321
mp 711 13322 1843
mp 13238 13270 13323
mp 13217 13232 13324
+ 1264 1
= 13326 12979
imp 13327 89
all 13328
imp 13329 89
= 13209 1264
imp 13331 89
all 13332
imp 13333 89
= 13223 9296
imp 13335 89
all 13336
imp 13337 89
= 9297 5
imp 13339 89
all 13340
imp 13341 89
imp 13342 13227
imp 13338 13343
+ 13189 1598
+ 13345 1
= 13346 17
imp 13347 89
all 13348
imp 13349 89
= 13346 5
imp 13351 89
all 13352
imp 13353 89
imp 123 13354
imp 13350 13355
all 13356
spec 140 13230 1843
spec 13357 715 13358
spec 13344 716 13359
* 707 183
+ 13361 1
= 13362 1264
imp 13363 89
all 13364
imp 13365 89
= 13209 13361
imp 13367 89
all 13368
imp 13369 89
* 917 446
= 13223 13371
imp 13372 89
all 13373
imp 13374 89
+ 13371 1
= 13376 5
imp 13377 89
all 13378
imp 13379 89
imp 13380 13227
imp 13375 13381
* 705 6
spec 13357 13383 13358
spec 13382 715 13384
= 13230 13383
= 13208 1
imp 13387 13227
spec 125 13230 1843
spec 13388 13383 13389
= 1 13361
mulS 705 5
law 13392
refl 13383
law 13394
subst 13391 13383 13230 13393 13395
mp 13386 13390 13396
mp 13370 13385 13397
= 13376 1419
imp 13399 89
all 13400
imp 13401 89
imp 3957 13402
imp 5138 13403
= 2825 1598
imp 13405 89
all 13406
imp 13407 89
= 10344 1966
imp 13409 89
all 13410
imp 13411 89
imp 123 13412
imp 13408 13413
all 13414
= 6161 127
imp 13416 89
all 13417
imp 13418 89
* 1923 17
+ 13420 1
= 13421 163
imp 13422 89
all 13423
imp 13424 89
imp 123 13425
imp 13419 13426
all 13427
all 13428
spec 172 705 1843
spec 13429 705 13430
spec 13415 6 13431
spec 13404 1 13432
mp 5134 13433 5177
mp 201 13434 1843
mp 13366 13398 13435
mp 13334 13360 13436
= 716 716
spec 13328 17 1843
mp 13438 13439 13093
intro 13440
mp 13330 13437 13441
mp 13213 13325 13442
mp 13169 13207 13443
= 716 713
= 12979 1
imp 13446 13182
spec 125 716 1843
spec 13447 713 13448
= 1 12965
refl 713
law 13451
subst 13450 713 512 1843 13452
subst 13446 512 713 13453 1843
mp 13445 13449 13454
mp 13165 13444 13455
mp 13159 13160 13456
intro 13457
mp 201 13458 10727
intro 13459
dne 13460
intro 13461
intro 13462
intro 13463
gen 13464
gen 13465
gen 13466
gen 13467
gen 13468
gen 13469
mp 726 13153 13470
intro 13471
mp 219 10845 2502
subst 967 1 5 1843 2242
mp 119 3342 13474
mp 123 1843 13475
intro 13476
mp 975 13473 13477
intro 13478
gen 13479
gen 13480
mp 704 13472 13481
intro 13482
+ 5 257
= 13484 142
spec 12355 257 1843
* 5 572
+ 17 13487
= 13488 1
spec 7361 257 7362
subst 13489 258 142 12925 13490
mp 13485 13486 13491
intro 13492
mp 12357 1843 13493
intro 13494
gen 13495
mp 261 12918 13496
intro 13497
dne 13498
intro 13499
gen 13500
gen 13501
gen 13502
gen 13503
mp 701 13483 13504
intro 13505
* 6 512
s 13507
* 13508 1
* 12213 17
s 13510
= 13509 13511
imp 13512 89
all 13513
imp 13514 89
imp 8934 13515
all 13516
imp 13517 89
all 13518
imp 219 516
imp 392 13520
all 13521
* 6 656
s 13523
* 13524 1
* 5763 17
s 13526
= 13525 13527
imp 13528 89
all 13529
imp 13530 89
imp 567 13531
all 13532
imp 13533 89
all 13534
imp 13535 89
imp 13522 13536
imp 507 13537
spec 586 17 1843
spec 13538 5 13539
mp 637 13540 1843
mp 644 13541 1843
+ 12218 127
= 5 13543
imp 13544 89
all 13545
imp 13546 89
imp 13547 89
imp 12781 13548
imp 13549 89
imp 843 11877
imp 827 13551
all 13552
all 13553
imp 13554 89
imp 13550 13555
imp 13556 89
imp 13557 89
all 13558
imp 13559 89
s 12920
* 571 512
+ 13562 17
* 13561 13563
+ 512 13564
= 13565 606
imp 13566 89
all 13567
imp 13568 89
imp 13569 89
imp 604 13570
imp 13571 89
* 12240 127
s 13573
* 12239 663
+ 13575 142
* 13574 13576
+ 663 13577
= 13578 665
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 662 13583
imp 13584 89
imp 672 13585
imp 655 13586
all 13587
all 13588
imp 13589 89
imp 13572 13590
imp 13591 89
s 465
* 251 142
+ 13594 5
* 13593 13595
+ 142 13596
spec 13558 13597 1843
= 25 571
imp 13599 89
all 13600
imp 13601 89
spec 9393 251 9394
= 143 571
imp 13604 89
all 13605
imp 13606 89
= 25 142
imp 13608 89
all 13609
imp 13610 89
= 128 512
imp 13612 89
all 13613
imp 13614 89
imp 2817 136
imp 13615 13616
spec 3960 127 3961
spec 13617 251 13618
mp 13611 13619 1843
+ 5647 1
= 13621 571
imp 13622 89
all 13623
imp 13624 89
= 143 5647
imp 13626 89
all 13627
imp 13628 89
* 51 512
= 1913 13630
imp 13631 89
all 13632
imp 13633 89
+ 13630 1
= 13635 5
imp 13636 89
all 13637
imp 13638 89
imp 13639 2817
imp 13634 13640
imp 123 4300
imp 2175 13642
all 13643
spec 140 127 1843
spec 13644 5290 13645
spec 13641 251 13646
= 127 5290
spec 8069 5290 8070
= 1 5647
spec 56 127 1843
refl 5290
law 13652
subst 13650 5290 127 13651 13653
mp 13648 13649 13654
mp 13629 13647 13655
= 13635 712
imp 13657 89
all 13658
imp 13659 89
imp 2817 13660
imp 8420 13661
= 231 707
imp 13663 89
all 13664
imp 13665 89
+ 4793 1
= 13667 1264
imp 13668 89
all 13669
imp 13670 89
imp 123 13671
imp 13666 13672
all 13673
= 13667 163
imp 13675 89
all 13676
imp 13677 89
imp 123 13678
imp 637 13679
all 13680
all 13681
spec 172 51 1843
spec 13682 183 13683
spec 13674 127 13684
spec 13662 127 13685
mp 8416 13686 8429
spec 107 127 1843
mp 9666 13687 13688
mp 13625 13656 13689
mp 13607 13620 13690
mp 13602 13603 13691
mp 604 1843 13692
* 1 13595
+ 13694 142
* 13695 252
+ 13696 5
= 13597 13697
spec 13567 13695 1843
s 614
* 13700 13563
+ 512 13701
* 1 13563
+ 13703 512
* 13704 572
+ 13705 17
= 13702 13706
s 12782
* 12212 656
+ 13709 5
* 13708 13710
+ 656 13711
* 1 13710
+ 13713 656
* 13714 12213
+ 13715 5
= 13712 13716
all 13717
s 12805
* 12239 17
+ 13720 5
* 13719 13721
+ 17 13722
* 1 13721
+ 13724 17
* 13725 12240
+ 13726 5
= 13723 13727
all 13728
all 13729
spec 599 251 1843
spec 13730 142 13731
spec 13718 5 13732
spec 13707 1 13733
mp 13698 13699 13734
intro 13735
mp 13569 13693 13736
intro 13737
mp 13572 1843 13738
= 12860 13577
imp 13740 89
all 13741
imp 13742 89
* 11422 1
= 13744 5
imp 13745 89
all 13746
imp 13747 89
+ 834 5
= 13749 11459
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 11458 13754
imp 13755 89
imp 13748 13756
imp 11466 13757
+ 13709 127
* 13511 13759
= 184 11468
imp 13761 89
all 13762
imp 13763 89
+ 11473 17
= 867 13765
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13764 13770
imp 13771 89
* 11468 1
= 13773 5
imp 13774 89
all 13775
imp 13776 89
+ 867 5
= 13778 13765
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 13764 13783
imp 13784 89
imp 13777 13785
imp 13772 13786
all 13787
= 184 11994
imp 13789 89
all 13790
imp 13791 89
+ 11999 17
= 2012 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13792 13798
imp 13799 89
* 11994 1
= 13801 5
imp 13802 89
all 13803
imp 13804 89
+ 2012 5
= 13806 13793
imp 13807 89
all 13808
imp 13809 89
imp 13810 89
imp 13792 13811
imp 13812 89
imp 13805 13813
imp 13800 13814
all 13815
all 13816
= 3077 606
imp 13818 89
all 13819
imp 13820 89
imp 13821 89
imp 604 13822
imp 13823 89
+ 3077 5
= 13825 606
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 604 13830
imp 13831 89
imp 618 13832
imp 13824 13833
all 13834
all 13835
all 13836
spec 632 656 1843
spec 13837 512 13838
spec 13817 5 13839
spec 13788 1 13840
spec 13758 13760 13841
mp 672 13842 1843
= 12860 13574
imp 13844 89
all 13845
imp 13846 89
* 917 663
s 13848
* 13849 142
s 13850
= 13744 13851
imp 13852 89
all 13853
imp 13854 89
* 13851 5
= 13744 13856
imp 13857 89
all 13858
imp 13859 89
imp 13855 13860
= 13773 17
imp 13862 89
all 13863
imp 13864 89
= 13773 69
imp 13866 89
all 13867
imp 13868 89
imp 13865 13869
all 13870
spec 412 13508 1843
spec 13871 13511 13872
spec 13861 13759 13873
= 7 656
imp 13875 89
all 13876
imp 13877 89
* 6 663
s 13879
* 13880 1
= 13881 13851
imp 13882 89
all 13883
imp 13884 89
imp 13878 13885
spec 13886 5 1843
mp 655 13887 1843
mp 13847 13874 13888
mp 13743 13843 13889
intro 13890
intro 13891
gen 13892
gen 13893
mp 13589 13739 13894
intro 13895
mp 13592 13598 13896
intro 13897
mp 13560 1843 13898
intro 13899
gen 13900
mp 13519 13542 13901
intro 13902
dne 13903
intro 13904
intro 13905
intro 13906
gen 13907
gen 13908
gen 13909
gen 13910
mp 696 13506 13911
intro 13912
mp 604 1843 1843
intro 13914
intro 13915
mp 612 1843 13916
intro 13917
dne 13918
mp 604 1843 13919
mp 610 1843 1843
intro 13921
intro 13922
mp 612 1843 13923
intro 13924
dne 13925
+ 656 17
= 13927 13543
imp 13928 89
all 13929
imp 13930 89
= 12782 17
imp 13932 89
all 13933
+ 12245 142
= 2985 13935
imp 13936 89
all 13937
imp 13938 89
* 8 12213
+ 13940 127
= 13927 13941
spec 13937 8 1843
* 18 12240
+ 13944 142
= 2208 13945
* 5 12213
+ 13947 127
= 1 663
refl 656
law 13950
subst 13949 656 13948 1843 13951
* 17 12240
+ 13953 142
+ 13954 1
= 13955 13945
* 12240 5
= 1 13957
refl 12782
law 13959
subst 13958 12782 17 1843 13960
subst 1560 17 12782 13961 4518
+ 13954 13957
= 13963 1
* 142 512
* 1 13965
* 5 13965
* 5 512
+ 13968 127
+ 13967 13969
+ 5 13970
+ 7422 13971
+ 13966 13972
+ 1 13973
= 1 13945
= 13945 1
+ 13967 13968
+ 5 13977
+ 7422 13978
+ 13966 13979
+ 1 13980
+ 13981 127
* 512 656
* 5 13983
* 5 656
* 17 13983
* 17 656
+ 13986 13987
+ 17 13988
+ 13985 13989
+ 13984 13990
+ 5 13991
+ 13992 142
= 13993 1
+ 13980 127
+ 1 13995
+ 13991 142
+ 5 13997
= 13998 8
= 13997 1
+ 13979 127
+ 13966 14001
+ 13990 142
+ 13984 14003
+ 13984 1
= 14004 14005
= 14003 1
+ 13978 127
+ 7422 14008
+ 13989 142
+ 13985 14010
+ 13985 1
= 14011 14012
= 14010 1
+ 13977 127
+ 5 14015
+ 13988 142
+ 17 14017
= 14018 25
+ 13988 1
+ 13987 1
+ 13986 14021
= 14020 14022
* 656 663
* 127 14024
+ 14025 5
+ 14026 1
+ 14025 8
= 14027 14028
all 14029
spec 23 13967 1843
spec 14030 13968 14031
spec 14023 127 14032
refl 14016
law 14034
subst 14019 14015 13970 14033 14035
+ 13989 1
+ 17 14020
= 14037 14038
spec 7317 13977 7318
spec 14039 127 14040
subst 14014 14016 13971 14036 14041
refl 14009
law 14043
subst 14013 14008 13971 14042 14044
+ 13990 1
+ 13985 14037
= 14046 14047
* 17 663
+ 14049 5
+ 14050 1
+ 14049 8
= 14051 14052
all 14053
spec 23 7422 1843
spec 14054 13978 14055
spec 14048 127 14056
subst 14007 14009 13972 14045 14057
refl 14002
law 14059
subst 14006 14001 13972 14058 14060
+ 13991 1
+ 13984 14046
= 14062 14063
* 17 14024
+ 14065 5
+ 14066 1
+ 14065 8
= 14067 14068
all 14069
spec 23 13966 1843
spec 14070 13979 14071
spec 14064 127 14072
subst 14000 14002 13973 14061 14073
refl 13996
law 14075
subst 13999 13995 13973 14074 14076
+ 13992 1
+ 5 14062
= 14078 14079
spec 23 1 1843
spec 22 13980 14081
spec 14080 127 14082
subst 13994 13996 13974 14077 14083
= 13945 3784
= 13944 1
+ 13965 512
+ 51 14087
* 13 14088
+ 5 17
+ 13983 656
+ 51 14091
* 14090 14092
= 14093 1
+ 13966 7422
+ 1 14095
+ 14096 13978
+ 13984 13985
+ 5 14098
+ 14099 13989
= 14100 1
+ 14095 13978
+ 1 14102
+ 14098 13989
+ 5 14104
= 14105 8
+ 14098 1
+ 13984 14012
= 14107 14108
spec 14070 7422 14071
spec 14109 13978 14110
refl 14103
law 14112
subst 14106 14102 13980 14111 14113
+ 14099 1
+ 5 14107
= 14115 14116
spec 22 14095 14081
spec 14117 13978 14118
subst 14101 14103 13981 14114 14119
* 1 14088
* 5 14088
+ 14121 14122
* 5 14092
* 17 14092
+ 14124 14125
= 14126 1
+ 14096 14122
+ 14099 14125
= 14129 14115
= 14125 1
* 5 14087
+ 7536 14132
* 17 51
* 17 14091
+ 14134 14135
= 14136 1
+ 5 14132
+ 17 14135
= 14139 25
+ 13983 1
* 17 14141
+ 13986 70
= 14142 14143
* 127 8
+ 163 401
= 14145 14146
all 14147
spec 74 5 1843
spec 14148 13965 14149
spec 14144 512 14150
refl 14138
law 14152
subst 14140 14132 13977 14151 14153
+ 1 14135
= 14136 14155
refl 14133
law 14157
subst 14156 7536 5 9473 14158
subst 14137 14138 13978 14154 14159
* 17 231
+ 14134 70
= 14161 14162
spec 14148 51 14149
spec 14163 14087 14164
subst 14131 14133 13978 14160 14165
refl 14128
law 14167
subst 14130 14122 13978 14166 14168
+ 1 14125
= 14126 14170
= 14124 1
* 1 14087
+ 52 14173
* 5 14091
+ 7536 14175
= 14176 1
+ 1 14173
+ 5 14175
= 14179 8
* 5 14141
+ 13984 59
= 14181 14182
spec 73 13965 7546
spec 14183 512 14184
refl 14178
law 14186
subst 14180 14173 14095 14185 14187
+ 1 14175
= 14176 14189
refl 14174
law 14191
subst 14190 52 1 7554 14192
subst 14177 14178 14096 14188 14193
spec 7561 14087 7562
subst 14172 14174 14096 14194 14195
refl 14123
law 14197
subst 14171 14121 14096 14196 14198
subst 14127 14128 14097 14169 14199
* 14090 1
+ 59 70
= 14201 14202
spec 80 1 1843
spec 79 5 14204
spec 14203 14088 14205
subst 14094 14123 14097 14200 14206
subst 14094 14097 13981 14120 14207
* 13 12213
* 14090 12240
= 14210 14201
= 12240 1
+ 14087 51
+ 14091 51
= 14214 1
+ 51 512
+ 13965 14216
+ 13983 231
+ 51 14141
= 14218 14219
+ 14024 8
+ 14024 1
+ 5 14222
= 14221 14223
all 14224
spec 34 13965 1843
spec 14225 51 14226
spec 14220 512 14227
+ 13965 3715
+ 656 51
+ 13983 14230
= 14231 14141
+ 1 656
= 2003 14233
spec 15 512 1843
spec 14234 51 14235
refl 14229
law 14237
subst 14232 3715 14216 14236 14238
+ 14091 1
+ 13983 2003
= 14240 14241
+ 14024 5
+ 14243 1
= 14244 14221
all 14245
spec 23 13965 1843
spec 14246 512 14247
spec 14242 51 14248
subst 14215 14229 14217 14239 14249
subst 14215 14217 14088 14228 14250
s 14087
= 1 14214
+ 14087 0
s 14254
+ 14091 0
s 14256
= 14257 208
add0 14087
law 14259
refl 14255
law 14261
subst 14258 14254 14087 14260 14262
addS 14087 0
law 14264
subst 14215 14255 14252 14263 14265
refl 14213
law 14267
subst 14253 14213 14252 14266 14268
= 12240 208
= 12239 1
* 3701 512
* 14216 656
= 14273 1
+ 512 13965
spec 14234 13965 14235
+ 13630 13965
* 51 656
+ 14278 13983
+ 1 13983
= 14279 14280
spec 56 512 1843
refl 14277
law 14283
subst 14281 13630 512 14282 14284
* 14216 1
+ 55 6738
= 14286 14287
spec 7467 142 7468
spec 14288 512 14289
subst 14274 14277 14275 14285 14290
subst 14274 14275 14087 14276 14291
* 1 656
= 12239 14293
= 707 1
= 1 3715
= 3715 1
= 3307 208
add0 142
law 14299
refl 3791
law 14301
subst 14298 3790 142 14300 14302
addS 142 0
law 14304
subst 14297 3791 705 14303 14305
refl 3713
law 14307
subst 14296 3713 705 14306 14308
subst 14295 3713 3701 3721 14309
refl 12212
law 14311
subst 14294 705 3701 14310 14312
subst 14271 14272 14087 14292 14313
refl 12213
law 14315
subst 14270 12212 14087 14314 14316
subst 14212 14252 14213 14269 14317
subst 14212 14213 14088 14251 14318
refl 14209
law 14320
subst 14211 12213 14088 14319 14321
= 13944 12245
spec 7361 1 7362
refl 13940
law 14325
subst 14323 8 13 14324 14326
subst 14086 14209 14089 14322 14327
subst 14086 14089 13981 14208 14328
refl 13941
law 14330
subst 14085 13940 13981 14329 14331
subst 13976 13982 13974 14084 14332
subst 13975 13941 13974 14333 14331
+ 13971 14096
+ 13987 142
+ 13986 14336
+ 17 14337
+ 14338 14099
= 14339 1
+ 7422 13970
+ 13966 14341
+ 1 14342
+ 5 14343
+ 13985 14337
+ 13984 14345
+ 5 14346
+ 17 14347
= 14348 1
+ 5 14342
+ 1 14350
+ 17 14346
+ 5 14352
= 14353 8
= 14352 1
+ 5 14341
+ 13966 14356
+ 17 14345
+ 13984 14358
= 14359 14005
+ 17 14012
+ 13985 25
= 14361 14362
spec 7303 7422 7304
spec 14363 13970 14364
refl 14357
law 14366
subst 14360 14356 13972 14365 14367
+ 17 14005
+ 13984 25
= 14369 14370
spec 7303 13966 7304
spec 14371 14341 14372
subst 14355 14357 13973 14368 14373
refl 14351
law 14375
subst 14354 14350 13973 14374 14376
spec 7303 1 7304
spec 32 14342 14378
subst 14349 14351 13974 14377 14379
+ 13970 14096
+ 5 14381
+ 14337 14099
+ 17 14383
= 14384 25
= 14383 1
+ 7422 13969
+ 13966 14387
+ 1 14388
+ 13967 14389
+ 13985 14336
+ 13984 14391
+ 5 14392
+ 13986 14393
= 14394 1
+ 13967 14388
+ 1 14396
+ 13986 14392
+ 5 14398
= 14399 8
= 14398 1
+ 13967 14387
+ 13966 14402
+ 13986 14391
+ 13984 14404
= 14405 14005
+ 13986 14012
+ 13986 1
+ 13985 14408
= 14407 14409
+ 14025 1
+ 5 14411
= 14028 14412
all 14413
spec 34 13967 1843
spec 14414 7422 14415
spec 14410 13969 14416
refl 14403
law 14418
subst 14406 14402 14341 14417 14419
+ 13986 14005
+ 13984 14408
= 14421 14422
spec 14414 13966 14415
spec 14423 14387 14424
subst 14401 14403 14342 14420 14425
refl 14397
law 14427
subst 14400 14396 14342 14426 14428
+ 13986 8
+ 5 14408
= 14430 14431
spec 14414 1 14415
spec 14432 14388 14433
subst 14395 14397 14343 14429 14434
+ 13969 14096
+ 13967 14436
+ 14336 14099
+ 13986 14438
= 14439 14408
= 14438 1
+ 7422 127
+ 13966 14442
+ 1 14443
+ 13968 14444
+ 13985 142
+ 13984 14446
+ 5 14447
+ 13987 14448
= 14449 1
+ 13968 14443
+ 1 14451
+ 13987 14447
+ 5 14453
= 14454 8
= 14453 1
+ 13968 14442
+ 13966 14457
+ 13987 14446
+ 13984 14459
= 14460 14005
+ 13987 14012
+ 13985 14021
= 14462 14463
* 127 663
+ 14465 8
+ 14465 1
+ 5 14467
= 14466 14468
all 14469
spec 34 13968 1843
spec 14470 7422 14471
spec 14464 127 14472
refl 14458
law 14474
subst 14461 14457 14387 14473 14475
+ 13987 14005
+ 13984 14021
= 14477 14478
spec 14470 13966 14471
spec 14479 14442 14480
subst 14456 14458 14388 14476 14481
refl 14452
law 14483
subst 14455 14451 14388 14482 14484
+ 13987 8
+ 5 14021
= 14486 14487
spec 14470 1 14471
spec 14488 14443 14489
subst 14450 14452 14389 14485 14490
+ 127 14096
+ 13968 14492
+ 142 14099
+ 13987 14494
= 14495 14021
= 14494 1
+ 127 14095
+ 1 14498
+ 142 14098
+ 5 14500
= 14501 8
= 14500 1
+ 127 7422
+ 13966 14504
+ 142 13985
+ 13984 14506
= 14507 14005
spec 3785 7422 3786
refl 14505
law 14510
subst 14508 14504 14442 14509 14511
+ 142 14005
+ 13984 143
= 14513 14514
spec 3709 13966 3710
spec 14515 7422 14516
subst 14503 14505 14443 14512 14517
refl 14499
law 14519
subst 14502 14498 14443 14518 14520
spec 3709 1 3710
spec 7482 14095 14522
subst 14497 14499 14444 14521 14523
refl 14493
law 14525
subst 14496 14492 14444 14524 14526
+ 14336 1
+ 13987 143
= 14528 14529
+ 14465 5
+ 14531 1
= 14532 14466
all 14533
spec 23 13968 1843
spec 14534 127 14535
spec 14530 14096 14536
subst 14441 14493 14445 14527 14537
subst 14441 14445 14389 14491 14538
refl 14437
law 14540
subst 14440 14436 14389 14539 14541
+ 14337 1
+ 13986 14528
= 14543 14544
spec 14030 13969 14031
spec 14545 14096 14546
subst 14386 14437 14390 14542 14547
subst 14386 14390 14343 14435 14548
refl 14382
law 14550
subst 14385 14381 14343 14549 14551
+ 14338 1
+ 17 14543
= 14553 14554
spec 7317 13970 7318
spec 14555 14096 14556
subst 14340 14382 14344 14552 14557
subst 14340 14344 13974 14380 14558
+ 13971 12782
+ 14338 13957
= 14561 14553
= 13957 1
* 14088 1
* 14092 5
= 14565 1
* 14087 1
+ 55 14567
* 14091 5
+ 232 14569
= 14570 1
+ 1 14567
+ 5 14569
= 14573 8
= 14569 1
* 13965 1
+ 14576 6738
* 13983 5
+ 14578 8164
= 14579 1
+ 13966 6738
+ 13984 8164
= 14582 14005
= 6749 14293
spec 66 512 1843
spec 14584 1 14585
refl 14581
law 14587
subst 14583 6738 7422 14586 14588
= 14579 8225
= 14578 1
* 142 7422
* 512 13985
= 14593 1
* 7392 512
* 13968 1
* 5 6738
= 14596 14597
spec 86 1 1843
spec 85 142 14599
spec 14598 512 14600
* 6729 512
* 7414 656
= 14603 14293
refl 14602
law 14605
subst 14604 6729 7392 7425 14606
= 1 14603
* 7414 1
* 512 59
= 14609 14610
spec 10787 1 10788
spec 14611 512 14612
subst 14608 14602 14592 14613 14606
subst 14594 14602 14595 14607 14614
subst 14594 14595 13966 14601 14615
* 142 6738
* 512 8164
= 14618 6738
refl 14617
law 14620
subst 14619 6738 7422 14586 14621
* 13983 1
* 512 6749
= 14623 14624
spec 10787 512 10788
spec 14625 1 14626
subst 14591 14617 14592 14622 14627
subst 14591 14592 13966 14616 14628
refl 14577
law 14630
subst 14590 14576 13966 14629 14631
subst 14580 14581 14095 14589 14632
* 14091 1
+ 14623 6749
= 14634 14635
* 14243 1
* 14024 1
+ 14638 59
= 14637 14639
all 14640
spec 80 13965 1843
spec 14641 512 14642
spec 14636 1 14643
subst 14575 14577 14095 14633 14644
refl 14572
law 14646
subst 14574 14567 14095 14645 14647
+ 1 14569
= 14570 14649
refl 14568
law 14651
subst 14650 55 1 7456 14652
subst 14571 14572 14096 14648 14653
* 14092 1
+ 55 14634
= 14655 14656
spec 7467 14087 7468
spec 14657 1 14658
subst 14566 14568 14096 14654 14659
= 13957 64
subst 14661 12213 14088 14319 13960
subst 14563 14564 14096 14660 14662
refl 14560
law 14664
subst 14562 12782 14096 14663 14665
+ 1 13957
= 13963 14667
= 13954 1
= 13954 3784
= 13953 1
= 13953 70
refl 13947
law 14673
subst 14672 12213 14088 14319 14674
subst 14671 14122 13978 14166 14675
refl 13948
law 14677
subst 14670 13947 13978 14676 14678
subst 14669 14008 13971 14042 14679
+ 13948 12782
refl 14681
law 14682
subst 14668 13948 13971 14680 14683
subst 13964 14560 14335 14666 14684
subst 13964 14335 13974 14559 14685
subst 13964 13974 13941 14334 14686
subst 13956 12782 17 13962 14687
subst 13946 13948 656 13952 14688
mp 13942 13943 14689
intro 14690
mp 13939 1843 14691
intro 14692
gen 14693
mp 13934 1843 14694
intro 14695
dne 14696
mp 13931 1843 14697
intro 14698
gen 14699
mp 609 13926 14700
intro 14701
dne 14702
mp 623 13920 14703
intro 14704
intro 14705
intro 14706
gen 14707
gen 14708
gen 14709
gen 14710
gen 14711
mp 633 13913 14712
intro 14713
+ 9524 17
* 810 14715
+ 127 14716
= 14717 1
* 1 7418
* 17 127
* 1 14720
* 17 9487
* 1 14722
+ 17 14720
+ 5 14724
+ 14723 14725
+ 14721 14726
+ 14719 14727
+ 64 14728
* 5 14715
+ 14730 127
* 14731 705
+ 14732 17
= 1 14733
= 14733 1
+ 14723 14724
+ 14721 14736
+ 14719 14737
+ 64 14738
+ 14739 5
* 5 10129
* 127 142
* 5 14742
* 127 9540
* 5 14744
+ 127 14742
+ 14745 14746
+ 14743 14747
+ 14741 14748
+ 9441 14749
+ 14750 17
= 14751 1
+ 14738 5
+ 64 14753
+ 14749 17
+ 9441 14755
+ 9441 1
= 14756 14757
= 14755 1
+ 14737 5
+ 14719 14760
+ 14748 17
+ 14741 14762
+ 14741 1
= 14763 14764
= 14762 1
+ 14736 5
+ 14721 14767
+ 14747 17
+ 14743 14769
+ 14743 1
= 14770 14771
= 14769 1
+ 14724 5
+ 14723 14774
+ 14746 17
+ 14745 14776
+ 14745 1
= 14777 14778
= 14776 1
+ 5 14720
+ 17 14781
+ 127 25
+ 17 128
= 14783 14784
spec 7483 5 7484
spec 14785 14720 14786
+ 14720 5
+ 17 14788
+ 14742 17
+ 127 14790
= 14791 128
+ 14742 1
+ 1 14742
= 14793 14794
spec 15 14720 1843
spec 14795 5 14796
refl 14789
law 14798
subst 14792 14788 14781 14797 14799
+ 14746 1
+ 127 14793
= 14801 14802
spec 7497 14720 7498
spec 14803 5 14804
subst 14780 14789 14782 14800 14805
subst 14780 14782 14725 14787 14806
refl 14775
law 14808
subst 14779 14774 14725 14807 14809
+ 14747 1
+ 14745 14801
= 14811 14812
* 142 9643
* 17 14814
+ 14815 5
+ 14816 1
+ 14815 8
= 14817 14818
all 14819
spec 23 14723 1843
spec 14820 14724 14821
spec 14813 5 14822
subst 14773 14775 14726 14810 14823
refl 14768
law 14825
subst 14772 14767 14726 14824 14826
+ 14748 1
+ 14743 14811
= 14828 14829
* 17 13965
+ 14831 5
+ 14832 1
+ 14831 8
= 14833 14834
all 14835
spec 23 14721 1843
spec 14836 14736 14837
spec 14830 5 14838
subst 14766 14768 14727 14827 14839
refl 14761
law 14841
subst 14765 14760 14727 14840 14842
+ 14749 1
+ 14741 14828
= 14844 14845
* 127 512
* 17 14847
+ 14848 5
+ 14849 1
+ 14848 8
= 14850 14851
all 14852
spec 23 14719 1843
spec 14853 14737 14854
spec 14846 5 14855
subst 14759 14761 14728 14843 14856
refl 14754
law 14858
subst 14758 14753 14728 14857 14859
+ 14750 1
+ 9441 14844
= 14861 14862
+ 14788 1
+ 14720 8
= 14864 14865
all 14866
spec 23 64 1843
spec 14867 14738 14868
spec 14863 5 14869
subst 14752 14754 14729 14860 14870
= 14733 42
= 14732 1
+ 14721 17
+ 64 14874
* 14875 1910
+ 14743 127
+ 9441 14877
* 14878 3701
= 14879 1
+ 64 14719
+ 14881 14737
+ 9441 14741
+ 14883 1
+ 9441 14764
= 14884 14885
spec 14867 14719 14868
spec 14886 14737 14887
* 64 1910
* 14874 1910
+ 14889 14890
* 9441 3701
* 14877 3701
+ 14892 14893
= 14894 1
+ 14881 14890
+ 14883 14893
= 14897 14884
= 14893 1
+ 14721 14723
+ 14900 14724
+ 14743 14745
+ 14902 1
+ 14743 14778
= 14903 14904
spec 14836 14723 14837
spec 14905 14724 14906
* 14721 1910
* 17 1910
+ 14908 14909
* 14743 3701
* 127 3701
+ 14911 14912
= 14913 1
+ 14900 14909
+ 14902 14912
= 14916 14903
= 14912 1
+ 14134 14720
* 127 51
+ 14920 14742
= 14921 14794
spec 53 17 1843
refl 14919
law 14924
subst 14922 14134 17 14923 14925
* 127 231
+ 14920 401
= 14927 14928
* 142 8
+ 7897 6729
= 14930 14931
all 14932
spec 74 17 1843
spec 14933 51 14934
spec 14929 127 14935
subst 14918 14919 14724 14926 14936
refl 14915
law 14938
subst 14917 14909 14724 14937 14939
+ 1 14912
= 14913 14941
= 14911 1
* 14721 51
* 14721 127
+ 14944 14945
* 14743 51
* 14743 142
+ 14947 14948
= 14949 1
+ 14721 14945
+ 14743 14948
= 14952 14771
= 14948 1
* 14720 127
* 1 14955
* 14742 142
* 5 14957
= 14958 59
* 14742 1
* 127 6729
= 14960 14961
= 10772 10767
all 14963
spec 86 17 1843
spec 14964 127 14965
spec 14962 127 14966
refl 14956
law 14968
subst 14959 14955 14722 14967 14969
* 14743 1
* 5 14960
= 14971 14972
spec 85 14720 14599
spec 14973 127 14974
subst 14954 14956 14723 14970 14975
refl 14951
law 14977
subst 14953 14945 14723 14976 14978
+ 1 14948
= 14949 14980
spec 53 14721 1843
refl 14946
law 14983
subst 14981 14944 14721 14982 14984
subst 14950 14951 14900 14979 14985
* 14743 231
+ 14947 14971
= 14987 14988
* 14831 8
* 14831 5
* 14831 1
+ 14991 14992
= 14990 14993
all 14994
spec 74 14721 1843
spec 14995 51 14996
spec 14989 127 14997
subst 14943 14946 14900 14986 14998
refl 14910
law 15000
subst 14942 14908 14900 14999 15001
subst 14914 14915 14901 14940 15002
* 14877 1
+ 14971 401
= 15004 15005
* 14832 1
+ 14992 59
= 15007 15008
all 15009
spec 80 14721 1843
spec 15010 17 15011
spec 15006 1910 15012
subst 14899 14910 14901 15003 15013
subst 14899 14901 14737 14907 15014
refl 14896
law 15016
subst 14898 14890 14737 15015 15017
+ 1 14893
= 14894 15019
= 14892 1
* 64 51
* 64 127
+ 15022 15023
* 9441 51
* 9441 142
+ 15025 15026
= 15027 1
+ 64 15023
+ 9441 15026
= 15030 14757
* 9441 1
* 5 70
= 15032 15033
spec 85 5 14599
spec 15034 127 15035
refl 15029
law 15037
subst 15031 15023 14719 15036 15038
+ 1 15026
= 15027 15040
spec 53 64 1843
refl 15024
law 15043
subst 15041 15022 64 15042 15044
subst 15028 15029 14881 15039 15045
* 9441 231
+ 15025 15032
= 15047 15048
* 14720 8
* 14720 5
* 14720 1
+ 15051 15052
= 15050 15053
all 15054
spec 74 64 1843
spec 15055 51 15056
spec 15049 127 15057
subst 15021 15024 14881 15046 15058
refl 14891
law 15060
subst 15020 14889 14881 15059 15061
subst 14895 14896 14882 15018 15062
* 14878 1
+ 15032 15004
= 15064 15065
* 14788 1
+ 15052 59
= 15067 15068
all 15069
spec 80 64 1843
spec 15070 14874 15071
spec 15066 1910 15072
subst 14880 14891 14882 15063 15073
subst 14880 14882 14739 14888 15074
* 14875 446
* 14878 705
= 15077 15064
refl 15076
law 15079
subst 15078 446 1910 3804 15080
* 1 705
= 14732 15082
= 14731 1
+ 64 14721
+ 15085 17
+ 9441 14743
+ 15087 1
+ 9441 14771
= 15088 15089
spec 14867 14721 14868
spec 15090 17 15091
= 14731 2208
= 14730 1
* 1 14781
* 5 25
+ 9441 59
= 15096 15097
spec 73 5 7546
spec 15098 14720 15099
= 14730 59
= 14715 1
= 14715 42
spec 10136 17 10137
refl 589
law 15105
subst 15103 496 14720 15104 15106
subst 15102 14788 14781 14797 15107
refl 592
law 15109
subst 15101 589 14781 15108 15110
subst 15094 15095 15085 15100 15111
refl 593
law 15113
subst 15093 592 15085 15112 15114
subst 15084 15086 14875 15092 15115
refl 594
law 15117
subst 15083 593 14875 15116 15118
subst 14873 15076 14876 15081 15119
subst 14873 14876 14739 15075 15120
refl 595
law 15122
subst 14872 594 14739 15121 15123
subst 14735 14740 14729 14871 15124
subst 14734 595 14729 15125 15123
+ 14723 14781
+ 14721 15127
+ 14719 15128
+ 64 15129
+ 17 15130
+ 17 14742
+ 14745 15132
+ 14743 15133
+ 14741 15134
+ 9441 15135
+ 127 15136
= 15137 1
+ 17 15129
+ 64 15139
+ 127 15135
+ 9441 15141
= 15142 14757
= 15141 1
+ 17 15128
+ 14719 15145
+ 127 15134
+ 14741 15147
= 15148 14764
= 15147 1
+ 17 15127
+ 14721 15151
+ 127 15133
+ 14743 15153
= 15154 14771
= 15153 1
+ 14723 14782
+ 127 15132
+ 14745 15158
= 15159 14778
refl 15157
law 15161
subst 15160 14782 14725 14787 15162
+ 127 14778
+ 14745 128
= 15164 15165
spec 7483 14723 7484
spec 15166 14781 15167
subst 15156 15157 14726 15163 15168
refl 15152
law 15170
subst 15155 15151 14726 15169 15171
+ 127 14771
+ 14743 128
= 15173 15174
spec 7483 14721 7484
spec 15175 15127 15176
subst 15150 15152 14727 15172 15177
refl 15146
law 15179
subst 15149 15145 14727 15178 15180
+ 127 14764
+ 14741 128
= 15182 15183
spec 7483 14719 7484
spec 15184 15128 15185
subst 15144 15146 14728 15181 15186
refl 15140
law 15188
subst 15143 15139 14728 15187 15189
+ 127 14757
+ 9441 128
= 15191 15192
spec 7483 64 7484
spec 15193 15129 15194
subst 15138 15140 14729 15190 15195
= 14717 128
= 14716 1
+ 1 7431
+ 51 15199
* 15200 14781
* 5 142
+ 5 15202
+ 51 15203
* 15204 15132
= 15205 1
+ 14719 14900
+ 64 15207
+ 14781 15208
+ 14741 14902
+ 9441 15210
+ 15132 15211
= 15212 1
+ 14723 14720
+ 14721 15214
+ 14719 15215
+ 64 15216
+ 5 15217
+ 14745 14742
+ 14743 15219
+ 14741 15220
+ 9441 15221
+ 17 15222
= 15223 1
+ 5 15216
+ 64 15225
+ 17 15221
+ 9441 15227
= 15228 14757
= 15227 1
+ 5 15215
+ 14719 15231
+ 17 15220
+ 14741 15233
= 15234 14764
= 15233 1
+ 5 15214
+ 14721 15237
+ 17 15219
+ 14743 15239
= 15240 14771
+ 17 14778
+ 14745 25
= 15242 15243
spec 7303 14723 7304
spec 15244 14720 15245
refl 15238
law 15247
subst 15241 15237 15127 15246 15248
+ 17 14771
+ 14743 25
= 15250 15251
spec 7303 14721 7304
spec 15252 15214 15253
subst 15236 15238 15128 15249 15254
refl 15232
law 15256
subst 15235 15231 15128 15255 15257
+ 17 14764
+ 14741 25
= 15259 15260
spec 7303 14719 7304
spec 15261 15215 15262
subst 15230 15232 15129 15258 15263
refl 15226
law 15265
subst 15229 15225 15129 15264 15266
+ 17 14757
+ 9441 25
= 15268 15269
spec 7303 64 7304
spec 15270 15216 15271
subst 15224 15226 15130 15267 15272
+ 14720 15208
+ 5 15274
+ 14742 15211
+ 17 15276
= 15277 25
= 15276 1
+ 14720 15207
+ 64 15280
+ 14742 15210
+ 9441 15282
= 15283 14757
= 15282 1
+ 14720 14900
+ 14719 15286
+ 14742 14902
+ 14741 15288
= 15289 14764
= 15288 1
+ 14720 14723
+ 14721 15292
+ 14742 14745
+ 14743 15294
= 15295 14771
spec 14795 14723 14796
refl 15293
law 15298
subst 15296 15292 15214 15297 15299
+ 14742 14771
+ 14743 14793
= 15301 15302
+ 13965 8
+ 13965 1
+ 5 15305
= 15304 15306
all 15307
spec 34 14720 1843
spec 15308 14721 15309
spec 15303 14723 15310
subst 15291 15293 15215 15300 15311
refl 15287
law 15313
subst 15290 15286 15215 15312 15314
+ 14742 14764
+ 14741 14793
= 15316 15317
spec 15308 14719 15309
spec 15318 14900 15319
subst 15285 15287 15216 15315 15320
refl 15281
law 15322
subst 15284 15280 15216 15321 15323
+ 14742 14757
+ 9441 14793
= 15325 15326
spec 15308 64 15309
spec 15327 15207 15328
subst 15279 15281 15217 15324 15329
refl 15275
law 15331
subst 15278 15274 15217 15330 15332
+ 15132 1
+ 17 14793
= 15334 15335
spec 7317 14720 7318
spec 15336 15208 15337
subst 15213 15275 15218 15333 15338
subst 15213 15218 15130 15273 15339
* 51 14781
* 15199 14781
+ 15341 15342
* 51 15132
* 15203 15132
+ 15344 15345
= 15346 1
+ 14781 15342
+ 15132 15345
= 15349 15334
= 15345 1
+ 14719 14723
+ 15085 15352
+ 14741 14745
+ 15087 15354
= 15355 1
+ 14721 15352
+ 64 15357
+ 14743 15354
+ 9441 15359
= 15360 14757
+ 14743 14764
+ 14741 14771
= 15362 15363
+ 14831 1
+ 5 15365
= 14834 15366
all 15367
spec 34 14721 1843
spec 15368 14719 15369
spec 15364 14723 15370
refl 15358
law 15372
subst 15361 15357 15207 15371 15373
spec 15090 15352 15091
subst 15356 15358 15208 15374 15375
* 7431 14781
+ 15095 15377
* 5 15132
* 15202 15132
+ 15379 15380
= 15381 1
+ 15085 15377
+ 15087 15380
= 15384 15088
= 15380 1
* 7431 5
* 7431 14720
+ 15387 15388
* 15202 17
* 15202 14742
+ 15390 15391
= 15392 1
+ 14719 15388
+ 14741 15391
= 15395 14764
= 15391 1
* 127 14720
* 1 15398
* 142 14742
* 5 15400
= 15401 59
= 15400 1
* 496 127
* 9524 142
= 15405 7392
refl 15404
law 15407
subst 15406 496 14720 15104 15408
= 1 15405
* 9524 1
* 142 401
= 15411 15412
all 14611
spec 86 127 1843
spec 15414 17 15415
spec 15413 127 15416
subst 15410 15404 15398 15417 15408
subst 15403 15404 14955 15409 15418
subst 15403 14955 14722 14967 15419
refl 15399
law 15421
subst 15402 15398 14722 15420 15422
* 15202 1
* 5 6729
= 15424 15425
spec 85 127 14599
spec 15426 14720 15427
subst 15397 15399 14723 15423 15428
refl 15394
law 15430
subst 15396 15388 14723 15429 15431
+ 1 15391
= 15392 15433
= 15390 1
* 1 163
* 5 161
= 15437 59
refl 15436
law 15439
subst 15438 163 7418 10138 15440
spec 15426 5 15427
subst 15435 15436 14719 15441 15442
refl 15389
law 15444
subst 15434 15387 14719 15443 15445
subst 15393 15394 15352 15432 15446
* 15202 25
+ 15390 15424
= 15448 15449
* 17 512
* 15451 8
* 15451 5
* 15451 1
+ 15453 15454
= 15452 15455
all 15456
spec 74 7431 1843
spec 15457 5 15458
spec 15450 14720 15459
subst 15386 15389 15352 15447 15460
refl 15383
law 15462
subst 15385 15377 15352 15461 15463
+ 1 15380
= 15381 15465
refl 15378
law 15467
subst 15466 15095 15085 15100 15468
subst 15382 15383 15353 15464 15469
* 15203 1
+ 59 15424
= 15471 15472
spec 79 7431 14204
spec 15473 14781 15474
subst 15351 15378 15353 15470 15475
subst 15351 15353 15208 15376 15476
refl 15348
law 15478
subst 15350 15342 15208 15477 15479
+ 1 15345
= 15346 15481
= 15344 1
* 51 14720
+ 232 15484
* 51 14742
+ 4793 15486
= 15487 1
+ 5 15484
+ 17 15486
= 15490 25
spec 56 14720 1843
refl 15489
law 15493
subst 15491 15484 14720 15492 15494
+ 1 15486
= 15487 15496
refl 15485
law 15498
subst 15497 232 5 10289 15499
subst 15488 15489 14781 15495 15500
* 51 25
+ 4793 55
= 15502 15503
spec 9063 5 9064
spec 15504 14720 15505
subst 15483 15485 14781 15501 15506
refl 15343
law 15508
subst 15482 15341 14781 15507 15509
subst 15347 15348 15209 15480 15510
* 15204 1
+ 55 15471
= 15512 15513
spec 7467 15199 7468
spec 15514 14781 15515
subst 15206 15343 15209 15511 15516
subst 15206 15209 15130 15340 15517
* 15200 589
* 15204 14715
= 15520 15512
refl 15519
law 15522
subst 15521 589 14781 15108 15523
* 1 14715
= 14716 15525
= 810 1
+ 15199 51
+ 15203 51
= 15529 1
+ 51 7431
+ 1 15531
+ 5 231
= 15533 9031
spec 34 1 1843
spec 33 51 15535
spec 15534 7431 15536
+ 7431 51
+ 1 15538
+ 15202 51
+ 5 15540
= 15541 8
+ 15202 1
+ 1 15202
= 15543 15544
spec 15 7431 1843
spec 15545 51 15546
refl 15539
law 15548
subst 15542 15538 15531 15547 15549
+ 15203 1
+ 5 15543
= 15551 15552
spec 22 7431 14081
spec 15553 51 15554
subst 15530 15539 15532 15550 15555
subst 15530 15532 15200 15537 15556
s 15199
= 1 15529
+ 15199 0
s 15560
+ 15203 0
s 15562
= 15563 208
add0 15199
law 15565
refl 15561
law 15567
subst 15564 15560 15199 15566 15568
addS 15199 0
law 15570
subst 15530 15561 15558 15569 15571
refl 15528
law 15573
subst 15559 15528 15558 15572 15574
= 810 208
= 712 1
* 1910 1
* 3701 5
= 15579 1
+ 55 401
+ 232 7897
= 15582 1
+ 1 401
+ 5 7897
= 15585 8
spec 10136 1 10137
refl 15584
law 15588
subst 15586 401 7431 15587 15589
+ 1 7897
= 15582 15591
refl 15581
law 15593
subst 15592 55 1 7456 15594
subst 15583 15584 15199 15590 15595
spec 10296 1 10297
subst 15580 15581 15199 15596 15597
= 712 64
refl 451
law 15600
subst 15599 446 1910 3804 15601
subst 15577 15578 15199 15598 15602
refl 588
law 15604
subst 15576 451 15199 15603 15605
subst 15527 15558 15528 15575 15606
subst 15527 15528 15200 15557 15607
refl 590
law 15609
subst 15526 588 15200 15608 15610
subst 15198 15519 15201 15524 15611
subst 15198 15201 15130 15518 15612
refl 591
law 15614
subst 15197 590 15130 15613 15615
subst 14718 15131 14729 15196 15616
subst 14718 14729 595 15126 15617
gen 15618
gen 15619
gen 15620
gen 15621
mp 600 14714 15622
intro 15623
imp 567 13515
all 15625
imp 15626 89
all 15627
imp 15628 89
imp 219 15629
all 15630
spec 15630 1 1843
mp 107 15632 10037
intro 15633
imp 450 13515
all 15635
imp 15636 89
all 15637
imp 15638 89
imp 527 15639
imp 15630 15640
all 15641
imp 8760 578
all 15643
imp 15644 89
all 15645
imp 15646 89
imp 112 15647
ind 15630
* 6 127
s 15650
* 15651 1
* 252 0
s 15653
= 15652 15654
imp 15655 89
all 15656
imp 15657 89
imp 8760 15658
all 15659
spec 15645 0 1843
mp 15660 15661 8783
intro 15662
intro 15663
mp 15648 15649 15664
spec 12741 5 12742
mp 117 15666 12744
mp 527 15667 1843
mp 219 1843 15668
= 7 705
imp 15670 89
all 15671
imp 15672 89
* 12240 17
s 15674
= 13525 15675
imp 15676 89
all 15677
imp 15678 89
imp 15673 15679
all 15680
imp 15681 89
all 15682
imp 15683 89
* 532 5
= 15685 13708
imp 15686 89
all 15687
imp 15688 89
imp 15689 89
all 15690
* 658 5
= 15692 13719
imp 15693 89
all 15694
imp 15695 89
imp 15696 89
all 15697
imp 15698 89
imp 8934 15699
imp 9666 15700
imp 12238 15701
imp 1909 15702
imp 4234 4140
imp 392 15704
all 15705
* 829 5
s 13744
= 15707 15708
imp 15709 89
all 15710
imp 15711 89
imp 15712 89
all 15713
imp 15714 89
imp 527 15715
imp 12357 15716
imp 15706 15717
imp 2000 15718
all 15719
= 231 663
imp 15721 89
all 15722
imp 15723 89
= 59 834
imp 15725 89
all 15726
imp 15727 89
imp 511 15728
imp 392 15729
all 15730
* 862 5
* 11542 1
s 15733
= 15732 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
all 15739
imp 15740 89
imp 527 15741
imp 523 15742
imp 15731 15743
imp 15724 15744
all 15745
all 15746
spec 548 127 1843
spec 15747 17 15748
spec 15720 17 15749
spec 15703 5 15750
mp 507 15751 1843
mp 519 15752 1843
mp 9662 15753 9696
mp 884 15754 1843
= 7 707
imp 15756 89
all 15757
imp 15758 89
* 13849 17
s 15760
= 13881 15761
imp 15762 89
all 15763
imp 15764 89
imp 15759 15765
all 15766
imp 15767 89
all 15768
imp 15769 89
= 7 917
imp 15771 89
all 15772
imp 15773 89
* 12496 1
* 12527 17
s 15776
= 15775 15777
imp 15778 89
all 15779
imp 15780 89
imp 15774 15781
all 15782
imp 15783 89
all 15784
imp 15785 89
* 142 15761
+ 15787 17
* 13849 15788
s 15789
= 13881 15790
imp 15791 89
all 15792
imp 15793 89
imp 15759 15794
all 15795
* 17 13708
+ 15797 1
spec 15784 15798 1843
* 862 1
= 15800 5
imp 15801 89
all 15802
imp 15803 89
s 13957
* 13574 15805
* 127 15805
+ 15807 5
* 12240 15808
s 15809
= 1 15790
* 13849 1
s 15812
* 142 15813
+ 15814 1
* 13849 15815
s 15816
* 13851 15813
= 15817 15818
* 12527 1
s 15820
* 5 15821
+ 15822 1
* 12527 15823
s 15824
* 12527 5
s 15826
* 15827 15821
= 15825 15828
all 15829
spec 559 12240 1843
spec 15830 127 15831
spec 15819 5 15832
refl 15810
law 15834
subst 15811 15810 15806 15833 15835
imp 1863 89
* 13851 15761
= 13881 15838
imp 15839 89
all 15840
imp 15841 89
* 12527 512
s 15843
= 15800 15844
imp 15845 89
all 15846
imp 15847 89
* 15844 5
= 15800 15849
imp 15850 89
all 15851
imp 15852 89
imp 15848 15853
= 13801 17
imp 15855 89
all 15856
imp 15857 89
= 13801 69
imp 15859 89
all 15860
imp 15861 89
imp 15858 15862
all 15863
* 208 656
s 15865
spec 412 15866 1843
spec 15864 13574 15867
spec 15854 15805 15868
= 7 512
imp 15870 89
all 15871
imp 15872 89
= 15775 15844
imp 15874 89
all 15875
imp 15876 89
imp 13878 15877
spec 15878 1 1843
spec 224 142 10844
spec 415 1 1843
spec 414 142 15881
mp 15759 15882 1843
mp 4226 15880 15883
mp 15837 15884 1843
mp 15873 15879 15885
mp 13885 15869 15886
mp 15842 1843 15887
intro 15888
* 12527 127
s 15890
* 15844 15891
= 15775 15892
imp 15893 89
all 15894
imp 15895 89
subst 967 1 142 1843 2242
* 917 834
s 15898
* 15899 1
= 15900 5
imp 15901 89
all 15902
imp 15903 89
* 15805 13574
= 1 15838
* 13851 1
* 1 13851
= 15907 15908
spec 66 13574 1843
spec 15909 15805 15910
refl 15806
law 15912
subst 15906 15806 15905 15911 15913
* 11512 1
= 15915 15761
imp 15916 89
all 15917
imp 15918 89
= 15900 15891
imp 15920 89
all 15921
imp 15922 89
* 15891 5
= 15900 15924
imp 15925 89
all 15926
imp 15927 89
imp 15923 15928
* 1598 867
s 15930
* 15931 1
= 15932 17
imp 15933 89
all 15934
imp 15935 89
= 15932 69
imp 15937 89
all 15938
imp 15939 89
imp 15936 15940
all 15941
spec 412 11483 1843
spec 15942 15805 15943
spec 15929 13574 15944
* 11483 17
= 15946 15805
spec 15917 17 1843
mp 15947 15948 1843
intro 15949
mp 15919 15945 15950
subst 15904 15905 15806 15914 15951
subst 15896 142 1 15897 15952
mp 15842 1843 15953
intro 15954
mp 15837 15889 15955
intro 15956
dne 15957
subst 15804 15806 15810 15836 15958
intro 15959
gen 15960
mp 15796 15799 15961
intro 15962
mp 15786 1843 15963
intro 15964
gen 15965
mp 15688 1843 15966
intro 15967
dne 15968
mp 15770 1843 15969
intro 15970
gen 15971
mp 15691 15755 15972
intro 15973
dne 15974
mp 15684 1843 15975
intro 15976
gen 15977
mp 15628 15669 15978
intro 15979
dne 15980
intro 15981
intro 15982
gen 15983
mp 15642 15665 15984
mp 15631 15634 15985
intro 15986
intro 15987
gen 15988
gen 15989
mp 587 15624 15990
intro 15991
* 17 10091
+ 15993 5
* 127 15994
s 15995
= 15996 1
* 5 1140
* 1 15998
+ 7391 9441
+ 15999 16000
+ 51 16001
s 496
* 16003 10091
= 1 16004
= 16004 1
+ 51 9441
+ 51 7391
* 16007 16008
+ 51 14720
* 16010 10125
= 16011 1
+ 15999 9441
+ 16008 16013
* 5 14722
+ 16015 14720
+ 10125 16016
= 16017 1
+ 7391 16013
+ 51 16019
+ 7418 16016
+ 51 16021
= 16022 231
+ 16015 1
+ 7418 16024
+ 16015 7420
= 16025 16026
+ 10129 8
+ 5 10130
= 16028 16029
all 16030
spec 34 7391 1843
spec 16031 15999 16032
spec 16027 9441 16033
refl 16020
law 16035
subst 16023 16019 16001 16034 16036
+ 10125 1
+ 51 7420
= 16038 16039
spec 9033 7391 9034
spec 16040 16013 16041
subst 16018 16020 16002 16037 16042
* 51 16008
* 9441 16008
+ 16044 16045
* 51 10125
* 14720 10125
+ 16047 16048
= 16049 1
+ 16008 16045
+ 10125 16048
= 16052 16038
= 16048 1
+ 9441 15999
+ 14720 1
+ 1 14720
= 16056 16057
spec 15 9441 1843
spec 16058 15999 16059
* 9441 7391
+ 15025 16061
* 14720 51
* 14720 7418
+ 16063 16064
= 16065 1
+ 9441 16061
+ 14720 16064
= 16068 16056
= 16064 1
* 1 1140
* 5 16071
* 5 9487
* 17 16073
= 16074 1
* 64 1140
spec 15034 1140 15035
* 59 1140
* 69 9487
* 1 9487
= 16079 16080
refl 16078
law 16082
subst 16081 59 64 9446 16083
= 1 16079
* 163 1
* 127 59
= 16086 16087
all 16088
spec 86 5 1843
spec 16089 1 16090
spec 84 1140 16091
subst 16085 16078 16072 16092 16083
subst 16075 16078 16076 16084 16093
subst 16075 16076 15999 16077 16094
* 17 7391
* 5 16096
* 127 7418
* 17 16098
= 16099 70
= 16098 1
* 7391 17
* 7418 1
* 5 401
= 16103 16104
spec 85 17 14599
spec 16105 17 16106
* 70 17
* 163 127
= 16109 7431
refl 16108
law 16111
subst 16110 70 7391 7434 16112
= 1 16109
spec 14964 1 14965
spec 16088 17 16115
subst 16114 16108 16096 16116 16112
subst 16101 16108 16102 16113 16117
subst 16101 16102 16071 16107 16118
refl 16097
law 16120
subst 16100 16096 16071 16119 16121
* 17 401
= 15052 16123
spec 16089 17 16090
spec 16124 7391 16125
subst 16070 16097 16072 16122 16126
subst 16070 16072 15999 16095 16127
refl 16067
law 16129
subst 16069 16061 15999 16128 16130
+ 1 16064
= 16065 16132
spec 53 9441 1843
refl 16062
law 16135
subst 16133 15025 9441 16134 16136
subst 16066 16067 16055 16131 16137
* 14720 231
+ 16063 15052
= 16139 16140
* 14742 8
* 14742 5
+ 16143 14960
= 16142 16144
all 16145
spec 74 9441 1843
spec 16146 51 16147
spec 16141 7391 16148
subst 16054 16062 16055 16138 16149
subst 16054 16055 16013 16060 16150
refl 16051
law 16152
subst 16053 16045 16013 16151 16153
+ 1 16048
= 16049 16155
= 16047 1
* 51 7391
+ 1035 16158
* 51 7418
+ 1035 16160
= 16161 1
+ 51 16158
+ 51 16160
= 16164 231
spec 56 7391 1843
refl 16163
law 16167
subst 16165 16158 7391 16166 16168
+ 1 16160
= 16161 16170
refl 16159
law 16172
subst 16171 1035 51 9047 16173
subst 16162 16163 16008 16169 16174
spec 9059 7391 9065
subst 16157 16159 16008 16175 16176
refl 16046
law 16178
subst 16156 16044 16008 16177 16179
subst 16050 16051 16014 16154 16180
* 16010 1
+ 55 15052
= 16182 16183
spec 7467 9441 7468
spec 16184 16008 16185
subst 16012 16046 16014 16181 16186
subst 16012 16014 16002 16043 16187
* 16007 550
* 16010 10091
= 16190 16182
= 10091 1
+ 7391 51
+ 1 7418
= 7420 16194
spec 15 7391 1843
spec 16195 51 16196
s 7391
= 1 10128
= 10128 1
+ 7391 0
s 16201
= 10149 208
add0 7391
law 16204
refl 16202
law 16206
subst 16203 16201 7391 16205 16207
addS 7391 0
law 16209
subst 16200 16202 16198 16208 16210
refl 16193
law 16212
subst 16199 16193 16198 16211 16213
= 10091 208
refl 550
law 16216
subst 16215 70 7391 7434 16217
subst 16192 16198 16193 16214 16218
subst 16192 16193 16008 16197 16219
refl 16189
law 16221
subst 16191 550 16008 16220 16222
* 1 10091
= 16004 16224
= 16003 1
+ 9441 51
spec 16058 51 16059
s 9441
+ 14720 51
= 1 16230
= 16230 1
+ 9441 0
s 16233
+ 14720 0
s 16235
= 16236 208
add0 9441
law 16238
refl 16234
law 16240
subst 16237 16233 9441 16239 16241
addS 9441 0
law 16243
subst 16232 16234 16229 16242 16244
refl 16227
law 16246
subst 16231 16227 16229 16245 16247
= 16003 208
spec 7432 5 7433
refl 555
law 16251
subst 16249 69 9441 16250 16252
subst 16226 16229 16227 16248 16253
subst 16226 16227 16007 16228 16254
refl 556
law 16256
subst 16225 555 16007 16255 16257
subst 16006 16189 16009 16223 16258
subst 16006 16009 16002 16188 16259
subst 16005 556 16002 16260 16257
+ 16001 51
+ 7418 14720
+ 16015 16263
+ 16264 51
= 16265 1
+ 51 16000
+ 15999 16267
+ 16015 231
+ 51 16024
= 16269 16270
* 17 14744
+ 16272 8
+ 16272 1
+ 5 16274
= 16273 16275
all 16276
spec 34 15999 1843
spec 16277 51 16278
spec 16271 16000 16279
+ 16000 51
+ 15999 16281
+ 16263 51
+ 16015 16283
= 16284 16024
= 16283 1
+ 7391 16007
+ 7418 231
= 16288 16039
spec 16031 51 16032
spec 16289 9441 16290
+ 7391 16227
+ 7418 16230
= 16293 7420
refl 16292
law 16295
subst 16294 16227 16007 16228 16296
+ 16263 1
+ 7418 16056
= 16298 16299
+ 10129 5
+ 16301 1
= 16302 16028
all 16303
spec 23 7391 1843
spec 16304 9441 16305
spec 16300 51 16306
subst 16286 16292 16287 16297 16307
subst 16286 16287 16267 16291 16308
refl 16282
law 16310
subst 16285 16281 16267 16309 16311
+ 16264 1
+ 16015 16298
= 16313 16314
+ 16272 5
+ 16316 1
= 16317 16273
all 16318
spec 23 15999 1843
spec 16319 16000 16320
spec 16315 51 16321
subst 16266 16282 16268 16312 16322
subst 16266 16268 16002 16280 16323
s 16001
= 1 16265
+ 16001 0
s 16327
+ 16264 0
s 16329
= 16330 208
add0 16001
law 16332
refl 16328
law 16334
subst 16331 16327 16001 16333 16335
addS 16001 0
law 16337
subst 16266 16328 16325 16336 16338
refl 16262
law 16340
subst 16326 16262 16325 16339 16341
= 15996 208
= 15995 1
* 1 9441
+ 16345 5
+ 1 16346
* 17 16347
* 5 14720
+ 16349 17
+ 5 16350
* 127 16351
= 16352 1
* 17 16346
+ 70 16354
* 127 16350
+ 163 16356
= 16357 1
+ 7391 16354
+ 7418 16356
= 16360 7420
= 16356 1
* 17 16345
+ 16363 69
* 127 16349
+ 16365 496
= 16366 1
+ 15999 69
+ 16015 496
= 16369 16024
refl 16368
law 16371
subst 16370 69 9441 16250 16372
+ 1 496
= 16366 16374
= 16365 1
* 17 9441
* 1 16377
* 5 15398
= 16379 59
= 15398 1
* 9441 17
spec 16124 17 16125
* 69 17
= 15404 7431
refl 16384
law 16386
subst 16385 69 9441 16250 16387
= 1 15404
* 496 1
* 127 70
= 16390 16391
spec 14964 5 14965
spec 16392 17 16393
subst 16389 16384 16377 16394 16387
subst 16381 16384 16382 16388 16395
subst 16381 16382 15998 16383 16396
refl 16378
law 16398
subst 16380 16377 15998 16397 16399
* 7391 9441
spec 16105 9441 16106
* 70 9441
* 163 14720
= 16404 14721
refl 16403
law 16406
subst 16405 70 7391 7434 16407
= 1 16404
spec 16088 9441 16115
subst 16409 16403 16363 16410 16407
subst 16376 16403 16401 16408 16411
subst 16376 16401 16378 16402 16412
subst 16376 16378 15999 16400 16413
refl 16364
law 16415
subst 16375 16363 15999 16414 16416
subst 16367 16368 16013 16373 16417
+ 16349 1
* 127 16419
+ 16365 401
= 16420 16421
spec 14933 16345 14934
spec 16422 5 16423
subst 16362 16364 16013 16418 16424
refl 16359
law 16426
subst 16361 16354 16013 16425 16427
+ 1 16356
= 16357 16429
refl 16355
law 16431
subst 16430 70 7391 7434 16432
subst 16358 16359 16019 16428 16433
spec 14933 1 14934
spec 14147 16346 16435
subst 16353 16355 16019 16434 16436
subst 16353 16019 16001 16034 16437
= 15995 401
= 15994 1
+ 16346 1
+ 16350 5
= 16442 1
+ 16345 13
+ 16349 8
+ 5 16419
= 16445 16446
* 17 14742
+ 16448 8
+ 16448 1
+ 5 16450
= 16449 16451
all 16452
spec 34 16345 1843
spec 16453 1 16454
spec 16447 5 16455
+ 16345 8
+ 16349 18
= 16458 16419
refl 16457
law 16460
subst 16459 8 13 14324 16461
+ 16350 1
+ 16349 25
= 16463 16464
+ 16448 5
+ 16466 1
= 16467 16449
all 16468
spec 23 16345 1843
spec 16469 5 16470
spec 16465 1 16471
subst 16443 16457 16444 16462 16472
subst 16443 16444 16347 16456 16473
= 15994 13
= 15993 1
* 5 16008
* 17 10125
= 16478 1
+ 5 16345
spec 7361 16345 7362
* 5 7391
+ 7536 16482
* 17 7418
+ 14134 16484
= 16485 1
+ 5 16482
+ 17 16484
= 16488 25
= 16484 1
* 64 17
spec 15034 17 15035
* 59 17
* 69 127
= 16494 7431
refl 16493
law 16496
subst 16495 59 64 9446 16497
= 1 16494
spec 84 17 16091
subst 16499 16493 16482 16500 16497
subst 16490 16493 16491 16498 16501
subst 16490 16491 16345 16492 16502
refl 16487
law 16504
subst 16489 16482 16345 16503 16505
+ 1 16484
= 16485 16507
refl 16483
law 16509
subst 16508 7536 5 9473 16510
subst 16486 16487 16480 16506 16511
spec 14163 7391 14164
subst 16479 16483 16480 16512 16513
subst 16479 16480 16346 16481 16514
= 15993 70
refl 551
law 16517
subst 16516 550 16008 16220 16518
subst 16476 16477 16346 16515 16519
refl 552
law 16521
subst 16475 551 16346 16520 16522
subst 16440 16441 16347 16474 16523
refl 553
law 16525
subst 16439 552 16347 16524 16526
subst 16344 16348 16001 16438 16527
refl 554
law 16529
subst 16343 553 16001 16528 16530
subst 15997 16325 16262 16342 16531
subst 15997 16262 16002 16324 16532
subst 15997 16002 556 16261 16533
gen 16534
gen 16535
gen 16536
mp 560 15992 16537
intro 16538
* 5763 5
* 11483 1
s 16541
= 16540 16542
imp 16543 89
all 16544
imp 16545 89
imp 16546 89
all 16547
imp 16548 89
= 58 512
imp 16550 89
all 16551
spec 12237 208 1843
spec 383 1 1843
mp 383 16553 16554
imp 779 201
imp 12106 16556
spec 8773 17 8774
spec 16557 127 16558
+ 208 5
= 16560 17
spec 565 5 1843
+ 6 17
= 16563 1
+ 51 13
+ 183 5
= 1 16566
= 16566 1
+ 1776 5
= 16569 1
+ 51 18
= 16571 231
refl 9031
law 16573
subst 16572 8 13 14324 16574
+ 1776 1
= 16576 7298
spec 9033 5 9034
spec 16577 1 16578
subst 16570 9031 16565 16575 16579
= 16566 13
refl 7
law 16582
subst 16581 6 1895 7379 16583
subst 16568 9030 16565 16580 16584
subst 16567 7 16565 16585 16583
+ 231 5
spec 9032 5 10582
= 16563 42
refl 16560
law 16590
subst 16589 208 231 9989 16591
subst 16564 16587 16565 16588 16592
subst 16564 16565 7 16586 16593
subst 16564 7 17 1843 16594
mp 16561 16562 16595
intro 16596
mp 567 16559 16597
mp 2506 16598 1843
mp 8934 16555 16599
* 12378 5
s 15915
= 16601 16602
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
all 16607
imp 16608 89
* 5763 1
* 5762 5762
* 5762 16611
s 16612
= 16610 16613
imp 16614 89
all 16615
= 231 5762
imp 16617 89
all 16618
imp 16619 89
spec 494 528 1843
spec 8426 512 8427
mp 8416 16622 8429
mp 2000 16623 1843
mp 16620 16621 16624
* 707 834
s 16626
* 16627 5
s 15900
= 16628 16629
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
all 16634
imp 16635 89
* 705 12377
* 9833 16637
+ 16638 5
* 12378 16639
= 16640 16602
imp 16641 89
all 16642
imp 16643 89
* 446 5762
* 1648 16645
+ 16646 1
spec 16634 16647 1843
* 5763 16647
* 11483 16646
s 16650
= 16649 16651
spec 16642 16646 1843
= 16640 1
* 5763 16646
+ 16655 16610
* 12378 16638
+ 16657 16601
= 16658 1
+ 16655 16613
* 12377 12377
* 12377 16661
s 16662
+ 16657 16663
= 16664 1
* 657 16646
s 16666
+ 16655 16667
* 11421 16638
s 16669
+ 16657 16670
= 16671 1
+ 5763 657
* 16673 16646
s 16674
+ 12378 11421
* 16676 16638
s 16677
* 1 16638
s 16679
= 16678 16680
= 1 11512
= 11512 1
+ 446 183
* 16684 656
s 16685
+ 705 446
* 16687 663
s 16688
= 16689 1
+ 5762 657
s 16691
= 1 16676
+ 12378 1
+ 12377 1
s 16695
= 16694 16696
spec 11 5762 1843
spec 16697 657 16698
refl 16673
law 16700
subst 16693 16673 16692 16699 16701
= 16689 208
* 16687 1
+ 715 451
= 16704 16705
+ 707 5
* 16707 1
+ 7745 59
= 16708 16709
all 16710
spec 80 446 1843
spec 16711 183 16712
spec 16706 656 16713
refl 16686
law 16715
subst 16703 16685 16691 16714 16716
subst 16690 16692 16673 16702 16717
* 1 663
s 16719
= 11512 16720
+ 446 17
s 16722
= 1 16687
addS 446 17
law 16725
refl 16684
law 16727
subst 16724 16684 16723 16726 16728
= 707 208
+ 705 127
= 1 16731
refl 16722
law 16733
subst 16732 16722 142 1843 16734
refl 705
law 16736
subst 16730 142 16722 16735 16737
subst 14295 16723 16684 16729 16738
refl 11483
law 16740
subst 16721 705 16684 16739 16741
subst 16683 16686 16673 16718 16742
subst 16682 11483 16673 16743 16741
refl 16675
law 16745
subst 16681 16673 11483 16744 16746
+ 16655 16666
s 16748
+ 16657 16669
s 16750
= 16751 208
= 1 16677
* 16676 1
* 12378 1
* 11421 1
+ 16755 16756
= 16754 16757
+ 16627 5
* 16759 1
* 16627 1
+ 16761 59
= 16760 16762
all 16763
spec 80 5763 1843
spec 16764 657 16765
spec 16758 16646 16766
refl 16674
law 16768
subst 16753 16674 16748 16767 16769
refl 16749
law 16771
subst 16752 16748 16674 16770 16772
addS 16655 16666
law 16774
subst 16672 16749 16675 16773 16775
subst 16672 16675 16651 16747 16776
+ 16657 208
= 16664 16778
= 1 16669
= 16669 1
* 183 1648
* 656 16645
* 16782 16783
* 663 16637
* 1 16785
= 16786 16662
* 446 9833
= 1 16788
= 16788 1
* 446 349
* 705 9824
= 16792 715
refl 16791
law 16794
subst 16793 349 656 1843 16795
+ 16349 7418
+ 9441 16797
+ 5 16798
= 1 16792
= 16792 1
+ 5 9441
* 1910 16802
* 3701 14724
= 16804 1
+ 16802 16797
+ 14724 1
+ 17 16056
= 16807 16808
spec 7317 9441 7318
spec 16809 16797 16810
* 51 16802
* 127 16802
+ 16812 16813
* 51 14724
* 142 14724
+ 16815 16816
= 16817 1
+ 16802 16813
+ 14724 16816
= 16820 16807
= 16816 1
+ 7418 16349
spec 10132 16349 10133
* 127 9441
+ 163 16825
* 142 14720
+ 161 16827
= 16828 1
+ 7418 16825
+ 10129 16827
= 16831 10130
= 16827 1
* 5 496
* 17 9524
= 16835 70
refl 16834
law 16837
subst 16836 496 14720 15104 16838
* 7418 17
* 10129 1
* 17 6729
= 16841 16842
spec 16089 127 16090
spec 16843 17 16844
* 163 17
* 161 127
= 16847 7431
refl 16846
law 16849
subst 16848 163 7418 10138 16850
= 1 16847
* 161 1
* 142 70
= 16853 16854
spec 15414 5 15415
spec 16855 17 16856
subst 16852 16846 16825 16857 16850
subst 16833 16846 16840 16851 16858
subst 16833 16840 16834 16845 16859
subst 16833 16834 16349 16839 16860
refl 16830
law 16862
subst 16832 16825 16349 16861 16863
+ 1 16827
= 16828 16865
refl 16826
law 16867
subst 16866 163 7418 10138 16868
subst 16829 16830 16823 16864 16869
* 142 25
+ 161 6729
= 16871 16872
* 512 8
+ 7414 6738
= 16874 16875
all 16876
spec 74 127 1843
spec 16877 5 16878
spec 16873 9441 16879
subst 16822 16826 16823 16870 16880
subst 16822 16823 16797 16824 16881
refl 16819
law 16883
subst 16821 16813 16797 16882 16884
+ 1 16816
= 16817 16886
= 16815 1
* 51 9441
+ 232 16889
+ 4793 15484
= 16891 1
+ 5 16889
+ 17 15484
= 16894 25
spec 56 9441 1843
refl 16893
law 16897
subst 16895 16889 9441 16896 16898
+ 1 15484
= 16891 16900
refl 16890
law 16902
subst 16901 232 5 10289 16903
subst 16892 16893 16802 16899 16904
spec 15504 9441 15505
subst 16888 16890 16802 16905 16906
refl 16814
law 16908
subst 16887 16812 16802 16907 16909
subst 16818 16819 16806 16885 16910
spec 10296 16802 10297
subst 16805 16814 16806 16911 16912
subst 16805 16806 16799 16811 16913
* 1910 349
* 3701 9824
= 16916 10294
= 9824 1
* 1776 5
* 1910 17
= 16920 1
+ 232 69
+ 4793 496
= 16923 1
+ 5 69
+ 17 496
= 16926 25
refl 16925
law 16928
subst 16927 69 9441 16250 16929
= 16923 16374
refl 16922
law 16932
subst 16931 232 5 10289 16933
subst 16924 16925 16802 16930 16934
= 15578 15581
spec 7467 17 7468
spec 16936 5 16937
subst 16921 16922 16802 16935 16938
= 9824 7391
refl 349
law 16941
subst 16940 183 1776 2231 16942
subst 16918 16919 16802 16939 16943
refl 16915
law 16945
subst 16917 349 16802 16944 16946
* 1 9824
= 16792 16948
subst 16949 446 1910 3804 16795
subst 16801 16915 16803 16947 16950
subst 16801 16803 16799 16914 16951
subst 16800 16791 16799 16952 16795
* 1776 10272
+ 17 10129
* 1910 16955
= 16956 1
+ 9441 16349
+ 10272 16958
+ 14720 16448
+ 16955 16960
= 16961 1
+ 7418 16958
+ 5 16963
+ 10129 16960
+ 17 16965
= 16966 25
= 16965 1
+ 9441 16823
+ 10129 16448
+ 14720 16970
= 16971 16056
refl 16969
law 16973
subst 16972 16823 16797 16824 16974
+ 10129 16056
+ 14720 10130
= 16976 16977
+ 14847 8
+ 14847 1
+ 5 16980
= 16979 16981
all 16982
spec 34 7418 1843
spec 16983 9441 16984
spec 16978 16349 16985
subst 16968 16969 16798 16975 16986
refl 16964
law 16988
subst 16967 16963 16798 16987 16989
+ 16955 1
+ 17 10130
= 16991 16992
spec 7317 7418 7318
spec 16993 16958 16994
subst 16962 16964 16799 16990 16995
* 51 10272
* 17 10272
+ 16997 16998
* 51 16955
* 127 16955
+ 17000 17001
= 17002 1
+ 10272 16998
+ 16955 17001
= 17005 16991
= 17001 1
+ 69 16484
* 127 10129
+ 496 17009
= 17010 1
+ 9441 16484
+ 14720 17009
= 17013 16056
= 17009 1
* 9441 127
spec 16124 127 16125
* 496 142
= 17018 7392
refl 16494
law 17020
subst 17019 69 9441 16250 17021
= 1 17018
spec 16392 127 16393
subst 17023 16494 16484 17024 17021
subst 17015 16494 17016 17022 17025
subst 17015 17016 16349 17017 17026
refl 17012
law 17028
subst 17014 16484 16349 17027 17029
+ 1 17009
= 17010 17031
refl 17008
law 17033
subst 17032 69 9441 16250 17034
subst 17011 17012 16958 17030 17035
* 127 25
+ 496 401
= 17037 17038
spec 14933 5 14934
spec 17039 7418 17040
subst 17007 17008 16958 17036 17041
refl 17004
law 17043
subst 17006 16998 16958 17042 17044
+ 1 17001
= 17002 17046
= 17000 1
+ 232 16160
* 51 10129
+ 4793 17050
= 17051 1
+ 5 16160
+ 17 17050
= 17054 25
spec 56 7418 1843
refl 17053
law 17057
subst 17055 16160 7418 17056 17058
+ 1 17050
= 17051 17060
refl 17049
law 17062
subst 17061 232 5 10289 17063
subst 17052 17053 10272 17059 17064
spec 15504 7418 15505
subst 17048 17049 10272 17065 17066
refl 16999
law 17068
subst 17047 16997 10272 17067 17069
subst 17003 17004 16959 17045 17070
spec 16936 10272 16937
subst 16957 16999 16959 17071 17072
subst 16957 16959 16799 16996 17073
* 1776 1648
* 1910 9833
= 17076 15578
refl 17075
law 17078
subst 17077 1648 10272 10304 17079
* 1 9833
= 16788 17081
refl 16782
law 17083
subst 17082 183 1776 2231 17084
subst 16790 17075 16954 17080 17085
subst 16790 16954 16799 17074 17086
subst 16790 16799 16791 16953 17087
subst 16790 16791 5762 16796 17088
subst 16789 16782 5762 17089 17084
* 12377 1
= 17091 16662
= 1 16785
= 16785 1
* 656 446
* 17095 5762
* 663 705
* 17097 12377
* 1 12377
= 17098 17099
= 8255 16719
spec 66 656 1843
spec 17101 446 17102
refl 17096
law 17104
subst 17100 17095 5762 17103 17105
= 1 17098
* 17097 1
* 663 715
= 17108 17109
* 834 5
* 17111 1
* 834 59
= 17112 17113
all 17114
spec 86 656 1843
spec 17115 446 17116
spec 17110 5762 17117
subst 17107 17096 16783 17118 17105
subst 17094 17096 16611 17106 17119
refl 16783
law 17121
subst 17093 16783 16611 17120 17122
refl 16612
law 17124
subst 17092 16611 16783 17123 17125
subst 16787 5762 16782 17090 17126
* 9833 1
* 11421 17128
* 16788 8255
= 17129 17130
* 11467 59
* 834 1
* 712 17133
= 17132 17134
all 17135
* 4690 59
* 1264 70
= 17137 17138
all 17139
all 17140
spec 502 183 1843
spec 17141 656 17142
spec 17136 1648 17143
spec 17131 16645 17144
subst 16781 16784 16612 17127 17145
refl 16666
law 17147
subst 16780 16666 16612 17146 17148
refl 16660
law 17150
subst 16779 16612 16666 17149 17151
subst 16665 16668 16651 16777 17152
+ 16657 1
= 16658 17154
refl 16656
law 17156
subst 17155 16610 16613 1843 17157
subst 16659 16660 16651 17153 17158
+ 16638 1
* 12378 17160
+ 16657 16755
= 17161 17162
* 16627 8
+ 16628 16761
= 17164 17165
all 17166
spec 74 5763 1843
spec 17167 16646 17168
spec 17163 1 17169
subst 16654 16656 16651 17159 17170
mp 16652 16653 17171
intro 17172
mp 16644 16648 17173
intro 17174
mp 16636 1843 17175
intro 17176
gen 17177
mp 16616 16625 17178
intro 17179
dne 17180
mp 16609 1843 17181
intro 17182
gen 17183
mp 16552 16600 17184
intro 17185
dne 17186
mp 16549 1843 17187
intro 17188
gen 17189
mp 526 1843 17190
intro 17191
dne 17192
intro 17193
intro 17194
intro 17195
intro 17196
gen 17197
gen 17198
gen 17199
gen 17200
mp 549 16539 17201
intro 17202
* 9524 69
= 17204 1
* 127 83
* 127 69
* 142 17207
= 17208 1
* 127 15033
* 161 163
= 1 17211
spec 16855 70 16856
refl 498
law 17214
subst 17212 498 17210 17213 17215
= 17208 6729
= 17207 1
* 17 163
= 1 17219
= 17219 1
= 17219 70
refl 15033
law 17223
subst 17222 70 7391 7434 17224
subst 17221 16482 16345 16503 17225
subst 17220 15033 16345 17226 17224
* 17 64
= 16825 1
* 1 69
= 16834 59
refl 17230
law 17232
subst 17231 69 9441 16250 17233
* 7391 5
spec 16105 5 16106
* 70 5
= 16846 7391
refl 17237
law 17239
subst 17238 70 7391 7434 17240
= 1 16846
spec 16088 5 16115
subst 17242 17237 17228 17243 17240
subst 17229 17237 17235 17241 17244
subst 17229 17235 17230 17236 17245
subst 17229 17230 16345 17234 17246
= 17207 401
refl 83
law 17249
subst 17248 59 64 9446 17250
subst 17218 17228 16345 17247 17251
subst 17218 16345 15033 17227 17252
refl 17206
law 17254
subst 17217 83 15033 17253 17255
subst 17209 17210 498 17216 17256
spec 15413 59 15416
subst 17205 17206 498 17257 17258
gen 17259
gen 17260
gen 17261
gen 17262
mp 503 17203 17263
intro 17264
spec 485 1 1843
mp 392 17266 1843
* 17 1140
s 17268
= 1291 17269
imp 17270 89
all 17271
imp 17272 89
s 59
* 6 17274
= 17275 489
spec 17271 17274 1843
s 64
* 208 17278
* 1 9270
s 17280
= 17279 17281
subst 278 5 208 1843 4209
* 6 5
s 17284
* 285 17285
= 17286 1
+ 9270 17280
+ 9270 17288
+ 9270 17289
+ 1 17290
+ 1 17291
+ 1 17292
+ 51 17293
+ 51 17294
* 208 9780
s 17296
* 6 1049
s 17298
= 1 17299
= 17299 1
+ 17294 51
+ 487 488
+ 487 17303
+ 487 17304
+ 5 17305
+ 5 17306
+ 5 17307
+ 51 17308
+ 17309 51
= 17310 1
+ 17293 51
+ 51 17312
+ 17308 51
+ 51 17314
= 17315 231
= 17314 1
+ 51 17292
+ 1 17318
spec 15534 17292 15536
+ 17292 51
+ 1 17321
+ 17307 51
+ 5 17323
= 17324 8
= 17323 1
+ 51 17291
+ 1 17327
spec 15534 17291 15536
+ 17291 51
+ 1 17330
+ 17306 51
+ 5 17332
= 17333 8
= 17332 1
+ 51 17290
+ 1 17336
spec 15534 17290 15536
+ 17290 51
+ 1 17339
+ 17305 51
+ 5 17341
= 17342 8
= 17341 1
+ 51 17289
+ 9270 17345
+ 487 231
= 17347 10684
spec 10675 51 10676
spec 17348 17289 17349
+ 17289 51
+ 9270 17351
+ 17304 51
+ 487 17353
= 17354 1055
= 17353 1
+ 51 17288
+ 9270 17357
spec 17348 17288 17349
+ 17288 51
+ 9270 17360
+ 17303 51
+ 487 17362
= 17363 1055
= 17362 1
+ 51 17280
+ 9270 17366
spec 17348 17280 17349
+ 17280 51
+ 9270 17369
+ 488 51
+ 487 17371
= 17372 1055
+ 488 1
+ 1 488
= 17374 17375
spec 15 17280 1843
spec 17376 51 17377
refl 17370
law 17379
subst 17373 17369 17366 17378 17380
+ 17303 1
+ 487 17374
= 17382 17383
+ 1140 5
+ 17385 1
= 17386 10672
all 17387
spec 23 9270 1843
spec 17388 17280 17389
spec 17384 51 17390
subst 17365 17370 17367 17381 17391
subst 17365 17367 17357 17368 17392
refl 17361
law 17394
subst 17364 17360 17357 17393 17395
+ 17304 1
+ 487 17382
= 17397 17398
spec 17388 17288 17389
spec 17399 51 17400
subst 17356 17361 17358 17396 17401
subst 17356 17358 17345 17359 17402
refl 17352
law 17404
subst 17355 17351 17345 17403 17405
+ 17305 1
+ 487 17397
= 17407 17408
spec 17388 17289 17389
spec 17409 51 17410
subst 17344 17352 17346 17406 17411
subst 17344 17346 17336 17350 17412
refl 17340
law 17414
subst 17343 17339 17336 17413 17415
+ 17306 1
+ 5 17407
= 17417 17418
spec 22 17290 14081
spec 17419 51 17420
subst 17335 17340 17337 17416 17421
subst 17335 17337 17327 17338 17422
refl 17331
law 17424
subst 17334 17330 17327 17423 17425
+ 17307 1
+ 5 17417
= 17427 17428
spec 22 17291 14081
spec 17429 51 17430
subst 17326 17331 17328 17426 17431
subst 17326 17328 17318 17329 17432
refl 17322
law 17434
subst 17325 17321 17318 17433 17435
+ 17308 1
+ 5 17427
= 17437 17438
spec 22 17292 14081
spec 17439 51 17440
subst 17317 17322 17319 17436 17441
subst 17317 17319 17294 17320 17442
refl 17313
law 17444
subst 17316 17312 17294 17443 17445
+ 17309 1
+ 51 17437
= 17447 17448
spec 9033 17293 9034
spec 17449 51 17450
subst 17311 17313 17295 17446 17451
s 17294
= 1 17310
+ 17294 0
s 17455
+ 17309 0
s 17457
= 17458 208
add0 17294
law 17460
refl 17456
law 17462
subst 17459 17455 17294 17461 17463
addS 17294 0
law 17465
subst 17311 17456 17453 17464 17466
refl 17302
law 17468
subst 17454 17302 17453 17467 17469
= 17299 208
= 17298 1
* 231 10576
+ 5 487
+ 5 17474
+ 51 17475
* 1895 17476
= 17477 1
+ 1 17289
+ 10576 17479
+ 5 17304
+ 17476 17481
= 17482 1
+ 10575 17479
+ 51 17484
+ 17475 17481
+ 51 17486
= 17487 231
= 17486 1
+ 10574 17479
+ 1 17490
+ 17474 17481
+ 5 17492
= 17493 8
= 17492 1
+ 9270 17479
+ 1 17496
+ 487 17481
+ 5 17498
= 17499 8
spec 10671 17289 10677
refl 17497
law 17502
subst 17500 17496 17291 17501 17503
+ 17474 1
= 17505 10670
spec 22 9270 14081
spec 17506 17479 17507
subst 17495 17497 17292 17504 17508
refl 17491
law 17510
subst 17494 17490 17292 17509 17511
+ 17475 1
+ 5 17505
= 17513 17514
spec 22 10574 14081
spec 17515 17479 17516
subst 17489 17491 17293 17512 17517
refl 17485
law 17519
subst 17488 17484 17293 17518 17520
+ 17476 1
+ 51 17513
= 17522 17523
spec 9033 10575 9034
spec 17524 17479 17525
subst 17483 17485 17294 17521 17526
* 51 10576
* 1 10576
+ 17528 17529
* 51 17476
* 5 17476
+ 17531 17532
= 17533 1
+ 10576 17529
+ 17476 17532
= 17536 17522
= 17532 1
* 1 10575
+ 52 17539
* 5 17475
+ 7536 17541
= 17542 1
+ 1 17539
+ 5 17541
= 17545 8
= 17541 1
* 1 10574
+ 9270 17548
* 5 17474
+ 487 17550
= 17551 1055
* 5 8
+ 487 59
= 17553 17554
spec 73 1 7546
spec 17555 9270 17556
refl 17549
law 17558
subst 17552 17548 17288 17557 17559
spec 17555 10574 17556
subst 17547 17549 17289 17560 17561
refl 17544
law 17563
subst 17546 17539 17289 17562 17564
+ 1 17541
= 17542 17566
refl 17540
law 17568
subst 17567 52 1 7554 17569
subst 17543 17544 17479 17565 17570
spec 7561 10575 7562
subst 17538 17540 17479 17571 17572
refl 17535
law 17574
subst 17537 17529 17479 17573 17575
+ 1 17532
= 17533 17577
= 17531 1
* 51 10575
+ 1035 17580
* 51 17475
+ 1035 17582
= 17583 1
+ 51 17580
+ 51 17582
= 17586 231
= 17582 1
* 51 10574
+ 55 17589
* 51 17474
+ 232 17591
= 17592 1
+ 1 17589
+ 5 17591
= 17595 8
= 17591 1
* 51 9270
+ 55 17598
* 51 487
+ 232 17600
= 17601 1
+ 1 17598
+ 5 17600
= 17604 8
spec 56 9270 1843
refl 17603
law 17607
subst 17605 17598 9270 17606 17608
+ 1 17600
= 17601 17610
refl 17599
law 17612
subst 17611 55 1 7456 17613
subst 17602 17603 10574 17609 17614
spec 9063 1 9064
spec 9062 9270 17616
subst 17597 17599 10574 17615 17617
refl 17594
law 17619
subst 17596 17589 10574 17618 17620
+ 1 17591
= 17592 17622
refl 17590
law 17624
subst 17623 55 1 7456 17625
subst 17593 17594 10575 17621 17626
spec 9062 10574 17616
subst 17588 17590 10575 17627 17628
refl 17585
law 17630
subst 17587 17580 10575 17629 17631
+ 1 17582
= 17583 17633
refl 17581
law 17635
subst 17634 1035 51 9047 17636
subst 17584 17585 10576 17632 17637
spec 9059 10575 9065
subst 17579 17581 10576 17638 17639
refl 17530
law 17641
subst 17578 17528 10576 17640 17642
subst 17534 17535 17480 17576 17643
spec 7466 10576 10629
subst 17478 17530 17480 17644 17645
subst 17478 17480 17294 17527 17646
* 231 9780
* 1895 1049
= 17649 7464
refl 17648
law 17651
subst 17650 9780 10576 10645 17652
* 1 1049
= 17298 17654
refl 17296
law 17656
subst 17655 208 231 9989 17657
subst 17472 17648 17473 17653 17658
subst 17472 17473 17294 17647 17659
refl 17297
law 17661
subst 17471 17296 17294 17660 17662
subst 17301 17453 17302 17470 17663
subst 17301 17302 17295 17452 17664
subst 17300 17297 17295 17665 17662
+ 51 10574
* 9028 17667
+ 51 1895
+ 51 17474
* 17669 17670
= 17671 1
+ 1 17479
+ 51 17673
+ 17667 17674
+ 5 17481
+ 51 17676
+ 17670 17677
= 17678 1
+ 10574 17674
+ 51 17680
+ 17474 17677
+ 51 17682
= 17683 231
= 17682 1
+ 9270 17674
+ 1 17686
+ 487 17677
+ 5 17688
= 17689 8
= 17688 1
+ 9270 17673
+ 51 17692
+ 487 17676
+ 51 17694
= 17695 231
= 17694 1
spec 10671 17479 10677
subst 17697 17497 17292 17504 17698
refl 17693
law 17700
subst 17696 17692 17292 17699 17701
spec 17348 17673 17349
subst 17691 17693 17318 17702 17703
refl 17687
law 17705
subst 17690 17686 17318 17704 17706
spec 17506 17674 17507
subst 17685 17687 17319 17707 17708
subst 17685 17319 17294 17320 17709
refl 17681
law 17711
subst 17684 17680 17294 17710 17712
+ 17670 1
+ 51 17505
= 17714 17715
spec 9033 10574 9034
spec 17716 17674 17717
subst 17679 17681 17295 17713 17718
* 51 17667
* 231 17667
+ 17720 17721
* 51 17670
* 1895 17670
+ 17723 17724
= 17725 1
+ 17667 17721
+ 17670 17724
= 17728 17714
= 17724 1
+ 1 17288
+ 17667 17731
+ 5 17303
+ 17670 17733
= 17734 1
+ 10574 17731
+ 51 17736
+ 17474 17733
+ 51 17738
= 17739 231
= 17738 1
+ 9270 17731
+ 1 17742
+ 487 17733
+ 5 17744
= 17745 8
spec 10671 17288 10677
refl 17743
law 17748
subst 17746 17742 17479 17747 17749
spec 17506 17731 17507
subst 17741 17743 17673 17750 17751
refl 17737
law 17753
subst 17740 17736 17673 17752 17754
spec 17716 17731 17717
subst 17735 17737 17674 17755 17756
* 1 17667
+ 17720 17758
* 5 17670
+ 17723 17760
= 17761 1
+ 17667 17758
+ 17670 17760
= 17764 17714
= 17760 1
+ 52 17548
+ 7536 17550
= 17768 1
+ 1 17548
+ 5 17550
= 17771 8
refl 17770
law 17773
subst 17772 17548 17288 17557 17774
+ 1 17550
= 17768 17776
refl 17767
law 17778
subst 17777 52 1 7554 17779
subst 17769 17770 17731 17775 17780
spec 7561 10574 7562
subst 17766 17767 17731 17781 17782
refl 17763
law 17784
subst 17765 17758 17731 17783 17785
+ 1 17760
= 17761 17787
= 17723 1
+ 1035 17589
+ 1035 17591
= 17791 1
+ 51 17589
+ 51 17591
= 17794 231
refl 17793
law 17796
subst 17795 17589 10574 17618 17797
= 17791 17622
refl 17790
law 17800
subst 17799 1035 51 9047 17801
subst 17792 17793 17667 17798 17802
spec 9059 10574 9065
subst 17789 17790 17667 17803 17804
refl 17759
law 17806
subst 17788 17720 17667 17805 17807
subst 17762 17763 17732 17786 17808
spec 7466 17667 10629
subst 17730 17759 17732 17809 17810
subst 17730 17732 17674 17757 17811
refl 17727
law 17813
subst 17729 17721 17674 17812 17814
+ 1 17724
= 17725 17816
refl 17722
law 17818
subst 17817 17720 17667 17805 17819
subst 17726 17727 17675 17815 17820
* 17669 1
+ 55 7464
= 17822 17823
spec 7467 231 7468
spec 17824 17667 17825
subst 17672 17722 17675 17821 17826
subst 17672 17675 17295 17719 17827
* 208 1
s 17829
* 9028 17830
* 17669 17285
= 17832 17822
= 17285 1
+ 10574 51
+ 17474 51
= 17836 1
+ 1 10647
spec 15534 9270 15536
+ 1 10692
+ 5 10694
= 17841 8
refl 17840
law 17843
subst 17842 10692 10647 10693 17844
spec 17506 51 17507
subst 17837 17840 17838 17845 17846
subst 17837 17838 17667 17839 17847
s 10574
= 1 17836
+ 10574 0
s 17851
+ 17474 0
s 17853
= 17854 208
add0 10574
law 17856
refl 17852
law 17858
subst 17855 17851 10574 17857 17859
addS 10574 0
law 17861
subst 17837 17852 17849 17860 17862
refl 17835
law 17864
subst 17850 17835 17849 17863 17865
= 17285 208
= 17284 1
* 231 1
* 1895 5
= 17870 1
+ 55 9270
+ 232 487
= 17873 10596
refl 17872
law 17875
subst 17874 55 1 7456 17876
spec 7466 1 10629
subst 17871 17872 10574 17877 17878
= 17284 64
refl 17829
law 17881
subst 17880 208 231 9989 17882
subst 17868 17869 10574 17879 17883
refl 17830
law 17885
subst 17867 17829 10574 17884 17886
subst 17834 17849 17835 17866 17887
subst 17834 17835 17667 17848 17888
refl 17831
law 17890
subst 17833 17830 17667 17889 17891
* 1 17285
= 17286 17893
s 208
= 285 1
+ 231 51
+ 1895 51
= 17898 1
+ 51 6589
+ 51 6611
= 17901 231
refl 17900
law 17903
subst 17902 6589 231 9969 17904
spec 9032 51 10582
subst 17899 17900 9028 17905 17906
s 231
= 1 17898
+ 231 0
s 17910
+ 1895 0
s 17912
= 17913 208
add0 231
law 17915
refl 17911
law 17917
subst 17914 17910 231 17916 17918
addS 231 0
law 17920
subst 17899 17911 17908 17919 17921
refl 17897
law 17923
subst 17909 17897 17908 17922 17924
= 285 208
refl 17895
law 17927
subst 17926 208 231 9989 17928
subst 17896 17908 17897 17925 17929
subst 17896 17897 9028 17907 17930
* 17895 17830
refl 17932
law 17933
subst 17894 17895 9028 17931 17934
subst 17287 17831 17668 17892 17935
subst 17287 17668 17295 17828 17936
subst 17287 17295 17297 17666 17937
subst 17282 208 5 17283 17938
mp 17276 17277 17939
intro 17940
mp 17273 1843 17941
intro 17942
gen 17943
mp 211 17267 17944
intro 17945
dne 17946
intro 17947
gen 17948
mp 495 17265 17949
intro 17950
spec 213 1 1843
mp 392 6595 1843
mp 2192 17953 6601
intro 17954
mp 207 17952 17955
intro 17956
gen 17957
mp 486 17951 17958
intro 17959
imp 473 89
all 17961
= 12762 17
imp 17963 89
all 17964
imp 17965 89
imp 17966 89
imp 760 17967
imp 17968 89
imp 17969 89
all 17970
imp 17971 89
* 208 5
spec 463 17973 1843
spec 17972 17 17974
imp 768 89
all 17976
imp 17977 89
spec 17976 1 1843
imp 12769 768
* 529 1
+ 17981 5
= 17982 656
imp 17983 89
all 17984
imp 17985 89
imp 17986 89
imp 5465 17987
imp 17988 89
imp 17989 5474
all 17990
= 466 663
imp 17992 89
all 17993
imp 17994 89
imp 17995 89
imp 256 17996
imp 17997 89
= 663 258
imp 17999 89
all 18000
imp 18001 89
imp 18002 89
imp 256 18003
imp 18004 89
imp 17998 18005
all 18006
all 18007
spec 477 127 1843
spec 18008 17 18009
spec 17991 5 18010
spec 17980 1 18011
mp 473 18012 1843
mp 265 17979 18013
intro 18014
mp 17978 1843 18015
intro 18016
gen 18017
mp 17962 17975 18018
intro 18019
dne 18020
gen 18021
gen 18022
gen 18023
mp 484 17960 18024
intro 18025
mp 472 1843 12908
intro 18027
dne 18028
mp 256 1843 18029
mp 470 1843 1843
intro 18031
intro 18032
mp 472 1843 18033
intro 18034
dne 18035
spec 608 1 1843
= 512 1
= 1 12921
subst 18039 466 142 1843 12931
subst 18038 466 258 12932 18040
mp 259 18037 18041
intro 18042
mp 610 1843 18043
intro 18044
gen 18045
mp 469 18036 18046
intro 18047
dne 18048
mp 262 18030 18049
intro 18050
intro 18051
gen 18052
gen 18053
gen 18054
gen 18055
mp 478 18026 18056
intro 18057
= 452 183
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 450 18063
imp 18064 89
imp 18065 89
all 18066
imp 18067 89
imp 462 18068
all 18069
+ 1291 5
= 18071 0
imp 18072 89
all 18073
imp 18074 89
imp 18075 89
imp 8746 18076
imp 18077 89
imp 18078 89
all 18079
imp 18080 89
ind 462
+ 58 0
= 18083 0
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
imp 383 18088
imp 18089 89
spec 18079 0 1843
mp 383 1843 16554
* 208 0
+ 18093 0
= 18094 0
spec 18085 0 1843
* 6 0
+ 18097 0
= 18098 1
mul0 208
law 18100
add0 18093
law 18102
subst 18099 18093 0 18101 18103
mp 18095 18096 18104
intro 18105
mp 18087 18092 18106
intro 18107
mp 18090 18091 18108
intro 18109
mp 18081 18082 18110
+ 715 5
= 18112 446
imp 18113 89
all 18114
imp 18115 89
imp 18116 89
imp 15673 18117
imp 18118 89
imp 18119 89
all 18120
imp 18121 89
mp 456 1843 1843
intro 18123
intro 18124
mp 458 1843 18125
intro 18126
dne 18127
+ 7745 5
= 18129 705
imp 18130 89
all 18131
imp 18132 89
imp 18133 89
imp 15759 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
= 6 446
imp 18140 89
= 5687 705
imp 18142 89
all 18143
imp 18144 89
+ 715 183
= 18146 446
imp 18147 89
all 18148
imp 18149 89
imp 18150 89
imp 18145 18151
imp 18152 89
spec 18137 6 1843
imp 3967 89
imp 18155 10508
imp 3957 18156
spec 225 6 1843
spec 18157 446 18158
mp 12122 18159 1843
mp 18141 18160 1843
mp 18145 1843 18161
+ 451 6
= 18163 183
spec 18148 1 1843
+ 712 183
= 18166 1
s 452
s 12953
= 18169 208
refl 18168
law 18171
subst 18170 452 17 1843 18172
addS 451 5
law 18174
subst 18167 18168 183 18173 18175
mp 18164 18165 18176
intro 18177
mp 18150 18162 18178
intro 18179
mp 18153 18154 18180
intro 18181
mp 18139 1843 18182
intro 18183
+ 715 0
= 18185 446
imp 18186 89
all 18187
imp 18188 89
imp 18189 89
imp 8420 18190
imp 18191 89
spec 18137 0 1843
spec 383 127 1843
mp 8420 1843 18194
* 446 208
+ 18196 0
= 18197 183
spec 18187 208 1843
+ 13383 0
= 18200 1
+ 451 446
= 13230 1
+ 64 1
+ 64 183
= 18204 18205
= 1 705
subst 3863 6 446 1843 4604
refl 446
law 18209
subst 18207 446 6 18208 18210
+ 58 6
refl 18212
law 18213
subst 18206 6 446 18211 18214
subst 18203 18163 183 18176 18215
mulS 446 1
law 18217
add0 18196
law 18219
subst 18201 18196 18202 18218 18220
subst 18201 18202 183 18216 18221
mp 18198 18199 18222
intro 18223
mp 18189 18195 18224
intro 18225
mp 18192 18193 18226
intro 18227
mp 18139 1843 18228
intro 18229
mp 18141 18184 18230
intro 18231
dne 18232
mp 18139 1843 18233
intro 18234
gen 18235
mp 455 18128 18236
intro 18237
dne 18238
intro 18239
mp 458 1843 13121
intro 18241
dne 18242
mp 450 18240 18243
mp 18122 1843 18244
intro 18245
gen 18246
mp 461 1843 18247
intro 18248
dne 18249
intro 18250
gen 18251
mp 18070 18111 18252
gen 18253
mp 464 18058 18254
intro 18255
imp 2720 431
imp 392 18257
all 18258
imp 18259 435
imp 18260 89
imp 18261 89
imp 392 18262
imp 18263 89
imp 18264 89
all 18265
imp 18266 89
imp 443 18267
all 18268
imp 1321 431
imp 392 18270
all 18271
imp 18272 215
imp 18273 89
imp 18274 89
imp 392 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
ind 443
= 59 183
imp 18282 89
all 18283
imp 18284 89
imp 1321 18285
imp 392 18286
all 18287
imp 117 89
imp 18288 18289
imp 18290 89
imp 18291 89
imp 383 18292
imp 18293 89
spec 18278 208 1843
= 231 0
imp 18296 89
all 18297
imp 18298 89
spec 196 0 1843
spec 6669 1 6670
spec 6668 0 18301
mp 392 18302 1843
mp 1321 18303 1843
mp 18299 18300 18304
intro 18305
dne 18306
intro 18307
intro 18308
gen 18309
mp 18288 1843 18310
mp 117 18311 12744
intro 18312
mp 18291 18092 18313
intro 18314
mp 18294 18295 18315
intro 18316
mp 18280 18281 18317
imp 2760 431
imp 392 18319
all 18320
imp 18321 9594
imp 18322 89
imp 18323 89
imp 392 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
* 5 183
= 231 18330
imp 18331 89
all 18332
imp 18333 89
* 17 446
= 59 18335
imp 18336 89
all 18337
imp 18338 89
imp 2720 18339
imp 392 18340
all 18341
= 128 18330
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 18342 18347
imp 18348 89
imp 18349 89
imp 18334 18350
imp 18351 89
spec 18327 10639 1843
= 231 183
imp 18354 89
all 18355
imp 18356 89
spec 399 1 1843
spec 398 6 18358
mp 392 18359 1843
spec 383 5 1843
mp 18357 18360 18361
mp 18334 1843 18362
imp 3863 89
= 70 163
imp 18365 89
all 18366
imp 18367 89
imp 6637 18368
spec 412 1 1843
spec 411 5 18370
spec 18369 183 18371
imp 511 275
imp 392 18373
spec 18374 1 1843
mp 392 18375 1843
spec 414 17 15881
spec 224 183 10844
mp 2720 18378 1843
mp 18364 18379 1843
mp 450 18377 18380
mp 427 18376 18381
mp 431 18372 18382
mp 18339 1843 18383
intro 18384
= 64 18330
spec 18337 5 1843
= 7391 18335
subst 967 1 183 1843 2242
* 1 446
= 451 18390
spec 66 183 1843
spec 18391 5 18392
subst 18388 183 1 18389 18393
mp 18386 18387 18394
intro 18395
mp 18339 1843 18396
intro 18397
mp 18364 18385 18398
intro 18399
dne 18400
intro 18401
intro 18402
gen 18403
mp 18342 1843 18404
= 8 18330
imp 18406 89
all 18407
imp 18408 89
spec 3429 10639 3438
mp 136 18410 1843
spec 422 1 1843
spec 421 6 18412
mp 18357 18413 18361
mp 18409 18411 18414
mp 18346 18405 18415
intro 18416
mp 18349 18363 18417
intro 18418
mp 18352 18353 18419
intro 18420
intro 18421
mp 136 1843 1843
intro 18423
intro 18424
mp 436 1843 18425
intro 18426
dne 18427
mp 136 18422 18428
intro 18429
mp 434 1843 1843
intro 18431
intro 18432
mp 436 1843 18433
intro 18434
dne 18435
mp 434 18430 18436
intro 18437
mp 437 1843 1843
intro 18439
intro 18440
mp 439 1843 18441
intro 18442
dne 18443
mp 437 18438 18444
intro 18445
mp 439 1843 12084
intro 18447
dne 18448
mp 392 18446 18449
intro 18450
mp 440 18451 1843
mp 18329 1843 18452
intro 18453
gen 18454
mp 442 1843 18455
intro 18456
dne 18457
intro 18458
gen 18459
mp 18269 18318 18460
gen 18461
mp 445 18256 18462
intro 18463
+ 14134 1
= 18465 69
imp 18466 89
all 18467
imp 18468 89
= 25 14134
imp 18470 89
all 18471
imp 18472 89
= 128 14920
imp 18474 89
all 18475
imp 18476 89
+ 14920 1
= 18478 5
imp 18479 89
all 18480
imp 18481 89
imp 18482 136
imp 18477 18483
spec 3960 7536 3961
spec 18484 59 18485
= 5 7536
spec 3340 7536 3341
= 1 14134
refl 7536
law 18490
subst 18489 7536 5 9473 18491
mp 18487 18488 18492
mp 18473 18486 18493
= 18478 163
imp 18495 89
all 18496
imp 18497 89
imp 392 18498
imp 9662 18499
= 162 7897
imp 18501 89
all 18502
imp 18503 89
imp 123 18504
imp 9666 18505
all 18506
spec 9588 5 9589
spec 18507 51 18508
spec 18500 1 18509
mp 9559 18510 9600
mp 392 18511 1843
mp 18469 18494 18512
intro 18513
gen 18514
gen 18515
mp 423 18464 18516
intro 18517
+ 2207 1
= 18519 6611
imp 18520 89
all 18521
imp 18522 89
= 7495 18
imp 18524 89
all 18525
imp 18526 89
imp 18527 3427
all 18528
spec 181 5 1843
spec 18529 1 18530
spec 179 51 18531
= 184 6611
imp 18533 89
all 18534
imp 18535 89
= 18519 183
imp 18537 89
all 18538
imp 18539 89
+ 2212 1
= 18541 446
imp 18542 89
all 18543
imp 18544 89
= 18541 5
imp 18546 89
all 18547
imp 18548 89
imp 3957 18549
imp 18545 18550
+ 3713 1
= 18552 17
imp 18553 89
all 18554
imp 18555 89
= 18552 5
imp 18557 89
all 18558
imp 18559 89
imp 123 18560
imp 18556 18561
all 18562
spec 140 6611 1843
spec 18563 6 18564
spec 18551 6589 18565
= 6611 6
imp 7365 18549
spec 125 6611 1843
spec 18568 6 18569
subst 3863 6 1895 7379 4604
subst 7365 1895 6 18571 7363
mp 18567 18570 18572
mp 18540 18566 18573
= 7 6611
imp 18575 89
all 18576
imp 18577 89
spec 9390 6589 9391
mp 188 18579 1843
= 208 6589
spec 9963 6589 9964
subst 9970 6589 231 9969 9980
subst 3966 231 6589 18583 9989
mp 18581 18582 18584
mp 18578 18580 18585
mp 18536 18574 18586
mp 18523 18532 18587
intro 18588
gen 18589
gen 18590
mp 416 18518 18591
intro 18592
= 6729 496
imp 18594 89
all 18595
imp 18596 89
* 127 64
= 18598 69
spec 18595 64 1843
* 142 9441
= 18601 1
* 401 5
* 7897 17
= 18604 7391
refl 18603
law 18606
subst 18605 401 17 1843 18607
= 1 18604
spec 15414 1 15415
spec 14963 5 18610
subst 18609 18603 18598 18611 18607
subst 18602 18603 69 18608 18612
mp 18599 18600 18613
intro 18614
mp 18597 1843 18615
intro 18616
gen 18617
mp 404 1843 18618
intro 18619
dne 18620
intro 18621
gen 18622
gen 18623
gen 18624
mp 413 18593 18625
intro 18626
+ 1035 1
= 18628 69
imp 18629 89
all 18630
imp 18631 89
= 18628 5
imp 18633 89
all 18634
imp 18635 89
imp 18636 392
imp 1039 18637
spec 6669 1035 6670
spec 18638 59 18639
= 51 1035
imp 8312 392
spec 125 51 1843
spec 18642 1035 18643
mp 18641 18644 10759
mp 1039 18640 18645
= 18628 163
imp 18647 89
all 18648
imp 18649 89
imp 392 18650
imp 637 18651
= 13667 7897
imp 18653 89
all 18654
imp 18655 89
imp 123 18656
imp 507 18657
all 18658
spec 13682 5 13683
spec 18659 51 18660
spec 18652 1 18661
mp 388 18662 1843
mp 392 18663 1843
mp 18632 18646 18664
intro 18665
intro 18666
gen 18667
gen 18668
mp 400 18627 18669
intro 18670
imp 112 383
spec 190 0 1843
spec 18672 1 18673
mp 112 18674 4048
gen 18675
mp 384 18671 18676
intro 18677
= 51 341
imp 18679 89
all 18680
imp 18681 89
imp 18682 89
imp 340 18683
imp 18684 89
= 51 258
imp 18686 89
all 18687
imp 18688 89
imp 18689 89
imp 256 18690
imp 18691 89
= 51 356
imp 18693 89
all 18694
imp 18695 89
imp 18696 89
imp 355 18697
imp 18698 89
imp 18692 18699
imp 250 18700
all 18701
all 18702
imp 18685 89
imp 18703 18704
imp 18705 89
imp 18706 89
imp 18685 18707
imp 18708 89
imp 18709 89
all 18710
imp 18711 89
spec 377 51 1843
s 1035
= 267 18714
imp 18715 89
all 18716
imp 18717 89
* 1 18714
+ 18719 51
= 51 18720
imp 18721 89
all 18722
imp 18723 89
imp 18724 89
imp 18718 18725
imp 18726 89
* 183 51
s 18728
= 7 18729
imp 18730 89
all 18731
imp 18732 89
* 1 18729
+ 18734 5
= 51 18735
imp 18736 89
all 18737
imp 18738 89
imp 18739 89
imp 18733 18740
imp 18741 89
* 287 51
s 18743
= 351 18744
imp 18745 89
all 18746
imp 18747 89
* 1 18744
+ 18749 349
= 51 18750
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
imp 18748 18755
imp 18756 89
imp 18742 18757
imp 250 18758
all 18759
all 18760
imp 18727 89
imp 18761 18762
imp 18763 89
imp 18764 89
imp 18727 18765
imp 18766 89
spec 18710 51 1843
= 8980 18714
spec 18716 0 1843
= 1 18714
= 18714 1
= 18714 208
refl 18714
law 18774
subst 18773 1035 51 9047 18775
subst 18772 266 8984 9000 18776
subst 18771 18714 8984 18777 18775
subst 8983 8984 18714 18778 9011
mp 18769 18770 18779
intro 18780
mp 18718 1843 18781
* 0 18714
+ 18783 51
= 51 18784
spec 18722 0 1843
= 1 18784
= 18784 1
= 18784 6589
= 18783 1
* 0 8984
spec 49 8984 1843
= 18783 48
refl 18783
law 18794
subst 18793 18714 8984 18777 18795
subst 18790 18791 0 18792 18796
refl 18784
law 18798
subst 18789 18783 0 18797 18799
subst 18788 6604 51 6614 18800
subst 18787 18784 51 18801 18799
mp 18785 18786 18802
intro 18803
mp 18724 18782 18804
intro 18805
mp 18727 1843 18806
mp 18761 1843 12173
mp 18727 18808 18806
intro 18809
mp 18764 18807 18810
intro 18811
mp 18767 18768 18812
intro 18813
mp 18712 18713 18814
intro 18815
mp 379 18678 18816
intro 18817
= 0 239
imp 18819 89
all 18820
imp 18821 89
imp 18822 89
imp 237 18823
imp 18824 89
= 0 295
imp 18826 89
all 18827
imp 18828 89
imp 18829 89
imp 293 18830
imp 18831 89
imp 284 18832
= 0 309
imp 18834 89
all 18835
imp 18836 89
imp 18837 89
imp 308 18838
imp 18839 89
imp 304 18840
imp 18841 89
imp 18833 18842
imp 18843 89
imp 12150 18844
imp 250 18845
all 18846
all 18847
imp 18825 89
imp 18848 18849
imp 18850 89
imp 18851 89
imp 18825 18852
imp 18853 89
imp 18854 89
all 18855
imp 18856 89
spec 334 0 1843
* 51 0
s 18859
= 231 18860
imp 18861 89
all 18862
imp 18863 89
* 1 18860
+ 18865 0
= 0 18866
imp 18867 89
all 18868
imp 18869 89
imp 18870 89
imp 18864 18871
imp 18872 89
* 183 0
s 18874
= 7 18875
imp 18876 89
all 18877
imp 18878 89
* 1 18875
+ 18880 5
= 0 18881
imp 18882 89
all 18883
imp 18884 89
imp 18885 89
imp 18879 18886
imp 18887 89
* 287 0
s 18889
= 286 18890
imp 18891 89
all 18892
imp 18893 89
* 1 18890
+ 18895 6
= 0 18896
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
imp 18894 18901
imp 18902 89
imp 284 18903
= 7 18890
imp 18905 89
all 18906
imp 18907 89
+ 18895 5
= 0 18909
imp 18910 89
all 18911
imp 18912 89
imp 18913 89
imp 18908 18914
imp 18915 89
imp 304 18916
imp 18917 89
imp 18904 18918
imp 18919 89
imp 18888 18920
imp 250 18921
all 18922
all 18923
imp 18873 89
imp 18924 18925
imp 18926 89
imp 18927 89
imp 18873 18928
imp 18929 89
spec 18855 0 1843
= 8987 18860
spec 18862 0 1843
= 1 18860
= 18860 208
mul0 51
law 18936
refl 18860
law 18938
subst 18935 18859 0 18937 18939
subst 18934 18860 51 18940 18939
subst 10755 51 18860 18941 8991
mp 18932 18933 18942
intro 18943
mp 18864 1843 18944
* 0 18860
+ 18946 0
= 0 18947
spec 18868 0 1843
= 1 18947
= 18947 1
= 18947 2534
= 18946 1
* 0 51
spec 49 51 1843
= 18946 48
refl 18946
law 18957
subst 18956 18860 51 18940 18958
subst 18953 18954 0 18955 18959
refl 18947
law 18961
subst 18952 18946 0 18960 18962
subst 18951 10740 0 10742 18963
subst 18950 18947 0 18964 18962
mp 18948 18949 18965
intro 18966
mp 18870 18945 18967
intro 18968
mp 18873 1843 18969
mp 18924 1843 12173
mp 18873 18971 18969
intro 18972
mp 18927 18970 18973
intro 18974
mp 18930 18931 18975
intro 18976
mp 18857 18858 18977
intro 18978
mp 336 18818 18979
intro 18980
spec 4965 1 4966
spec 8772 5 18982
spec 6036 1 6037
mp 123 18984 1843
mp 202 18985 1843
mp 201 18983 18986
mp 219 18987 1843
mp 9877 9878 18988
intro 18989
dne 18990
intro 18991
intro 18992
gen 18993
gen 18994
mp 230 18981 18995
intro 18996
mp 207 17952 1843
spec 1111 1 1843
+ 705 5
= 19000 1
= 1 148
refl 150
law 19003
subst 19002 150 17 1843 19004
subst 1560 17 150 19005 4518
= 19000 143
+ 51 2208
+ 127 208
+ 142 6
= 1 19010
= 19010 1
+ 142 1895
= 19013 1
+ 51 7442
= 19015 231
spec 3785 1 3786
refl 7478
law 19018
subst 19016 128 2208 19017 19019
spec 3705 1 3711
subst 19014 7478 19008 19020 19021
= 19010 143
refl 19009
law 19024
subst 19023 208 231 9989 19025
subst 19012 7477 19008 19022 19026
subst 19011 19009 19008 19027 19025
+ 1910 1
+ 3701 5
= 19030 1
+ 3701 1
= 19032 3704
spec 9033 127 9034
spec 19033 1 19034
subst 19031 7478 19008 19020 19035
= 19000 13
refl 809
law 19038
subst 19037 446 1910 3804 19039
subst 19001 19029 19008 19036 19040
subst 19001 19008 19009 19028 19041
subst 19007 208 5 17283 19042
subst 19001 150 17 19006 19043
mp 8767 18999 19044
intro 19045
mp 1113 1843 19046
intro 19047
gen 19048
mp 211 18998 19049
intro 19050
dne 19051
mp 8770 1843 19052
intro 19053
= 127 128
= 1 2217
refl 2215
law 19057
subst 19056 2215 17 2221 19058
subst 19055 0 1 6601 19059
subst 4185 25 5 1843 19060
mp 37 1843 19061
intro 19062
dne 19063
mp 8770 1843 19064
intro 19065
mp 207 19054 19066
intro 19067
dne 19068
mp 8770 1843 19069
intro 19070
gen 19071
mp 122 1843 19072
intro 19073
dne 19074
intro 19075
intro 19076
gen 19077
gen 19078
mp 226 18997 19079
intro 19080
imp 1043 2756
all 19082
imp 221 19083
all 19084
imp 112 89
imp 19086 1321
all 19087
ind 221
mp 112 1843 4048
intro 19090
dne 19091
intro 19092
gen 19093
mp 19088 19089 19094
= 25 446
imp 19096 89
all 19097
imp 19098 89
spec 190 1 1843
spec 189 17 19100
spec 9595 1 1843
imp 779 2728
spec 190 17 1843
spec 19103 1 19104
mp 136 19105 1843
subst 4962 208 5 17283 19106
mp 8770 1843 19107
intro 19108
mp 435 19102 19109
mp 427 19101 19110
subst 2760 208 5 17283 19111
mp 19099 1843 19112
intro 19113
gen 19114
mp 211 18998 19115
intro 19116
dne 19117
mp 2756 1843 19118
intro 19119
spec 112 6 1843
subst 2720 0 1 6601 19121
mp 2756 1843 19122
intro 19123
mp 207 19120 19124
intro 19125
dne 19126
intro 19127
gen 19128
intro 19129
gen 19130
mp 19085 19095 19131
mp 222 19081 19132
intro 19133
= 208 0
imp 19135 89
= 6 208
imp 19137 89
all 19138
imp 19139 89
imp 19136 19140
imp 213 19141
all 19142
imp 2537 89
= 0 208
imp 19145 89
all 19146
imp 19147 89
imp 19144 19148
ind 213
mp 2537 1843 2201
intro 19151
dne 19152
intro 19153
mp 19149 19150 19154
= 208 208
spec 19138 1 1843
refl 208
law 19158
mp 19156 19157 19159
intro 19160
intro 19161
intro 19162
gen 19163
mp 19143 19155 19164
mp 214 19134 19165
intro 19166
mp 201 18983 1843
spec 125 1 1843
spec 124 5 19169
subst 278 5 1 1843 4209
mp 967 19170 19171
mp 219 19168 19172
mp 9877 9878 19173
intro 19174
intro 19175
gen 19176
gen 19177
mp 205 19167 19178
intro 19179
nz 1
law 19181
+ 5 208
= 19183 2543
+ 1 6
= 19185 2534
= 6 0
imp 19186 19187
+ 1 183
= 19189 13
= 183 5
imp 19190 19191
all 19192
spec 46 208 1843
spec 19193 0 19194
spec 19188 5 19195
+ 17 6
= 19197 1
= 1 2215
refl 2543
law 19200
subst 19199 2543 5 7369 19201
subst 16568 5 2543 19202 1843
+ 17 1895
= 19204 1
spec 7299 1 7305
subst 19205 9031 16565 16575 19206
= 19197 25
refl 19183
law 19209
subst 19208 208 231 9989 19210
subst 19198 15533 16565 19207 19211
subst 19198 16565 7 16586 19212
subst 19198 7 2543 19203 19213
mp 19184 19196 19214
mp 19135 19182 19215
mp 89 1843 19216
intro 19217
gen 19218
mp 194 1843 19219
intro 19220
dne 19221
intro 19222
gen 19223
mp 197 19180 19224
intro 19225
spec 9386 1 1843
+ 446 5
= 19228 208
= 1 150
refl 25
law 19231
subst 19230 25 5 1843 19232
subst 278 5 25 19233 4209
= 19228 1
+ 51 42
s 25
= 1 7285
= 7285 1
+ 42 51
= 7292 1
+ 1 1776
spec 15534 17 15536
+ 1 2207
= 7307 8
refl 19244
law 19246
subst 19245 2207 1776 2211 19247
+ 7288 1
= 19249 7301
spec 22 17 14081
spec 19250 51 19251
subst 19241 19244 19242 19248 19252
subst 19241 19242 19236 19243 19253
s 42
= 1 7292
+ 42 0
s 19257
= 7326 208
add0 42
law 19260
refl 19258
law 19262
subst 19259 19257 42 19261 19263
addS 42 0
law 19265
subst 19241 19258 19255 19264 19266
refl 19240
law 19268
subst 19256 19240 19255 19267 19269
= 7285 208
spec 2209 1 2210
refl 19237
law 19273
subst 19271 25 42 19272 19274
subst 19239 19255 19240 19270 19275
subst 19239 19240 19236 19254 19276
subst 19238 19237 19236 19277 19274
+ 1910 5
= 19279 1
= 7352 231
refl 7298
law 19282
subst 19281 25 42 19272 19283
= 19029 7478
spec 9033 17 9034
spec 19285 1 19286
subst 19280 7298 19236 19284 19287
= 19228 13
refl 184
law 19290
subst 19289 183 1776 2231 19291
subst 19235 16576 19236 19288 19292
subst 19235 19236 19237 19278 19293
subst 19229 25 5 19234 19294
mp 185 19227 19295
intro 19296
mp 9388 1843 19297
intro 19298
gen 19299
mp 122 1843 19300
intro 19301
dne 19302
intro 19303
gen 19304
gen 19305
mp 191 19226 19306
intro 19307
spec 145 1 1843
+ 128 5
= 19310 18
= 7495 128
= 7442 127
imp 19312 19313
= 11633 8
= 11632 5
imp 19315 19316
all 19317
spec 40 128 1843
spec 19318 17 19319
spec 19314 5 19320
+ 7442 17
= 19322 1
+ 1 7288
+ 148 5
= 1 19325
= 19325 1
+ 7293 5
= 19328 1
+ 5 2208
spec 32 127 14378
+ 17 7442
= 19332 25
refl 7301
law 19334
subst 19333 128 2208 19017 19335
spec 7315 1 7319
subst 19329 7301 19330 19336 19337
subst 19329 19330 19324 19331 19338
= 19325 13
refl 174
law 19341
subst 19340 150 7288 7342 19342
subst 19327 19249 19324 19339 19343
subst 19326 174 19324 19344 19342
+ 2208 5
+ 5 142
+ 19347 17
= 19348 1
+ 1 150
+ 5 148
= 19351 8
refl 19350
law 19353
subst 19352 150 7288 7342 19354
+ 19347 1
= 19356 7481
spec 22 127 14081
spec 19357 5 19358
subst 19349 19350 19324 19355 19359
= 19322 42
refl 19310
law 19362
subst 19361 128 2208 19017 19363
subst 19323 19346 19324 19360 19364
subst 19323 19324 174 19345 19365
subst 19323 174 18 1843 19366
mp 19311 19321 19367
mp 129 19309 19368
intro 19369
mp 147 1843 19370
intro 19371
gen 19372
mp 177 1843 19373
intro 19374
dne 19375
intro 19376
gen 19377
gen 19378
gen 19379
mp 182 19308 19380
intro 19381
= 10216 161
imp 19383 89
all 19384
imp 19385 89
= 10228 10058
imp 19387 89
all 19388
imp 19389 89
+ 7418 6729
+ 10058 19391
= 19392 161
spec 19388 19391 1843
+ 10129 64
+ 10077 19395
= 19396 7431
= 1 13927
refl 619
law 19399
subst 19398 619 142 1843 19400
subst 3914 142 619 19401 12924
* 13927 5
+ 10129 19403
+ 10077 19404
* 13927 1
= 19405 19406
= 1 7442
refl 128
law 19409
subst 19408 128 17 1843 19410
subst 1560 17 128 19411 4518
= 19405 1
+ 7418 14847
+ 7422 19414
+ 64 19415
* 619 128
* 13927 7442
= 1 19418
= 19418 1
+ 5 512
* 19421 2208
+ 17 656
* 19423 19347
= 19424 1
+ 64 7418
+ 7422 14847
+ 19426 19427
+ 9441 10129
* 142 656
+ 13985 19430
+ 19429 19431
= 19432 1
+ 7418 19427
+ 64 19434
+ 10129 19431
+ 9441 19436
= 19437 14757
+ 10129 14012
+ 13985 10130
= 19439 19440
spec 16983 7422 16984
spec 19441 14847 19442
refl 19435
law 19444
subst 19438 19434 19415 19443 19445
+ 19429 1
+ 9441 10130
= 19447 19448
spec 14867 7418 14868
spec 19449 19427 19450
subst 19433 19435 19416 19446 19451
* 5 2208
* 512 2208
+ 19453 19454
* 17 19347
* 656 19347
+ 19456 19457
= 19458 1
+ 19426 19454
+ 19429 19457
= 19461 19447
= 19457 1
+ 6738 10058
+ 8164 10077
= 19465 1
+ 7422 10058
+ 13985 10077
= 19468 14012
spec 14584 127 14585
refl 19467
law 19471
subst 19469 10058 14847 19470 19472
+ 1 10077
= 19465 19474
refl 19464
law 19476
subst 19475 6738 7422 14586 19477
subst 19466 19467 19427 19473 19478
* 656 8
+ 8164 6749
= 19480 19481
spec 8258 1 8259
spec 19482 127 19483
subst 19463 19464 19427 19479 19484
refl 19460
law 19486
subst 19462 19454 19427 19485 19487
+ 1 19457
= 19458 19489
= 19456 1
+ 59 7418
+ 69 10129
= 19493 10131
refl 19492
law 19495
subst 19494 59 64 9446 19496
spec 14148 1 14149
spec 72 127 19498
subst 19491 19492 19426 19497 19499
refl 19455
law 19501
subst 19490 19453 19426 19500 19502
subst 19459 19460 19428 19488 19503
* 19423 1
+ 70 6749
= 19505 19506
* 150 1
+ 401 59
= 19508 19509
all 19510
spec 80 5 1843
spec 19511 512 19512
spec 19507 2208 19513
subst 19425 19455 19428 19504 19514
subst 19425 19428 19416 19452 19515
* 19421 128
* 19423 7442
= 19518 19505
refl 19517
law 19520
subst 19519 128 2208 19017 19521
* 1 7442
= 19418 19523
spec 14234 5 14235
refl 19417
law 19526
subst 19524 619 19421 19525 19527
subst 19420 19517 19422 19522 19528
subst 19420 19422 19416 19516 19529
subst 19419 19417 19416 19530 19527
+ 7422 7418
+ 64 19532
+ 14847 19533
+ 13985 10129
+ 9441 19535
+ 19430 19536
= 19537 1
+ 14847 19532
+ 64 19539
+ 19430 19535
+ 9441 19541
= 19542 14757
= 19541 1
+ 14847 7418
+ 7422 19545
+ 19430 10129
+ 13985 19547
= 19548 14012
+ 19430 1
+ 1 19430
= 19550 19551
spec 15 14847 1843
spec 19552 7418 19553
refl 19546
law 19555
subst 19549 19545 19414 19554 19556
+ 19430 14012
+ 13985 19550
= 19558 19559
* 512 663
+ 19561 8
+ 19561 1
+ 5 19563
= 19562 19564
all 19565
spec 34 14847 1843
spec 19566 7422 19567
spec 19560 7418 19568
subst 19544 19546 19415 19557 19569
refl 19540
law 19571
subst 19543 19539 19415 19570 19572
+ 19430 14757
+ 9441 19550
= 19574 19575
spec 19566 64 19567
spec 19576 19532 19577
subst 19538 19540 19416 19573 19578
* 619 1
+ 7418 19580
+ 14847 19581
+ 19430 19404
= 19583 19550
= 19404 1
+ 64 7422
+ 7418 19586
+ 9441 13985
+ 10129 19588
= 19589 1
+ 7418 7422
+ 64 19591
+ 10129 13985
+ 9441 19593
= 19594 14757
spec 10132 7422 10133
refl 19592
law 19597
subst 19595 19591 19532 19596 19598
+ 10129 14757
= 19600 19448
spec 16983 64 16984
spec 19601 7422 19602
subst 19590 19592 19533 19599 19603
= 19404 10130
= 19403 1
* 19421 1
* 19423 5
= 19608 1
+ 59 6738
+ 69 8164
= 19611 1
+ 64 6738
+ 9441 8164
= 19614 14757
refl 19613
law 19616
subst 19615 6738 7422 14586 19617
= 19611 8225
refl 19610
law 19620
subst 19619 59 64 9446 19621
subst 19612 19613 19586 19618 19622
spec 19507 1 19513
subst 19609 19610 19586 19623 19624
= 19403 64
refl 19580
law 19627
subst 19626 619 19421 19525 19628
subst 19606 19607 19586 19625 19629
refl 19581
law 19631
subst 19605 19580 19586 19630 19632
subst 19585 19587 19533 19604 19633
refl 19582
law 19635
subst 19584 19581 19533 19634 19636
+ 1 19404
= 19405 19638
+ 10058 19581
refl 19640
law 19641
subst 19639 10058 14847 19470 19642
subst 19413 19582 19534 19637 19643
subst 19413 19534 19416 19579 19644
subst 19413 19416 19417 19531 19645
subst 19407 128 17 19412 19646
subst 19397 619 142 19402 19647
mp 19393 19394 19648
intro 19649
mp 19390 1843 19650
intro 19651
gen 19652
mp 131 1843 19653
intro 19654
dne 19655
mp 19386 1843 19656
intro 19657
gen 19658
mp 146 1843 19659
intro 19660
dne 19661
intro 19662
intro 19663
gen 19664
gen 19665
gen 19666
gen 19667
mp 173 19382 19668
intro 19669
+ 7271 1
= 19671 148
imp 19672 89
all 19673
imp 19674 89
+ 1377 1
= 19676 7271
imp 19677 89
all 19678
imp 19679 89
+ 7271 8
= 19681 148
spec 19678 8 1843
+ 1377 18
= 19684 2208
+ 13927 1
= 19684 19686
= 19684 1
+ 5 7400
+ 1 19689
+ 619 128
+ 13927 7442
= 1 19692
= 19692 1
+ 19421 2208
+ 19423 19347
= 19696 1
+ 1 7400
+ 5 19698
spec 32 7400 14378
+ 512 2208
+ 5 19701
+ 656 19347
+ 17 19703
= 19704 25
= 19703 1
+ 1 7271
+ 5 1377
= 19708 8
spec 14234 127 14235
refl 19707
law 19711
subst 19709 7271 7400 19710 19712
+ 663 8
+ 5 4939
= 19714 19715
all 19716
spec 34 512 1843
spec 19717 1 19718
spec 3776 127 19719
subst 19706 19707 19698 19713 19720
refl 19702
law 19722
subst 19705 19701 19698 19721 19723
+ 19423 1
+ 17 2003
= 19725 19726
spec 7317 512 7318
spec 19727 2208 19728
subst 19697 19702 19699 19724 19729
subst 19697 19699 19690 19700 19730
+ 19421 128
+ 19423 7442
= 19733 19725
refl 19732
law 19735
subst 19734 128 2208 19017 19736
+ 1 7442
= 19692 19738
refl 19691
law 19740
subst 19739 619 19421 19525 19741
subst 19694 19732 19695 19737 19742
subst 19694 19695 19690 19731 19743
subst 19693 19691 19690 19744 19741
+ 7400 13
+ 142 656
+ 19747 14090
= 19748 1
+ 1 19421
+ 127 19750
+ 5 19423
+ 142 19752
= 19753 1
+ 127 19421
+ 1 19755
+ 142 19423
+ 5 19757
= 19758 8
+ 142 25
= 19760 7314
spec 3709 5 3710
spec 19761 512 19762
refl 19756
law 19764
subst 19759 19755 19689 19763 19765
spec 7482 19421 14522
subst 19754 19756 19690 19766 19767
+ 512 13
+ 127 19769
+ 656 14090
+ 142 19771
= 19772 143
= 19771 1
+ 1 619
+ 5 13927
= 19776 8
refl 19775
law 19778
subst 19777 619 19421 19525 19779
spec 3776 5 19719
subst 19774 19775 19750 19780 19781
refl 19770
law 19783
subst 19773 19769 19750 19782 19784
+ 19747 1
+ 142 2003
= 19786 19787
spec 3730 512 3731
spec 19788 13 19789
subst 19749 19770 19751 19785 19790
subst 19749 19751 19690 19768 19791
+ 7400 8
+ 19747 18
= 19794 19786
refl 19793
law 19796
subst 19795 8 13 14324 19797
+ 1 18
= 19684 19799
refl 19681
law 19801
subst 19800 7271 7400 19710 19802
subst 19688 19793 19746 19798 19803
subst 19688 19746 19690 19792 19804
subst 19688 19690 19691 19745 19805
subst 19687 128 17 19412 19806
subst 19685 619 142 19402 19807
mp 19682 19683 19808
intro 19809
mp 19680 1843 19810
intro 19811
gen 19812
mp 131 1843 19813
intro 19814
dne 19815
mp 19675 1843 19816
intro 19817
gen 19818
mp 146 1843 19819
intro 19820
dne 19821
intro 19822
intro 19823
gen 19824
gen 19825
gen 19826
gen 19827
mp 160 19670 19828
intro 19829
= 7480 17
spec 9578 8 1843
+ 512 18
= 19833 1
= 19833 13
= 1 11632
subst 19836 7442 127 1843 11758
subst 1863 127 7442 19837 2404
+ 1 19347
+ 11632 5
= 1 19840
= 19840 1
+ 11920 5
= 19843 1
+ 5 3784
spec 32 142 14378
+ 17 619
= 19847 25
spec 3719 1 3720
refl 7481
law 19850
subst 19848 143 3784 19849 19851
+ 11920 1
+ 17 1913
= 19853 19854
spec 7317 142 7318
spec 19855 1 19856
subst 19844 7481 19845 19852 19857
subst 19844 19845 19839 19846 19858
= 19840 13
spec 3719 5 3720
refl 7495
law 19862
subst 19860 7442 19347 19861 19863
subst 19842 19356 19839 19859 19864
subst 19841 7495 19839 19865 19863
+ 142 13
+ 512 14090
= 19868 1
+ 5 11632
= 19870 8
refl 19738
law 19872
subst 19871 7442 19347 19861 19873
spec 3777 1 3778
spec 3708 5 19875
subst 19869 19738 19839 19874 19876
= 19833 1913
refl 7480
law 19879
subst 19878 8 13 14324 19880
subst 19834 19867 19839 19877 19881
subst 19834 19839 7495 19866 19882
subst 19835 7442 127 19838 19883
subst 19834 128 17 19412 19884
mp 19831 19832 19885
intro 19886
mp 9580 1843 19887
intro 19888
gen 19889
mp 131 1843 19890
intro 19891
dne 19892
mp 3427 1843 19893
intro 19894
gen 19895
mp 131 1843 19896
intro 19897
dne 19898
intro 19899
intro 19900
gen 19901
gen 19902
gen 19903
mp 141 19830 19904
intro 19905
spec 121 0 1843
= 2215 1
subst 19908 5 1 1843 7369
mp 2544 19907 19909
intro 19910
intro 19911
gen 19912
gen 19913
mp 126 19906 19914
intro 19915
= 6589 208
spec 115 51 1843
subst 1634 208 231 9989 19159
subst 6612 231 208 19919 9969
mp 19917 19918 19920
intro 19921
gen 19922
mp 118 19916 19923
intro 19924
spec 110 1 1843
spec 3 1 1843
mp 3 19926 19927
intro 19928
gen 19929
mp 113 19925 19930
intro 19931
= 2534 1
spec 105 0 1843
mp 19933 19934 2550
intro 19935
gen 19936
mp 108 19932 19937
intro 19938
* 1 0
= 19940 0
spec 100 0 1843
mul0 1
law 19943
mp 19941 19942 19944
intro 19945
gen 19946
mp 103 19939 19947
intro 19948
spec 95 1 1843
mp 56 19950 7456
intro 19951
gen 19952
mp 98 19949 19953
intro 19954
spec 90 51 1843
mp 53 19956 7554
intro 19957
gen 19958
mp 93 19955 19959
intro 19960
* 69 208
* 5 208
* 17 19963
= 19962 19964
imp 84 19965
all 19966
* 59 0
* 5 19940
= 19968 19969
ind 84
* 69 0
= 19972 1
* 5 0
= 10934 70
= 1 19974
refl 19940
law 19977
subst 19976 19940 0 19944 19978
refl 19974
law 19980
subst 19975 0 19940 19979 19981
= 1 10934
mul0 5
law 19984
subst 19983 19974 0 19985 19981
subst 2192 19974 19969 19982 19986
mul0 59
law 19988
subst 19973 0 19969 19987 19989
mp 19970 19971 19990
* 496 6
= 19992 1
+ 82 69
* 496 5
+ 19995 496
= 19996 1
+ 83 69
+ 17207 496
= 19999 1
+ 59 5
* 17 20001
+ 69 17
* 127 20003
= 20004 401
* 17 6
= 1 20006
mulS 5 1
law 20008
refl 19963
law 20010
subst 20007 19963 20001 20009 20011
refl 20002
law 20013
subst 20005 20001 19963 20012 20014
= 1 20004
+ 69 1
* 127 20017
+ 17207 401
= 20018 20019
spec 14933 59 14934
spec 20020 5 20021
subst 20016 20002 19998 20022 20014
subst 20000 20002 19964 20015 20023
= 19996 16374
refl 19994
law 20026
subst 20025 82 83 1843 20027
subst 19997 19998 19964 20024 20028
mulS 69 1
law 20030
subst 19993 19994 19964 20029 20031
intro 20032
gen 20033
mp 19967 19991 20034
gen 20035
gen 20036
mp 87 19961 20037
intro 20038
* 3422 5
= 20040 1
* 1 18
* 5 3422
= 20043 1
+ 7391 64
+ 7418 9441
= 20046 1
+ 70 64
+ 163 9441
= 20049 10897
spec 66 1 1843
spec 65 5 20051
refl 20048
law 20053
subst 20050 64 59 20052 20054
+ 1 9441
= 20046 20056
spec 65 17 20051
refl 20045
law 20059
subst 20057 7391 70 20058 20060
subst 20047 20048 77 20055 20061
spec 7545 5 7547
subst 20044 20045 77 20062 20063
* 3422 1
* 1 3422
= 20065 20066
spec 66 18 1843
spec 20067 1 20068
subst 20041 20042 77 20064 20069
gen 20070
gen 20071
gen 20072
mp 81 20039 20073
intro 20074
* 17 19183
* 17 208
+ 69 20077
= 20076 20078
imp 72 20079
all 20080
* 5 2534
+ 59 19974
= 20082 20083
ind 72
* 17 2543
= 20086 1
= 69 1
+ 59 0
+ 69 0
= 20090 20017
refl 20089
law 20092
subst 20091 0 19974 19986 20093
= 1 20090
add0 59
law 20096
subst 20095 20089 59 20097 20093
subst 20088 20089 20083 20094 20098
= 20086 70
refl 20082
law 20101
subst 20100 2534 1 2550 20102
subst 20087 59 20083 20099 20103
mp 20084 20085 20104
* 127 19197
= 20106 1
* 17 9
s 18
* 127 20109
= 20110 1
+ 68 17
* 127 18
+ 20113 127
= 20114 1
+ 71 17
+ 496 163
+ 20117 127
= 20118 1
+ 70 17
+ 69 20120
+ 163 127
+ 496 20122
= 20123 9515
* 127 6
= 1 20125
mulS 17 1
law 20127
refl 20077
law 20129
subst 20126 20077 20120 20128 20130
refl 20121
law 20132
subst 20124 20120 20077 20131 20133
+ 20117 1
+ 496 10897
= 20135 20136
+ 9524 5
+ 20138 1
+ 9524 8
= 20139 20140
all 20141
spec 23 69 1843
spec 20142 70 20143
spec 20137 17 20144
subst 20119 20121 20078 20134 20145
= 20114 2208
refl 20112
law 20148
subst 20147 68 71 1843 20149
subst 20115 20116 20078 20146 20150
mulS 17 8
law 20152
subst 20111 20112 20078 20151 20153
= 20106 401
addS 5 1
law 20156
refl 20076
law 20158
subst 20155 19183 9 20157 20159
subst 20107 20108 20078 20154 20160
intro 20161
gen 20162
mp 20081 20105 20163
gen 20164
gen 20165
mp 75 20075 20166
intro 20167
= 19963 17973
imp 65 20169
all 20170
= 19940 48
ind 65
= 19974 1
subst 10970 48 0 10968 10972
subst 20174 0 48 20175 19944
mp 20172 20173 20176
= 20006 1
= 20003 1
+ 64 5
= 1 11301
spec 62 1 1843
spec 61 5 20182
refl 17973
law 20184
subst 20181 17973 20180 20183 20185
= 20003 42
refl 20001
law 20188
subst 20187 59 64 1843 20189
subst 20179 20180 17973 20186 20190
subst 20178 20001 17973 20191 20009
intro 20192
gen 20193
mp 20171 20177 20194
gen 20195
mp 67 20168 20196
intro 20197
* 6 208
+ 19963 208
= 20199 20200
imp 61 20201
all 20202
+ 19940 0
= 18093 20204
ind 61
= 18097 1
+ 19974 0
= 1 20208
add0 19940
law 20210
refl 20204
law 20212
subst 20209 20204 19940 20211 20213
subst 2192 19940 20204 20214 19979
subst 20207 0 20204 20215 18101
mp 20205 20206 20216
* 183 6
= 20218 1
+ 349 183
= 20220 1
+ 60 6
+ 69 5
+ 20223 183
= 20224 1
+ 60 5
s 20226
+ 20223 17
s 20228
= 20229 1
+ 20001 1
s 20231
+ 20003 5
s 20233
= 20234 1
+ 20001 208
+ 20003 6
= 20237 19185
refl 20236
law 20239
subst 20238 20001 19963 20012 20240
= 1 20237
addS 20001 1
law 20243
subst 20242 20236 20232 20244 20240
subst 20235 20236 20200 20241 20245
= 20229 208
+ 20223 1
+ 20017 5
= 20248 20249
+ 589 1
+ 9515 5
= 20251 20252
all 20253
spec 29 59 1843
spec 20254 1 20255
spec 20250 5 20256
refl 20227
law 20258
subst 20247 20226 20231 20257 20259
subst 20230 20232 20200 20246 20260
addS 60 5
law 20262
subst 20225 20227 20200 20261 20263
= 20220 19189
subst 20265 58 60 1843 18214
subst 20221 20222 20200 20264 20266
mulS 6 1
law 20268
subst 20219 18212 20200 20267 20269
intro 20270
gen 20271
mp 20203 20217 20272
gen 20273
mp 63 20198 20274
intro 20275
* 51 208
= 20277 208
imp 56 20278
all 20279
= 18859 0
ind 56
mp 20281 20282 18937
* 51 6
= 20284 1
+ 55 51
+ 232 51
= 20287 1
+ 55 0
s 20289
+ 232 0
s 20291
= 20292 1
subst 9982 55 1 1843 9984
= 20292 208
add0 55
law 20296
refl 20290
law 20298
subst 20295 20289 55 20297 20299
subst 20293 9959 208 20294 20300
addS 55 0
law 20302
subst 20288 20290 208 20301 20303
mulS 51 1
law 20305
subst 20285 20286 208 20304 20306
intro 20307
gen 20308
mp 20280 20283 20309
mp 57 20276 20310
intro 20311
= 7536 1
+ 19940 1
+ 19974 5
= 20315 1
= 20315 13
refl 20314
law 20318
subst 20317 19940 0 19944 20319
subst 20316 2 1 19927 20320
mulS 1 0
law 20322
subst 20313 20314 1 20321 20323
gen 20324
mp 54 20312 20325
intro 20326
* 0 208
= 20328 0
imp 49 20329
all 20330
= 1029 0
ind 49
mp 20332 20333 10745
* 0 6
= 20335 1
+ 48 0
+ 10969 0
= 20338 1
add0 48
law 20340
subst 20339 48 0 1843 20341
mulS 0 1
law 20343
subst 20336 20337 0 20342 20344
intro 20345
gen 20346
mp 20331 20334 20347
mp 50 20327 20348
intro 20349
= 128 25
imp 20351 4508
= 143 8
= 142 5
imp 20353 20354
all 20355
spec 40 17 1843
spec 20356 5 20357
spec 20352 1 20358
= 150 1
= 7288 1
spec 14 5 9968
subst 20361 13 8 20362 1843
subst 20360 42 8 20363 19272
mp 36 20359 20364
intro 20365
gen 20366
gen 20367
gen 20368
mp 47 20350 20369
intro 20370
+ 17 208
= 20372 19183
imp 20373 37
imp 38 20374
all 20375
= 2543 2534
imp 20377 119
ind 38
subst 19908 2534 1 2550 1843
subst 2103 2543 1 20380 19202
intro 20381
mp 20378 20379 20382
= 19237 9
inj 25 8
law 20385
= 7284 1
subst 20387 19183 9 20157 1843
= 1 7284
addS 17 1
law 20390
refl 20372
law 20392
subst 20389 20372 19237 20391 20393
subst 19239 20372 9 20388 20394
mp 20384 20386 20395
mp 36 1843 20396
intro 20397
intro 20398
gen 20399
mp 20376 20383 20400
gen 20401
gen 20402
mp 41 20371 20403
intro 20404
+ 127 18
= 20406 1
+ 3422 5
= 20408 1
+ 14090 1
+ 8026 1
= 20411 14784
spec 7317 17 7318
spec 20412 1 20413
= 20408 13
spec 2209 5 2210
refl 19
law 20417
subst 20415 18 14090 20416 20418
subst 20409 20410 31 20414 20419
= 1 20408
+ 3422 1
= 20422 14783
spec 7497 5 7498
spec 20423 1 20424
subst 20421 19 20 20425 20418
subst 20407 19 31 20420 20426
gen 20427
gen 20428
gen 20429
mp 35 20405 20430
intro 20431
+ 17 13
+ 150 17
= 1 20434
spec 7497 1 7498
spec 7316 5 20436
refl 26
law 20438
subst 20435 26 20433 20437 20439
= 20406 128
refl 20
law 20442
subst 20441 8 13 14324 20443
subst 20407 20433 26 20440 20444
subst 20409 20 26 20445 20425
gen 20446
gen 20447
gen 20448
mp 30 20432 20449
intro 20450
+ 18 208
+ 17 19183
= 20452 20453
imp 21 20454
all 20455
+ 8 0
+ 5 2534
= 20457 20458
ind 21
+ 18 0
= 20461 1
= 18 25
= 1 2543
refl 2534
law 20465
subst 20464 2534 1 2550 20466
refl 8
law 20468
subst 20463 1 2534 20467 20469
add0 8
law 20471
subst 20462 8 20458 20470 20472
mp 20459 20460 20473
+ 3422 6
= 20475 1
s 19
s 20408
= 20478 1
s 20
s 20406
= 20481 1
+ 17 9
+ 127 20109
= 20484 128
= 1 19197
subst 20486 19183 9 20157 19210
refl 20483
law 20488
subst 20485 9 19183 20487 20489
= 1 20484
addS 17 8
law 20492
subst 20491 20483 20480 20493 20489
subst 20482 20483 20453 20490 20494
= 20478 208
refl 20477
law 20497
subst 20496 19 20 1843 20498
subst 20479 20480 20453 20495 20499
addS 18 1
law 20501
subst 20476 20477 20453 20500 20502
intro 20503
gen 20504
mp 20456 20474 20505
gen 20506
gen 20507
mp 24 20451 20508
intro 20509
= 19183 16560
imp 14 20511
all 20512
= 2534 2
ind 14
= 1 7970
refl 2
law 20517
subst 20516 2 1 19927 20518
subst 2544 1 2 20519 2550
mp 20514 20515 20520
= 20109 1
s 13
= 1 16563
spec 11 1 1843
spec 10 5 20525
subst 20524 16560 20523 20526 16591
= 20109 208
refl 9
law 20529
subst 20528 8 13 1843 20530
subst 20522 20523 16560 20527 20531
subst 19198 9 16560 20532 20157
intro 20533
gen 20534
mp 20513 20521 20535
gen 20536
mp 16 20510 20537
intro 20538
+ 6 208
s 19183
= 20540 20541
imp 10 20542
all 20543
+ 208 0
= 20545 9971
ind 10
+ 6 0
= 20548 1
subst 19137 1 2534 20467 19159
add0 208
law 20551
subst 20549 208 9971 20550 20552
mp 20546 20547 20553
+ 183 6
= 20555 1
s 7
s 16566
= 20558 1
s 9
s 20109
= 20561 208
refl 20560
law 20563
subst 20562 9 19183 20487 20564
= 20558 208
refl 20557
law 20567
subst 20566 7 9 1843 20568
subst 20559 20560 20541 20565 20569
addS 6 1
law 20571
subst 20556 20557 20541 20570 20572
intro 20573
gen 20574
mp 20544 20554 20575
gen 20576
mp 12 20539 20577
intro 20578
+ 0 208
= 20580 208
imp 3 20581
all 20582
= 10740 0
ind 3
mp 20584 20585 10742
+ 0 6
= 20587 1
s 2
s 7970
= 20590 208
refl 20589
law 20592
subst 20591 2 1 1843 20593
addS 0 1
law 20595
subst 20588 20589 208 20594 20596
intro 20597
gen 20598
mp 20583 20586 20599
mp 4 20579 20600"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 14
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 9
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 6
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 14 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 9 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 4 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 6 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n1)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n0))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∃ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n1))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n4))) + n2)))))))) → (n2 = n0))))) :=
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
