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
s 1
= 23 24
imp 25 8
all 26
imp 27 8
s 4
+ 29 2
v n3
* 22 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
v n4
* 2 33
+ 39 4
= 38 40
imp 41 8
all 42
imp 43 8
imp 44 8
imp 37 45
imp 46 8
+ 24 2
= 48 12
imp 49 8
all 50
imp 51 8
* 4 2
= 53 31
imp 54 8
all 55
imp 56 8
= 2 1
imp 58 8
= 2 12
imp 59 60
imp 57 61
all 62
imp 63 8
imp 52 64
imp 65 8
s 29
+ 67 2
s 22
* 69 31
s 70
= 68 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 29
= 38 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
imp 66 84
imp 66 8
= 30 71
imp 87 8
all 88
imp 89 8
+ 76 4
= 38 91
imp 92 8
all 93
imp 94 8
imp 95 8
imp 90 96
imp 97 8
imp 86 98
imp 99 8
imp 85 100
imp 101 8
imp 47 102
imp 28 103
all 104
all 105
s 31
+ 107 2
s 24
* 109 4
s 110
= 108 111
imp 112 8
all 113
imp 114 8
* 2 111
+ 116 31
= 12 117
imp 118 8
all 119
imp 120 8
imp 121 8
imp 115 122
imp 123 8
imp 124 8
imp 106 125
imp 126 8
imp 127 8
imp 21 128
imp 129 8
imp 130 8
all 131
imp 132 8
imp 133 8
all 134
imp 135 8
= 2 0
imp 136 137
all 138"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
= 169 0
imp 357 89
all 358
imp 359 89
s 51
+ 361 1
= 362 17
imp 363 89
all 364
imp 365 89
= 59 112
imp 367 89
all 368
imp 369 89
= 1 51
imp 371 89
= 1 17
imp 372 373
imp 370 374
all 375
imp 376 89
imp 366 377
imp 378 89
s 6
+ 380 1
s 168
* 382 112
s 383
= 381 384
imp 385 89
all 386
imp 387 89
* 1 384
+ 389 6
= 127 390
imp 391 89
all 392
imp 393 89
imp 394 89
imp 388 395
imp 396 89
imp 379 397
imp 379 89
= 7 384
imp 400 89
all 401
imp 402 89
+ 389 5
= 127 404
imp 405 89
all 406
imp 407 89
imp 408 89
imp 403 409
imp 410 89
imp 399 411
imp 412 89
imp 398 413
imp 414 89
imp 292 415
imp 360 416
all 417
all 418
+ 246 1
= 420 343
imp 421 89
all 422
imp 423 89
+ 348 112
= 17 425
imp 426 89
all 427
imp 428 89
imp 429 89
imp 424 430
imp 431 89
imp 432 89
imp 419 433
imp 434 89
imp 435 89
imp 356 436
imp 437 89
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 191
all 445
= 341 6
imp 447 89
all 448
imp 449 89
all 450
= 264 17
imp 452 89
all 453
imp 454 89
imp 455 89
imp 263 456
imp 457 89
imp 458 89
all 459
imp 460 89
all 461
all 462
imp 301 292
all 464
all 465
all 466
all 467
imp 292 89
all 469
imp 470 89
all 471
all 472
all 473
v n6
s 475
= 169 476
imp 477 89
all 478
imp 479 89
imp 480 416
all 481
all 482
s 223
* 484 5
s 485
= 420 486
imp 487 89
all 488
imp 489 89
* 1 486
+ 491 112
= 17 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 490 497
imp 498 89
imp 499 89
imp 483 500
imp 501 89
imp 502 89
imp 356 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
v n7
= 169 512
imp 513 89
all 514
imp 515 89
imp 516 416
all 517
all 518
* 226 5
s 520
= 420 521
imp 522 89
all 523
imp 524 89
* 1 521
+ 526 112
= 17 527
imp 528 89
all 529
imp 530 89
imp 531 89
imp 525 532
imp 533 89
imp 534 89
imp 519 535
imp 536 89
imp 537 89
imp 356 538
imp 539 89
imp 540 89
all 541
imp 542 89
imp 543 89
all 544
imp 545 89
= 362 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
= 1 112
imp 372 555
imp 554 556
all 557
imp 558 89
imp 550 559
imp 560 89
imp 561 194
imp 561 89
imp 563 104
imp 564 89
imp 562 565
imp 566 89
imp 567 89
imp 546 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 511 573
all 574
all 575
= 224 521
imp 577 89
all 578
imp 579 89
+ 526 127
= 17 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 580 586
imp 587 89
imp 588 89
imp 519 589
imp 590 89
imp 591 89
imp 356 592
imp 593 89
imp 594 89
all 595
imp 596 89
imp 597 89
all 598
imp 599 89
imp 546 104
imp 600 601
all 602
all 603
all 604
= 341 17
imp 606 89
all 607
imp 608 89
= 341 5
imp 610 89
all 611
imp 612 89
= 341 69
imp 614 89
all 615
imp 616 89
imp 613 617
imp 609 618
all 619
all 620
* 112 1
= 622 17
imp 623 89
all 624
imp 625 89
= 622 69
imp 627 89
all 628
imp 629 89
imp 626 630
all 631
all 632
all 633
imp 173 108
all 635
all 636
= 25 69
imp 638 89
all 639
imp 640 89
imp 613 641
all 642
all 643
= 8 112
imp 645 89
all 646
imp 647 89
= 59 17
imp 649 89
all 650
imp 651 89
imp 648 652
imp 613 653
all 654
imp 121 89
imp 655 656
imp 657 89
imp 658 89
imp 613 659
imp 660 89
imp 661 89
all 662
imp 663 89
all 664
all 665
imp 613 197
all 667
* 5 5
* 5 669
s 670
= 58 671
imp 672 89
all 673
imp 674 89
imp 613 675
all 676
* 112 17
* 678 59
* 148 70
= 679 680
all 681
all 682
all 683
all 684
= 341 127
imp 686 89
all 687
imp 688 89
= 8 127
imp 690 89
all 691
imp 692 89
= 59 225
imp 694 89
all 695
imp 696 89
imp 693 697
imp 613 698
all 699
= 25 112
imp 701 89
all 702
imp 703 89
* 168 225
s 705
* 706 5
* 246 225
s 708
* 709 1
s 710
= 707 711
imp 712 89
all 713
imp 714 89
imp 715 89
all 716
imp 717 89
imp 219 718
imp 704 719
imp 700 720
imp 689 721
all 722
all 723
all 724
all 725
s 70
* 5 727
+ 728 1
* 17 729
s 730
s 69
* 732 727
= 731 733
all 734
all 735
all 736
imp 204 370
imp 613 738
all 739
= 7 112
imp 741 89
all 742
imp 743 89
* 6 127
s 745
* 746 1
* 308 17
s 748
= 747 749
imp 750 89
all 751
imp 752 89
imp 744 753
all 754
imp 755 89
all 756
imp 757 89
imp 740 758
imp 609 759
all 760
all 761
s 251
+ 678 5
* 763 764
+ 17 765
* 1 764
+ 767 17
* 768 246
+ 769 5
= 766 770
all 771
all 772
all 773
all 774
* 308 1
= 776 5
imp 777 89
all 778
imp 779 89
+ 225 5
= 781 314
imp 782 89
all 783
imp 784 89
imp 785 89
imp 312 786
imp 787 89
imp 780 788
imp 321 789
all 790
all 791
all 792
all 793
all 794
= 341 112
imp 796 89
all 797
imp 798 89
imp 648 554
imp 613 800
all 801
= 5 314
imp 803 89
all 804
imp 805 89
imp 806 89
imp 312 807
imp 808 89
= 169 225
imp 810 89
all 811
imp 812 89
* 168 475
s 814
= 7 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 5
= 512 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
= 112 821
imp 829 89
all 830
imp 831 89
imp 832 89
imp 819 833
imp 834 89
imp 828 835
imp 813 836
all 837
all 838
imp 839 89
imp 809 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 648 845
imp 802 846
imp 799 847
all 848
all 849
all 850
all 851
imp 292 693
all 853
all 854
all 855
all 856
= 128 5
imp 858 89
all 859
imp 860 89
* 168 127
s 862
= 7 863
imp 864 89
all 865
imp 866 89
* 1 863
+ 868 5
= 112 869
imp 870 89
all 871
imp 872 89
imp 873 89
imp 867 874
imp 875 89
imp 828 876
imp 813 877
all 878
all 879
imp 880 89
all 881
imp 882 89
imp 861 883
imp 655 884
imp 613 885
all 886
all 887
all 888
all 889
s 231
= 420 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 112
= 17 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
= 169 475
imp 905 89
all 906
imp 907 89
* 168 512
s 909
= 7 910
imp 911 89
all 912
imp 913 89
v n8
* 1 910
+ 916 5
= 915 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 914 922
imp 923 89
imp 924 292
imp 908 925
all 926
all 927
imp 928 89
imp 904 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
all 937
all 938
all 939
all 940
* 168 915
s 942
= 7 943
imp 944 89
all 945
imp 946 89
v n9
* 1 943
+ 949 5
= 948 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 947 955
imp 956 89
imp 957 828
imp 813 958
all 959
all 960
= 169 112
imp 962 89
all 963
imp 964 89
= 225 869
imp 966 89
all 967
imp 968 89
imp 969 89
imp 867 970
imp 971 89
imp 972 828
imp 965 973
imp 961 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
imp 908 416
all 983
all 984
imp 904 89
imp 985 986
imp 987 89
imp 988 89
imp 356 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 399 511
imp 997 998
all 999
all 1000
imp 356 89
imp 419 1002
imp 1003 89
imp 1004 89
imp 356 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
= 169 361
imp 1014 89
all 1015
imp 1016 89
imp 1017 416
all 1018
all 1019
s 361
* 1021 5
s 1022
= 341 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 0
= 17 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
imp 1036 89
imp 1020 1037
imp 1038 89
imp 1039 89
imp 356 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
= 420 1023
imp 1049 89
all 1050
imp 1051 89
+ 1028 112
= 17 1053
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1052 1058
imp 1059 89
imp 1060 89
imp 1020 1061
imp 1062 89
imp 1063 89
imp 356 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
= 224 1023
imp 1073 89
all 1074
imp 1075 89
+ 1028 127
= 17 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1076 1082
imp 1083 89
imp 1084 89
imp 1020 1085
imp 1086 89
imp 1087 89
imp 356 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1072 104
imp 1096 1097
all 1098
hyp
spec 604 361 1100
spec 1099 1 1101
spec 1098 0 1102
mp 1072 1103 1100
= 362 51
imp 1105 89
all 1106
imp 1107 89
= 59 51
imp 1109 89
all 1110
imp 1111 89
imp 372 371
imp 1112 1113
all 1114
imp 1115 89
imp 1108 1116
imp 1117 89
imp 1118 89
= 169 51
imp 1120 89
all 1121
imp 1122 89
imp 1123 416
all 1124
all 1125
* 361 5
s 1127
= 341 1128
imp 1129 89
all 1130
imp 1131 89
* 1 1128
+ 1133 0
= 17 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1132 1139
imp 1140 89
imp 1141 89
imp 1126 1142
imp 1143 89
imp 1144 89
imp 356 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
= 420 1128
imp 1154 89
all 1155
imp 1156 89
+ 1133 112
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1157 1163
imp 1164 89
imp 1165 89
imp 1126 1166
imp 1167 89
imp 1168 89
imp 356 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1119 1072
imp 1177 1178
spec 1000 51 1100
spec 1179 0 1180
= 362 0
imp 1182 89
all 1183
imp 1184 89
= 59 0
imp 1186 89
all 1187
imp 1188 89
imp 372 191
imp 1189 1190
all 1191
imp 1192 89
imp 1185 1193
imp 1194 89
imp 1195 89
imp 1196 1177
imp 444 1197
spec 1000 0 1100
spec 1198 0 1199
mp 1013 1200 1100
spec 181 51 1100
= 2 51
imp 1203 89
all 1204
imp 1205 89
= 362 5
imp 1207 89
all 1208
imp 1209 89
imp 97 1210
imp 1185 1211
imp 108 1210
imp 366 1213
all 1214
spec 125 361 1100
spec 1215 0 1216
spec 1212 51 1217
mp 1185 1100 1100
intro 1219
intro 1220
mp 1194 1100 1221
intro 1222
dne 1223
mp 1185 1218 1224
spec 97 51 1100
mp 1206 1225 1226
mp 1108 1202 1227
intro 1228
mp 1196 1201 1229
mp 1153 1181 1230
mp 1108 1100 1100
intro 1232
intro 1233
mp 1117 1100 1234
intro 1235
dne 1236
mp 1108 1202 1237
intro 1238
mp 1119 1231 1239
mp 1048 1104 1240
intro 1241
gen 1242
intro 1243
= 0 349
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 347 1249
imp 1250 89
= 0 285
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 283 1256
imp 1257 89
= 0 390
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 388 1263
imp 1264 89
imp 379 1265
= 0 404
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
imp 403 1271
imp 1272 89
imp 399 1273
imp 1274 89
imp 1266 1275
imp 1276 89
imp 1258 1277
imp 360 1278
all 1279
all 1280
imp 1251 89
imp 1281 1282
imp 1283 89
imp 1284 89
imp 1251 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
spec 1011 0 1100
* 51 0
s 1292
= 341 1293
imp 1294 89
all 1295
imp 1296 89
* 1 1293
+ 1298 0
= 0 1299
imp 1300 89
all 1301
imp 1302 89
imp 1303 89
imp 1297 1304
imp 1305 89
* 168 0
s 1307
= 7 1308
imp 1309 89
all 1310
imp 1311 89
* 1 1308
+ 1313 5
= 0 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1312 1319
imp 1320 89
* 382 0
s 1322
= 381 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 6
= 0 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 379 1336
= 7 1323
imp 1338 89
all 1339
imp 1340 89
+ 1328 5
= 0 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 399 1349
imp 1350 89
imp 1337 1351
imp 1352 89
imp 1321 1353
imp 360 1354
all 1355
all 1356
imp 1306 89
imp 1357 1358
imp 1359 89
imp 1360 89
imp 1306 1361
imp 1362 89
spec 1288 0 1100
+ 51 0
= 1365 1293
spec 1295 0 1100
= 1365 1
= 1 1293
= 1293 193
mul0 51
law 1371
refl 1293
law 1373
subst 1370 1292 0 1372 1374
subst 1369 1293 51 1375 1374
add0 51
law 1377
subst 1368 51 1293 1376 1378
mp 1366 1367 1379
intro 1380
mp 1297 1100 1381
* 0 1293
+ 1383 0
= 0 1384
spec 1301 0 1100
= 1 1384
= 1384 1
+ 0 0
add0 0
law 1390
+ 1 0
= 1384 1392
= 1383 1
* 0 51
spec 49 51 1100
= 1383 48
refl 1383
law 1398
subst 1397 1293 51 1375 1399
subst 1394 1395 0 1396 1400
refl 1384
law 1402
subst 1393 1383 0 1401 1403
subst 1388 1389 0 1391 1404
subst 1387 1384 0 1405 1403
mp 1385 1386 1406
intro 1407
mp 1303 1382 1408
intro 1409
mp 1306 1100 1410
= 169 17
imp 1412 89
all 1413
imp 1414 89
spec 181 5 1100
= 2 17
imp 1417 89
all 1418
imp 1419 89
= 420 0
imp 1421 89
all 1422
imp 1423 89
= 420 5
imp 1425 89
all 1426
imp 1427 89
imp 97 1428
imp 1424 1429
= 224 17
imp 1431 89
all 1432
imp 1433 89
= 224 5
imp 1435 89
all 1436
imp 1437 89
imp 108 1438
imp 1434 1439
all 1440
spec 125 6 1100
spec 1441 0 1442
spec 1430 5 1443
mp 360 1444 1100
spec 97 5 1100
mp 1420 1445 1446
mp 1415 1416 1447
intro 1448
dne 1449
intro 1450
intro 1451
gen 1452
gen 1453
mp 1357 1100 1454
mp 1306 1455 1410
intro 1456
mp 1360 1411 1457
intro 1458
mp 1363 1364 1459
intro 1460
mp 1290 1291 1461
intro 1462
mp 1013 1244 1463
intro 1464
s 512
= 169 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 416
all 1471
all 1472
s 226
* 1474 5
s 1475
= 224 1476
imp 1477 89
all 1478
imp 1479 89
* 1 1476
+ 1481 127
= 17 1482
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
imp 1480 1487
imp 1488 89
imp 1489 89
imp 1473 1490
imp 1491 89
imp 1492 89
imp 356 1493
imp 1494 89
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
s 915
= 169 1502
imp 1503 89
all 1504
imp 1505 89
imp 1506 416
all 1507
all 1508
+ 226 1
s 476
* 1511 5
s 1512
= 1510 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 225
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1509 1527
imp 1528 89
imp 1529 89
imp 356 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
= 7 706
imp 1539 89
all 1540
imp 1541 89
* 1 706
+ 1543 5
= 475 1544
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
imp 1542 1549
imp 1550 89
imp 1551 292
imp 1506 1552
all 1553
all 1554
imp 1555 89
imp 1526 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
s 1466
* 1564 5
s 1565
= 420 1566
imp 1567 89
all 1568
imp 1569 89
* 1 1566
+ 1571 112
= 17 1572
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
imp 1570 1577
imp 1578 89
s 948
= 169 1580
imp 1581 89
all 1582
imp 1583 89
imp 828 292
imp 1584 1585
all 1586
all 1587
imp 1588 89
imp 1579 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
= 948 917
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 914 1602
imp 1603 89
imp 1604 292
imp 908 1605
all 1606
all 1607
imp 1608 89
imp 904 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
all 1617
all 1618
spec 940 5 1100
spec 1619 1 1620
spec 938 246 1621
spec 1597 17 1622
imp 1584 416
all 1624
all 1625
+ 476 1
= 1627 1566
imp 1628 89
all 1629
imp 1630 89
+ 1571 475
= 17 1632
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
imp 1631 1637
imp 1638 89
imp 1639 89
imp 1626 1640
imp 1641 89
imp 1642 89
imp 356 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
v n10
s 1652
= 169 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 416
all 1658
all 1659
+ 1466 1
s 1502
* 1662 5
s 1663
= 1661 1664
imp 1665 89
all 1666
imp 1667 89
* 1 1664
+ 1669 512
= 17 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
imp 1668 1675
imp 1676 89
imp 1677 89
imp 1660 1678
imp 1679 89
imp 1680 89
imp 356 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
= 362 475
imp 1690 89
all 1691
imp 1692 89
= 59 512
imp 1694 89
all 1695
imp 1696 89
= 1 475
imp 372 1698
imp 1697 1699
all 1700
imp 1701 89
imp 1693 1702
imp 1703 89
+ 1474 1
= 1705 1513
imp 1706 89
all 1707
imp 1708 89
+ 1518 226
= 17 1710
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
imp 1709 1715
imp 1716 89
imp 1704 1717
imp 1704 89
imp 1719 1526
imp 1720 89
imp 1718 1721
imp 1722 89
= 112 349
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
imp 347 1728
imp 1729 89
= 225 285
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 283 1735
imp 1736 89
= 225 390
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
imp 388 1742
imp 1743 89
imp 379 1744
= 225 404
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 403 1750
imp 1751 89
imp 399 1752
imp 1753 89
imp 1745 1754
imp 1755 89
imp 1737 1756
imp 1584 1757
all 1758
all 1759
= 112 1632
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
imp 1631 1765
imp 1766 89
imp 1767 89
imp 1760 1768
imp 1769 89
imp 1770 89
imp 1730 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
spec 1687 5 1100
spec 1774 1 1100
* 51 112
s 1779
= 341 1780
imp 1781 89
all 1782
imp 1783 89
* 1 1780
+ 1785 0
= 127 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1784 1791
imp 1792 89
= 341 476
imp 1794 89
all 1795
imp 1796 89
= 341 1466
imp 1798 89
all 1799
imp 1800 89
* 51 127
s 1802
= 7 1803
imp 1804 89
all 1805
imp 1806 89
* 1 1803
+ 1808 5
= 225 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1807 1814
imp 1815 89
* 51 17
s 1817
= 7 1818
imp 1819 89
all 1820
imp 1821 89
* 1 1818
+ 1823 5
= 112 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
imp 1822 1829
imp 1830 89
imp 1816 1831
imp 1801 1832
spec 1554 0 1100
spec 1833 0 1834
spec 450 225 1100
mp 1797 1835 1836
mp 1793 1837 1100
mp 356 1100 1838
= 5 512
imp 1840 89
= 169 915
imp 1842 89
all 1843
imp 1844 89
* 382 225
s 1846
= 381 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 6
= 475 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
+ 382 1
= 1861 1502
imp 1862 89
all 1863
imp 1864 89
s 246
+ 1866 1
= 1867 1580
imp 1868 89
all 1869
imp 1870 89
* 1866 475
s 1872
= 7 1873
imp 1874 89
all 1875
imp 1876 89
* 1 1873
+ 1878 5
= 512 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1877 1884
imp 1885 89
* 1866 127
s 1887
= 7 1888
imp 1889 89
all 1890
imp 1891 89
* 1 1888
+ 1893 5
= 225 1894
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1892 1899
imp 1900 89
imp 1886 1901
imp 1871 1902
imp 924 1551
imp 1657 1904
all 1905
spec 1906 6 1100
spec 1903 193 1907
= 1867 6
imp 1909 89
all 1910
imp 1911 89
imp 1428 1912
spec 175 6 1100
spec 1913 512 1914
mp 1845 1915 1100
mp 1865 1908 1916
imp 379 1860
= 7 1847
imp 1919 89
all 1920
imp 1921 89
+ 1852 5
= 475 1923
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
imp 1922 1928
imp 1929 89
imp 399 1930
imp 1931 89
imp 1918 1932
= 420 948
imp 1934 89
all 1935
imp 1936 89
* 246 475
s 1938
= 7 1939
imp 1940 89
all 1941
imp 1942 89
* 1 1939
+ 1944 5
= 512 1945
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
imp 1943 1950
imp 1951 89
= 381 1873
imp 1953 89
all 1954
imp 1955 89
+ 1878 6
= 512 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
imp 561 1964
imp 563 1886
imp 1966 89
imp 1965 1967
imp 1968 89
imp 1952 1969
imp 1937 1970
= 169 1652
imp 1972 89
all 1973
imp 1974 89
* 382 512
s 1976
= 381 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 6
= 915 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
imp 379 1990
= 7 1977
imp 1992 89
all 1993
imp 1994 89
+ 1982 5
= 915 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1995 2001
imp 2002 89
imp 399 2003
imp 2004 89
imp 1991 2005
imp 2006 89
imp 924 2007
imp 1975 2008
all 2009
spec 2010 5 1100
spec 1971 1 2011
mp 1845 2012 1100
all 1906
v n11
s 2015
= 169 2016
imp 2017 89
all 2018
imp 2019 89
imp 2020 958
all 2021
all 2022
= 420 1580
imp 2024 89
all 2025
imp 2026 89
imp 333 1952
imp 2027 2028
imp 2023 2029
v n12
s 2031
= 169 2032
imp 2033 89
all 2034
imp 2035 89
* 168 948
s 2037
= 7 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 5
= 1652 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 924
imp 2036 2052
all 2053
all 2054
imp 1551 924
imp 1657 2056
imp 2055 2057
all 2058
* 168 1652
s 2060
= 7 2061
imp 2062 89
all 2063
imp 2064 89
* 1 2061
+ 2066 5
= 2015 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
imp 2074 957
imp 813 2075
all 2076
all 2077
imp 828 957
imp 965 2079
imp 2078 2080
all 2081
all 2082
* 168 2015
s 2084
= 7 2085
imp 2086 89
all 2087
imp 2088 89
* 1 2085
+ 2090 5
= 2031 2091
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
imp 2089 2096
imp 2097 89
= 1652 821
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 819 2103
imp 2104 89
imp 2098 2105
imp 813 2106
all 2107
all 2108
= 915 869
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 867 2114
imp 2115 89
imp 2116 2051
imp 965 2117
imp 2109 2118
all 2119
all 2120
all 2121
* 168 2031
s 2123
= 7 2124
imp 2125 89
all 2126
imp 2127 89
v n13
* 1 2124
+ 2130 5
= 2129 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2128 2136
imp 2137 89
imp 2138 828
imp 813 2139
all 2140
all 2141
imp 972 2074
imp 965 2143
imp 2142 2144
all 2145
all 2146
all 2147
all 2148
v n14
= 2150 950
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 947 2155
imp 2156 89
imp 2157 828
imp 813 2158
all 2159
all 2160
= 2031 821
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 819 2166
imp 2167 89
imp 972 2168
imp 965 2169
imp 2161 2170
all 2171
all 2172
all 2173
all 2174
all 2175
spec 981 225 1100
spec 2176 127 2177
spec 2149 112 2178
spec 2122 17 2179
spec 2083 1466 2180
spec 2059 5 2181
spec 2030 1 2182
mp 2014 2183 1100
mp 1506 2184 1100
mp 292 2185 1100
mp 1551 2013 2186
mp 1918 1100 1100
intro 2188
intro 2189
mp 1933 2187 2190
intro 2191
dne 2192
mp 379 2193 1100
mp 1860 1917 2194
intro 2195
mp 398 1100 2196
spec 1903 1 1907
mp 1865 2198 1916
mp 1931 1100 1100
intro 2200
intro 2201
mp 1933 2187 2202
intro 2203
dne 2204
mp 399 2205 1100
mp 1930 2199 2206
intro 2207
mp 412 2197 2208
intro 2209
intro 2210
= 25 915
imp 2212 89
all 2213
imp 2214 89
= 17 1
imp 2216 89
imp 2217 1428
imp 121 2218
spec 210 5 1100
spec 2219 512 2220
= 420 6
imp 2222 89
all 2223
imp 2224 89
imp 2225 121
spec 636 5 1100
spec 2226 512 2227
mp 1506 2228 1100
mp 2215 2221 2229
mp 1841 2230 1100
mp 1845 2211 2231
mp 415 1100 2232
intro 2233
= 1 5
imp 372 2235
imp 652 2236
all 2237
imp 2238 89
imp 1210 2239
imp 2240 89
* 380 127
s 2242
= 1861 2243
imp 2244 89
all 2245
imp 2246 89
* 1 2243
+ 2248 168
= 225 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2247 2254
imp 2255 89
imp 2241 2256
imp 2241 89
= 169 2243
imp 2259 89
all 2260
imp 2261 89
+ 2248 17
= 225 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
imp 2262 2268
imp 2269 89
imp 2258 2270
imp 2271 89
imp 2257 2272
imp 2273 89
refl 5
law 2275
subst 373 5 512 1100 2276
= 362 948
imp 2278 89
all 2279
imp 2280 89
= 59 1652
imp 2282 89
all 2283
imp 2284 89
= 1 948
imp 372 2286
imp 2285 2287
all 2288
imp 2289 89
imp 2281 2290
imp 2291 89
s 1580
* 2293 127
s 2294
= 381 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 6
= 225 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
imp 2292 2308
imp 2292 89
= 7 2295
imp 2311 89
all 2312
imp 2313 89
+ 2300 5
= 225 2315
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
imp 2314 2320
imp 2321 89
imp 2310 2322
imp 2323 89
imp 2309 2324
imp 2325 89
* 1502 112
s 2327
= 7 2328
imp 2329 89
all 2330
imp 2331 89
* 1 2328
+ 2333 5
= 127 2334
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
imp 2332 2339
imp 2340 89
= 1661 2328
imp 2342 89
all 2343
imp 2344 89
+ 2333 512
= 127 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
+ 1502 1
* 1580 127
s 2355
= 2354 2356
imp 2357 89
all 2358
imp 2359 89
* 1 2356
+ 2361 915
= 225 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
imp 2360 2367
imp 2368 89
= 7 2356
imp 2370 89
all 2371
imp 2372 89
+ 2361 5
= 225 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2373 2379
imp 2380 89
= 512 1
imp 2381 2382
imp 2369 2383
* 1653 225
s 2385
= 169 2386
imp 2387 89
all 2388
imp 2389 89
* 1 2386
+ 2391 17
= 475 2392
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
imp 2390 2397
imp 2398 89
= 7 2386
imp 2400 89
all 2401
imp 2402 89
+ 2391 5
= 475 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2403 2409
imp 2410 89
imp 2411 104
imp 2399 2412
all 2413
= 169 1939
imp 2415 89
all 2416
imp 2417 89
+ 1944 17
= 512 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2418 2424
imp 2425 89
imp 1952 104
imp 2426 2427
all 2428
all 2429
= 915 314
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 312 2435
imp 2436 89
= 915 326
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 325 2442
imp 2443 89
imp 2444 104
imp 2437 2445
all 2446
all 2447
all 2448
spec 339 112 1100
spec 2449 17 2450
spec 2430 512 2451
spec 2414 475 2452
spec 2384 1 2453
* 1502 225
s 2455
= 1661 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 512
= 475 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
= 2354 1502
imp 2470 89
all 2471
imp 2472 89
+ 1580 1
= 2474 1580
imp 2475 89
all 2476
imp 2477 89
* 1580 475
s 2479
= 7 2480
imp 2481 89
all 2482
imp 2483 89
* 1 2480
+ 2485 5
= 512 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2484 2491
imp 2492 89
imp 2493 2381
imp 2478 2494
spec 1906 512 1100
spec 2495 475 2496
spec 92 1466 1100
mp 2473 2497 2498
mp 2469 2499 1100
mp 2353 2454 2500
= 169 746
imp 2502 89
all 2503
imp 2504 89
* 1 746
+ 2506 17
= 225 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
subst 2514 5 512 1100 1100
mp 2341 2501 2515
subst 2326 475 1 2516 1100
subst 2274 512 5 2277 2517
mp 415 1100 2518
intro 2519
mp 1841 2234 2520
intro 2521
dne 2522
intro 2523
intro 2524
gen 2525
gen 2526
mp 1509 1100 2527
mp 1526 2528 1100
intro 2529
mp 1529 1839 2530
intro 2531
mp 1532 1778 2532
intro 2533
mp 1776 1777 2534
intro 2535
intro 2536
mp 1704 1100 1100
intro 2538
dne 2539
intro 2540
mp 1718 1100 2541
intro 1100
mp 1720 2542 2543
intro 2544
mp 1723 2537 2545
intro 2546
mp 1555 1100 1100
intro 2548
intro 2549
mp 1557 1100 2550
intro 2551
dne 2552
mp 1555 2547 2553
intro 2554
mp 1526 1100 1100
intro 2556
intro 2557
mp 1557 1100 2558
intro 2559
dne 2560
mp 1526 2555 2561
intro 2562
mp 1558 2563 1100
mp 1689 1100 2564
intro 2565
gen 2566
mp 1560 1100 2567
intro 2568
dne 2569
mp 1651 1100 2570
intro 2571
gen 2572
mp 1563 1623 2573
intro 2574
dne 2575
intro 2576
mp 904 1100 1100
intro 2578
intro 2579
mp 987 1100 2580
intro 2581
dne 2582
mp 904 2577 2583
intro 2584
mp 985 1100 1100
intro 2586
intro 2587
mp 987 1100 2588
intro 2589
dne 2590
mp 985 2585 2591
intro 2592
mp 988 1100 1100
intro 2594
intro 2595
mp 990 1100 2596
intro 2597
dne 2598
mp 988 2593 2599
intro 2600
mp 356 1100 1100
intro 2602
intro 2603
mp 990 1100 2604
intro 2605
dne 2606
mp 356 2601 2607
intro 2608
mp 991 2609 1100
mp 1538 1100 2610
intro 2611
gen 2612
mp 993 1100 2613
intro 2614
dne 2615
mp 1501 1100 2616
intro 2617
gen 2618
mp 996 1100 2619
intro 2620
dne 2621
intro 2622
intro 2623
gen 2624
gen 2625
mp 1001 1465 2626
intro 2627
* 246 512
s 2629
= 7 2630
imp 2631 89
all 2632
imp 2633 89
* 1 2630
+ 2635 5
= 915 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
imp 2634 2641
imp 2642 89
imp 2643 89
all 2644
imp 957 89
all 2646
imp 2647 89
= 1652 285
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 283 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
all 2658
spec 473 475 1100
spec 2659 225 2660
spec 2648 5 2661
= 169 2630
imp 2663 89
all 2664
imp 2665 89
+ 2635 17
= 915 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2666 2672
imp 2673 89
* 223 915
s 2675
= 7 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 5
= 948 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
= 169 709
imp 2690 89
all 2691
imp 2692 89
* 1 709
+ 2694 17
= 475 2695
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
imp 2693 2700
imp 2701 89
= 7 709
imp 2703 89
all 2704
imp 2705 89
+ 2694 5
= 475 2707
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
imp 2706 2712
imp 2713 89
* 223 475
s 2715
= 169 2716
imp 2717 89
all 2718
imp 2719 89
* 1 2716
+ 2721 17
= 512 2722
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
imp 2720 2727
imp 2728 89
= 7 2716
imp 2730 89
all 2731
imp 2732 89
+ 2721 5
= 512 2734
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
imp 2733 2739
imp 2740 89
imp 2741 104
imp 2729 2742
* 226 512
s 2744
= 169 2745
imp 2746 89
all 2747
imp 2748 89
* 1 2745
+ 2750 17
= 915 2751
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 2749 2756
imp 2757 89
= 7 2745
imp 2759 89
all 2760
imp 2761 89
+ 2750 5
= 915 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
imp 2762 2768
imp 2769 89
imp 2770 104
imp 2758 2771
all 2772
* 246 915
s 2774
= 169 2775
imp 2776 89
all 2777
imp 2778 89
* 1 2775
+ 2780 17
= 948 2781
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
imp 2779 2786
imp 2787 89
= 7 2775
imp 2789 89
all 2790
imp 2791 89
+ 2780 5
= 948 2793
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2792 2798
imp 2799 89
imp 2800 104
imp 2788 2801
all 2802
all 2803
= 1652 314
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 312 2809
imp 2810 89
= 1652 326
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 325 2816
imp 2817 89
imp 2818 104
imp 2811 2819
all 2820
all 2821
all 2822
spec 339 225 1100
spec 2823 127 2824
spec 2804 17 2825
spec 2773 1 2826
spec 2743 5 2827
= 420 127
imp 2829 89
all 2830
imp 2831 89
= 224 225
imp 2833 89
all 2834
imp 2835 89
imp 2689 2741
imp 2836 2837
imp 908 2052
all 2839
spec 2840 17 1100
spec 2838 1 2841
mp 2832 2842 1100
mp 2643 2843 1100
mp 2714 2828 2844
mp 2702 2845 1100
subst 2689 1 5 2846 1100
mp 2674 1100 2847
intro 2848
gen 2849
mp 2645 2662 2850
intro 2851
dne 2852
intro 2853
intro 2854
intro 2855
gen 2856
gen 2857
gen 2858
gen 2859
gen 2860
gen 2861
gen 2862
mp 982 2628 2863
intro 2864
imp 693 652
imp 613 2866
all 2867
+ 225 17
+ 2869 1
= 2870 5
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
imp 2877 89
imp 613 2878
imp 2879 89
imp 2880 89
all 2881
+ 475 112
+ 2883 1
= 2884 5
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
imp 655 2889
imp 2890 89
imp 2891 89
imp 613 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
spec 665 113 1100
spec 2897 5 2898
imp 957 292
imp 516 2900
all 2901
all 2902
imp 2903 89
imp 588 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 89
all 2910
imp 2911 89
imp 924 876
imp 908 2913
all 2914
all 2915
imp 2916 89
all 2917
+ 225 1
= 2919 5
imp 2920 89
all 2921
imp 2922 89
= 8 225
imp 2924 89
all 2925
imp 2926 89
imp 2927 652
imp 613 2928
all 2929
+ 475 1
= 2931 5
imp 2932 89
all 2933
imp 2934 89
imp 957 876
imp 516 2936
all 2937
all 2938
imp 2939 89
all 2940
imp 2941 89
imp 2935 2942
imp 2930 2943
imp 613 2944
+ 512 1
= 2946 5
imp 2947 89
all 2948
imp 2949 89
imp 2051 876
imp 813 2951
all 2952
all 2953
imp 2954 89
all 2955
imp 2956 89
imp 2950 2957
imp 655 2958
imp 613 2959
all 2960
+ 915 1
= 2962 5
imp 2963 89
all 2964
imp 2965 89
= 2015 821
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 819 2971
imp 2972 89
imp 2973 876
imp 813 2974
all 2975
all 2976
imp 2977 89
all 2978
imp 2979 89
imp 2966 2980
imp 655 2981
imp 613 2982
all 2983
all 2984
spec 889 127 1100
spec 2985 112 2986
spec 2961 17 2987
spec 2945 1 2988
mp 613 2989 1100
mp 2868 2990 1100
= 2919 2869
imp 2992 89
all 2993
imp 2994 89
= 2931 2883
imp 2996 89
all 2997
imp 2998 89
imp 2888 2935
imp 2999 3000
= 2946 17
imp 3002 89
all 3003
imp 3004 89
imp 108 2950
imp 3005 3006
all 3007
+ 127 5
spec 125 127 1100
spec 3008 3009 3010
spec 3001 1 3011
= 3009 3009
spec 2993 5 1100
refl 3009
law 3015
mp 3013 3014 3016
intro 3017
mp 2995 3012 3018
mp 2874 3019 1100
mp 2923 2991 3020
* 476 5
s 3022
= 1510 3023
imp 3024 89
all 3025
imp 3026 89
* 1 3023
+ 3028 225
= 17 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
imp 3027 3034
imp 3035 89
imp 2051 292
imp 1845 3037
all 3038
all 3039
imp 3040 89
imp 3036 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
* 226 112
s 3050
= 224 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 127
= 5 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
= 127 1544
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
imp 1542 3069
imp 3070 89
= 112 1544
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
imp 1542 3076
imp 3077 89
imp 3071 3078
imp 516 3079
all 3080
all 3081
imp 3082 89
imp 3064 3083
imp 3084 89
imp 3085 89
all 3086
imp 2927 370
imp 613 3088
all 3089
= 8 475
imp 3091 89
all 3092
imp 3093 89
imp 3094 554
imp 613 3095
all 3096
* 476 127
s 3098
= 169 3099
imp 3100 89
all 3101
imp 3102 89
* 1 3099
+ 3104 17
= 5 3105
imp 3106 89
all 3107
imp 3108 89
imp 3109 89
imp 3103 3110
imp 3111 89
= 225 821
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 819 3117
imp 3118 89
imp 3119 835
imp 1845 3120
all 3121
all 3122
imp 3123 89
imp 3112 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 648 3129
imp 3097 3130
imp 799 3131
imp 648 697
imp 613 3133
all 3134
= 5 2695
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 2693 3140
imp 3141 89
= 475 917
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 914 3147
imp 3148 89
= 112 917
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 914 3154
imp 3155 89
imp 3149 3156
imp 813 3157
all 3158
all 3159
imp 3160 89
imp 3142 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 693 3166
imp 3135 3167
imp 689 3168
all 3169
spec 851 1 1100
spec 850 5 3171
spec 3170 112 3172
spec 3132 17 3173
mp 609 3174 1100
mp 3090 3175 1100
= 2884 17
imp 3177 89
all 3178
imp 3179 89
= 113 2883
imp 3181 89
all 3182
imp 3183 89
+ 512 127
= 128 3185
imp 3186 89
all 3187
imp 3188 89
+ 3185 1
= 3190 5
imp 3191 89
all 3192
imp 3193 89
imp 3194 861
imp 3189 3195
= 2919 17
imp 3197 89
all 3198
imp 3199 89
imp 108 2923
imp 3200 3201
all 3202
spec 125 17 1100
spec 3203 2869 3204
spec 3196 5 3205
+ 17 225
= 3207 2869
spec 3182 225 1100
+ 1 112
= 113 3210
spec 15 17 1100
spec 3211 225 3212
mp 3208 3209 3213
intro 3214
mp 3184 3206 3215
mp 3180 3216 1100
mp 117 3176 3217
* 1466 5
s 3219
= 1627 3220
imp 3221 89
all 3222
imp 3223 89
* 1 3220
+ 3225 475
= 17 3226
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
imp 3224 3231
imp 3232 89
= 169 948
imp 3234 89
all 3235
imp 3236 89
imp 2074 292
imp 3237 3238
all 3239
all 3240
imp 3241 89
imp 3233 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
spec 3248 1 1100
imp 957 3078
imp 516 3252
all 3253
all 3254
imp 3255 89
imp 3064 3256
imp 3257 89
spec 3044 17 1100
mp 3064 1100 1100
= 420 915
imp 3261 89
all 3262
imp 3263 89
= 225 1945
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 1943 3269
imp 3270 89
= 127 1945
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 1943 3276
imp 3277 89
imp 3271 3278
imp 3264 3279
= 225 917
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 914 3285
imp 3286 89
imp 3149 3287
imp 3237 3288
all 3289
spec 3290 5 1100
spec 3280 1 3291
mp 516 3292 1100
* 246 948
s 3294
= 7 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 5
= 1652 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
imp 3308 3271
imp 3264 3309
imp 2074 3149
imp 3237 3311
all 3312
spec 3313 5 1100
spec 3310 1 3314
mp 516 3315 1100
mp 957 3316 1100
mp 3071 3293 3317
intro 3318
intro 3319
gen 3320
gen 3321
mp 3255 3260 3322
intro 3323
mp 3258 3259 3324
intro 3325
mp 3046 3251 3326
intro 3327
intro 3328
mp 3082 1100 1100
intro 3330
intro 3331
mp 3084 1100 3332
intro 3333
dne 3334
mp 3082 3329 3335
intro 3336
intro 3260
intro 3338
mp 3084 1100 3339
intro 3340
dne 3341
mp 3064 3337 3342
intro 3343
mp 3085 3344 1100
mp 3250 1100 3345
intro 3346
gen 3347
mp 3087 3218 3348
intro 3349
dne 3350
mp 3049 1100 3351
intro 3352
gen 3353
mp 2918 3021 3354
intro 3355
dne 3356
intro 3357
mp 2874 1100 1100
intro 3359
intro 3360
mp 2876 1100 3361
intro 3362
dne 3363
mp 2874 3358 3364
intro 3365
mp 2868 1100 1100
intro 3367
intro 3368
mp 2876 1100 3369
intro 3370
dne 3371
mp 2868 3366 3372
intro 3373
mp 2877 1100 1100
intro 3375
intro 3376
mp 2879 1100 3377
intro 3378
dne 3379
mp 2877 3374 3380
intro 3381
mp 613 1100 1100
intro 3383
intro 3384
mp 2879 1100 3385
intro 3386
dne 3387
mp 613 3382 3388
intro 3389
mp 2880 3390 1100
mp 2912 1100 3391
intro 3392
gen 3393
mp 2882 2899 3394
intro 3395
dne 3396
gen 3397
gen 3398
gen 3399
gen 3400
mp 941 2865 3401
intro 3402
= 169 127
imp 3404 89
all 3405
imp 3406 89
imp 924 3078
imp 3407 3408
all 3409
all 3410
imp 3411 89
all 3412
imp 3413 89
imp 648 3414
all 3415
= 25 17
imp 3417 89
all 3418
imp 3419 89
spec 3415 5 1100
spec 92 5 1100
mp 3420 3421 3422
intro 3423
= 169 223
imp 3425 89
all 3426
imp 3427 89
imp 3428 3408
all 3429
all 3430
imp 3431 89
all 3432
imp 3433 89
imp 744 3434
imp 3415 3435
all 3436
imp 360 877
all 3438
all 3439
imp 3440 89
all 3441
imp 3442 89
imp 1420 3443
ind 3415
imp 1551 1258
imp 360 3446
all 3447
all 3448
spec 3441 0 1100
mp 3449 3450 1454
intro 3451
intro 3452
mp 3444 3445 3453
mp 648 1100 1100
= 169 226
imp 3456 89
all 3457
imp 3458 89
imp 957 835
imp 3459 3460
all 3461
all 3462
imp 3463 89
all 3464
imp 3465 89
imp 1952 89
all 3467
imp 924 89
all 3469
imp 3470 89
= 948 285
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 283 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
all 3481
spec 473 225 1100
spec 3482 127 3483
spec 3471 5 3484
imp 2051 3156
imp 480 3486
all 3487
all 3488
imp 3489 89
all 3490
imp 3491 89
* 223 225
s 3493
= 169 3494
imp 3495 89
all 3496
imp 3497 89
* 1 3494
+ 3499 17
= 5 3500
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
imp 3498 3505
imp 3506 89
imp 3287 3156
imp 908 3508
all 3509
all 3510
imp 3511 89
imp 3507 3512
imp 3513 89
imp 3514 89
all 3515
= 341 225
imp 3517 89
all 3518
imp 3519 89
= 59 475
imp 3521 89
all 3522
imp 3523 89
imp 2927 3524
imp 613 3525
all 3526
* 226 475
s 3528
= 169 3529
imp 3530 89
all 3531
imp 3532 89
* 1 3529
+ 3534 17
= 5 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 3533 3540
imp 3541 89
= 475 950
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 947 3547
imp 3548 89
= 112 950
imp 3550 89
all 3551
imp 3552 89
imp 3553 89
imp 947 3554
imp 3555 89
imp 3549 3556
imp 516 3557
all 3558
all 3559
imp 3560 89
imp 3542 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 2927 3566
imp 3527 3567
imp 3520 3568
= 341 475
imp 3570 89
all 3571
imp 3572 89
imp 648 1697
imp 613 3574
all 3575
= 5 2667
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
imp 2666 3581
imp 3582 89
= 512 2044
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 2042 3588
imp 3589 89
= 112 2044
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 2042 3595
imp 3596 89
imp 3590 3597
imp 813 3598
all 3599
all 3600
imp 3601 89
imp 3583 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3094 3607
imp 3576 3608
imp 3573 3609
all 3610
= 915 821
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 819 3616
imp 3617 89
imp 3618 835
imp 813 3619
all 3620
all 3621
imp 3622 89
imp 809 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 648 3628
imp 802 3629
imp 799 3630
all 3631
all 3632
spec 851 5 1100
spec 3633 112 3634
spec 3611 17 3635
spec 3569 1 3636
mp 689 3637 1100
= 8 512
imp 3639 89
all 3640
imp 3641 89
imp 3642 3524
imp 613 3643
spec 3644 1 1100
mp 613 3645 1100
= 128 475
imp 3647 89
all 3648
imp 3649 89
= 25 225
imp 3651 89
all 3652
imp 3653 89
imp 2923 108
imp 3654 3655
spec 125 1 1100
spec 124 112 3657
spec 3656 225 3658
mp 693 3659 1100
mp 3650 3660 1100
mp 3094 3646 3661
intro 3662
intro 3663
gen 3664
mp 700 3638 3665
= 2946 127
imp 3667 89
all 3668
imp 3669 89
imp 2966 108
imp 2215 3671
spec 124 475 3657
spec 3672 112 3673
* 223 512
s 3675
= 7 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 5
= 915 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
= 8 915
imp 3690 89
all 3691
imp 3692 89
imp 3689 3693
= 8 948
imp 3695 89
all 3696
imp 3697 89
imp 957 3698
all 3699
= 8 1652
imp 3701 89
all 3702
imp 3703 89
imp 2655 3704
all 3705
all 3706
spec 856 475 1100
spec 3707 225 3708
spec 3700 17 3709
spec 3694 1 3710
mp 1952 3711 1100
mp 3642 3674 3712
mp 3670 3713 1100
mp 693 3666 3714
imp 2074 3556
imp 1470 3716
all 3717
all 3718
imp 3719 89
all 3720
imp 3721 89
spec 3720 1 1100
= 5 225
imp 3724 89
= 420 512
imp 3726 89
all 3727
imp 3728 89
= 475 2793
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 2792 3734
imp 3735 89
= 127 2793
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 2792 3741
imp 3742 89
imp 3736 3743
imp 3729 3744
= 225 2044
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
imp 2042 3750
imp 3751 89
imp 3590 3752
imp 1845 3753
all 3754
spec 3755 5 1100
spec 3745 1 3756
mp 908 3757 1100
* 246 1652
s 3759
= 7 3760
imp 3761 89
all 3762
imp 3763 89
* 1 3760
+ 3765 5
= 2015 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3764 3771
imp 3772 89
imp 3773 3736
imp 3729 3774
imp 2098 3590
imp 1845 3776
all 3777
spec 3778 5 1100
spec 3775 1 3779
mp 908 3780 1100
mp 2051 3781 1100
mp 3287 3758 3782
intro 3783
= 25 475
imp 3785 89
all 3786
imp 3787 89
spec 2219 225 2220
spec 2226 225 2227
mp 480 3790 1100
mp 3788 3789 3791
mp 3725 3792 1100
mp 908 3784 3793
mp 3156 1100 3794
intro 3795
* 6 915
s 3797
= 169 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 17
= 127 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
subst 373 5 225 1100 2276
* 476 948
s 3813
= 7 3814
imp 3815 89
all 3816
imp 3817 89
* 1 3814
+ 3819 5
= 1652 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3818 3825
imp 3826 89
* 1466 915
s 3828
= 7 3829
imp 3830 89
all 3831
imp 3832 89
* 1 3829
+ 3834 5
= 127 3835
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
imp 3833 3840
imp 3841 89
= 224 3814
imp 3843 89
all 3844
imp 3845 89
+ 3819 127
= 1652 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3846 3852
imp 3853 89
* 1466 1652
s 3855
= 1510 3856
imp 3857 89
all 3858
imp 3859 89
* 1 3856
+ 3861 225
= 2015 3862
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
imp 3860 3867
imp 3868 89
= 7 3856
imp 3870 89
all 3871
imp 3872 89
+ 3861 5
= 2015 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3873 3879
imp 3880 89
= 127 1
imp 3881 3882
imp 3869 3883
* 1502 2015
s 3885
= 169 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 17
= 2031 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
= 7 3886
imp 3900 89
all 3901
imp 3902 89
+ 3891 5
= 2031 3904
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
imp 3903 3909
imp 3910 89
imp 3911 104
imp 3899 3912
all 3913
* 246 2031
s 3915
= 169 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 17
= 2129 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
= 7 3916
imp 3930 89
all 3931
imp 3932 89
+ 3921 5
= 2129 3934
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
imp 3933 3939
imp 3940 89
imp 3941 104
imp 3929 3942
all 3943
all 3944
= 2150 314
imp 3946 89
all 3947
imp 3948 89
imp 3949 89
imp 312 3950
imp 3951 89
= 2150 326
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 325 3957
imp 3958 89
imp 3959 104
imp 3952 3960
all 3961
all 3962
all 3963
spec 339 948 1100
spec 3964 915 3965
spec 3945 225 3966
spec 3914 112 3967
spec 3884 1 3968
mp 3854 3969 1100
mp 3827 3970 1100
subst 3842 112 1 3971 1100
intro 3972
* 6 1652
s 3974
= 169 3975
imp 3976 89
all 3977
imp 3978 89
* 1 3975
+ 3980 17
= 2015 3981
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
imp 3979 3986
imp 3987 89
refl 225
law 3989
subst 1698 225 5 3812 3990
subst 3988 5 225 3991 1100
mp 3827 3973 3992
subst 3811 225 5 3812 3993
mp 3156 1100 3994
intro 3995
mp 3725 3796 3996
intro 3997
dne 3998
intro 3999
intro 4000
gen 4001
gen 4002
mp 3489 3723 4003
intro 4004
intro 4005
mp 3511 1100 1100
intro 4007
intro 4008
mp 3513 1100 4009
intro 4010
dne 4011
mp 3511 4006 4012
intro 4013
mp 3507 1100 1100
intro 4015
intro 4016
mp 3513 1100 4017
intro 4018
dne 4019
mp 3507 4014 4020
intro 4021
mp 3514 4022 1100
mp 3722 1100 4023
intro 4024
gen 4025
mp 3516 3715 4026
intro 4027
dne 4028
mp 3492 1100 4029
intro 4030
gen 4031
mp 3468 3485 4032
intro 4033
dne 4034
mp 3466 1100 4035
intro 4036
gen 4037
mp 3413 3455 4038
intro 4039
dne 4040
intro 4041
= 25 168
imp 4043 89
all 4044
imp 4045 89
imp 186 108
imp 4046 4047
spec 124 193 3657
spec 4048 17 4049
spec 102 1 1100
mp 102 4050 4051
mp 744 4052 1100
mp 648 4042 4053
intro 4054
intro 4055
gen 4056
mp 3437 3454 4057
mp 3416 3424 4058
intro 4059
intro 4060
intro 4061
gen 4062
gen 4063
gen 4064
gen 4065
mp 890 3403 4066
intro 4067
mp 289 1100 1100
intro 4069
intro 4070
mp 291 1100 4071
intro 4072
dne 4073
+ 5 284
= 4075 127
spec 3652 284 1100
* 5 308
+ 17 4078
= 4079 1
= 1 225
refl 127
law 4082
subst 4081 127 285 1100 4083
= 25 42
spec 15 5 1100
spec 4085 284 4086
subst 4080 285 127 4084 4087
mp 4076 4077 4088
intro 4089
mp 3654 1100 4090
intro 4091
gen 4092
mp 288 4074 4093
intro 4094
dne 4095
intro 4096
gen 4097
gen 4098
gen 4099
gen 4100
mp 857 4068 4101
intro 4102
= 7 127
imp 4104 89
all 4105
imp 4106 89
* 6 225
s 4108
* 4109 1
* 3494 17
s 4111
= 4110 4112
imp 4113 89
all 4114
imp 4115 89
imp 4107 4116
all 4117
imp 4118 89
all 4119
imp 204 697
imp 613 4121
all 4122
* 6 475
s 4124
* 4125 1
* 1939 17
s 4127
= 4126 4128
imp 4129 89
all 4130
imp 4131 89
imp 744 4132
all 4133
imp 4134 89
all 4135
imp 4136 89
imp 4123 4137
imp 689 4138
spec 761 17 1100
spec 4139 5 4140
mp 799 4141 1100
mp 802 4142 1100
= 420 3494
imp 4144 89
all 4145
imp 4146 89
+ 3499 112
= 5 4148
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 4147 4153
imp 4154 89
imp 924 3156
imp 908 4156
all 4157
all 4158
imp 4159 89
imp 4155 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
* 308 5
s 4166
* 307 225
+ 4168 17
* 4167 4169
+ 225 4170
= 4171 314
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
imp 312 4176
imp 4177 89
* 3529 112
s 4179
* 3528 512
+ 4181 127
* 4180 4182
+ 512 4183
= 4184 821
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 819 4189
imp 4190 89
imp 828 4191
imp 813 4192
all 4193
all 4194
imp 4195 89
imp 4178 4196
imp 4197 89
s 293
* 278 127
+ 4200 5
* 4199 4201
+ 127 4202
spec 4163 4203 1100
= 25 307
imp 4205 89
all 4206
imp 4207 89
imp 121 2225
spec 175 5 1100
spec 4209 278 4210
= 128 307
imp 4212 89
all 4213
imp 4214 89
= 25 127
imp 4216 89
all 4217
imp 4218 89
= 113 225
imp 4220 89
all 4221
imp 4222 89
imp 2923 121
imp 4223 4224
= 128 17
imp 4226 89
all 4227
imp 4228 89
imp 108 861
imp 4229 4230
all 4231
spec 125 5 1100
spec 4232 112 4233
spec 4225 278 4234
mp 4219 4235 1100
+ 1802 1
= 4237 307
imp 4238 89
all 4239
imp 4240 89
= 128 1802
imp 4242 89
all 4243
imp 4244 89
* 51 225
= 2919 4246
imp 4247 89
all 4248
imp 4249 89
+ 4246 1
= 4251 5
imp 4252 89
all 4253
imp 4254 89
imp 4255 2923
imp 4250 4256
= 2931 17
imp 4258 89
all 4259
imp 4260 89
imp 108 2935
imp 4261 4262
all 4263
spec 125 112 1100
spec 4264 1779 4265
spec 4257 278 4266
= 112 1779
imp 3882 2923
spec 110 112 1100
spec 4269 1779 4270
= 1 1802
spec 56 112 1100
refl 1779
law 4274
subst 4272 1779 112 4273 4275
mp 4268 4271 4276
mp 4245 4267 4277
= 128 127
imp 4279 89
all 4280
imp 4281 89
= 341 246
imp 4283 89
all 4284
imp 4285 89
= 341 223
imp 4287 89
all 4288
imp 4289 89
= 4251 231
imp 4291 89
all 4292
imp 4293 89
imp 2923 4294
imp 4290 4295
= 341 226
imp 4297 89
all 4298
imp 4299 89
+ 1817 1
= 4301 520
imp 4302 89
all 4303
imp 4304 89
imp 108 4305
imp 4300 4306
all 4307
= 4301 148
imp 4309 89
all 4310
imp 4311 89
imp 108 4312
imp 799 4313
all 4314
all 4315
spec 157 51 1100
spec 4316 168 4317
spec 4308 112 4318
spec 4296 112 4319
spec 450 17 1100
mp 4286 4320 4321
spec 92 112 1100
mp 4282 4322 4323
mp 4241 4278 4324
mp 4215 4236 4325
mp 4208 4211 4326
mp 312 1100 4327
* 1 4201
+ 4329 127
* 4330 279
+ 4331 5
= 4203 4332
spec 4173 4330 1100
s 776
* 4335 4169
+ 225 4336
* 1 4169
+ 4338 225
* 4339 308
+ 4340 17
= 4337 4341
* 3494 1
s 4343
* 3493 475
+ 4345 5
* 4344 4346
+ 475 4347
* 1 4346
+ 4349 475
* 4350 3494
+ 4351 5
= 4348 4352
all 4353
* 3529 1
s 4355
* 3528 17
+ 4357 5
* 4356 4358
+ 17 4359
* 1 4358
+ 4361 17
* 4362 3529
+ 4363 5
= 4360 4364
all 4365
all 4366
spec 774 278 1100
spec 4367 127 4368
spec 4354 5 4369
spec 4342 1 4370
mp 4333 4334 4371
intro 4372
mp 4175 4328 4373
intro 4374
mp 4178 1100 4375
* 815 1
= 4377 4183
imp 4378 89
all 4379
imp 4380 89
* 2630 1
= 4382 5
imp 4383 89
all 4384
imp 4385 89
+ 915 5
= 4387 2667
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 2666 4392
imp 4393 89
imp 4386 4394
imp 2674 4395
+ 4345 112
* 4112 4397
= 169 2676
imp 4399 89
all 4400
imp 4401 89
+ 2681 17
= 948 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4402 4408
imp 4409 89
* 2676 1
= 4411 5
imp 4412 89
all 4413
imp 4414 89
+ 948 5
= 4416 4403
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
imp 4402 4421
imp 4422 89
imp 4415 4423
imp 4410 4424
all 4425
= 169 3295
imp 4427 89
all 4428
imp 4429 89
+ 3300 17
= 1652 4431
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 4430 4436
imp 4437 89
* 3295 1
= 4439 5
imp 4440 89
all 4441
imp 4442 89
+ 1652 5
= 4444 4431
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4430 4449
imp 4450 89
imp 4443 4451
imp 4438 4452
all 4453
all 4454
= 2015 314
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 312 4460
imp 4461 89
+ 2015 5
= 4463 314
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
imp 312 4468
imp 4469 89
imp 780 4470
imp 4462 4471
all 4472
all 4473
all 4474
spec 794 475 1100
spec 4475 225 4476
spec 4455 5 4477
spec 4426 1 4478
spec 4396 4398 4479
mp 828 4480 1100
= 4377 4180
imp 4482 89
all 4483
imp 4484 89
* 476 512
s 4486
* 4487 127
s 4488
= 4382 4489
imp 4490 89
all 4491
imp 4492 89
* 4489 5
= 4382 4494
imp 4495 89
all 4496
imp 4497 89
imp 4493 4498
= 4411 17
imp 4500 89
all 4501
imp 4502 89
= 4411 69
imp 4504 89
all 4505
imp 4506 89
imp 4503 4507
all 4508
spec 633 4109 1100
spec 4509 4112 4510
spec 4499 4397 4511
= 7 475
imp 4513 89
all 4514
imp 4515 89
* 6 512
s 4517
* 4518 1
= 4519 4489
imp 4520 89
all 4521
imp 4522 89
imp 4516 4523
spec 4524 5 1100
mp 813 4525 1100
mp 4485 4512 4526
mp 4381 4481 4527
intro 4528
intro 4529
gen 4530
gen 4531
mp 4195 4376 4532
intro 4533
mp 4198 4204 4534
intro 4535
mp 4165 1100 4536
intro 4537
gen 4538
mp 4120 4143 4539
intro 4540
dne 4541
intro 4542
intro 4543
intro 4544
gen 4545
gen 4546
gen 4547
gen 4548
mp 852 4103 4549
intro 4550
mp 312 1100 1100
intro 4552
intro 4553
mp 320 1100 4554
intro 4555
dne 4556
mp 312 1100 4557
mp 318 1100 1100
intro 4559
intro 4560
mp 320 1100 4561
intro 4562
dne 4563
+ 475 17
= 4565 4148
imp 4566 89
all 4567
imp 4568 89
= 4343 17
imp 4570 89
all 4571
+ 512 112
+ 3534 127
= 4573 4574
imp 4575 89
all 4576
imp 4577 89
* 8 3494
+ 4579 112
= 4565 4580
spec 4576 8 1100
* 18 3529
+ 4583 127
= 3210 4584
* 5 3494
+ 4586 112
= 1 512
refl 475
law 4589
subst 4588 475 4587 1100 4590
* 17 3529
+ 4592 127
+ 4593 1
= 4594 4584
* 3529 5
= 1 4596
refl 4343
law 4598
subst 4597 4343 17 1100 4599
refl 17
law 4601
subst 555 17 4343 4600 4602
+ 4593 4596
= 4604 1
* 127 225
* 1 4606
* 1 225
* 5 4606
* 5 225
+ 4610 112
+ 4609 4611
+ 5 4612
+ 4608 4613
+ 4607 4614
+ 1 4615
= 1 4584
= 4584 1
+ 4609 4610
+ 5 4619
+ 4608 4620
+ 4607 4621
+ 1 4622
+ 4623 112
* 225 475
* 5 4625
* 5 475
* 17 4625
* 17 475
+ 4628 4629
+ 17 4630
+ 4627 4631
+ 4626 4632
+ 5 4633
+ 4634 127
= 4635 1
+ 4622 112
+ 1 4637
+ 4633 127
+ 5 4639
= 4640 8
= 4639 1
+ 4621 112
+ 4607 4643
+ 4632 127
+ 4626 4645
+ 4626 1
= 4646 4647
= 4645 1
+ 4620 112
+ 4608 4650
+ 4631 127
+ 4627 4652
+ 4627 1
= 4653 4654
= 4652 1
+ 4619 112
+ 5 4657
+ 4630 127
+ 17 4659
= 4660 25
+ 4630 1
+ 4629 1
+ 4628 4663
= 4662 4664
* 475 512
* 112 4666
+ 4667 5
+ 4668 1
+ 4667 8
= 4669 4670
all 4671
spec 23 4609 1100
spec 4672 4610 4673
spec 4665 112 4674
refl 4658
law 4676
subst 4661 4657 4612 4675 4677
+ 4631 1
+ 17 4662
= 4679 4680
+ 112 8
= 159 4682
all 4683
spec 23 5 1100
spec 4684 4619 4685
spec 4681 112 4686
subst 4656 4658 4613 4678 4687
refl 4651
law 4689
subst 4655 4650 4613 4688 4690
+ 4632 1
+ 4627 4679
= 4692 4693
* 17 512
+ 4695 5
+ 4696 1
+ 4695 8
= 4697 4698
all 4699
spec 23 4608 1100
spec 4700 4620 4701
spec 4694 112 4702
subst 4649 4651 4614 4691 4703
refl 4644
law 4705
subst 4648 4643 4614 4704 4706
+ 4633 1
+ 4626 4692
= 4708 4709
* 17 4666
+ 4711 5
+ 4712 1
+ 4711 8
= 4713 4714
all 4715
spec 23 4607 1100
spec 4716 4621 4717
spec 4710 112 4718
subst 4642 4644 4615 4707 4719
refl 4638
law 4721
subst 4641 4637 4615 4720 4722
+ 4634 1
+ 5 4708
= 4724 4725
spec 23 1 1100
spec 22 4622 4727
spec 4726 112 4728
subst 4636 4638 4616 4723 4729
+ 1 127
= 4584 4731
= 4583 1
+ 4606 225
+ 51 4734
* 13 4735
+ 5 17
+ 4625 475
+ 51 4738
* 4737 4739
= 4740 1
+ 4607 4608
+ 1 4742
+ 4743 4620
+ 4626 4627
+ 5 4745
+ 4746 4631
= 4747 1
+ 4742 4620
+ 1 4749
+ 4745 4631
+ 5 4751
= 4752 8
+ 4745 1
+ 4626 4654
= 4754 4755
spec 4716 4608 4717
spec 4756 4620 4757
refl 4750
law 4759
subst 4753 4749 4622 4758 4760
+ 4746 1
+ 5 4754
= 4762 4763
spec 22 4742 4727
spec 4764 4620 4765
subst 4748 4750 4623 4761 4766
* 1 4735
* 5 4735
+ 4768 4769
* 5 4739
* 17 4739
+ 4771 4772
= 4773 1
+ 4743 4769
+ 4746 4772
= 4776 4762
= 4772 1
* 5 51
* 5 4734
+ 4779 4780
* 17 51
* 17 4738
+ 4782 4783
= 4784 1
+ 5 4780
+ 17 4783
= 4787 25
+ 4625 1
* 17 4789
+ 4628 70
= 4790 4791
* 112 8
+ 148 622
= 4793 4794
all 4795
spec 74 5 1100
spec 4796 4606 4797
spec 4792 225 4798
refl 4786
law 4800
subst 4788 4780 4619 4799 4801
+ 1 4783
= 4784 4803
spec 53 5 1100
refl 4781
law 4806
subst 4804 4779 5 4805 4807
subst 4785 4786 4620 4802 4808
* 17 341
+ 4782 70
= 4810 4811
spec 4796 51 4797
spec 4812 4734 4813
subst 4778 4781 4620 4809 4814
refl 4775
law 4816
subst 4777 4769 4620 4815 4817
+ 1 4772
= 4773 4819
= 4771 1
* 1 4734
+ 52 4822
* 5 4738
+ 4779 4824
= 4825 1
+ 1 4822
+ 5 4824
= 4828 8
* 5 4789
+ 4626 59
= 4830 4831
spec 74 1 1100
spec 73 4606 4833
spec 4832 225 4834
refl 4827
law 4836
subst 4829 4822 4742 4835 4837
+ 1 4824
= 4825 4839
spec 53 1 1100
refl 4823
law 4842
subst 4840 52 1 4841 4843
subst 4826 4827 4743 4838 4844
* 5 341
+ 4779 59
= 4846 4847
spec 73 51 4833
spec 4848 4734 4849
subst 4821 4823 4743 4845 4850
refl 4770
law 4852
subst 4820 4768 4743 4851 4853
subst 4774 4775 4744 4818 4854
* 4737 1
+ 59 70
= 4856 4857
spec 80 1 1100
spec 79 5 4859
spec 4858 4735 4860
subst 4741 4770 4744 4855 4861
subst 4741 4744 4623 4767 4862
* 13 3494
* 4737 3529
= 4865 4856
= 3529 1
+ 4734 51
+ 4738 51
= 4869 1
+ 51 225
+ 4606 4871
+ 4625 341
+ 51 4789
= 4873 4874
+ 4666 8
+ 4666 1
+ 5 4877
= 4876 4878
all 4879
spec 34 4606 1100
spec 4880 51 4881
spec 4875 225 4882
+ 225 51
+ 4606 4884
+ 475 51
+ 4625 4886
= 4887 4789
+ 1 475
= 2931 4889
spec 15 225 1100
spec 4890 51 4891
refl 4885
law 4893
subst 4888 4884 4871 4892 4894
+ 4738 1
+ 4625 2931
= 4896 4897
+ 4666 5
+ 4899 1
= 4900 4876
all 4901
spec 23 4606 1100
spec 4902 225 4903
spec 4898 51 4904
subst 4870 4885 4872 4895 4905
subst 4870 4872 4735 4883 4906
s 4734
= 1 4869
+ 4734 0
s 4910
+ 4738 0
s 4912
= 4913 193
add0 4734
law 4915
refl 4911
law 4917
subst 4914 4910 4734 4916 4918
addS 4734 0
law 4920
subst 4870 4911 4908 4919 4921
refl 4868
law 4923
subst 4909 4868 4908 4922 4924
= 3529 193
= 3528 1
+ 51 127
* 4928 225
* 4871 475
= 4930 1
+ 225 4606
spec 4890 4606 4891
+ 4246 4606
* 51 475
+ 4935 4625
+ 1 4625
= 4936 4937
spec 56 225 1100
refl 4934
law 4940
subst 4938 4246 225 4939 4941
* 4871 1
* 225 1
+ 55 4944
= 4943 4945
+ 51 5
* 4947 1
+ 55 59
= 4948 4949
all 4950
spec 80 51 1100
spec 4951 127 4952
spec 4946 225 4953
subst 4931 4934 4932 4942 4954
subst 4931 4932 4734 4933 4955
* 1 475
= 3528 4957
= 226 1
+ 127 51
+ 1 225
= 2919 4961
spec 15 127 1100
spec 4962 51 4963
= 1 4884
= 4884 1
+ 127 0
s 4967
+ 225 0
s 4969
= 4970 193
add0 127
law 4972
refl 4968
law 4974
subst 4971 4967 127 4973 4975
addS 127 0
law 4977
subst 4966 4968 223 4976 4978
refl 4960
law 4980
subst 4965 4960 223 4979 4981
subst 4959 4960 4928 4964 4982
refl 3493
law 4984
subst 4958 223 4928 4983 4985
subst 4927 4929 4734 4956 4986
refl 3494
law 4988
subst 4926 3493 4734 4987 4989
subst 4867 4908 4868 4925 4990
subst 4867 4868 4735 4907 4991
refl 4864
law 4993
subst 4866 3494 4735 4992 4994
= 4583 3534
spec 4085 1 4086
refl 4579
law 4998
subst 4996 8 13 4997 4999
subst 4733 4864 4736 4995 5000
subst 4733 4736 4623 4863 5001
refl 4580
law 5003
subst 4732 4579 4623 5002 5004
subst 4618 4624 4616 4730 5005
subst 4617 4580 4616 5006 5004
+ 4613 4743
+ 4629 127
+ 4628 5009
+ 17 5010
+ 5011 4746
= 5012 1
+ 4608 4612
+ 4607 5014
+ 1 5015
+ 5 5016
+ 4627 5010
+ 4626 5018
+ 5 5019
+ 17 5020
= 5021 1
+ 5 5015
+ 1 5023
+ 17 5019
+ 5 5025
= 5026 8
= 5025 1
+ 5 5014
+ 4607 5029
+ 17 5018
+ 4626 5031
= 5032 4647
+ 17 4654
+ 4627 25
= 5034 5035
+ 5 113
= 4682 5037
all 5038
spec 34 5 1100
spec 5039 4608 5040
spec 5036 4612 5041
refl 5030
law 5043
subst 5033 5029 4614 5042 5044
+ 17 4647
+ 4626 25
= 5046 5047
spec 5039 4607 5040
spec 5048 5014 5049
subst 5028 5030 4615 5045 5050
refl 5024
law 5052
subst 5027 5023 4615 5051 5053
spec 5039 1 5040
spec 32 5015 5055
subst 5022 5024 4616 5054 5056
+ 4612 4743
+ 5 5058
+ 5010 4746
+ 17 5060
= 5061 25
= 5060 1
+ 4608 4611
+ 4607 5064
+ 1 5065
+ 4609 5066
+ 4627 5009
+ 4626 5068
+ 5 5069
+ 4628 5070
= 5071 1
+ 4609 5065
+ 1 5073
+ 4628 5069
+ 5 5075
= 5076 8
= 5075 1
+ 4609 5064
+ 4607 5079
+ 4628 5068
+ 4626 5081
= 5082 4647
+ 4628 4654
+ 4628 1
+ 4627 5085
= 5084 5086
+ 4667 1
+ 5 5088
= 4670 5089
all 5090
spec 34 4609 1100
spec 5091 4608 5092
spec 5087 4611 5093
refl 5080
law 5095
subst 5083 5079 5014 5094 5096
+ 4628 4647
+ 4626 5085
= 5098 5099
spec 5091 4607 5092
spec 5100 5064 5101
subst 5078 5080 5015 5097 5102
refl 5074
law 5104
subst 5077 5073 5015 5103 5105
+ 4628 8
+ 5 5085
= 5107 5108
spec 5091 1 5092
spec 5109 5065 5110
subst 5072 5074 5016 5106 5111
+ 4611 4743
+ 4609 5113
+ 5009 4746
+ 4628 5115
= 5116 5085
= 5115 1
+ 4608 112
+ 4607 5119
+ 1 5120
+ 4610 5121
+ 4627 127
+ 4626 5123
+ 5 5124
+ 4629 5125
= 5126 1
+ 4610 5120
+ 1 5128
+ 4629 5124
+ 5 5130
= 5131 8
= 5130 1
+ 4610 5119
+ 4607 5134
+ 4629 5123
+ 4626 5136
= 5137 4647
+ 4629 4654
+ 4627 4663
= 5139 5140
* 112 512
+ 5142 8
+ 5142 1
+ 5 5144
= 5143 5145
all 5146
spec 34 4610 1100
spec 5147 4608 5148
spec 5141 112 5149
refl 5135
law 5151
subst 5138 5134 5064 5150 5152
+ 4629 4647
+ 4626 4663
= 5154 5155
spec 5147 4607 5148
spec 5156 5119 5157
subst 5133 5135 5065 5153 5158
refl 5129
law 5160
subst 5132 5128 5065 5159 5161
+ 4629 8
+ 5 4663
= 5163 5164
spec 5147 1 5148
spec 5165 5120 5166
subst 5127 5129 5066 5162 5167
+ 112 4743
+ 4610 5169
+ 127 4746
+ 4629 5171
= 5172 4663
= 5171 1
+ 112 4742
+ 1 5175
+ 127 4745
+ 5 5177
= 5178 8
= 5177 1
+ 112 4608
+ 4607 5181
+ 127 4627
+ 4626 5183
= 5184 4647
= 128 4731
spec 15 112 1100
spec 5186 4608 5187
refl 5182
law 5189
subst 5185 5181 5119 5188 5190
+ 127 4647
+ 4626 128
= 5192 5193
+ 225 8
+ 5 2919
= 5195 5196
all 5197
spec 34 112 1100
spec 5198 4607 5199
spec 5194 4608 5200
subst 5180 5182 5120 5191 5201
refl 5176
law 5203
subst 5179 5175 5120 5202 5204
+ 127 8
+ 5 128
= 5206 5207
spec 5198 1 5199
spec 5208 4742 5209
subst 5174 5176 5121 5205 5210
refl 5170
law 5212
subst 5173 5169 5121 5211 5213
+ 5009 1
+ 4629 128
= 5215 5216
+ 5142 5
+ 5218 1
= 5219 5143
all 5220
spec 23 4610 1100
spec 5221 112 5222
spec 5217 4743 5223
subst 5118 5170 5122 5214 5224
subst 5118 5122 5066 5168 5225
refl 5114
law 5227
subst 5117 5113 5066 5226 5228
+ 5010 1
+ 4628 5215
= 5230 5231
spec 4672 4611 4673
spec 5232 4743 5233
subst 5063 5114 5067 5229 5234
subst 5063 5067 5016 5112 5235
refl 5059
law 5237
subst 5062 5058 5016 5236 5238
+ 5011 1
+ 17 5230
= 5240 5241
spec 4684 4612 4685
spec 5242 4743 5243
subst 5013 5059 5017 5239 5244
subst 5013 5017 4616 5057 5245
+ 4613 4343
+ 5011 4596
= 5248 5240
= 4596 1
* 4735 1
* 4739 5
= 5252 1
* 4734 1
+ 55 5254
* 4738 5
+ 342 5256
= 5257 1
+ 1 5254
+ 5 5256
= 5260 8
= 5256 1
* 4606 1
+ 5263 4944
* 4625 5
* 475 5
+ 5265 5266
= 5267 1
+ 4607 4944
+ 4626 5266
= 5270 4647
* 475 1
= 5272 4957
spec 66 225 1100
spec 5273 1 5274
refl 5269
law 5276
subst 5271 4944 4608 5275 5277
+ 1 5266
= 5267 5279
= 5265 1
* 127 4608
* 225 4627
= 5283 1
* 1 127
* 5285 225
* 4610 1
* 5 4944
= 5287 5288
spec 86 1 1100
spec 85 127 5290
spec 5289 225 5291
* 127 1
* 5293 225
* 225 5
* 5295 475
= 5296 4957
= 4944 4608
spec 66 127 1100
spec 5298 1 5299
refl 5294
law 5301
subst 5297 5293 5285 5300 5302
= 1 5296
* 5295 1
* 225 59
= 5305 5306
* 5266 1
* 475 59
= 5308 5309
all 5310
spec 86 127 1100
spec 5311 1 5312
spec 5307 225 5313
subst 5304 5294 5282 5314 5302
subst 5284 5294 5286 5303 5315
subst 5284 5286 4607 5292 5316
* 127 4944
* 225 5266
= 5319 4944
refl 5318
law 5321
subst 5320 4944 4608 5275 5322
* 4625 1
* 225 5272
= 5324 5325
spec 5311 225 5312
spec 5326 1 5327
subst 5281 5318 5282 5323 5328
subst 5281 5282 4607 5317 5329
refl 5264
law 5331
subst 5280 5263 4607 5330 5332
subst 5268 5269 4742 5278 5333
* 4738 1
+ 5324 5272
= 5335 5336
* 4899 1
* 4666 1
+ 5339 59
= 5338 5340
all 5341
spec 80 4606 1100
spec 5342 225 5343
spec 5337 1 5344
subst 5262 5264 4742 5334 5345
refl 5259
law 5347
subst 5261 5254 4742 5346 5348
+ 1 5256
= 5257 5350
spec 56 1 1100
refl 5255
law 5353
subst 5351 55 1 5352 5354
subst 5258 5259 4743 5349 5355
* 4739 1
+ 55 5335
= 5357 5358
spec 4951 4734 4952
spec 5359 1 5360
subst 5253 5255 4743 5356 5361
= 4596 64
subst 5363 3494 4735 4992 4599
subst 5250 5251 4743 5362 5364
refl 5247
law 5366
subst 5249 4343 4743 5365 5367
+ 1 4596
= 4604 5369
= 4593 1
= 4593 4731
= 4592 1
= 4592 70
refl 4586
law 5375
subst 5374 3494 4735 4992 5376
subst 5373 4769 4620 4815 5377
refl 4587
law 5379
subst 5372 4586 4620 5378 5380
subst 5371 4650 4613 4688 5381
+ 4587 4343
refl 5383
law 5384
subst 5370 4587 4613 5382 5385
subst 4605 5247 5008 5368 5386
subst 4605 5008 4616 5246 5387
subst 4605 4616 4580 5007 5388
subst 4595 4343 17 4603 5389
subst 4585 4587 475 4591 5390
mp 4581 4582 5391
intro 5392
mp 4578 1100 5393
intro 5394
gen 5395
mp 4572 1100 5396
intro 5397
dne 5398
mp 4569 1100 5399
intro 5400
gen 5401
mp 317 4564 5402
intro 5403
dne 5404
mp 785 4558 5405
intro 5406
intro 5407
intro 5408
gen 5409
gen 5410
gen 5411
gen 5412
gen 5413
mp 795 4551 5414
intro 5415
* 127 112
+ 5417 17
* 891 5418
+ 112 5419
= 5420 1
* 5 112
* 1 5422
* 17 112
* 1 5424
* 112 112
* 17 5426
* 1 5427
+ 17 5424
+ 5 5429
+ 5428 5430
+ 5425 5431
+ 5423 5432
+ 64 5433
* 5 5418
+ 5435 112
* 5436 223
+ 5437 17
= 1 5438
= 5438 1
+ 5428 5429
+ 5425 5441
+ 5423 5442
+ 64 5443
+ 5444 5
* 5 17
* 17 127
* 5 5447
* 112 127
* 5 5449
* 127 127
* 112 5451
* 5 5452
+ 112 5449
+ 5453 5454
+ 5450 5455
+ 5448 5456
+ 5446 5457
+ 5458 17
= 5459 1
+ 5443 5
+ 64 5461
+ 5457 17
+ 5446 5463
+ 5446 1
= 5464 5465
= 5463 1
+ 5442 5
+ 5423 5468
+ 5456 17
+ 5448 5470
+ 5448 1
= 5471 5472
= 5470 1
+ 5441 5
+ 5425 5475
+ 5455 17
+ 5450 5477
+ 5450 1
= 5478 5479
= 5477 1
+ 5429 5
+ 5428 5482
+ 5454 17
+ 5453 5484
+ 5453 1
= 5485 5486
= 5484 1
+ 5 5424
+ 17 5489
+ 112 25
+ 17 113
= 5491 5492
all 5208
spec 34 17 1100
spec 5494 5 5495
spec 5493 5424 5496
+ 5424 5
+ 17 5498
+ 5449 17
+ 112 5500
= 5501 113
+ 5449 1
+ 1 5449
= 5503 5504
spec 15 5424 1100
spec 5505 5 5506
refl 5499
law 5508
subst 5502 5498 5489 5507 5509
+ 5454 1
+ 112 5503
= 5511 5512
+ 3009 1
= 5514 5206
all 5515
spec 23 17 1100
spec 5516 5424 5517
spec 5513 5 5518
subst 5488 5499 5490 5510 5519
subst 5488 5490 5430 5497 5520
refl 5483
law 5522
subst 5487 5482 5430 5521 5523
+ 5455 1
+ 5453 5511
= 5525 5526
* 225 225
* 127 5528
* 17 5529
+ 5530 5
+ 5531 1
+ 5530 8
= 5532 5533
all 5534
spec 23 5428 1100
spec 5535 5429 5536
spec 5527 5 5537
subst 5481 5483 5431 5524 5538
refl 5476
law 5540
subst 5480 5475 5431 5539 5541
+ 5456 1
+ 5450 5525
= 5543 5544
* 17 4606
+ 5546 5
+ 5547 1
+ 5546 8
= 5548 5549
all 5550
spec 23 5425 1100
spec 5551 5441 5552
spec 5545 5 5553
subst 5474 5476 5432 5542 5554
refl 5469
law 5556
subst 5473 5468 5432 5555 5557
+ 5457 1
+ 5448 5543
= 5559 5560
* 112 225
* 17 5562
+ 5563 5
+ 5564 1
+ 5563 8
= 5565 5566
all 5567
spec 23 5423 1100
spec 5568 5442 5569
spec 5561 5 5570
subst 5467 5469 5433 5558 5571
refl 5462
law 5573
subst 5466 5461 5433 5572 5574
+ 5458 1
+ 5446 5559
= 5576 5577
+ 5498 1
+ 5424 8
= 5579 5580
all 5581
spec 23 64 1100
spec 5582 5443 5583
spec 5578 5 5584
subst 5460 5462 5434 5575 5585
= 5438 42
= 5437 1
+ 5425 17
+ 64 5589
+ 51 112
* 5590 5591
+ 5450 112
+ 5446 5593
* 5594 4928
= 5595 1
+ 64 5423
+ 5597 5442
+ 5446 5448
+ 5599 1
+ 5446 5472
= 5600 5601
spec 5582 5423 5583
spec 5602 5442 5603
* 64 5591
* 5589 5591
+ 5605 5606
* 5446 4928
* 5593 4928
+ 5608 5609
= 5610 1
+ 5597 5606
+ 5599 5609
= 5613 5600
= 5609 1
+ 5425 5428
+ 5616 5429
+ 5450 5453
+ 5618 1
+ 5450 5486
= 5619 5620
spec 5551 5428 5552
spec 5621 5429 5622
* 5425 5591
* 17 5591
+ 5624 5625
* 5450 4928
* 112 4928
+ 5627 5628
= 5629 1
+ 5616 5625
+ 5618 5628
= 5632 5619
= 5628 1
+ 4782 5424
* 112 51
+ 5636 5449
= 5637 5504
spec 53 17 1100
refl 5635
law 5640
subst 5638 4782 17 5639 5641
* 112 341
+ 5636 622
= 5643 5644
* 127 8
* 127 5
+ 5647 5293
= 5646 5648
all 5649
spec 74 17 1100
spec 5650 51 5651
spec 5645 112 5652
subst 5634 5635 5429 5642 5653
refl 5631
law 5655
subst 5633 5625 5429 5654 5656
+ 1 5628
= 5629 5658
= 5627 1
* 5425 51
* 5425 112
+ 5661 5662
* 5450 51
* 5450 127
+ 5664 5665
= 5666 1
+ 5425 5662
+ 5450 5665
= 5669 5479
= 5665 1
* 5424 112
* 1 5672
* 5449 127
* 5 5674
= 5675 59
* 5449 1
* 112 5293
= 5677 5678
* 5647 1
* 127 59
= 5680 5681
all 5682
spec 86 17 1100
spec 5683 112 5684
spec 5679 112 5685
refl 5673
law 5687
subst 5676 5672 5427 5686 5688
* 5450 1
* 5 5677
= 5690 5691
spec 85 5424 5290
spec 5692 112 5693
subst 5671 5673 5428 5689 5694
refl 5668
law 5696
subst 5670 5662 5428 5695 5697
+ 1 5665
= 5666 5699
spec 53 5425 1100
refl 5663
law 5702
subst 5700 5661 5425 5701 5703
subst 5667 5668 5616 5698 5704
* 5450 341
+ 5664 5690
= 5706 5707
* 5546 8
* 5546 5
* 5546 1
+ 5710 5711
= 5709 5712
all 5713
spec 74 5425 1100
spec 5714 51 5715
spec 5708 112 5716
subst 5660 5663 5616 5705 5717
refl 5626
law 5719
subst 5659 5624 5616 5718 5720
subst 5630 5631 5617 5657 5721
* 5593 1
+ 5690 622
= 5723 5724
* 5547 1
+ 5711 59
= 5726 5727
all 5728
spec 80 5425 1100
spec 5729 17 5730
spec 5725 5591 5731
subst 5615 5626 5617 5722 5732
subst 5615 5617 5442 5623 5733
refl 5612
law 5735
subst 5614 5606 5442 5734 5736
+ 1 5609
= 5610 5738
= 5608 1
* 64 51
* 64 112
+ 5741 5742
* 5446 51
* 5446 127
+ 5744 5745
= 5746 1
+ 64 5742
+ 5446 5745
= 5749 5465
* 5446 1
* 5 70
= 5751 5752
spec 85 5 5290
spec 5753 112 5754
refl 5748
law 5756
subst 5750 5742 5423 5755 5757
+ 1 5745
= 5746 5759
spec 53 64 1100
refl 5743
law 5762
subst 5760 5741 64 5761 5763
subst 5747 5748 5597 5758 5764
* 5446 341
+ 5744 5751
= 5766 5767
* 5424 8
* 5424 5
* 5424 1
+ 5770 5771
= 5769 5772
all 5773
spec 74 64 1100
spec 5774 51 5775
spec 5768 112 5776
subst 5740 5743 5597 5765 5777
refl 5607
law 5779
subst 5739 5605 5597 5778 5780
subst 5611 5612 5598 5737 5781
* 5594 1
+ 5751 5723
= 5783 5784
* 5498 1
+ 5771 59
= 5786 5787
all 5788
spec 80 64 1100
spec 5789 5589 5790
spec 5785 5591 5791
subst 5596 5607 5598 5782 5792
subst 5596 5598 5444 5604 5793
* 5590 246
* 5594 223
= 5796 5783
= 223 1
+ 112 51
spec 5186 51 5187
= 1 4960
= 4960 1
+ 112 0
s 5803
= 4968 193
add0 112
law 5806
refl 5804
law 5808
subst 5805 5803 112 5807 5809
addS 112 0
law 5811
subst 5802 5804 246 5810 5812
refl 5799
law 5814
subst 5801 5799 246 5813 5815
subst 5798 5799 5591 5800 5816
refl 5795
law 5818
subst 5797 246 5591 5817 5819
* 1 223
= 5437 5821
= 5436 1
+ 64 5425
+ 5824 17
+ 5446 5450
+ 5826 1
+ 5446 5479
= 5827 5828
spec 5582 5425 5583
spec 5829 17 5830
= 5436 3210
= 5435 1
* 1 5489
* 5 25
+ 5446 59
= 5835 5836
spec 73 5 4833
spec 5837 5424 5838
= 5435 59
= 5418 1
= 5418 42
= 5293 5285
spec 66 112 1100
spec 5843 17 5844
refl 764
law 5846
subst 5842 678 5424 5845 5847
subst 5841 5498 5489 5507 5848
refl 767
law 5850
subst 5840 764 5489 5849 5851
subst 5833 5834 5824 5839 5852
refl 768
law 5854
subst 5832 767 5824 5853 5855
subst 5823 5825 5590 5831 5856
refl 769
law 5858
subst 5822 768 5590 5857 5859
subst 5588 5795 5592 5820 5860
subst 5588 5592 5444 5794 5861
refl 770
law 5863
subst 5587 769 5444 5862 5864
subst 5440 5445 5434 5586 5865
subst 5439 770 5434 5866 5864
+ 5428 5489
+ 5425 5868
+ 5423 5869
+ 64 5870
+ 17 5871
+ 17 5449
+ 5453 5873
+ 5450 5874
+ 5448 5875
+ 5446 5876
+ 112 5877
= 5878 1
+ 17 5870
+ 64 5880
+ 112 5876
+ 5446 5882
= 5883 5465
= 5882 1
+ 17 5869
+ 5423 5886
+ 112 5875
+ 5448 5888
= 5889 5472
= 5888 1
+ 17 5868
+ 5425 5892
+ 112 5874
+ 5450 5894
= 5895 5479
= 5894 1
+ 5428 5490
+ 112 5873
+ 5453 5899
= 5900 5486
refl 5898
law 5902
subst 5901 5490 5430 5497 5903
+ 112 5486
+ 5453 113
= 5905 5906
spec 5494 5428 5495
spec 5907 5489 5908
subst 5897 5898 5431 5904 5909
refl 5893
law 5911
subst 5896 5892 5431 5910 5912
+ 112 5479
+ 5450 113
= 5914 5915
spec 5494 5425 5495
spec 5916 5868 5917
subst 5891 5893 5432 5913 5918
refl 5887
law 5920
subst 5890 5886 5432 5919 5921
+ 112 5472
+ 5448 113
= 5923 5924
spec 5494 5423 5495
spec 5925 5869 5926
subst 5885 5887 5433 5922 5927
refl 5881
law 5929
subst 5884 5880 5433 5928 5930
+ 112 5465
+ 5446 113
= 5932 5933
spec 5494 64 5495
spec 5934 5870 5935
subst 5879 5881 5434 5931 5936
= 5420 113
= 5419 1
* 1 112
+ 1 5940
+ 51 5941
* 5942 5489
* 5 127
+ 5 5944
+ 51 5945
* 5946 5873
= 5947 1
+ 5423 5616
+ 64 5949
+ 5489 5950
+ 5448 5618
+ 5446 5952
+ 5873 5953
= 5954 1
+ 5428 5424
+ 5425 5956
+ 5423 5957
+ 64 5958
+ 5 5959
+ 5453 5449
+ 5450 5961
+ 5448 5962
+ 5446 5963
+ 17 5964
= 5965 1
+ 5 5958
+ 64 5967
+ 17 5963
+ 5446 5969
= 5970 5465
= 5969 1
+ 5 5957
+ 5423 5973
+ 17 5962
+ 5448 5975
= 5976 5472
= 5975 1
+ 5 5956
+ 5425 5979
+ 17 5961
+ 5450 5981
= 5982 5479
+ 17 5486
+ 5453 25
= 5984 5985
spec 5039 5428 5040
spec 5986 5424 5987
refl 5980
law 5989
subst 5983 5979 5868 5988 5990
+ 17 5479
+ 5450 25
= 5992 5993
spec 5039 5425 5040
spec 5994 5956 5995
subst 5978 5980 5869 5991 5996
refl 5974
law 5998
subst 5977 5973 5869 5997 5999
+ 17 5472
+ 5448 25
= 6001 6002
spec 5039 5423 5040
spec 6003 5957 6004
subst 5972 5974 5870 6000 6005
refl 5968
law 6007
subst 5971 5967 5870 6006 6008
+ 17 5465
+ 5446 25
= 6010 6011
spec 5039 64 5040
spec 6012 5958 6013
subst 5966 5968 5871 6009 6014
+ 5424 5950
+ 5 6016
+ 5449 5953
+ 17 6018
= 6019 25
= 6018 1
+ 5424 5949
+ 64 6022
+ 5449 5952
+ 5446 6024
= 6025 5465
= 6024 1
+ 5424 5616
+ 5423 6028
+ 5449 5618
+ 5448 6030
= 6031 5472
= 6030 1
+ 5424 5428
+ 5425 6034
+ 5449 5453
+ 5450 6036
= 6037 5479
spec 5505 5428 5506
refl 6035
law 6040
subst 6038 6034 5956 6039 6041
+ 5449 5479
+ 5450 5503
= 6043 6044
+ 4606 8
+ 4606 1
+ 5 6047
= 6046 6048
all 6049
spec 34 5424 1100
spec 6050 5425 6051
spec 6045 5428 6052
subst 6033 6035 5957 6042 6053
refl 6029
law 6055
subst 6032 6028 5957 6054 6056
+ 5449 5472
+ 5448 5503
= 6058 6059
spec 6050 5423 6051
spec 6060 5616 6061
subst 6027 6029 5958 6057 6062
refl 6023
law 6064
subst 6026 6022 5958 6063 6065
+ 5449 5465
+ 5446 5503
= 6067 6068
spec 6050 64 6051
spec 6069 5949 6070
subst 6021 6023 5959 6066 6071
refl 6017
law 6073
subst 6020 6016 5959 6072 6074
+ 5873 1
+ 17 5503
= 6076 6077
spec 4684 5424 4685
spec 6078 5950 6079
subst 5955 6017 5960 6075 6080
subst 5955 5960 5871 6015 6081
* 51 5489
* 5941 5489
+ 6083 6084
* 51 5873
* 5945 5873
+ 6086 6087
= 6088 1
+ 5489 6084
+ 5873 6087
= 6091 6076
= 6087 1
+ 5423 5428
+ 5824 6094
+ 5448 5453
+ 5826 6096
= 6097 1
+ 5425 6094
+ 64 6099
+ 5450 6096
+ 5446 6101
= 6102 5465
+ 5450 5472
+ 5448 5479
= 6104 6105
+ 5546 1
+ 5 6107
= 5549 6108
all 6109
spec 34 5425 1100
spec 6110 5423 6111
spec 6106 5428 6112
refl 6100
law 6114
subst 6103 6099 5949 6113 6115
spec 5829 6094 5830
subst 6098 6100 5950 6116 6117
* 5940 5489
+ 5834 6119
* 5 5873
* 5944 5873
+ 6121 6122
= 6123 1
+ 5824 6119
+ 5826 6122
= 6126 5827
= 6122 1
* 5940 5
* 5940 5424
+ 6129 6130
* 5944 17
* 5944 5449
+ 6132 6133
= 6134 1
+ 5423 6130
+ 5448 6133
= 6137 5472
= 6133 1
* 112 5424
* 1 6140
* 127 5449
* 5 6142
= 6143 59
= 6142 1
* 678 112
* 5417 127
= 6147 5285
refl 6146
law 6149
subst 6148 678 5424 5845 6150
= 1 6147
* 5417 1
* 127 622
= 6153 6154
all 5307
spec 86 112 1100
spec 6156 17 6157
spec 6155 112 6158
subst 6152 6146 6140 6159 6150
subst 6145 6146 5672 6151 6160
subst 6145 5672 5427 5686 6161
refl 6141
law 6163
subst 6144 6140 5427 6162 6164
* 5944 1
* 5 5293
= 6166 6167
spec 85 112 5290
spec 6168 5424 6169
subst 6139 6141 5428 6165 6170
refl 6136
law 6172
subst 6138 6130 5428 6171 6173
+ 1 6133
= 6134 6175
= 6132 1
* 1 148
* 5 146
= 6179 59
spec 5843 5 5844
refl 6178
law 6182
subst 6180 148 5422 6181 6183
spec 6168 5 6169
subst 6177 6178 5423 6184 6185
refl 6131
law 6187
subst 6176 6129 5423 6186 6188
subst 6135 6136 6094 6174 6189
* 5944 25
+ 6132 6166
= 6191 6192
* 17 225
* 6194 8
* 6194 5
* 6194 1
+ 6196 6197
= 6195 6198
all 6199
spec 74 5940 1100
spec 6200 5 6201
spec 6193 5424 6202
subst 6128 6131 6094 6190 6203
refl 6125
law 6205
subst 6127 6119 6094 6204 6206
+ 1 6122
= 6123 6208
refl 6120
law 6210
subst 6209 5834 5824 5839 6211
subst 6124 6125 6095 6207 6212
* 5945 1
+ 59 6166
= 6214 6215
spec 79 5940 4859
spec 6216 5489 6217
subst 6093 6120 6095 6213 6218
subst 6093 6095 5950 6118 6219
refl 6090
law 6221
subst 6092 6084 5950 6220 6222
+ 1 6087
= 6088 6224
= 6086 1
* 51 5424
+ 342 6227
* 51 5449
+ 1817 6229
= 6230 1
+ 5 6227
+ 17 6229
= 6233 25
spec 56 5424 1100
refl 6232
law 6236
subst 6234 6227 5424 6235 6237
+ 1 6229
= 6230 6239
spec 56 5 1100
refl 6228
law 6242
subst 6240 342 5 6241 6243
subst 6231 6232 5489 6238 6244
* 51 25
+ 1817 55
= 6246 6247
* 51 8
+ 342 55
= 6249 6250
all 6251
spec 74 51 1100
spec 6252 5 6253
spec 6248 5424 6254
subst 6226 6228 5489 6245 6255
refl 6085
law 6257
subst 6225 6083 5489 6256 6258
subst 6089 6090 5951 6223 6259
* 5946 1
+ 55 6214
= 6261 6262
spec 4951 5941 4952
spec 6263 5489 6264
subst 5948 6085 5951 6260 6265
subst 5948 5951 5871 6082 6266
* 5942 764
* 5946 5418
= 6269 6261
refl 6268
law 6271
subst 6270 764 5489 5849 6272
* 1 5418
= 5419 6274
= 891 1
+ 5941 51
+ 5945 51
= 6278 1
+ 51 5940
+ 1 6280
+ 5 341
+ 51 8
= 6282 6283
spec 34 1 1100
spec 33 51 6285
spec 6284 5940 6286
+ 5940 51
+ 1 6288
+ 5944 51
+ 5 6290
= 6291 8
+ 5944 1
+ 1 5944
= 6293 6294
spec 15 5940 1100
spec 6295 51 6296
refl 6289
law 6298
subst 6292 6288 6280 6297 6299
+ 5945 1
+ 5 6293
= 6301 6302
spec 22 5940 4727
spec 6303 51 6304
subst 6279 6289 6281 6300 6305
subst 6279 6281 5942 6287 6306
s 5941
= 1 6278
+ 5941 0
s 6310
+ 5945 0
s 6312
= 6313 193
add0 5941
law 6315
refl 6311
law 6317
subst 6314 6310 5941 6316 6318
addS 5941 0
law 6320
subst 6279 6311 6308 6319 6321
refl 6277
law 6323
subst 6309 6277 6308 6322 6324
= 891 193
= 231 1
* 5591 1
* 4928 5
= 6329 1
+ 55 622
+ 342 5647
= 6332 1
+ 1 622
+ 5 5647
= 6335 8
spec 5843 1 5844
refl 6334
law 6338
subst 6336 622 5940 6337 6339
+ 1 5647
= 6332 6341
refl 6331
law 6343
subst 6342 55 1 5352 6344
subst 6333 6334 5941 6340 6345
* 4928 1
+ 55 5293
= 6347 6348
spec 4951 112 4952
spec 6349 1 6350
subst 6330 6331 5941 6346 6351
= 231 64
refl 251
law 6354
subst 6353 246 5591 5817 6355
subst 6327 6328 5941 6352 6356
refl 763
law 6358
subst 6326 251 5941 6357 6359
subst 6276 6308 6277 6325 6360
subst 6276 6277 5942 6307 6361
refl 765
law 6363
subst 6275 763 5942 6362 6364
subst 5939 6268 5943 6273 6365
subst 5939 5943 5871 6267 6366
refl 766
law 6368
subst 5938 765 5871 6367 6369
subst 5421 5872 5434 5937 6370
subst 5421 5434 770 5867 6371
gen 6372
gen 6373
gen 6374
gen 6375
mp 775 5416 6376
intro 6377
imp 744 4116
all 6379
imp 6380 89
all 6381
imp 6382 89
imp 204 6383
all 6384
spec 6384 1 1100
spec 92 1 1100
mp 92 6386 6387
intro 6388
imp 263 4116
all 6390
imp 6391 89
all 6392
imp 6393 89
imp 219 6394
imp 6384 6395
all 6396
= 7 0
imp 6398 89
all 6399
imp 6400 89
imp 6401 753
all 6402
imp 6403 89
all 6404
imp 6405 89
imp 97 6406
ind 6384
* 6 112
s 6409
* 6410 1
* 279 0
s 6412
= 6411 6413
imp 6414 89
all 6415
imp 6416 89
imp 6401 6417
all 6418
spec 6404 0 1100
spec 181 1 1100
imp 97 186
imp 360 6422
= 420 17
imp 6424 89
all 6425
imp 6426 89
imp 108 1428
imp 6427 6428
all 6429
spec 125 193 1100
spec 6430 0 6431
spec 6423 1 6432
mp 6401 6433 1100
spec 97 1 1100
mp 97 6434 6435
mp 180 6421 6436
intro 6437
dne 6438
intro 6439
gen 6440
mp 6419 6420 6441
intro 6442
intro 6443
mp 6407 6408 6444
spec 4048 5 4049
mp 102 6446 4051
mp 219 6447 1100
mp 204 1100 6448
= 7 223
imp 6450 89
all 6451
imp 6452 89
* 3529 17
s 6454
= 4126 6455
imp 6456 89
all 6457
imp 6458 89
imp 6453 6459
all 6460
imp 6461 89
all 6462
imp 6463 89
* 709 5
= 6465 4344
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
= 113 112
imp 6472 89
all 6473
imp 6474 89
* 815 5
= 6476 4356
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 4107 6483
imp 4282 6484
imp 3527 6485
imp 3520 6486
imp 3094 1697
imp 613 6488
all 6489
* 910 5
s 4382
= 6491 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 219 6499
imp 3654 6500
imp 6490 6501
imp 3573 6502
all 6503
= 341 512
imp 6505 89
all 6506
imp 6507 89
= 59 915
imp 6509 89
all 6510
imp 6511 89
imp 693 6512
imp 613 6513
all 6514
* 943 5
* 2775 1
s 6517
= 6516 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 219 6525
imp 704 6526
imp 6515 6527
imp 6508 6528
all 6529
all 6530
spec 725 112 1100
spec 6531 17 6532
spec 6504 17 6533
spec 6487 5 6534
mp 689 6535 1100
mp 700 6536 1100
spec 92 17 1100
mp 6475 6537 6538
mp 965 6539 1100
= 7 226
imp 6541 89
all 6542
imp 6543 89
* 4487 17
s 6545
= 4519 6546
imp 6547 89
all 6548
imp 6549 89
imp 6544 6550
all 6551
imp 6552 89
all 6553
imp 6554 89
= 7 476
imp 6556 89
all 6557
imp 6558 89
* 3798 1
* 3829 17
s 6561
= 6560 6562
imp 6563 89
all 6564
imp 6565 89
imp 6559 6566
all 6567
imp 6568 89
all 6569
imp 6570 89
* 127 6546
+ 6572 17
* 4487 6573
s 6574
= 4519 6575
imp 6576 89
all 6577
imp 6578 89
imp 6544 6579
all 6580
* 17 4344
+ 6582 1
spec 6569 6583 1100
* 943 1
= 6585 5
imp 6586 89
all 6587
imp 6588 89
s 4596
* 4180 6590
* 112 6590
+ 6592 5
* 3529 6593
s 6594
= 1 6575
* 4487 1
s 6597
* 127 6598
+ 6599 1
* 4487 6600
s 6601
* 4489 6598
= 6602 6603
* 3829 1
s 6605
* 5 6606
+ 6607 1
* 3829 6608
s 6609
* 3829 5
s 6611
* 6612 6606
= 6610 6613
all 6614
spec 736 3529 1100
spec 6615 112 6616
spec 6604 5 6617
refl 6595
law 6619
subst 6596 6595 6591 6618 6620
= 1 127
imp 6622 89
* 4489 6546
= 4519 6624
imp 6625 89
all 6626
imp 6627 89
* 3829 225
s 6629
= 6585 6630
imp 6631 89
all 6632
imp 6633 89
* 6630 5
= 6585 6635
imp 6636 89
all 6637
imp 6638 89
imp 6634 6639
= 4439 17
imp 6641 89
all 6642
imp 6643 89
= 4439 69
imp 6645 89
all 6646
imp 6647 89
imp 6644 6648
all 6649
* 193 475
s 6651
spec 633 6652 1100
spec 6650 4180 6653
spec 6640 6590 6654
= 7 225
imp 6656 89
all 6657
imp 6658 89
= 6560 6630
imp 6660 89
all 6661
imp 6662 89
imp 4516 6663
spec 6664 1 1100
spec 210 1 1100
spec 209 127 6666
spec 636 1 1100
spec 635 127 6668
mp 6544 6669 1100
mp 2927 6667 6670
mp 6623 6671 1100
mp 6659 6665 6672
mp 4523 6655 6673
mp 6628 1100 6674
intro 6675
* 3829 112
s 6677
* 6630 6678
= 6560 6679
imp 6680 89
all 6681
imp 6682 89
refl 1
law 6684
subst 2235 1 127 1100 6685
* 476 915
s 6687
* 6688 1
= 6689 5
imp 6690 89
all 6691
imp 6692 89
* 6590 4180
= 1 6624
* 4489 1
* 1 4489
= 6696 6697
spec 66 4180 1100
spec 6698 6590 6699
refl 6591
law 6701
subst 6695 6591 6694 6700 6702
* 2745 1
= 6704 6546
imp 6705 89
all 6706
imp 6707 89
= 6689 6678
imp 6709 89
all 6710
imp 6711 89
* 6678 5
= 6689 6713
imp 6714 89
all 6715
imp 6716 89
imp 6712 6717
* 1466 948
s 6719
* 6720 1
= 6721 17
imp 6722 89
all 6723
imp 6724 89
= 6721 69
imp 6726 89
all 6727
imp 6728 89
imp 6725 6729
all 6730
spec 633 2716 1100
spec 6731 6590 6732
spec 6718 4180 6733
* 2716 17
= 6735 6590
spec 6706 17 1100
mp 6736 6737 1100
intro 6738
mp 6708 6734 6739
subst 6693 6694 6591 6703 6740
subst 6683 127 1 6686 6741
mp 6628 1100 6742
intro 6743
mp 6623 6676 6744
intro 6745
dne 6746
subst 6589 6591 6595 6621 6747
intro 6748
gen 6749
mp 6581 6584 6750
intro 6751
mp 6571 1100 6752
intro 6753
gen 6754
mp 6468 1100 6755
intro 6756
dne 6757
mp 6555 1100 6758
intro 6759
gen 6760
mp 6471 6540 6761
intro 6762
dne 6763
mp 6464 1100 6764
intro 6765
gen 6766
mp 6382 6449 6767
intro 6768
dne 6769
intro 6770
intro 6771
gen 6772
mp 6397 6445 6773
mp 6385 6389 6774
intro 6775
intro 6776
gen 6777
gen 6778
mp 762 6378 6779
intro 6780
s 148
* 17 6782
+ 6783 5
* 112 6784
s 6785
= 6786 1
* 17 17
* 5 6788
* 1 6789
* 1 17
+ 6791 5446
+ 6790 6792
+ 51 6793
s 678
* 6795 6782
= 1 6796
= 6796 1
+ 51 5446
+ 51 6791
* 6799 6800
+ 51 5424
+ 51 5422
* 6802 6803
= 6804 1
+ 6790 5446
+ 6800 6806
* 5 5427
+ 6808 5424
+ 6803 6809
= 6810 1
+ 6791 6806
+ 51 6812
+ 5422 6809
+ 51 6814
= 6815 341
+ 6808 1
+ 5422 6817
+ 5422 1
+ 6808 6819
= 6818 6820
+ 5447 8
+ 5447 1
+ 5 6823
= 6822 6824
all 6825
spec 34 6791 1100
spec 6826 6790 6827
spec 6821 5446 6828
refl 6813
law 6830
subst 6816 6812 6793 6829 6831
+ 6803 1
+ 51 6819
= 6833 6834
+ 4947 1
= 6836 6283
all 6837
spec 23 51 1100
spec 6838 6791 6839
spec 6835 6806 6840
subst 6811 6813 6794 6832 6841
* 51 6800
* 5446 6800
+ 6843 6844
* 51 6803
* 5424 6803
+ 6846 6847
= 6848 1
+ 6800 6844
+ 6803 6847
= 6851 6833
= 6847 1
+ 5446 6790
+ 5424 1
+ 1 5424
= 6855 6856
spec 15 5446 1100
spec 6857 6790 6858
* 5446 6791
+ 5744 6860
* 5424 51
* 5424 5422
+ 6862 6863
= 6864 1
+ 5446 6860
+ 5424 6863
= 6867 6855
= 6863 1
* 1 6788
* 5 6870
* 5 5426
* 17 6872
= 6873 1
* 64 6788
spec 5753 6788 5754
* 59 6788
* 69 5426
* 1 5426
= 6878 6879
= 70 6791
spec 66 5 1100
spec 6881 1 6882
refl 6877
law 6884
subst 6880 59 64 6883 6885
= 1 6878
* 148 1
* 112 59
= 6888 6889
all 6890
spec 86 5 1100
spec 6891 1 6892
spec 84 6788 6893
subst 6887 6877 6871 6894 6885
subst 6874 6877 6875 6886 6895
subst 6874 6875 6790 6876 6896
* 17 6791
* 5 6898
* 112 5422
* 17 6900
= 6901 70
= 6900 1
* 6791 17
* 5422 1
* 5 622
= 6905 6906
spec 85 17 5290
spec 6907 17 6908
* 70 17
* 148 112
= 6911 5940
= 622 5940
spec 66 17 1100
spec 6913 1 6914
refl 6910
law 6916
subst 6912 70 6791 6915 6917
= 1 6911
spec 5683 1 5684
spec 6890 17 6920
subst 6919 6910 6898 6921 6917
subst 6903 6910 6904 6918 6922
subst 6903 6904 6870 6909 6923
refl 6899
law 6925
subst 6902 6898 6870 6924 6926
* 17 622
= 5771 6928
spec 6891 17 6892
spec 6929 6791 6930
subst 6869 6899 6871 6927 6931
subst 6869 6871 6790 6897 6932
refl 6866
law 6934
subst 6868 6860 6790 6933 6935
+ 1 6863
= 6864 6937
spec 53 5446 1100
refl 6861
law 6940
subst 6938 5744 5446 6939 6941
subst 6865 6866 6854 6936 6942
* 5424 341
+ 6862 5771
= 6944 6945
* 5449 8
* 5449 5
+ 6948 5677
= 6947 6949
all 6950
spec 74 5446 1100
spec 6951 51 6952
spec 6946 6791 6953
subst 6853 6861 6854 6943 6954
subst 6853 6854 6806 6859 6955
refl 6850
law 6957
subst 6852 6844 6806 6956 6958
+ 1 6847
= 6848 6960
= 6846 1
* 51 51
* 51 6791
+ 6963 6964
* 51 5422
+ 6963 6966
= 6967 1
+ 51 6964
+ 51 6966
= 6970 341
spec 56 6791 1100
refl 6969
law 6973
subst 6971 6964 6791 6972 6974
+ 1 6966
= 6967 6976
spec 56 51 1100
refl 6965
law 6979
subst 6977 6963 51 6978 6980
subst 6968 6969 6800 6975 6981
* 51 341
+ 6963 55
= 6983 6984
spec 6252 51 6253
spec 6985 6791 6986
subst 6962 6965 6800 6982 6987
refl 6845
law 6989
subst 6961 6843 6800 6988 6990
subst 6849 6850 6807 6959 6991
* 6802 1
+ 55 5771
= 6993 6994
spec 4951 5446 4952
spec 6995 6800 6996
subst 6805 6845 6807 6992 6997
subst 6805 6807 6794 6842 6998
* 6799 727
* 6802 6782
= 7001 6993
= 6782 1
+ 6791 51
+ 1 5422
= 6819 7005
spec 15 6791 1100
spec 7006 51 7007
s 6791
+ 5422 51
= 1 7010
= 7010 1
+ 6791 0
s 7013
+ 5422 0
s 7015
= 7016 193
add0 6791
law 7018
refl 7014
law 7020
subst 7017 7013 6791 7019 7021
addS 6791 0
law 7023
subst 7012 7014 7009 7022 7024
refl 7004
law 7026
subst 7011 7004 7009 7025 7027
= 6782 193
refl 727
law 7030
subst 7029 70 6791 6915 7031
subst 7003 7009 7004 7028 7032
subst 7003 7004 6800 7008 7033
refl 7000
law 7035
subst 7002 727 6800 7034 7036
* 1 6782
= 6796 7038
= 6795 1
+ 5446 51
spec 6857 51 6858
s 5446
+ 5424 51
= 1 7044
= 7044 1
+ 5446 0
s 7047
+ 5424 0
s 7049
= 7050 193
add0 5446
law 7052
refl 7048
law 7054
subst 7051 7047 5446 7053 7055
addS 5446 0
law 7057
subst 7046 7048 7043 7056 7058
refl 7041
law 7060
subst 7045 7041 7043 7059 7061
= 6795 193
spec 6913 5 6914
refl 732
law 7065
subst 7063 69 5446 7064 7066
subst 7040 7043 7041 7062 7067
subst 7040 7041 6799 7042 7068
refl 733
law 7070
subst 7039 732 6799 7069 7071
subst 6798 7000 6801 7037 7072
subst 6798 6801 6794 6999 7073
subst 6797 733 6794 7074 7071
+ 6793 51
+ 5422 5424
+ 6808 7077
+ 7078 51
= 7079 1
+ 51 6792
+ 6790 7081
+ 6808 341
+ 51 6817
= 7083 7084
* 17 5452
+ 7086 8
+ 7086 1
+ 5 7088
= 7087 7089
all 7090
spec 34 6790 1100
spec 7091 51 7092
spec 7085 6792 7093
+ 6792 51
+ 6790 7095
+ 7077 51
+ 6808 7097
= 7098 6817
= 7097 1
+ 6791 6799
+ 5422 341
= 7102 6834
spec 6826 51 6827
spec 7103 5446 7104
+ 6791 7041
+ 5422 7044
= 7107 6819
refl 7106
law 7109
subst 7108 7041 6799 7042 7110
+ 7077 1
+ 5422 6855
= 7112 7113
+ 5447 5
+ 7115 1
= 7116 6822
all 7117
spec 23 6791 1100
spec 7118 5446 7119
spec 7114 51 7120
subst 7100 7106 7101 7111 7121
subst 7100 7101 7081 7105 7122
refl 7096
law 7124
subst 7099 7095 7081 7123 7125
+ 7078 1
+ 6808 7112
= 7127 7128
+ 7086 5
+ 7130 1
= 7131 7087
all 7132
spec 23 6790 1100
spec 7133 6792 7134
spec 7129 51 7135
subst 7080 7096 7082 7126 7136
subst 7080 7082 6794 7094 7137
s 6793
= 1 7079
+ 6793 0
s 7141
+ 7078 0
s 7143
= 7144 193
add0 6793
law 7146
refl 7142
law 7148
subst 7145 7141 6793 7147 7149
addS 6793 0
law 7151
subst 7080 7142 7139 7150 7152
refl 7076
law 7154
subst 7140 7076 7139 7153 7155
= 6786 193
= 6785 1
* 1 5446
+ 7159 5
+ 1 7160
* 17 7161
* 5 5424
+ 7163 17
+ 5 7164
* 112 7165
= 7166 1
* 17 7160
+ 70 7168
* 112 7164
+ 148 7170
= 7171 1
+ 6791 7168
+ 5422 7170
= 7174 6819
= 7170 1
* 17 7159
+ 7177 69
* 112 7163
+ 7179 678
= 7180 1
+ 6790 69
+ 6808 678
= 7183 6817
refl 7182
law 7185
subst 7184 69 5446 7064 7186
+ 1 678
= 7180 7188
= 7179 1
* 17 5446
* 1 7191
* 5 6140
= 7193 59
= 6140 1
* 5446 17
spec 6929 17 6930
* 69 17
= 6146 5940
refl 7198
law 7200
subst 7199 69 5446 7064 7201
= 1 6146
* 678 1
* 112 70
= 7204 7205
spec 5683 5 5684
spec 7206 17 7207
subst 7203 7198 7191 7208 7201
subst 7195 7198 7196 7202 7209
subst 7195 7196 6789 7197 7210
refl 7192
law 7212
subst 7194 7191 6789 7211 7213
* 6791 5446
spec 6907 5446 6908
* 70 5446
* 148 5424
= 7218 5425
refl 7217
law 7220
subst 7219 70 6791 6915 7221
= 1 7218
spec 6890 5446 6920
subst 7223 7217 7177 7224 7221
subst 7190 7217 7215 7222 7225
subst 7190 7215 7192 7216 7226
subst 7190 7192 6790 7214 7227
refl 7178
law 7229
subst 7189 7177 6790 7228 7230
subst 7181 7182 6806 7187 7231
+ 7163 1
* 112 7233
+ 7179 622
= 7234 7235
spec 5650 7159 5651
spec 7236 5 7237
subst 7176 7178 6806 7232 7238
refl 7173
law 7240
subst 7175 7168 6806 7239 7241
+ 1 7170
= 7171 7243
refl 7169
law 7245
subst 7244 70 6791 6915 7246
subst 7172 7173 6812 7242 7247
spec 5650 1 5651
spec 4795 7160 7249
subst 7167 7169 6812 7248 7250
subst 7167 6812 6793 6829 7251
= 6785 622
= 6784 1
+ 7160 1
+ 7164 5
= 7256 1
+ 7159 13
+ 7163 8
+ 5 7233
= 7259 7260
* 17 5449
+ 7262 8
+ 7262 1
+ 5 7264
= 7263 7265
all 7266
spec 34 7159 1100
spec 7267 1 7268
spec 7261 5 7269
+ 7159 8
+ 7163 18
= 7272 7233
refl 7271
law 7274
subst 7273 8 13 4997 7275
+ 7164 1
+ 7163 25
= 7277 7278
+ 7262 5
+ 7280 1
= 7281 7263
all 7282
spec 23 7159 1100
spec 7283 5 7284
spec 7279 1 7285
subst 7257 7271 7258 7276 7286
subst 7257 7258 7161 7270 7287
= 6784 13
= 6783 1
* 5 6800
* 17 6803
= 7292 1
+ 5 7159
spec 4085 7159 4086
* 5 6791
+ 4779 7296
* 17 5422
+ 4782 7298
= 7299 1
+ 5 7296
+ 17 7298
= 7302 25
= 7298 1
* 64 17
spec 5753 17 5754
* 59 17
* 69 112
= 7308 5940
refl 7307
law 7310
subst 7309 59 64 6883 7311
= 1 7308
spec 84 17 6893
subst 7313 7307 7296 7314 7311
subst 7304 7307 7305 7312 7315
subst 7304 7305 7159 7306 7316
refl 7301
law 7318
subst 7303 7296 7159 7317 7319
+ 1 7298
= 7299 7321
refl 7297
law 7323
subst 7322 4779 5 4805 7324
subst 7300 7301 7294 7320 7325
spec 4812 6791 4813
subst 7293 7297 7294 7326 7327
subst 7293 7294 7160 7295 7328
= 6783 70
refl 728
law 7331
subst 7330 727 6800 7034 7332
subst 7290 7291 7160 7329 7333
refl 729
law 7335
subst 7289 728 7160 7334 7336
subst 7254 7255 7161 7288 7337
refl 730
law 7339
subst 7253 729 7161 7338 7340
subst 7158 7162 6793 7252 7341
refl 731
law 7343
subst 7157 730 6793 7342 7344
subst 6787 7139 7076 7156 7345
subst 6787 7076 6794 7138 7346
subst 6787 6794 733 7075 7347
gen 7348
gen 7349
gen 7350
mp 737 6781 7351
intro 7352
* 1939 5
* 2716 1
s 7355
= 7354 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
= 58 225
imp 7364 89
all 7365
spec 3526 193 1100
spec 450 1 1100
mp 450 7367 7368
= 113 127
imp 7370 89
all 7371
imp 7372 89
imp 861 186
imp 3407 7374
spec 6430 17 6431
spec 7375 112 7376
+ 193 5
= 7378 17
spec 742 5 1100
+ 6 17
= 7381 1
+ 51 13
+ 168 5
= 1 7384
= 7384 1
+ 51 17
+ 7387 5
= 7388 1
+ 51 18
= 7390 341
refl 6283
law 7392
subst 7391 8 13 4997 7393
+ 7387 1
+ 51 25
= 7395 7396
spec 6838 5 6839
spec 7397 1 7398
subst 7389 6283 7383 7394 7399
= 7384 13
= 168 1
+ 5 51
spec 4085 51 4086
+ 17 51
= 1 7405
= 7405 1
+ 5 0
s 7408
+ 17 0
s 7410
= 7411 193
add0 5
law 7413
refl 7409
law 7415
subst 7412 7408 5 7414 7416
addS 5 0
law 7418
subst 7407 7409 6 7417 7419
refl 7403
law 7421
subst 7406 7403 6 7420 7422
subst 7402 7403 4947 7404 7423
refl 7
law 7425
subst 7401 6 4947 7424 7426
subst 7386 6836 7383 7400 7427
subst 7385 7 7383 7428 7426
+ 341 5
spec 6838 1 6839
spec 6837 5 7431
= 7381 42
= 6 1
+ 1 51
spec 15 1 1100
spec 14 51 7436
= 1 7403
= 7403 1
s 1392
= 7409 193
add0 1
law 7442
refl 7440
law 7444
subst 7441 1392 1 7443 7445
addS 1 0
law 7447
subst 7439 7440 193 7446 7448
refl 7435
law 7450
subst 7438 7435 193 7449 7451
subst 7434 7435 341 7437 7452
refl 7378
law 7454
subst 7433 193 341 7453 7455
subst 7382 7430 7383 7432 7456
subst 7382 7383 7 7429 7457
subst 7382 7 17 1100 7458
mp 7379 7380 7459
intro 7460
mp 744 7377 7461
mp 7373 7462 1100
mp 4107 7369 7463
* 3676 5
s 6704
= 7465 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
all 7471
imp 7472 89
* 1939 1
* 1938 1938
* 1938 7475
s 7476
= 7474 7477
imp 7478 89
all 7479
= 341 1938
imp 7481 89
all 7482
imp 7483 89
spec 676 705 1100
= 341 231
imp 7486 89
all 7487
imp 7488 89
imp 613 7489
imp 4290 7490
spec 620 168 1100
spec 7491 225 7492
mp 4286 7493 4321
mp 3573 7494 1100
mp 7484 7485 7495
* 226 915
s 7497
* 7498 5
s 6689
= 7499 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
* 223 17
* 223 3675
* 7508 7509
+ 7510 5
* 3676 7511
= 7512 7466
imp 7513 89
all 7514
imp 7515 89
* 246 5
* 246 1938
* 7517 7518
+ 7519 1
spec 7505 7520 1100
* 1939 7520
* 2716 7519
s 7523
= 7522 7524
spec 7514 7519 1100
= 7512 1
* 1939 7519
+ 7528 7474
* 3676 7510
+ 7530 7465
= 7531 1
+ 7528 7477
* 3675 3675
* 3675 7534
s 7535
+ 7530 7536
= 7537 1
* 814 7519
s 7539
+ 7528 7540
* 2629 7510
s 7542
+ 7530 7543
= 7544 1
+ 1939 814
* 7546 7519
s 7547
+ 3676 2629
* 7549 7510
s 7550
* 1 7510
s 7552
= 7551 7553
= 1 2745
= 2745 1
+ 246 168
* 7557 475
s 7558
+ 223 246
* 7560 512
s 7561
= 7562 1
+ 1938 814
s 7564
= 1 7549
+ 3676 1
+ 3675 1
s 7568
= 7567 7569
spec 11 1938 1100
spec 7570 814 7571
refl 7546
law 7573
subst 7566 7546 7565 7572 7574
= 7562 193
* 7560 1
+ 234 251
= 7577 7578
+ 226 5
* 7580 1
* 226 1
+ 7582 59
= 7581 7583
all 7584
spec 80 246 1100
spec 7585 168 7586
spec 7579 475 7587
refl 7559
law 7589
subst 7576 7558 7564 7588 7590
subst 7563 7565 7546 7575 7591
* 1 512
s 7593
= 2745 7594
+ 246 17
s 7596
= 1 7560
addS 246 17
law 7599
refl 7557
law 7601
subst 7598 7557 7597 7600 7602
= 226 193
+ 223 112
= 1 7605
refl 7596
law 7607
subst 7606 7596 127 1100 7608
refl 223
law 7610
subst 7604 127 7596 7609 7611
subst 4959 7597 7557 7603 7612
refl 2716
law 7614
subst 7595 223 7557 7613 7615
subst 7556 7559 7546 7592 7616
subst 7555 2716 7546 7617 7615
refl 7548
law 7619
subst 7554 7546 2716 7618 7620
+ 7528 7539
s 7622
+ 7530 7542
s 7624
= 7625 193
= 1 7550
* 7549 1
* 3676 1
* 2629 1
+ 7629 7630
= 7628 7631
+ 7498 5
* 7633 1
* 7498 1
+ 7635 59
= 7634 7636
all 7637
spec 80 1939 1100
spec 7638 814 7639
spec 7632 7519 7640
refl 7547
law 7642
subst 7627 7547 7622 7641 7643
refl 7623
law 7645
subst 7626 7622 7547 7644 7646
addS 7528 7539
law 7648
subst 7545 7623 7548 7647 7649
subst 7545 7548 7524 7621 7650
+ 7530 193
= 7537 7652
= 1 7542
= 7542 1
* 168 7517
* 475 7518
* 7656 7657
* 512 7509
* 1 7659
= 7660 7535
* 246 7508
= 1 7662
= 7662 1
* 168 5
* 246 7665
* 246 17
* 223 7667
= 7668 234
refl 7666
law 7670
subst 7669 7665 475 1100 7671
+ 7163 5422
+ 5446 7673
+ 5 7674
= 1 7668
= 7668 1
+ 5 5446
* 5591 7678
* 4928 5429
= 7680 1
+ 7678 7673
+ 5429 1
+ 17 6855
= 7683 7684
spec 4684 5446 4685
spec 7685 7673 7686
* 51 7678
* 112 7678
+ 7688 7689
* 51 5429
* 127 5429
+ 7691 7692
= 7693 1
+ 7678 7689
+ 5429 7692
= 7696 7683
= 7692 1
+ 5422 7163
+ 1 5447
= 6823 7700
spec 15 5422 1100
spec 7701 7163 7702
* 112 5446
+ 148 7704
* 127 5424
+ 146 7706
= 7707 1
+ 5422 7704
+ 5447 7706
= 7710 6823
= 7706 1
* 5 678
* 17 5417
= 7714 70
refl 7713
law 7716
subst 7715 678 5424 5845 7717
* 5422 17
* 5447 1
* 17 5293
= 7720 7721
spec 6891 112 6892
spec 7722 17 7723
* 148 17
* 146 112
= 7726 5940
refl 7725
law 7728
subst 7727 148 5422 6181 7729
= 1 7726
* 146 1
* 127 70
= 7732 7733
spec 6156 5 6157
spec 7734 17 7735
subst 7731 7725 7704 7736 7729
subst 7712 7725 7719 7730 7737
subst 7712 7719 7713 7724 7738
subst 7712 7713 7163 7718 7739
refl 7709
law 7741
subst 7711 7704 7163 7740 7742
+ 1 7706
= 7707 7744
refl 7705
law 7746
subst 7745 148 5422 6181 7747
subst 7708 7709 7699 7743 7748
* 127 25
+ 146 5293
= 7750 7751
* 225 8
+ 5295 4944
= 7753 7754
all 7755
spec 74 112 1100
spec 7756 5 7757
spec 7752 5446 7758
subst 7698 7705 7699 7749 7759
subst 7698 7699 7673 7703 7760
refl 7695
law 7762
subst 7697 7689 7673 7761 7763
+ 1 7692
= 7693 7765
= 7691 1
* 51 5446
+ 342 7768
+ 1817 6227
= 7770 1
+ 5 7768
+ 17 6227
= 7773 25
spec 56 5446 1100
refl 7772
law 7776
subst 7774 7768 5446 7775 7777
+ 1 6227
= 7770 7779
refl 7769
law 7781
subst 7780 342 5 6241 7782
subst 7771 7772 7678 7778 7783
spec 6248 5446 6254
subst 7767 7769 7678 7784 7785
refl 7690
law 7787
subst 7766 7688 7678 7786 7788
subst 7694 7695 7682 7764 7789
spec 6349 7678 6350
subst 7681 7690 7682 7790 7791
subst 7681 7682 7675 7687 7792
* 5591 7665
* 4928 7667
= 7795 6347
= 7667 1
* 7387 5
* 5591 17
= 7799 1
+ 342 69
+ 1817 678
= 7802 1
+ 5 69
+ 17 678
= 7805 25
refl 7804
law 7807
subst 7806 69 5446 7064 7808
= 7802 7188
refl 7801
law 7811
subst 7810 342 5 6241 7812
subst 7803 7804 7678 7809 7813
= 6328 6331
spec 4951 17 4952
spec 7815 5 7816
subst 7800 7801 7678 7814 7817
= 7667 6791
= 246 1
spec 3211 51 3212
= 1 5799
= 5799 1
= 5804 193
add0 17
law 7825
refl 7411
law 7827
subst 7824 7410 17 7826 7828
addS 17 0
law 7830
subst 7823 7411 168 7829 7831
refl 7405
law 7833
subst 7822 7405 168 7832 7834
subst 7820 7405 7387 7821 7835
refl 7665
law 7837
subst 7819 168 7387 7836 7838
subst 7797 7798 7678 7818 7839
refl 7794
law 7841
subst 7796 7665 7678 7840 7842
* 1 7667
= 7668 7844
subst 7845 246 5591 5817 7671
subst 7677 7794 7679 7843 7846
subst 7677 7679 7675 7793 7847
subst 7676 7666 7675 7848 7671
+ 5 5422
* 7387 7850
+ 17 5447
* 5591 7852
= 7853 1
+ 5446 7163
+ 7850 7855
+ 5424 7262
+ 7852 7857
= 7858 1
+ 5422 7855
+ 5 7860
+ 5447 7857
+ 17 7862
= 7863 25
= 7862 1
+ 5446 7699
+ 5447 7262
+ 5424 7867
= 7868 6855
refl 7866
law 7870
subst 7869 7699 7673 7703 7871
+ 5447 6855
+ 5424 6823
= 7873 7874
+ 5562 8
+ 5562 1
+ 5 7877
= 7876 7878
all 7879
spec 34 5422 1100
spec 7880 5446 7881
spec 7875 7163 7882
subst 7865 7866 7674 7872 7883
refl 7861
law 7885
subst 7864 7860 7674 7884 7886
+ 7852 1
+ 17 6823
= 7888 7889
spec 4684 5422 4685
spec 7890 7855 7891
subst 7859 7861 7675 7887 7892
* 51 7850
* 17 7850
+ 7894 7895
* 51 7852
* 112 7852
+ 7897 7898
= 7899 1
+ 7850 7895
+ 7852 7898
= 7902 7888
= 7898 1
+ 69 7298
* 112 5447
+ 678 7906
= 7907 1
+ 5446 7298
+ 5424 7906
= 7910 6855
= 7906 1
* 5446 112
spec 6929 112 6930
* 678 127
= 7915 5285
refl 7308
law 7917
subst 7916 69 5446 7064 7918
= 1 7915
spec 7206 112 7207
subst 7920 7308 7298 7921 7918
subst 7912 7308 7913 7919 7922
subst 7912 7913 7163 7914 7923
refl 7909
law 7925
subst 7911 7298 7163 7924 7926
+ 1 7906
= 7907 7928
refl 7905
law 7930
subst 7929 69 5446 7064 7931
subst 7908 7909 7855 7927 7932
* 112 25
+ 678 622
= 7934 7935
spec 5650 5 5651
spec 7936 5422 7937
subst 7904 7905 7855 7933 7938
refl 7901
law 7940
subst 7903 7895 7855 7939 7941
+ 1 7898
= 7899 7943
= 7897 1
+ 342 6966
* 51 5447
+ 1817 7947
= 7948 1
+ 5 6966
+ 17 7947
= 7951 25
spec 56 5422 1100
refl 7950
law 7954
subst 7952 6966 5422 7953 7955
+ 1 7947
= 7948 7957
refl 7946
law 7959
subst 7958 342 5 6241 7960
subst 7949 7950 7850 7956 7961
spec 6248 5422 6254
subst 7945 7946 7850 7962 7963
refl 7896
law 7965
subst 7944 7894 7850 7964 7966
subst 7900 7901 7856 7942 7967
spec 7815 7850 7816
subst 7854 7896 7856 7968 7969
subst 7854 7856 7675 7893 7970
* 7387 7517
* 5591 7508
= 7973 6328
= 7508 1
* 5591 5
* 4928 17
= 7977 1
+ 342 148
+ 1817 146
= 7980 1
+ 5 148
+ 17 146
= 7983 25
refl 7982
law 7985
subst 7984 148 5422 6181 7986
+ 1 146
= 7980 7988
refl 7979
law 7990
subst 7989 342 5 6241 7991
subst 7981 7982 7850 7987 7992
spec 6349 5 6350
subst 7978 7979 7850 7993 7994
= 7508 6791
refl 7517
law 7997
subst 7996 246 5591 5817 7998
subst 7975 7976 7850 7995 7999
refl 7972
law 8001
subst 7974 7517 7850 8000 8002
* 1 7508
= 7662 8004
refl 7656
law 8006
subst 8005 168 7387 7836 8007
subst 7664 7972 7851 8003 8008
subst 7664 7851 7675 7971 8009
subst 7664 7675 7666 7849 8010
subst 7664 7666 1938 7672 8011
subst 7663 7656 1938 8012 8007
* 3675 1
= 8014 7535
= 1 7659
= 7659 1
* 475 246
* 8018 1938
* 512 223
* 8020 3675
* 1 3675
= 8021 8022
* 512 1
= 8024 7593
spec 66 475 1100
spec 8025 246 8026
refl 8019
law 8028
subst 8023 8018 1938 8027 8029
= 1 8021
* 8020 1
* 512 234
= 8032 8033
* 915 5
* 8035 1
* 915 59
= 8036 8037
all 8038
spec 86 475 1100
spec 8039 246 8040
spec 8034 1938 8041
subst 8031 8019 7657 8042 8029
subst 8017 8019 7475 8030 8043
refl 7657
law 8045
subst 8016 7657 7475 8044 8046
refl 7476
law 8048
subst 8015 7475 7657 8047 8049
subst 7661 1938 7656 8013 8050
* 7508 1
* 2629 8052
* 7662 8024
= 8053 8054
* 2675 59
* 915 1
* 231 8057
= 8056 8058
all 8059
* 226 17
* 8061 59
* 520 70
= 8062 8063
all 8064
all 8065
spec 684 168 1100
spec 8066 475 8067
spec 8060 7517 8068
spec 8055 7518 8069
subst 7655 7658 7476 8051 8070
refl 7539
law 8072
subst 7654 7539 7476 8071 8073
refl 7533
law 8075
subst 7653 7476 7539 8074 8076
subst 7538 7541 7524 7651 8077
+ 7530 1
= 7531 8079
refl 7529
law 8081
subst 8080 7474 7477 1100 8082
subst 7532 7533 7524 8078 8083
+ 7510 1
* 3676 8085
+ 7530 7629
= 8086 8087
* 7498 8
+ 7499 7635
= 8089 8090
all 8091
spec 74 1939 1100
spec 8092 7519 8093
spec 8088 1 8094
subst 7527 7529 7524 8084 8095
mp 7525 7526 8096
intro 8097
mp 7516 7521 8098
intro 8099
mp 7507 1100 8100
intro 8101
gen 8102
mp 7480 7496 8103
intro 8104
dne 8105
mp 7473 1100 8106
intro 8107
gen 8108
mp 7366 7464 8109
intro 8110
dne 8111
mp 7363 1100 8112
intro 8113
gen 8114
mp 218 1100 8115
intro 8116
dne 8117
intro 8118
intro 8119
intro 8120
intro 8121
gen 8122
gen 8123
gen 8124
gen 8125
mp 726 7353 8126
intro 8127
* 5417 69
= 8129 1
* 112 83
* 112 69
* 127 8132
= 8133 1
* 112 5752
* 146 148
= 1 8136
spec 7734 70 7735
refl 680
law 8139
subst 8137 680 8135 8138 8140
= 8133 5293
= 8132 1
* 17 148
= 1 8144
= 8144 1
= 8144 70
refl 5752
law 8148
subst 8147 70 6791 6915 8149
subst 8146 7296 7159 7317 8150
subst 8145 5752 7159 8151 8149
* 17 64
= 7704 1
* 1 69
= 7713 59
refl 8155
law 8157
subst 8156 69 5446 7064 8158
* 6791 5
spec 6907 5 6908
* 70 5
= 7725 6791
refl 8162
law 8164
subst 8163 70 6791 6915 8165
= 1 7725
spec 6890 5 6920
subst 8167 8162 8153 8168 8165
subst 8154 8162 8160 8166 8169
subst 8154 8160 8155 8161 8170
subst 8154 8155 7159 8159 8171
= 8132 622
refl 83
law 8174
subst 8173 59 64 6883 8175
subst 8143 8153 7159 8172 8176
subst 8143 7159 5752 8152 8177
refl 8131
law 8179
subst 8142 83 5752 8178 8180
subst 8134 8135 680 8141 8181
spec 6155 59 6158
subst 8130 8131 680 8182 8183
gen 8184
gen 8185
gen 8186
gen 8187
mp 685 8128 8188
intro 8189
spec 667 1 1100
mp 613 8191 1100
* 168 1
* 17 6788
s 8194
= 8193 8195
imp 8196 89
all 8197
imp 8198 89
s 59
* 6 8200
= 8201 671
spec 8197 8200 1100
s 64
* 193 8204
* 1 1
* 1 8206
s 8207
= 8205 8208
subst 373 5 193 1100 2276
* 6 5
s 8211
* 380 8212
= 8213 1
+ 8206 8207
+ 8206 8215
+ 8206 8216
+ 1 8217
+ 1 8218
+ 1 8219
+ 51 8220
+ 51 8221
* 193 193
* 193 8223
s 8224
* 6 6
* 6 8226
s 8227
= 1 8228
= 8228 1
+ 8221 51
+ 669 670
+ 669 8232
+ 669 8233
+ 5 8234
+ 5 8235
+ 5 8236
+ 51 8237
+ 8238 51
= 8239 1
+ 8220 51
+ 51 8241
+ 8237 51
+ 51 8243
= 8244 341
= 8243 1
+ 51 8219
+ 1 8247
spec 6284 8219 6286
+ 8219 51
+ 1 8250
+ 8236 51
+ 5 8252
= 8253 8
= 8252 1
+ 51 8218
+ 1 8256
spec 6284 8218 6286
+ 8218 51
+ 1 8259
+ 8235 51
+ 5 8261
= 8262 8
= 8261 1
+ 51 8217
+ 1 8265
spec 6284 8217 6286
+ 8217 51
+ 1 8268
+ 8234 51
+ 5 8270
= 8271 8
= 8270 1
+ 51 8216
+ 8206 8274
+ 669 341
+ 669 1
+ 51 8277
= 8276 8278
+ 6788 8
+ 6788 1
+ 5 8281
= 8280 8282
all 8283
spec 34 8206 1100
spec 8284 51 8285
spec 8279 8216 8286
+ 8216 51
+ 8206 8288
+ 8233 51
+ 669 8290
= 8291 8277
= 8290 1
+ 51 8215
+ 8206 8294
spec 8279 8215 8286
+ 8215 51
+ 8206 8297
+ 8232 51
+ 669 8299
= 8300 8277
= 8299 1
+ 51 8207
+ 8206 8303
spec 8279 8207 8286
+ 8207 51
+ 8206 8306
+ 670 51
+ 669 8308
= 8309 8277
+ 670 1
+ 1 670
= 8311 8312
spec 15 8207 1100
spec 8313 51 8314
refl 8307
law 8316
subst 8310 8306 8303 8315 8317
+ 8232 1
+ 669 8311
= 8319 8320
+ 6788 5
+ 8322 1
= 8323 8280
all 8324
spec 23 8206 1100
spec 8325 8207 8326
spec 8321 51 8327
subst 8302 8307 8304 8318 8328
subst 8302 8304 8294 8305 8329
refl 8298
law 8331
subst 8301 8297 8294 8330 8332
+ 8233 1
+ 669 8319
= 8334 8335
spec 8325 8215 8326
spec 8336 51 8337
subst 8293 8298 8295 8333 8338
subst 8293 8295 8274 8296 8339
refl 8289
law 8341
subst 8292 8288 8274 8340 8342
+ 8234 1
+ 669 8334
= 8344 8345
spec 8325 8216 8326
spec 8346 51 8347
subst 8273 8289 8275 8343 8348
subst 8273 8275 8265 8287 8349
refl 8269
law 8351
subst 8272 8268 8265 8350 8352
+ 8235 1
+ 5 8344
= 8354 8355
spec 22 8217 4727
spec 8356 51 8357
subst 8264 8269 8266 8353 8358
subst 8264 8266 8256 8267 8359
refl 8260
law 8361
subst 8263 8259 8256 8360 8362
+ 8236 1
+ 5 8354
= 8364 8365
spec 22 8218 4727
spec 8366 51 8367
subst 8255 8260 8257 8363 8368
subst 8255 8257 8247 8258 8369
refl 8251
law 8371
subst 8254 8250 8247 8370 8372
+ 8237 1
+ 5 8364
= 8374 8375
spec 22 8219 4727
spec 8376 51 8377
subst 8246 8251 8248 8373 8378
subst 8246 8248 8221 8249 8379
refl 8242
law 8381
subst 8245 8241 8221 8380 8382
+ 8238 1
+ 51 8374
= 8384 8385
spec 6838 8220 6839
spec 8386 51 8387
subst 8240 8242 8222 8383 8388
s 8221
= 1 8239
+ 8221 0
s 8392
+ 8238 0
s 8394
= 8395 193
add0 8221
law 8397
refl 8393
law 8399
subst 8396 8392 8221 8398 8400
addS 8221 0
law 8402
subst 8240 8393 8390 8401 8403
refl 8231
law 8405
subst 8391 8231 8390 8404 8406
= 8228 193
= 8227 1
+ 1 8206
+ 1 8410
+ 51 8411
* 341 8412
+ 5 669
+ 5 8414
+ 51 8415
* 4947 8416
= 8417 1
+ 1 8216
+ 8412 8419
+ 5 8233
+ 8416 8421
= 8422 1
+ 8411 8419
+ 51 8424
+ 8415 8421
+ 51 8426
= 8427 341
= 8426 1
+ 8410 8419
+ 1 8430
+ 8414 8421
+ 5 8432
= 8433 8
= 8432 1
+ 8206 8419
+ 1 8436
+ 669 8421
+ 5 8438
= 8439 8
+ 669 8
+ 5 8277
= 8441 8442
spec 8284 1 8285
spec 8443 8216 8444
refl 8437
law 8446
subst 8440 8436 8218 8445 8447
+ 8414 1
= 8449 8442
spec 22 8206 4727
spec 8450 8419 8451
subst 8435 8437 8219 8448 8452
refl 8431
law 8454
subst 8434 8430 8219 8453 8455
+ 8415 1
+ 5 8449
= 8457 8458
spec 22 8410 4727
spec 8459 8419 8460
subst 8429 8431 8220 8456 8461
refl 8425
law 8463
subst 8428 8424 8220 8462 8464
+ 8416 1
+ 51 8457
= 8466 8467
spec 6838 8411 6839
spec 8468 8419 8469
subst 8423 8425 8221 8465 8470
* 51 8412
* 1 8412
+ 8472 8473
* 51 8416
* 5 8416
+ 8475 8476
= 8477 1
+ 8412 8473
+ 8416 8476
= 8480 8466
= 8476 1
* 1 8411
+ 52 8483
* 5 8415
+ 4779 8485
= 8486 1
+ 1 8483
+ 5 8485
= 8489 8
= 8485 1
* 1 8410
+ 8206 8492
* 5 8414
+ 669 8494
= 8495 8277
* 5 8
+ 669 59
= 8497 8498
spec 73 1 4833
spec 8499 8206 8500
refl 8493
law 8502
subst 8496 8492 8215 8501 8503
spec 8499 8410 8500
subst 8491 8493 8216 8504 8505
refl 8488
law 8507
subst 8490 8483 8216 8506 8508
+ 1 8485
= 8486 8510
refl 8484
law 8512
subst 8511 52 1 4841 8513
subst 8487 8488 8419 8509 8514
spec 4848 8411 4849
subst 8482 8484 8419 8515 8516
refl 8479
law 8518
subst 8481 8473 8419 8517 8519
+ 1 8476
= 8477 8521
= 8475 1
* 51 8411
+ 6963 8524
* 51 8415
+ 6963 8526
= 8527 1
+ 51 8524
+ 51 8526
= 8530 341
= 8526 1
* 51 8410
+ 55 8533
* 51 8414
+ 342 8535
= 8536 1
+ 1 8533
+ 5 8535
= 8539 8
= 8535 1
* 51 8206
+ 55 8542
* 51 669
+ 342 8544
= 8545 1
+ 1 8542
+ 5 8544
= 8548 8
spec 56 8206 1100
refl 8547
law 8551
subst 8549 8542 8206 8550 8552
+ 1 8544
= 8545 8554
refl 8543
law 8556
subst 8555 55 1 5352 8557
subst 8546 8547 8410 8553 8558
spec 6252 1 6253
spec 6251 8206 8560
subst 8541 8543 8410 8559 8561
refl 8538
law 8563
subst 8540 8533 8410 8562 8564
+ 1 8535
= 8536 8566
refl 8534
law 8568
subst 8567 55 1 5352 8569
subst 8537 8538 8411 8565 8570
spec 6251 8410 8560
subst 8532 8534 8411 8571 8572
refl 8529
law 8574
subst 8531 8524 8411 8573 8575
+ 1 8526
= 8527 8577
refl 8525
law 8579
subst 8578 6963 51 6978 8580
subst 8528 8529 8412 8576 8581
spec 6985 8411 6986
subst 8523 8525 8412 8582 8583
refl 8474
law 8585
subst 8522 8472 8412 8584 8586
subst 8478 8479 8420 8520 8587
spec 4951 1 4952
spec 4950 8412 8589
subst 8418 8474 8420 8588 8590
subst 8418 8420 8221 8471 8591
* 341 8223
* 4947 8226
= 8594 4948
= 8226 1
* 341 341
* 4947 4947
= 8598 1
+ 341 8410
spec 6837 8410 7431
* 1 341
+ 6983 8602
* 51 4947
* 5 4947
+ 8604 8605
= 8606 1
+ 341 8602
+ 4947 8605
= 8609 6836
= 8605 1
+ 52 8206
+ 4779 669
+ 1 669
= 8613 8614
refl 8612
law 8616
subst 8615 52 1 4841 8617
spec 4848 1 4849
subst 8611 8612 8410 8618 8619
refl 8608
law 8621
subst 8610 8602 8410 8620 8622
+ 1 8605
= 8606 8624
= 8604 1
+ 6963 342
= 8627 1
+ 51 55
+ 51 342
= 8630 341
refl 8629
law 8632
subst 8631 55 1 5352 8633
+ 1 342
= 8627 8635
refl 6984
law 8637
subst 8636 6963 51 6978 8638
subst 8628 8629 341 8634 8639
spec 6985 1 6986
subst 8626 6984 341 8640 8641
refl 8603
law 8643
subst 8625 6983 341 8642 8644
subst 8607 8608 8600 8623 8645
spec 4950 341 8589
subst 8599 8603 8600 8646 8647
subst 8599 8600 8412 8601 8648
* 341 193
* 4947 6
= 8651 4948
refl 8650
law 8653
subst 8652 193 341 7453 8654
* 1 6
= 8226 8656
refl 8223
law 8658
subst 8657 193 341 7453 8659
subst 8596 8650 8597 8655 8660
subst 8596 8597 8412 8649 8661
refl 8593
law 8663
subst 8595 8223 8412 8662 8664
* 1 8226
= 8227 8666
refl 8224
law 8668
subst 8667 193 341 7453 8669
subst 8409 8593 8413 8665 8670
subst 8409 8413 8221 8592 8671
refl 8225
law 8673
subst 8408 8224 8221 8672 8674
subst 8230 8390 8231 8407 8675
subst 8230 8231 8222 8389 8676
subst 8229 8225 8222 8677 8674
+ 51 341
+ 51 8410
* 8679 8680
+ 51 4947
+ 51 8414
* 8682 8683
= 8684 1
+ 1 8419
+ 51 8686
+ 8680 8687
+ 5 8421
+ 51 8689
+ 8683 8690
= 8691 1
+ 8410 8687
+ 51 8693
+ 8414 8690
+ 51 8695
= 8696 341
= 8695 1
+ 8206 8687
+ 1 8699
+ 669 8690
+ 5 8701
= 8702 8
= 8701 1
+ 8206 8686
+ 51 8705
+ 669 8689
+ 51 8707
= 8708 341
= 8707 1
spec 8443 8419 8444
subst 8710 8437 8219 8448 8711
refl 8706
law 8713
subst 8709 8705 8219 8712 8714
spec 8279 8686 8286
subst 8704 8706 8247 8715 8716
refl 8700
law 8718
subst 8703 8699 8247 8717 8719
spec 8450 8687 8451
subst 8698 8700 8248 8720 8721
subst 8698 8248 8221 8249 8722
refl 8694
law 8724
subst 8697 8693 8221 8723 8725
+ 8683 1
+ 51 8449
= 8727 8728
spec 6838 8410 6839
spec 8729 8687 8730
subst 8692 8694 8222 8726 8731
* 51 8680
* 341 8680
+ 8733 8734
* 51 8683
* 4947 8683
+ 8736 8737
= 8738 1
+ 8680 8734
+ 8683 8737
= 8741 8727
= 8737 1
+ 1 8215
+ 8680 8744
+ 5 8232
+ 8683 8746
= 8747 1
+ 8410 8744
+ 51 8749
+ 8414 8746
+ 51 8751
= 8752 341
= 8751 1
+ 8206 8744
+ 1 8755
+ 669 8746
+ 5 8757
= 8758 8
spec 8443 8215 8444
refl 8756
law 8761
subst 8759 8755 8419 8760 8762
spec 8450 8744 8451
subst 8754 8756 8686 8763 8764
refl 8750
law 8766
subst 8753 8749 8686 8765 8767
spec 8729 8744 8730
subst 8748 8750 8687 8768 8769
* 1 8680
+ 8733 8771
* 5 8683
+ 8736 8773
= 8774 1
+ 8680 8771
+ 8683 8773
= 8777 8727
= 8773 1
+ 52 8492
+ 4779 8494
= 8781 1
+ 1 8492
+ 5 8494
= 8784 8
refl 8783
law 8786
subst 8785 8492 8215 8501 8787
+ 1 8494
= 8781 8789
refl 8780
law 8791
subst 8790 52 1 4841 8792
subst 8782 8783 8744 8788 8793
spec 4848 8410 4849
subst 8779 8780 8744 8794 8795
refl 8776
law 8797
subst 8778 8771 8744 8796 8798
+ 1 8773
= 8774 8800
= 8736 1
+ 6963 8533
+ 6963 8535
= 8804 1
+ 51 8533
+ 51 8535
= 8807 341
refl 8806
law 8809
subst 8808 8533 8410 8562 8810
= 8804 8566
refl 8803
law 8813
subst 8812 6963 51 6978 8814
subst 8805 8806 8680 8811 8815
spec 6985 8410 6986
subst 8802 8803 8680 8816 8817
refl 8772
law 8819
subst 8801 8733 8680 8818 8820
subst 8775 8776 8745 8799 8821
spec 4950 8680 8589
subst 8743 8772 8745 8822 8823
subst 8743 8745 8687 8770 8824
refl 8740
law 8826
subst 8742 8734 8687 8825 8827
+ 1 8737
= 8738 8829
refl 8735
law 8831
subst 8830 8733 8680 8818 8832
subst 8739 8740 8688 8828 8833
* 8682 1
+ 55 4948
= 8835 8836
spec 4951 341 4952
spec 8837 8680 8838
subst 8685 8735 8688 8834 8839
subst 8685 8688 8222 8732 8840
* 193 1
s 8842
* 8679 8843
* 8682 8212
= 8845 8835
= 8212 1
+ 8410 51
+ 8414 51
= 8849 1
+ 51 8206
+ 1 8851
spec 6284 8206 6286
+ 8206 51
+ 1 8854
+ 669 51
+ 5 8856
= 8857 8
= 8277 8614
spec 15 8206 1100
spec 8859 51 8860
refl 8855
law 8862
subst 8858 8854 8851 8861 8863
spec 8450 51 8451
subst 8850 8855 8852 8864 8865
subst 8850 8852 8680 8853 8866
s 8410
= 1 8849
+ 8410 0
s 8870
+ 8414 0
s 8872
= 8873 193
add0 8410
law 8875
refl 8871
law 8877
subst 8874 8870 8410 8876 8878
addS 8410 0
law 8880
subst 8850 8871 8868 8879 8881
refl 8848
law 8883
subst 8869 8848 8868 8882 8884
= 8212 193
= 8211 1
* 341 1
* 4947 5
= 8889 1
+ 55 8206
+ 342 669
= 8892 8614
refl 8891
law 8894
subst 8893 55 1 5352 8895
spec 4950 1 8589
subst 8890 8891 8410 8896 8897
= 8211 64
refl 8842
law 8900
subst 8899 193 341 7453 8901
subst 8887 8888 8410 8898 8902
refl 8843
law 8904
subst 8886 8842 8410 8903 8905
subst 8847 8868 8848 8885 8906
subst 8847 8848 8680 8867 8907
refl 8844
law 8909
subst 8846 8843 8680 8908 8910
* 1 8212
= 8213 8912
s 193
= 380 1
+ 341 51
+ 4947 51
= 8917 1
+ 51 7435
+ 51 7403
= 8920 341
refl 8919
law 8922
subst 8921 7435 341 7437 8923
spec 6837 51 7431
subst 8918 8919 8679 8924 8925
s 341
= 1 8917
+ 341 0
s 8929
+ 4947 0
s 8931
= 8932 193
add0 341
law 8934
refl 8930
law 8936
subst 8933 8929 341 8935 8937
addS 341 0
law 8939
subst 8918 8930 8927 8938 8940
refl 8916
law 8942
subst 8928 8916 8927 8941 8943
= 380 193
refl 8914
law 8946
subst 8945 193 341 7453 8947
subst 8915 8927 8916 8944 8948
subst 8915 8916 8679 8926 8949
* 8914 8843
refl 8951
law 8952
subst 8913 8914 8679 8950 8953
subst 8214 8844 8681 8911 8954
subst 8214 8681 8222 8841 8955
subst 8214 8222 8225 8678 8956
subst 8209 193 5 8210 8957
mp 8202 8203 8958
intro 8959
mp 8199 1100 8960
intro 8961
gen 8962
mp 196 8192 8963
intro 8964
dne 8965
intro 8966
gen 8967
mp 677 8190 8968
intro 8969
spec 198 1 1100
= 0 1
imp 8972 89
imp 613 8973
spec 189 0 1100
spec 8974 1 8975
mp 613 8976 1100
subst 2235 1 0 1100 6685
mp 8972 8977 8978
intro 8979
mp 192 8971 8980
intro 8981
gen 8982
mp 668 8970 8983
intro 8984
= 8 246
imp 8986 89
all 8987
imp 8988 89
imp 8989 652
imp 613 8990
all 8991
imp 8992 656
imp 8993 89
imp 8994 89
imp 613 8995
imp 8996 89
imp 8997 89
all 8998
imp 8999 89
imp 664 9000
all 9001
= 8 0
imp 9003 89
all 9004
imp 9005 89
imp 9006 652
imp 613 9007
all 9008
imp 9009 200
imp 9010 89
imp 9011 89
imp 613 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
ind 664
= 59 168
imp 9019 89
all 9020
imp 9021 89
imp 9006 9022
imp 613 9023
all 9024
imp 102 89
imp 9025 9026
imp 9027 89
imp 9028 89
imp 450 9029
imp 9030 89
spec 9015 193 1100
mp 450 1100 7368
= 341 0
imp 9034 89
all 9035
imp 9036 89
spec 181 0 1100
imp 108 613
imp 609 9039
all 9040
spec 125 51 1100
spec 9041 1 9042
spec 9040 0 9043
mp 613 9044 1100
mp 9006 9045 1100
mp 9037 9038 9046
intro 9047
dne 9048
intro 9049
intro 9050
gen 9051
mp 9025 1100 9052
mp 102 9053 4051
intro 9054
mp 9028 9033 9055
intro 9056
mp 9031 9032 9057
intro 9058
mp 9017 9018 9059
= 8 223
imp 9061 89
all 9062
imp 9063 89
imp 9064 652
imp 613 9065
all 9066
imp 861 89
imp 9067 9068
imp 9069 89
imp 9070 89
imp 613 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
* 5 168
= 341 9077
imp 9078 89
all 9079
imp 9080 89
* 17 246
= 59 9082
imp 9083 89
all 9084
imp 9085 89
imp 8989 9086
imp 613 9087
all 9088
= 113 9077
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9089 9094
imp 9095 89
imp 9096 89
imp 9081 9097
imp 9098 89
spec 9074 8656 1100
= 341 168
imp 9101 89
all 9102
imp 9103 89
spec 620 1 1100
spec 619 6 9105
mp 613 9106 1100
spec 450 5 1100
mp 9104 9107 9108
mp 9081 1100 9109
= 1 168
imp 9111 89
= 70 112
imp 9113 89
all 9114
imp 9115 89
= 70 148
imp 9117 89
all 9118
imp 9119 89
imp 9116 9120
spec 633 1 1100
spec 632 5 9122
spec 9121 168 9123
imp 693 370
imp 613 9125
spec 9126 1 1100
mp 613 9127 1100
spec 635 17 6668
spec 209 168 6666
mp 8989 9130 1100
mp 9112 9131 1100
mp 263 9129 9132
mp 648 9128 9133
mp 652 9124 9134
mp 9086 1100 9135
intro 9136
= 64 9077
spec 9084 5 1100
= 6791 9082
subst 2235 1 168 1100 6685
* 1 246
= 251 9142
spec 66 168 1100
spec 9143 5 9144
subst 9140 168 1 9141 9145
mp 9138 9139 9146
intro 9147
mp 9086 1100 9148
intro 9149
mp 9112 9137 9150
intro 9151
dne 9152
intro 9153
intro 9154
gen 9155
mp 9089 1100 9156
= 8 9077
imp 9158 89
all 9159
imp 9160 89
spec 3203 1 3204
spec 4231 8656 9162
mp 121 9163 1100
spec 643 1 1100
spec 642 6 9165
mp 9104 9166 9108
mp 9161 9164 9167
mp 9093 9157 9168
intro 9169
mp 9096 9110 9170
intro 9171
mp 9099 9100 9172
intro 9173
intro 9174
mp 121 1100 1100
intro 9176
intro 9177
mp 657 1100 9178
intro 9179
dne 9180
mp 121 9175 9181
intro 9182
mp 655 1100 1100
intro 9184
intro 9185
mp 657 1100 9186
intro 9187
dne 9188
mp 655 9183 9189
intro 9190
mp 658 1100 1100
intro 9192
intro 9193
mp 660 1100 9194
intro 9195
dne 9196
mp 658 9191 9197
intro 9198
mp 660 1100 3385
intro 9200
dne 9201
mp 613 9199 9202
intro 9203
mp 661 9204 1100
mp 9076 1100 9205
intro 9206
gen 9207
mp 663 1100 9208
intro 9209
dne 9210
intro 9211
gen 9212
mp 9002 9060 9213
gen 9214
mp 666 8985 9215
intro 9216
+ 4782 1
= 9218 69
imp 9219 89
all 9220
imp 9221 89
= 25 4782
imp 9223 89
all 9224
imp 9225 89
= 113 5636
imp 9227 89
all 9228
imp 9229 89
+ 5636 1
= 9231 5
imp 9232 89
all 9233
imp 9234 89
imp 9235 121
imp 9230 9236
spec 4232 4779 4233
spec 9237 59 9238
= 5 4779
imp 2216 121
spec 110 5 1100
spec 9241 4779 9242
= 1 4782
refl 4779
law 9245
subst 9244 4779 5 4805 9246
mp 9240 9243 9247
mp 9226 9239 9248
= 9231 148
imp 9250 89
all 9251
imp 9252 89
imp 613 9253
imp 6475 9254
= 147 5647
imp 9256 89
all 9257
imp 9258 89
imp 108 9259
imp 4282 9260
all 9261
= 2919 112
imp 9263 89
all 9264
imp 9265 89
* 225 17
+ 9267 1
= 9268 148
imp 9269 89
all 9270
imp 9271 89
imp 108 9272
imp 9266 9273
all 9274
all 9275
spec 157 5 1100
spec 9276 5 9277
spec 9262 51 9278
spec 9255 1 9279
mp 3420 9280 3422
mp 613 9281 1100
mp 9222 9249 9282
intro 9283
gen 9284
gen 9285
mp 644 9217 9286
intro 9287
+ 7405 1
= 9289 7403
imp 9290 89
all 9291
imp 9292 89
= 5514 18
imp 9294 89
all 9295
imp 9296 89
imp 9297 4229
all 9298
spec 166 5 1100
spec 9299 1 9300
spec 164 51 9301
= 169 7403
imp 9303 89
all 9304
imp 9305 89
= 9289 168
imp 9307 89
all 9308
imp 9309 89
+ 5799 1
= 9311 246
imp 9312 89
all 9313
imp 9314 89
= 9311 5
imp 9316 89
all 9317
imp 9318 89
imp 1428 9319
imp 9315 9320
+ 4960 1
= 9322 17
imp 9323 89
all 9324
imp 9325 89
= 9322 5
imp 9327 89
all 9328
imp 9329 89
imp 108 9330
imp 9326 9331
all 9332
spec 125 7403 1100
spec 9333 6 9334
spec 9321 7435 9335
= 7403 6
imp 7407 9319
spec 110 7403 1100
spec 9338 6 9339
refl 6
law 9341
subst 9111 6 4947 7424 9342
subst 7407 4947 6 9343 7404
mp 9337 9340 9344
mp 9310 9336 9345
= 7 7403
imp 9347 89
all 9348
imp 9349 89
= 420 168
imp 9351 89
all 9352
imp 9353 89
imp 186 1428
imp 9354 9355
spec 1441 193 1442
spec 9356 7435 9357
mp 173 9358 1100
= 193 7435
imp 7434 186
spec 110 193 1100
spec 9361 7435 9362
subst 7438 7435 341 7437 7451
subst 7434 341 7435 9364 7453
mp 9360 9363 9365
mp 9350 9359 9366
mp 9306 9346 9367
mp 9293 9302 9368
intro 9369
gen 9370
gen 9371
mp 637 9288 9372
intro 9373
= 5293 678
imp 9375 89
all 9376
imp 9377 89
* 112 64
= 9379 69
spec 9376 64 1100
* 127 5446
= 9382 1
* 622 5
* 5647 17
= 9385 6791
refl 9384
law 9387
subst 9386 622 17 1100 9388
= 1 9385
spec 6156 1 6157
spec 5682 5 9391
subst 9390 9384 9379 9392 9388
subst 9383 9384 69 9389 9393
mp 9380 9381 9394
intro 9395
mp 9378 1100 9396
intro 9397
gen 9398
mp 625 1100 9399
intro 9400
dne 9401
intro 9402
gen 9403
gen 9404
gen 9405
mp 634 9374 9406
intro 9407
+ 6963 1
= 9409 69
imp 9410 89
all 9411
imp 9412 89
= 341 6963
imp 9414 89
all 9415
imp 9416 89
= 9409 5
imp 9418 89
all 9419
imp 9420 89
imp 9421 613
imp 9417 9422
spec 9041 6963 9042
spec 9423 59 9424
= 51 6963
= 51 1
imp 9427 613
spec 110 51 1100
spec 9428 6963 9429
= 1 6963
refl 6963
law 9432
subst 9431 6963 51 6978 9433
mp 9426 9430 9434
mp 9417 9425 9435
= 9409 148
imp 9437 89
all 9438
imp 9439 89
imp 613 9440
imp 799 9441
= 4301 5647
imp 9443 89
all 9444
imp 9445 89
imp 108 9446
imp 689 9447
all 9448
spec 4316 5 4317
spec 9449 51 9450
spec 9442 1 9451
mp 609 9452 1100
mp 613 9453 1100
mp 9413 9436 9454
intro 9455
intro 9456
gen 9457
gen 9458
mp 621 9408 9459
intro 9460
= 420 1476
imp 9462 89
all 9463
imp 9464 89
+ 1481 112
= 17 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9465 9471
imp 9472 89
imp 9473 89
imp 1473 9474
imp 9475 89
imp 9476 89
imp 356 9477
imp 9478 89
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 104
imp 1501 9486
all 9487
all 9488
imp 604 9489
all 9490
= 224 343
imp 9492 89
all 9493
imp 9494 89
+ 348 127
= 17 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9495 9501
imp 9502 89
imp 9503 89
imp 419 9504
imp 9505 89
imp 9506 89
imp 356 9507
imp 9508 89
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 444 104
imp 9515 9516
all 9517
all 9518
ind 604
spec 445 1 1100
mp 444 9521 1100
subst 2235 1 0 9522 6685
spec 445 5 1100
mp 9515 9524 1100
subst 2216 0 1 9523 9525
intro 9526
intro 9527
gen 9528
gen 9529
mp 9519 9520 9530
imp 1845 416
all 9532
all 9533
= 420 3023
imp 9535 89
all 9536
imp 9537 89
+ 3028 112
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 9534 9547
imp 9548 89
imp 9549 89
imp 356 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
= 362 127
imp 9559 89
all 9560
imp 9561 89
imp 372 6622
imp 697 9563
all 9564
imp 9565 89
imp 9562 9566
imp 9567 89
= 17 193
imp 9568 9569
imp 9568 89
imp 9571 2216
imp 9572 89
imp 9570 9573
imp 9574 89
imp 9575 89
imp 9558 9576
imp 9577 89
imp 9578 89
all 9579
= 420 1513
imp 9581 89
all 9582
imp 9583 89
+ 1518 112
= 17 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9584 9590
imp 9591 89
imp 9592 89
imp 1509 9593
imp 9594 89
imp 9595 89
imp 356 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 3237 416
all 9605
all 9606
= 420 3220
imp 9608 89
all 9609
imp 9610 89
+ 3225 112
= 17 9612
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
imp 9611 9617
imp 9618 89
imp 9619 89
imp 9607 9620
imp 9621 89
imp 9622 89
imp 356 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
= 362 225
imp 9632 89
all 9633
imp 9634 89
imp 372 4081
imp 3524 9636
all 9637
imp 9638 89
imp 9635 9639
imp 9640 89
imp 9641 194
imp 9641 89
imp 9643 104
imp 9644 89
imp 9642 9645
imp 9646 89
imp 9647 89
imp 9631 9648
imp 9649 89
imp 9650 89
all 9651
imp 9652 89
imp 9604 9653
spec 575 17 1100
spec 9654 5 9655
mp 1501 9656 1100
imp 9641 9569
imp 9643 2216
imp 9659 89
imp 9658 9660
imp 9661 89
imp 9662 89
imp 9631 9663
imp 9664 89
imp 9665 89
all 9666
= 224 1513
imp 9668 89
all 9669
imp 9670 89
+ 1518 127
= 17 9672
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
imp 9671 9677
imp 9678 89
imp 9679 89
imp 1509 9680
imp 9681 89
imp 9682 89
imp 356 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 1579 89
imp 1626 9692
imp 9693 89
imp 9694 89
imp 356 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
all 9701
imp 9702 89
imp 1975 416
all 9704
all 9705
* 1502 5
s 9707
= 420 9708
imp 9709 89
all 9710
imp 9711 89
* 1 9708
+ 9713 112
= 17 9714
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
imp 9712 9719
imp 9720 89
imp 9721 89
imp 9706 9722
imp 9723 89
imp 9724 89
imp 356 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 1704 194
imp 1719 104
imp 9735 89
imp 9734 9736
imp 9737 89
imp 9738 89
imp 9733 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9703 9744
spec 575 112 1100
spec 9745 5 9746
mp 9691 9747 1100
= 112 17
mp 9659 1100 1100
intro 9750
intro 9751
mp 9661 1100 9752
intro 9753
dne 9754
mp 9643 9755 1100
subst 555 17 1 9756 4602
= 224 3220
imp 9758 89
all 9759
imp 9760 89
+ 3225 127
= 17 9762
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 9761 9767
imp 9768 89
imp 9769 89
imp 9607 9770
imp 9771 89
imp 9772 89
imp 356 9773
imp 9774 89
imp 9775 89
all 9776
imp 9777 89
imp 9778 89
all 9779
imp 9780 89
= 1510 9708
imp 9782 89
all 9783
imp 9784 89
+ 9713 225
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 89
imp 9706 9794
imp 9795 89
imp 9796 89
imp 356 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9733 2216
imp 9805 9806
= 169 2015
imp 9808 89
all 9809
imp 9810 89
imp 9811 416
all 9812
all 9813
* 1580 5
s 9815
= 224 9816
imp 9817 89
all 9818
imp 9819 89
* 1 9816
+ 9821 127
= 17 9822
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9820 9827
imp 9828 89
imp 9829 89
imp 9814 9830
imp 9831 89
imp 9832 89
imp 356 9833
imp 9834 89
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
all 9839
imp 9840 89
= 420 9816
imp 9842 89
all 9843
imp 9844 89
+ 9821 112
= 17 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
imp 9853 89
imp 9814 9854
imp 9855 89
imp 9856 89
imp 356 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
imp 9865 104
imp 9841 9866
all 9867
spec 9868 5 1100
spec 9807 1 9869
mp 9781 9870 1100
mp 9631 9871 1100
subst 2216 1 17 9757 9872
= 112 6
imp 9641 9874
= 112 5
imp 9643 9876
imp 9877 89
imp 9875 9878
mp 9877 1100 1100
intro 9880
intro 9881
mp 9879 1100 9882
intro 9883
dne 9884
mp 9643 9885 1100
subst 3882 5 17 9873 9886
mp 9749 1100 9887
intro 9888
mp 9658 1100 1100
intro 9890
intro 9891
mp 9661 1100 9892
intro 9893
dne 9894
mp 9641 9895 1100
subst 555 17 193 9896 4602
= 168 193
subst 9898 5 1 9872 9342
subst 7402 193 17 9897 9899
mp 9875 1100 1100
intro 9901
intro 9902
mp 9879 1100 9903
intro 9904
dne 9905
mp 9641 9906 1100
subst 3882 6 17 9900 9907
mp 9749 1100 9908
intro 9909
mp 9643 9889 9910
intro 9911
dne 9912
intro 9913
mp 9662 1100 1100
intro 9915
intro 9916
mp 9664 1100 9917
intro 9918
dne 9919
mp 9662 9914 9920
intro 9921
mp 9631 1100 1100
intro 9923
intro 9924
mp 9664 1100 9925
intro 9926
dne 9927
mp 9631 9922 9928
intro 9929
mp 9665 9930 1100
mp 9749 1100 9931
intro 9932
gen 9933
mp 9667 9748 9934
intro 9935
dne 9936
intro 9937
mp 9575 1100 1100
intro 9939
intro 9940
mp 9577 1100 9941
intro 9942
dne 9943
mp 9575 9938 9944
intro 9945
mp 9558 1100 1100
intro 9947
intro 9948
mp 9577 1100 9949
intro 9950
dne 9951
mp 9558 9946 9952
intro 9953
mp 9578 9954 1100
mp 37 1100 9955
intro 9956
gen 9957
mp 9580 9657 9958
intro 9959
dne 9960
intro 9961
intro 9962
gen 9963
gen 9964
intro 9965
gen 9966
mp 9491 9531 9967
mp 605 9461 9968
intro 9969
imp 9580 89
= 112 193
imp 9641 9972
= 112 1
imp 9643 9974
imp 9975 89
imp 9973 9976
imp 9977 89
imp 9978 89
imp 9631 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
s 8061
= 7 9985
imp 9986 89
all 9987
imp 9988 89
* 1 9985
+ 9990 5
= 112 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9989 9996
imp 9997 89
imp 9998 89
all 9999
imp 1737 89
all 10001
imp 10002 89
all 10003
spec 473 5 1100
spec 10004 1 10005
spec 471 112 10006
= 127 193
imp 1704 10008
imp 1719 3882
imp 10010 89
imp 10009 10011
imp 10012 89
imp 10013 89
imp 9733 10014
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
spec 10017 1 1100
= 127 349
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
imp 347 10025
imp 10026 89
= 475 285
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 283 10032
imp 10033 89
= 475 390
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 388 10039
imp 10040 89
imp 379 10041
= 475 404
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 403 10047
imp 10048 89
imp 399 10049
imp 10050 89
imp 10042 10051
imp 10052 89
imp 10034 10053
imp 1845 10054
all 10055
all 10056
= 169 3023
imp 10058 89
all 10059
imp 10060 89
+ 3028 17
= 127 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10061 10067
imp 10068 89
imp 10069 89
imp 10057 10070
imp 10071 89
imp 10072 89
imp 10027 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
spec 9629 17 1100
= 341 1818
imp 10080 89
all 10081
imp 10082 89
+ 1823 0
= 112 10084
imp 10085 89
all 10086
imp 10087 89
imp 10088 89
imp 10083 10089
imp 10090 89
* 382 127
s 10092
= 381 10093
imp 10094 89
all 10095
imp 10096 89
* 1 10093
+ 10098 6
= 225 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10097 10104
imp 10105 89
imp 379 10106
= 7 10093
imp 10108 89
all 10109
imp 10110 89
+ 10098 5
= 225 10112
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
imp 10111 10117
imp 10118 89
imp 399 10119
imp 10120 89
imp 10107 10121
imp 10122 89
imp 972 10123
imp 516 10124
all 10125
all 10126
imp 10127 9999
imp 10128 89
imp 10129 89
imp 10091 10130
imp 10131 89
spec 10076 5 1100
mp 10091 1100 1100
= 420 1502
imp 10135 89
all 10136
imp 10137 89
* 1866 225
s 10139
= 381 10140
imp 10141 89
all 10142
imp 10143 89
* 1 10140
+ 10145 6
= 475 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10144 10151
imp 10152 89
imp 561 10153
= 7 10140
imp 10155 89
all 10156
imp 10157 89
+ 10145 5
= 475 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10158 10164
imp 10165 89
imp 563 10166
imp 10167 89
imp 10154 10168
imp 10169 89
imp 2714 10170
imp 10138 10171
* 382 475
s 10173
= 381 10174
imp 10175 89
all 10176
imp 10177 89
* 1 10174
+ 10179 6
= 512 10180
imp 10181 89
all 10182
imp 10183 89
imp 10184 89
imp 10178 10185
imp 10186 89
imp 379 10187
= 7 10174
imp 10189 89
all 10190
imp 10191 89
+ 10179 5
= 512 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10192 10198
imp 10199 89
imp 399 10200
imp 10201 89
imp 10188 10202
imp 10203 89
imp 828 10204
imp 1584 10205
all 10206
spec 10207 5 1100
spec 10172 1 10208
= 2946 1466
imp 10210 89
all 10211
imp 10212 89
imp 2966 1428
imp 3264 10214
spec 1441 475 1442
spec 10215 476 10216
mp 516 10217 1100
spec 102 475 1100
mp 10213 10218 10219
mp 1470 10209 10220
mp 972 10221 1100
intro 10222
intro 10223
gen 10224
gen 10225
mp 10127 1100 10226
mp 9998 10227 1100
intro 10228
mp 10129 10134 10229
intro 10230
mp 10132 10133 10231
intro 10232
mp 10078 10079 10233
intro 10234
mp 9631 1100 10235
* 1474 17
s 10237
= 381 10238
imp 10239 89
all 10240
imp 10241 89
* 1 10238
+ 10243 6
= 112 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10242 10249
imp 10250 89
= 224 10238
imp 10252 89
all 10253
imp 10254 89
+ 10243 127
= 112 10256
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 10255 10261
imp 10262 89
* 1511 112
s 10264
= 1510 10265
imp 10266 89
all 10267
imp 10268 89
* 1 10265
+ 10270 225
= 127 10271
imp 10272 89
all 10273
imp 10274 89
imp 10275 89
imp 10269 10276
imp 10277 89
= 7 10265
imp 10279 89
all 10280
imp 10281 89
+ 10270 5
= 127 10283
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
imp 10282 10288
imp 10289 89
imp 10290 3882
imp 10278 10291
* 1564 127
s 10293
= 169 10294
imp 10295 89
all 10296
imp 10297 89
* 1 10294
+ 10299 17
= 225 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10298 10305
imp 10306 89
= 7 10294
imp 10308 89
all 10309
imp 10310 89
+ 10299 5
= 225 10312
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 10311 10317
imp 10318 89
imp 10319 104
imp 10307 10320
all 10321
imp 2714 104
imp 2702 10323
all 10324
all 10325
= 512 314
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 312 10331
imp 10332 89
= 512 326
imp 10334 89
all 10335
imp 10336 89
imp 10337 89
imp 325 10338
imp 10339 89
imp 10340 104
imp 10333 10341
all 10342
all 10343
all 10344
spec 339 17 1100
spec 10345 5 10346
spec 10326 223 10347
spec 10322 112 10348
spec 10292 193 10349
mp 10263 10350 1100
imp 9641 10251
= 7 10238
imp 10353 89
all 10354
imp 10355 89
+ 10243 5
= 112 10357
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
imp 10356 10362
imp 10363 89
imp 9643 10364
imp 10365 89
imp 10352 10366
= 1510 226
imp 10368 89
all 10369
imp 10370 89
= 1627 476
imp 10372 89
all 10373
imp 10374 89
* 476 112
s 10376
= 7 10377
imp 10378 89
all 10379
imp 10380 89
* 1 10377
+ 10382 5
= 127 10383
imp 10384 89
all 10385
imp 10386 89
imp 10387 89
imp 10381 10388
imp 10389 89
= 381 10265
imp 10391 89
all 10392
imp 10393 89
+ 10270 6
= 127 10395
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 10394 10400
imp 10401 89
imp 1704 10402
imp 1719 10290
imp 10404 89
imp 10403 10405
imp 10406 89
imp 10390 10407
imp 10375 10408
imp 1470 10124
all 10410
spec 10411 127 1100
spec 10409 1 10412
spec 92 223 1100
mp 10371 10413 10414
mp 9998 10415 1100
mp 10352 1100 1100
intro 10417
intro 10418
mp 10367 10416 10419
intro 10420
dne 10421
mp 9641 10422 1100
mp 10251 10351 10423
intro 10424
mp 9973 1100 10425
spec 10292 1 10349
mp 10263 10427 1100
mp 10365 1100 1100
intro 10429
intro 10430
mp 10367 10416 10431
intro 10432
dne 10433
mp 9643 10434 1100
mp 10364 10428 10435
intro 10436
mp 9975 10426 10437
intro 10438
mp 9978 10236 10439
intro 10440
mp 9981 10020 10441
intro 10442
mp 10019 1100 10443
intro 10444
gen 10445
mp 10000 10007 10446
intro 10447
dne 10448
intro 10449
mp 499 1100 1100
intro 10451
intro 10452
mp 501 1100 10453
intro 10454
dne 10455
mp 499 10450 10456
intro 10457
mp 483 1100 1100
intro 10459
intro 10460
mp 501 1100 10461
intro 10462
dne 10463
mp 483 10458 10464
intro 10465
mp 502 1100 1100
intro 10467
intro 10468
mp 504 1100 10469
intro 10470
dne 10471
mp 502 10466 10472
intro 10473
mp 504 1100 2604
intro 10475
dne 10476
mp 356 10474 10477
intro 10478
mp 505 10479 1100
mp 9984 1100 10480
intro 10481
gen 10482
mp 507 1100 10483
intro 10484
dne 10485
mp 9971 1100 10486
intro 10487
gen 10488
mp 510 1100 10489
intro 10490
dne 10491
intro 10492
gen 10493
gen 10494
mp 576 9970 10495
intro 10496
imp 301 89
all 10498
+ 776 5
= 10500 17
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 325 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
* 193 5
spec 462 10511 1100
spec 10510 17 10512
imp 333 89
all 10514
imp 10515 89
spec 10514 1 1100
= 10500 225
imp 10518 89
all 10519
imp 10520 89
imp 10521 89
imp 325 10522
imp 10523 89
imp 10524 333
* 706 1
+ 10526 5
= 10527 475
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 1542 10532
imp 10533 89
imp 10534 1551
all 10535
= 294 512
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 283 10541
imp 10542 89
= 512 285
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
imp 283 10548
imp 10549 89
imp 10543 10550
all 10551
all 10552
spec 467 112 1100
spec 10553 17 10554
spec 10536 5 10555
spec 10525 1 10556
mp 301 10557 1100
mp 292 10517 10558
intro 10559
mp 10516 1100 10560
intro 10561
gen 10562
mp 10499 10513 10563
intro 10564
dne 10565
gen 10566
gen 10567
gen 10568
mp 474 10497 10569
intro 10570
mp 283 1100 1100
intro 10572
intro 10573
mp 300 1100 10574
intro 10575
dne 10576
mp 283 1100 10577
mp 298 1100 1100
intro 10579
intro 10580
mp 300 1100 10581
intro 10582
dne 10583
spec 316 1 1100
= 225 1
+ 4166 17
= 10587 42
= 776 313
spec 66 279 1100
spec 10589 1 10590
refl 294
law 10592
subst 10588 293 284 10591 10593
= 1 10587
subst 10595 294 127 1100 10593
subst 10586 294 285 10594 10596
mp 286 10585 10597
intro 10598
mp 318 1100 10599
intro 10600
gen 10601
mp 297 10584 10602
intro 10603
dne 10604
mp 289 10578 10605
intro 10606
intro 10607
gen 10608
gen 10609
gen 10610
gen 10611
mp 468 10571 10612
intro 10613
= 264 168
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
imp 263 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 461 10624
all 10625
= 7 168
imp 10627 89
all 10628
imp 10629 89
+ 8193 5
= 10631 0
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
imp 10638 89
all 10639
imp 10640 89
ind 461
+ 58 0
= 10643 0
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 450 10648
imp 10649 89
spec 10639 0 1100
* 193 0
+ 10652 0
= 10653 0
spec 10645 0 1100
* 6 0
+ 10656 0
= 10657 1
mul0 193
law 10659
add0 10652
law 10661
subst 10658 10652 0 10660 10662
mp 10654 10655 10663
intro 10664
mp 10647 9033 10665
intro 10666
mp 10650 10651 10667
intro 10668
mp 10641 10642 10669
+ 234 5
= 10671 246
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 6453 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
mp 455 1100 1100
intro 10682
intro 10683
mp 457 1100 10684
intro 10685
dne 10686
+ 7582 5
= 10688 223
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 6544 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
= 6 246
imp 10699 89
= 1861 223
imp 10701 89
all 10702
imp 10703 89
+ 234 168
= 10705 246
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10704 10710
imp 10711 89
spec 10696 6 1100
imp 7402 89
= 1867 5
imp 10715 89
all 10716
imp 10717 89
imp 10714 10718
imp 1428 10719
spec 210 6 1100
spec 10720 246 10721
mp 3428 10722 1100
mp 10700 10723 1100
mp 10704 1100 10724
+ 251 6
= 10726 168
spec 10707 1 1100
+ 231 168
= 10729 1
s 264
+ 231 17
s 10732
= 10733 193
refl 10731
law 10735
subst 10734 264 17 1100 10736
addS 251 5
law 10738
subst 10730 10731 168 10737 10739
mp 10727 10728 10740
intro 10741
mp 10709 10725 10742
intro 10743
mp 10712 10713 10744
intro 10745
mp 10698 1100 10746
intro 10747
+ 234 0
= 10749 246
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 4290 10754
imp 10755 89
spec 10696 0 1100
spec 450 112 1100
mp 4290 1100 10758
* 246 193
+ 10760 0
= 10761 168
spec 10751 193 1100
* 223 6
+ 10764 0
= 10765 1
+ 251 246
+ 231 223
= 10768 1
+ 64 1
+ 64 168
= 10770 10771
= 1 223
subst 9111 6 246 1100 9342
refl 246
law 10775
subst 10773 246 6 10774 10776
+ 58 6
refl 10778
law 10779
subst 10772 6 246 10777 10780
subst 10769 10726 168 10740 10781
mulS 246 1
law 10783
add0 10760
law 10785
subst 10766 10760 10767 10784 10786
subst 10766 10767 168 10782 10787
mp 10762 10763 10788
intro 10789
mp 10753 10759 10790
intro 10791
mp 10756 10757 10792
intro 10793
mp 10698 1100 10794
intro 10795
mp 10700 10748 10796
intro 10797
dne 10798
mp 10698 1100 10799
intro 10800
gen 10801
mp 454 10687 10802
intro 10803
dne 10804
intro 10805
mp 263 1100 1100
intro 10807
intro 10808
mp 457 1100 10809
intro 10810
dne 10811
mp 263 10806 10812
mp 10681 1100 10813
intro 10814
gen 10815
mp 460 1100 10816
intro 10817
dne 10818
intro 10819
gen 10820
mp 10626 10670 10821
gen 10822
mp 463 10614 10823
intro 10824
imp 97 450
spec 175 0 1100
spec 10826 1 10827
mp 97 10828 6435
gen 10829
mp 451 10825 10830
intro 10831
= 5 0
= 17 0
= 224 1818
imp 10835 89
all 10836
imp 10837 89
+ 1823 127
= 112 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10838 10844
imp 10845 89
imp 1831 9974
imp 10846 10847
= 169 1780
imp 10849 89
all 10850
imp 10851 89
+ 1785 17
= 127 10853
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
imp 10852 10858
imp 10859 89
= 7 1780
imp 10861 89
all 10862
imp 10863 89
+ 1785 5
= 127 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10864 10870
imp 10871 89
imp 10872 104
imp 10860 10873
all 10874
= 475 314
imp 10876 89
all 10877
imp 10878 89
imp 10879 89
imp 312 10880
imp 10881 89
= 475 326
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 325 10887
imp 10888 89
imp 10889 104
imp 10882 10890
all 10891
all 10892
all 10893
spec 339 5 1100
spec 10894 1 10895
spec 337 0 10896
spec 10875 17 10897
spec 10848 0 10898
mp 432 10899 1100
mp 356 10900 1100
intro 10901
mp 432 1100 1100
intro 10903
intro 10904
mp 434 1100 10905
intro 10906
dne 10907
mp 432 10902 10908
intro 10909
mp 419 1100 1100
intro 10911
intro 10912
mp 434 1100 10913
intro 10914
dne 10915
mp 419 10910 10916
intro 10917
mp 435 1100 1100
intro 10919
intro 10920
mp 437 1100 10921
intro 10922
dne 10923
mp 435 10918 10924
intro 10925
mp 437 1100 2604
intro 10927
dne 10928
mp 356 10926 10929
intro 10930
mp 438 10931 1100
mp 10834 1100 10932
intro 10933
gen 10934
mp 440 1100 10935
intro 10936
dne 10937
mp 10833 1100 10938
intro 10939
gen 10940
mp 443 1100 10941
intro 10942
dne 10943
intro 10944
gen 10945
mp 446 10832 10946
intro 10947
+ 776 17
= 10949 225
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 312 10954
imp 10955 89
+ 4343 112
= 10957 475
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 4147 10962
imp 10963 89
= 7 3494
imp 10965 89
all 10966
imp 10967 89
+ 4343 5
= 10969 475
imp 10970 89
all 10971
imp 10972 89
imp 10973 89
imp 10968 10974
imp 10975 89
imp 10976 2216
imp 10964 10977
+ 4355 17
= 10979 512
imp 10980 89
all 10981
imp 10982 89
imp 10983 89
imp 3533 10984
imp 10985 89
= 7 3529
imp 10987 89
all 10988
imp 10989 89
+ 4355 5
= 10991 512
imp 10992 89
all 10993
imp 10994 89
imp 10995 89
imp 10990 10996
imp 10997 89
imp 10998 104
imp 10986 10999
all 11000
= 252 915
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 250 11006
imp 11007 89
= 264 915
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 263 11013
imp 11014 89
imp 11015 104
imp 11008 11016
all 11017
all 11018
spec 276 127 1100
spec 11019 278 11020
spec 11001 5 11021
spec 10978 1 11022
+ 3499 5
= 475 11024
imp 11025 89
all 11026
imp 11027 89
imp 11028 89
imp 10968 11029
imp 11030 89
imp 11031 10976
+ 4377 5
= 11033 512
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 819 11038
imp 11039 89
imp 828 11040
all 11041
= 915 285
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 283 11047
imp 11048 89
= 294 915
imp 11050 89
all 11051
imp 11052 89
imp 11053 89
imp 283 11054
imp 11055 89
imp 11049 11056
all 11057
all 11058
spec 305 127 1100
spec 11059 112 11060
spec 11042 17 11061
spec 11032 5 11062
mp 321 11063 1100
mp 10956 11023 11064
spec 11032 1 11062
mp 333 11066 1100
mp 10524 11065 11067
intro 11068
intro 11069
gen 11070
gen 11071
gen 11072
gen 11073
gen 11074
mp 340 10948 11075
intro 11076
mp 291 1100 10574
intro 11078
dne 11079
mp 283 1100 11080
spec 10951 1 1100
= 10587 1
subst 11083 285 127 4084 10594
mp 295 11082 11084
intro 11085
mp 10953 1100 11086
intro 11087
gen 11088
mp 288 4074 11089
intro 11090
dne 11091
mp 298 11081 11092
intro 11093
intro 11094
gen 11095
gen 11096
gen 11097
gen 11098
mp 306 11077 11099
intro 11100
imp 236 89
all 11102
= 232 10732
= 4731 3210
= 127 112
imp 11105 11106
= 4961 13
= 225 5
imp 11108 11109
all 11110
spec 46 112 1100
spec 11111 17 11112
spec 11107 231 11113
+ 8061 127
= 11115 1
= 475 1
+ 7582 112
+ 8061 112
= 11118 11119
imp 648 2216
imp 121 11121
spec 214 5 1100
spec 11122 1 11123
= 420 226
imp 11125 89
all 11126
imp 11127 89
= 224 476
imp 11129 89
all 11130
imp 11131 89
+ 520 112
= 11133 475
+ 7582 127
= 11135 475
imp 11136 204
imp 11134 11137
imp 11132 11138
= 1510 1466
imp 11140 89
all 11141
imp 11142 89
+ 3022 127
= 11144 512
* 476 1
+ 11146 225
= 11147 512
imp 11148 204
imp 11145 11149
imp 11143 11150
all 11151
= 1627 1502
imp 11153 89
all 11154
imp 11155 89
+ 3219 225
= 11157 915
* 1466 1
+ 11159 17
= 11160 915
imp 11161 204
imp 11158 11162
imp 11156 11163
all 11164
all 11165
= 224 1580
imp 11167 89
all 11168
imp 11169 89
+ 9707 112
= 11171 948
* 1502 1
+ 11173 17
= 11174 948
imp 11175 204
imp 11172 11176
imp 11170 11177
all 11178
all 11179
all 11180
= 232 1652
= 235 1652
imp 11183 204
imp 11182 11184
imp 230 11185
all 11186
all 11187
all 11188
all 11189
spec 244 225 1100
spec 11190 127 11191
spec 11181 17 11192
spec 11166 112 11193
spec 11152 1 11194
spec 11139 5 11195
mp 11128 11196 1100
mp 236 11197 1100
mp 233 11198 1100
mp 108 11124 11199
= 1510 476
imp 11201 89
all 11202
imp 11203 89
= 11115 475
= 11118 475
imp 11206 648
imp 11205 11207
imp 11204 11208
= 1627 1466
imp 11210 89
all 11211
imp 11212 89
+ 3022 225
= 11214 512
+ 11146 127
= 11216 512
imp 11217 204
imp 11215 11218
imp 11213 11219
all 11220
= 1661 1502
imp 11222 89
all 11223
imp 11224 89
+ 3219 475
= 11226 915
imp 11227 11162
imp 11225 11228
all 11229
all 11230
spec 11181 112 11192
spec 11231 17 11232
spec 11221 5 11233
spec 11209 1 11234
mp 230 11235 1100
mp 233 11236 1100
mp 236 11237 1100
mp 204 11200 11238
subst 373 5 1 11239 2276
subst 2235 1 5 11240 6685
refl 10732
law 11242
subst 11120 5 1 11241 11243
= 1 11133
refl 235
law 11246
subst 11245 235 225 1100 11247
subst 11117 235 10732 11244 11248
subst 11116 225 10732 11249 1100
mp 11104 11114 11250
mp 9749 1100 11251
intro 11252
gen 11253
mp 11103 1100 11254
intro 11255
dne 11256
mp 37 1100 11257
intro 11258
gen 11259
mp 255 1100 11260
intro 11261
dne 11262
intro 11263
mp 268 1100 1100
intro 11265
intro 11266
mp 270 1100 11267
intro 11268
dne 11269
mp 268 11264 11270
intro 11271
mp 270 1100 10809
intro 11273
dne 11274
mp 263 11272 11275
intro 11276
mp 271 11277 1100
intro 11278
mp 256 1100 1100
intro 11280
intro 11281
mp 258 1100 11282
intro 11283
dne 11284
mp 256 11279 11285
intro 11286
mp 250 1100 1100
intro 11288
intro 11289
mp 258 1100 11290
intro 11291
dne 11292
mp 250 11287 11293
intro 11294
mp 259 11295 1100
intro 11296
intro 11297
gen 11298
gen 11299
gen 11300
gen 11301
mp 277 11101 11302
intro 11303
s 11115
+ 11305 1
= 11306 11115
imp 11307 89
all 11308
imp 11309 89
spec 181 232 1100
+ 11133 1
= 11312 11115
imp 11313 89
all 11314
imp 11315 89
= 11306 11133
imp 11317 89
all 11318
imp 11319 89
+ 10376 225
s 11321
+ 11322 1
* 476 17
+ 11324 127
= 11323 11325
imp 11326 89
all 11327
imp 11328 89
+ 11325 1
= 11330 5
imp 11331 89
all 11332
imp 11333 89
= 11323 5
imp 11335 89
all 11336
imp 11337 89
imp 11334 11338
imp 11329 11339
* 1466 127
+ 11341 475
s 11342
+ 11343 1
= 11344 17
imp 11345 89
all 11346
imp 11347 89
= 11344 5
imp 11349 89
all 11350
imp 11351 89
imp 108 11352
imp 11348 11353
all 11354
s 232
spec 125 11356 1100
spec 11355 235 11357
spec 11340 232 11358
+ 8061 226
+ 11360 1
= 11361 11133
imp 11362 89
all 11363
imp 11364 89
= 11306 11360
imp 11366 89
all 11367
imp 11368 89
+ 10376 476
= 11323 11370
imp 11371 89
all 11372
imp 11373 89
+ 11370 1
= 11375 5
imp 11376 89
all 11377
imp 11378 89
imp 11379 11338
imp 11374 11380
spec 11355 10768 11357
spec 11381 235 11382
+ 8061 223
+ 11384 1
= 11385 11360
imp 11386 89
all 11387
imp 11388 89
= 11306 11384
imp 11390 89
all 11391
imp 11392 89
+ 10376 226
= 11323 11394
imp 11395 89
all 11396
imp 11397 89
+ 11394 1
= 11399 5
imp 11400 89
all 11401
imp 11402 89
imp 11403 11338
imp 11398 11404
+ 231 246
spec 11355 11406 11357
spec 11405 10768 11407
= 11356 11406
= 11305 1
imp 11410 11338
spec 110 11356 1100
spec 11411 11406 11412
= 1 11384
addS 231 112
law 11415
refl 11406
law 11417
subst 11414 11406 11356 11416 11418
mp 11409 11413 11419
mp 11393 11408 11420
+ 8061 1
= 11422 8061
imp 11423 89
all 11424
imp 11425 89
+ 10376 1
= 11427 10376
imp 11428 89
all 11429
imp 11430 89
= 1510 5
imp 11432 89
all 11433
imp 11434 89
+ 10376 5
= 11399 11436
imp 11437 89
all 11438
imp 11439 89
imp 11435 11440
imp 11431 11441
+ 11341 1
= 11443 11341
imp 11444 89
all 11445
imp 11446 89
+ 11341 17
+ 11448 1
+ 11341 5
= 11449 11450
imp 11451 89
all 11452
imp 11453 89
imp 108 11454
imp 11447 11455
all 11456
+ 2455 1
= 11458 112
imp 11459 89
all 11460
imp 11461 89
+ 2455 17
+ 11463 1
= 11464 135
imp 11465 89
all 11466
imp 11467 89
imp 108 11468
imp 11462 11469
all 11470
all 11471
spec 144 231 1100
spec 11472 231 11473
spec 11457 246 11474
spec 11442 223 11475
spec 92 231 1100
mp 11426 11476 11477
mp 230 11478 1100
mp 11389 11421 11479
mp 11369 11383 11480
+ 520 1
= 11482 11133
imp 11483 89
all 11484
imp 11485 89
= 11361 520
imp 11487 89
all 11488
imp 11489 89
= 11375 11324
imp 11491 89
all 11492
imp 11493 89
+ 11324 1
= 11495 5
imp 11496 89
all 11497
imp 11498 89
imp 11499 11379
imp 11494 11500
+ 11341 1466
+ 11502 1
= 11503 17
imp 11504 89
all 11505
imp 11506 89
= 11503 5
imp 11508 89
all 11509
imp 11510 89
imp 108 11511
imp 11507 11512
all 11513
spec 125 10768 1100
spec 11514 234 11515
spec 11501 235 11516
* 226 168
+ 11518 1
= 11519 520
imp 11520 89
all 11521
imp 11522 89
= 11361 11518
imp 11524 89
all 11525
imp 11526 89
* 476 246
= 11375 11528
imp 11529 89
all 11530
imp 11531 89
+ 11528 1
= 11533 5
imp 11534 89
all 11535
imp 11536 89
imp 11537 11379
imp 11532 11538
spec 11514 10764 11515
spec 11539 234 11540
= 10768 10764
= 11360 1
imp 11543 11379
spec 110 10768 1100
spec 11544 10764 11545
= 1 11518
mulS 223 5
law 11548
refl 10764
law 11550
subst 11547 10764 10768 11549 11551
mp 11542 11546 11552
mp 11527 11541 11553
= 11533 3022
imp 11555 89
all 11556
imp 11557 89
imp 1428 11558
imp 10375 11559
= 1661 1466
imp 11561 89
all 11562
imp 11563 89
* 1466 17
+ 11565 1
= 11566 3219
imp 11567 89
all 11568
imp 11569 89
imp 108 11570
imp 11564 11571
all 11572
= 2354 112
imp 11574 89
all 11575
imp 11576 89
* 1502 17
+ 11578 1
= 11579 148
imp 11580 89
all 11581
imp 11582 89
imp 108 11583
imp 11577 11584
all 11585
all 11586
spec 157 223 1100
spec 11587 223 11588
spec 11573 6 11589
spec 11560 1 11590
mp 10371 11591 10414
mp 186 11592 1100
mp 11523 11554 11593
mp 11490 11517 11594
= 235 235
spec 11484 17 1100
mp 11596 11597 11247
intro 11598
mp 11486 11595 11599
mp 11365 11481 11600
mp 11320 11359 11601
= 235 232
= 11133 1
imp 11604 11334
spec 110 235 1100
spec 11605 232 11606
= 1 11115
refl 232
law 11609
subst 11608 232 225 1100 11610
subst 11604 225 232 11611 1100
mp 11603 11607 11612
mp 11316 11602 11613
mp 11310 11311 11614
intro 11615
imp 204 89
spec 221 1 1100
spec 220 5 11618
mp 11617 11619 1100
mp 186 11616 11620
intro 11621
dne 11622
intro 11623
intro 11624
intro 11625
gen 11626
gen 11627
gen 11628
gen 11629
gen 11630
gen 11631
mp 245 11304 11632
intro 11633
imp 2235 89
spec 209 5 6666
imp 656 648
spec 206 5 1100
spec 11637 1 11638
mp 200 11639 1100
mp 204 11636 11640
spec 9241 1 9242
subst 2235 1 5 1100 6685
mp 104 11642 11643
mp 108 1100 11644
intro 11645
mp 11635 11641 11646
intro 11647
gen 11648
gen 11649
mp 222 11634 11650
intro 11651
spec 1441 1 1442
spec 6429 5 11653
spec 2219 1 2220
mp 108 11655 1100
mp 187 11656 1100
mp 186 11654 11657
mp 204 11658 1100
mp 1415 1416 11659
intro 11660
dne 11661
intro 11662
intro 11663
gen 11664
gen 11665
mp 215 11652 11666
intro 11667
mp 192 8971 1100
= 224 112
imp 11670 89
all 11671
imp 11672 89
spec 11671 1 1100
+ 223 5
= 11675 1
= 1 133
refl 135
law 11678
subst 11677 135 17 1100 11679
subst 555 17 135 11680 4602
= 11675 128
+ 51 3210
+ 112 193
+ 127 6
= 1 11685
= 11685 1
+ 112 341
+ 127 4947
= 11689 1
+ 51 113
+ 51 3009
= 11692 341
spec 5186 1 5187
refl 11691
law 11695
subst 11693 113 3210 11694 11696
+ 127 341
+ 51 128
= 11698 11699
spec 5198 51 5199
spec 11700 1 11701
subst 11690 11691 11683 11697 11702
= 11685 128
refl 11684
law 11705
subst 11704 193 341 7453 11706
subst 11687 11688 11683 11703 11707
subst 11686 11684 11683 11708 11706
+ 5591 1
+ 4928 5
= 11711 1
+ 4928 1
= 11713 11699
spec 6838 112 6839
spec 11714 1 11715
subst 11712 11691 11683 11697 11716
= 11675 13
refl 420
law 11719
subst 11718 246 5591 5817 11720
subst 11676 11710 11683 11717 11721
subst 11676 11683 11684 11709 11722
subst 11682 193 5 8210 11723
subst 11676 135 17 11681 11724
mp 6424 11674 11725
intro 11726
mp 11673 1100 11727
intro 11728
gen 11729
mp 196 11669 11730
intro 11731
dne 11732
mp 6427 1100 11733
intro 11734
= 112 113
= 1 5803
refl 7410
law 11738
subst 11737 7410 17 7826 11739
subst 11736 0 1 8978 11740
subst 9974 25 5 1100 11741
mp 37 1100 11742
intro 11743
dne 11744
mp 6427 1100 11745
intro 11746
mp 192 11735 11747
intro 11748
dne 11749
mp 6427 1100 11750
intro 11751
gen 11752
mp 107 1100 11753
intro 11754
dne 11755
intro 11756
intro 11757
gen 11758
gen 11759
mp 211 11668 11760
intro 11761
imp 186 89
= 8 168
imp 11764 89
all 11765
imp 11766 89
imp 11763 11767
all 11768
imp 206 11769
all 11770
imp 97 89
imp 11772 9006
all 11773
ind 206
mp 97 1100 6435
intro 11776
dne 11777
intro 11778
gen 11779
mp 11774 11775 11780
= 25 246
imp 11782 89
all 11783
imp 11784 89
spec 175 1 1100
spec 174 17 11786
imp 9068 693
spec 11788 1 1100
= 224 6
imp 11790 89
all 11791
imp 11792 89
imp 861 11793
spec 175 17 1100
spec 11794 1 11795
mp 121 11796 1100
subst 1438 193 5 8210 11797
mp 6427 1100 11798
intro 11799
mp 656 11789 11800
mp 648 11787 11801
subst 9064 193 5 8210 11802
mp 11785 1100 11803
intro 11804
gen 11805
mp 196 11669 11806
intro 11807
dne 11808
mp 11767 1100 11809
intro 11810
spec 97 6 1100
subst 8989 0 1 8978 11812
mp 11767 1100 11813
intro 11814
mp 192 11811 11815
intro 11816
dne 11817
intro 11818
gen 11819
intro 11820
gen 11821
mp 11771 11781 11822
mp 207 11762 11823
intro 11824
= 193 0
imp 11826 89
= 6 193
imp 11828 89
all 11829
imp 11830 89
imp 11827 11831
imp 198 11832
all 11833
= 0 0
imp 11835 89
= 0 193
imp 11837 89
all 11838
imp 11839 89
imp 11836 11840
ind 198
refl 0
law 11843
mp 11835 1100 11844
intro 11845
dne 11846
intro 11847
mp 11841 11842 11848
= 193 193
spec 11829 1 1100
refl 193
law 11852
mp 11850 11851 11853
intro 11854
intro 11855
intro 11856
gen 11857
mp 11834 11849 11858
mp 199 11825 11859
intro 11860
mp 186 11654 1100
spec 110 1 1100
spec 109 5 11863
subst 373 5 1 1100 2276
mp 2235 11864 11865
mp 204 11862 11866
mp 1415 1416 11867
intro 11868
intro 11869
gen 11870
gen 11871
mp 190 11861 11872
intro 11873
nz 1
law 11875
+ 5 193
= 11877 7408
+ 1 6
= 11879 1392
= 6 0
imp 11880 11881
+ 1 168
= 11883 13
= 168 5
imp 11884 11885
all 11886
spec 46 193 1100
spec 11887 0 11888
spec 11882 5 11889
+ 17 6
= 11891 1
= 1 7410
refl 7408
law 11894
subst 11893 7408 5 7414 11895
subst 7386 5 7408 11896 1100
+ 17 4947
= 11898 1
+ 17 341
= 11900 7396
spec 5039 51 5040
spec 11901 1 11902
subst 11899 6283 7383 7394 11903
= 11891 25
refl 11877
law 11906
subst 11905 193 341 7453 11907
subst 11892 6282 7383 11904 11908
subst 11892 7383 7 7429 11909
subst 11892 7 7408 11897 11910
mp 11878 11890 11911
mp 11826 11876 11912
mp 89 1100 11913
intro 11914
gen 11915
mp 179 1100 11916
intro 11917
dne 11918
intro 11919
gen 11920
mp 182 11874 11921
intro 11922
spec 9352 1 1100
+ 246 5
= 11925 193
= 1 135
refl 25
law 11928
subst 11927 25 5 1100 11929
subst 373 5 25 11930 2276
= 11925 1
+ 51 42
s 25
s 135
= 1 11935
= 11935 1
+ 42 51
+ 5 112
+ 11939 51
= 11940 1
+ 1 7387
spec 6284 17 6286
+ 1 7405
+ 5 5799
= 11945 8
refl 11944
law 11947
subst 11946 7405 7387 7821 11948
+ 11939 1
= 11950 5037
spec 22 17 4727
spec 11951 51 11952
subst 11941 11944 11942 11949 11953
subst 11941 11942 11933 11943 11954
s 42
= 1 11940
+ 42 0
s 11958
+ 11939 0
s 11960
= 11961 193
add0 42
law 11963
refl 11959
law 11965
subst 11962 11958 42 11964 11966
addS 42 0
law 11968
subst 11941 11959 11956 11967 11969
refl 11938
law 11971
subst 11957 11938 11956 11970 11972
= 11935 193
spec 3211 1 3212
refl 11934
law 11976
subst 11974 25 42 11975 11977
subst 11937 11956 11938 11973 11978
subst 11937 11938 11933 11955 11979
subst 11936 11934 11933 11980 11977
+ 5591 5
= 11982 1
+ 51 135
= 11984 341
refl 7396
law 11986
subst 11985 25 42 11975 11987
= 11710 11691
spec 6838 17 6839
spec 11989 1 11990
subst 11983 7396 11933 11988 11991
= 11925 13
refl 169
law 11994
subst 11993 168 7387 7836 11995
subst 11932 7395 11933 11992 11996
subst 11932 11933 11934 11981 11997
subst 11926 25 5 11931 11998
mp 170 11924 11999
intro 12000
mp 9354 1100 12001
intro 12002
gen 12003
mp 107 1100 12004
intro 12005
dne 12006
intro 12007
gen 12008
gen 12009
mp 176 11923 12010
intro 12011
spec 130 1 1100
+ 113 5
= 12014 18
= 5514 113
= 3009 112
imp 12016 12017
= 2870 8
= 2869 5
imp 12019 12020
all 12021
spec 40 113 1100
spec 12022 17 12023
spec 12018 5 12024
+ 3009 17
= 12026 1
+ 1 11939
+ 133 5
= 1 12029
= 12029 1
+ 17 127
+ 12032 5
= 12033 1
+ 5 3210
spec 32 112 5055
+ 17 3009
= 12037 25
refl 5037
law 12039
subst 12038 113 3210 11694 12040
+ 12032 1
+ 17 128
= 12042 12043
spec 4684 112 4685
spec 12044 1 12045
subst 12034 5037 12035 12041 12046
subst 12034 12035 12028 12036 12047
= 12029 13
spec 5186 5 5187
refl 159
law 12051
subst 12049 135 11939 12050 12052
subst 12031 11950 12028 12048 12053
subst 12030 159 12028 12054 12052
+ 3210 5
+ 5 127
+ 12057 17
= 12058 1
+ 1 135
+ 5 133
= 12061 8
refl 12060
law 12063
subst 12062 135 11939 12050 12064
+ 12057 1
= 12066 5207
spec 22 112 4727
spec 12067 5 12068
subst 12059 12060 12028 12065 12069
= 12026 42
refl 12014
law 12072
subst 12071 113 3210 11694 12073
subst 12027 12056 12028 12070 12074
subst 12027 12028 159 12055 12075
subst 12027 159 18 1100 12076
mp 12015 12025 12077
mp 114 12013 12078
intro 12079
mp 132 1100 12080
intro 12081
gen 12082
mp 162 1100 12083
intro 12084
dne 12085
intro 12086
gen 12087
gen 12088
gen 12089
mp 167 12012 12090
intro 12091
* 225 112
+ 12093 1
= 12094 146
imp 12095 89
all 12096
imp 12097 89
* 475 127
+ 12099 1
= 12100 12093
imp 12101 89
all 12102
imp 12103 89
+ 5422 5293
+ 12093 12105
= 12106 146
spec 12102 12105 1100
+ 5447 64
+ 12099 12109
= 12110 5940
= 1 4565
refl 781
law 12113
subst 12112 781 127 1100 12114
subst 4081 127 781 12115 4083
* 4565 5
+ 5447 12117
+ 12099 12118
* 4565 1
= 12119 12120
= 1 3009
refl 113
law 12123
subst 12122 113 17 1100 12124
subst 555 17 113 12125 4602
= 12119 1
+ 5422 5562
+ 4608 12128
+ 64 12129
* 781 113
* 4565 3009
= 1 12132
= 12132 1
+ 5 225
* 12135 3210
+ 17 475
* 12137 12057
= 12138 1
+ 64 5422
+ 4608 5562
+ 12140 12141
+ 5446 5447
* 127 475
+ 4627 12144
+ 12143 12145
= 12146 1
+ 5422 12141
+ 64 12148
+ 5447 12145
+ 5446 12150
= 12151 5465
+ 5447 4654
+ 4627 6823
= 12153 12154
spec 7880 4608 7881
spec 12155 5562 12156
refl 12149
law 12158
subst 12152 12148 12129 12157 12159
+ 12143 1
+ 5446 6823
= 12161 12162
spec 5582 5422 5583
spec 12163 12141 12164
subst 12147 12149 12130 12160 12165
* 5 3210
* 225 3210
+ 12167 12168
* 17 12057
* 475 12057
+ 12170 12171
= 12172 1
+ 12140 12168
+ 12143 12171
= 12175 12161
= 12171 1
+ 4944 12093
+ 5266 12099
= 12179 1
+ 4608 12093
+ 4627 12099
= 12182 4654
spec 5273 112 5274
refl 12181
law 12185
subst 12183 12093 5562 12184 12186
+ 1 12099
= 12179 12188
refl 12178
law 12190
subst 12189 4944 4608 5275 12191
subst 12180 12181 12141 12187 12192
* 475 8
+ 5266 5272
= 12194 12195
* 512 8
* 512 5
+ 12198 8024
= 12197 12199
all 12200
spec 74 225 1100
spec 12201 1 12202
spec 12196 112 12203
subst 12177 12178 12141 12193 12204
refl 12174
law 12206
subst 12176 12168 12141 12205 12207
+ 1 12171
= 12172 12209
= 12170 1
+ 59 5422
+ 69 5447
= 12213 7700
refl 12212
law 12215
subst 12214 59 64 6883 12216
spec 4796 1 4797
spec 72 112 12218
subst 12211 12212 12140 12217 12219
refl 12169
law 12221
subst 12210 12167 12140 12220 12222
subst 12173 12174 12142 12208 12223
* 12137 1
+ 70 5272
= 12225 12226
* 135 1
+ 622 59
= 12228 12229
all 12230
spec 80 5 1100
spec 12231 225 12232
spec 12227 3210 12233
subst 12139 12169 12142 12224 12234
subst 12139 12142 12130 12166 12235
* 12135 113
* 12137 3009
= 12238 12225
refl 12237
law 12240
subst 12239 113 3210 11694 12241
* 1 3009
= 12132 12243
spec 4890 5 4891
refl 12131
law 12246
subst 12244 781 12135 12245 12247
subst 12134 12237 12136 12242 12248
subst 12134 12136 12130 12236 12249
subst 12133 12131 12130 12250 12247
+ 4608 5422
+ 64 12252
+ 5562 12253
+ 4627 5447
+ 5446 12255
+ 12144 12256
= 12257 1
+ 5562 12252
+ 64 12259
+ 12144 12255
+ 5446 12261
= 12262 5465
= 12261 1
+ 5562 5422
+ 4608 12265
+ 12144 5447
+ 4627 12267
= 12268 4654
+ 12144 1
+ 1 12144
= 12270 12271
spec 15 5562 1100
spec 12272 5422 12273
refl 12266
law 12275
subst 12269 12265 12128 12274 12276
+ 12144 4654
+ 4627 12270
= 12278 12279
* 225 512
+ 12281 8
+ 12281 1
+ 5 12283
= 12282 12284
all 12285
spec 34 5562 1100
spec 12286 4608 12287
spec 12280 5422 12288
subst 12264 12266 12129 12277 12289
refl 12260
law 12291
subst 12263 12259 12129 12290 12292
+ 12144 5465
+ 5446 12270
= 12294 12295
spec 12286 64 12287
spec 12296 12252 12297
subst 12258 12260 12130 12293 12298
* 781 1
+ 5422 12300
+ 5562 12301
+ 12144 12118
= 12303 12270
= 12118 1
+ 64 4608
+ 5422 12306
+ 5446 4627
+ 5447 12308
= 12309 1
+ 5422 4608
+ 64 12311
+ 5447 4627
+ 5446 12313
= 12314 5465
spec 7701 4608 7702
refl 12312
law 12317
subst 12315 12311 12252 12316 12318
+ 5447 5465
= 12320 12162
spec 7880 64 7881
spec 12321 4608 12322
subst 12310 12312 12253 12319 12323
= 12118 6823
= 12117 1
* 12135 1
* 12137 5
= 12328 1
+ 59 4944
+ 69 5266
= 12331 1
+ 64 4944
+ 5446 5266
= 12334 5465
refl 12333
law 12336
subst 12335 4944 4608 5275 12337
= 12331 5279
refl 12330
law 12340
subst 12339 59 64 6883 12341
subst 12332 12333 12306 12338 12342
spec 12227 1 12233
subst 12329 12330 12306 12343 12344
= 12117 64
refl 12300
law 12347
subst 12346 781 12135 12245 12348
subst 12326 12327 12306 12345 12349
refl 12301
law 12351
subst 12325 12300 12306 12350 12352
subst 12305 12307 12253 12324 12353
refl 12302
law 12355
subst 12304 12301 12253 12354 12356
+ 1 12118
= 12119 12358
+ 12093 12301
refl 12360
law 12361
subst 12359 12093 5562 12184 12362
subst 12127 12302 12254 12357 12363
subst 12127 12254 12130 12299 12364
subst 12127 12130 12131 12251 12365
subst 12121 113 17 12126 12366
subst 12111 781 127 12116 12367
mp 12107 12108 12368
intro 12369
mp 12104 1100 12370
intro 12371
gen 12372
mp 116 1100 12373
intro 12374
dne 12375
mp 12098 1100 12376
intro 12377
gen 12378
mp 131 1100 12379
intro 12380
dne 12381
intro 12382
intro 12383
gen 12384
gen 12385
gen 12386
gen 12387
mp 158 12092 12388
intro 12389
+ 225 112
+ 12391 1
= 12392 133
imp 12393 89
all 12394
imp 12395 89
+ 475 127
+ 12397 1
= 12398 12391
imp 12399 89
all 12400
imp 12401 89
+ 12391 8
= 12403 133
spec 12400 8 1100
+ 12397 18
= 12406 3210
+ 4565 1
= 12406 12408
= 12406 1
+ 112 225
+ 5 12411
+ 1 12412
+ 781 113
+ 4565 3009
= 1 12415
= 12415 1
+ 12135 3210
+ 12137 12057
= 12419 1
+ 1 12411
+ 5 12421
spec 32 12411 5055
+ 225 3210
+ 5 12424
+ 475 12057
+ 17 12426
= 12427 25
= 12426 1
+ 1 12391
+ 5 12397
= 12431 8
spec 4890 112 4891
refl 12430
law 12434
subst 12432 12391 12411 12433 12435
+ 475 8
+ 5 2931
= 12437 12438
+ 512 8
+ 5 2946
= 12440 12441
all 12442
spec 34 225 1100
spec 12443 1 12444
spec 12439 112 12445
subst 12429 12430 12421 12436 12446
refl 12425
law 12448
subst 12428 12424 12421 12447 12449
+ 12137 1
+ 17 2931
= 12451 12452
spec 4684 225 4685
spec 12453 3210 12454
subst 12420 12425 12422 12450 12455
subst 12420 12422 12413 12423 12456
+ 12135 113
+ 12137 3009
= 12459 12451
refl 12458
law 12461
subst 12460 113 3210 11694 12462
+ 1 3009
= 12415 12464
refl 12414
law 12466
subst 12465 781 12135 12245 12467
subst 12417 12458 12418 12463 12468
subst 12417 12418 12413 12457 12469
subst 12416 12414 12413 12470 12467
+ 12411 13
+ 127 475
+ 12473 4737
= 12474 1
+ 1 12135
+ 112 12476
+ 5 12137
+ 127 12478
= 12479 1
+ 112 12135
+ 1 12481
+ 127 12137
+ 5 12483
= 12484 8
+ 127 25
= 12486 12043
spec 5198 5 5199
spec 12487 225 12488
refl 12482
law 12490
subst 12485 12481 12412 12489 12491
spec 5208 12135 5209
subst 12480 12482 12413 12492 12493
+ 225 13
+ 112 12495
+ 475 4737
+ 127 12497
= 12498 128
= 12497 1
+ 1 781
+ 5 4565
= 12502 8
refl 12501
law 12504
subst 12503 781 12135 12245 12505
spec 12439 5 12445
subst 12500 12501 12476 12506 12507
refl 12496
law 12509
subst 12499 12495 12476 12508 12510
+ 12473 1
+ 127 2931
= 12512 12513
+ 781 1
= 12515 5195
all 12516
spec 23 112 1100
spec 12517 225 12518
spec 12514 13 12519
subst 12475 12496 12477 12511 12520
subst 12475 12477 12413 12494 12521
+ 12411 8
+ 12473 18
= 12524 12512
refl 12523
law 12526
subst 12525 8 13 4997 12527
+ 1 18
= 12406 12529
refl 12403
law 12531
subst 12530 12391 12411 12433 12532
subst 12410 12523 12472 12528 12533
subst 12410 12472 12413 12522 12534
subst 12410 12413 12414 12471 12535
subst 12409 113 17 12126 12536
subst 12407 781 127 12116 12537
mp 12404 12405 12538
intro 12539
mp 12402 1100 12540
intro 12541
gen 12542
mp 116 1100 12543
intro 12544
dne 12545
mp 12396 1100 12546
intro 12547
gen 12548
mp 131 1100 12549
intro 12550
dne 12551
intro 12552
intro 12553
gen 12554
gen 12555
gen 12556
gen 12557
mp 145 12390 12558
intro 12559
= 5206 17
spec 9264 8 1100
+ 225 18
= 12563 1
= 12563 13
= 1 2869
subst 12566 3009 112 1100 3016
refl 112
law 12568
subst 6622 112 3009 12567 12569
+ 1 12057
+ 2869 5
= 1 12572
= 12572 1
+ 3207 5
= 12575 1
+ 5 4731
spec 32 127 5055
+ 17 781
= 12579 25
spec 4962 1 4963
refl 5207
law 12582
subst 12580 128 4731 12581 12583
+ 3207 1
+ 17 2919
= 12585 12586
spec 4684 127 4685
spec 12587 1 12588
subst 12576 5207 12577 12584 12589
subst 12576 12577 12571 12578 12590
= 12572 13
spec 4962 5 4963
refl 5514
law 12594
subst 12592 3009 12057 12593 12595
subst 12574 12066 12571 12591 12596
subst 12573 5514 12571 12597 12595
+ 127 13
+ 225 4737
= 12600 1
+ 5 2869
= 12602 8
refl 12464
law 12604
subst 12603 3009 12057 12593 12605
all 12439
spec 34 127 1100
spec 12607 1 12608
spec 5197 5 12609
subst 12601 12464 12571 12606 12610
= 12563 2919
refl 5206
law 12613
subst 12612 8 13 4997 12614
subst 12564 12599 12571 12611 12615
subst 12564 12571 5514 12598 12616
subst 12565 3009 112 12570 12617
subst 12564 113 17 12126 12618
mp 12561 12562 12619
intro 12620
mp 9266 1100 12621
intro 12622
gen 12623
mp 116 1100 12624
intro 12625
dne 12626
mp 4229 1100 12627
intro 12628
gen 12629
mp 116 1100 12630
intro 12631
dne 12632
intro 12633
intro 12634
gen 12635
gen 12636
gen 12637
mp 126 12560 12638
intro 12639
= 7408 1
spec 106 0 1100
= 7410 1
subst 12643 5 1 1100 7414
mp 12641 12642 12644
intro 12645
intro 12646
gen 12647
gen 12648
mp 111 12640 12649
intro 12650
= 7435 193
spec 100 51 1100
= 1 6
subst 12654 193 341 7453 11853
subst 7439 341 193 12655 7437
mp 12652 12653 12656
intro 12657
gen 12658
mp 103 12651 12659
intro 12660
spec 95 1 1100
spec 3 1 1100
mp 3 12662 12663
intro 12664
gen 12665
mp 98 12661 12666
intro 12667
= 1392 1
spec 90 0 1100
mp 12669 12670 7443
intro 12671
gen 12672
mp 93 12668 12673
intro 12674
* 69 193
* 5 193
* 17 12677
= 12676 12678
imp 84 12679
all 12680
* 59 0
* 1 0
* 5 12683
= 12682 12684
ind 84
* 69 0
= 12687 1
* 5 0
* 17 0
= 12690 70
= 1 12689
mul0 1
law 12693
refl 12683
law 12695
subst 12692 12683 0 12694 12696
refl 12689
law 12698
subst 12691 0 12683 12697 12699
= 1 12690
mul0 5
law 12702
subst 12701 12689 0 12703 12699
subst 8972 12689 12684 12700 12704
mul0 59
law 12706
subst 12688 0 12684 12705 12707
mp 12685 12686 12708
* 678 6
= 12710 1
+ 82 69
* 678 5
+ 12713 678
= 12714 1
+ 83 69
+ 8132 678
= 12717 1
+ 59 5
* 17 12719
+ 69 17
* 112 12721
= 12722 622
* 17 6
= 1 12724
mulS 5 1
law 12726
refl 12677
law 12728
subst 12725 12677 12719 12727 12729
refl 12720
law 12731
subst 12723 12719 12677 12730 12732
= 1 12722
+ 69 1
* 112 12735
+ 8132 622
= 12736 12737
spec 5650 59 5651
spec 12738 5 12739
subst 12734 12720 12716 12740 12732
subst 12718 12720 12678 12733 12741
= 12714 7188
refl 12712
law 12744
subst 12743 82 83 1100 12745
subst 12715 12716 12678 12742 12746
mulS 69 1
law 12748
subst 12711 12712 12678 12747 12749
intro 12750
gen 12751
mp 12681 12709 12752
gen 12753
gen 12754
mp 87 12675 12755
intro 12756
+ 112 17
* 12758 5
= 12759 1
* 1 18
* 5 12758
= 12762 1
+ 6791 64
+ 5422 5446
= 12765 1
+ 70 64
+ 148 5446
+ 148 1
= 12768 12769
spec 66 1 1100
spec 65 5 12771
refl 12767
law 12773
subst 12770 64 59 12772 12774
+ 1 5446
= 12765 12776
spec 65 17 12771
refl 12764
law 12779
subst 12777 6791 70 12778 12780
subst 12766 12767 77 12775 12781
* 5 113
+ 5422 59
= 12783 12784
spec 73 17 4833
spec 12785 5 12786
subst 12763 12764 77 12782 12787
* 12758 1
* 1 12758
= 12789 12790
spec 66 18 1100
spec 12791 1 12792
subst 12760 12761 77 12788 12793
gen 12794
gen 12795
gen 12796
mp 81 12757 12797
intro 12798
* 17 11877
* 17 193
+ 69 12801
= 12800 12802
imp 72 12803
all 12804
* 5 1392
+ 59 12689
= 12806 12807
ind 72
* 17 7408
= 12810 1
= 69 1
+ 59 0
+ 69 0
= 12814 12735
refl 12813
law 12816
subst 12815 0 12689 12704 12817
= 1 12814
add0 59
law 12820
subst 12819 12813 59 12821 12817
subst 12812 12813 12807 12818 12822
= 12810 70
refl 12806
law 12825
subst 12824 1392 1 7443 12826
subst 12811 59 12807 12823 12827
mp 12808 12809 12828
* 112 11891
= 12830 1
* 17 9
s 18
* 112 12833
= 12834 1
+ 68 17
* 112 18
+ 12837 112
= 12838 1
+ 71 17
+ 678 148
+ 12841 112
= 12842 1
+ 70 17
+ 69 12844
+ 148 112
+ 678 12846
+ 678 1
= 12847 12848
* 112 6
= 1 12850
mulS 17 1
law 12852
refl 12801
law 12854
subst 12851 12801 12844 12853 12855
refl 12845
law 12857
subst 12849 12844 12801 12856 12858
+ 12841 1
+ 678 12769
= 12860 12861
+ 5417 5
+ 12863 1
+ 5417 8
= 12864 12865
all 12866
spec 23 69 1100
spec 12867 70 12868
spec 12862 17 12869
subst 12843 12845 12802 12859 12870
= 12838 3210
refl 12836
law 12873
subst 12872 68 71 1100 12874
subst 12839 12840 12802 12871 12875
mulS 17 8
law 12877
subst 12835 12836 12802 12876 12878
= 12830 622
addS 5 1
law 12881
refl 12800
law 12883
subst 12880 11877 9 12882 12884
subst 12831 12832 12802 12879 12885
intro 12886
gen 12887
mp 12805 12829 12888
gen 12889
gen 12890
mp 75 12799 12891
intro 12892
= 12677 10511
imp 65 12894
all 12895
= 12683 48
ind 65
= 12689 1
* 0 5
= 1 12900
spec 49 1 1100
refl 48
law 12903
subst 12901 48 0 12902 12904
subst 12899 0 48 12905 12694
mp 12897 12898 12906
= 12724 1
= 12721 1
+ 64 5
* 6 17
= 1 12911
spec 62 1 1100
spec 61 5 12913
refl 10511
law 12915
subst 12912 10511 12910 12914 12916
= 12721 42
refl 12719
law 12919
subst 12918 59 64 1100 12920
subst 12909 12910 10511 12917 12921
subst 12908 12719 10511 12922 12727
intro 12923
gen 12924
mp 12896 12907 12925
gen 12926
mp 67 12893 12927
intro 12928
* 6 193
+ 12677 193
= 12930 12931
imp 61 12932
all 12933
+ 12683 0
= 10652 12935
ind 61
= 10656 1
+ 12689 0
= 1 12939
add0 12683
law 12941
refl 12935
law 12943
subst 12940 12935 12683 12942 12944
subst 8972 12683 12935 12945 12697
subst 12938 0 12935 12946 10660
mp 12936 12937 12947
* 168 6
= 12949 1
+ 7665 168
= 12951 1
+ 60 6
+ 69 5
+ 12954 168
= 12955 1
+ 60 5
s 12957
+ 12954 17
s 12959
= 12960 1
+ 12719 1
s 12962
+ 12721 5
s 12964
= 12965 1
+ 12719 193
+ 12721 6
= 12968 11879
refl 12967
law 12970
subst 12969 12719 12677 12730 12971
= 1 12968
addS 12719 1
law 12974
subst 12973 12967 12963 12975 12971
subst 12966 12967 12931 12972 12976
= 12960 193
+ 12954 1
+ 12735 5
= 12979 12980
+ 764 1
+ 12848 5
= 12982 12983
all 12984
spec 29 59 1100
spec 12985 1 12986
spec 12981 5 12987
refl 12958
law 12989
subst 12978 12957 12962 12988 12990
subst 12961 12963 12931 12977 12991
addS 60 5
law 12993
subst 12956 12958 12931 12992 12994
= 12951 11883
subst 12996 58 60 1100 10780
subst 12952 12953 12931 12995 12997
mulS 6 1
law 12999
subst 12950 10778 12931 12998 13000
intro 13001
gen 13002
mp 12934 12948 13003
gen 13004
mp 63 12929 13005
intro 13006
* 51 193
= 13008 193
imp 56 13009
all 13010
= 1292 0
ind 56
mp 13012 13013 1372
* 51 6
= 13015 1
+ 55 51
+ 342 51
= 13018 1
+ 55 0
s 13020
+ 342 0
s 13022
= 13023 1
s 55
= 343 193
refl 13025
law 13027
subst 13026 55 1 1100 13028
= 13023 193
add0 55
law 13031
refl 13021
law 13033
subst 13030 13020 55 13032 13034
subst 13024 13025 193 13029 13035
addS 55 0
law 13037
subst 13019 13021 193 13036 13038
mulS 51 1
law 13040
subst 13016 13017 193 13039 13041
intro 13042
gen 13043
mp 13011 13014 13044
mp 57 13007 13045
intro 13046
= 4779 1
+ 12683 1
+ 12689 5
= 13050 1
= 13050 13
refl 13049
law 13053
subst 13052 12683 0 12694 13054
subst 13051 2 1 12663 13055
mulS 1 0
law 13057
subst 13048 13049 1 13056 13058
gen 13059
mp 54 13047 13060
intro 13061
* 0 193
= 13063 0
imp 49 13064
all 13065
* 0 0
= 13067 0
ind 49
mul0 0
law 13070
mp 13068 13069 13071
* 0 6
= 13073 1
+ 48 0
+ 12900 0
= 13076 1
add0 48
law 13078
subst 13077 48 0 1100 13079
mulS 0 1
law 13081
subst 13074 13075 0 13080 13082
intro 13083
gen 13084
mp 13066 13072 13085
mp 50 13062 13086
intro 13087
= 113 25
imp 13089 9749
= 128 8
= 127 5
imp 13091 13092
all 13093
spec 40 17 1100
spec 13094 5 13095
spec 13090 1 13096
= 135 1
= 11939 1
spec 14 5 7436
subst 13099 13 8 13100 1100
subst 13098 42 8 13101 11975
mp 36 13097 13102
intro 13103
gen 13104
gen 13105
gen 13106
mp 47 13088 13107
intro 13108
+ 17 193
= 13110 11877
imp 13111 37
imp 38 13112
all 13113
= 7408 1392
imp 13115 104
ind 38
subst 12643 1392 1 7443 1100
subst 2216 7408 1 13118 11896
intro 13119
mp 13116 13117 13120
= 11934 9
inj 25 8
law 13123
+ 112 6
= 13125 1
subst 13126 11877 9 12882 1100
= 1 13125
addS 17 1
law 13129
refl 13110
law 13131
subst 13128 13110 11934 13130 13132
subst 11937 13110 9 13127 13133
mp 13122 13124 13134
mp 36 1100 13135
intro 13136
intro 13137
gen 13138
mp 13114 13121 13139
gen 13140
gen 13141
mp 41 13109 13142
intro 13143
+ 112 18
= 13145 1
+ 12758 5
= 13147 1
+ 4737 1
+ 17 112
+ 13150 1
= 13151 5492
spec 4684 17 4685
spec 13152 1 13153
= 13147 13
spec 3211 5 3212
refl 19
law 13157
subst 13155 18 4737 13156 13158
subst 13148 13149 31 13154 13159
= 1 13147
+ 12758 1
= 13162 5491
spec 5516 5 5517
spec 13163 1 13164
subst 13161 19 20 13165 13158
subst 13146 19 31 13160 13166
gen 13167
gen 13168
gen 13169
mp 35 13144 13170
intro 13171
+ 17 13
+ 135 17
= 1 13174
spec 5516 1 5517
spec 4683 5 13176
refl 26
law 13178
subst 13175 26 13173 13177 13179
= 13145 113
refl 20
law 13182
subst 13181 8 13 4997 13183
subst 13146 13173 26 13180 13184
subst 13148 20 26 13185 13165
gen 13186
gen 13187
gen 13188
mp 30 13172 13189
intro 13190
+ 18 193
+ 17 11877
= 13192 13193
imp 21 13194
all 13195
+ 8 0
+ 5 1392
= 13197 13198
ind 21
+ 18 0
= 13201 1
= 18 25
= 1 7408
refl 1392
law 13205
subst 13204 1392 1 7443 13206
refl 8
law 13208
subst 13203 1 1392 13207 13209
add0 8
law 13211
subst 13202 8 13198 13210 13212
mp 13199 13200 13213
+ 12758 6
= 13215 1
s 19
s 13147
= 13218 1
s 20
s 13145
= 13221 1
+ 17 9
+ 112 12833
= 13224 113
= 1 11891
subst 13226 11877 9 12882 11907
refl 13223
law 13228
subst 13225 9 11877 13227 13229
= 1 13224
addS 17 8
law 13232
subst 13231 13223 13220 13233 13229
subst 13222 13223 13193 13230 13234
= 13218 193
refl 13217
law 13237
subst 13236 19 20 1100 13238
subst 13219 13220 13193 13235 13239
addS 18 1
law 13241
subst 13216 13217 13193 13240 13242
intro 13243
gen 13244
mp 13196 13214 13245
gen 13246
gen 13247
mp 24 13191 13248
intro 13249
= 11877 7378
imp 14 13251
all 13252
= 1392 2
ind 14
+ 0 5
= 1 13256
refl 2
law 13258
subst 13257 2 1 12663 13259
subst 12641 1 2 13260 7443
mp 13254 13255 13261
= 12833 1
s 13
= 1 7381
spec 11 1 1100
spec 10 5 13266
subst 13265 7378 13264 13267 7455
= 12833 193
refl 9
law 13270
subst 13269 8 13 1100 13271
subst 13263 13264 7378 13268 13272
subst 11892 9 7378 13273 12882
intro 13274
gen 13275
mp 13253 13262 13276
gen 13277
mp 16 13250 13278
intro 13279
+ 6 193
s 11877
= 13281 13282
imp 10 13283
all 13284
+ 193 0
= 13286 7440
ind 10
+ 6 0
= 13289 1
subst 11828 1 1392 13207 11853
add0 193
law 13292
subst 13290 193 7440 13291 13293
mp 13287 13288 13294
+ 168 6
= 13296 1
s 7
s 7384
= 13299 1
s 9
s 12833
= 13302 193
refl 13301
law 13304
subst 13303 9 11877 13227 13305
= 13299 193
refl 13298
law 13308
subst 13307 7 9 1100 13309
subst 13300 13301 13282 13306 13310
addS 6 1
law 13312
subst 13297 13298 13282 13311 13313
intro 13314
gen 13315
mp 13285 13295 13316
gen 13317
mp 12 13280 13318
intro 13319
+ 0 193
= 13321 193
imp 3 13322
all 13323
= 1389 0
ind 3
mp 13325 13326 1391
+ 0 6
= 13328 1
s 2
s 13256
= 13331 193
refl 13330
law 13333
subst 13332 2 1 1100 13334
addS 0 1
law 13336
subst 13329 13330 193 13335 13337
intro 13338
gen 13339
mp 13324 13327 13340
mp 4 13320 13341"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4))) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ (Nat.succ 0)))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4)))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → False) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n2))) + n0)))))))) → (n0 = 0))) :=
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
