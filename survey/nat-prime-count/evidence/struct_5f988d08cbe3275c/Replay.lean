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
v n7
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
s 39
+ 109 2
v n5
s 111
s 112
* 113 4
s 114
= 110 115
imp 116 8
all 117
imp 118 8
* 2 115
+ 120 39
= 12 121
imp 122 8
all 123
imp 124 8
imp 125 8
imp 119 126
imp 127 8
imp 128 8
imp 108 129
imp 130 8
imp 131 8
imp 21 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
+ 24 1
= 23 141
imp 142 8
all 143
imp 144 8
imp 145 105
all 146
all 147
s 32
+ 149 2
+ 111 1
s 151
* 152 4
s 153
= 150 154
imp 155 8
all 156
imp 157 8
* 2 154
+ 159 32
= 12 160
imp 161 8
all 162
imp 163 8
imp 164 8
imp 158 165
imp 166 8
imp 167 8
imp 148 168
imp 169 8
imp 170 8
imp 21 171
imp 172 8
imp 173 8
all 174
imp 175 8
imp 176 8
all 177
imp 178 8
= 4 2
imp 179 180
imp 140 181
all 182
all 183
all 184"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
= 7 17
imp 191 76
all 192
imp 193 76
imp 170 194
all 195
all 196
s 114
+ 198 1
v n5
s 200
= 199 201
imp 202 76
all 203
imp 204 76
* 198 5
+ 206 99
= 207 200
* 198 1
+ 209 17
= 210 200
imp 211 174
imp 208 212
imp 205 213
all 214
all 215
all 216
all 217
all 218
all 219
s 99
= 147 221
imp 222 76
all 223
imp 224 76
* 221 1
+ 226 17
= 227 114
imp 228 76
all 229
imp 230 76
imp 231 76
imp 225 232
imp 233 76
= 7 221
imp 235 76
all 236
imp 237 76
+ 226 5
= 239 114
imp 240 76
all 241
imp 242 76
imp 243 76
imp 238 244
imp 245 76
imp 246 91
imp 234 247
all 248
all 249
all 250
all 251
* 146 99
s 253
= 7 254
imp 255 76
all 256
imp 257 76
* 1 254
+ 259 5
= 114 260
imp 261 76
all 262
imp 263 76
imp 264 76
imp 258 265
imp 266 76
* 254 1
+ 268 5
= 269 114
imp 270 76
all 271
imp 272 76
imp 273 76
imp 258 274
imp 275 76
imp 267 276
all 277
all 278
all 279
all 280
* 221 114
s 282
= 147 283
imp 284 76
all 285
imp 286 76
* 1 283
+ 288 17
= 200 289
imp 290 76
all 291
imp 292 76
imp 293 76
imp 287 294
imp 295 76
= 7 283
imp 297 76
all 298
imp 299 76
+ 288 5
= 200 301
imp 302 76
all 303
imp 304 76
imp 305 76
imp 300 306
imp 307 76
imp 308 91
imp 296 309
all 310
all 311
all 312
all 313
all 314
s 0
+ 316 1
* 316 5
s 318
= 317 319
imp 320 76
all 321
imp 322 76
* 1 319
+ 324 0
= 17 325
imp 326 76
all 327
imp 328 76
imp 329 76
imp 323 330
imp 331 76
= 147 0
imp 333 76
all 334
imp 335 76
s 316
+ 337 1
= 338 17
imp 339 76
all 340
imp 341 76
= 52 99
imp 343 76
all 344
imp 345 76
= 1 316
imp 347 76
= 1 17
imp 348 349
imp 346 350
all 351
imp 352 76
imp 342 353
imp 354 76
s 6
+ 356 1
s 146
* 358 99
s 359
= 357 360
imp 361 76
all 362
imp 363 76
* 1 360
+ 365 6
= 114 366
imp 367 76
all 368
imp 369 76
imp 370 76
imp 364 371
imp 372 76
imp 355 373
imp 355 76
= 7 360
imp 376 76
all 377
imp 378 76
+ 365 5
= 114 380
imp 381 76
all 382
imp 383 76
imp 384 76
imp 379 385
imp 386 76
imp 375 387
imp 388 76
imp 374 389
imp 390 76
imp 267 391
imp 336 392
all 393
all 394
+ 221 1
= 396 319
imp 397 76
all 398
imp 399 76
+ 324 99
= 17 401
imp 402 76
all 403
imp 404 76
imp 405 76
imp 400 406
imp 407 76
imp 408 76
imp 395 409
imp 410 76
imp 411 76
imp 332 412
imp 413 76
imp 414 76
all 415
imp 416 76
imp 417 76
all 418
imp 419 76
imp 420 161
all 421
= 317 6
imp 423 76
all 424
imp 425 76
all 426
= 239 17
imp 428 76
all 429
imp 430 76
imp 431 76
imp 238 432
imp 433 76
imp 434 76
all 435
imp 436 76
all 437
all 438
imp 276 267
all 440
all 441
all 442
all 443
imp 267 76
all 445
imp 446 76
all 447
all 448
all 449
v n6
s 451
= 147 452
imp 453 76
all 454
imp 455 76
imp 456 392
all 457
all 458
s 198
* 460 5
s 461
= 396 462
imp 463 76
all 464
imp 465 76
* 1 462
+ 467 99
= 17 468
imp 469 76
all 470
imp 471 76
imp 472 76
imp 466 473
imp 474 76
imp 475 76
imp 459 476
imp 477 76
imp 478 76
imp 332 479
imp 480 76
imp 481 76
all 482
imp 483 76
imp 484 76
all 485
imp 486 76
v n7
= 147 488
imp 489 76
all 490
imp 491 76
imp 492 392
all 493
all 494
* 201 5
s 496
= 396 497
imp 498 76
all 499
imp 500 76
* 1 497
+ 502 99
= 17 503
imp 504 76
all 505
imp 506 76
imp 507 76
imp 501 508
imp 509 76
imp 510 76
imp 495 511
imp 512 76
imp 513 76
imp 332 514
imp 515 76
imp 516 76
all 517
imp 518 76
imp 519 76
all 520
imp 521 76
= 338 99
imp 523 76
all 524
imp 525 76
= 52 114
imp 527 76
all 528
imp 529 76
= 1 99
imp 348 531
imp 530 532
all 533
imp 534 76
imp 526 535
imp 536 76
imp 537 164
imp 537 76
imp 539 91
imp 540 76
imp 538 541
imp 542 76
imp 543 76
imp 522 544
imp 545 76
imp 546 76
all 547
imp 548 76
imp 487 549
all 550
all 551
= 199 497
imp 553 76
all 554
imp 555 76
+ 502 114
= 17 557
imp 558 76
all 559
imp 560 76
imp 561 76
imp 556 562
imp 563 76
imp 564 76
imp 495 565
imp 566 76
imp 567 76
imp 332 568
imp 569 76
imp 570 76
all 571
imp 572 76
imp 573 76
all 574
imp 575 76
imp 522 91
imp 576 577
all 578
all 579
all 580
s 488
= 147 582
imp 583 76
all 584
imp 585 76
imp 586 392
all 587
all 588
s 201
* 590 5
s 591
= 396 592
imp 593 76
all 594
imp 595 76
* 1 592
+ 597 99
= 17 598
imp 599 76
all 600
imp 601 76
imp 602 76
imp 596 603
imp 604 76
imp 605 76
imp 589 606
imp 607 76
imp 608 76
imp 332 609
imp 610 76
imp 611 76
all 612
imp 613 76
imp 614 76
all 615
imp 616 76
= 199 592
imp 618 76
all 619
imp 620 76
+ 597 114
= 17 622
imp 623 76
all 624
imp 625 76
imp 626 76
imp 621 627
imp 628 76
imp 629 76
imp 589 630
imp 631 76
imp 632 76
imp 332 633
imp 634 76
imp 635 76
all 636
imp 637 76
imp 638 76
all 639
imp 640 76
v n8
s 642
= 147 643
imp 644 76
all 645
imp 646 76
imp 647 392
all 648
all 649
+ 201 1
s 452
* 652 5
s 653
= 651 654
imp 655 76
all 656
imp 657 76
* 1 654
+ 659 200
= 17 660
imp 661 76
all 662
imp 663 76
imp 664 76
imp 658 665
imp 666 76
imp 667 76
imp 650 668
imp 669 76
imp 670 76
imp 332 671
imp 672 76
imp 673 76
all 674
imp 675 76
imp 676 76
all 677
imp 678 76
= 396 654
imp 680 76
all 681
imp 682 76
+ 659 99
= 17 684
imp 685 76
all 686
imp 687 76
imp 688 76
imp 683 689
imp 690 76
imp 691 76
imp 650 692
imp 693 76
imp 694 76
imp 332 695
imp 696 76
imp 697 76
all 698
imp 699 76
imp 700 76
all 701
imp 702 76
= 17 1
imp 703 704
imp 679 705
v n9
s 707
= 147 708
imp 709 76
all 710
imp 711 76
imp 712 392
all 713
all 714
s 582
* 716 5
s 717
= 199 718
imp 719 76
all 720
imp 721 76
* 1 718
+ 723 114
= 17 724
imp 725 76
all 726
imp 727 76
imp 728 76
imp 722 729
imp 730 76
imp 731 76
imp 715 732
imp 733 76
imp 734 76
imp 332 735
imp 736 76
imp 737 76
all 738
imp 739 76
imp 740 76
all 741
imp 742 76
= 396 718
imp 744 76
all 745
imp 746 76
+ 723 99
= 17 748
imp 749 76
all 750
imp 751 76
imp 752 76
imp 747 753
imp 754 76
imp 755 76
imp 715 756
imp 757 76
imp 758 76
imp 332 759
imp 760 76
imp 761 76
all 762
imp 763 76
imp 764 76
all 765
imp 766 76
imp 767 91
imp 743 768
all 769
hyp
spec 580 146 771
spec 770 5 772
spec 706 1 773
mp 641 774 771
= 147 200
imp 776 76
all 777
imp 778 76
imp 779 392
all 780
all 781
* 221 5
s 783
= 199 784
imp 785 76
all 786
imp 787 76
* 1 784
+ 789 114
= 17 790
imp 791 76
all 792
imp 793 76
imp 794 76
imp 788 795
imp 796 76
imp 797 76
imp 782 798
imp 799 76
imp 800 76
imp 332 801
imp 802 76
imp 803 76
all 804
imp 805 76
imp 806 76
all 807
imp 808 76
+ 17 316
+ 99 316
= 811 1
+ 316 17
= 1 221
= 221 1
+ 1 99
= 100 816
spec 15 17 771
spec 817 316 818
= 1 811
+ 17 0
s 821
+ 99 0
s 823
= 824 163
add0 17
law 826
refl 822
law 828
subst 825 821 17 827 829
addS 17 0
law 831
subst 812 822 146 830 832
refl 810
law 834
subst 820 810 146 833 835
subst 815 810 813 819 836
refl 146
law 838
subst 814 146 813 837 839
subst 812 813 146 840 819
subst 809 810 146 841 771
mp 617 775 842
intro 843
intro 844
gen 845
gen 846
gen 847
intro 848
imp 617 91
imp 641 850
all 851
all 852
imp 580 853
all 854
= 199 319
imp 856 76
all 857
imp 858 76
+ 324 114
= 17 860
imp 861 76
all 862
imp 863 76
imp 864 76
imp 859 865
imp 866 76
imp 867 76
imp 395 868
imp 869 76
imp 870 76
imp 332 871
imp 872 76
imp 873 76
all 874
imp 875 76
imp 876 76
all 877
imp 878 76
imp 420 91
imp 879 880
all 881
all 882
ind 580
= 1 5
spec 421 1 771
mp 420 886 771
refl 1
law 888
subst 885 1 0 887 889
spec 421 5 771
mp 879 891 771
subst 704 0 1 890 892
intro 893
intro 894
gen 895
gen 896
mp 883 884 897
= 147 642
imp 899 76
all 900
imp 901 76
imp 902 392
all 903
all 904
* 452 5
s 906
= 396 907
imp 908 76
all 909
imp 910 76
* 1 907
+ 912 99
= 17 913
imp 914 76
all 915
imp 916 76
imp 917 76
imp 911 918
imp 919 76
imp 920 76
imp 905 921
imp 922 76
imp 923 76
imp 332 924
imp 925 76
imp 926 76
all 927
imp 928 76
imp 929 76
all 930
imp 931 76
= 338 114
imp 933 76
all 934
imp 935 76
= 52 200
imp 937 76
all 938
imp 939 76
= 1 114
imp 348 941
imp 940 942
all 943
imp 944 76
imp 936 945
imp 946 76
= 17 163
imp 947 948
imp 947 76
imp 950 704
imp 951 76
imp 949 952
imp 953 76
imp 954 76
imp 932 955
imp 956 76
imp 957 76
all 958
= 147 707
imp 960 76
all 961
imp 962 76
imp 963 392
all 964
all 965
* 582 5
s 967
= 396 968
imp 969 76
all 970
imp 971 76
* 1 968
+ 973 99
= 17 974
imp 975 76
all 976
imp 977 76
imp 978 76
imp 972 979
imp 980 76
imp 981 76
imp 966 982
imp 983 76
imp 984 76
imp 332 985
imp 986 76
imp 987 76
all 988
imp 989 76
imp 990 76
all 991
imp 992 76
= 338 200
imp 994 76
all 995
imp 996 76
= 52 451
imp 998 76
all 999
imp 1000 76
= 1 200
imp 348 1002
imp 1001 1003
all 1004
imp 1005 76
imp 997 1006
imp 1007 76
imp 1008 164
imp 1008 76
imp 1010 91
imp 1011 76
imp 1009 1012
imp 1013 76
imp 1014 76
imp 993 1015
imp 1016 76
imp 1017 76
all 1018
imp 1019 76
imp 703 1020
spec 551 17 771
spec 1021 5 1022
mp 641 1023 771
imp 1008 948
imp 1010 704
imp 1026 76
imp 1025 1027
imp 1028 76
imp 1029 76
imp 993 1030
imp 1031 76
imp 1032 76
all 1033
= 199 654
imp 1035 76
all 1036
imp 1037 76
+ 659 114
= 17 1039
imp 1040 76
all 1041
imp 1042 76
imp 1043 76
imp 1038 1044
imp 1045 76
imp 1046 76
imp 650 1047
imp 1048 76
imp 1049 76
imp 332 1050
imp 1051 76
imp 1052 76
all 1053
imp 1054 76
imp 1055 76
all 1056
imp 1057 76
v n10
= 147 1059
imp 1060 76
all 1061
imp 1062 76
imp 1063 392
all 1064
all 1065
* 643 5
s 1067
= 396 1068
imp 1069 76
all 1070
imp 1071 76
* 1 1068
+ 1073 99
= 17 1074
imp 1075 76
all 1076
imp 1077 76
imp 1078 76
imp 1072 1079
imp 1080 76
imp 1081 76
imp 1066 1082
imp 1083 76
imp 1084 76
imp 332 1085
imp 1086 76
imp 1087 76
all 1088
imp 1089 76
imp 1090 76
all 1091
imp 1092 76
= 338 451
imp 1094 76
all 1095
imp 1096 76
= 52 488
imp 1098 76
all 1099
imp 1100 76
= 1 451
imp 348 1102
imp 1101 1103
all 1104
imp 1105 76
imp 1097 1106
imp 1107 76
imp 1108 164
imp 1108 76
imp 1110 91
imp 1111 76
imp 1109 1112
imp 1113 76
imp 1114 76
imp 1093 1115
imp 1116 76
imp 1117 76
all 1118
imp 1119 76
imp 767 1120
spec 551 99 771
spec 1121 5 1122
mp 1058 1123 771
= 99 17
= 114 1
mp 1026 771 771
intro 1127
intro 1128
mp 1028 771 1129
intro 1130
dne 1131
mp 1010 1132 771
refl 17
law 1134
subst 531 17 1 1133 1135
= 199 968
imp 1137 76
all 1138
imp 1139 76
+ 973 114
= 17 1141
imp 1142 76
all 1143
imp 1144 76
imp 1145 76
imp 1140 1146
imp 1147 76
imp 1148 76
imp 966 1149
imp 1150 76
imp 1151 76
imp 332 1152
imp 1153 76
imp 1154 76
all 1155
imp 1156 76
imp 1157 76
all 1158
imp 1159 76
= 651 1068
imp 1161 76
all 1162
imp 1163 76
+ 1073 200
= 17 1165
imp 1166 76
all 1167
imp 1168 76
imp 1169 76
imp 1164 1170
imp 1171 76
imp 1172 76
imp 1066 1173
imp 1174 76
imp 1175 76
imp 332 1176
imp 1177 76
imp 1178 76
all 1179
imp 1180 76
imp 1181 76
all 1182
imp 1183 76
imp 1093 704
imp 1184 1185
v n11
= 147 1187
imp 1188 76
all 1189
imp 1190 76
imp 1191 392
all 1192
all 1193
* 708 5
s 1195
= 199 1196
imp 1197 76
all 1198
imp 1199 76
* 1 1196
+ 1201 114
= 17 1202
imp 1203 76
all 1204
imp 1205 76
imp 1206 76
imp 1200 1207
imp 1208 76
imp 1209 76
imp 1194 1210
imp 1211 76
imp 1212 76
imp 332 1213
imp 1214 76
imp 1215 76
all 1216
imp 1217 76
imp 1218 76
all 1219
imp 1220 76
= 396 1196
imp 1222 76
all 1223
imp 1224 76
+ 1201 99
= 17 1226
imp 1227 76
all 1228
imp 1229 76
imp 1230 76
imp 1225 1231
imp 1232 76
imp 1233 76
imp 1194 1234
imp 1235 76
imp 1236 76
imp 332 1237
imp 1238 76
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
all 1243
imp 1244 76
imp 1245 91
imp 1221 1246
all 1247
spec 1248 5 771
spec 1186 1 1249
mp 1160 1250 771
mp 993 1251 771
subst 704 1 17 1136 1252
= 99 6
imp 1008 1254
= 99 5
imp 1010 1256
imp 1257 76
imp 1255 1258
mp 1257 771 771
intro 1260
intro 1261
mp 1259 771 1262
intro 1263
dne 1264
mp 1010 1265 771
subst 1126 5 17 1253 1266
mp 1125 771 1267
intro 1268
= 146 1
mp 1025 771 771
intro 1271
intro 1272
mp 1028 771 1273
intro 1274
dne 1275
mp 1008 1276 771
subst 531 17 163 1277 1135
= 146 163
refl 6
law 1280
subst 1279 5 1 1252 1281
subst 1270 163 17 1278 1282
mp 1255 771 771
intro 1284
intro 1285
mp 1259 771 1286
intro 1287
dne 1288
mp 1008 1289 771
subst 1126 6 17 1283 1290
mp 1125 771 1291
intro 1292
mp 1010 1269 1293
intro 1294
dne 1295
intro 1296
mp 1029 771 771
intro 1298
intro 1299
mp 1031 771 1300
intro 1301
dne 1302
mp 1029 1297 1303
intro 1304
mp 993 771 771
intro 1306
intro 1307
mp 1031 771 1308
intro 1309
dne 1310
mp 993 1305 1311
intro 1312
mp 1032 1313 771
mp 1125 771 1314
intro 1315
gen 1316
mp 1034 1124 1317
intro 1318
dne 1319
intro 1320
mp 954 771 771
intro 1322
intro 1323
mp 956 771 1324
intro 1325
dne 1326
mp 954 1321 1327
intro 1328
mp 932 771 771
intro 1330
intro 1331
mp 956 771 1332
intro 1333
dne 1334
mp 932 1329 1335
intro 1336
mp 957 1337 771
mp 37 771 1338
intro 1339
gen 1340
mp 959 1024 1341
intro 1342
dne 1343
intro 1344
intro 1345
gen 1346
gen 1347
intro 1348
gen 1349
mp 855 898 1350
mp 581 849 1351
intro 1352
imp 959 76
= 99 163
imp 1008 1355
= 99 1
imp 1010 1357
imp 1358 76
imp 1356 1359
imp 1360 76
imp 1361 76
imp 993 1362
imp 1363 76
imp 1364 76
all 1365
imp 1366 76
* 201 17
s 1368
= 7 1369
imp 1370 76
all 1371
imp 1372 76
* 1 1369
+ 1374 5
= 99 1375
imp 1376 76
all 1377
imp 1378 76
imp 1379 76
imp 1373 1380
imp 1381 76
imp 1382 76
all 1383
= 200 260
imp 1385 76
all 1386
imp 1387 76
imp 1388 76
imp 258 1389
imp 1390 76
imp 1391 76
all 1392
imp 1393 76
all 1394
spec 449 5 771
spec 1395 1 1396
spec 447 99 1397
= 114 163
imp 1108 1399
imp 1110 1126
imp 1401 76
imp 1400 1402
imp 1403 76
imp 1404 76
imp 1093 1405
imp 1406 76
imp 1407 76
all 1408
imp 1409 76
spec 1408 1 771
= 114 325
imp 1412 76
all 1413
imp 1414 76
imp 1415 76
imp 323 1416
imp 1417 76
= 451 260
imp 1419 76
all 1420
imp 1421 76
imp 1422 76
imp 258 1423
imp 1424 76
= 451 366
imp 1426 76
all 1427
imp 1428 76
imp 1429 76
imp 364 1430
imp 1431 76
imp 355 1432
= 451 380
imp 1434 76
all 1435
imp 1436 76
imp 1437 76
imp 379 1438
imp 1439 76
imp 375 1440
imp 1441 76
imp 1433 1442
imp 1443 76
imp 1425 1444
imp 902 1445
all 1446
all 1447
= 147 907
imp 1449 76
all 1450
imp 1451 76
+ 912 17
= 114 1453
imp 1454 76
all 1455
imp 1456 76
imp 1457 76
imp 1452 1458
imp 1459 76
imp 1460 76
imp 1448 1461
imp 1462 76
imp 1463 76
imp 1418 1464
imp 1465 76
imp 1466 76
all 1467
imp 1468 76
spec 991 17 771
* 316 17
s 1471
= 317 1472
imp 1473 76
all 1474
imp 1475 76
* 1 1472
+ 1477 0
= 99 1478
imp 1479 76
all 1480
imp 1481 76
imp 1482 76
imp 1476 1483
imp 1484 76
* 146 114
s 1486
= 7 1487
imp 1488 76
all 1489
imp 1490 76
* 1 1487
+ 1492 5
= 200 1493
imp 1494 76
all 1495
imp 1496 76
imp 1497 76
imp 1491 1498
imp 1499 76
* 358 114
s 1501
= 357 1502
imp 1503 76
all 1504
imp 1505 76
* 1 1502
+ 1507 6
= 200 1508
imp 1509 76
all 1510
imp 1511 76
imp 1512 76
imp 1506 1513
imp 1514 76
imp 355 1515
= 7 1502
imp 1517 76
all 1518
imp 1519 76
+ 1507 5
= 200 1521
imp 1522 76
all 1523
imp 1524 76
imp 1525 76
imp 1520 1526
imp 1527 76
imp 375 1528
imp 1529 76
imp 1516 1530
imp 1531 76
imp 1500 1532
imp 492 1533
all 1534
all 1535
imp 1536 1383
imp 1537 76
imp 1538 76
imp 1485 1539
imp 1540 76
spec 1467 5 771
mp 1485 771 771
= 396 643
imp 1544 76
all 1545
imp 1546 76
* 221 200
s 1548
= 7 1549
imp 1550 76
all 1551
imp 1552 76
* 1 1549
+ 1554 5
= 451 1555
imp 1556 76
all 1557
imp 1558 76
imp 1559 76
imp 1553 1560
imp 1561 76
s 221
* 1563 200
s 1564
= 357 1565
imp 1566 76
all 1567
imp 1568 76
* 1 1565
+ 1570 6
= 451 1571
imp 1572 76
all 1573
imp 1574 76
imp 1575 76
imp 1569 1576
imp 1577 76
imp 537 1578
= 7 1565
imp 1580 76
all 1581
imp 1582 76
+ 1570 5
= 451 1584
imp 1585 76
all 1586
imp 1587 76
imp 1588 76
imp 1583 1589
imp 1590 76
imp 539 1591
imp 1592 76
imp 1579 1593
imp 1594 76
imp 1562 1595
imp 1547 1596
* 146 451
s 1598
= 7 1599
imp 1600 76
all 1601
imp 1602 76
* 1 1599
+ 1604 5
= 488 1605
imp 1606 76
all 1607
imp 1608 76
imp 1609 76
imp 1603 1610
imp 1611 76
* 358 451
s 1613
= 357 1614
imp 1615 76
all 1616
imp 1617 76
* 1 1614
+ 1619 6
= 488 1620
imp 1621 76
all 1622
imp 1623 76
imp 1624 76
imp 1618 1625
imp 1626 76
imp 355 1627
= 7 1614
imp 1629 76
all 1630
imp 1631 76
+ 1619 5
= 488 1633
imp 1634 76
all 1635
imp 1636 76
imp 1637 76
imp 1632 1638
imp 1639 76
imp 375 1640
imp 1641 76
imp 1628 1642
imp 1643 76
imp 1612 1644
imp 712 1645
all 1646
spec 1647 5 771
spec 1597 1 1648
+ 488 1
= 1650 582
imp 1651 76
all 1652
imp 1653 76
= 396 642
imp 1655 76
all 1656
imp 1657 76
+ 642 1
= 1659 5
imp 1660 76
all 1661
imp 1662 76
= 396 5
imp 1664 76
all 1665
imp 1666 76
imp 1663 1667
imp 1658 1668
= 199 17
imp 1670 76
all 1671
imp 1672 76
= 199 5
imp 1674 76
all 1675
imp 1676 76
imp 95 1677
imp 1673 1678
all 1679
spec 112 6 771
spec 1680 451 1681
spec 1669 452 1682
mp 492 1683 771
spec 89 451 771
mp 1654 1684 1685
mp 586 1649 1686
mp 1500 1687 771
intro 1688
intro 1689
gen 1690
gen 1691
mp 1536 771 1692
mp 1382 1693 771
intro 1694
mp 1538 1543 1695
intro 1696
mp 1541 1542 1697
intro 1698
mp 1469 1470 1699
intro 1700
mp 993 771 1701
* 590 17
s 1703
= 357 1704
imp 1705 76
all 1706
imp 1707 76
* 1 1704
+ 1709 6
= 99 1710
imp 1711 76
all 1712
imp 1713 76
imp 1714 76
imp 1708 1715
imp 1716 76
= 199 1704
imp 1718 76
all 1719
imp 1720 76
+ 1709 114
= 99 1722
imp 1723 76
all 1724
imp 1725 76
imp 1726 76
imp 1721 1727
imp 1728 76
* 652 99
s 1730
= 651 1731
imp 1732 76
all 1733
imp 1734 76
* 1 1731
+ 1736 200
= 114 1737
imp 1738 76
all 1739
imp 1740 76
imp 1741 76
imp 1735 1742
imp 1743 76
= 7 1731
imp 1745 76
all 1746
imp 1747 76
+ 1736 5
= 114 1749
imp 1750 76
all 1751
imp 1752 76
imp 1753 76
imp 1748 1754
imp 1755 76
imp 1756 1126
imp 1744 1757
* 716 114
s 1759
= 147 1760
imp 1761 76
all 1762
imp 1763 76
* 1 1760
+ 1765 17
= 200 1766
imp 1767 76
all 1768
imp 1769 76
imp 1770 76
imp 1764 1771
imp 1772 76
= 7 1760
imp 1774 76
all 1775
imp 1776 76
+ 1765 5
= 200 1778
imp 1779 76
all 1780
imp 1781 76
imp 1782 76
imp 1777 1783
imp 1784 76
imp 1785 91
imp 1773 1786
all 1787
= 147 1549
imp 1789 76
all 1790
imp 1791 76
+ 1554 17
= 451 1793
imp 1794 76
all 1795
imp 1796 76
imp 1797 76
imp 1792 1798
imp 1799 76
imp 1562 91
imp 1800 1801
all 1802
all 1803
= 488 289
imp 1805 76
all 1806
imp 1807 76
imp 1808 76
imp 287 1809
imp 1810 76
= 488 301
imp 1812 76
all 1813
imp 1814 76
imp 1815 76
imp 300 1816
imp 1817 76
imp 1818 91
imp 1811 1819
all 1820
all 1821
all 1822
spec 314 17 771
spec 1823 5 1824
spec 1804 198 1825
spec 1788 99 1826
spec 1758 163 1827
mp 1729 1828 771
imp 1008 1717
= 7 1704
imp 1831 76
all 1832
imp 1833 76
+ 1709 5
= 99 1835
imp 1836 76
all 1837
imp 1838 76
imp 1839 76
imp 1834 1840
imp 1841 76
imp 1010 1842
imp 1843 76
imp 1830 1844
= 651 201
imp 1846 76
all 1847
imp 1848 76
+ 452 1
= 1850 452
imp 1851 76
all 1852
imp 1853 76
* 452 99
s 1855
= 7 1856
imp 1857 76
all 1858
imp 1859 76
* 1 1856
+ 1861 5
= 114 1862
imp 1863 76
all 1864
imp 1865 76
imp 1866 76
imp 1860 1867
imp 1868 76
= 357 1731
imp 1870 76
all 1871
imp 1872 76
+ 1736 6
= 114 1874
imp 1875 76
all 1876
imp 1877 76
imp 1878 76
imp 1873 1879
imp 1880 76
imp 1108 1881
imp 1110 1756
imp 1883 76
imp 1882 1884
imp 1885 76
imp 1869 1886
imp 1854 1887
imp 586 1533
all 1889
spec 1890 114 771
spec 1888 1 1891
spec 79 198 771
mp 1849 1892 1893
mp 1382 1894 771
mp 1830 771 771
intro 1896
intro 1897
mp 1845 1895 1898
intro 1899
dne 1900
mp 1008 1901 771
mp 1717 1829 1902
intro 1903
mp 1356 771 1904
spec 1758 1 1827
mp 1729 1906 771
mp 1843 771 771
intro 1908
intro 1909
mp 1845 1895 1910
intro 1911
dne 1912
mp 1010 1913 771
mp 1842 1907 1914
intro 1915
mp 1358 1905 1916
intro 1917
mp 1361 1702 1918
intro 1919
mp 1364 1411 1920
intro 1921
mp 1410 771 1922
intro 1923
gen 1924
mp 1384 1398 1925
intro 1926
dne 1927
intro 1928
mp 475 771 771
intro 1930
intro 1931
mp 477 771 1932
intro 1933
dne 1934
mp 475 1929 1935
intro 1936
mp 459 771 771
intro 1938
intro 1939
mp 477 771 1940
intro 1941
dne 1942
mp 459 1937 1943
intro 1944
mp 478 771 771
intro 1946
intro 1947
mp 480 771 1948
intro 1949
dne 1950
mp 478 1945 1951
intro 1952
mp 332 771 771
intro 1954
intro 1955
mp 480 771 1956
intro 1957
dne 1958
mp 332 1953 1959
intro 1960
mp 481 1961 771
mp 1367 771 1962
intro 1963
gen 1964
mp 483 771 1965
intro 1966
dne 1967
mp 1354 771 1968
intro 1969
gen 1970
mp 486 771 1971
intro 1972
dne 1973
intro 1974
gen 1975
gen 1976
mp 552 1353 1977
intro 1978
imp 276 76
all 1980
* 283 1
+ 1982 5
= 1983 17
imp 1984 76
all 1985
imp 1986 76
imp 1987 76
imp 300 1988
imp 1989 76
imp 1990 76
all 1991
imp 1992 76
* 163 5
spec 438 1994 771
spec 1993 17 1995
imp 308 76
all 1997
imp 1998 76
spec 1997 1 771
= 1983 200
imp 2001 76
all 2002
imp 2003 76
imp 2004 76
imp 300 2005
imp 2006 76
imp 2007 308
* 146 200
s 2009
= 7 2010
imp 2011 76
all 2012
imp 2013 76
* 2010 1
+ 2015 5
= 2016 451
imp 2017 76
all 2018
imp 2019 76
imp 2020 76
imp 2014 2021
imp 2022 76
* 1 2010
+ 2024 5
= 451 2025
imp 2026 76
all 2027
imp 2028 76
imp 2029 76
imp 2014 2030
imp 2031 76
imp 2023 2032
all 2033
= 269 488
imp 2035 76
all 2036
imp 2037 76
imp 2038 76
imp 258 2039
imp 2040 76
= 488 260
imp 2042 76
all 2043
imp 2044 76
imp 2045 76
imp 258 2046
imp 2047 76
imp 2041 2048
all 2049
all 2050
spec 443 99 771
spec 2051 17 2052
spec 2034 5 2053
spec 2008 1 2054
mp 276 2055 771
mp 267 2000 2056
intro 2057
mp 1999 771 2058
intro 2059
gen 2060
mp 1981 1996 2061
intro 2062
dne 2063
gen 2064
gen 2065
gen 2066
mp 450 1979 2067
intro 2068
mp 258 771 771
intro 2070
intro 2071
mp 275 771 2072
intro 2073
dne 2074
mp 258 771 2075
mp 273 771 771
intro 2077
intro 2078
mp 275 771 2079
intro 2080
dne 2081
spec 291 1 771
= 200 1
* 283 5
+ 2085 17
= 2086 42
= 1982 288
spec 59 254 771
spec 2088 1 2089
refl 269
law 2091
subst 2087 268 259 2090 2092
= 1 2086
subst 2094 269 114 771 2092
subst 2084 269 260 2093 2095
mp 261 2083 2096
intro 2097
mp 293 771 2098
intro 2099
gen 2100
mp 272 2082 2101
intro 2102
dne 2103
mp 264 2076 2104
intro 2105
intro 2106
gen 2107
gen 2108
gen 2109
gen 2110
mp 444 2069 2111
intro 2112
= 239 146
imp 2114 76
all 2115
imp 2116 76
imp 2117 76
imp 238 2118
imp 2119 76
imp 2120 76
all 2121
imp 2122 76
imp 437 2123
all 2124
= 7 146
imp 2126 76
all 2127
imp 2128 76
* 146 1
+ 2130 5
= 2131 0
imp 2132 76
all 2133
imp 2134 76
imp 2135 76
imp 2129 2136
imp 2137 76
imp 2138 76
all 2139
imp 2140 76
ind 437
+ 51 0
= 2143 0
imp 2144 76
all 2145
imp 2146 76
imp 2147 76
imp 426 2148
imp 2149 76
spec 2139 0 771
spec 426 1 771
mp 426 771 2152
* 163 0
+ 2154 0
= 2155 0
spec 2145 0 771
* 6 0
+ 2158 0
= 2159 1
mul0 163
law 2161
add0 2154
law 2163
subst 2160 2154 0 2162 2164
mp 2156 2157 2165
intro 2166
mp 2147 2153 2167
intro 2168
mp 2150 2151 2169
intro 2170
mp 2141 2142 2171
= 7 198
imp 2173 76
all 2174
imp 2175 76
+ 209 5
= 2177 221
imp 2178 76
all 2179
imp 2180 76
imp 2181 76
imp 2176 2182
imp 2183 76
imp 2184 76
all 2185
imp 2186 76
mp 431 771 771
intro 2188
intro 2189
mp 433 771 2190
intro 2191
dne 2192
= 7 201
imp 2194 76
all 2195
imp 2196 76
* 201 1
+ 2198 5
= 2199 198
imp 2200 76
all 2201
imp 2202 76
imp 2203 76
imp 2197 2204
imp 2205 76
imp 2206 76
all 2207
imp 2208 76
= 6 221
imp 2210 76
+ 358 1
= 2212 198
imp 2213 76
all 2214
imp 2215 76
+ 209 146
= 2217 221
imp 2218 76
all 2219
imp 2220 76
imp 2221 76
imp 2216 2222
imp 2223 76
spec 2207 6 771
= 147 198
imp 2226 76
all 2227
imp 2228 76
imp 1270 76
+ 1563 1
= 2231 5
imp 2232 76
all 2233
imp 2234 76
imp 2230 2235
imp 1667 2236
spec 185 6 771
spec 2237 221 2238
mp 2229 2239 771
mp 2211 2240 771
mp 2216 771 2241
+ 226 6
= 2243 146
spec 2219 1 771
+ 206 146
= 2246 1
s 239
+ 206 17
s 2249
= 2250 163
refl 2248
law 2252
subst 2251 239 17 771 2253
addS 226 5
law 2255
subst 2247 2248 146 2254 2256
mp 2244 2245 2257
intro 2258
mp 2221 2242 2259
intro 2260
mp 2224 2225 2261
intro 2262
mp 2209 771 2263
intro 2264
= 317 198
imp 2266 76
all 2267
imp 2268 76
+ 209 0
= 2270 221
imp 2271 76
all 2272
imp 2273 76
imp 2274 76
imp 2269 2275
imp 2276 76
spec 2207 0 771
spec 426 99 771
mp 2269 771 2279
* 221 163
+ 2281 0
= 2282 146
spec 2272 163 771
* 198 6
+ 2285 0
= 2286 1
+ 226 221
+ 206 198
= 2289 1
+ 57 1
+ 57 146
= 2291 2292
= 1 198
= 1 146
subst 2295 6 221 771 1281
refl 221
law 2297
subst 2294 221 6 2296 2298
+ 51 6
refl 2300
law 2301
subst 2293 6 221 2299 2302
subst 2290 2243 146 2257 2303
mulS 221 1
law 2305
add0 2281
law 2307
subst 2287 2281 2288 2306 2308
subst 2287 2288 146 2304 2309
mp 2283 2284 2310
intro 2311
mp 2274 2280 2312
intro 2313
mp 2277 2278 2314
intro 2315
mp 2209 771 2316
intro 2317
mp 2211 2265 2318
intro 2319
dne 2320
mp 2209 771 2321
intro 2322
gen 2323
mp 430 2193 2324
intro 2325
dne 2326
intro 2327
mp 238 771 771
intro 2329
intro 2330
mp 433 771 2331
intro 2332
dne 2333
mp 238 2328 2334
mp 2187 771 2335
intro 2336
gen 2337
mp 436 771 2338
intro 2339
dne 2340
intro 2341
gen 2342
mp 2125 2172 2343
gen 2344
mp 439 2113 2345
intro 2346
imp 84 426
spec 153 0 771
spec 2348 1 2349
spec 84 1 771
mp 84 2350 2351
gen 2352
mp 427 2347 2353
intro 2354
= 5 0
= 17 0
= 199 1472
imp 2358 76
all 2359
imp 2360 76
+ 1477 114
= 99 2362
imp 2363 76
all 2364
imp 2365 76
imp 2366 76
imp 2361 2367
imp 2368 76
= 7 1472
imp 2370 76
all 2371
imp 2372 76
+ 1477 5
= 99 2374
imp 2375 76
all 2376
imp 2377 76
imp 2378 76
imp 2373 2379
imp 2380 76
imp 2381 1357
imp 2369 2382
* 316 99
s 2384
= 147 2385
imp 2386 76
all 2387
imp 2388 76
* 1 2385
+ 2390 17
= 114 2391
imp 2392 76
all 2393
imp 2394 76
imp 2395 76
imp 2389 2396
imp 2397 76
= 7 2385
imp 2399 76
all 2400
imp 2401 76
+ 2390 5
= 114 2403
imp 2404 76
all 2405
imp 2406 76
imp 2407 76
imp 2402 2408
imp 2409 76
imp 2410 91
imp 2398 2411
all 2412
= 451 289
imp 2414 76
all 2415
imp 2416 76
imp 2417 76
imp 287 2418
imp 2419 76
= 451 301
imp 2421 76
all 2422
imp 2423 76
imp 2424 76
imp 300 2425
imp 2426 76
imp 2427 91
imp 2420 2428
all 2429
all 2430
all 2431
spec 314 5 771
spec 2432 1 2433
spec 312 0 2434
spec 2413 17 2435
spec 2383 0 2436
mp 408 2437 771
mp 332 2438 771
intro 2439
mp 408 771 771
intro 2441
intro 2442
mp 410 771 2443
intro 2444
dne 2445
mp 408 2440 2446
intro 2447
mp 395 771 771
intro 2449
intro 2450
mp 410 771 2451
intro 2452
dne 2453
mp 395 2448 2454
intro 2455
mp 411 771 771
intro 2457
intro 2458
mp 413 771 2459
intro 2460
dne 2461
mp 411 2456 2462
intro 2463
mp 413 771 1956
intro 2465
dne 2466
mp 332 2464 2467
intro 2468
mp 414 2469 771
mp 2357 771 2470
intro 2471
gen 2472
mp 416 771 2473
intro 2474
dne 2475
mp 2356 771 2476
intro 2477
gen 2478
mp 419 771 2479
intro 2480
dne 2481
intro 2482
gen 2483
mp 422 2355 2484
intro 2485
+ 1982 17
= 2487 200
imp 2488 76
all 2489
imp 2490 76
imp 2491 76
imp 287 2492
imp 2493 76
* 198 200
s 2495
= 396 2496
imp 2497 76
all 2498
imp 2499 76
* 2496 1
+ 2501 99
= 2502 451
imp 2503 76
all 2504
imp 2505 76
imp 2506 76
imp 2500 2507
imp 2508 76
= 7 2496
imp 2510 76
all 2511
imp 2512 76
+ 2501 5
= 2514 451
imp 2515 76
all 2516
imp 2517 76
imp 2518 76
imp 2513 2519
imp 2520 76
imp 2521 704
imp 2509 2522
* 201 451
s 2524
= 147 2525
imp 2526 76
all 2527
imp 2528 76
* 2525 1
+ 2530 17
= 2531 488
imp 2532 76
all 2533
imp 2534 76
imp 2535 76
imp 2529 2536
imp 2537 76
= 7 2525
imp 2539 76
all 2540
imp 2541 76
+ 2530 5
= 2543 488
imp 2544 76
all 2545
imp 2546 76
imp 2547 76
imp 2542 2548
imp 2549 76
imp 2550 91
imp 2538 2551
all 2552
= 227 642
imp 2554 76
all 2555
imp 2556 76
imp 2557 76
imp 225 2558
imp 2559 76
= 239 642
imp 2561 76
all 2562
imp 2563 76
imp 2564 76
imp 238 2565
imp 2566 76
imp 2567 91
imp 2560 2568
all 2569
all 2570
spec 251 114 771
spec 2571 253 2572
spec 2553 5 2573
spec 2523 1 2574
* 1 2496
+ 2576 5
= 451 2577
imp 2578 76
all 2579
imp 2580 76
imp 2581 76
imp 2513 2582
imp 2583 76
imp 2584 2521
* 1599 1
+ 2586 5
= 2587 488
imp 2588 76
all 2589
imp 2590 76
imp 2591 76
imp 1603 2592
imp 2593 76
imp 1612 2594
all 2595
= 642 260
imp 2597 76
all 2598
imp 2599 76
imp 2600 76
imp 258 2601
imp 2602 76
= 269 642
imp 2604 76
all 2605
imp 2606 76
imp 2607 76
imp 258 2608
imp 2609 76
imp 2603 2610
all 2611
all 2612
spec 280 114 771
spec 2613 99 2614
spec 2596 17 2615
spec 2585 5 2616
mp 296 2617 771
mp 2494 2575 2618
spec 2585 1 2616
mp 308 2620 771
mp 2007 2619 2621
intro 2622
intro 2623
gen 2624
gen 2625
gen 2626
gen 2627
gen 2628
mp 315 2486 2629
intro 2630
mp 266 771 2072
intro 2632
dne 2633
mp 258 771 2634
mp 264 771 771
intro 2636
intro 2637
mp 266 771 2638
intro 2639
dne 2640
spec 2489 1 771
= 2086 1
refl 114
law 2644
subst 1002 114 260 771 2645
subst 2643 260 114 2646 2093
mp 270 2642 2647
intro 2648
mp 2491 771 2649
intro 2650
gen 2651
mp 263 2641 2652
intro 2653
dne 2654
mp 273 2635 2655
intro 2656
intro 2657
gen 2658
gen 2659
gen 2660
gen 2661
mp 281 2631 2662
intro 2663
imp 211 76
all 2665
= 207 2249
+ 1 114
= 2668 816
= 114 99
imp 2669 2670
+ 1 200
= 2672 13
= 200 5
imp 2673 2674
all 2675
spec 46 99 771
spec 2676 17 2677
spec 2671 206 2678
+ 1368 114
= 2680 1
= 451 1
+ 2198 99
+ 1368 99
= 2683 2684
= 8 99
imp 2686 76
all 2687
imp 2688 76
imp 2689 704
imp 108 2690
spec 189 5 771
spec 2691 1 2692
= 396 201
imp 2694 76
all 2695
imp 2696 76
= 199 452
imp 2698 76
all 2699
imp 2700 76
+ 496 99
= 2702 451
+ 2198 114
= 2704 451
imp 2705 174
imp 2703 2706
imp 2701 2707
= 651 582
imp 2709 76
all 2710
imp 2711 76
+ 906 114
= 2713 488
* 452 1
+ 2715 200
= 2716 488
imp 2717 174
imp 2714 2718
imp 2712 2719
all 2720
= 1850 643
imp 2722 76
all 2723
imp 2724 76
+ 967 200
= 2726 642
* 582 1
+ 2728 17
= 2729 642
imp 2730 174
imp 2727 2731
imp 2725 2732
all 2733
all 2734
= 199 708
imp 2736 76
all 2737
imp 2738 76
+ 1067 99
= 2740 707
* 643 1
+ 2742 17
= 2743 707
imp 2744 174
imp 2741 2745
imp 2739 2746
all 2747
all 2748
all 2749
= 207 1059
= 210 1059
imp 2752 174
imp 2751 2753
imp 205 2754
all 2755
all 2756
all 2757
all 2758
spec 219 200 771
spec 2759 114 2760
spec 2750 17 2761
spec 2735 99 2762
spec 2721 1 2763
spec 2708 5 2764
mp 2697 2765 771
mp 211 2766 771
mp 208 2767 771
mp 95 2693 2768
= 651 452
imp 2770 76
all 2771
imp 2772 76
= 2680 451
= 2683 451
imp 2775 2689
imp 2774 2776
imp 2773 2777
= 1850 582
imp 2779 76
all 2780
imp 2781 76
+ 906 200
= 2783 488
+ 2715 114
= 2785 488
imp 2786 174
imp 2784 2787
imp 2782 2788
all 2789
+ 582 1
= 2791 643
imp 2792 76
all 2793
imp 2794 76
+ 967 451
= 2796 642
imp 2797 2731
imp 2795 2798
all 2799
all 2800
spec 2750 99 2761
spec 2801 17 2802
spec 2790 5 2803
spec 2778 1 2804
mp 205 2805 771
mp 208 2806 771
mp 211 2807 771
mp 174 2769 2808
refl 5
law 2810
subst 349 5 1 2809 2811
subst 885 1 5 2812 889
refl 2249
law 2814
subst 2685 5 1 2813 2815
= 1 2702
refl 210
law 2818
subst 2817 210 200 771 2819
subst 2682 210 2249 2816 2820
subst 2681 200 2249 2821 771
mp 2667 2679 2822
mp 1125 771 2823
intro 2824
gen 2825
mp 2666 771 2826
intro 2827
dne 2828
mp 37 771 2829
intro 2830
gen 2831
mp 230 771 2832
intro 2833
dne 2834
intro 2835
mp 243 771 771
intro 2837
intro 2838
mp 245 771 2839
intro 2840
dne 2841
mp 243 2836 2842
intro 2843
mp 245 771 2331
intro 2845
dne 2846
mp 238 2844 2847
intro 2848
mp 246 2849 771
intro 2850
mp 231 771 771
intro 2852
intro 2853
mp 233 771 2854
intro 2855
dne 2856
mp 231 2851 2857
intro 2858
mp 225 771 771
intro 2860
intro 2861
mp 233 771 2862
intro 2863
dne 2864
mp 225 2859 2865
intro 2866
mp 234 2867 771
intro 2868
intro 2869
gen 2870
gen 2871
gen 2872
gen 2873
mp 252 2664 2874
intro 2875
s 2680
+ 2877 1
= 2878 2680
imp 2879 76
all 2880
imp 2881 76
spec 159 207 771
+ 2702 1
= 2884 2680
imp 2885 76
all 2886
imp 2887 76
= 2878 2702
imp 2889 76
all 2890
imp 2891 76
+ 1855 200
s 2893
+ 2894 1
* 452 17
+ 2896 114
= 2895 2897
imp 2898 76
all 2899
imp 2900 76
+ 2897 1
= 2902 5
imp 2903 76
all 2904
imp 2905 76
= 2895 5
imp 2907 76
all 2908
imp 2909 76
imp 2906 2910
imp 2901 2911
* 582 114
+ 2913 451
s 2914
+ 2915 1
= 2916 17
imp 2917 76
all 2918
imp 2919 76
= 2916 5
imp 2921 76
all 2922
imp 2923 76
imp 95 2924
imp 2920 2925
all 2926
s 207
spec 112 2928 771
spec 2927 210 2929
spec 2912 207 2930
+ 1368 201
+ 2932 1
= 2933 2702
imp 2934 76
all 2935
imp 2936 76
= 2878 2932
imp 2938 76
all 2939
imp 2940 76
+ 1855 452
= 2895 2942
imp 2943 76
all 2944
imp 2945 76
+ 2942 1
= 2947 5
imp 2948 76
all 2949
imp 2950 76
imp 2951 2910
imp 2946 2952
spec 2927 2289 2929
spec 2953 210 2954
+ 1368 198
+ 2956 1
= 2957 2932
imp 2958 76
all 2959
imp 2960 76
= 2878 2956
imp 2962 76
all 2963
imp 2964 76
+ 1855 201
= 2895 2966
imp 2967 76
all 2968
imp 2969 76
+ 2966 1
= 2971 5
imp 2972 76
all 2973
imp 2974 76
imp 2975 2910
imp 2970 2976
+ 206 221
spec 2927 2978 2929
spec 2977 2289 2979
= 2928 2978
= 2877 1
imp 2982 2910
spec 97 2928 771
spec 2983 2978 2984
= 1 2956
addS 206 99
law 2987
refl 2978
law 2989
subst 2986 2978 2928 2988 2990
mp 2981 2985 2991
mp 2965 2980 2992
+ 1368 1
= 2994 1368
imp 2995 76
all 2996
imp 2997 76
+ 1855 1
= 2999 1855
imp 3000 76
all 3001
imp 3002 76
= 651 5
imp 3004 76
all 3005
imp 3006 76
+ 1855 5
= 2971 3008
imp 3009 76
all 3010
imp 3011 76
imp 3007 3012
imp 3003 3013
+ 2913 1
= 3015 2913
imp 3016 76
all 3017
imp 3018 76
+ 2913 17
+ 3020 1
+ 2913 5
= 3021 3022
imp 3023 76
all 3024
imp 3025 76
imp 95 3026
imp 3019 3027
all 3028
* 643 200
+ 3030 1
= 3031 99
imp 3032 76
all 3033
imp 3034 76
+ 3030 17
+ 3036 1
= 3037 122
imp 3038 76
all 3039
imp 3040 76
imp 95 3041
imp 3035 3042
all 3043
all 3044
spec 131 206 771
spec 3045 206 3046
spec 3029 221 3047
spec 3014 198 3048
spec 79 206 771
mp 2998 3049 3050
mp 205 3051 771
mp 2961 2993 3052
mp 2941 2955 3053
+ 496 1
= 3055 2702
imp 3056 76
all 3057
imp 3058 76
= 2933 496
imp 3060 76
all 3061
imp 3062 76
= 2947 2896
imp 3064 76
all 3065
imp 3066 76
+ 2896 1
= 3068 5
imp 3069 76
all 3070
imp 3071 76
imp 3072 2951
imp 3067 3073
+ 2913 582
+ 3075 1
= 3076 17
imp 3077 76
all 3078
imp 3079 76
= 3076 5
imp 3081 76
all 3082
imp 3083 76
imp 95 3084
imp 3080 3085
all 3086
spec 112 2289 771
spec 3087 209 3088
spec 3074 210 3089
* 201 146
+ 3091 1
= 3092 496
imp 3093 76
all 3094
imp 3095 76
= 2933 3091
imp 3097 76
all 3098
imp 3099 76
* 452 221
= 2947 3101
imp 3102 76
all 3103
imp 3104 76
+ 3101 1
= 3106 5
imp 3107 76
all 3108
imp 3109 76
imp 3110 2951
imp 3105 3111
spec 3087 2285 3088
spec 3112 209 3113
= 2289 2285
= 2932 1
imp 3116 2951
spec 97 2289 771
spec 3117 2285 3118
= 1 3091
mulS 198 5
law 3121
refl 2285
law 3123
subst 3120 2285 2289 3122 3124
mp 3115 3119 3125
mp 3100 3114 3126
= 3106 906
imp 3128 76
all 3129
imp 3130 76
imp 1667 3131
imp 1854 3132
= 2791 582
imp 3134 76
all 3135
imp 3136 76
* 582 17
+ 3138 1
= 3139 967
imp 3140 76
all 3141
imp 3142 76
imp 95 3143
imp 3137 3144
all 3145
+ 643 1
= 3147 99
imp 3148 76
all 3149
imp 3150 76
* 643 17
+ 3152 1
= 3153 135
imp 3154 76
all 3155
imp 3156 76
imp 95 3157
imp 3151 3158
all 3159
all 3160
spec 144 198 771
spec 3161 198 3162
spec 3146 6 3163
spec 3133 1 3164
mp 1849 3165 1893
mp 182 3166 771
mp 3096 3127 3167
mp 3063 3090 3168
= 210 210
spec 3057 17 771
mp 3170 3171 2819
intro 3172
mp 3059 3169 3173
mp 2937 3054 3174
mp 2892 2931 3175
= 210 207
= 2702 1
imp 3178 2906
spec 97 210 771
spec 3179 207 3180
= 1 2680
refl 207
law 3183
subst 3182 207 200 771 3184
subst 3178 200 207 3185 771
mp 3177 3181 3186
mp 2888 3176 3187
mp 2882 2883 3188
intro 3189
imp 174 76
spec 196 1 771
spec 195 5 3192
mp 3191 3193 771
mp 182 3190 3194
intro 3195
dne 3196
intro 3197
intro 3198
intro 3199
gen 3200
gen 3201
gen 3202
gen 3203
gen 3204
gen 3205
mp 220 2876 3206
intro 3207
imp 885 76
spec 185 1 771
spec 184 5 3210
imp 108 76
imp 3212 2689
spec 176 5 771
spec 3213 1 3214
mp 170 3215 771
mp 174 3211 3216
imp 704 108
spec 97 5 771
spec 3218 1 3219
subst 885 1 5 771 889
mp 91 3220 3221
mp 95 771 3222
intro 3223
mp 3209 3217 3224
intro 3225
gen 3226
gen 3227
mp 197 3208 3228
intro 3229
= 147 17
imp 3231 76
all 3232
imp 3233 76
spec 159 5 771
= 396 17
imp 3236 76
all 3237
imp 3238 76
imp 95 1667
imp 3239 3240
spec 1680 1 1681
spec 3241 5 3242
imp 704 76
imp 3244 1667
imp 108 3245
spec 185 5 771
spec 3246 1 3247
mp 95 3248 771
mp 178 3249 771
mp 182 3243 3250
mp 174 3251 771
mp 3234 3235 3252
intro 3253
dne 3254
intro 3255
intro 3256
gen 3257
gen 3258
mp 190 3230 3259
intro 3260
spec 168 1 771
mp 162 3262 771
= 199 99
imp 3264 76
all 3265
imp 3266 76
spec 3265 1 771
+ 198 5
= 3269 1
= 1 120
refl 122
law 3272
subst 3271 122 17 771 3273
subst 531 17 122 3274 1135
= 3269 115
subst 349 5 163 771 2811
+ 316 816
+ 99 163
+ 114 6
= 1 3280
= 3280 1
+ 99 317
+ 316 5
+ 114 3284
= 3285 1
+ 316 100
+ 114 5
+ 316 3288
= 3289 317
= 115 2668
spec 15 99 771
spec 3291 1 3292
refl 3287
law 3294
subst 3290 100 816 3293 3295
+ 114 317
+ 316 115
= 3297 3298
+ 200 8
+ 200 1
+ 5 3301
= 3300 3302
all 3303
spec 34 99 771
spec 3304 316 3305
spec 3299 1 3306
subst 3286 3287 3278 3296 3307
= 3280 115
= 6 1
+ 1 316
spec 15 1 771
spec 14 316 3312
+ 5 316
= 1 3314
= 3314 1
+ 1 0
s 3317
+ 5 0
s 3319
= 3320 163
add0 1
law 3322
refl 3318
law 3324
subst 3321 3317 1 3323 3325
addS 1 0
law 3327
subst 3316 3318 163 3326 3328
refl 3311
law 3330
subst 3315 3311 163 3329 3331
subst 3310 3311 317 3313 3332
refl 3279
law 3334
subst 3309 163 317 3333 3335
subst 3282 3283 3278 3308 3336
subst 3281 3279 3278 3337 3335
+ 316 99
+ 3339 1
+ 316 114
+ 3341 5
= 3342 1
+ 3341 1
= 3344 3298
+ 3284 1
+ 316 8
= 3346 3347
all 3348
spec 23 316 771
spec 3349 99 3350
spec 3345 1 3351
subst 3343 3287 3278 3296 3352
= 3269 13
= 198 1
spec 3291 316 3292
+ 114 316
= 1 3357
= 3357 1
+ 114 0
s 3360
= 3361 163
add0 99
law 3363
refl 824
law 3365
subst 3362 823 99 3364 3366
addS 99 0
law 3368
subst 3359 824 221 3367 3369
refl 811
law 3371
subst 3358 811 221 3370 3372
subst 3355 811 3339 3356 3373
refl 396
law 3375
subst 3354 221 3339 3374 3376
subst 3270 3340 3278 3353 3377
subst 3270 3278 3279 3338 3378
subst 3276 163 5 3277 3379
subst 3270 122 17 3275 3380
mp 3236 3268 3381
intro 3382
mp 3267 771 3383
intro 3384
gen 3385
mp 166 3263 3386
intro 3387
dne 3388
mp 3239 771 3389
intro 3390
= 99 100
subst 885 1 0 771 889
= 1 823
refl 821
law 3395
subst 3394 821 17 827 3396
subst 3392 0 1 3393 3397
subst 1357 25 5 771 3398
mp 37 771 3399
intro 3400
dne 3401
mp 3239 771 3402
intro 3403
mp 162 3391 3404
intro 3405
dne 3406
mp 3239 771 3407
intro 3408
gen 3409
mp 94 771 3410
intro 3411
dne 3412
intro 3413
intro 3414
gen 3415
gen 3416
mp 186 3261 3417
intro 3418
imp 182 76
= 8 146
imp 3421 76
all 3422
imp 3423 76
imp 3420 3424
all 3425
imp 176 3426
all 3427
imp 84 76
= 8 0
imp 3430 76
all 3431
imp 3432 76
imp 3429 3433
all 3434
ind 176
mp 84 771 2351
intro 3437
dne 3438
intro 3439
gen 3440
mp 3435 3436 3441
= 25 221
imp 3443 76
all 3444
imp 3445 76
= 8 198
imp 3447 76
all 3448
imp 3449 76
spec 153 1 771
spec 152 17 3451
= 115 5
imp 3453 76
all 3454
imp 3455 76
imp 3456 76
= 8 114
imp 3458 76
all 3459
imp 3460 76
imp 3457 3461
spec 3462 1 771
= 199 6
imp 3464 76
all 3465
imp 3466 76
imp 3456 3467
spec 153 17 771
spec 3468 1 3469
mp 108 3470 771
subst 1677 163 5 3277 3471
mp 3239 771 3472
intro 3473
mp 3212 3463 3474
mp 2689 3452 3475
subst 3450 163 5 3277 3476
mp 3446 771 3477
intro 3478
gen 3479
mp 166 3263 3480
intro 3481
dne 3482
mp 3424 771 3483
intro 3484
= 8 221
imp 3486 76
all 3487
imp 3488 76
spec 84 6 771
subst 3489 0 1 3393 3490
mp 3424 771 3491
intro 3492
mp 162 3485 3493
intro 3494
dne 3495
intro 3496
gen 3497
intro 3498
gen 3499
mp 3428 3442 3500
mp 177 3419 3501
intro 3502
= 163 0
imp 3504 76
= 6 163
imp 3506 76
all 3507
imp 3508 76
imp 3505 3509
imp 168 3510
all 3511
= 0 0
imp 3513 76
= 0 163
imp 3515 76
all 3516
imp 3517 76
imp 3514 3518
ind 168
refl 0
law 3521
mp 3513 771 3522
intro 3523
dne 3524
intro 3525
mp 3519 3520 3526
= 163 163
spec 3507 1 771
refl 163
law 3530
mp 3528 3529 3531
intro 3532
intro 3533
intro 3534
gen 3535
mp 3512 3527 3536
mp 169 3503 3537
intro 3538
nz 1
law 3540
+ 5 163
= 3542 3319
+ 1 6
= 3544 3317
= 6 0
imp 3545 3546
+ 1 146
= 3548 13
= 146 5
imp 3549 3550
all 3551
spec 46 163 771
spec 3552 0 3553
spec 3547 5 3554
+ 17 6
= 3556 1
+ 146 5
= 3558 1
= 1 821
add0 5
law 3561
refl 3319
law 3563
subst 3560 3319 5 3562 3564
subst 3559 5 3319 3565 771
+ 316 13
= 1 3558
+ 813 5
= 3569 1
+ 316 18
= 3571 317
= 25 42
spec 15 5 771
spec 3573 1 3574
refl 3347
law 3576
subst 3572 8 13 3575 3577
+ 813 1
+ 316 25
= 3579 3580
spec 3349 5 3350
spec 3581 1 3582
subst 3570 3347 3567 3578 3583
= 3558 13
spec 3573 316 3574
= 1 810
= 810 1
= 822 163
refl 3320
law 3590
subst 3589 3319 5 3562 3591
addS 5 0
law 3593
subst 3588 3320 6 3592 3594
refl 3314
law 3596
subst 3587 3314 6 3595 3597
subst 1270 3314 3284 3586 3598
refl 7
law 3600
subst 3585 6 3284 3599 3601
subst 3559 3346 3567 3584 3602
subst 3568 7 3567 3603 3601
+ 5 317
+ 17 3284
= 3606 1
+ 17 317
= 3608 3580
+ 99 8
+ 5 100
= 3610 3611
all 3612
spec 34 5 771
spec 3613 316 3614
spec 3609 1 3615
subst 3607 3347 3567 3578 3616
= 3556 25
refl 3542
law 3619
subst 3618 163 317 3333 3620
subst 3557 3605 3567 3617 3621
subst 3557 3567 7 3604 3622
subst 3557 7 3319 3566 3623
mp 3543 3555 3624
mp 3504 3541 3625
mp 76 771 3626
intro 3627
gen 3628
mp 157 771 3629
intro 3630
dne 3631
intro 3632
gen 3633
mp 160 3539 3634
intro 3635
= 396 146
imp 3637 76
all 3638
imp 3639 76
spec 3638 1 771
+ 221 5
= 3642 163
= 1 122
refl 25
law 3645
subst 3644 25 5 771 3646
subst 349 5 25 3647 2811
= 3642 1
+ 316 42
s 25
s 122
= 1 3652
= 3652 1
+ 42 316
+ 5 99
+ 3656 316
= 3657 1
+ 1 813
= 3605 3347
spec 34 1 771
spec 33 316 3661
spec 3660 17 3662
+ 1 810
+ 5 811
= 3665 8
refl 3664
law 3667
subst 3666 810 813 819 3668
+ 3656 1
= 3670 3611
spec 23 1 771
spec 22 17 3672
spec 3671 316 3673
subst 3658 3664 3659 3669 3674
subst 3658 3659 3650 3663 3675
s 42
= 1 3657
+ 42 0
s 3679
+ 3656 0
s 3681
= 3682 163
add0 42
law 3684
refl 3680
law 3686
subst 3683 3679 42 3685 3687
addS 42 0
law 3689
subst 3658 3680 3677 3688 3690
refl 3655
law 3692
subst 3678 3655 3677 3691 3693
= 3652 163
spec 817 1 818
refl 3651
law 3697
subst 3695 25 42 3696 3698
subst 3654 3677 3655 3694 3699
subst 3654 3655 3650 3676 3700
subst 3653 3651 3650 3701 3698
+ 3339 5
= 3703 1
+ 316 122
= 3705 317
refl 3580
law 3707
subst 3706 25 42 3696 3708
= 3340 3287
spec 3349 17 3350
spec 3710 1 3711
subst 3704 3580 3650 3709 3712
= 3642 13
refl 147
law 3715
subst 3714 146 813 837 3716
subst 3649 3579 3650 3713 3717
subst 3649 3650 3651 3702 3718
subst 3643 25 5 3648 3719
mp 148 3641 3720
intro 3721
mp 3640 771 3722
intro 3723
gen 3724
mp 94 771 3725
intro 3726
dne 3727
intro 3728
gen 3729
gen 3730
mp 154 3636 3731
intro 3732
* 200 99
+ 3734 1
= 3735 133
imp 3736 76
all 3737
imp 3738 76
* 451 114
+ 3740 1
= 3741 3734
imp 3742 76
all 3743
imp 3744 76
* 5 99
* 114 1
+ 3746 3747
+ 3734 3748
= 3749 133
spec 3743 3748 771
* 17 114
+ 3752 57
+ 3740 3753
* 1 99
= 3754 3755
+ 200 5
+ 451 17
= 1 3758
refl 3757
law 3760
subst 3759 3757 114 771 3761
subst 1002 114 3757 3762 2645
* 3758 5
+ 3752 3764
+ 3740 3765
* 3758 1
= 3766 3767
= 1 3288
refl 100
law 3770
subst 3769 100 17 771 3771
subst 531 17 100 3772 1135
= 3766 1
* 1 200
* 99 200
+ 3746 3776
+ 3775 3777
+ 57 3778
* 3757 100
* 3758 3288
= 1 3781
= 3781 1
+ 5 200
* 3784 816
+ 17 451
+ 5 114
* 3786 3787
= 3788 1
+ 57 3746
+ 3775 3776
+ 3790 3791
* 5 17
+ 3793 3752
* 5 451
* 114 451
+ 3795 3796
+ 3794 3797
= 3798 1
+ 3746 3791
+ 57 3800
+ 3752 3797
+ 3793 3802
+ 3793 1
= 3803 3804
+ 3795 1
+ 3752 3806
+ 3752 1
+ 3795 3808
= 3807 3809
+ 3776 8
+ 3776 1
+ 5 3812
= 3811 3813
all 3814
spec 34 3746 771
spec 3815 3775 3816
spec 3810 3776 3817
refl 3801
law 3819
subst 3805 3800 3778 3818 3820
+ 3794 1
+ 3793 3808
= 3822 3823
* 17 99
+ 3825 5
+ 3826 1
+ 3825 8
= 3827 3828
all 3829
spec 23 57 771
spec 3830 3746 3831
spec 3824 3791 3832
subst 3799 3801 3779 3821 3833
* 5 816
* 200 816
+ 3835 3836
* 17 3787
* 451 3787
+ 3838 3839
= 3840 1
+ 3790 3836
+ 3794 3839
= 3843 3822
= 3839 1
* 200 1
+ 3846 3734
* 451 5
+ 3848 3740
= 3849 1
+ 3775 3734
+ 3795 3740
= 3852 3806
* 451 1
* 1 451
= 3854 3855
spec 59 200 771
spec 3856 99 3857
refl 3851
law 3859
subst 3853 3734 3776 3858 3860
+ 1 3740
= 3849 3862
spec 3856 1 3857
refl 3847
law 3865
subst 3863 3846 3775 3864 3866
subst 3850 3851 3791 3861 3867
* 451 8
+ 3848 3854
= 3869 3870
* 488 8
* 488 5
* 488 1
+ 3873 3874
= 3872 3875
all 3876
spec 67 200 771
spec 3877 1 3878
spec 3871 99 3879
subst 3845 3847 3791 3868 3880
refl 3842
law 3882
subst 3844 3836 3791 3881 3883
+ 1 3839
= 3840 3885
= 3838 1
+ 52 3746
+ 62 3752
+ 1 3752
= 3889 3890
* 1 17
= 63 3892
spec 59 5 771
spec 3893 1 3894
refl 3888
law 3896
subst 3891 52 57 3895 3897
* 99 8
* 99 1
+ 135 3900
= 3899 3901
all 3902
spec 67 5 771
spec 3903 1 3904
spec 65 99 3905
subst 3887 3888 3790 3898 3906
refl 3837
law 3908
subst 3886 3835 3790 3907 3909
subst 3841 3842 3792 3884 3910
* 3786 1
+ 63 3854
= 3912 3913
* 122 1
+ 3900 52
= 3915 3916
all 3917
spec 73 5 771
spec 3918 200 3919
spec 3914 816 3920
subst 3789 3837 3792 3911 3921
subst 3789 3792 3779 3834 3922
* 3784 100
* 3786 3288
= 3925 3912
refl 3924
law 3927
subst 3926 100 816 3293 3928
* 1 3288
= 3781 3930
+ 451 1
+ 1 451
= 3932 3933
spec 15 200 771
spec 3934 5 3935
refl 3780
law 3937
subst 3931 3757 3784 3936 3938
subst 3783 3924 3785 3929 3939
subst 3783 3785 3779 3923 3940
subst 3782 3780 3779 3941 3938
+ 3775 3746
+ 57 3943
+ 3776 3944
+ 3795 3752
+ 3793 3946
+ 3796 3947
= 3948 1
+ 3776 3943
+ 57 3950
+ 3796 3946
+ 3793 3952
= 3953 3804
= 3952 1
+ 3776 3746
+ 3775 3956
+ 3796 3752
+ 3795 3958
= 3959 3806
+ 3796 1
+ 1 3796
= 3961 3962
spec 15 3776 771
spec 3963 3746 3964
refl 3957
law 3966
subst 3960 3956 3777 3965 3967
+ 3796 3806
+ 3795 3961
= 3969 3970
* 200 488
+ 3972 8
+ 3972 1
+ 5 3974
= 3973 3975
all 3976
spec 34 3776 771
spec 3977 3775 3978
spec 3971 3746 3979
subst 3955 3957 3778 3968 3980
refl 3951
law 3982
subst 3954 3950 3778 3981 3983
+ 3796 3804
+ 3793 3961
= 3985 3986
spec 3977 57 3978
spec 3987 3943 3988
subst 3949 3951 3779 3984 3989
* 3757 1
+ 3746 3991
+ 3776 3992
+ 3796 3765
= 3994 3961
= 3765 1
+ 57 3775
+ 3746 3997
+ 3793 3795
+ 3752 3999
= 4000 1
+ 3746 3775
+ 57 4002
+ 3752 3795
+ 3793 4004
= 4005 3804
= 3808 3890
spec 15 3746 771
spec 4007 3775 4008
refl 4003
law 4010
subst 4006 4002 3943 4009 4011
+ 3752 3804
= 4013 3823
spec 3815 57 3816
spec 4014 3775 4015
subst 4001 4003 3944 4012 4016
= 3765 3808
= 3764 1
* 3784 1
* 3786 5
= 4021 1
+ 52 3846
+ 62 3848
= 4024 1
+ 57 3846
+ 3793 3848
= 4027 3804
refl 4026
law 4029
subst 4028 3846 3775 3864 4030
+ 1 3848
= 4024 4032
refl 4023
law 4034
subst 4033 52 57 3895 4035
subst 4025 4026 3997 4031 4036
spec 3914 1 3920
subst 4022 4023 3997 4037 4038
= 3764 57
refl 3991
law 4041
subst 4040 3757 3784 3936 4042
subst 4019 4020 3997 4039 4043
refl 3992
law 4045
subst 4018 3991 3997 4044 4046
subst 3996 3998 3944 4017 4047
refl 3993
law 4049
subst 3995 3992 3944 4048 4050
+ 1 3765
= 3766 4052
+ 3734 3992
refl 4054
law 4055
subst 4053 3734 3776 3858 4056
subst 3774 3993 3945 4051 4057
subst 3774 3945 3779 3990 4058
subst 3774 3779 3780 3942 4059
subst 3768 100 17 3773 4060
subst 3756 3757 114 3763 4061
mp 3750 3751 4062
intro 4063
mp 3745 771 4064
intro 4065
gen 4066
mp 103 771 4067
intro 4068
dne 4069
mp 3739 771 4070
intro 4071
gen 4072
mp 118 771 4073
intro 4074
dne 4075
intro 4076
intro 4077
gen 4078
gen 4079
gen 4080
gen 4081
mp 145 3733 4082
intro 4083
+ 200 99
+ 4085 1
= 4086 120
imp 4087 76
all 4088
imp 4089 76
+ 451 114
+ 4091 1
= 4092 4085
imp 4093 76
all 4094
imp 4095 76
+ 4085 8
= 4097 120
spec 4094 8 771
+ 4091 18
= 4100 816
+ 3758 1
= 4100 4102
= 4100 1
+ 99 200
+ 5 4105
+ 1 4106
+ 3757 100
+ 3758 3288
= 1 4109
= 4109 1
+ 3784 816
+ 3786 3787
= 4113 1
+ 1 4105
+ 5 4115
spec 3613 1 3614
spec 32 4105 4117
+ 200 816
+ 5 4119
+ 451 3787
+ 17 4121
= 4122 25
= 4121 1
+ 1 4085
+ 5 4091
= 4126 8
spec 3934 99 3935
refl 4125
law 4129
subst 4127 4085 4105 4128 4130
+ 451 8
+ 5 3932
= 4132 4133
+ 488 8
+ 5 1650
= 4135 4136
all 4137
spec 34 200 771
spec 4138 1 4139
spec 4134 99 4140
subst 4124 4125 4115 4131 4141
refl 4120
law 4143
subst 4123 4119 4115 4142 4144
+ 3786 1
+ 17 3932
= 4146 4147
+ 122 1
= 4149 3610
all 4150
spec 23 5 771
spec 4151 200 4152
spec 4148 816 4153
subst 4114 4120 4116 4145 4154
subst 4114 4116 4107 4118 4155
+ 3784 100
+ 3786 3288
= 4158 4146
refl 4157
law 4160
subst 4159 100 816 3293 4161
+ 1 3288
= 4109 4163
refl 4108
law 4165
subst 4164 3757 3784 3936 4166
subst 4111 4157 4112 4162 4167
subst 4111 4112 4107 4156 4168
subst 4110 4108 4107 4169 4166
+ 4105 13
+ 114 451
+ 5 17
+ 4172 4173
= 4174 1
+ 1 3784
+ 99 4176
+ 5 3786
+ 114 4178
= 4179 1
+ 99 3784
+ 1 4181
+ 114 3786
+ 5 4183
= 4184 8
+ 114 25
+ 17 115
= 4186 4187
spec 3304 5 3305
spec 4188 200 4189
refl 4182
law 4191
subst 4185 4181 4106 4190 4192
+ 114 8
+ 5 115
= 4194 4195
spec 3304 1 3305
spec 4196 3784 4197
subst 4180 4182 4107 4193 4198
+ 200 13
+ 99 4200
+ 451 4173
+ 114 4202
= 4203 115
= 4202 1
+ 1 3757
+ 5 3758
= 4207 8
refl 4206
law 4209
subst 4208 3757 3784 3936 4210
spec 4134 5 4140
subst 4205 4206 4176 4211 4212
refl 4201
law 4214
subst 4204 4200 4176 4213 4215
+ 4172 1
+ 114 3932
= 4217 4218
+ 3757 1
= 4220 3300
all 4221
spec 23 99 771
spec 4222 200 4223
spec 4219 13 4224
subst 4175 4201 4177 4216 4225
subst 4175 4177 4107 4199 4226
+ 4105 8
+ 4172 18
= 4229 4217
refl 4228
law 4231
subst 4230 8 13 3575 4232
+ 1 18
= 4100 4234
refl 4097
law 4236
subst 4235 4085 4105 4128 4237
subst 4104 4228 4171 4233 4238
subst 4104 4171 4107 4227 4239
subst 4104 4107 4108 4170 4240
subst 4103 100 17 3773 4241
subst 4101 3757 114 3763 4242
mp 4098 4099 4243
intro 4244
mp 4096 771 4245
intro 4246
gen 4247
mp 103 771 4248
intro 4249
dne 4250
mp 4090 771 4251
intro 4252
gen 4253
mp 118 771 4254
intro 4255
dne 4256
intro 4257
intro 4258
gen 4259
gen 4260
gen 4261
gen 4262
mp 132 4084 4263
intro 4264
= 115 17
imp 4266 76
all 4267
imp 4268 76
= 3301 99
imp 4270 76
all 4271
imp 4272 76
= 4194 17
spec 4271 8 771
+ 200 18
= 4276 1
= 4276 13
+ 200 17
= 1 4279
refl 3288
law 4281
subst 4280 3288 99 771 4282
refl 99
law 4284
subst 941 99 3288 4283 4285
+ 1 3787
+ 3288 1
+ 4279 5
= 1 4289
= 4289 1
+ 3787 1
+ 17 200
+ 4293 5
= 4294 1
+ 5 2668
spec 32 114 4117
+ 17 3757
= 4298 25
= 3301 2672
spec 15 114 771
spec 4300 1 4301
refl 4195
law 4303
subst 4299 115 2668 4302 4304
+ 4293 1
+ 17 3301
= 4306 4307
spec 4151 114 4152
spec 4308 1 4309
subst 4295 4195 4296 4305 4310
subst 4295 4296 4287 4297 4311
= 4289 13
spec 4300 5 4301
refl 4288
law 4315
subst 4313 3288 3787 4314 4316
subst 4291 4292 4287 4312 4317
subst 4290 4288 4287 4318 4316
+ 114 13
+ 200 4173
= 4321 1
+ 5 4279
= 4323 8
refl 4163
law 4325
subst 4324 3288 3787 4314 4326
all 4134
spec 34 114 771
spec 4328 1 4329
spec 3303 5 4330
subst 4322 4163 4287 4327 4331
= 4276 3301
refl 4194
law 4334
subst 4333 8 13 3575 4335
subst 4277 4320 4287 4332 4336
subst 4277 4287 4288 4319 4337
subst 4278 3288 99 4286 4338
subst 4277 100 17 3773 4339
mp 4274 4275 4340
intro 4341
mp 4273 771 4342
intro 4343
gen 4344
mp 103 771 4345
intro 4346
dne 4347
mp 4269 771 4348
intro 4349
gen 4350
mp 103 771 4351
intro 4352
dne 4353
intro 4354
intro 4355
gen 4356
gen 4357
gen 4358
mp 113 4265 4359
intro 4360
= 3319 1
spec 93 0 771
= 821 1
subst 4364 5 1 771 3562
mp 4362 4363 4365
intro 4366
intro 4367
gen 4368
gen 4369
mp 98 4361 4370
intro 4371
= 3311 163
spec 87 316 771
= 1 6
subst 4375 163 317 3333 3531
subst 3316 317 163 4376 3313
mp 4373 4374 4377
intro 4378
gen 4379
mp 90 4372 4380
intro 4381
spec 82 1 771
spec 3 1 771
mp 3 4383 4384
intro 4385
gen 4386
mp 85 4382 4387
intro 4388
= 3317 1
spec 77 0 771
mp 4390 4391 3323
intro 4392
gen 4393
mp 80 4389 4394
intro 4395
+ 99 17
* 4397 5
= 4398 1
* 1 18
* 5 4397
= 4401 1
+ 3892 57
+ 3746 3793
= 4404 1
+ 63 57
+ 135 3793
+ 135 1
= 4407 4408
spec 59 1 771
spec 58 5 4410
refl 4406
law 4412
subst 4409 57 52 4411 4413
+ 1 3793
= 4404 4415
spec 58 17 4410
refl 4403
law 4418
subst 4416 3892 63 4417 4419
subst 4405 4406 70 4414 4420
* 5 100
+ 3746 52
= 4422 4423
spec 67 1 771
spec 66 17 4425
spec 4424 5 4426
subst 4402 4403 70 4421 4427
* 4397 1
* 1 4397
= 4429 4430
spec 59 18 771
spec 4431 1 4432
subst 4399 4400 70 4428 4433
gen 4434
gen 4435
gen 4436
mp 74 4396 4437
intro 4438
* 17 3542
* 17 163
+ 62 4441
= 4440 4442
imp 65 4443
all 4444
* 5 3317
* 5 0
+ 52 4447
= 4446 4448
ind 65
* 17 3319
= 4451 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4455 4456
* 17 0
= 1 4458
mul0 5
law 4460
refl 4447
law 4462
subst 4459 4447 0 4461 4463
refl 4454
law 4465
subst 4457 0 4447 4464 4466
= 1 4455
add0 52
law 4469
subst 4468 4454 52 4470 4466
subst 4453 4454 4448 4467 4471
= 4451 63
refl 4446
law 4474
subst 4473 3317 1 3323 4475
subst 4452 52 4448 4472 4476
mp 4449 4450 4477
* 99 3556
= 4479 1
* 17 9
s 18
* 99 4482
= 4483 1
+ 61 17
* 99 18
+ 4486 99
= 4487 1
+ 64 17
* 99 17
+ 4490 135
+ 4491 99
= 4492 1
+ 63 17
+ 62 4494
+ 135 99
+ 4490 4496
+ 4490 1
= 4497 4498
* 99 6
= 1 4500
mulS 17 1
law 4502
refl 4441
law 4504
subst 4501 4441 4494 4503 4505
refl 4495
law 4507
subst 4499 4494 4441 4506 4508
+ 4491 1
+ 4490 4408
= 4510 4511
* 114 99
+ 4513 5
+ 4514 1
+ 4513 8
= 4515 4516
all 4517
spec 23 62 771
spec 4518 63 4519
spec 4512 17 4520
subst 4493 4495 4442 4509 4521
= 4487 816
refl 4485
law 4524
subst 4523 61 64 771 4525
subst 4488 4489 4442 4522 4526
mulS 17 8
law 4528
subst 4484 4485 4442 4527 4529
= 4479 3900
addS 5 1
law 4532
refl 4440
law 4534
subst 4531 3542 9 4533 4535
subst 4480 4481 4442 4530 4536
intro 4537
gen 4538
mp 4445 4478 4539
gen 4540
gen 4541
mp 68 4439 4542
intro 4543
* 5 163
= 4545 1994
imp 58 4546
all 4547
* 1 0
= 4549 48
ind 58
= 4447 1
* 0 5
= 1 4553
spec 49 1 771
refl 48
law 4556
subst 4554 48 0 4555 4557
mul0 1
law 4559
subst 4552 0 48 4558 4560
mp 4550 4551 4561
* 17 6
= 4563 1
+ 52 5
+ 62 17
= 4566 1
+ 57 5
* 6 17
= 1 4569
spec 55 1 771
spec 54 5 4571
refl 1994
law 4573
subst 4570 1994 4568 4572 4574
= 4566 42
refl 4565
law 4577
subst 4576 52 57 771 4578
subst 4567 4568 1994 4575 4579
mulS 5 1
law 4581
subst 4564 4565 1994 4580 4582
intro 4583
gen 4584
mp 4548 4562 4585
gen 4586
mp 60 4544 4587
intro 4588
* 6 163
+ 4545 163
= 4590 4591
imp 54 4592
all 4593
+ 4549 0
= 2154 4595
ind 54
= 2158 1
= 0 1
+ 4447 0
= 1 4600
add0 4549
law 4602
refl 4595
law 4604
subst 4601 4595 4549 4603 4605
= 1 4447
refl 4549
law 4608
subst 4607 4549 0 4560 4609
subst 4599 4549 4595 4606 4610
subst 4598 0 4595 4611 2162
mp 4596 4597 4612
* 146 6
= 4614 1
* 146 5
+ 4616 146
= 4617 1
+ 53 6
+ 62 5
+ 4620 146
= 4621 1
+ 53 5
s 4623
+ 4620 17
s 4625
= 4626 1
+ 4565 1
s 4628
+ 4566 5
s 4630
= 4631 1
+ 4565 163
+ 4566 6
= 4634 3544
= 1 4563
refl 4545
law 4637
subst 4636 4545 4565 4582 4638
refl 4633
law 4640
subst 4635 4565 4545 4639 4641
= 1 4634
addS 4565 1
law 4644
subst 4643 4633 4629 4645 4641
subst 4632 4633 4591 4642 4646
= 4626 163
+ 4620 1
+ 4456 5
= 4649 4650
+ 4490 5
+ 4652 1
+ 4498 5
= 4653 4654
all 4655
spec 29 52 771
spec 4656 1 4657
spec 4651 5 4658
refl 4624
law 4660
subst 4648 4623 4628 4659 4661
subst 4627 4629 4591 4647 4662
addS 53 5
law 4664
subst 4622 4624 4591 4663 4665
= 4617 3548
subst 4667 51 53 771 2302
subst 4618 4619 4591 4666 4668
mulS 6 1
law 4670
subst 4615 2300 4591 4669 4671
intro 4672
gen 4673
mp 4594 4613 4674
gen 4675
mp 56 4589 4676
intro 4677
* 0 163
= 4679 0
imp 49 4680
all 4681
* 0 0
= 4683 0
ind 49
mul0 0
law 4686
mp 4684 4685 4687
* 0 6
= 4689 1
+ 48 0
+ 4553 0
= 4692 1
add0 48
law 4694
subst 4693 48 0 771 4695
mulS 0 1
law 4697
subst 4690 4691 0 4696 4698
intro 4699
gen 4700
mp 4682 4688 4701
mp 50 4678 4702
intro 4703
= 100 25
imp 4705 1125
= 115 8
= 114 5
imp 4707 4708
all 4709
spec 40 17 771
spec 4710 5 4711
spec 4706 1 4712
= 122 1
= 3656 1
spec 14 5 3312
subst 4715 13 8 4716 771
subst 4714 42 8 4717 3696
mp 36 4713 4718
intro 4719
gen 4720
gen 4721
gen 4722
mp 47 4704 4723
intro 4724
+ 17 163
= 4726 3542
imp 4727 37
imp 38 4728
all 4729
= 3319 3317
imp 4731 91
ind 38
subst 4364 3317 1 3323 771
subst 704 3319 1 4734 3565
intro 4735
mp 4732 4733 4736
= 3651 9
inj 25 8
law 4739
+ 99 6
= 4741 1
subst 4742 3542 9 4533 771
= 1 4741
addS 17 1
law 4745
refl 4726
law 4747
subst 4744 4726 3651 4746 4748
subst 3654 4726 9 4743 4749
mp 4738 4740 4750
mp 36 771 4751
intro 4752
intro 4753
gen 4754
mp 4730 4737 4755
gen 4756
gen 4757
mp 41 4725 4758
intro 4759
+ 99 18
= 4761 1
+ 4397 5
= 4763 1
+ 4173 1
+ 17 99
+ 4766 1
+ 17 100
= 4767 4768
spec 4151 17 4152
spec 4769 1 4770
= 4763 13
spec 817 5 818
refl 19
law 4774
subst 4772 18 4173 4773 4775
subst 4764 4765 31 4771 4776
= 1 4763
+ 4397 1
+ 99 25
= 4779 4780
= 4288 4194
all 4782
spec 23 17 771
spec 4783 5 4784
spec 4781 1 4785
subst 4778 19 20 4786 4775
subst 4762 19 31 4777 4787
gen 4788
gen 4789
gen 4790
mp 35 4760 4791
intro 4792
+ 17 13
+ 122 17
= 1 4795
spec 4783 1 4784
spec 4150 5 4797
refl 26
law 4799
subst 4796 26 4794 4798 4800
= 4761 100
refl 20
law 4803
subst 4802 8 13 3575 4804
subst 4762 4794 26 4801 4805
subst 4764 20 26 4806 4786
gen 4807
gen 4808
gen 4809
mp 30 4793 4810
intro 4811
+ 18 163
+ 17 3542
= 4813 4814
imp 21 4815
all 4816
+ 8 0
+ 5 3317
= 4818 4819
ind 21
+ 18 0
= 4822 1
= 18 25
= 1 3319
refl 3317
law 4826
subst 4825 3317 1 3323 4827
refl 8
law 4829
subst 4824 1 3317 4828 4830
add0 8
law 4832
subst 4823 8 4819 4831 4833
mp 4820 4821 4834
+ 4397 6
= 4836 1
s 19
s 4763
= 4839 1
s 20
s 4761
= 4842 1
+ 17 9
+ 99 4482
= 4845 100
= 1 3556
subst 4847 3542 9 4533 3620
refl 4844
law 4849
subst 4846 9 3542 4848 4850
= 1 4845
addS 17 8
law 4853
subst 4852 4844 4841 4854 4850
subst 4843 4844 4814 4851 4855
= 4839 163
refl 4838
law 4858
subst 4857 19 20 771 4859
subst 4840 4841 4814 4856 4860
addS 18 1
law 4862
subst 4837 4838 4814 4861 4863
intro 4864
gen 4865
mp 4817 4835 4866
gen 4867
gen 4868
mp 24 4812 4869
intro 4870
+ 163 5
= 3542 4872
imp 14 4873
all 4874
= 3317 2
ind 14
+ 0 5
= 1 4878
refl 2
law 4880
subst 4879 2 1 4384 4881
subst 4362 1 2 4882 3323
mp 4876 4877 4883
= 4482 1
s 13
+ 6 17
= 1 4887
spec 11 1 771
spec 10 5 4889
refl 4872
law 4891
subst 4888 4872 4886 4890 4892
= 4482 163
refl 9
law 4895
subst 4894 8 13 771 4896
subst 4885 4886 4872 4893 4897
subst 3557 9 4872 4898 4533
intro 4899
gen 4900
mp 4875 4884 4901
gen 4902
mp 16 4871 4903
intro 4904
+ 6 163
s 3542
= 4906 4907
imp 10 4908
all 4909
+ 163 0
= 4911 3318
ind 10
+ 6 0
= 4914 1
subst 3506 1 3317 4828 3531
add0 163
law 4917
subst 4915 163 3318 4916 4918
mp 4912 4913 4919
+ 146 6
= 4921 1
s 7
s 3558
= 4924 1
s 9
s 4482
= 4927 163
refl 4926
law 4929
subst 4928 9 3542 4848 4930
= 4924 163
refl 4923
law 4933
subst 4932 7 9 771 4934
subst 4925 4926 4907 4931 4935
addS 6 1
law 4937
subst 4922 4923 4907 4936 4938
intro 4939
gen 4940
mp 4910 4920 4941
gen 4942
mp 12 4905 4943
intro 4944
+ 0 163
= 4946 163
imp 3 4947
all 4948
+ 0 0
= 4950 0
ind 3
add0 0
law 4953
mp 4951 4952 4954
+ 0 6
= 4956 1
s 2
s 4878
= 4959 163
refl 4958
law 4961
subst 4960 2 1 771 4962
addS 0 1
law 4964
subst 4957 4958 163 4963 4965
intro 4966
gen 4967
mp 4949 4955 4968
mp 4 4945 4969"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ n0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6))) → False)) → False) → False)) → False)) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5)))) → False)) → False) → False) → ((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ n0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n1)))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n0 + (Nat.succ 0)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → ((∃ n7 : Nat, (((Nat.succ (Nat.succ n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (Nat.succ n6)))))) ∧ ((((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n5)) → (((n7 = (Nat.succ 0)) → False) → (n7 = n5))))) → False) → ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n6)))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n2)))))))) → (n1 = n2)))))) :=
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
