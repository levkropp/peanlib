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
s 1
+ 48 2
= 49 12
imp 50 8
all 51
imp 52 8
* 4 2
= 54 31
imp 55 8
all 56
imp 57 8
= 2 1
imp 59 8
= 2 12
imp 60 61
imp 58 62
all 63
imp 64 8
imp 53 65
imp 66 8
s 29
+ 68 2
s 22
* 70 31
s 71
= 69 72
imp 73 8
all 74
imp 75 8
* 2 72
+ 77 29
= 38 78
imp 79 8
all 80
imp 81 8
imp 82 8
imp 76 83
imp 84 8
imp 67 85
imp 67 8
= 30 72
imp 88 8
all 89
imp 90 8
+ 77 4
= 38 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
imp 87 99
imp 100 8
imp 86 101
imp 102 8
imp 47 103
imp 28 104
all 105
all 106
s 31
+ 108 2
s 38
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 31
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 107 126
imp 127 8
imp 128 8
imp 21 129
imp 130 8
imp 131 8
all 132
imp 133 8
imp 134 8
all 135
imp 136 8
= 2 0
imp 137 138
all 139
+ 4 2
= 141 48
imp 142 8
all 143
imp 144 8
imp 140 145
imp 145 140
imp 147 8
imp 146 148
imp 149 8
all 150"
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
imp 186 89
imp 223 204
all 224
all 225
+ 51 1
* 51 5
s 228
= 227 229
imp 230 89
all 231
imp 232 89
* 1 229
+ 234 0
= 17 235
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 169 0
imp 243 89
all 244
imp 245 89
* 168 112
s 247
= 7 248
imp 249 89
all 250
imp 251 89
* 1 248
+ 253 5
= 127 254
imp 255 89
all 256
imp 257 89
imp 258 89
imp 252 259
imp 260 89
s 51
+ 262 1
= 263 17
imp 264 89
all 265
imp 266 89
= 59 112
imp 268 89
all 269
imp 270 89
= 1 51
imp 272 89
= 1 17
imp 273 274
imp 271 275
all 276
imp 277 89
imp 267 278
imp 279 89
s 6
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 6
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 280 298
imp 280 89
= 7 285
imp 301 89
all 302
imp 303 89
+ 290 5
= 127 305
imp 306 89
all 307
imp 308 89
imp 309 89
imp 304 310
imp 311 89
imp 300 312
imp 313 89
imp 299 314
imp 315 89
imp 261 316
imp 246 317
all 318
all 319
imp 242 89
imp 320 321
imp 322 89
imp 323 89
imp 242 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
= 227 6
imp 333 89
all 334
imp 335 89
all 336
= 227 17
imp 338 89
all 339
imp 340 89
= 227 5
imp 342 89
all 343
imp 344 89
= 227 69
imp 346 89
all 347
imp 348 89
imp 345 349
imp 341 350
all 351
all 352
* 112 1
= 354 17
imp 355 89
all 356
imp 357 89
= 354 69
imp 359 89
all 360
imp 361 89
imp 358 362
all 363
all 364
all 365
imp 173 108
all 367
all 368
= 25 69
imp 370 89
all 371
imp 372 89
imp 345 373
all 374
all 375
= 8 112
imp 377 89
all 378
imp 379 89
= 59 17
imp 381 89
all 382
imp 383 89
imp 380 384
imp 345 385
all 386
imp 121 89
imp 387 388
imp 389 89
imp 390 89
imp 345 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
s 112
= 7 399
imp 400 89
all 401
imp 402 89
* 399 1
+ 404 5
= 405 17
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 412 89
all 413
imp 414 89
all 415
all 416
* 248 1
+ 418 5
= 419 127
imp 420 89
all 421
imp 422 89
imp 423 89
imp 252 424
imp 425 89
imp 426 261
all 427
all 428
all 429
all 430
imp 261 89
all 432
imp 433 89
all 434
all 435
all 436
imp 345 197
all 438
* 5 5
* 5 440
s 441
= 58 442
imp 443 89
all 444
imp 445 89
imp 345 446
all 447
* 112 17
* 449 59
* 148 70
= 450 451
all 452
all 453
all 454
all 455
= 227 127
imp 457 89
all 458
imp 459 89
= 8 127
imp 461 89
all 462
imp 463 89
v n5
= 59 465
imp 466 89
all 467
imp 468 89
imp 464 469
imp 345 470
all 471
= 25 112
imp 473 89
all 474
imp 475 89
* 168 465
s 477
* 478 5
* 399 465
s 480
* 481 1
s 482
= 479 483
imp 484 89
all 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 219 490
imp 476 491
imp 472 492
imp 460 493
all 494
all 495
all 496
all 497
s 70
* 5 499
+ 500 1
* 17 501
s 502
s 69
* 504 499
= 503 505
all 506
all 507
all 508
imp 204 271
imp 345 510
all 511
= 7 112
imp 513 89
all 514
imp 515 89
* 6 127
s 517
* 518 1
* 399 127
s 520
* 521 17
s 522
= 519 523
imp 524 89
all 525
imp 526 89
imp 516 527
all 528
imp 529 89
all 530
imp 531 89
imp 512 532
imp 341 533
all 534
all 535
s 404
+ 449 5
* 537 538
+ 17 539
* 1 538
+ 541 17
* 542 399
+ 543 5
= 540 544
all 545
all 546
all 547
all 548
= 169 521
imp 550 89
all 551
imp 552 89
* 1 521
+ 554 17
= 465 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
* 521 1
= 563 5
imp 564 89
all 565
imp 566 89
+ 465 5
= 568 555
imp 569 89
all 570
imp 571 89
imp 572 89
imp 553 573
imp 574 89
imp 567 575
imp 562 576
all 577
all 578
all 579
all 580
all 581
= 227 112
imp 583 89
all 584
imp 585 89
= 59 127
imp 587 89
all 588
imp 589 89
imp 380 590
imp 345 591
all 592
= 5 555
imp 594 89
all 595
imp 596 89
imp 597 89
imp 553 598
imp 599 89
= 169 465
imp 601 89
all 602
imp 603 89
v n6
* 168 605
s 606
= 7 607
imp 608 89
all 609
imp 610 89
v n7
* 1 607
+ 613 5
= 612 614
imp 615 89
all 616
imp 617 89
imp 618 89
imp 611 619
imp 620 89
= 112 614
imp 622 89
all 623
imp 624 89
imp 625 89
imp 611 626
imp 627 89
imp 621 628
imp 604 629
all 630
all 631
imp 632 89
imp 600 633
imp 634 89
imp 635 89
all 636
imp 637 89
imp 380 638
imp 593 639
imp 586 640
all 641
all 642
all 643
all 644
imp 261 464
all 646
all 647
all 648
all 649
s 127
+ 651 1
s 465
= 652 653
imp 654 89
all 655
imp 656 89
* 651 5
+ 658 112
= 659 465
* 651 1
+ 661 17
= 662 465
imp 663 204
imp 660 664
imp 657 665
all 666
all 667
all 668
all 669
all 670
all 671
= 169 399
imp 673 89
all 674
imp 675 89
+ 404 17
= 677 127
imp 678 89
all 679
imp 680 89
imp 681 89
imp 676 682
imp 683 89
= 405 127
imp 685 89
all 686
imp 687 89
imp 688 89
imp 403 689
imp 690 89
imp 691 104
imp 684 692
all 693
all 694
all 695
all 696
imp 261 426
all 698
all 699
all 700
all 701
= 7 521
imp 703 89
all 704
imp 705 89
+ 554 5
= 465 707
imp 708 89
all 709
imp 710 89
imp 711 89
imp 706 712
imp 713 89
imp 714 104
imp 562 715
all 716
all 717
all 718
all 719
all 720
= 128 5
imp 722 89
all 723
imp 724 89
* 168 127
s 726
= 7 727
imp 728 89
all 729
imp 730 89
* 1 727
+ 732 5
= 112 733
imp 734 89
all 735
imp 736 89
imp 737 89
imp 731 738
imp 739 89
imp 621 740
imp 604 741
all 742
all 743
imp 744 89
all 745
imp 746 89
imp 725 747
imp 387 748
imp 345 749
all 750
all 751
all 752
all 753
+ 399 1
s 658
= 755 756
imp 757 89
all 758
imp 759 89
* 1 756
+ 761 112
= 17 762
imp 763 89
all 764
imp 765 89
imp 766 89
imp 760 767
imp 768 89
= 169 605
imp 770 89
all 771
imp 772 89
* 168 612
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n8
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 261
imp 773 790
all 791
all 792
imp 793 89
imp 769 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 799 89
all 800
imp 801 89
all 802
all 803
all 804
all 805
* 168 780
s 807
= 7 808
imp 809 89
all 810
imp 811 89
v n9
* 1 808
+ 814 5
= 813 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 812 820
imp 821 89
imp 822 621
imp 604 823
all 824
all 825
= 169 112
imp 827 89
all 828
imp 829 89
= 465 733
imp 831 89
all 832
imp 833 89
imp 834 89
imp 731 835
imp 836 89
imp 837 621
imp 830 838
imp 826 839
all 840
all 841
all 842
all 843
all 844
all 845
all 846
imp 773 317
all 848
all 849
imp 769 89
imp 850 851
imp 852 89
imp 853 89
imp 242 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
s 605
= 169 863
imp 864 89
all 865
imp 866 89
imp 867 317
all 868
all 869
s 651
* 871 5
s 872
= 755 873
imp 874 89
all 875
imp 876 89
* 1 873
+ 878 112
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 877 884
imp 885 89
imp 886 89
imp 870 887
imp 888 89
imp 889 89
imp 242 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 300 898
imp 862 899
all 900
all 901
s 399
+ 903 1
= 904 873
imp 905 89
all 906
imp 907 89
+ 878 399
= 17 909
imp 910 89
all 911
imp 912 89
imp 913 89
imp 908 914
imp 915 89
imp 916 89
imp 870 917
imp 918 89
imp 919 89
imp 242 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 280 928
imp 862 929
all 930
all 931
imp 862 89
all 933
imp 934 89
all 935
= 755 229
imp 937 89
all 938
imp 939 89
+ 234 112
= 17 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 940 946
imp 947 89
imp 948 89
imp 320 949
imp 950 89
imp 951 89
imp 242 952
imp 953 89
imp 954 89
all 955
imp 956 89
imp 957 89
all 958
imp 959 89
imp 960 191
all 961
= 169 612
imp 963 89
all 964
imp 965 89
imp 966 317
all 967
all 968
* 653 5
s 970
= 755 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 112
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 89
imp 969 985
imp 986 89
imp 987 89
imp 242 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
= 263 112
imp 997 89
all 998
imp 999 89
= 1 112
imp 273 1001
imp 590 1002
all 1003
imp 1004 89
imp 1000 1005
imp 1006 89
imp 1007 194
imp 1007 89
imp 1009 104
imp 1010 89
imp 1008 1011
imp 1012 89
imp 1013 89
imp 996 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 898 1019
all 1020
all 1021
= 652 971
imp 1023 89
all 1024
imp 1025 89
+ 976 127
= 17 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
imp 1026 1032
imp 1033 89
imp 1034 89
imp 969 1035
imp 1036 89
imp 1037 89
imp 242 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 996 104
imp 1046 1047
all 1048
all 1049
all 1050
s 612
= 169 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 317
all 1057
all 1058
s 653
* 1060 5
s 1061
= 755 1062
imp 1063 89
all 1064
imp 1065 89
* 1 1062
+ 1067 112
= 17 1068
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
imp 1066 1073
imp 1074 89
imp 1075 89
imp 1059 1076
imp 1077 89
imp 1078 89
imp 242 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
= 1 6
imp 1007 1088
= 1 5
imp 1009 1090
imp 1091 89
imp 1089 1092
imp 1093 89
imp 1087 1094
imp 1046 1095
all 1096
all 1097
all 1098
imp 1087 108
imp 1046 1100
all 1101
all 1102
all 1103
= 169 780
imp 1105 89
all 1106
imp 1107 89
imp 1108 317
all 1109
all 1110
* 863 5
s 1112
= 652 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 127
= 17 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 89
imp 1111 1127
imp 1128 89
imp 1129 89
imp 242 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
+ 780 612
= 169 1139
imp 1140 89
all 1141
imp 1142 89
imp 1143 317
all 1144
all 1145
+ 605 465
s 1147
* 1148 5
s 1149
= 755 1150
imp 1151 89
all 1152
imp 1153 89
* 1 1150
+ 1155 112
= 17 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1154 1161
imp 1162 89
imp 1163 89
imp 1146 1164
imp 1165 89
imp 1166 89
imp 242 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
all 1173
imp 1174 89
imp 1175 108
imp 1138 1176
all 1177
all 1178
all 1179
all 1180
imp 996 108
imp 1138 1182
all 1183
all 1184
imp 108 1185
all 1186
all 1187
* 0 0
+ 1189 1
= 1190 0
imp 1191 89
all 1192
imp 1193 89
* 51 51
= 227 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1194 1200
imp 1201 89
s 440
+ 1203 1
* 6 6
= 1204 1205
imp 1206 89
all 1207
imp 1208 89
all 1209
+ 440 1
= 1211 440
imp 1212 89
all 1213
imp 1214 89
imp 1209 89
imp 1215 1216
imp 1217 89
all 1218
= 1211 17
imp 1220 89
all 1221
imp 1222 89
= 169 1205
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1223 1228
imp 1229 89
= 1211 399
imp 1231 89
all 1232
imp 1233 89
= 904 1205
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1234 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1230 1244
all 1245
all 1246
imp 1230 89
all 1248
imp 1249 89
all 1250
= 70 5
imp 1252 89
all 1253
imp 1254 89
= 5 51
imp 1256 89
= 263 5
imp 1258 89
all 1259
imp 1260 89
imp 273 1090
imp 384 1262
all 1263
imp 1264 89
imp 1261 1265
imp 1266 89
imp 1267 89
imp 187 1268
imp 1257 1269
imp 1255 1270
all 1271
all 1272
imp 186 1268
imp 267 1274
imp 1255 1275
all 1276
all 1277
= 652 112
imp 1279 89
all 1280
imp 1281 89
s 146
+ 1283 1
= 1284 148
imp 1285 89
all 1286
imp 1287 89
imp 108 1288
imp 341 1289
imp 1282 1290
all 1291
all 1292
all 1293
all 1294
= 7 440
imp 1296 89
all 1297
imp 1298 89
imp 1261 1299
all 1300
imp 1230 219
imp 267 1302
all 1303
all 1304
all 1302
imp 1261 1306
all 1307
imp 1090 89
imp 1309 89
imp 273 1310
imp 1311 89
imp 1312 89
imp 384 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
imp 1268 1318
imp 1261 1319
all 1320
= 48 5
imp 1322 89
all 1323
imp 1324 89
imp 1325 191
all 1326
= 5 0
imp 1328 89
imp 192 1329
imp 1255 1330
all 1331
all 1332
imp 192 108
imp 1255 1334
all 1335
all 1336
imp 219 89
imp 1261 1338
imp 1339 89
imp 1340 89
imp 384 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
imp 1268 1346
imp 1261 1347
all 1348
* 17 17
+ 1350 1
= 1351 112
imp 1352 89
all 1353
imp 1354 89
= 1211 112
imp 1356 89
all 1357
imp 1358 89
= 755 1205
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
imp 1359 1364
imp 1365 89
imp 1366 108
imp 1355 1367
all 1368
all 1369
all 1370
all 1367
imp 384 89
imp 1372 1373
imp 1261 1374
all 1375
imp 1376 89
imp 1261 1377
imp 1378 89
imp 1267 1379
imp 1379 1267
imp 1381 89
imp 1380 1382
imp 1383 89
all 1384
imp 271 89
imp 204 1386
imp 1261 1387
all 1388
imp 1389 280
imp 1227 1390
imp 267 1391
all 1392
all 1393
= 263 262
imp 1395 89
all 1396
imp 1397 89
= 59 262
imp 1399 89
all 1400
imp 1401 89
= 1 262
imp 273 1403
imp 1402 1404
all 1405
imp 1406 89
imp 1398 1407
imp 1408 89
= 8 262
imp 1410 89
all 1411
imp 1412 89
imp 862 191
all 1414
imp 1413 1415
imp 1415 1413
hyp
s 262
+ 1419 1
= 1420 5
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1425 1413
spec 225 262 1418
spec 1426 1 1427
spec 935 1 1418
= 227 0
imp 1430 89
all 1431
imp 1432 89
spec 181 0 1418
= 169 1419
imp 1435 89
all 1436
imp 1437 89
imp 1438 317
all 1439
all 1440
s 1419
* 1442 5
s 1443
= 263 1444
imp 1445 89
all 1446
imp 1447 89
* 1 1444
+ 1449 51
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1448 1455
imp 1456 89
imp 1457 89
imp 1441 1458
imp 1459 89
imp 1460 89
imp 242 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 996 345
imp 1469 1470
= 652 1444
imp 1472 89
all 1473
imp 1474 89
+ 1449 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1475 1481
imp 1482 89
imp 1483 89
imp 1441 1484
imp 1485 89
imp 1486 89
imp 242 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
= 755 1113
imp 1496 89
all 1497
imp 1498 89
+ 1118 112
= 17 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1499 1505
imp 1506 89
imp 1507 89
imp 1111 1508
imp 1509 89
imp 1510 89
imp 242 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 108
imp 1495 1520
all 1521
= 1420 17
imp 1523 89
all 1524
imp 1525 89
imp 1495 1182
all 1527
all 1528
imp 1424 1529
spec 1187 1419 1418
spec 1530 5 1531
mp 1526 1532 1418
spec 1522 51 1533
spec 1471 1 1534
= 169 262
imp 1536 89
all 1537
imp 1538 89
imp 1539 317
all 1540
all 1541
* 1419 5
s 1543
= 227 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 0
= 17 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
imp 1557 89
imp 1542 1558
imp 1559 89
imp 1560 89
imp 242 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
= 755 1544
imp 1570 89
all 1571
imp 1572 89
+ 1549 112
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 1581 89
imp 1542 1582
imp 1583 89
imp 1584 89
imp 242 1585
imp 1586 89
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
= 904 1444
imp 1594 89
all 1595
imp 1596 89
+ 1449 399
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1597 1603
imp 1604 89
imp 1605 89
imp 1441 1606
imp 1607 89
imp 1608 89
imp 242 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1409 1617
imp 1593 1618
spec 931 262 1418
spec 1619 0 1620
= 263 51
imp 1622 89
all 1623
imp 1624 89
= 59 51
imp 1626 89
all 1627
imp 1628 89
imp 273 272
imp 1629 1630
all 1631
imp 1632 89
imp 1625 1633
imp 1634 89
imp 1635 89
= 169 51
imp 1637 89
all 1638
imp 1639 89
imp 1640 317
all 1641
all 1642
* 262 5
s 1644
= 227 1645
imp 1646 89
all 1647
imp 1648 89
* 1 1645
+ 1650 0
= 17 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
imp 1649 1656
imp 1657 89
imp 1658 89
imp 1643 1659
imp 1660 89
imp 1661 89
imp 242 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
= 755 1645
imp 1671 89
all 1672
imp 1673 89
+ 1650 112
= 17 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1674 1680
imp 1681 89
imp 1682 89
imp 1643 1683
imp 1684 89
imp 1685 89
imp 242 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1636 1593
imp 1694 1695
spec 901 51 1418
spec 1696 0 1697
= 263 0
imp 1699 89
all 1700
imp 1701 89
= 59 0
imp 1703 89
all 1704
imp 1705 89
imp 273 191
imp 1706 1707
all 1708
imp 1709 89
imp 1702 1710
imp 1711 89
imp 1712 89
imp 1713 1694
imp 960 1714
spec 901 0 1418
spec 1715 0 1716
mp 332 1717 1418
spec 181 51 1418
= 2 51
imp 1720 89
all 1721
imp 1722 89
imp 97 1261
imp 1702 1724
imp 108 1261
imp 267 1726
all 1727
spec 125 262 1418
spec 1728 0 1729
spec 1725 51 1730
mp 1702 1418 1418
intro 1732
intro 1733
mp 1711 1418 1734
intro 1735
dne 1736
mp 1702 1731 1737
spec 97 51 1418
mp 1723 1738 1739
mp 1625 1719 1740
intro 1741
mp 1713 1718 1742
mp 1670 1698 1743
mp 1625 1418 1418
intro 1745
intro 1746
mp 1634 1418 1747
intro 1748
dne 1749
mp 1625 1719 1750
intro 1751
mp 1636 1744 1752
mp 1569 1621 1753
mp 1409 1754 1418
mp 1469 1535 1755
mp 862 1756 1418
subst 345 1 0 1418 1757
mp 1433 1434 1758
intro 1759
imp 996 191
spec 1761 1 1418
mp 862 1762 1418
mp 191 1760 1763
mp 89 1418 1764
intro 1765
gen 1766
mp 934 1429 1767
intro 1768
dne 1769
intro 1770
mp 1425 1428 1771
intro 1772
mp 1417 1418 1773
= 8 0
imp 1775 89
all 1776
imp 1777 89
spec 214 1 1418
spec 213 0 1779
imp 1593 108
imp 1046 1781
imp 1138 1781
all 1783
= 25 262
imp 1785 89
all 1786
imp 1787 89
= 169 813
imp 1789 89
all 1790
imp 1791 89
imp 1792 317
all 1793
all 1794
* 1052 5
s 1796
= 652 1797
imp 1798 89
all 1799
imp 1800 89
* 1 1797
+ 1802 127
= 17 1803
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
imp 1801 1808
imp 1809 89
imp 1810 89
imp 1795 1811
imp 1812 89
imp 1813 89
imp 242 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 1182
all 1823
all 1824
imp 121 1825
spec 1187 5 1418
spec 1826 262 1827
mp 1788 1828 1418
spec 1784 1 1829
spec 1782 0 1830
mp 862 1831 1418
mp 1569 1832 1753
mp 1778 1780 1833
spec 97 1 1418
mp 97 1834 1835
intro 1836
gen 1837
intro 1838
mp 1416 1774 1839
intro 1840
gen 1841
intro 1842
= 8 51
imp 1844 89
all 1845
imp 1846 89
imp 1402 89
imp 1847 1848
imp 1261 1849
all 1850
* 262 262
= 1420 1852
imp 1853 89
all 1854
imp 1855 89
= 1420 1205
imp 1857 89
all 1858
imp 1859 89
imp 204 1848
imp 1261 1861
all 1862
imp 1863 1409
imp 1860 1864
imp 1398 1865
spec 1393 262 1418
spec 1866 51 1867
+ 262 0
= 1869 262
spec 1396 0 1418
= 1869 1
+ 51 51
= 1 1873
= 1873 1
+ 51 0
s 1876
= 1877 193
add0 51
law 1879
refl 1877
law 1881
subst 1878 1876 51 1880 1882
addS 51 0
law 1884
subst 1875 1877 262 1883 1885
refl 1873
law 1887
subst 1874 1873 262 1886 1888
refl 262
law 1890
subst 1403 262 1873 1889 1891
+ 1873 0
add0 1873
law 1894
+ 1 0
= 1869 1896
refl 1869
law 1898
subst 1897 262 1873 1889 1899
subst 1872 1893 1873 1895 1900
subst 1872 1873 262 1892 1901
mp 1870 1871 1902
intro 1903
mp 1398 1868 1904
+ 1419 51
= 1906 1852
spec 1854 51 1418
= 1906 1
+ 51 1873
+ 51 1910
= 1 1852
= 1852 1
* 1873 1873
= 1914 1
+ 1873 1873
+ 1873 1
+ 51 227
= 1917 1918
+ 51 5
+ 1920 1
+ 51 8
= 1921 1922
all 1923
spec 23 51 1418
spec 1924 51 1925
spec 1919 1873 1926
* 51 1873
+ 1928 1928
= 1929 1
+ 1873 1928
= 1931 1917
= 1928 1
+ 1195 1195
= 1934 1
+ 51 1195
= 1936 227
spec 56 51 1418
refl 1936
law 1939
subst 1937 1195 51 1938 1940
+ 1 1195
= 1934 1942
refl 1934
law 1944
subst 1943 1195 51 1938 1945
subst 1935 1936 1873 1941 1946
* 51 227
+ 1195 55
= 1948 1949
* 51 8
+ 228 55
= 1951 1952
all 1953
spec 74 51 1418
spec 1954 51 1955
spec 1950 51 1956
subst 1933 1934 1873 1947 1957
refl 1931
law 1959
subst 1932 1928 1873 1958 1960
+ 1 1928
= 1929 1962
refl 1929
law 1964
subst 1963 1928 1873 1958 1965
subst 1930 1931 1916 1961 1966
* 1873 1
+ 55 55
= 1968 1969
* 1920 1
+ 55 59
= 1971 1972
all 1973
spec 80 51 1418
spec 1974 51 1975
spec 1970 1873 1976
subst 1915 1929 1916 1967 1977
subst 1915 1916 1911 1927 1978
* 1873 262
= 1980 1968
refl 1980
law 1982
subst 1981 262 1873 1889 1983
* 1 262
= 1852 1985
refl 1852
law 1987
subst 1986 262 1873 1889 1988
subst 1913 1980 1914 1984 1989
subst 1913 1914 1911 1979 1990
subst 1912 1852 1911 1991 1988
+ 1910 51
= 1993 1
+ 1873 51
+ 51 1995
= 1996 227
spec 1919 51 1926
refl 1996
law 1999
subst 1997 1995 1910 1998 2000
+ 1910 1
+ 51 1917
= 2002 2003
spec 1924 1873 1925
spec 2004 51 2005
subst 1994 1996 1911 2001 2006
+ 1 51
= 1906 2008
= 1419 1
s 1873
= 1 1995
= 1995 1
s 1893
= 2014 193
refl 2014
law 2016
subst 2015 1893 1873 1895 2017
addS 1873 0
law 2019
subst 2013 2014 2011 2018 2020
refl 1995
law 2022
subst 2012 1995 2011 2021 2023
= 1419 193
refl 1419
law 2026
subst 2025 262 1873 1889 2027
subst 2010 2011 1995 2024 2028
subst 2010 1995 1910 1998 2029
refl 1906
law 2031
subst 2009 1419 1910 2030 2032
subst 1909 1993 1911 2007 2033
subst 1909 1911 1852 1992 2034
mp 1907 1908 2035
intro 2036
mp 1856 1905 2037
spec 1728 1 1729
spec 1727 51 2039
mp 1261 2040 1418
mp 1847 2041 1418
mp 1625 1719 2042
intro 2043
intro 2044
intro 2045
gen 2046
mp 1851 2038 2047
mp 1409 1843 2048
intro 2049
= 1211 127
imp 2051 89
all 2052
imp 2053 89
= 652 1205
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2054 2059
imp 2060 89
imp 2061 108
all 2062
imp 2063 1386
imp 1261 2064
all 2065
imp 2066 89
imp 267 2067
imp 2068 89
imp 280 2069
imp 2069 280
imp 2071 89
imp 2070 2072
spec 1384 5 1418
mp 2071 1418 1418
intro 2075
intro 2076
mp 2073 2074 2077
intro 2078
dne 2079
mp 267 1418 1418
imp 590 89
imp 380 2082
imp 1261 2083
spec 2084 1 1418
mp 1261 2085 1418
= 755 5
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2091 380
spec 225 5 1418
spec 2092 1 2093
imp 2061 89
all 2095
spec 1250 17 1418
= 652 127
imp 2098 89
all 2099
imp 2100 89
spec 181 112 1418
* 399 399
+ 2103 1
= 2104 127
imp 2105 89
all 2106
imp 2107 89
= 652 2103
imp 2109 89
all 2110
imp 2111 89
+ 653 1
* 651 651
= 2113 2114
imp 2115 89
all 2116
imp 2117 89
+ 2114 1
= 2119 5
imp 2120 89
all 2121
imp 2122 89
= 2113 5
imp 2124 89
all 2125
imp 2126 89
imp 2123 2127
imp 2118 2128
+ 863 1
= 2130 17
imp 2131 89
all 2132
imp 2133 89
= 2130 5
imp 2135 89
all 2136
imp 2137 89
imp 108 2138
imp 2134 2139
all 2140
* 168 168
spec 125 399 1418
spec 2141 2142 2143
spec 2129 112 2144
mp 2112 2145 1418
= 2104 440
imp 2147 89
all 2148
imp 2149 89
= 2119 1350
imp 2151 89
all 2152
imp 2153 89
= 1351 5
imp 2155 89
all 2156
imp 2157 89
imp 2158 2123
imp 2154 2159
* 653 653
+ 2161 1
= 2162 17
imp 2163 89
all 2164
imp 2165 89
= 2162 5
imp 2167 89
all 2168
imp 2169 89
imp 108 2170
imp 2166 2171
all 2172
* 1 1
spec 125 2142 1418
spec 2173 2174 2175
spec 2160 112 2176
= 652 17
imp 2178 89
all 2179
imp 2180 89
= 652 5
imp 2182 89
all 2183
imp 2184 89
= 2119 69
imp 2186 89
all 2187
imp 2188 89
imp 2185 2189
imp 2181 2190
= 2113 112
imp 2192 89
all 2193
imp 2194 89
* 653 17
+ 2196 1
= 2197 148
imp 2198 89
all 2199
imp 2200 89
imp 108 2201
imp 2195 2202
all 2203
= 2130 112
imp 2205 89
all 2206
imp 2207 89
* 863 17
+ 2209 1
= 2210 148
imp 2211 89
all 2212
imp 2213 89
imp 108 2214
imp 2208 2215
all 2216
all 2217
spec 157 168 1418
spec 2218 1 2219
spec 2204 168 2220
spec 2191 1 2221
= 755 17
imp 2223 89
all 2224
imp 2225 89
imp 121 2185
imp 1282 2227
= 2113 17
imp 2229 89
all 2230
imp 2231 89
imp 108 2127
imp 2232 2233
all 2234
spec 125 168 1418
spec 2235 5 2236
spec 2228 1 2237
mp 2226 2238 1418
= 1211 465
imp 2240 89
all 2241
imp 2242 89
= 2113 1205
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2243 2248
imp 2249 89
imp 2250 121
spec 2251 1 1418
mp 2061 2252 1418
mp 108 2239 2253
mp 2090 2222 2254
mp 2090 2255 2254
mp 2150 2177 2256
mp 2054 1418 1418
intro 2258
intro 2259
mp 2060 1418 2260
intro 2261
dne 2262
mp 2054 2257 2263
mp 2108 2146 2264
mp 2101 2102 2265
mp 89 1418 2266
intro 2267
gen 2268
mp 2096 2097 2269
intro 2270
dne 2271
intro 2272
mp 223 2094 2273
mp 204 2086 2274
mp 271 2275 1418
intro 2276
intro 2277
intro 2278
gen 2279
mp 2066 2081 2280
intro 2281
mp 2069 2080 2282
intro 2283
intro 2284
intro 2285
gen 2286
gen 2287
mp 1394 2050 2288
intro 2289
mp 1261 1418 1418
intro 2291
intro 2292
mp 1266 1418 2293
intro 2294
dne 2295
mp 1261 1418 2296
imp 1366 89
all 2298
spec 1250 5 1418
= 70 112
imp 2301 89
all 2302
imp 2303 89
= 354 5
imp 2305 89
all 2306
imp 2307 89
imp 2090 1268
imp 1000 2309
imp 2308 2310
spec 1277 5 1418
spec 2311 17 2312
mp 2304 2313 1418
mp 267 2314 1418
= 755 168
imp 2316 89
all 2317
imp 2318 89
imp 186 2090
imp 2319 2320
imp 108 2185
imp 2181 2322
all 2323
spec 125 6 1418
spec 2324 193 2325
spec 2321 17 2326
= 755 6
imp 2328 89
all 2329
imp 2330 89
imp 121 2331
spec 175 5 1418
spec 2332 1 2333
imp 2061 121
spec 2335 1 1418
mp 1366 2336 1418
mp 108 2334 2337
mp 173 2327 2338
= 7 127
imp 2340 89
all 2341
imp 2342 89
imp 2061 2343
spec 1307 17 1418
mp 1000 1418 1418
intro 2346
intro 2347
mp 1006 1418 2348
intro 2349
dne 2350
mp 1000 2345 2351
spec 2344 1 2352
mp 1366 2353 1418
mp 516 2339 2354
mp 830 2315 2355
mp 1007 2356 1418
mp 89 1418 2357
intro 2358
gen 2359
mp 2299 2300 2360
intro 2361
dne 2362
intro 2363
intro 2364
intro 2365
gen 2366
mp 1376 2297 2367
intro 2368
intro 2369
mp 1380 1418 2370
spec 1348 1 1418
mp 1261 2372 1418
mp 1268 2373 1418
imp 2250 108
all 2375
imp 2376 2082
imp 1261 2377
spec 2378 1 1418
= 51 1
imp 2380 89
imp 2381 1261
imp 345 2382
spec 210 51 1418
spec 2383 1 2384
= 0 1
imp 2386 89
imp 2387 345
imp 97 2388
spec 210 0 1418
spec 2389 1 2390
mp 97 2391 1835
= 17 0
imp 2393 89
spec 1332 1 1418
spec 1331 17 2395
= 64 17
spec 269 5 1418
* 5 17
= 2399 1
= 1 69
* 1 17
= 70 2402
spec 66 5 1418
spec 2403 1 2404
refl 59
law 2406
subst 2401 59 64 2405 2407
subst 2400 59 17 1418 2408
mp 2397 2398 2409
intro 2410
mp 271 2396 2411
= 0 17
imp 345 2387
spec 189 0 1418
spec 2414 17 2415
= 227 262
imp 2417 89
all 2418
imp 2419 89
imp 1261 345
imp 2420 2421
imp 108 345
imp 341 2423
all 2424
spec 125 51 1418
spec 2425 262 2426
spec 2422 17 2427
spec 102 51 1418
mp 2420 2428 2429
mp 1000 2430 1418
mp 586 2416 2431
refl 17
law 2433
subst 1001 17 0 1418 2434
mp 2413 2432 2435
intro 2436
mp 2394 2412 2437
refl 0
law 2439
subst 191 0 1 1418 2440
mp 191 2438 2441
intro 2442
mp 2387 2392 2443
mp 345 2385 2444
= 5 17
= 17 1
imp 2447 89
imp 2090 2448
spec 189 5 1418
spec 2449 17 2450
mp 830 2451 1418
= 70 17
refl 1
law 2454
subst 1090 1 51 1418 2455
spec 53 5 1418
subst 2453 51 1 2456 2457
subst 2401 59 5 2458 2407
subst 2447 59 17 1418 2459
mp 2446 2452 2460
intro 2461
refl 51
law 2463
subst 272 51 1 1418 2464
mp 272 2462 2465
intro 2466
mp 2381 2445 2467
mp 1261 2379 2468
= 1351 127
imp 2470 89
all 2471
imp 2472 89
* 112 112
+ 2474 1
= 2475 465
imp 2476 89
all 2477
imp 2478 89
imp 2479 2251
= 1351 605
imp 2481 89
all 2482
imp 2483 89
= 1211 605
imp 2485 89
all 2486
imp 2487 89
= 2130 1205
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
imp 2488 2493
imp 2494 89
imp 2495 108
imp 2484 2496
all 2497
spec 1370 112 1418
spec 2498 5 2499
spec 2480 1 2500
+ 449 1
= 2502 127
imp 2503 89
all 2504
imp 2505 89
= 1351 449
imp 2507 89
all 2508
imp 2509 89
* 127 112
= 2475 2511
imp 2512 89
all 2513
imp 2514 89
+ 2511 1
= 2516 5
imp 2517 89
all 2518
imp 2519 89
= 2475 5
imp 2521 89
all 2522
imp 2523 89
imp 2520 2524
imp 2515 2525
* 127 127
+ 2527 1
= 2528 17
imp 2529 89
all 2530
imp 2531 89
= 2528 5
imp 2533 89
all 2534
imp 2535 89
imp 108 2536
imp 2532 2537
all 2538
spec 125 440 1418
spec 2539 69 2540
spec 2526 112 2541
= 25 17
imp 2543 89
all 2544
imp 2545 89
= 113 127
imp 2547 89
all 2548
imp 2549 89
* 127 5
= 2475 2551
imp 2552 89
all 2553
imp 2554 89
imp 121 2555
imp 2550 2556
= 128 465
imp 2558 89
all 2559
imp 2560 89
* 465 5
= 147 2562
imp 2563 89
all 2564
imp 2565 89
imp 108 2566
imp 2561 2567
all 2568
+ 465 1
= 2570 112
imp 2571 89
all 2572
imp 2573 89
* 465 17
+ 2575 1
= 2576 148
imp 2577 89
all 2578
imp 2579 89
imp 108 2580
imp 2574 2581
all 2582
all 2583
spec 157 5 1418
spec 2584 17 2585
spec 2569 5 2586
spec 2557 5 2587
imp 117 89
imp 725 89
imp 2590 464
spec 206 17 1418
spec 2591 5 2592
mp 2589 2593 1418
mp 476 2588 2594
spec 92 5 1418
mp 2546 2595 2596
mp 2510 2542 2597
= 69 112
= 449 1
imp 2600 2520
spec 110 69 1418
spec 2601 112 2602
mp 2599 2603 1418
mp 2506 2598 2604
mp 2473 2501 2605
mp 2061 2606 1418
intro 2607
gen 2608
mp 2063 2469 2609
mp 271 2610 2411
mp 89 1418 2611
intro 2612
all 2335
spec 2378 5 1418
mp 267 2615 1418
= 2475 127
imp 2617 89
all 2618
imp 2619 89
= 2528 465
imp 2621 89
all 2622
imp 2623 89
imp 2250 725
imp 2624 2625
spec 2498 17 2499
spec 2626 1 2627
= 2475 449
imp 2629 89
all 2630
imp 2631 89
= 2528 2511
imp 2633 89
all 2634
imp 2635 89
imp 2520 2536
imp 2636 2637
* 465 465
+ 2639 1
= 2640 17
imp 2641 89
all 2642
imp 2643 89
= 2640 5
imp 2645 89
all 2646
imp 2647 89
imp 108 2648
imp 2644 2649
all 2650
spec 125 1350 1418
spec 2651 69 2652
spec 2638 112 2653
= 113 112
imp 2655 89
all 2656
imp 2657 89
= 128 127
imp 2659 89
all 2660
imp 2661 89
= 2528 2551
imp 2663 89
all 2664
imp 2665 89
imp 725 2666
imp 2662 2667
= 2570 465
imp 2669 89
all 2670
imp 2671 89
= 2576 2562
imp 2673 89
all 2674
imp 2675 89
imp 108 2676
imp 2672 2677
all 2678
+ 605 1
= 2680 112
imp 2681 89
all 2682
imp 2683 89
* 605 17
+ 2685 1
= 2686 148
imp 2687 89
all 2688
imp 2689 89
imp 108 2690
imp 2684 2691
all 2692
all 2693
spec 157 17 1418
spec 2694 17 2695
spec 2679 17 2696
spec 2668 5 2697
spec 92 17 1418
mp 2658 2698 2699
mp 117 2700 1418
mp 2632 2654 2701
mp 2506 2702 2604
mp 2620 2628 2703
mp 2061 2704 1418
intro 2705
gen 2706
mp 2614 2616 2707
mp 2304 2708 1418
mp 89 1418 2709
intro 2710
mp 200 2613 2711
intro 2712
dne 2713
mp 89 1418 2714
intro 2715
gen 2716
mp 383 1418 2717
intro 2718
dne 2719
intro 2720
mp 219 1418 1418
intro 2722
intro 2723
mp 1339 1418 2724
intro 2725
dne 2726
mp 219 2721 2727
intro 2728
mp 1339 1418 2293
intro 2730
dne 2731
mp 1261 2729 2732
intro 2733
mp 1340 1418 1418
intro 2735
intro 2736
mp 1342 1418 2737
intro 2738
dne 2739
mp 1340 2734 2740
intro 2741
mp 384 1418 1418
intro 2743
intro 2744
mp 1342 1418 2745
intro 2746
dne 2747
mp 384 2742 2748
intro 2749
mp 1343 2750 1418
mp 89 1418 2751
intro 2752
gen 2753
mp 1345 2374 2754
intro 2755
dne 2756
intro 2757
dne 2758
intro 2759
mp 1376 1418 1418
intro 2761
intro 2762
mp 1378 1418 2763
intro 2764
dne 2765
mp 1376 2760 2766
intro 2767
mp 1378 1418 2293
intro 2769
dne 2770
mp 1261 2768 2771
intro 2772
mp 1379 2773 1418
intro 2774
mp 1381 2371 2775
intro 2776
gen 2777
mp 1385 2290 2778
intro 2779
spec 225 1 1418
spec 224 5 2781
= 755 112
imp 2783 89
all 2784
imp 2785 89
spec 181 17 1418
+ 1205 1
= 2788 112
imp 2789 89
all 2790
imp 2791 89
= 652 2142
imp 2793 89
all 2794
imp 2795 89
+ 2142 1
= 2797 5
imp 2798 89
all 2799
imp 2800 89
imp 2801 2185
imp 2796 2802
* 193 193
spec 2235 2804 2236
spec 2803 17 2805
mp 1363 1418 1418
intro 2807
intro 2808
mp 1365 1418 2809
intro 2810
dne 2811
mp 1363 2806 2812
= 2788 1350
imp 2814 89
all 2815
imp 2816 89
= 2797 2474
imp 2818 89
all 2819
imp 2820 89
imp 2524 2801
imp 2821 2822
= 2104 17
imp 2824 89
all 2825
imp 2826 89
= 2104 5
imp 2828 89
all 2829
imp 2830 89
imp 108 2831
imp 2827 2832
all 2833
spec 125 2804 1418
spec 2834 440 2835
spec 2823 17 2836
= 2797 148
imp 2838 89
all 2839
imp 2840 89
imp 186 2841
imp 830 2842
= 755 127
imp 2844 89
all 2845
imp 2846 89
* 399 17
+ 2848 1
= 2849 2551
imp 2850 89
all 2851
imp 2852 89
imp 108 2853
imp 2847 2854
all 2855
* 651 17
+ 2857 1
= 2858 148
imp 2859 89
all 2860
imp 2861 89
imp 108 2862
imp 1282 2863
all 2864
all 2865
spec 157 193 1418
spec 2866 5 2867
spec 2856 193 2868
spec 2843 5 2869
mp 219 2870 1418
mp 219 2871 1418
mp 2817 2837 2872
mp 1355 2873 1418
mp 2792 2813 2874
mp 2786 2787 2875
intro 2876
mp 1338 2782 2877
intro 2878
intro 2879
gen 2880
gen 2881
gen 2882
mp 1371 2780 2883
intro 2884
spec 1320 1 1418
mp 1261 2886 1418
mp 1268 2887 1418
imp 516 89
imp 1261 2889
imp 2890 89
imp 2891 89
imp 271 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
spec 2895 1 1418
spec 1331 5 2395
mp 384 2899 1418
= 0 5
spec 2414 5 2415
spec 2422 5 2427
mp 2420 2903 2429
mp 267 2904 1418
mp 341 2902 2905
refl 5
law 2907
subst 274 5 0 1418 2908
mp 2901 2906 2909
intro 2910
mp 1329 2900 2911
mp 191 2912 2441
intro 2913
mp 2387 2392 2914
mp 345 2385 2915
mp 272 1418 2465
intro 2917
mp 2381 2916 2918
mp 1261 1418 2919
spec 210 1 1418
spec 209 5 2921
spec 1336 1 1418
spec 1335 5 2923
mp 384 2924 1418
mp 1329 2925 2911
mp 204 2922 2926
mp 1309 2927 1418
mp 219 2920 2928
intro 2929
mp 1340 2743 2930
intro 2931
mp 1343 2898 2932
intro 2933
intro 2934
mp 1309 1418 1418
intro 2936
intro 2937
mp 1311 1418 2938
intro 2939
dne 2940
mp 1309 2935 2941
intro 2942
mp 273 1418 1418
intro 2944
intro 2945
mp 1311 1418 2946
intro 2947
dne 2948
mp 273 2943 2949
intro 2950
mp 1312 1418 1418
intro 2952
intro 2953
mp 1314 1418 2954
intro 2955
dne 2956
mp 1312 2951 2957
intro 2958
mp 1314 1418 2745
intro 2960
dne 2961
mp 384 2959 2962
intro 2963
mp 1315 2964 1418
mp 2897 1418 2965
intro 2966
gen 2967
mp 1317 2888 2968
intro 2969
dne 2970
intro 2971
intro 2972
gen 2973
mp 1349 2885 2974
intro 2975
+ 148 1
= 2977 17
imp 2978 89
all 2979
imp 2980 89
= 113 148
imp 2982 89
all 2983
imp 2984 89
= 128 146
imp 2986 89
all 2987
imp 2988 89
= 147 5
imp 2990 89
all 2991
imp 2992 89
imp 2993 725
imp 2989 2994
= 2570 17
imp 2996 89
all 2997
imp 2998 89
= 2570 5
imp 3000 89
all 3001
imp 3002 89
imp 108 3003
imp 2999 3004
all 3005
spec 125 17 1418
spec 3006 70 3007
spec 2995 5 3008
= 128 2551
imp 3010 89
all 3011
imp 3012 89
imp 345 3013
spec 375 17 1418
spec 3014 1 3015
mp 191 1418 2441
intro 3017
mp 2387 2392 3018
mp 345 3016 3019
mp 2985 3009 3020
= 148 1
imp 3022 2993
spec 110 70 1418
spec 3023 5 3024
mp 1252 3025 1418
mp 2981 3021 3026
intro 3027
* 17 0
mul0 17
law 3030
= 148 354
refl 70
law 3033
subst 3032 1 0 1418 3034
subst 3022 3029 0 3031 3035
= 1 148
subst 3037 70 5 1418 3034
subst 2447 70 0 3036 3038
mp 1328 1418 3039
intro 3040
mp 192 3028 3041
mp 117 1418 3042
intro 3043
gen 3044
mp 1254 1418 3045
intro 3046
dne 3047
intro 3048
intro 3049
gen 3050
gen 3051
mp 1337 2976 3052
intro 3053
spec 1326 1 1418
subst 384 5 0 1418 1418
mp 1325 3055 3056
mp 191 1418 3057
intro 3058
intro 3059
intro 3060
gen 3061
gen 3062
mp 1333 3054 3063
intro 3064
spec 49 1 1418
* 0 5
= 1 3067
refl 48
law 3069
subst 3068 48 5 1418 3070
subst 2447 48 0 3066 3071
mp 1328 1418 3072
intro 3073
gen 3074
mp 1324 1418 3075
intro 3076
dne 3077
intro 3078
gen 3079
mp 1327 3065 3080
intro 3081
imp 274 89
imp 3083 89
imp 273 3084
imp 3085 89
imp 3086 89
imp 271 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
spec 3090 1 1418
mp 1309 2944 1418
intro 3094
mp 1312 2743 3095
intro 3096
mp 1315 3093 3097
intro 3098
mp 3092 1418 3099
intro 3100
dne 3101
intro 3102
intro 3103
gen 3104
mp 1264 2291 3105
intro 3106
mp 1267 1418 3107
intro 3108
dne 3109
intro 3110
intro 3111
gen 3112
mp 1321 3082 3113
intro 3114
imp 1366 516
imp 1000 3116
spec 1304 5 1418
spec 3117 1 3118
mp 267 3119 1418
mp 1230 3120 1418
intro 3121
gen 3122
intro 3123
gen 3124
mp 1308 3115 3125
intro 3126
imp 388 516
spec 221 5 1418
spec 3128 1 3129
= 169 17
imp 3131 89
all 3132
imp 3133 89
spec 181 5 1418
= 1351 17
imp 3136 89
all 3137
imp 3138 89
= 169 1350
imp 3140 89
all 3141
imp 3142 89
= 755 2474
imp 3144 89
all 3145
imp 3146 89
imp 2524 2090
imp 3147 3148
spec 2324 440 2325
spec 3149 5 3150
spec 1300 5 1418
mp 267 3152 1418
mp 3143 3151 3153
= 1351 440
imp 3155 89
all 3156
imp 3157 89
= 2475 1350
imp 3159 89
all 3160
imp 3161 89
imp 2158 2524
imp 3162 3163
spec 2539 2174 2540
spec 3164 5 3165
= 2475 69
imp 3167 89
all 3168
imp 3169 89
imp 121 3170
imp 117 3171
spec 2584 1 2585
spec 155 5 3173
spec 3172 1 3174
mp 108 3175 1418
mp 108 3176 1418
mp 3158 3166 3177
mp 1223 1418 1418
intro 3179
intro 3180
mp 1229 1418 3181
intro 3182
dne 3183
mp 1223 3178 3184
mp 3139 3154 3185
mp 3134 3135 3186
intro 3187
mp 200 3130 3188
intro 3189
intro 3190
gen 3191
gen 3192
mp 1305 3127 3193
intro 3194
+ 229 1
= 3196 440
imp 3197 89
all 3198
imp 3199 89
= 7 229
imp 3201 89
all 3202
imp 3203 89
* 51 17
s 3205
= 169 3206
imp 3207 89
all 3208
imp 3209 89
+ 3206 1
= 3211 5
imp 3212 89
all 3213
imp 3214 89
imp 3215 186
imp 3210 3216
imp 108 2090
imp 2226 3218
all 3219
s 55
spec 125 193 1418
spec 3220 3221 3222
spec 3217 2174 3223
= 193 3221
= 6 1
imp 3226 186
spec 110 193 1418
spec 3227 3221 3228
= 1 229
= 229 1
spec 15 1 1418
spec 14 51 3232
+ 5 51
= 1 3234
= 3234 1
s 1896
+ 5 0
s 3238
= 3239 193
add0 1
law 3241
refl 3237
law 3243
subst 3240 1896 1 3242 3244
addS 1 0
law 3246
subst 3236 3237 193 3245 3247
refl 2008
law 3249
subst 3235 2008 193 3248 3250
= 229 193
spec 56 1 1418
refl 3221
law 3254
subst 3252 55 1 3253 3255
subst 3231 193 2008 3251 3256
subst 3231 2008 227 3233 3257
subst 3230 3221 227 3258 3255
subst 3226 2008 227 3233 3251
subst 3226 227 3221 3259 3260
mp 3225 3229 3261
mp 3204 3224 3262
= 3211 1350
imp 3264 89
all 3265
imp 3266 89
imp 2158 3215
imp 3267 3268
* 51 112
s 3270
+ 3271 1
= 3272 17
imp 3273 89
all 3274
imp 3275 89
= 3272 5
imp 3277 89
all 3278
imp 3279 89
imp 108 3280
imp 3276 3281
all 3282
spec 125 3221 1418
spec 3283 2174 3284
spec 3269 2174 3285
= 3211 69
imp 3287 89
all 3288
imp 3289 89
imp 108 3290
imp 341 3291
imp 267 3292
= 3211 148
imp 3294 89
all 3295
imp 3296 89
imp 108 3297
imp 341 3298
imp 1000 3299
all 3300
all 3301
spec 1294 51 1418
spec 3302 1 3303
spec 3301 1 3304
spec 3293 1 3305
mp 1261 3306 1418
spec 2422 1 2427
mp 2420 3308 2429
mp 1261 3309 1418
mp 345 3307 3310
spec 92 1 1418
mp 92 3311 3312
mp 3200 3286 3313
= 2174 2174
= 440 1
imp 3316 2158
spec 110 2174 1418
spec 3317 2174 3318
refl 2174
law 3320
mp 3315 3319 3321
mp 1215 3314 3322
mp 3200 3263 3323
intro 3324
gen 3325
mp 1301 3195 3326
intro 3327
= 1284 2857
imp 3329 89
all 3330
imp 3331 89
* 465 112
s 3333
+ 3334 1
* 653 112
= 3335 3336
imp 3337 89
all 3338
imp 3339 89
+ 3336 1
= 3341 5
imp 3342 89
all 3343
imp 3344 89
= 3335 5
imp 3346 89
all 3347
imp 3348 89
imp 3345 3349
imp 3340 3350
* 605 127
s 3352
+ 3353 1
= 3354 17
imp 3355 89
all 3356
imp 3357 89
= 3354 5
imp 3359 89
all 3360
imp 3361 89
imp 108 3362
imp 3358 3363
all 3364
* 399 5
s 148
spec 125 3367 1418
spec 3365 3366 3368
spec 3351 70 3369
+ 146 51
+ 3371 1
= 3372 2857
imp 3373 89
all 3374
imp 3375 89
= 1284 3371
imp 3377 89
all 3378
imp 3379 89
+ 3333 51
= 3335 3381
imp 3382 89
all 3383
imp 3384 89
+ 3381 1
= 3386 5
imp 3387 89
all 3388
imp 3389 89
imp 3390 3349
imp 3385 3391
+ 148 51
spec 3365 3393 3368
spec 3392 3366 3394
= 3367 3393
= 1283 1
imp 3397 3349
spec 110 3367 1418
spec 3398 3393 3399
* 5 112
+ 51 3401
= 1 3371
= 3371 1
+ 3401 51
* 17 127
+ 3406 1
+ 1 3406
= 3407 3408
spec 15 3401 1418
spec 3409 51 3410
= 3371 2008
* 127 1
* 1 127
= 3413 3414
spec 66 112 1418
spec 3415 5 3416
refl 3393
law 3418
subst 3412 148 3401 3417 3419
subst 3404 3405 3402 3411 3420
subst 3403 3393 3402 3421 3419
s 3401
+ 3406 51
= 1 3424
= 3424 1
+ 3401 0
s 3427
+ 3406 0
s 3429
= 3430 193
add0 3401
law 3432
refl 3428
law 3434
subst 3431 3427 3401 3433 3435
addS 3401 0
law 3437
subst 3426 3428 3423 3436 3438
refl 3405
law 3440
subst 3425 3405 3423 3439 3441
= 1283 193
refl 3367
law 3444
subst 3443 148 3401 3417 3445
subst 3397 3423 3405 3442 3446
subst 3397 3405 3402 3411 3447
subst 3397 3402 3393 3422 3448
mp 3396 3400 3449
mp 3380 3395 3450
+ 146 17
+ 3452 1
= 3453 2857
imp 3454 89
all 3455
imp 3456 89
= 3372 3452
imp 3458 89
all 3459
imp 3460 89
+ 3333 112
= 3386 3462
imp 3463 89
all 3464
imp 3465 89
+ 3462 1
= 3467 5
imp 3468 89
all 3469
imp 3470 89
imp 3471 3390
imp 3466 3472
+ 3352 51
+ 3474 1
= 3475 17
imp 3476 89
all 3477
imp 3478 89
= 3475 5
imp 3480 89
all 3481
imp 3482 89
imp 108 3483
imp 3479 3484
all 3485
+ 148 5
spec 125 3393 1418
spec 3486 3487 3488
spec 3473 3366 3489
= 147 146
imp 3491 89
all 3492
imp 3493 89
+ 3333 1
= 3495 3333
imp 3496 89
all 3497
imp 3498 89
+ 3333 5
= 3386 3500
imp 3501 89
all 3502
imp 3503 89
imp 345 3504
imp 3499 3505
+ 3352 1
= 3507 3352
imp 3508 89
all 3509
imp 3510 89
+ 3352 17
+ 3512 1
+ 3352 5
= 3513 3514
imp 3515 89
all 3516
imp 3517 89
imp 108 3518
imp 3511 3519
all 3520
* 612 465
+ 3522 1
= 3523 112
imp 3524 89
all 3525
imp 3526 89
+ 3522 17
+ 3528 1
= 3529 135
imp 3530 89
all 3531
imp 3532 89
imp 108 3533
imp 3527 3534
all 3535
all 3536
spec 144 148 1418
spec 3537 148 3538
spec 3521 51 3539
spec 3506 5 3540
spec 92 148 1418
mp 3494 3541 3542
mp 341 3543 1418
mp 3461 3490 3544
= 3487 3366
= 3452 1
imp 3547 3471
spec 110 3487 1418
spec 3548 3366 3549
+ 5 3401
= 1 2857
= 2857 1
+ 51 112
* 3554 5
+ 51 127
* 3556 17
= 3557 1
+ 228 148
+ 3205 146
= 3560 1
+ 5 148
+ 17 146
= 3563 25
refl 3562
law 3565
subst 3564 148 3401 3417 3566
+ 1 146
= 3560 3568
spec 56 5 1418
refl 3559
law 3571
subst 3569 228 5 3570 3572
subst 3561 3562 3551 3567 3573
* 3556 1
+ 55 3413
= 3575 3576
spec 1974 112 1975
spec 3577 5 3578
subst 3558 3559 3551 3574 3579
= 2857 2402
= 651 1
+ 112 51
+ 1 127
= 128 3584
spec 15 112 1418
spec 3585 51 3586
+ 127 51
= 1 3588
= 3588 1
+ 112 0
s 3591
+ 127 0
s 3593
= 3594 193
add0 112
law 3596
refl 3592
law 3598
subst 3595 3591 112 3597 3599
addS 112 0
law 3601
subst 3590 3592 399 3600 3602
refl 3583
law 3604
subst 3589 3583 399 3603 3605
subst 3582 3583 3554 3587 3606
refl 3366
law 3608
subst 3581 399 3554 3607 3609
subst 3553 3555 3551 3580 3610
subst 3552 3366 3551 3611 3609
+ 3401 5
spec 3409 5 3410
= 3452 42
refl 3487
law 3616
subst 3615 148 3401 3417 3617
subst 3547 3613 3551 3614 3618
subst 3547 3551 3366 3612 3619
mp 3546 3550 3620
mp 3457 3545 3621
mp 3376 3451 3622
mp 3332 3370 3623
= 2113 127
imp 3625 89
all 3626
imp 3627 89
= 3341 2551
imp 3629 89
all 3630
imp 3631 89
imp 121 3632
imp 3628 3633
= 2130 465
imp 3635 89
all 3636
imp 3637 89
= 2210 2562
imp 3639 89
all 3640
imp 3641 89
imp 108 3642
imp 3638 3643
all 3644
+ 1052 1
= 3646 112
imp 3647 89
all 3648
imp 3649 89
* 1052 17
+ 3651 1
= 3652 148
imp 3653 89
all 3654
imp 3655 89
imp 108 3656
imp 3650 3657
all 3658
all 3659
spec 157 399 1418
spec 3660 17 3661
spec 3645 5 3662
spec 3634 1 3663
mp 1282 3664 1418
mp 108 3665 1418
mp 2862 3624 3666
intro 3667
intro 3668
intro 3669
gen 3670
gen 3671
gen 3672
gen 3673
mp 1295 3328 3674
intro 3675
= 17 51
imp 3677 89
imp 2448 1268
imp 3678 3679
imp 2308 3680
spec 1272 5 1418
spec 3681 1 3682
mp 1255 3683 1418
= 51 5
imp 1261 2381
spec 189 51 1418
spec 3686 5 3687
mp 267 3688 1418
subst 274 5 51 1418 2908
mp 3685 3689 3690
intro 3691
mp 1257 3684 3692
spec 2449 1 2450
mp 186 3694 1418
mp 187 3693 3695
intro 3696
intro 3697
intro 3698
gen 3699
gen 3700
mp 1278 3676 3701
intro 3702
mp 1264 1418 1418
intro 3704
intro 3705
mp 1266 1418 3706
intro 3707
dne 3708
spec 1263 5 3709
mp 1255 3710 1418
mp 1257 3711 1418
mp 104 1418 3712
intro 3713
intro 3714
intro 3715
intro 3716
gen 3717
gen 3718
mp 1273 3703 3719
intro 3720
= 1211 168
imp 3722 89
all 3723
imp 3724 89
+ 283 1
= 3726 1205
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 3725 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 1250 3736
all 3737
= 1211 0
imp 3739 89
all 3740
imp 3741 89
= 227 1205
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3742 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
ind 1250
spec 3750 0 1418
mp 1202 3754 1418
intro 3755
mp 3752 3753 3756
= 1211 651
imp 3758 89
all 3759
imp 3760 89
+ 871 1
= 3762 1205
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
imp 3761 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 1366 3772
spec 1246 5 1418
spec 3773 1 3774
mp 1230 3775 1418
mp 1244 1418 3776
intro 3777
gen 3778
mp 1249 1418 3779
intro 3780
dne 3781
intro 3782
gen 3783
mp 3738 3757 3784
mp 1251 3721 3785
intro 3786
= 2788 168
imp 3788 89
all 3789
imp 3790 89
* 281 281
= 3726 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
imp 3791 3797
imp 3798 89
spec 1242 193 1418
* 283 283
= 7 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
imp 2801 3806
imp 3807 89
= 8 2142
imp 3809 89
all 3810
imp 3811 89
= 1205 1
imp 3812 3813
imp 2801 3814
spec 214 2804 1418
spec 3815 6 3816
= 904 5
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
= 8 399
imp 3823 89
all 3824
imp 3825 89
imp 3822 3826
spec 225 6 1418
spec 3827 2804 3828
mp 3731 3829 1418
mp 3791 3817 3830
mp 1227 1418 1418
intro 3832
intro 3833
mp 1229 1418 3834
intro 3835
dne 3836
mp 1227 3831 3837
spec 1218 193 1418
subst 3808 2804 6 3838 3839
mp 3799 3800 3840
intro 3841
mp 1244 1418 3842
intro 3843
spec 1242 1 1418
= 25 168
imp 3846 89
all 3847
imp 3848 89
imp 121 2158
imp 1355 3850
= 2475 17
imp 3852 89
all 3853
imp 3854 89
imp 108 2524
imp 3855 3856
all 3857
spec 125 2174 1418
spec 3858 5 3859
spec 3851 6 3860
mp 1223 3861 3184
spec 102 5 1418
mp 3849 3862 3863
mp 3725 1418 3864
mp 3730 3865 1418
intro 3866
mp 3733 3845 3867
intro 3868
mp 1244 1418 3869
intro 3870
mp 3731 3844 3871
intro 3872
dne 3873
intro 3874
gen 3875
gen 3876
mp 1247 3787 3877
intro 3878
spec 92 2174 1418
mp 1215 1418 3880
spec 1209 1 1418
mp 1209 3881 3882
intro 3883
gen 3884
mp 1219 3879 3885
intro 3886
s 2174
+ 1 1
+ 3888 3889
= 3890 2804
spec 1207 3889 1418
+ 5 5
+ 1203 3893
= 3894 1
+ 1 2174
+ 1 3896
+ 51 3897
= 1 1205
* 227 227
* 1920 1920
= 3901 1
+ 227 3896
spec 1924 1 1925
spec 1923 3896 3904
* 1 227
+ 1948 3906
* 51 1920
* 5 1920
+ 3908 3909
= 3910 1
+ 227 3906
+ 1920 3909
= 3913 1921
= 3909 1
+ 52 2174
* 5 51
+ 3917 440
+ 1 440
= 3918 3919
spec 53 1 1418
refl 3916
law 3922
subst 3920 52 1 3921 3923
* 5 227
+ 3917 59
= 3925 3926
spec 74 1 1418
spec 73 51 3928
spec 3927 1 3929
subst 3915 3916 3896 3924 3930
refl 3912
law 3932
subst 3914 3906 3896 3931 3933
+ 1 3909
= 3910 3935
= 3908 1
+ 1195 228
= 3938 1
+ 51 55
+ 51 228
= 3941 227
refl 3940
law 3943
subst 3942 55 1 3253 3944
+ 1 228
= 3938 3946
refl 1949
law 3948
subst 3947 1195 51 1938 3949
subst 3939 3940 227 3945 3950
spec 1950 1 1956
subst 3937 1949 227 3951 3952
refl 3907
law 3954
subst 3936 1948 227 3953 3955
subst 3911 3912 3903 3934 3956
spec 1974 1 1975
spec 1973 227 3958
subst 3902 3907 3903 3957 3959
subst 3902 3903 3898 3905 3960
* 227 193
* 1920 6
= 3963 1971
refl 3962
law 3965
subst 3964 193 227 3260 3966
* 1 6
= 1205 3968
refl 2804
law 3970
subst 3969 193 227 3260 3971
subst 3813 3962 3900 3967 3972
subst 3813 3900 3898 3961 3973
subst 3899 2804 3898 3974 3971
+ 51 2174
+ 3976 3889
+ 51 440
+ 3978 3893
= 3979 1
+ 2174 3889
+ 51 3981
+ 440 3893
+ 51 3983
= 3984 227
= 3983 1
+ 2174 1
+ 1 3987
+ 440 5
+ 5 3989
= 3990 8
= 1211 3919
spec 15 2174 1418
spec 3992 1 3993
refl 3988
law 3995
subst 3991 3987 3896 3994 3996
+ 440 8
+ 5 1211
= 3998 3999
+ 1350 8
+ 5 1351
= 4001 4002
all 4003
spec 34 2174 1418
spec 4004 1 4005
spec 4000 1 4006
subst 3986 3988 3897 3997 4007
refl 3982
law 4009
subst 3985 3981 3897 4008 4010
+ 3978 1
+ 51 1211
= 4012 4013
spec 1924 2174 1925
spec 4014 3889 4015
subst 3980 3982 3898 4011 4016
+ 1 3893
= 3894 4018
= 1203 1
+ 2174 51
spec 3992 51 3993
+ 440 51
= 1 4023
= 4023 1
+ 2174 0
s 4026
+ 440 0
s 4028
= 4029 193
add0 2174
law 4031
refl 4027
law 4033
subst 4030 4026 2174 4032 4034
addS 2174 0
law 4036
subst 4025 4027 3888 4035 4037
refl 4021
law 4039
subst 4024 4021 3888 4038 4040
subst 4020 4021 3976 4022 4041
refl 3890
law 4043
subst 4019 3888 3976 4042 4044
subst 3895 3977 3898 4017 4045
subst 3895 3898 2804 3975 4046
mp 3891 3892 4047
intro 4048
gen 4049
mp 1210 3887 4050
intro 4051
+ 1189 0
= 4053 0
spec 1192 0 1418
= 4053 1
+ 0 0
add0 0
law 4058
= 4053 1896
mul0 0
law 4061
refl 4053
law 4063
subst 4060 1189 0 4062 4064
subst 4056 4057 0 4059 4065
mp 4054 4055 4066
intro 4067
mp 1194 1418 4068
= 1876 1195
spec 1197 0 1418
= 1876 1
= 1 1195
refl 1195
law 4074
subst 4073 1195 51 1938 4075
subst 4072 51 1195 4076 1880
mp 4070 4071 4077
intro 4078
mp 1199 4069 4079
intro 4080
mp 1202 4052 4081
intro 4082
+ 813 465
= 169 4084
imp 4085 89
all 4086
imp 4087 89
imp 4088 317
all 4089
all 4090
+ 612 112
s 4092
* 4093 5
s 4094
= 652 4095
imp 4096 89
all 4097
imp 4098 89
* 1 4095
+ 4100 127
= 17 4101
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
imp 4099 4106
imp 4107 89
imp 4108 89
imp 4091 4109
imp 4110 89
imp 4111 89
imp 242 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
= 2113 1797
imp 4121 89
all 4122
imp 4123 89
+ 1802 465
= 17 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4124 4130
imp 4131 89
imp 4132 89
imp 1795 4133
imp 4134 89
imp 4135 89
imp 242 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
v n10
= 169 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 317
all 4150
all 4151
s 780
* 4153 5
s 4154
= 2130 4155
imp 4156 89
all 4157
imp 4158 89
* 1 4155
+ 4160 605
= 17 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4159 4166
imp 4167 89
imp 4168 89
imp 4152 4169
imp 4170 89
imp 4171 89
imp 242 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
+ 4145 605
= 169 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 317
all 4186
all 4187
+ 780 127
s 4189
* 4190 5
s 4191
= 755 4192
imp 4193 89
all 4194
imp 4195 89
* 1 4192
+ 4197 112
= 17 4198
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
imp 4196 4203
imp 4204 89
imp 4205 89
imp 4188 4206
imp 4207 89
imp 4208 89
imp 242 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 725
imp 4180 4218
v n11
= 169 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 317
all 4225
all 4226
s 813
* 4228 5
s 4229
= 652 4230
imp 4231 89
all 4232
imp 4233 89
* 1 4230
+ 4235 127
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4234 4241
imp 4242 89
imp 4243 89
imp 4227 4244
imp 4245 89
imp 4246 89
imp 242 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
+ 4220 612
= 169 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 317
all 4261
all 4262
s 4084
* 4264 5
s 4265
= 755 4266
imp 4267 89
all 4268
imp 4269 89
* 1 4266
+ 4271 112
= 17 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4270 4277
imp 4278 89
imp 4279 89
imp 4263 4280
imp 4281 89
imp 4282 89
imp 242 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 108
imp 4255 4292
all 4293
v n12
= 169 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 317
all 4300
all 4301
s 4145
* 4303 5
s 4304
= 652 4305
imp 4306 89
all 4307
imp 4308 89
* 1 4305
+ 4310 127
= 17 4311
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
imp 4309 4316
imp 4317 89
imp 4318 89
imp 4302 4319
imp 4320 89
imp 4321 89
imp 242 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
+ 4295 612
= 169 4331
imp 4332 89
all 4333
imp 4334 89
imp 4335 317
all 4336
all 4337
+ 4145 465
s 4339
* 4340 5
s 4341
= 755 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 112
= 17 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 89
imp 4338 4356
imp 4357 89
imp 4358 89
imp 242 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
imp 4367 108
imp 4330 4368
all 4369
all 4370
spec 1180 127 1418
spec 4371 1 4372
spec 4294 17 4373
spec 4219 5 4374
mp 4144 4375 1418
imp 604 317
all 4377
all 4378
s 3366
= 2113 4380
imp 4381 89
all 4382
imp 4383 89
* 1 4380
+ 4385 465
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4384 4391
imp 4392 89
imp 4393 89
imp 4379 4394
imp 4395 89
imp 4396 89
imp 242 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
= 1 568
refl 128
law 4407
subst 4406 128 112 1418 4408
subst 4405 112 128 4409 1418
mp 4120 4376 4410
mp 117 1418 4411
intro 4412
gen 4413
mp 131 1418 4414
intro 4415
dne 4416
intro 4417
intro 4418
gen 4419
gen 4420
intro 4421
gen 4422
gen 4423
mp 1188 4083 4424
intro 4425
+ 780 1052
= 169 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 317
all 4432
all 4433
+ 605 653
s 4435
* 4436 5
s 4437
= 755 4438
imp 4439 89
all 4440
imp 4441 89
* 1 4438
+ 4443 112
= 17 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
imp 4442 4449
imp 4450 89
imp 4451 89
imp 4434 4452
imp 4453 89
imp 4454 89
imp 242 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 108
imp 1138 4464
all 4465
all 4466
imp 1179 4467
all 4468
+ 612 0
= 169 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 317
all 4475
all 4476
+ 465 0
s 4478
* 4479 5
s 4480
= 755 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 112
= 17 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
imp 4494 89
imp 4477 4495
imp 4496 89
imp 4497 89
imp 242 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4506 108
imp 1046 4507
all 4508
all 4509
ind 1179
imp 2447 121
spec 110 5 1418
spec 4512 1 4513
= 2113 1113
imp 4515 89
all 4516
imp 4517 89
+ 1118 465
= 17 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4518 4524
imp 4525 89
imp 4526 89
imp 1111 4527
imp 4528 89
imp 4529 89
imp 242 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 1519 2447
imp 4538 4539
= 755 1797
imp 4541 89
all 4542
imp 4543 89
+ 1802 112
= 17 4545
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
imp 4544 4550
imp 4551 89
imp 4552 89
imp 1795 4553
imp 4554 89
imp 4555 89
imp 242 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
imp 4564 104
imp 1822 4565
all 4566
spec 1050 17 1418
spec 4567 5 4568
spec 4540 1 4569
mp 1046 4570 1418
= 652 4380
imp 4572 89
all 4573
imp 4574 89
+ 4385 127
= 17 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
imp 4575 4581
imp 4582 89
imp 4583 89
imp 4379 4584
imp 4585 89
imp 4586 89
imp 242 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
+ 17 0
add0 17
law 4597
subst 4595 4596 17 4598 1418
mp 996 4571 4599
mp 104 4514 4600
intro 4601
intro 4602
gen 4603
gen 4604
mp 4510 4511 4605
+ 813 780
= 169 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 317
all 4612
all 4613
+ 612 605
s 4615
* 4616 5
s 4617
= 755 4618
imp 4619 89
all 4620
imp 4621 89
* 1 4618
+ 4623 112
= 17 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
imp 4622 4629
imp 4630 89
imp 4631 89
imp 4614 4632
imp 4633 89
imp 4634 89
imp 242 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
+ 112 17
spec 935 4646 1418
= 128 17
imp 4648 89
all 4649
imp 4650 89
imp 108 725
imp 4651 4652
spec 3006 1 3007
spec 4653 5 4654
+ 4145 813
= 169 4656
imp 4657 89
all 4658
imp 4659 89
imp 4660 317
all 4661
all 4662
s 1139
* 4664 5
s 4665
= 755 4666
imp 4667 89
all 4668
imp 4669 89
* 1 4666
+ 4671 112
= 17 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
imp 4679 89
imp 4663 4680
imp 4681 89
imp 4682 89
imp 242 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 725
imp 4180 4692
+ 4220 4145
= 169 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 317
all 4699
all 4700
s 4607
* 4702 5
s 4703
= 755 4704
imp 4705 89
all 4706
imp 4707 89
* 1 4704
+ 4709 112
= 17 4710
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
imp 4708 4715
imp 4716 89
imp 4717 89
imp 4701 4718
imp 4719 89
imp 4720 89
imp 242 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 108
imp 4255 4730
all 4731
spec 4732 17 1418
spec 4693 1 4733
mp 4144 4734 1418
mp 4643 4735 1418
mp 121 4655 4736
= 169 4702
imp 4738 89
all 4739
imp 4740 89
imp 4741 317
all 4742
all 4743
s 4616
* 4745 5
s 4746
= 652 4747
imp 4748 89
all 4749
imp 4750 89
* 1 4747
+ 4752 127
= 17 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4751 4758
imp 4759 89
imp 4760 89
imp 4744 4761
imp 4762 89
imp 4763 89
imp 242 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
= 652 4666
imp 4773 89
all 4774
imp 4775 89
+ 4671 127
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
imp 4663 4785
imp 4786 89
imp 4787 89
imp 242 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
s 4656
= 169 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 317
all 4802
all 4803
s 4664
* 4805 5
s 4806
= 755 4807
imp 4808 89
all 4809
imp 4810 89
* 1 4807
+ 4812 112
= 17 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4811 4818
imp 4819 89
imp 4820 89
imp 4804 4821
imp 4822 89
imp 4823 89
imp 242 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 108
imp 4796 4833
= 652 4704
imp 4835 89
all 4836
imp 4837 89
+ 4709 127
= 17 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
imp 4701 4847
imp 4848 89
imp 4849 89
imp 242 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
s 4694
= 169 4859
imp 4860 89
all 4861
imp 4862 89
imp 4863 317
all 4864
all 4865
s 4702
* 4867 5
s 4868
= 755 4869
imp 4870 89
all 4871
imp 4872 89
* 1 4869
+ 4874 112
= 17 4875
imp 4876 89
all 4877
imp 4878 89
imp 4879 89
imp 4873 4880
imp 4881 89
imp 4882 89
imp 4866 4883
imp 4884 89
imp 4885 89
imp 242 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 108
imp 4858 4895
all 4896
+ 127 112
spec 1103 4898 1418
spec 4897 1 4899
spec 4834 5 4900
mp 4643 4901 1418
+ 127 399
s 4898
+ 465 651
= 4905 1
+ 112 127
+ 51 4907
+ 465 127
s 4909
= 1 4910
= 4910 1
+ 4907 51
+ 127 465
+ 4914 51
= 4915 1
+ 112 3556
+ 127 227
+ 51 128
= 4918 4919
+ 465 8
+ 5 2570
= 4921 4922
all 4923
spec 34 112 1418
spec 4924 51 4925
spec 4920 127 4926
+ 112 3588
+ 465 51
+ 127 4929
= 4930 128
+ 1 465
= 2570 4932
spec 15 127 1418
spec 4933 51 4934
refl 4928
law 4936
subst 4931 3588 3556 4935 4937
+ 4914 1
+ 127 2570
= 4939 4940
+ 568 1
= 4942 4921
all 4943
spec 23 112 1418
spec 4944 127 4945
spec 4941 51 4946
subst 4916 4928 4917 4938 4947
subst 4916 4917 4908 4927 4948
s 4907
= 1 4915
+ 4907 0
s 4952
+ 4914 0
s 4954
= 4955 193
add0 4907
law 4957
refl 4953
law 4959
subst 4956 4952 4907 4958 4960
addS 4907 0
law 4962
subst 4916 4953 4950 4961 4963
refl 4913
law 4965
subst 4951 4913 4950 4964 4966
= 4910 193
spec 4933 112 4934
refl 4904
law 4970
subst 4968 4898 4907 4969 4971
subst 4912 4950 4913 4967 4972
subst 4912 4913 4908 4949 4973
subst 4911 4904 4908 4974 4971
+ 127 3554
+ 465 3556
= 4977 1
+ 51 4898
+ 51 4909
= 4980 227
refl 4979
law 4982
subst 4981 4898 4907 4969 4983
+ 465 227
+ 51 2570
= 4985 4986
+ 605 8
+ 5 2680
= 4988 4989
all 4990
spec 34 127 1418
spec 4991 51 4992
spec 4987 112 4993
subst 4978 4979 4908 4984 4994
= 4905 2570
refl 4903
law 4997
subst 4996 399 3554 3607 4998
subst 4906 4976 4908 4995 4999
subst 4906 4908 4904 4975 5000
subst 4405 4903 4904 5001 1418
mp 4772 4902 5002
mp 204 4737 5003
mp 117 1418 5004
intro 5005
gen 5006
mp 4645 4647 5007
intro 5008
dne 5009
intro 5010
intro 5011
gen 5012
gen 5013
intro 5014
gen 5015
mp 4469 4606 5016
gen 5017
mp 1181 4426 5018
intro 5019
= 169 4153
imp 5021 89
all 5022
imp 5023 89
imp 5024 317
all 5025
all 5026
s 863
* 5028 5
s 5029
= 755 5030
imp 5031 89
all 5032
imp 5033 89
* 1 5030
+ 5035 112
= 17 5036
imp 5037 89
all 5038
imp 5039 89
imp 5040 89
imp 5034 5041
imp 5042 89
imp 5043 89
imp 5027 5044
imp 5045 89
imp 5046 89
imp 242 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
= 263 127
imp 5056 89
all 5057
imp 5058 89
= 1 127
imp 273 5060
imp 469 5061
all 5062
imp 5063 89
imp 5059 5064
imp 5065 89
= 1 168
imp 5066 5067
imp 5066 89
imp 5069 274
imp 5070 89
imp 5068 5071
imp 5072 89
imp 5055 5073
imp 4538 5074
= 169 4228
imp 5076 89
all 5077
imp 5078 89
imp 5079 317
all 5080
all 5081
s 1052
* 5083 5
s 5084
= 755 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 112
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
imp 5098 89
imp 5082 5099
imp 5100 89
imp 5101 89
imp 242 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
= 263 465
imp 5111 89
all 5112
imp 5113 89
= 59 605
imp 5115 89
all 5116
imp 5117 89
= 1 465
imp 273 5119
imp 5118 5120
all 5121
imp 5122 89
imp 5114 5123
imp 5124 89
imp 5125 1088
imp 5125 89
imp 5127 1090
imp 5128 89
imp 5126 5129
imp 5130 89
imp 5110 5131
imp 1822 5132
all 5133
spec 1098 17 1418
spec 5134 5 5135
spec 5075 1 5136
mp 1046 5137 1418
mp 1087 5138 1418
mp 1091 1418 1418
intro 5140
intro 5141
mp 1093 5139 5142
intro 5143
dne 5144
mp 1009 5145 1418
subst 1090 1 5 5146 2455
mp 104 4514 5147
mp 108 1418 5148
intro 5149
= 113 399
imp 5151 89
all 5152
imp 5153 89
imp 2090 121
imp 5154 5155
all 4653
spec 125 5 1418
spec 5157 6 5158
spec 5156 1 5159
mp 3849 5160 3863
= 168 1
imp 5162 2090
spec 110 6 1418
spec 5163 1 5164
mp 1089 1418 1418
intro 5166
intro 5167
mp 1093 5139 5168
intro 5169
dne 5170
mp 1007 5171 1418
subst 1090 1 6 5172 2455
mp 3226 5165 5173
mp 186 5161 5174
mp 108 1418 5175
intro 5176
mp 1009 5150 5177
intro 5178
dne 5179
intro 5180
intro 5181
gen 5182
gen 5183
gen 5184
mp 1104 5020 5185
intro 5186
= 3762 1062
imp 5188 89
all 5189
imp 5190 89
+ 1067 651
= 17 5192
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 5191 5197
imp 5198 89
imp 5199 89
imp 1059 5200
imp 5201 89
imp 5202 89
imp 242 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
= 652 5030
imp 5212 89
all 5213
imp 5214 89
+ 5035 127
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 5027 5224
imp 5225 89
imp 5226 89
imp 242 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5055 104
imp 5235 5236
= 652 5085
imp 5238 89
all 5239
imp 5240 89
+ 5090 127
= 17 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
imp 5249 89
imp 5082 5250
imp 5251 89
imp 5252 89
imp 242 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5110 104
imp 5261 5262
all 5263
spec 1050 168 1418
spec 5264 1 5265
spec 5237 6 5266
mp 1087 5267 1418
= 904 5030
imp 5269 89
all 5270
imp 5271 89
+ 5035 399
= 17 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
imp 5280 89
imp 5027 5281
imp 5282 89
imp 5283 89
imp 242 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5066 5292
imp 1519 5293
spec 931 17 1418
spec 5294 5 5295
mp 1046 5296 1418
mp 1007 5297 1418
mp 5211 5268 5298
intro 5299
mp 1089 1418 5300
= 652 1062
imp 5302 89
all 5303
imp 5304 89
+ 1067 127
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 89
imp 1059 5314
imp 5315 89
imp 5316 89
imp 242 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
spec 5237 5 5266
mp 1087 5326 1418
imp 5069 5055
imp 1519 5328
spec 901 17 1418
spec 5329 5 5330
mp 1046 5331 1418
mp 1009 5332 1418
mp 5325 5327 5333
intro 5334
mp 1091 5301 5335
intro 5336
intro 5337
intro 5338
gen 5339
gen 5340
gen 5341
mp 1099 5187 5342
intro 5343
imp 1087 104
imp 5325 5345
all 5346
all 5347
imp 1050 5348
all 5349
= 652 229
imp 5351 89
all 5352
imp 5353 89
+ 234 127
= 17 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5354 5360
imp 5361 89
imp 5362 89
imp 320 5363
imp 5364 89
imp 5365 89
imp 242 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
all 5372
imp 5373 89
imp 960 104
imp 5374 5375
all 5376
all 5377
ind 1050
spec 961 1 1418
mp 960 5380 1418
subst 1090 1 0 5381 2455
spec 961 5 1418
mp 5374 5383 1418
subst 2447 0 1 5382 5384
intro 5385
intro 5386
gen 5387
gen 5388
mp 5378 5379 5389
= 17 193
imp 5066 5391
imp 5069 2447
imp 5393 89
imp 5392 5394
imp 5395 89
imp 5396 89
imp 1519 5397
imp 5398 89
imp 5399 89
all 5400
imp 5125 194
imp 5127 104
imp 5403 89
imp 5402 5404
imp 5405 89
imp 5406 89
imp 4564 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5055 5412
spec 1021 17 1418
spec 5413 5 5414
mp 5325 5415 1418
imp 5125 5391
imp 5127 2447
imp 5418 89
imp 5417 5419
imp 5420 89
imp 5421 89
imp 4564 5422
imp 5423 89
imp 5424 89
all 5425
= 755 4155
imp 5427 89
all 5428
imp 5429 89
+ 4160 112
= 17 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5430 5436
imp 5437 89
imp 5438 89
imp 4152 5439
imp 5440 89
imp 5441 89
imp 242 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
= 263 605
imp 5451 89
all 5452
imp 5453 89
= 59 612
imp 5455 89
all 5456
imp 5457 89
= 1 605
imp 273 5459
imp 5458 5460
all 5461
imp 5462 89
imp 5454 5463
imp 5464 89
imp 5465 194
imp 5465 89
imp 5467 104
imp 5468 89
imp 5466 5469
imp 5470 89
imp 5471 89
imp 5450 5472
imp 5473 89
imp 5474 89
all 5475
imp 5476 89
imp 5110 5477
spec 1021 112 1418
spec 5478 5 5479
mp 5235 5480 1418
= 112 17
= 127 1
mp 5418 1418 1418
intro 5484
intro 5485
mp 5420 1418 5486
intro 5487
dne 5488
mp 5127 5489 1418
subst 1001 17 1 5490 2434
= 2113 4155
imp 5492 89
all 5493
imp 5494 89
+ 4160 465
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
imp 5503 89
imp 4152 5504
imp 5505 89
imp 5506 89
imp 242 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5450 2447
imp 5515 5516
= 755 4230
imp 5518 89
all 5519
imp 5520 89
+ 4235 112
= 17 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
imp 5529 89
imp 4227 5530
imp 5531 89
imp 5532 89
imp 242 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 104
imp 4255 5542
all 5543
spec 5544 5 1418
spec 5517 1 5545
mp 1822 5546 1418
mp 4564 5547 1418
subst 2447 1 17 5491 5548
= 112 6
imp 5125 5550
= 112 5
imp 5127 5552
imp 5553 89
imp 5551 5554
mp 5553 1418 1418
intro 5556
intro 5557
mp 5555 1418 5558
intro 5559
dne 5560
mp 5127 5561 1418
subst 5483 5 17 5549 5562
mp 5482 1418 5563
intro 5564
mp 5417 1418 1418
intro 5566
intro 5567
mp 5420 1418 5568
intro 5569
dne 5570
mp 5125 5571 1418
subst 1001 17 193 5572 2434
= 168 193
refl 6
law 5575
subst 5574 5 1 5548 5576
subst 5162 193 17 5573 5577
mp 5551 1418 1418
intro 5579
intro 5580
mp 5555 1418 5581
intro 5582
dne 5583
mp 5125 5584 1418
subst 5483 6 17 5578 5585
mp 5482 1418 5586
intro 5587
mp 5127 5565 5588
intro 5589
dne 5590
intro 5591
mp 5421 1418 1418
intro 5593
intro 5594
mp 5423 1418 5595
intro 5596
dne 5597
mp 5421 5592 5598
intro 5599
mp 4564 1418 1418
intro 5601
intro 5602
mp 5423 1418 5603
intro 5604
dne 5605
mp 4564 5600 5606
intro 5607
mp 5424 5608 1418
mp 5482 1418 5609
intro 5610
gen 5611
mp 5426 5481 5612
intro 5613
dne 5614
intro 5615
mp 5396 1418 1418
intro 5617
intro 5618
mp 5398 1418 5619
intro 5620
dne 5621
mp 5396 5616 5622
intro 5623
mp 1519 1418 1418
intro 5625
intro 5626
mp 5398 1418 5627
intro 5628
dne 5629
mp 1519 5624 5630
intro 5631
mp 5399 5632 1418
mp 37 1418 5633
intro 5634
gen 5635
mp 5401 5416 5636
intro 5637
dne 5638
intro 5639
intro 5640
gen 5641
gen 5642
intro 5643
gen 5644
mp 5350 5390 5645
mp 1051 5344 5646
intro 5647
imp 5401 89
= 112 193
imp 5125 5650
= 112 1
imp 5127 5652
imp 5653 89
imp 5651 5654
imp 5655 89
imp 5656 89
imp 4564 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
s 2196
= 7 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 5
= 112 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
imp 5676 89
all 5677
= 465 254
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 252 5683
imp 5684 89
imp 5685 89
all 5686
imp 5687 89
all 5688
spec 436 5 1418
spec 5689 1 5690
spec 434 112 5691
= 127 193
imp 5465 5693
imp 5467 5483
imp 5695 89
imp 5694 5696
imp 5697 89
imp 5698 89
imp 5450 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
spec 5702 1 1418
= 127 235
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 233 5710
imp 5711 89
= 605 254
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 252 5717
imp 5718 89
= 605 291
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 289 5724
imp 5725 89
imp 280 5726
= 605 305
imp 5728 89
all 5729
imp 5730 89
imp 5731 89
imp 304 5732
imp 5733 89
imp 300 5734
imp 5735 89
imp 5727 5736
imp 5737 89
imp 5719 5738
imp 1108 5739
all 5740
all 5741
= 169 1113
imp 5743 89
all 5744
imp 5745 89
+ 1118 17
= 127 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5746 5752
imp 5753 89
imp 5754 89
imp 5742 5755
imp 5756 89
imp 5757 89
imp 5712 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
spec 4562 17 1418
= 227 3206
imp 5765 89
all 5766
imp 5767 89
* 1 3206
+ 5769 0
= 112 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5768 5775
imp 5776 89
* 283 127
s 5778
= 282 5779
imp 5780 89
all 5781
imp 5782 89
* 1 5779
+ 5784 6
= 465 5785
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
imp 5783 5790
imp 5791 89
imp 280 5792
= 7 5779
imp 5794 89
all 5795
imp 5796 89
+ 5784 5
= 465 5798
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 5797 5803
imp 5804 89
imp 300 5805
imp 5806 89
imp 5793 5807
imp 5808 89
imp 837 5809
imp 966 5810
all 5811
all 5812
imp 5813 5677
imp 5814 89
imp 5815 89
imp 5777 5816
imp 5817 89
spec 5761 5 1418
mp 5777 1418 1418
= 755 4153
imp 5821 89
all 5822
imp 5823 89
= 7 481
imp 5825 89
all 5826
imp 5827 89
* 1 481
+ 5829 5
= 605 5830
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 5828 5835
imp 5836 89
* 903 465
s 5838
= 282 5839
imp 5840 89
all 5841
imp 5842 89
* 1 5839
+ 5844 6
= 605 5845
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
imp 5843 5850
imp 5851 89
imp 1007 5852
= 7 5839
imp 5854 89
all 5855
imp 5856 89
+ 5844 5
= 605 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5857 5863
imp 5864 89
imp 1009 5865
imp 5866 89
imp 5853 5867
imp 5868 89
imp 5837 5869
imp 5824 5870
* 283 605
s 5872
= 282 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 6
= 612 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
imp 280 5886
= 7 5873
imp 5888 89
all 5889
imp 5890 89
+ 5878 5
= 612 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
imp 300 5899
imp 5900 89
imp 5887 5901
imp 5902 89
imp 621 5903
imp 5079 5904
all 5905
spec 5906 5 1418
spec 5871 1 5907
+ 612 1
= 5909 1052
imp 5910 89
all 5911
imp 5912 89
= 755 780
imp 5914 89
all 5915
imp 5916 89
+ 780 1
= 5918 5
imp 5919 89
all 5920
imp 5921 89
imp 5922 2090
imp 5917 5923
spec 2324 605 2325
spec 5924 863 5925
mp 966 5926 1418
spec 102 605 1418
mp 5913 5927 5928
mp 1056 5908 5929
mp 837 5930 1418
intro 5931
intro 5932
gen 5933
gen 5934
mp 5813 1418 5935
mp 5676 5936 1418
intro 5937
mp 5815 5820 5938
intro 5939
mp 5818 5819 5940
intro 5941
mp 5763 5764 5942
intro 5943
mp 4564 1418 5944
* 1060 17
s 5946
= 282 5947
imp 5948 89
all 5949
imp 5950 89
* 1 5947
+ 5952 6
= 112 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5951 5958
imp 5959 89
= 652 5947
imp 5961 89
all 5962
imp 5963 89
+ 5952 127
= 112 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5964 5970
imp 5971 89
* 5028 112
s 5973
= 2113 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 465
= 127 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
= 7 5974
imp 5988 89
all 5989
imp 5990 89
+ 5979 5
= 127 5992
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 5991 5997
imp 5998 89
imp 5999 5483
imp 5987 6000
* 5083 127
s 6002
= 169 6003
imp 6004 89
all 6005
imp 6006 89
* 1 6003
+ 6008 17
= 465 6009
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 6007 6014
imp 6015 89
= 7 6003
imp 6017 89
all 6018
imp 6019 89
+ 6008 5
= 465 6021
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
imp 6020 6026
imp 6027 89
imp 6028 104
imp 6016 6029
all 6030
= 169 481
imp 6032 89
all 6033
imp 6034 89
+ 5829 17
= 605 6036
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
imp 6035 6041
imp 6042 89
imp 5837 104
imp 6043 6044
all 6045
all 6046
= 612 555
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 553 6052
imp 6053 89
= 612 707
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 706 6059
imp 6060 89
imp 6061 104
imp 6054 6062
all 6063
all 6064
all 6065
spec 720 17 1418
spec 6066 5 6067
spec 6047 651 6068
spec 6031 112 6069
spec 6001 193 6070
mp 5972 6071 1418
imp 5125 5960
= 7 5947
imp 6074 89
all 6075
imp 6076 89
+ 5952 5
= 112 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
imp 5127 6085
imp 6086 89
imp 6073 6087
= 2113 653
imp 6089 89
all 6090
imp 6091 89
= 2130 863
imp 6093 89
all 6094
imp 6095 89
* 863 112
s 6097
= 7 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 5
= 127 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
= 282 5974
imp 6112 89
all 6113
imp 6114 89
+ 5979 6
= 127 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6115 6121
imp 6122 89
imp 5465 6123
imp 5467 5999
imp 6125 89
imp 6124 6126
imp 6127 89
imp 6111 6128
imp 6096 6129
imp 1056 5810
all 6131
spec 6132 127 1418
spec 6130 1 6133
spec 92 651 1418
mp 6092 6134 6135
mp 5676 6136 1418
mp 6073 1418 1418
intro 6138
intro 6139
mp 6088 6137 6140
intro 6141
dne 6142
mp 5125 6143 1418
mp 5960 6072 6144
intro 6145
mp 5651 1418 6146
spec 6001 1 6070
mp 5972 6148 1418
mp 6086 1418 1418
intro 6150
intro 6151
mp 6088 6137 6152
intro 6153
dne 6154
mp 5127 6155 1418
mp 6085 6149 6156
intro 6157
mp 5653 6147 6158
intro 6159
mp 5656 5945 6160
intro 6161
mp 5659 5705 6162
intro 6163
mp 5704 1418 6164
intro 6165
gen 6166
mp 5678 5692 6167
intro 6168
dne 6169
intro 6170
mp 886 1418 1418
intro 6172
intro 6173
mp 888 1418 6174
intro 6175
dne 6176
mp 886 6171 6177
intro 6178
mp 870 1418 1418
intro 6180
intro 6181
mp 888 1418 6182
intro 6183
dne 6184
mp 870 6179 6185
intro 6186
mp 889 1418 1418
intro 6188
intro 6189
mp 891 1418 6190
intro 6191
dne 6192
mp 889 6187 6193
intro 6194
mp 242 1418 1418
intro 6196
intro 6197
mp 891 1418 6198
intro 6199
dne 6200
mp 242 6195 6201
intro 6202
mp 892 6203 1418
mp 5662 1418 6204
intro 6205
gen 6206
mp 894 1418 6207
intro 6208
dne 6209
mp 5649 1418 6210
intro 6211
gen 6212
mp 897 1418 6213
intro 6214
dne 6215
intro 6216
gen 6217
gen 6218
mp 1022 5648 6219
intro 6220
= 652 3206
imp 6222 89
all 6223
imp 6224 89
+ 5769 127
= 112 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6225 6231
imp 6232 89
= 7 3206
imp 6234 89
all 6235
imp 6236 89
+ 5769 5
= 112 6238
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 6237 6243
imp 6244 89
imp 6245 5652
imp 6233 6246
= 169 3271
imp 6248 89
all 6249
imp 6250 89
* 1 3271
+ 6252 17
= 127 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6251 6258
imp 6259 89
= 7 3271
imp 6261 89
all 6262
imp 6263 89
+ 6252 5
= 127 6265
imp 6266 89
all 6267
imp 6268 89
imp 6269 89
imp 6264 6270
imp 6271 89
imp 6272 104
imp 6260 6273
all 6274
= 605 555
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 553 6280
imp 6281 89
= 605 707
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 706 6287
imp 6288 89
imp 6289 104
imp 6282 6290
all 6291
all 6292
all 6293
spec 720 5 1418
spec 6294 1 6295
spec 718 0 6296
spec 6275 17 6297
spec 6247 0 6298
mp 948 6299 1418
mp 242 6300 1418
intro 6301
mp 948 1418 1418
intro 6303
intro 6304
mp 950 1418 6305
intro 6306
dne 6307
mp 948 6302 6308
intro 6309
mp 320 1418 1418
intro 6311
intro 6312
mp 950 1418 6313
intro 6314
dne 6315
mp 320 6310 6316
intro 6317
mp 951 1418 1418
intro 6319
intro 6320
mp 953 1418 6321
intro 6322
dne 6323
mp 951 6318 6324
intro 6325
mp 953 1418 6198
intro 6327
dne 6328
mp 242 6326 6329
intro 6330
mp 954 6331 1418
mp 2393 1418 6332
intro 6333
gen 6334
mp 956 1418 6335
intro 6336
dne 6337
mp 1328 1418 6338
intro 6339
gen 6340
mp 959 1418 6341
intro 6342
dne 6343
intro 6344
gen 6345
mp 962 6221 6346
intro 6347
imp 898 89
all 6349
imp 6350 89
imp 935 6351
all 6352
imp 960 89
all 6354
imp 6355 89
ind 935
spec 6354 0 1418
mp 332 6358 1418
intro 6359
mp 6356 6357 6360
imp 1087 89
all 6362
imp 6363 89
spec 6362 1 1418
imp 1009 1087
imp 996 6366
spec 901 5 1418
spec 6367 1 6368
mp 862 6369 1418
mp 300 6370 1418
mp 898 6365 6371
intro 6372
mp 6364 1418 6373
intro 6374
spec 6362 193 1418
= 904 1062
imp 6377 89
all 6378
imp 6379 89
+ 1067 399
= 17 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6380 6386
imp 6387 89
imp 6388 89
imp 1059 6389
imp 6390 89
imp 6391 89
imp 242 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 1007 6400
imp 996 6401
spec 931 5 1418
spec 6402 1 6403
mp 862 6404 1418
mp 280 6405 1418
mp 928 6376 6406
intro 6407
mp 6364 1418 6408
intro 6409
mp 300 6375 6410
intro 6411
dne 6412
mp 6364 1418 6413
intro 6414
gen 6415
mp 934 1418 6416
intro 6417
dne 6418
intro 6419
gen 6420
mp 6353 6361 6421
mp 936 6348 6422
intro 6423
+ 1060 1
= 6425 5030
imp 6426 89
all 6427
imp 6428 89
+ 5035 653
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6429 6435
imp 6436 89
imp 6437 89
imp 5027 6438
imp 6439 89
imp 6440 89
imp 242 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
= 7 478
imp 6450 89
all 6451
imp 6452 89
* 1 478
+ 6454 5
= 605 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
imp 6462 261
imp 5024 6463
all 6464
all 6465
imp 6466 89
imp 6437 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
all 6473
imp 621 261
imp 5079 6475
all 6476
all 6477
imp 6478 89
imp 5098 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
= 813 782
imp 6488 89
all 6489
imp 6490 89
imp 6491 89
imp 779 6492
imp 6493 89
imp 6494 261
imp 773 6495
all 6496
all 6497
imp 6498 89
imp 769 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
all 6507
all 6508
spec 805 5 1418
spec 6509 1 6510
spec 803 399 6511
spec 6487 168 6512
+ 5028 1
= 6514 5085
imp 6515 89
all 6516
imp 6517 89
+ 5090 863
= 17 6519
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6518 6524
imp 6525 89
imp 6526 89
imp 5082 6527
imp 6528 89
imp 6529 89
imp 242 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
= 169 4303
imp 6539 89
all 6540
imp 6541 89
imp 6542 317
all 6543
all 6544
+ 5083 1
s 4153
* 6547 5
s 6548
= 6546 6549
imp 6550 89
all 6551
imp 6552 89
* 1 6549
+ 6554 1052
= 17 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6553 6560
imp 6561 89
imp 6562 89
imp 6545 6563
imp 6564 89
imp 6565 89
imp 242 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 5465 6437
= 2113 5030
imp 6576 89
all 6577
imp 6578 89
+ 5035 465
= 17 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
imp 5467 6587
imp 6588 89
imp 6575 6589
imp 6590 89
= 112 235
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 233 6596
imp 6597 89
= 465 291
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 289 6603
imp 6604 89
imp 280 6605
= 465 305
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 304 6611
imp 6612 89
imp 300 6613
imp 6614 89
imp 6606 6615
imp 6616 89
imp 5685 6617
imp 5079 6618
all 6619
all 6620
= 112 6519
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
imp 6518 6626
imp 6627 89
imp 6628 89
imp 6621 6629
imp 6630 89
imp 6631 89
imp 6598 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
spec 6572 5 1418
spec 6635 1 1418
= 227 3271
imp 6640 89
all 6641
imp 6642 89
+ 6252 0
= 127 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6643 6649
imp 6650 89
= 227 863
imp 6652 89
all 6653
imp 6654 89
= 227 1052
imp 6656 89
all 6657
imp 6658 89
* 51 127
s 6660
= 7 6661
imp 6662 89
all 6663
imp 6664 89
* 1 6661
+ 6666 5
= 465 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
imp 6674 6245
imp 6659 6675
spec 6465 0 1418
spec 6676 0 6677
spec 336 465 1418
mp 6655 6678 6679
mp 6651 6680 1418
mp 242 1418 6681
= 5 612
imp 6683 89
* 283 465
s 6685
= 282 6686
imp 6687 89
all 6688
imp 6689 89
* 1 6686
+ 6691 6
= 605 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6690 6697
imp 6698 89
= 3726 4153
imp 6700 89
all 6701
imp 6702 89
= 904 4228
imp 6704 89
all 6705
imp 6706 89
* 903 605
s 6708
= 7 6709
imp 6710 89
all 6711
imp 6712 89
* 1 6709
+ 6714 5
= 612 6715
imp 6716 89
all 6717
imp 6718 89
imp 6719 89
imp 6713 6720
imp 6721 89
* 903 127
s 6723
= 7 6724
imp 6725 89
all 6726
imp 6727 89
* 1 6724
+ 6729 5
= 465 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6728 6735
imp 6736 89
imp 6722 6737
imp 6707 6738
imp 789 6462
imp 6542 6740
all 6741
spec 6742 6 1418
spec 6739 193 6743
= 904 6
imp 6745 89
all 6746
imp 6747 89
imp 2090 6748
spec 175 6 1418
spec 6749 612 6750
mp 1108 6751 1418
mp 6703 6744 6752
imp 280 6699
= 7 6686
imp 6755 89
all 6756
imp 6757 89
+ 6691 5
= 605 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6758 6764
imp 6765 89
imp 300 6766
imp 6767 89
imp 6754 6768
= 755 813
imp 6770 89
all 6771
imp 6772 89
* 399 605
s 6774
= 7 6775
imp 6776 89
all 6777
imp 6778 89
* 1 6775
+ 6780 5
= 612 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6779 6786
imp 6787 89
= 282 6709
imp 6789 89
all 6790
imp 6791 89
+ 6714 6
= 612 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6792 6798
imp 6799 89
imp 1007 6800
imp 1009 6722
imp 6802 89
imp 6801 6803
imp 6804 89
imp 6788 6805
imp 6773 6806
* 283 612
s 6808
= 282 6809
imp 6810 89
all 6811
imp 6812 89
* 1 6809
+ 6814 6
= 780 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6813 6820
imp 6821 89
imp 280 6822
= 7 6809
imp 6824 89
all 6825
imp 6826 89
+ 6814 5
= 780 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6827 6833
imp 6834 89
imp 300 6835
imp 6836 89
imp 6823 6837
imp 6838 89
imp 789 6839
imp 4149 6840
all 6841
spec 6842 5 1418
spec 6807 1 6843
mp 1108 6844 1418
all 6742
s 4220
= 169 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 823
all 6852
all 6853
= 755 4228
imp 6855 89
all 6856
imp 6857 89
imp 714 6788
imp 6858 6859
imp 6854 6860
s 4295
= 169 6862
imp 6863 89
all 6864
imp 6865 89
* 168 813
s 6867
= 7 6868
imp 6869 89
all 6870
imp 6871 89
* 1 6868
+ 6873 5
= 4145 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6872 6879
imp 6880 89
imp 6881 789
imp 6866 6882
all 6883
all 6884
imp 6462 789
imp 6542 6886
imp 6885 6887
all 6888
* 168 4145
s 6890
= 7 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 5
= 4220 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
imp 6904 822
imp 604 6905
all 6906
all 6907
imp 621 822
imp 830 6909
imp 6908 6910
all 6911
all 6912
* 168 4220
s 6914
= 7 6915
imp 6916 89
all 6917
imp 6918 89
* 1 6915
+ 6920 5
= 4295 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6919 6926
imp 6927 89
= 4145 614
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 611 6933
imp 6934 89
imp 6928 6935
imp 604 6936
all 6937
all 6938
= 780 733
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
imp 731 6944
imp 6945 89
imp 6946 6881
imp 830 6947
imp 6939 6948
all 6949
all 6950
all 6951
* 168 4295
s 6953
= 7 6954
imp 6955 89
all 6956
imp 6957 89
v n13
* 1 6954
+ 6960 5
= 6959 6961
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 6958 6966
imp 6967 89
imp 6968 621
imp 604 6969
all 6970
all 6971
imp 837 6904
imp 830 6973
imp 6972 6974
all 6975
all 6976
all 6977
all 6978
v n14
= 6980 815
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 812 6985
imp 6986 89
imp 6987 621
imp 604 6988
all 6989
all 6990
= 4295 614
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 611 6996
imp 6997 89
imp 837 6998
imp 830 6999
imp 6991 7000
all 7001
all 7002
all 7003
all 7004
all 7005
spec 846 465 1418
spec 7006 127 7007
spec 6979 112 7008
spec 6952 17 7009
spec 6913 1052 7010
spec 6889 5 7011
spec 6861 1 7012
mp 6846 7013 1418
mp 5024 7014 1418
mp 261 7015 1418
mp 6462 6845 7016
mp 6754 1418 1418
intro 7018
intro 7019
mp 6769 7017 7020
intro 7021
dne 7022
mp 280 7023 1418
mp 6699 6753 7024
intro 7025
mp 299 1418 7026
spec 6739 1 6743
mp 6703 7028 6752
mp 6767 1418 1418
intro 7030
intro 7031
mp 6769 7017 7032
intro 7033
dne 7034
mp 300 7035 1418
mp 6766 7029 7036
intro 7037
mp 313 7027 7038
intro 7039
intro 7040
= 25 780
imp 7042 89
all 7043
imp 7044 89
imp 2448 2090
imp 121 7046
spec 210 5 1418
spec 7047 612 7048
imp 2331 121
spec 368 5 1418
spec 7050 612 7051
mp 5024 7052 1418
mp 7045 7049 7053
mp 6684 7054 1418
mp 1108 7041 7055
mp 316 1418 7056
intro 7057
* 281 127
s 7059
= 3726 7060
imp 7061 89
all 7062
imp 7063 89
* 1 7060
+ 7065 168
= 465 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7064 7071
imp 7072 89
imp 1267 7073
= 169 7060
imp 7075 89
all 7076
imp 7077 89
+ 7065 17
= 465 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 1268 7086
imp 7087 89
imp 7074 7088
imp 7089 89
subst 274 5 612 1418 2908
= 263 813
imp 7092 89
all 7093
imp 7094 89
= 59 4145
imp 7096 89
all 7097
imp 7098 89
= 1 813
imp 273 7100
imp 7099 7101
all 7102
imp 7103 89
imp 7095 7104
imp 7105 89
s 4228
* 7107 127
s 7108
= 282 7109
imp 7110 89
all 7111
imp 7112 89
* 1 7109
+ 7114 6
= 465 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7113 7120
imp 7121 89
imp 7106 7122
imp 7106 89
= 7 7109
imp 7125 89
all 7126
imp 7127 89
+ 7114 5
= 465 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7128 7134
imp 7135 89
imp 7124 7136
imp 7137 89
imp 7123 7138
imp 7139 89
* 4153 112
s 7141
= 7 7142
imp 7143 89
all 7144
imp 7145 89
* 1 7142
+ 7147 5
= 127 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7146 7153
imp 7154 89
= 3646 7142
imp 7156 89
all 7157
imp 7158 89
+ 7147 612
= 127 7160
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
+ 4153 1
* 4228 127
s 7169
= 7168 7170
imp 7171 89
all 7172
imp 7173 89
* 1 7170
+ 7175 780
= 465 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7174 7181
imp 7182 89
= 7 7170
imp 7184 89
all 7185
imp 7186 89
+ 7175 5
= 465 7188
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 7187 7193
imp 7194 89
= 612 1
imp 7195 7196
imp 7183 7197
* 4303 465
s 7199
= 169 7200
imp 7201 89
all 7202
imp 7203 89
* 1 7200
+ 7205 17
= 605 7206
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
imp 7204 7211
imp 7212 89
= 7 7200
imp 7214 89
all 7215
imp 7216 89
+ 7205 5
= 605 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
imp 7225 104
imp 7213 7226
all 7227
= 169 6775
imp 7229 89
all 7230
imp 7231 89
+ 6780 17
= 612 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7232 7238
imp 7239 89
imp 6788 104
imp 7240 7241
all 7242
all 7243
= 780 555
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 553 7249
imp 7250 89
= 780 707
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 706 7256
imp 7257 89
imp 7258 104
imp 7251 7259
all 7260
all 7261
all 7262
spec 720 112 1418
spec 7263 17 7264
spec 7244 612 7265
spec 7228 605 7266
spec 7198 1 7267
* 4153 465
s 7269
= 3646 7270
imp 7271 89
all 7272
imp 7273 89
* 1 7270
+ 7275 612
= 605 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7274 7281
imp 7282 89
= 7168 4153
imp 7284 89
all 7285
imp 7286 89
+ 4228 1
= 7288 4228
imp 7289 89
all 7290
imp 7291 89
* 4228 605
s 7293
= 7 7294
imp 7295 89
all 7296
imp 7297 89
* 1 7294
+ 7299 5
= 612 7300
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7298 7305
imp 7306 89
imp 7307 7195
imp 7292 7308
spec 6742 612 1418
spec 7309 605 7310
spec 92 1052 1418
mp 7287 7311 7312
mp 7283 7313 1418
mp 7167 7268 7314
= 169 518
imp 7316 89
all 7317
imp 7318 89
* 1 518
+ 7320 17
= 465 7321
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
imp 7319 7326
imp 7327 89
subst 7328 5 612 1418 1418
mp 7155 7315 7329
subst 7140 605 1 7330 1418
subst 7090 612 5 7091 7331
mp 316 1418 7332
intro 7333
mp 6684 7058 7334
intro 7335
dne 7336
intro 7337
intro 7338
gen 7339
gen 7340
mp 5027 1418 7341
mp 6437 7342 1418
intro 7343
mp 6440 6682 7344
intro 7345
mp 6443 6639 7346
intro 7347
mp 6637 6638 7348
intro 7349
intro 7350
intro 1418
mp 6575 1418 7352
mp 5465 1418 1418
intro 7354
dne 7355
intro 7356
mp 6588 7353 7357
intro 7358
mp 6591 7351 7359
intro 7360
mp 6466 1418 1418
intro 7362
intro 7363
mp 6468 1418 7364
intro 7365
dne 7366
mp 6466 7361 7367
intro 7368
mp 6437 1418 1418
intro 7370
intro 7371
mp 6468 1418 7372
intro 7373
dne 7374
mp 6437 7369 7375
intro 7376
mp 6469 7377 1418
mp 6574 1418 7378
intro 7379
gen 7380
mp 6471 1418 7381
intro 7382
dne 7383
mp 6538 1418 7384
intro 7385
gen 7386
mp 6474 6513 7387
intro 7388
dne 7389
intro 7390
mp 769 1418 1418
intro 7392
intro 7393
mp 852 1418 7394
intro 7395
dne 7396
mp 769 7391 7397
intro 7398
mp 850 1418 1418
intro 7400
intro 7401
mp 852 1418 7402
intro 7403
dne 7404
mp 850 7399 7405
intro 7406
mp 853 1418 1418
intro 7408
intro 7409
mp 855 1418 7410
intro 7411
dne 7412
mp 853 7407 7413
intro 7414
mp 855 1418 6198
intro 7416
dne 7417
mp 242 7415 7418
intro 7419
mp 856 7420 1418
mp 6449 1418 7421
intro 7422
gen 7423
mp 858 1418 7424
intro 7425
dne 7426
mp 5211 1418 7427
intro 7428
gen 7429
mp 861 1418 7430
intro 7431
dne 7432
intro 7433
intro 7434
gen 7435
gen 7436
mp 932 6424 7437
intro 7438
imp 6587 89
imp 5027 7440
imp 7441 89
imp 7442 89
imp 242 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 6587 6467
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
all 7457
spec 6487 17 6512
= 2130 5085
imp 7460 89
all 7461
imp 7462 89
+ 5090 605
= 17 7464
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 89
imp 5082 7472
imp 7473 89
imp 7474 89
imp 242 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
= 3646 6549
imp 7484 89
all 7485
imp 7486 89
+ 6554 612
= 17 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 89
imp 6545 7496
imp 7497 89
imp 7498 89
imp 242 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
= 112 7464
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
imp 7463 7512
imp 7513 89
imp 7514 89
imp 6621 7515
imp 7516 89
imp 7517 89
imp 6598 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
spec 7505 5 1418
spec 7521 1 1418
mp 6587 7342 1418
intro 7526
mp 7442 6682 7527
intro 7528
mp 7445 7525 7529
intro 7530
mp 7523 7524 7531
intro 7532
intro 7533
mp 6575 1418 7357
mp 6588 7535 7352
intro 7536
mp 6591 7534 7537
intro 7538
mp 7452 1418 7364
intro 7540
dne 7541
mp 6466 7539 7542
intro 7543
mp 6587 1418 1418
intro 7545
intro 7546
mp 7452 1418 7547
intro 7548
dne 7549
mp 6587 7544 7550
intro 7551
mp 7453 7552 1418
mp 7507 1418 7553
intro 7554
gen 7555
mp 7455 1418 7556
intro 7557
dne 7558
mp 7483 1418 7559
intro 7560
gen 7561
mp 7458 7459 7562
intro 7563
dne 7564
intro 7565
mp 769 7566 7397
intro 7567
mp 850 7568 7405
intro 7569
mp 853 7570 7413
intro 7571
mp 242 7572 7418
intro 7573
mp 856 7574 1418
mp 7451 1418 7575
intro 7576
gen 7577
mp 858 1418 7578
intro 7579
dne 7580
mp 5325 1418 7581
intro 7582
gen 7583
mp 861 1418 7584
intro 7585
dne 7586
intro 7587
intro 7588
gen 7589
gen 7590
mp 902 7439 7591
intro 7592
* 399 612
s 7594
= 7 7595
imp 7596 89
all 7597
imp 7598 89
* 1 7595
+ 7600 5
= 780 7601
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
imp 7599 7606
imp 7607 89
imp 7608 89
all 7609
imp 822 89
all 7611
imp 7612 89
= 4145 254
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
imp 252 7618
imp 7619 89
imp 7620 89
all 7621
imp 7622 89
all 7623
spec 436 605 1418
spec 7624 465 7625
spec 7613 5 7626
= 169 7595
imp 7628 89
all 7629
imp 7630 89
+ 7600 17
= 780 7632
imp 7633 89
all 7634
imp 7635 89
imp 7636 89
imp 7631 7637
imp 7638 89
* 651 780
s 7640
= 7 7641
imp 7642 89
all 7643
imp 7644 89
* 1 7641
+ 7646 5
= 813 7647
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 7645 7652
imp 7653 89
* 651 605
s 7655
= 169 7656
imp 7657 89
all 7658
imp 7659 89
* 1 7656
+ 7661 17
= 612 7662
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
imp 7660 7667
imp 7668 89
= 7 7656
imp 7670 89
all 7671
imp 7672 89
+ 7661 5
= 612 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7673 7679
imp 7680 89
imp 7681 104
imp 7669 7682
* 653 612
s 7684
= 169 7685
imp 7686 89
all 7687
imp 7688 89
* 1 7685
+ 7690 17
= 780 7691
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 7689 7696
imp 7697 89
= 7 7685
imp 7699 89
all 7700
imp 7701 89
+ 7690 5
= 780 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7702 7708
imp 7709 89
imp 7710 104
imp 7698 7711
all 7712
* 399 780
s 7714
= 169 7715
imp 7716 89
all 7717
imp 7718 89
* 1 7715
+ 7720 17
= 813 7721
imp 7722 89
all 7723
imp 7724 89
imp 7725 89
imp 7719 7726
imp 7727 89
= 7 7715
imp 7729 89
all 7730
imp 7731 89
+ 7720 5
= 813 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 7732 7738
imp 7739 89
imp 7740 104
imp 7728 7741
all 7742
all 7743
= 4145 555
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 553 7749
imp 7750 89
= 4145 707
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 706 7756
imp 7757 89
imp 7758 104
imp 7751 7759
all 7760
all 7761
all 7762
spec 720 465 1418
spec 7763 127 7764
spec 7744 17 7765
spec 7713 1 7766
spec 7683 5 7767
= 652 465
imp 7769 89
all 7770
imp 7771 89
imp 7654 7681
imp 7772 7773
imp 773 6882
all 7775
spec 7776 17 1418
spec 7774 1 7777
mp 2847 7778 1418
mp 7608 7779 1418
mp 5837 7768 7780
mp 6043 7781 1418
subst 7654 1 5 7782 1418
mp 7639 1418 7783
intro 7784
gen 7785
mp 7610 7627 7786
intro 7787
dne 7788
intro 7789
intro 7790
intro 7791
gen 7792
gen 7793
gen 7794
gen 7795
gen 7796
gen 7797
gen 7798
mp 847 7593 7799
intro 7800
imp 464 384
imp 345 7802
all 7803
+ 465 17
+ 7805 1
= 7806 5
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
imp 7813 89
imp 345 7814
imp 7815 89
imp 7816 89
all 7817
+ 605 112
+ 7819 1
= 7820 5
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 387 7825
imp 7826 89
imp 7827 89
imp 345 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
spec 397 113 1418
spec 7833 5 7834
imp 822 261
imp 966 7836
all 7837
all 7838
imp 7839 89
imp 1034 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 789 740
imp 773 7849
all 7850
all 7851
imp 7852 89
all 7853
= 8 465
imp 7855 89
all 7856
imp 7857 89
imp 7858 384
imp 345 7859
all 7860
= 2680 5
imp 7862 89
all 7863
imp 7864 89
imp 822 740
imp 966 7866
all 7867
all 7868
imp 7869 89
all 7870
imp 7871 89
imp 7865 7872
imp 7861 7873
imp 345 7874
= 5909 5
imp 7876 89
all 7877
imp 7878 89
imp 6881 740
imp 604 7880
all 7881
all 7882
imp 7883 89
all 7884
imp 7885 89
imp 7879 7886
imp 387 7887
imp 345 7888
all 7889
= 4220 614
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 611 7895
imp 7896 89
imp 7897 740
imp 604 7898
all 7899
all 7900
imp 7901 89
all 7902
imp 7903 89
imp 5922 7904
imp 387 7905
imp 345 7906
all 7907
all 7908
spec 753 127 1418
spec 7909 112 7910
spec 7890 17 7911
spec 7875 1 7912
mp 345 7913 1418
mp 7804 7914 1418
= 2570 7805
imp 7916 89
all 7917
imp 7918 89
= 2680 7819
imp 7920 89
all 7921
imp 7922 89
imp 7824 7865
imp 7923 7924
= 5909 17
imp 7926 89
all 7927
imp 7928 89
imp 108 7879
imp 7929 7930
all 7931
+ 127 5
spec 125 127 1418
spec 7932 7933 7934
spec 7925 1 7935
= 7933 7933
spec 7917 5 1418
refl 7933
law 7939
mp 7937 7938 7940
intro 7941
mp 7919 7936 7942
mp 7810 7943 1418
mp 3003 7915 7944
imp 6881 261
imp 1108 7946
all 7947
all 7948
imp 7949 89
imp 4526 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
s 3336
= 652 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 127
= 5 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
= 127 6455
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 6453 7977
imp 7978 89
= 112 6455
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 6453 7984
imp 7985 89
imp 7979 7986
imp 966 7987
all 7988
all 7989
imp 7990 89
imp 7972 7991
imp 7992 89
imp 7993 89
all 7994
imp 7858 271
imp 345 7996
all 7997
= 8 605
imp 7999 89
all 8000
imp 8001 89
imp 8002 590
imp 345 8003
all 8004
* 863 127
s 8006
= 169 8007
imp 8008 89
all 8009
imp 8010 89
* 1 8007
+ 8012 17
= 5 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8011 8018
imp 8019 89
= 465 614
imp 8021 89
all 8022
imp 8023 89
imp 8024 89
imp 611 8025
imp 8026 89
imp 8027 628
imp 1108 8028
all 8029
all 8030
imp 8031 89
imp 8020 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 380 8037
imp 8005 8038
imp 586 8039
imp 380 469
imp 345 8041
all 8042
= 5 6036
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 6035 8048
imp 8049 89
= 605 782
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 779 8055
imp 8056 89
= 112 782
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 779 8062
imp 8063 89
imp 8057 8064
imp 604 8065
all 8066
all 8067
imp 8068 89
imp 8050 8069
imp 8070 89
imp 8071 89
all 8072
imp 8073 89
imp 464 8074
imp 8043 8075
imp 460 8076
all 8077
spec 644 1 1418
spec 643 5 8079
spec 8078 112 8080
spec 8040 17 8081
mp 341 8082 1418
mp 7998 8083 1418
= 7820 17
imp 8085 89
all 8086
imp 8087 89
= 113 7819
imp 8089 89
all 8090
imp 8091 89
+ 612 127
= 128 8093
imp 8094 89
all 8095
imp 8096 89
+ 8093 1
= 8098 5
imp 8099 89
all 8100
imp 8101 89
imp 8102 725
imp 8097 8103
spec 3006 7805 3007
spec 8104 5 8105
+ 17 465
= 8107 7805
spec 8090 465 1418
+ 1 112
= 113 8110
spec 15 17 1418
spec 8111 465 8112
mp 8108 8109 8113
intro 8114
mp 8092 8106 8115
mp 8088 8116 1418
mp 117 8084 8117
= 2130 1797
imp 8119 89
all 8120
imp 8121 89
+ 1802 605
= 17 8123
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 8122 8128
imp 8129 89
imp 6904 261
imp 1792 8131
all 8132
all 8133
imp 8134 89
imp 8130 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
spec 8141 1 1418
imp 822 7986
imp 966 8145
all 8146
all 8147
imp 8148 89
imp 7972 8149
imp 8150 89
spec 7953 17 1418
mp 7972 1418 1418
= 465 6781
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 6779 8158
imp 8159 89
= 127 6781
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 6779 8165
imp 8166 89
imp 8160 8167
imp 5917 8168
= 465 782
imp 8170 89
all 8171
imp 8172 89
imp 8173 89
imp 779 8174
imp 8175 89
imp 8057 8176
imp 1792 8177
all 8178
spec 8179 5 1418
spec 8169 1 8180
mp 966 8181 1418
* 399 813
s 8183
= 7 8184
imp 8185 89
all 8186
imp 8187 89
* 1 8184
+ 8189 5
= 4145 8190
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 8188 8195
imp 8196 89
imp 8197 8160
imp 5917 8198
imp 6904 8057
imp 1792 8200
all 8201
spec 8202 5 1418
spec 8199 1 8203
mp 966 8204 1418
mp 822 8205 1418
mp 7979 8182 8206
intro 8207
intro 8208
gen 8209
gen 8210
mp 8148 8153 8211
intro 8212
mp 8151 8152 8213
intro 8214
mp 7955 8144 8215
intro 8216
intro 8217
mp 7990 1418 1418
intro 8219
intro 8220
mp 7992 1418 8221
intro 8222
dne 8223
mp 7990 8218 8224
intro 8225
intro 8153
intro 8227
mp 7992 1418 8228
intro 8229
dne 8230
mp 7972 8226 8231
intro 8232
mp 7993 8233 1418
mp 8143 1418 8234
intro 8235
gen 8236
mp 7995 8118 8237
intro 8238
dne 8239
mp 7958 1418 8240
intro 8241
gen 8242
mp 7854 7945 8243
intro 8244
dne 8245
intro 8246
mp 7810 1418 1418
intro 8248
intro 8249
mp 7812 1418 8250
intro 8251
dne 8252
mp 7810 8247 8253
intro 8254
mp 7804 1418 1418
intro 8256
intro 8257
mp 7812 1418 8258
intro 8259
dne 8260
mp 7804 8255 8261
intro 8262
mp 7813 1418 1418
intro 8264
intro 8265
mp 7815 1418 8266
intro 8267
dne 8268
mp 7813 8263 8269
intro 8270
mp 345 1418 1418
intro 8272
intro 8273
mp 7815 1418 8274
intro 8275
dne 8276
mp 345 8271 8277
intro 8278
mp 7816 8279 1418
mp 7848 1418 8280
intro 8281
gen 8282
mp 7818 7835 8283
intro 8284
dne 8285
gen 8286
gen 8287
gen 8288
gen 8289
mp 806 7801 8290
intro 8291
= 169 127
imp 8293 89
all 8294
imp 8295 89
imp 789 7986
imp 8296 8297
all 8298
all 8299
imp 8300 89
all 8301
imp 8302 89
imp 380 8303
all 8304
spec 8304 5 1418
mp 2546 8306 2596
intro 8307
= 169 651
imp 8309 89
all 8310
imp 8311 89
imp 8312 8297
all 8313
all 8314
imp 8315 89
all 8316
imp 8317 89
imp 516 8318
imp 8304 8319
all 8320
= 2 17
imp 8322 89
all 8323
imp 8324 89
imp 246 741
all 8326
all 8327
imp 8328 89
all 8329
imp 8330 89
imp 8325 8331
ind 8304
= 0 254
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 252 8338
imp 8339 89
imp 6462 8340
imp 246 8341
all 8342
all 8343
spec 8329 0 1418
= 755 0
imp 8346 89
all 8347
imp 8348 89
imp 97 2090
imp 8349 8350
spec 2324 0 2325
spec 8351 5 8352
mp 246 8353 1418
spec 97 5 1418
mp 8325 8354 8355
mp 3134 3135 8356
intro 8357
dne 8358
intro 8359
intro 8360
gen 8361
gen 8362
mp 8344 8345 8363
intro 8364
intro 8365
mp 8332 8333 8366
mp 380 1418 1418
= 169 653
imp 8369 89
all 8370
imp 8371 89
imp 822 628
imp 8372 8373
all 8374
all 8375
imp 8376 89
all 8377
imp 8378 89
imp 6788 89
all 8380
imp 789 89
all 8382
imp 8383 89
= 813 254
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 252 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
all 8394
spec 436 465 1418
spec 8395 127 8396
spec 8384 5 8397
imp 6881 8064
imp 867 8399
all 8400
all 8401
imp 8402 89
all 8403
imp 8404 89
* 651 465
s 8406
= 169 8407
imp 8408 89
all 8409
imp 8410 89
* 1 8407
+ 8412 17
= 5 8413
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
imp 8411 8418
imp 8419 89
imp 8176 8064
imp 773 8421
all 8422
all 8423
imp 8424 89
imp 8420 8425
imp 8426 89
imp 8427 89
all 8428
= 227 465
imp 8430 89
all 8431
imp 8432 89
imp 7858 5118
imp 345 8434
all 8435
* 653 605
s 8437
= 169 8438
imp 8439 89
all 8440
imp 8441 89
* 1 8438
+ 8443 17
= 5 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 8442 8449
imp 8450 89
= 605 815
imp 8452 89
all 8453
imp 8454 89
imp 8455 89
imp 812 8456
imp 8457 89
= 112 815
imp 8459 89
all 8460
imp 8461 89
imp 8462 89
imp 812 8463
imp 8464 89
imp 8458 8465
imp 966 8466
all 8467
all 8468
imp 8469 89
imp 8451 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 7858 8475
imp 8436 8476
imp 8433 8477
= 227 605
imp 8479 89
all 8480
imp 8481 89
imp 380 5458
imp 345 8483
all 8484
= 5 7632
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 7631 8490
imp 8491 89
= 612 6874
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
imp 6872 8497
imp 8498 89
= 112 6874
imp 8500 89
all 8501
imp 8502 89
imp 8503 89
imp 6872 8504
imp 8505 89
imp 8499 8506
imp 604 8507
all 8508
all 8509
imp 8510 89
imp 8492 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8002 8516
imp 8485 8517
imp 8482 8518
all 8519
= 780 614
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 611 8525
imp 8526 89
imp 8527 628
imp 604 8528
all 8529
all 8530
imp 8531 89
imp 600 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 380 8537
imp 593 8538
imp 586 8539
all 8540
all 8541
spec 644 5 1418
spec 8542 112 8543
spec 8520 17 8544
spec 8478 1 8545
mp 460 8546 1418
= 8 612
imp 8548 89
all 8549
imp 8550 89
imp 8551 5118
imp 345 8552
spec 8553 1 1418
mp 345 8554 1418
= 128 605
imp 8556 89
all 8557
imp 8558 89
= 25 465
imp 8560 89
all 8561
imp 8562 89
imp 3003 108
imp 8563 8564
spec 125 1 1418
spec 124 112 8566
spec 8565 465 8567
mp 464 8568 1418
mp 8559 8569 1418
mp 8002 8555 8570
intro 8571
intro 8572
gen 8573
mp 472 8547 8574
= 5909 127
imp 8576 89
all 8577
imp 8578 89
imp 5922 108
imp 7045 8580
spec 124 605 8566
spec 8581 112 8582
* 651 612
s 8584
= 7 8585
imp 8586 89
all 8587
imp 8588 89
* 1 8585
+ 8590 5
= 780 8591
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 8589 8596
imp 8597 89
= 8 780
imp 8599 89
all 8600
imp 8601 89
imp 8598 8602
= 8 813
imp 8604 89
all 8605
imp 8606 89
imp 822 8607
all 8608
= 8 4145
imp 8610 89
all 8611
imp 8612 89
imp 7620 8613
all 8614
all 8615
spec 649 605 1418
spec 8616 465 8617
spec 8609 17 8618
spec 8603 1 8619
mp 6788 8620 1418
mp 8551 8583 8621
mp 8579 8622 1418
mp 464 8575 8623
imp 6904 8465
imp 1056 8625
all 8626
all 8627
imp 8628 89
all 8629
imp 8630 89
spec 8629 1 1418
= 5 465
imp 8633 89
= 755 612
imp 8635 89
all 8636
imp 8637 89
= 605 7733
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 7732 8643
imp 8644 89
= 127 7733
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 7732 8650
imp 8651 89
imp 8645 8652
imp 8638 8653
= 465 6874
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 6872 8659
imp 8660 89
imp 8499 8661
imp 1108 8662
all 8663
spec 8664 5 1418
spec 8654 1 8665
mp 773 8666 1418
* 399 4145
s 8668
= 7 8669
imp 8670 89
all 8671
imp 8672 89
* 1 8669
+ 8674 5
= 4220 8675
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
imp 8673 8680
imp 8681 89
imp 8682 8645
imp 8638 8683
imp 6928 8499
imp 1108 8685
all 8686
spec 8687 5 1418
spec 8684 1 8688
mp 773 8689 1418
mp 6881 8690 1418
mp 8176 8667 8691
intro 8692
= 25 605
imp 8694 89
all 8695
imp 8696 89
spec 7047 465 7048
spec 7050 465 7051
mp 867 8699 1418
mp 8697 8698 8700
mp 8634 8701 1418
mp 773 8693 8702
mp 8064 1418 8703
intro 8704
* 6 780
s 8706
= 169 8707
imp 8708 89
all 8709
imp 8710 89
* 1 8707
+ 8712 17
= 127 8713
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
imp 8711 8718
imp 8719 89
subst 274 5 465 1418 2908
* 863 813
s 8722
= 7 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 5
= 4145 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
* 1052 780
s 8737
= 7 8738
imp 8739 89
all 8740
imp 8741 89
* 1 8738
+ 8743 5
= 127 8744
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
imp 8742 8749
imp 8750 89
= 652 8723
imp 8752 89
all 8753
imp 8754 89
+ 8728 127
= 4145 8756
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 8755 8761
imp 8762 89
* 1052 4145
s 8764
= 2113 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 465
= 4220 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
= 7 8765
imp 8779 89
all 8780
imp 8781 89
+ 8770 5
= 4220 8783
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 8782 8788
imp 8789 89
imp 8790 5483
imp 8778 8791
* 4153 4220
s 8793
= 169 8794
imp 8795 89
all 8796
imp 8797 89
* 1 8794
+ 8799 17
= 4295 8800
imp 8801 89
all 8802
imp 8803 89
imp 8804 89
imp 8798 8805
imp 8806 89
= 7 8794
imp 8808 89
all 8809
imp 8810 89
+ 8799 5
= 4295 8812
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8811 8817
imp 8818 89
imp 8819 104
imp 8807 8820
all 8821
* 399 4295
s 8823
= 169 8824
imp 8825 89
all 8826
imp 8827 89
* 1 8824
+ 8829 17
= 6959 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 8828 8835
imp 8836 89
= 7 8824
imp 8838 89
all 8839
imp 8840 89
+ 8829 5
= 6959 8842
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
imp 8841 8847
imp 8848 89
imp 8849 104
imp 8837 8850
all 8851
all 8852
= 6980 555
imp 8854 89
all 8855
imp 8856 89
imp 8857 89
imp 553 8858
imp 8859 89
= 6980 707
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
imp 706 8865
imp 8866 89
imp 8867 104
imp 8860 8868
all 8869
all 8870
all 8871
spec 720 813 1418
spec 8872 780 8873
spec 8853 465 8874
spec 8822 112 8875
spec 8792 1 8876
mp 8763 8877 1418
mp 8736 8878 1418
subst 8751 112 1 8879 1418
intro 8880
* 6 4145
s 8882
= 169 8883
imp 8884 89
all 8885
imp 8886 89
* 1 8883
+ 8888 17
= 4220 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8887 8894
imp 8895 89
refl 465
law 8897
subst 5459 465 5 8721 8898
subst 8896 5 465 8899 1418
mp 8736 8881 8900
subst 8720 465 5 8721 8901
mp 8064 1418 8902
intro 8903
mp 8634 8705 8904
intro 8905
dne 8906
intro 8907
intro 8908
gen 8909
gen 8910
mp 8402 8632 8911
intro 8912
intro 8913
mp 8424 1418 1418
intro 8915
intro 8916
mp 8426 1418 8917
intro 8918
dne 8919
mp 8424 8914 8920
intro 8921
mp 8420 1418 1418
intro 8923
intro 8924
mp 8426 1418 8925
intro 8926
dne 8927
mp 8420 8922 8928
intro 8929
mp 8427 8930 1418
mp 8631 1418 8931
intro 8932
gen 8933
mp 8429 8624 8934
intro 8935
dne 8936
mp 8405 1418 8937
intro 8938
gen 8939
mp 8381 8398 8940
intro 8941
dne 8942
mp 8379 1418 8943
intro 8944
gen 8945
mp 8302 8368 8946
intro 8947
dne 8948
intro 8949
imp 186 108
imp 3849 8951
spec 124 193 8566
spec 8952 17 8953
spec 102 1 1418
mp 102 8954 8955
mp 516 8956 1418
mp 380 8950 8957
intro 8958
intro 8959
gen 8960
mp 8321 8367 8961
mp 8305 8308 8962
intro 8963
intro 8964
intro 8965
gen 8966
gen 8967
gen 8968
gen 8969
mp 754 8292 8970
intro 8971
+ 563 5
= 8973 465
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 706 8978
imp 8979 89
+ 563 17
= 8981 465
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 553 8986
imp 8987 89
= 755 8407
imp 8989 89
all 8990
imp 8991 89
* 8407 1
+ 8993 112
= 8994 605
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8992 8999
imp 9000 89
= 7 8407
imp 9002 89
all 9003
imp 9004 89
+ 8993 5
= 9006 605
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9005 9011
imp 9012 89
imp 9013 2447
imp 9001 9014
* 8438 1
+ 9016 17
= 9017 612
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 8442 9022
imp 9023 89
= 7 8438
imp 9025 89
all 9026
imp 9027 89
+ 9016 5
= 9029 612
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9028 9034
imp 9035 89
imp 9036 104
imp 9024 9037
all 9038
= 677 780
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
imp 676 9044
imp 9045 89
= 405 780
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 403 9051
imp 9052 89
imp 9053 104
imp 9046 9054
all 9055
all 9056
spec 696 127 1418
spec 9057 247 9058
spec 9039 5 9059
spec 9015 1 9060
+ 8412 5
= 605 9062
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
imp 9005 9067
imp 9068 89
imp 9069 9013
* 607 1
+ 9071 5
= 9072 612
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
imp 611 9077
imp 9078 89
imp 621 9079
all 9080
= 780 254
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 252 9086
imp 9087 89
= 419 780
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 252 9093
imp 9094 89
imp 9088 9095
all 9096
all 9097
spec 701 127 1418
spec 9098 112 9099
spec 9081 17 9100
spec 9070 5 9101
mp 562 9102 1418
mp 8988 9061 9103
spec 9070 1 9101
mp 714 9105 1418
mp 8980 9104 9106
intro 9107
intro 9108
gen 9109
gen 9110
gen 9111
gen 9112
gen 9113
mp 721 8972 9114
intro 9115
mp 252 1418 1418
intro 9117
intro 9118
mp 260 1418 9119
intro 9120
dne 9121
mp 252 1418 9122
mp 258 1418 1418
intro 9124
intro 9125
mp 260 1418 9126
intro 9127
dne 9128
spec 8983 1 1418
* 521 5
+ 9131 17
= 9132 1
refl 127
law 9134
subst 5119 127 254 1418 9135
= 9132 42
= 563 554
spec 66 248 1418
spec 9138 1 9139
refl 419
law 9141
subst 9137 418 253 9140 9142
subst 9133 254 127 9136 9143
mp 420 9130 9144
intro 9145
mp 8985 1418 9146
intro 9147
gen 9148
mp 257 9129 9149
intro 9150
dne 9151
mp 423 9123 9152
intro 9153
intro 9154
gen 9155
gen 9156
gen 9157
gen 9158
mp 702 9116 9159
intro 9160
imp 663 89
all 9162
+ 658 17
= 659 9164
= 3584 8110
= 127 112
imp 9166 9167
= 4932 13
= 465 5
imp 9169 9170
all 9171
spec 46 112 1418
spec 9172 17 9173
spec 9168 658 9174
+ 2196 127
= 9176 1
= 605 1
* 653 1
+ 9179 112
+ 2196 112
= 9180 9181
imp 380 2447
imp 121 9183
spec 214 5 1418
spec 9184 1 9185
= 755 653
imp 9187 89
all 9188
imp 9189 89
= 652 863
imp 9191 89
all 9192
imp 9193 89
+ 970 112
= 9195 605
+ 9179 127
= 9197 605
imp 9198 204
imp 9196 9199
imp 9194 9200
= 2113 1052
imp 9202 89
all 9203
imp 9204 89
+ 1112 127
= 9206 612
* 863 1
+ 9208 465
= 9209 612
imp 9210 204
imp 9207 9211
imp 9205 9212
all 9213
= 2130 4153
imp 9215 89
all 9216
imp 9217 89
+ 1796 465
= 9219 780
* 1052 1
+ 9221 17
= 9222 780
imp 9223 204
imp 9220 9224
imp 9218 9225
all 9226
all 9227
= 652 4228
imp 9229 89
all 9230
imp 9231 89
+ 4154 112
= 9233 813
* 4153 1
+ 9235 17
= 9236 813
imp 9237 204
imp 9234 9238
imp 9232 9239
all 9240
all 9241
all 9242
= 659 4145
= 662 4145
imp 9245 204
imp 9244 9246
imp 657 9247
all 9248
all 9249
all 9250
all 9251
spec 671 465 1418
spec 9252 127 9253
spec 9243 17 9254
spec 9228 112 9255
spec 9214 1 9256
spec 9201 5 9257
mp 9190 9258 1418
mp 663 9259 1418
mp 660 9260 1418
mp 108 9186 9261
= 2113 863
imp 9263 89
all 9264
imp 9265 89
= 9176 605
= 9180 605
imp 9268 380
imp 9267 9269
imp 9266 9270
= 2130 1052
imp 9272 89
all 9273
imp 9274 89
+ 1112 465
= 9276 612
+ 9208 127
= 9278 612
imp 9279 204
imp 9277 9280
imp 9275 9281
all 9282
= 3646 4153
imp 9284 89
all 9285
imp 9286 89
+ 1796 605
= 9288 780
imp 9289 9224
imp 9287 9290
all 9291
all 9292
spec 9243 112 9254
spec 9293 17 9294
spec 9283 5 9295
spec 9271 1 9296
mp 657 9297 1418
mp 660 9298 1418
mp 663 9299 1418
mp 204 9262 9300
subst 274 5 1 9301 2908
subst 1090 1 5 9302 2455
refl 9164
law 9304
subst 9182 5 1 9303 9305
= 1 9195
refl 662
law 9308
subst 9307 662 465 1418 9309
subst 9178 662 9164 9306 9310
subst 9177 465 9164 9311 1418
mp 9165 9175 9312
mp 5482 1418 9313
intro 9314
gen 9315
mp 9163 1418 9316
intro 9317
dne 9318
mp 37 1418 9319
intro 9320
gen 9321
mp 680 1418 9322
intro 9323
dne 9324
intro 9325
mp 688 1418 1418
intro 9327
intro 9328
mp 690 1418 9329
intro 9330
dne 9331
mp 688 9326 9332
intro 9333
mp 403 1418 1418
intro 9335
intro 9336
mp 690 1418 9337
intro 9338
dne 9339
mp 403 9334 9340
intro 9341
mp 691 9342 1418
intro 9343
mp 681 1418 1418
intro 9345
intro 9346
mp 683 1418 9347
intro 9348
dne 9349
mp 681 9344 9350
intro 9351
mp 676 1418 1418
intro 9353
intro 9354
mp 683 1418 9355
intro 9356
dne 9357
mp 676 9352 9358
intro 9359
mp 684 9360 1418
intro 9361
intro 9362
gen 9363
gen 9364
gen 9365
gen 9366
mp 697 9161 9367
intro 9368
s 9176
+ 9370 1
= 9371 9176
imp 9372 89
all 9373
imp 9374 89
spec 181 659 1418
+ 9195 1
= 9377 9176
imp 9378 89
all 9379
imp 9380 89
= 9371 9195
imp 9382 89
all 9383
imp 9384 89
+ 6097 465
s 9386
+ 9387 1
+ 2209 127
= 9388 9389
imp 9390 89
all 9391
imp 9392 89
+ 9389 1
= 9394 5
imp 9395 89
all 9396
imp 9397 89
= 9388 5
imp 9399 89
all 9400
imp 9401 89
imp 9398 9402
imp 9393 9403
* 1052 127
+ 9405 605
s 9406
+ 9407 1
= 9408 17
imp 9409 89
all 9410
imp 9411 89
= 9408 5
imp 9413 89
all 9414
imp 9415 89
imp 108 9416
imp 9412 9417
all 9418
s 659
spec 125 9420 1418
spec 9419 662 9421
spec 9404 659 9422
+ 2196 653
+ 9424 1
= 9425 9195
imp 9426 89
all 9427
imp 9428 89
= 9371 9424
imp 9430 89
all 9431
imp 9432 89
+ 6097 863
= 9388 9434
imp 9435 89
all 9436
imp 9437 89
+ 9434 1
= 9439 5
imp 9440 89
all 9441
imp 9442 89
imp 9443 9402
imp 9438 9444
+ 658 651
spec 9419 9446 9421
spec 9445 662 9447
+ 2196 651
+ 9449 1
= 9450 9424
imp 9451 89
all 9452
imp 9453 89
= 9371 9449
imp 9455 89
all 9456
imp 9457 89
+ 6097 653
= 9388 9459
imp 9460 89
all 9461
imp 9462 89
+ 9459 1
= 9464 5
imp 9465 89
all 9466
imp 9467 89
imp 9468 9402
imp 9463 9469
+ 658 399
spec 9419 9471 9421
spec 9470 9446 9472
= 9420 9471
= 9370 1
imp 9475 9402
spec 110 9420 1418
spec 9476 9471 9477
= 1 9449
addS 658 112
law 9480
refl 9471
law 9482
subst 9479 9471 9420 9481 9483
mp 9474 9478 9484
mp 9458 9473 9485
= 2197 2196
imp 9487 89
all 9488
imp 9489 89
+ 6097 1
= 9491 6097
imp 9492 89
all 9493
imp 9494 89
+ 6097 5
= 9464 9496
imp 9497 89
all 9498
imp 9499 89
imp 2127 9500
imp 9495 9501
+ 9405 1
= 9503 9405
imp 9504 89
all 9505
imp 9506 89
+ 9405 17
+ 9508 1
+ 9405 5
= 9509 9510
imp 9511 89
all 9512
imp 9513 89
imp 108 9514
imp 9507 9515
all 9516
+ 7269 1
= 9518 112
imp 9519 89
all 9520
imp 9521 89
+ 7269 17
+ 9523 1
= 9524 135
imp 9525 89
all 9526
imp 9527 89
imp 108 9528
imp 9522 9529
all 9530
all 9531
spec 144 658 1418
spec 9532 658 9533
spec 9517 399 9534
spec 9502 651 9535
spec 92 658 1418
mp 9490 9536 9537
mp 657 9538 1418
mp 9454 9486 9539
mp 9433 9448 9540
+ 970 1
= 9542 9195
imp 9543 89
all 9544
imp 9545 89
= 9425 970
imp 9547 89
all 9548
imp 9549 89
= 9439 2209
imp 9551 89
all 9552
imp 9553 89
= 2210 5
imp 9555 89
all 9556
imp 9557 89
imp 9558 9443
imp 9554 9559
+ 9405 1052
+ 9561 1
= 9562 17
imp 9563 89
all 9564
imp 9565 89
= 9562 5
imp 9567 89
all 9568
imp 9569 89
imp 108 9570
imp 9566 9571
all 9572
spec 125 9446 1418
spec 9573 661 9574
spec 9560 662 9575
* 653 168
+ 9577 1
= 9578 970
imp 9579 89
all 9580
imp 9581 89
= 9425 9577
imp 9583 89
all 9584
imp 9585 89
* 863 399
= 9439 9587
imp 9588 89
all 9589
imp 9590 89
+ 9587 1
= 9592 5
imp 9593 89
all 9594
imp 9595 89
imp 9596 9443
imp 9591 9597
* 651 6
spec 9573 9599 9574
spec 9598 661 9600
= 9446 9599
= 9424 1
imp 9603 9443
spec 110 9446 1418
spec 9604 9599 9605
= 1 9577
mulS 651 5
law 9608
refl 9599
law 9610
subst 9607 9599 9446 9609 9611
mp 9602 9606 9612
mp 9586 9601 9613
= 9592 1112
imp 9615 89
all 9616
imp 9617 89
imp 2090 9618
imp 6096 9619
= 3646 1052
imp 9621 89
all 9622
imp 9623 89
= 3652 1796
imp 9625 89
all 9626
imp 9627 89
imp 108 9628
imp 9624 9629
all 9630
= 7168 112
imp 9632 89
all 9633
imp 9634 89
* 4153 17
+ 9636 1
= 9637 148
imp 9638 89
all 9639
imp 9640 89
imp 108 9641
imp 9635 9642
all 9643
all 9644
spec 157 651 1418
spec 9645 651 9646
spec 9631 6 9647
spec 9620 1 9648
mp 6092 9649 6135
mp 186 9650 1418
mp 9582 9614 9651
mp 9550 9576 9652
= 662 662
spec 9544 17 1418
mp 9654 9655 9309
intro 9656
mp 9546 9653 9657
mp 9429 9541 9658
mp 9385 9423 9659
= 662 659
= 9195 1
imp 9662 9398
spec 110 662 1418
spec 9663 659 9664
= 1 9176
refl 659
law 9667
subst 9666 659 465 1418 9668
subst 9662 465 659 9669 1418
mp 9661 9665 9670
mp 9381 9660 9671
mp 9375 9376 9672
intro 9673
imp 204 89
spec 221 1 1418
spec 220 5 9676
mp 9675 9677 1418
mp 186 9674 9678
intro 9679
dne 9680
intro 9681
intro 9682
intro 9683
gen 9684
gen 9685
gen 9686
gen 9687
gen 9688
gen 9689
mp 672 9369 9690
intro 9691
+ 5 253
= 9693 127
spec 8561 253 1418
* 5 521
+ 17 9696
= 9697 1
= 25 42
spec 15 5 1418
spec 9699 253 9700
subst 9698 254 127 9136 9701
mp 9694 9695 9702
intro 9703
mp 8563 1418 9704
intro 9705
gen 9706
mp 257 9129 9707
intro 9708
dne 9709
intro 9710
gen 9711
gen 9712
gen 9713
gen 9714
mp 650 9692 9715
intro 9716
* 6 465
s 9718
* 9719 1
* 8407 17
s 9721
= 9720 9722
imp 9723 89
all 9724
imp 9725 89
imp 2343 9726
all 9727
imp 9728 89
all 9729
imp 204 469
imp 345 9731
all 9732
* 6 605
s 9734
* 9735 1
* 6775 17
s 9737
= 9736 9738
imp 9739 89
all 9740
imp 9741 89
imp 516 9742
all 9743
imp 9744 89
all 9745
imp 9746 89
imp 9733 9747
imp 460 9748
spec 535 17 1418
spec 9749 5 9750
mp 586 9751 1418
mp 593 9752 1418
+ 8412 112
= 5 9754
imp 9755 89
all 9756
imp 9757 89
imp 9758 89
imp 8992 9759
imp 9760 89
imp 789 8064
imp 773 9762
all 9763
all 9764
imp 9765 89
imp 9761 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
s 9131
* 520 465
+ 9773 17
* 9772 9774
+ 465 9775
= 9776 555
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 553 9781
imp 9782 89
* 8438 112
s 9784
* 8437 612
+ 9786 127
* 9785 9787
+ 612 9788
= 9789 614
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 611 9794
imp 9795 89
imp 621 9796
imp 604 9797
all 9798
all 9799
imp 9800 89
imp 9783 9801
imp 9802 89
s 418
* 247 127
+ 9805 5
* 9804 9806
+ 127 9807
spec 9769 9808 1418
= 25 520
imp 9810 89
all 9811
imp 9812 89
spec 2332 247 2333
= 128 520
imp 9815 89
all 9816
imp 9817 89
= 25 127
imp 9819 89
all 9820
imp 9821 89
= 113 465
imp 9823 89
all 9824
imp 9825 89
imp 3003 121
imp 9826 9827
spec 5157 112 5158
spec 9828 247 9829
mp 9822 9830 1418
+ 6660 1
= 9832 520
imp 9833 89
all 9834
imp 9835 89
= 128 6660
imp 9837 89
all 9838
imp 9839 89
* 51 465
= 2570 9841
imp 9842 89
all 9843
imp 9844 89
+ 9841 1
= 9846 5
imp 9847 89
all 9848
imp 9849 89
imp 9850 3003
imp 9845 9851
= 2680 17
imp 9853 89
all 9854
imp 9855 89
imp 108 7865
imp 9856 9857
all 9858
spec 125 112 1418
spec 9859 3270 9860
spec 9852 247 9861
= 112 3270
imp 5483 3003
spec 110 112 1418
spec 9864 3270 9865
= 1 6660
spec 56 112 1418
refl 3270
law 9869
subst 9867 3270 112 9868 9870
mp 9863 9866 9871
mp 9840 9862 9872
= 227 399
imp 9874 89
all 9875
imp 9876 89
= 227 651
imp 9878 89
all 9879
imp 9880 89
= 9846 658
imp 9882 89
all 9883
imp 9884 89
imp 3003 9885
imp 9881 9886
= 227 653
imp 9888 89
all 9889
imp 9890 89
+ 3205 1
= 9892 970
imp 9893 89
all 9894
imp 9895 89
imp 108 9896
imp 9891 9897
all 9898
= 9892 148
imp 9900 89
all 9901
imp 9902 89
imp 108 9903
imp 586 9904
all 9905
all 9906
spec 157 51 1418
spec 9907 168 9908
spec 9899 112 9909
spec 9887 112 9910
spec 336 17 1418
mp 9877 9911 9912
spec 92 112 1418
mp 2662 9913 9914
mp 9836 9873 9915
mp 9818 9831 9916
mp 9813 9814 9917
mp 553 1418 9918
* 1 9806
+ 9920 127
* 9921 248
+ 9922 5
= 9808 9923
spec 9778 9921 1418
s 563
* 9926 9774
+ 465 9927
* 1 9774
+ 9929 465
* 9930 521
+ 9931 17
= 9928 9932
s 8993
* 8406 605
+ 9935 5
* 9934 9936
+ 605 9937
* 1 9936
+ 9939 605
* 9940 8407
+ 9941 5
= 9938 9942
all 9943
s 9016
* 8437 17
+ 9946 5
* 9945 9947
+ 17 9948
* 1 9947
+ 9950 17
* 9951 8438
+ 9952 5
= 9949 9953
all 9954
all 9955
spec 548 247 1418
spec 9956 127 9957
spec 9944 5 9958
spec 9933 1 9959
mp 9924 9925 9960
intro 9961
mp 9780 9919 9962
intro 9963
mp 9783 1418 9964
= 9071 9788
imp 9966 89
all 9967
imp 9968 89
* 7595 1
= 9970 5
imp 9971 89
all 9972
imp 9973 89
+ 780 5
= 9975 7632
imp 9976 89
all 9977
imp 9978 89
imp 9979 89
imp 7631 9980
imp 9981 89
imp 9974 9982
imp 7639 9983
+ 9935 112
* 9722 9985
= 169 7641
imp 9987 89
all 9988
imp 9989 89
+ 7646 17
= 813 9991
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
imp 9990 9996
imp 9997 89
* 7641 1
= 9999 5
imp 10000 89
all 10001
imp 10002 89
+ 813 5
= 10004 9991
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 9990 10009
imp 10010 89
imp 10003 10011
imp 9998 10012
all 10013
= 169 8184
imp 10015 89
all 10016
imp 10017 89
+ 8189 17
= 4145 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10018 10024
imp 10025 89
* 8184 1
= 10027 5
imp 10028 89
all 10029
imp 10030 89
+ 4145 5
= 10032 10019
imp 10033 89
all 10034
imp 10035 89
imp 10036 89
imp 10018 10037
imp 10038 89
imp 10031 10039
imp 10026 10040
all 10041
all 10042
= 4220 555
imp 10044 89
all 10045
imp 10046 89
imp 10047 89
imp 553 10048
imp 10049 89
+ 4220 5
= 10051 555
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
imp 553 10056
imp 10057 89
imp 567 10058
imp 10050 10059
all 10060
all 10061
all 10062
spec 581 605 1418
spec 10063 465 10064
spec 10043 5 10065
spec 10014 1 10066
spec 9984 9986 10067
mp 621 10068 1418
= 9071 9785
imp 10070 89
all 10071
imp 10072 89
* 863 612
s 10074
* 10075 127
s 10076
= 9970 10077
imp 10078 89
all 10079
imp 10080 89
* 10077 5
= 9970 10082
imp 10083 89
all 10084
imp 10085 89
imp 10081 10086
= 9999 17
imp 10088 89
all 10089
imp 10090 89
= 9999 69
imp 10092 89
all 10093
imp 10094 89
imp 10091 10095
all 10096
spec 365 9719 1418
spec 10097 9722 10098
spec 10087 9985 10099
= 7 605
imp 10101 89
all 10102
imp 10103 89
* 6 612
s 10105
* 10106 1
= 10107 10077
imp 10108 89
all 10109
imp 10110 89
imp 10104 10111
spec 10112 5 1418
mp 604 10113 1418
mp 10073 10100 10114
mp 9969 10069 10115
intro 10116
intro 10117
gen 10118
gen 10119
mp 9800 9965 10120
intro 10121
mp 9803 9809 10122
intro 10123
mp 9771 1418 10124
intro 10125
gen 10126
mp 9730 9753 10127
intro 10128
dne 10129
intro 10130
intro 10131
intro 10132
gen 10133
gen 10134
gen 10135
gen 10136
mp 645 9717 10137
intro 10138
mp 553 1418 1418
intro 10140
intro 10141
mp 561 1418 10142
intro 10143
dne 10144
mp 553 1418 10145
mp 559 1418 1418
intro 10147
intro 10148
mp 561 1418 10149
intro 10150
dne 10151
+ 605 17
= 10153 9754
imp 10154 89
all 10155
imp 10156 89
= 8993 17
imp 10158 89
all 10159
+ 8443 127
= 4092 10161
imp 10162 89
all 10163
imp 10164 89
* 8 8407
+ 10166 112
= 10153 10167
spec 10163 8 1418
* 18 8438
+ 10170 127
= 8110 10171
* 5 8407
+ 10173 112
= 1 612
refl 605
law 10176
subst 10175 605 10174 1418 10177
* 17 8438
+ 10179 127
+ 10180 1
= 10181 10171
* 8438 5
= 1 10183
refl 8993
law 10185
subst 10184 8993 17 1418 10186
subst 1001 17 8993 10187 2434
+ 10180 10183
= 10189 1
* 127 465
* 1 10191
* 1 465
* 5 10191
* 5 465
+ 10195 112
+ 10194 10196
+ 5 10197
+ 10193 10198
+ 10192 10199
+ 1 10200
= 1 10171
= 10171 1
+ 10194 10195
+ 5 10204
+ 10193 10205
+ 10192 10206
+ 1 10207
+ 10208 112
* 465 605
* 5 10210
* 5 605
* 17 10210
* 17 605
+ 10213 10214
+ 17 10215
+ 10212 10216
+ 10211 10217
+ 5 10218
+ 10219 127
= 10220 1
+ 10207 112
+ 1 10222
+ 10218 127
+ 5 10224
= 10225 8
= 10224 1
+ 10206 112
+ 10192 10228
+ 10217 127
+ 10211 10230
+ 10211 1
= 10231 10232
= 10230 1
+ 10205 112
+ 10193 10235
+ 10216 127
+ 10212 10237
+ 10212 1
= 10238 10239
= 10237 1
+ 10204 112
+ 5 10242
+ 10215 127
+ 17 10244
= 10245 25
+ 10215 1
+ 10214 1
+ 10213 10248
= 10247 10249
* 605 612
* 112 10251
+ 10252 5
+ 10253 1
+ 10252 8
= 10254 10255
all 10256
spec 23 10194 1418
spec 10257 10195 10258
spec 10250 112 10259
refl 10243
law 10261
subst 10246 10242 10197 10260 10262
+ 10216 1
+ 17 10247
= 10264 10265
+ 112 8
= 159 10267
all 10268
spec 23 5 1418
spec 10269 10204 10270
spec 10266 112 10271
subst 10241 10243 10198 10263 10272
refl 10236
law 10274
subst 10240 10235 10198 10273 10275
+ 10217 1
+ 10212 10264
= 10277 10278
* 17 612
+ 10280 5
+ 10281 1
+ 10280 8
= 10282 10283
all 10284
spec 23 10193 1418
spec 10285 10205 10286
spec 10279 112 10287
subst 10234 10236 10199 10276 10288
refl 10229
law 10290
subst 10233 10228 10199 10289 10291
+ 10218 1
+ 10211 10277
= 10293 10294
* 17 10251
+ 10296 5
+ 10297 1
+ 10296 8
= 10298 10299
all 10300
spec 23 10192 1418
spec 10301 10206 10302
spec 10295 112 10303
subst 10227 10229 10200 10292 10304
refl 10223
law 10306
subst 10226 10222 10200 10305 10307
+ 10219 1
+ 5 10293
= 10309 10310
spec 23 1 1418
spec 22 10207 10312
spec 10311 112 10313
subst 10221 10223 10201 10308 10314
= 10171 3584
= 10170 1
+ 10191 465
+ 51 10318
* 13 10319
+ 5 17
+ 10210 605
+ 51 10322
* 10321 10323
= 10324 1
+ 10192 10193
+ 1 10326
+ 10327 10205
+ 10211 10212
+ 5 10329
+ 10330 10216
= 10331 1
+ 10326 10205
+ 1 10333
+ 10329 10216
+ 5 10335
= 10336 8
+ 10329 1
+ 10211 10239
= 10338 10339
spec 10301 10193 10302
spec 10340 10205 10341
refl 10334
law 10343
subst 10337 10333 10207 10342 10344
+ 10330 1
+ 5 10338
= 10346 10347
spec 22 10326 10312
spec 10348 10205 10349
subst 10332 10334 10208 10345 10350
* 1 10319
* 5 10319
+ 10352 10353
* 5 10323
* 17 10323
+ 10355 10356
= 10357 1
+ 10327 10353
+ 10330 10356
= 10360 10346
= 10356 1
* 5 10318
+ 3917 10363
* 17 51
* 17 10322
+ 10365 10366
= 10367 1
+ 5 10363
+ 17 10366
= 10370 25
+ 10210 1
* 17 10372
+ 10213 70
= 10373 10374
* 112 8
+ 148 354
= 10376 10377
all 10378
spec 74 5 1418
spec 10379 10191 10380
spec 10375 465 10381
refl 10369
law 10383
subst 10371 10363 10204 10382 10384
+ 1 10366
= 10367 10386
refl 10364
law 10388
subst 10387 3917 5 2457 10389
subst 10368 10369 10205 10385 10390
* 17 227
+ 10365 70
= 10392 10393
spec 10379 51 10380
spec 10394 10318 10395
subst 10362 10364 10205 10391 10396
refl 10359
law 10398
subst 10361 10353 10205 10397 10399
+ 1 10356
= 10357 10401
= 10355 1
* 1 10318
+ 52 10404
* 5 10322
+ 3917 10406
= 10407 1
+ 1 10404
+ 5 10406
= 10410 8
* 5 10372
+ 10211 59
= 10412 10413
spec 73 10191 3928
spec 10414 465 10415
refl 10409
law 10417
subst 10411 10404 10326 10416 10418
+ 1 10406
= 10407 10420
refl 10405
law 10422
subst 10421 52 1 3921 10423
subst 10408 10409 10327 10419 10424
spec 3927 10318 3929
subst 10403 10405 10327 10425 10426
refl 10354
law 10428
subst 10402 10352 10327 10427 10429
subst 10358 10359 10328 10400 10430
* 10321 1
+ 59 70
= 10432 10433
spec 80 1 1418
spec 79 5 10435
spec 10434 10319 10436
subst 10325 10354 10328 10431 10437
subst 10325 10328 10208 10351 10438
* 13 8407
* 10321 8438
= 10441 10432
= 8438 1
+ 10318 51
+ 10322 51
= 10445 1
+ 51 465
+ 10191 10447
+ 10210 227
+ 51 10372
= 10449 10450
+ 10251 8
+ 10251 1
+ 5 10453
= 10452 10454
all 10455
spec 34 10191 1418
spec 10456 51 10457
spec 10451 465 10458
+ 10191 4929
+ 605 51
+ 10210 10461
= 10462 10372
+ 1 605
= 2680 10464
spec 15 465 1418
spec 10465 51 10466
refl 10460
law 10468
subst 10463 4929 10447 10467 10469
+ 10322 1
+ 10210 2680
= 10471 10472
+ 10251 5
+ 10474 1
= 10475 10452
all 10476
spec 23 10191 1418
spec 10477 465 10478
spec 10473 51 10479
subst 10446 10460 10448 10470 10480
subst 10446 10448 10319 10459 10481
s 10318
= 1 10445
+ 10318 0
s 10485
+ 10322 0
s 10487
= 10488 193
add0 10318
law 10490
refl 10486
law 10492
subst 10489 10485 10318 10491 10493
addS 10318 0
law 10495
subst 10446 10486 10483 10494 10496
refl 10444
law 10498
subst 10484 10444 10483 10497 10499
= 8438 193
= 8437 1
* 3556 465
* 10447 605
= 10504 1
+ 465 10191
spec 10465 10191 10466
+ 9841 10191
* 51 605
+ 10509 10210
+ 1 10210
= 10510 10511
spec 56 465 1418
refl 10508
law 10514
subst 10512 9841 465 10513 10515
* 10447 1
* 465 1
+ 55 10518
= 10517 10519
spec 1974 127 1975
spec 10520 465 10521
subst 10505 10508 10506 10516 10522
subst 10505 10506 10318 10507 10523
* 1 605
= 8437 10525
= 653 1
= 1 4929
= 4929 1
= 4479 193
add0 127
law 10531
refl 3594
law 10533
subst 10530 3593 127 10532 10534
addS 127 0
law 10536
subst 10529 3594 651 10535 10537
refl 3588
law 10539
subst 10528 3588 651 10538 10540
subst 10527 3588 3556 4935 10541
refl 8406
law 10543
subst 10526 651 3556 10542 10544
subst 10502 10503 10318 10524 10545
refl 8407
law 10547
subst 10501 8406 10318 10546 10548
subst 10443 10483 10444 10500 10549
subst 10443 10444 10319 10482 10550
refl 10440
law 10552
subst 10442 8407 10319 10551 10553
= 10170 8443
spec 9699 1 9700
refl 10166
law 10557
subst 10555 8 13 10556 10558
subst 10317 10440 10320 10554 10559
subst 10317 10320 10208 10439 10560
refl 10167
law 10562
subst 10316 10166 10208 10561 10563
subst 10203 10209 10201 10315 10564
subst 10202 10167 10201 10565 10563
+ 10198 10327
+ 10214 127
+ 10213 10568
+ 17 10569
+ 10570 10330
= 10571 1
+ 10193 10197
+ 10192 10573
+ 1 10574
+ 5 10575
+ 10212 10569
+ 10211 10577
+ 5 10578
+ 17 10579
= 10580 1
+ 5 10574
+ 1 10582
+ 17 10578
+ 5 10584
= 10585 8
= 10584 1
+ 5 10573
+ 10192 10588
+ 17 10577
+ 10211 10590
= 10591 10232
+ 17 10239
+ 10212 25
= 10593 10594
+ 5 113
= 10267 10596
all 10597
spec 34 5 1418
spec 10598 10193 10599
spec 10595 10197 10600
refl 10589
law 10602
subst 10592 10588 10199 10601 10603
+ 17 10232
+ 10211 25
= 10605 10606
spec 10598 10192 10599
spec 10607 10573 10608
subst 10587 10589 10200 10604 10609
refl 10583
law 10611
subst 10586 10582 10200 10610 10612
spec 10598 1 10599
spec 32 10574 10614
subst 10581 10583 10201 10613 10615
+ 10197 10327
+ 5 10617
+ 10569 10330
+ 17 10619
= 10620 25
= 10619 1
+ 10193 10196
+ 10192 10623
+ 1 10624
+ 10194 10625
+ 10212 10568
+ 10211 10627
+ 5 10628
+ 10213 10629
= 10630 1
+ 10194 10624
+ 1 10632
+ 10213 10628
+ 5 10634
= 10635 8
= 10634 1
+ 10194 10623
+ 10192 10638
+ 10213 10627
+ 10211 10640
= 10641 10232
+ 10213 10239
+ 10213 1
+ 10212 10644
= 10643 10645
+ 10252 1
+ 5 10647
= 10255 10648
all 10649
spec 34 10194 1418
spec 10650 10193 10651
spec 10646 10196 10652
refl 10639
law 10654
subst 10642 10638 10573 10653 10655
+ 10213 10232
+ 10211 10644
= 10657 10658
spec 10650 10192 10651
spec 10659 10623 10660
subst 10637 10639 10574 10656 10661
refl 10633
law 10663
subst 10636 10632 10574 10662 10664
+ 10213 8
+ 5 10644
= 10666 10667
spec 10650 1 10651
spec 10668 10624 10669
subst 10631 10633 10575 10665 10670
+ 10196 10327
+ 10194 10672
+ 10568 10330
+ 10213 10674
= 10675 10644
= 10674 1
+ 10193 112
+ 10192 10678
+ 1 10679
+ 10195 10680
+ 10212 127
+ 10211 10682
+ 5 10683
+ 10214 10684
= 10685 1
+ 10195 10679
+ 1 10687
+ 10214 10683
+ 5 10689
= 10690 8
= 10689 1
+ 10195 10678
+ 10192 10693
+ 10214 10682
+ 10211 10695
= 10696 10232
+ 10214 10239
+ 10212 10248
= 10698 10699
* 112 612
+ 10701 8
+ 10701 1
+ 5 10703
= 10702 10704
all 10705
spec 34 10195 1418
spec 10706 10193 10707
spec 10700 112 10708
refl 10694
law 10710
subst 10697 10693 10623 10709 10711
+ 10214 10232
+ 10211 10248
= 10713 10714
spec 10706 10192 10707
spec 10715 10678 10716
subst 10692 10694 10624 10712 10717
refl 10688
law 10719
subst 10691 10687 10624 10718 10720
+ 10214 8
+ 5 10248
= 10722 10723
spec 10706 1 10707
spec 10724 10679 10725
subst 10686 10688 10625 10721 10726
+ 112 10327
+ 10195 10728
+ 127 10330
+ 10214 10730
= 10731 10248
= 10730 1
+ 112 10326
+ 1 10734
+ 127 10329
+ 5 10736
= 10737 8
= 10736 1
+ 112 10193
+ 10192 10740
+ 127 10212
+ 10211 10742
= 10743 10232
spec 3585 10193 3586
refl 10741
law 10746
subst 10744 10740 10678 10745 10747
+ 127 10232
+ 10211 128
= 10749 10750
spec 4924 10192 4925
spec 10751 10193 10752
subst 10739 10741 10679 10748 10753
refl 10735
law 10755
subst 10738 10734 10679 10754 10756
+ 127 8
+ 5 128
= 10758 10759
spec 4924 1 4925
spec 10760 10326 10761
subst 10733 10735 10680 10757 10762
refl 10729
law 10764
subst 10732 10728 10680 10763 10765
+ 10568 1
+ 10214 128
= 10767 10768
+ 10701 5
+ 10770 1
= 10771 10702
all 10772
spec 23 10195 1418
spec 10773 112 10774
spec 10769 10327 10775
subst 10677 10729 10681 10766 10776
subst 10677 10681 10625 10727 10777
refl 10673
law 10779
subst 10676 10672 10625 10778 10780
+ 10569 1
+ 10213 10767
= 10782 10783
spec 10257 10196 10258
spec 10784 10327 10785
subst 10622 10673 10626 10781 10786
subst 10622 10626 10575 10671 10787
refl 10618
law 10789
subst 10621 10617 10575 10788 10790
+ 10570 1
+ 17 10782
= 10792 10793
spec 10269 10197 10270
spec 10794 10327 10795
subst 10572 10618 10576 10791 10796
subst 10572 10576 10201 10616 10797
+ 10198 8993
+ 10570 10183
= 10800 10792
= 10183 1
* 10319 1
* 10323 5
= 10804 1
* 10318 1
+ 55 10806
* 10322 5
+ 228 10808
= 10809 1
+ 1 10806
+ 5 10808
= 10812 8
= 10808 1
* 10191 1
+ 10815 10518
* 10210 5
* 605 5
+ 10817 10818
= 10819 1
+ 10192 10518
+ 10211 10818
= 10822 10232
* 605 1
= 10824 10525
spec 66 465 1418
spec 10825 1 10826
refl 10821
law 10828
subst 10823 10518 10193 10827 10829
+ 1 10818
= 10819 10831
= 10817 1
* 127 10193
* 465 10212
= 10835 1
* 3414 465
* 10195 1
* 5 10518
= 10838 10839
spec 86 1 1418
spec 85 127 10841
spec 10840 465 10842
* 3413 465
* 2562 605
= 10845 10525
= 10518 10193
spec 66 127 1418
spec 10847 1 10848
refl 10844
law 10850
subst 10846 3413 3414 10849 10851
= 1 10845
* 2562 1
* 465 59
= 10854 10855
* 10818 1
* 605 59
= 10857 10858
all 10859
spec 86 127 1418
spec 10860 1 10861
spec 10856 465 10862
subst 10853 10844 10834 10863 10851
subst 10836 10844 10837 10852 10864
subst 10836 10837 10192 10843 10865
* 127 10518
* 465 10818
= 10868 10518
refl 10867
law 10870
subst 10869 10518 10193 10827 10871
* 10210 1
* 465 10824
= 10873 10874
spec 10860 465 10861
spec 10875 1 10876
subst 10833 10867 10834 10872 10877
subst 10833 10834 10192 10866 10878
refl 10816
law 10880
subst 10832 10815 10192 10879 10881
subst 10820 10821 10326 10830 10882
* 10322 1
+ 10873 10824
= 10884 10885
* 10474 1
* 10251 1
+ 10888 59
= 10887 10889
all 10890
spec 80 10191 1418
spec 10891 465 10892
spec 10886 1 10893
subst 10814 10816 10326 10883 10894
refl 10811
law 10896
subst 10813 10806 10326 10895 10897
+ 1 10808
= 10809 10899
refl 10807
law 10901
subst 10900 55 1 3253 10902
subst 10810 10811 10327 10898 10903
* 10323 1
+ 55 10884
= 10905 10906
spec 1974 10318 1975
spec 10907 1 10908
subst 10805 10807 10327 10904 10909
= 10183 64
subst 10911 8407 10319 10551 10186
subst 10802 10803 10327 10910 10912
refl 10799
law 10914
subst 10801 8993 10327 10913 10915
+ 1 10183
= 10189 10917
= 10180 1
= 10180 3584
= 10179 1
= 10179 70
refl 10173
law 10923
subst 10922 8407 10319 10551 10924
subst 10921 10353 10205 10397 10925
refl 10174
law 10927
subst 10920 10173 10205 10926 10928
subst 10919 10235 10198 10273 10929
+ 10174 8993
refl 10931
law 10932
subst 10918 10174 10198 10930 10933
subst 10190 10799 10567 10916 10934
subst 10190 10567 10201 10798 10935
subst 10190 10201 10167 10566 10936
subst 10182 8993 17 10188 10937
subst 10172 10174 605 10178 10938
mp 10168 10169 10939
intro 10940
mp 10165 1418 10941
intro 10942
gen 10943
mp 10160 1418 10944
intro 10945
dne 10946
mp 10157 1418 10947
intro 10948
gen 10949
mp 558 10152 10950
intro 10951
dne 10952
mp 572 10146 10953
intro 10954
intro 10955
intro 10956
gen 10957
gen 10958
gen 10959
gen 10960
gen 10961
mp 582 10139 10962
intro 10963
+ 2511 17
* 756 10965
+ 112 10966
= 10967 1
* 1 3401
* 17 112
* 1 10970
* 17 2474
* 1 10972
+ 17 10970
+ 5 10974
+ 10973 10975
+ 10971 10976
+ 10969 10977
+ 64 10978
* 5 10965
+ 10980 112
* 10981 651
+ 10982 17
= 1 10983
= 10983 1
+ 10973 10974
+ 10971 10986
+ 10969 10987
+ 64 10988
+ 10989 5
* 5 3406
* 112 127
* 5 10992
* 112 2527
* 5 10994
+ 112 10992
+ 10995 10996
+ 10993 10997
+ 10991 10998
+ 2399 10999
+ 11000 17
= 11001 1
+ 10988 5
+ 64 11003
+ 10999 17
+ 2399 11005
+ 2399 1
= 11006 11007
= 11005 1
+ 10987 5
+ 10969 11010
+ 10998 17
+ 10991 11012
+ 10991 1
= 11013 11014
= 11012 1
+ 10986 5
+ 10971 11017
+ 10997 17
+ 10993 11019
+ 10993 1
= 11020 11021
= 11019 1
+ 10974 5
+ 10973 11024
+ 10996 17
+ 10995 11026
+ 10995 1
= 11027 11028
= 11026 1
+ 5 10970
+ 17 11031
+ 112 25
+ 17 113
= 11033 11034
all 10760
spec 34 17 1418
spec 11036 5 11037
spec 11035 10970 11038
+ 10970 5
+ 17 11040
+ 10992 17
+ 112 11042
= 11043 113
+ 10992 1
+ 1 10992
= 11045 11046
spec 15 10970 1418
spec 11047 5 11048
refl 11041
law 11050
subst 11044 11040 11031 11049 11051
+ 10996 1
+ 112 11045
= 11053 11054
+ 7933 1
= 11056 10758
all 11057
spec 23 17 1418
spec 11058 10970 11059
spec 11055 5 11060
subst 11030 11041 11032 11052 11061
subst 11030 11032 10975 11039 11062
refl 11025
law 11064
subst 11029 11024 10975 11063 11065
+ 10997 1
+ 10995 11053
= 11067 11068
* 127 2639
* 17 11070
+ 11071 5
+ 11072 1
+ 11071 8
= 11073 11074
all 11075
spec 23 10973 1418
spec 11076 10974 11077
spec 11069 5 11078
subst 11023 11025 10976 11066 11079
refl 11018
law 11081
subst 11022 11017 10976 11080 11082
+ 10998 1
+ 10993 11067
= 11084 11085
* 17 10191
+ 11087 5
+ 11088 1
+ 11087 8
= 11089 11090
all 11091
spec 23 10971 1418
spec 11092 10986 11093
spec 11086 5 11094
subst 11016 11018 10977 11083 11095
refl 11011
law 11097
subst 11015 11010 10977 11096 11098
+ 10999 1
+ 10991 11084
= 11100 11101
* 112 465
* 17 11103
+ 11104 5
+ 11105 1
+ 11104 8
= 11106 11107
all 11108
spec 23 10969 1418
spec 11109 10987 11110
spec 11102 5 11111
subst 11009 11011 10978 11099 11112
refl 11004
law 11114
subst 11008 11003 10978 11113 11115
+ 11000 1
+ 2399 11100
= 11117 11118
+ 11040 1
+ 10970 8
= 11120 11121
all 11122
spec 23 64 1418
spec 11123 10988 11124
spec 11119 5 11125
subst 11002 11004 10979 11116 11126
= 10983 42
= 10982 1
+ 10971 17
+ 64 11130
* 11131 3554
+ 10993 112
+ 2399 11133
* 11134 3556
= 11135 1
+ 64 10969
+ 11137 10987
+ 2399 10991
+ 11139 1
+ 2399 11014
= 11140 11141
spec 11123 10969 11124
spec 11142 10987 11143
* 64 3554
* 11130 3554
+ 11145 11146
* 2399 3556
* 11133 3556
+ 11148 11149
= 11150 1
+ 11137 11146
+ 11139 11149
= 11153 11140
= 11149 1
+ 10971 10973
+ 11156 10974
+ 10993 10995
+ 11158 1
+ 10993 11028
= 11159 11160
spec 11092 10973 11093
spec 11161 10974 11162
* 10971 3554
* 17 3554
+ 11164 11165
* 10993 3556
* 112 3556
+ 11167 11168
= 11169 1
+ 11156 11165
+ 11158 11168
= 11172 11159
= 11168 1
+ 10365 10970
* 112 51
+ 11176 10992
= 11177 11046
spec 53 17 1418
refl 11175
law 11180
subst 11178 10365 17 11179 11181
* 112 227
+ 11176 354
= 11183 11184
* 127 8
+ 2551 3413
= 11186 11187
all 11188
spec 74 17 1418
spec 11189 51 11190
spec 11185 112 11191
subst 11174 11175 10974 11182 11192
refl 11171
law 11194
subst 11173 11165 10974 11193 11195
+ 1 11168
= 11169 11197
= 11167 1
* 10971 51
* 10971 112
+ 11200 11201
* 10993 51
* 10993 127
+ 11203 11204
= 11205 1
+ 10971 11201
+ 10993 11204
= 11208 11021
= 11204 1
* 10970 112
* 1 11211
* 10992 127
* 5 11213
= 11214 59
* 10992 1
* 112 3413
= 11216 11217
* 2551 1
* 127 59
= 11219 11220
all 11221
spec 86 17 1418
spec 11222 112 11223
spec 11218 112 11224
refl 11212
law 11226
subst 11215 11211 10972 11225 11227
* 10993 1
* 5 11216
= 11229 11230
spec 85 10970 10841
spec 11231 112 11232
subst 11210 11212 10973 11228 11233
refl 11207
law 11235
subst 11209 11201 10973 11234 11236
+ 1 11204
= 11205 11238
spec 53 10971 1418
refl 11202
law 11241
subst 11239 11200 10971 11240 11242
subst 11206 11207 11156 11237 11243
* 10993 227
+ 11203 11229
= 11245 11246
* 11087 8
* 11087 5
* 11087 1
+ 11249 11250
= 11248 11251
all 11252
spec 74 10971 1418
spec 11253 51 11254
spec 11247 112 11255
subst 11199 11202 11156 11244 11256
refl 11166
law 11258
subst 11198 11164 11156 11257 11259
subst 11170 11171 11157 11196 11260
* 11133 1
+ 11229 354
= 11262 11263
* 11088 1
+ 11250 59
= 11265 11266
all 11267
spec 80 10971 1418
spec 11268 17 11269
spec 11264 3554 11270
subst 11155 11166 11157 11261 11271
subst 11155 11157 10987 11163 11272
refl 11152
law 11274
subst 11154 11146 10987 11273 11275
+ 1 11149
= 11150 11277
= 11148 1
* 64 51
* 64 112
+ 11280 11281
* 2399 51
* 2399 127
+ 11283 11284
= 11285 1
+ 64 11281
+ 2399 11284
= 11288 11007
* 2399 1
* 5 70
= 11290 11291
spec 85 5 10841
spec 11292 112 11293
refl 11287
law 11295
subst 11289 11281 10969 11294 11296
+ 1 11284
= 11285 11298
spec 53 64 1418
refl 11282
law 11301
subst 11299 11280 64 11300 11302
subst 11286 11287 11137 11297 11303
* 2399 227
+ 11283 11290
= 11305 11306
* 10970 8
* 10970 5
* 10970 1
+ 11309 11310
= 11308 11311
all 11312
spec 74 64 1418
spec 11313 51 11314
spec 11307 112 11315
subst 11279 11282 11137 11304 11316
refl 11147
law 11318
subst 11278 11145 11137 11317 11319
subst 11151 11152 11138 11276 11320
* 11134 1
+ 11290 11262
= 11322 11323
* 11040 1
+ 11310 59
= 11325 11326
all 11327
spec 80 64 1418
spec 11328 11130 11329
spec 11324 3554 11330
subst 11136 11147 11138 11321 11331
subst 11136 11138 10989 11144 11332
* 11131 399
* 11134 651
= 11335 11322
refl 11334
law 11337
subst 11336 399 3554 3607 11338
* 1 651
= 10982 11340
= 10981 1
+ 64 10971
+ 11343 17
+ 2399 10993
+ 11345 1
+ 2399 11021
= 11346 11347
spec 11123 10971 11124
spec 11348 17 11349
= 10981 8110
= 10980 1
* 1 11031
* 5 25
+ 2399 59
= 11354 11355
spec 73 5 3928
spec 11356 10970 11357
= 10980 59
= 10965 1
= 10965 42
spec 3415 17 3416
refl 538
law 11363
subst 11361 449 10970 11362 11364
subst 11360 11040 11031 11049 11365
refl 541
law 11367
subst 11359 538 11031 11366 11368
subst 11352 11353 11343 11358 11369
refl 542
law 11371
subst 11351 541 11343 11370 11372
subst 11342 11344 11131 11350 11373
refl 543
law 11375
subst 11341 542 11131 11374 11376
subst 11129 11334 11132 11339 11377
subst 11129 11132 10989 11333 11378
refl 544
law 11380
subst 11128 543 10989 11379 11381
subst 10985 10990 10979 11127 11382
subst 10984 544 10979 11383 11381
+ 10973 11031
+ 10971 11385
+ 10969 11386
+ 64 11387
+ 17 11388
+ 17 10992
+ 10995 11390
+ 10993 11391
+ 10991 11392
+ 2399 11393
+ 112 11394
= 11395 1
+ 17 11387
+ 64 11397
+ 112 11393
+ 2399 11399
= 11400 11007
= 11399 1
+ 17 11386
+ 10969 11403
+ 112 11392
+ 10991 11405
= 11406 11014
= 11405 1
+ 17 11385
+ 10971 11409
+ 112 11391
+ 10993 11411
= 11412 11021
= 11411 1
+ 10973 11032
+ 112 11390
+ 10995 11416
= 11417 11028
refl 11415
law 11419
subst 11418 11032 10975 11039 11420
+ 112 11028
+ 10995 113
= 11422 11423
spec 11036 10973 11037
spec 11424 11031 11425
subst 11414 11415 10976 11421 11426
refl 11410
law 11428
subst 11413 11409 10976 11427 11429
+ 112 11021
+ 10993 113
= 11431 11432
spec 11036 10971 11037
spec 11433 11385 11434
subst 11408 11410 10977 11430 11435
refl 11404
law 11437
subst 11407 11403 10977 11436 11438
+ 112 11014
+ 10991 113
= 11440 11441
spec 11036 10969 11037
spec 11442 11386 11443
subst 11402 11404 10978 11439 11444
refl 11398
law 11446
subst 11401 11397 10978 11445 11447
+ 112 11007
+ 2399 113
= 11449 11450
spec 11036 64 11037
spec 11451 11387 11452
subst 11396 11398 10979 11448 11453
= 10967 113
= 10966 1
* 1 112
+ 1 11457
+ 51 11458
* 11459 11031
* 5 127
+ 5 11461
+ 51 11462
* 11463 11390
= 11464 1
+ 10969 11156
+ 64 11466
+ 11031 11467
+ 10991 11158
+ 2399 11469
+ 11390 11470
= 11471 1
+ 10973 10970
+ 10971 11473
+ 10969 11474
+ 64 11475
+ 5 11476
+ 10995 10992
+ 10993 11478
+ 10991 11479
+ 2399 11480
+ 17 11481
= 11482 1
+ 5 11475
+ 64 11484
+ 17 11480
+ 2399 11486
= 11487 11007
= 11486 1
+ 5 11474
+ 10969 11490
+ 17 11479
+ 10991 11492
= 11493 11014
= 11492 1
+ 5 11473
+ 10971 11496
+ 17 11478
+ 10993 11498
= 11499 11021
+ 17 11028
+ 10995 25
= 11501 11502
spec 10598 10973 10599
spec 11503 10970 11504
refl 11497
law 11506
subst 11500 11496 11385 11505 11507
+ 17 11021
+ 10993 25
= 11509 11510
spec 10598 10971 10599
spec 11511 11473 11512
subst 11495 11497 11386 11508 11513
refl 11491
law 11515
subst 11494 11490 11386 11514 11516
+ 17 11014
+ 10991 25
= 11518 11519
spec 10598 10969 10599
spec 11520 11474 11521
subst 11489 11491 11387 11517 11522
refl 11485
law 11524
subst 11488 11484 11387 11523 11525
+ 17 11007
+ 2399 25
= 11527 11528
spec 10598 64 10599
spec 11529 11475 11530
subst 11483 11485 11388 11526 11531
+ 10970 11467
+ 5 11533
+ 10992 11470
+ 17 11535
= 11536 25
= 11535 1
+ 10970 11466
+ 64 11539
+ 10992 11469
+ 2399 11541
= 11542 11007
= 11541 1
+ 10970 11156
+ 10969 11545
+ 10992 11158
+ 10991 11547
= 11548 11014
= 11547 1
+ 10970 10973
+ 10971 11551
+ 10992 10995
+ 10993 11553
= 11554 11021
spec 11047 10973 11048
refl 11552
law 11557
subst 11555 11551 11473 11556 11558
+ 10992 11021
+ 10993 11045
= 11560 11561
+ 10191 8
+ 10191 1
+ 5 11564
= 11563 11565
all 11566
spec 34 10970 1418
spec 11567 10971 11568
spec 11562 10973 11569
subst 11550 11552 11474 11559 11570
refl 11546
law 11572
subst 11549 11545 11474 11571 11573
+ 10992 11014
+ 10991 11045
= 11575 11576
spec 11567 10969 11568
spec 11577 11156 11578
subst 11544 11546 11475 11574 11579
refl 11540
law 11581
subst 11543 11539 11475 11580 11582
+ 10992 11007
+ 2399 11045
= 11584 11585
spec 11567 64 11568
spec 11586 11466 11587
subst 11538 11540 11476 11583 11588
refl 11534
law 11590
subst 11537 11533 11476 11589 11591
+ 11390 1
+ 17 11045
= 11593 11594
spec 10269 10970 10270
spec 11595 11467 11596
subst 11472 11534 11477 11592 11597
subst 11472 11477 11388 11532 11598
* 51 11031
* 11458 11031
+ 11600 11601
* 51 11390
* 11462 11390
+ 11603 11604
= 11605 1
+ 11031 11601
+ 11390 11604
= 11608 11593
= 11604 1
+ 10969 10973
+ 11343 11611
+ 10991 10995
+ 11345 11613
= 11614 1
+ 10971 11611
+ 64 11616
+ 10993 11613
+ 2399 11618
= 11619 11007
+ 10993 11014
+ 10991 11021
= 11621 11622
+ 11087 1
+ 5 11624
= 11090 11625
all 11626
spec 34 10971 1418
spec 11627 10969 11628
spec 11623 10973 11629
refl 11617
law 11631
subst 11620 11616 11466 11630 11632
spec 11348 11611 11349
subst 11615 11617 11467 11633 11634
* 11457 11031
+ 11353 11636
* 5 11390
* 11461 11390
+ 11638 11639
= 11640 1
+ 11343 11636
+ 11345 11639
= 11643 11346
= 11639 1
* 11457 5
* 11457 10970
+ 11646 11647
* 11461 17
* 11461 10992
+ 11649 11650
= 11651 1
+ 10969 11647
+ 10991 11650
= 11654 11014
= 11650 1
* 112 10970
* 1 11657
* 127 10992
* 5 11659
= 11660 59
= 11659 1
* 449 112
* 2511 127
= 11664 3414
refl 11663
law 11666
subst 11665 449 10970 11362 11667
= 1 11664
* 2511 1
* 127 354
= 11670 11671
all 10856
spec 86 112 1418
spec 11673 17 11674
spec 11672 112 11675
subst 11669 11663 11657 11676 11667
subst 11662 11663 11211 11668 11677
subst 11662 11211 10972 11225 11678
refl 11658
law 11680
subst 11661 11657 10972 11679 11681
* 11461 1
* 5 3413
= 11683 11684
spec 85 112 10841
spec 11685 10970 11686
subst 11656 11658 10973 11682 11687
refl 11653
law 11689
subst 11655 11647 10973 11688 11690
+ 1 11650
= 11651 11692
= 11649 1
* 1 148
* 5 146
= 11696 59
refl 11695
law 11698
subst 11697 148 3401 3417 11699
spec 11685 5 11686
subst 11694 11695 10969 11700 11701
refl 11648
law 11703
subst 11693 11646 10969 11702 11704
subst 11652 11653 11611 11691 11705
* 11461 25
+ 11649 11683
= 11707 11708
* 17 465
* 11710 8
* 11710 5
* 11710 1
+ 11712 11713
= 11711 11714
all 11715
spec 74 11457 1418
spec 11716 5 11717
spec 11709 10970 11718
subst 11645 11648 11611 11706 11719
refl 11642
law 11721
subst 11644 11636 11611 11720 11722
+ 1 11639
= 11640 11724
refl 11637
law 11726
subst 11725 11353 11343 11358 11727
subst 11641 11642 11612 11723 11728
* 11462 1
+ 59 11683
= 11730 11731
spec 79 11457 10435
spec 11732 11031 11733
subst 11610 11637 11612 11729 11734
subst 11610 11612 11467 11635 11735
refl 11607
law 11737
subst 11609 11601 11467 11736 11738
+ 1 11604
= 11605 11740
= 11603 1
* 51 10970
+ 228 11743
* 51 10992
+ 3205 11745
= 11746 1
+ 5 11743
+ 17 11745
= 11749 25
spec 56 10970 1418
refl 11748
law 11752
subst 11750 11743 10970 11751 11753
+ 1 11745
= 11746 11755
refl 11744
law 11757
subst 11756 228 5 3570 11758
subst 11747 11748 11031 11754 11759
* 51 25
+ 3205 55
= 11761 11762
spec 1954 5 1955
spec 11763 10970 11764
subst 11742 11744 11031 11760 11765
refl 11602
law 11767
subst 11741 11600 11031 11766 11768
subst 11606 11607 11468 11739 11769
* 11463 1
+ 55 11730
= 11771 11772
spec 1974 11458 1975
spec 11773 11031 11774
subst 11465 11602 11468 11770 11775
subst 11465 11468 11388 11599 11776
* 11459 538
* 11463 10965
= 11779 11771
refl 11778
law 11781
subst 11780 538 11031 11366 11782
* 1 10965
= 10966 11784
= 756 1
+ 11458 51
+ 11462 51
= 11788 1
+ 51 11457
+ 1 11790
+ 5 227
= 11792 1922
spec 34 1 1418
spec 33 51 11794
spec 11793 11457 11795
+ 11457 51
+ 1 11797
+ 11461 51
+ 5 11799
= 11800 8
+ 11461 1
+ 1 11461
= 11802 11803
spec 15 11457 1418
spec 11804 51 11805
refl 11798
law 11807
subst 11801 11797 11790 11806 11808
+ 11462 1
+ 5 11802
= 11810 11811
spec 22 11457 10312
spec 11812 51 11813
subst 11789 11798 11791 11809 11814
subst 11789 11791 11459 11796 11815
s 11458
= 1 11788
+ 11458 0
s 11819
+ 11462 0
s 11821
= 11822 193
add0 11458
law 11824
refl 11820
law 11826
subst 11823 11819 11458 11825 11827
addS 11458 0
law 11829
subst 11789 11820 11817 11828 11830
refl 11787
law 11832
subst 11818 11787 11817 11831 11833
= 756 193
= 658 1
* 3554 1
* 3556 5
= 11838 1
+ 55 354
+ 228 2551
= 11841 1
+ 1 354
+ 5 2551
= 11844 8
spec 3415 1 3416
refl 11843
law 11847
subst 11845 354 11457 11846 11848
+ 1 2551
= 11841 11850
refl 11840
law 11852
subst 11851 55 1 3253 11853
subst 11842 11843 11458 11849 11854
spec 3577 1 3578
subst 11839 11840 11458 11855 11856
= 658 64
refl 404
law 11859
subst 11858 399 3554 3607 11860
subst 11836 11837 11458 11857 11861
refl 537
law 11863
subst 11835 404 11458 11862 11864
subst 11786 11817 11787 11834 11865
subst 11786 11787 11459 11816 11866
refl 539
law 11868
subst 11785 537 11459 11867 11869
subst 11456 11778 11460 11783 11870
subst 11456 11460 11388 11777 11871
refl 540
law 11873
subst 11455 539 11388 11872 11874
subst 10968 11389 10979 11454 11875
subst 10968 10979 544 11384 11876
gen 11877
gen 11878
gen 11879
gen 11880
mp 549 10964 11881
intro 11882
imp 516 9726
all 11884
imp 11885 89
all 11886
imp 11887 89
imp 204 11888
all 11889
spec 11889 1 1418
mp 92 11891 3312
intro 11892
imp 403 9726
all 11894
imp 11895 89
all 11896
imp 11897 89
imp 219 11898
imp 11889 11899
all 11900
= 7 0
imp 11902 89
all 11903
imp 11904 89
imp 11905 527
all 11906
imp 11907 89
all 11908
imp 11909 89
imp 97 11910
ind 11889
* 6 112
s 11913
* 11914 1
* 248 0
s 11916
= 11915 11917
imp 11918 89
all 11919
imp 11920 89
imp 11905 11921
all 11922
spec 11908 0 1418
spec 181 1 1418
imp 97 186
imp 246 11926
spec 3220 0 3222
spec 11927 1 11928
mp 11905 11929 1418
mp 97 11930 1835
mp 180 11925 11931
intro 11932
dne 11933
intro 11934
gen 11935
mp 11923 11924 11936
intro 11937
intro 11938
mp 11911 11912 11939
spec 8952 5 8953
mp 102 11941 8955
mp 219 11942 1418
mp 204 1418 11943
= 7 651
imp 11945 89
all 11946
imp 11947 89
* 8438 17
s 11949
= 9736 11950
imp 11951 89
all 11952
imp 11953 89
imp 11948 11954
all 11955
imp 11956 89
all 11957
imp 11958 89
* 481 5
= 11960 9934
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
* 607 5
= 11967 9945
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
all 11972
imp 11973 89
imp 2343 11974
imp 2662 11975
imp 8436 11976
imp 8433 11977
imp 8002 5458
imp 345 11979
all 11980
* 775 5
s 9970
= 11982 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 219 11990
imp 8563 11991
imp 11981 11992
imp 8482 11993
all 11994
= 227 612
imp 11996 89
all 11997
imp 11998 89
= 59 780
imp 12000 89
all 12001
imp 12002 89
imp 464 12003
imp 345 12004
all 12005
* 808 5
* 7715 1
s 12008
= 12007 12009
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
all 12014
imp 12015 89
imp 219 12016
imp 476 12017
imp 12006 12018
imp 11999 12019
all 12020
all 12021
spec 497 112 1418
spec 12022 17 12023
spec 11995 17 12024
spec 11978 5 12025
mp 460 12026 1418
mp 472 12027 1418
mp 2658 12028 2699
mp 830 12029 1418
= 7 653
imp 12031 89
all 12032
imp 12033 89
* 10075 17
s 12035
= 10107 12036
imp 12037 89
all 12038
imp 12039 89
imp 12034 12040
all 12041
imp 12042 89
all 12043
imp 12044 89
= 7 863
imp 12046 89
all 12047
imp 12048 89
* 8707 1
* 8738 17
s 12051
= 12050 12052
imp 12053 89
all 12054
imp 12055 89
imp 12049 12056
all 12057
imp 12058 89
all 12059
imp 12060 89
* 127 12036
+ 12062 17
* 10075 12063
s 12064
= 10107 12065
imp 12066 89
all 12067
imp 12068 89
imp 12034 12069
all 12070
* 17 9934
+ 12072 1
spec 12059 12073 1418
* 808 1
= 12075 5
imp 12076 89
all 12077
imp 12078 89
s 10183
* 9785 12080
* 112 12080
+ 12082 5
* 8438 12083
s 12084
= 1 12065
* 10075 1
s 12087
* 127 12088
+ 12089 1
* 10075 12090
s 12091
* 10077 12088
= 12092 12093
* 8738 1
s 12095
* 5 12096
+ 12097 1
* 8738 12098
s 12099
* 8738 5
s 12101
* 12102 12096
= 12100 12103
all 12104
spec 508 8438 1418
spec 12105 112 12106
spec 12094 5 12107
refl 12085
law 12109
subst 12086 12085 12081 12108 12110
imp 5060 89
* 10077 12036
= 10107 12113
imp 12114 89
all 12115
imp 12116 89
* 8738 465
s 12118
= 12075 12119
imp 12120 89
all 12121
imp 12122 89
* 12119 5
= 12075 12124
imp 12125 89
all 12126
imp 12127 89
imp 12123 12128
= 10027 17
imp 12130 89
all 12131
imp 12132 89
= 10027 69
imp 12134 89
all 12135
imp 12136 89
imp 12133 12137
all 12138
* 193 605
s 12140
spec 365 12141 1418
spec 12139 9785 12142
spec 12129 12080 12143
= 7 465
imp 12145 89
all 12146
imp 12147 89
= 12050 12119
imp 12149 89
all 12150
imp 12151 89
imp 10104 12152
spec 12153 1 1418
spec 209 127 2921
spec 368 1 1418
spec 367 127 12156
mp 12034 12157 1418
mp 7858 12155 12158
mp 12112 12159 1418
mp 12148 12154 12160
mp 10111 12144 12161
mp 12117 1418 12162
intro 12163
* 8738 112
s 12165
* 12119 12166
= 12050 12167
imp 12168 89
all 12169
imp 12170 89
subst 1090 1 127 1418 2455
* 863 780
s 12173
* 12174 1
= 12175 5
imp 12176 89
all 12177
imp 12178 89
* 12080 9785
= 1 12113
* 10077 1
* 1 10077
= 12182 12183
spec 66 9785 1418
spec 12184 12080 12185
refl 12081
law 12187
subst 12181 12081 12180 12186 12188
* 7685 1
= 12190 12036
imp 12191 89
all 12192
imp 12193 89
= 12175 12166
imp 12195 89
all 12196
imp 12197 89
* 12166 5
= 12175 12199
imp 12200 89
all 12201
imp 12202 89
imp 12198 12203
* 1052 813
s 12205
* 12206 1
= 12207 17
imp 12208 89
all 12209
imp 12210 89
= 12207 69
imp 12212 89
all 12213
imp 12214 89
imp 12211 12215
all 12216
spec 365 7656 1418
spec 12217 12080 12218
spec 12204 9785 12219
* 7656 17
= 12221 12080
spec 12192 17 1418
mp 12222 12223 1418
intro 12224
mp 12194 12220 12225
subst 12179 12180 12081 12189 12226
subst 12171 127 1 12172 12227
mp 12117 1418 12228
intro 12229
mp 12112 12164 12230
intro 12231
dne 12232
subst 12079 12081 12085 12111 12233
intro 12234
gen 12235
mp 12071 12074 12236
intro 12237
mp 12061 1418 12238
intro 12239
gen 12240
mp 11963 1418 12241
intro 12242
dne 12243
mp 12045 1418 12244
intro 12245
gen 12246
mp 11966 12030 12247
intro 12248
dne 12249
mp 11959 1418 12250
intro 12251
gen 12252
mp 11887 11944 12253
intro 12254
dne 12255
intro 12256
intro 12257
gen 12258
mp 11901 11940 12259
mp 11890 11893 12260
intro 12261
intro 12262
gen 12263
gen 12264
mp 536 11883 12265
intro 12266
* 17 3367
+ 12268 5
* 112 12269
s 12270
= 12271 1
* 5 1350
* 1 12273
+ 2402 2399
+ 12274 12275
+ 51 12276
s 449
* 12278 3367
= 1 12279
= 12279 1
+ 51 2399
+ 51 2402
* 12282 12283
+ 51 10970
* 12285 3402
= 12286 1
+ 12274 2399
+ 12283 12288
* 5 10972
+ 12290 10970
+ 3402 12291
= 12292 1
+ 2402 12288
+ 51 12294
+ 3401 12291
+ 51 12296
= 12297 227
+ 12290 1
+ 3401 12299
+ 3401 1
+ 12290 12301
= 12300 12302
+ 3406 8
+ 5 3407
= 12304 12305
all 12306
spec 34 2402 1418
spec 12307 12274 12308
spec 12303 2399 12309
refl 12295
law 12311
subst 12298 12294 12276 12310 12312
+ 3402 1
+ 51 12301
= 12314 12315
spec 1924 2402 1925
spec 12316 12288 12317
subst 12293 12295 12277 12313 12318
* 51 12283
* 2399 12283
+ 12320 12321
* 51 3402
* 10970 3402
+ 12323 12324
= 12325 1
+ 12283 12321
+ 3402 12324
= 12328 12314
= 12324 1
+ 2399 12274
+ 10970 1
+ 1 10970
= 12332 12333
spec 15 2399 1418
spec 12334 12274 12335
* 2399 2402
+ 11283 12337
* 10970 51
* 10970 3401
+ 12339 12340
= 12341 1
+ 2399 12337
+ 10970 12340
= 12344 12332
= 12340 1
* 1 1350
* 5 12347
* 5 2474
* 17 12349
= 12350 1
* 64 1350
spec 11292 1350 11293
* 59 1350
* 69 2474
* 1 2474
= 12355 12356
refl 12354
law 12358
subst 12357 59 64 2405 12359
= 1 12355
* 148 1
* 112 59
= 12362 12363
all 12364
spec 86 5 1418
spec 12365 1 12366
spec 84 1350 12367
subst 12361 12354 12348 12368 12359
subst 12351 12354 12352 12360 12369
subst 12351 12352 12274 12353 12370
* 17 2402
* 5 12372
* 112 3401
* 17 12374
= 12375 70
= 12374 1
* 2402 17
* 3401 1
* 5 354
= 12379 12380
spec 85 17 10841
spec 12381 17 12382
* 70 17
* 148 112
= 12385 11457
= 354 11457
spec 66 17 1418
spec 12387 1 12388
refl 12384
law 12390
subst 12386 70 2402 12389 12391
= 1 12385
spec 11222 1 11223
spec 12364 17 12394
subst 12393 12384 12372 12395 12391
subst 12377 12384 12378 12392 12396
subst 12377 12378 12347 12383 12397
refl 12373
law 12399
subst 12376 12372 12347 12398 12400
* 17 354
= 11310 12402
spec 12365 17 12366
spec 12403 2402 12404
subst 12346 12373 12348 12401 12405
subst 12346 12348 12274 12371 12406
refl 12343
law 12408
subst 12345 12337 12274 12407 12409
+ 1 12340
= 12341 12411
spec 53 2399 1418
refl 12338
law 12414
subst 12412 11283 2399 12413 12415
subst 12342 12343 12331 12410 12416
* 10970 227
+ 12339 11310
= 12418 12419
* 10992 8
* 10992 5
+ 12422 11216
= 12421 12423
all 12424
spec 74 2399 1418
spec 12425 51 12426
spec 12420 2402 12427
subst 12330 12338 12331 12417 12428
subst 12330 12331 12288 12336 12429
refl 12327
law 12431
subst 12329 12321 12288 12430 12432
+ 1 12324
= 12325 12434
= 12323 1
* 51 2402
+ 1195 12437
* 51 3401
+ 1195 12439
= 12440 1
+ 51 12437
+ 51 12439
= 12443 227
spec 56 2402 1418
refl 12442
law 12446
subst 12444 12437 2402 12445 12447
+ 1 12439
= 12440 12449
refl 12438
law 12451
subst 12450 1195 51 1938 12452
subst 12441 12442 12283 12448 12453
spec 1950 2402 1956
subst 12436 12438 12283 12454 12455
refl 12322
law 12457
subst 12435 12320 12283 12456 12458
subst 12326 12327 12289 12433 12459
* 12285 1
+ 55 11310
= 12461 12462
spec 1974 2399 1975
spec 12463 12283 12464
subst 12287 12322 12289 12460 12465
subst 12287 12289 12277 12319 12466
* 12282 499
* 12285 3367
= 12469 12461
= 3367 1
+ 2402 51
+ 1 3401
= 12301 12473
spec 15 2402 1418
spec 12474 51 12475
s 2402
= 1 3405
= 3405 1
+ 2402 0
s 12480
= 3428 193
add0 2402
law 12483
refl 12481
law 12485
subst 12482 12480 2402 12484 12486
addS 2402 0
law 12488
subst 12479 12481 12477 12487 12489
refl 12472
law 12491
subst 12478 12472 12477 12490 12492
= 3367 193
refl 499
law 12495
subst 12494 70 2402 12389 12496
subst 12471 12477 12472 12493 12497
subst 12471 12472 12283 12476 12498
refl 12468
law 12500
subst 12470 499 12283 12499 12501
* 1 3367
= 12279 12503
= 12278 1
+ 2399 51
spec 12334 51 12335
s 2399
+ 10970 51
= 1 12509
= 12509 1
+ 2399 0
s 12512
+ 10970 0
s 12514
= 12515 193
add0 2399
law 12517
refl 12513
law 12519
subst 12516 12512 2399 12518 12520
addS 2399 0
law 12522
subst 12511 12513 12508 12521 12523
refl 12506
law 12525
subst 12510 12506 12508 12524 12526
= 12278 193
spec 12387 5 12388
refl 504
law 12530
subst 12528 69 2399 12529 12531
subst 12505 12508 12506 12527 12532
subst 12505 12506 12282 12507 12533
refl 505
law 12535
subst 12504 504 12282 12534 12536
subst 12281 12468 12284 12502 12537
subst 12281 12284 12277 12467 12538
subst 12280 505 12277 12539 12536
+ 12276 51
+ 3401 10970
+ 12290 12542
+ 12543 51
= 12544 1
+ 51 12275
+ 12274 12546
+ 12290 227
+ 51 12299
= 12548 12549
* 17 10994
+ 12551 8
+ 12551 1
+ 5 12553
= 12552 12554
all 12555
spec 34 12274 1418
spec 12556 51 12557
spec 12550 12275 12558
+ 12275 51
+ 12274 12560
+ 12542 51
+ 12290 12562
= 12563 12299
= 12562 1
+ 2402 12282
+ 3401 227
= 12567 12315
spec 12307 51 12308
spec 12568 2399 12569
+ 2402 12506
+ 3401 12509
= 12572 12301
refl 12571
law 12574
subst 12573 12506 12282 12507 12575
+ 12542 1
+ 3401 12332
= 12577 12578
+ 3406 5
+ 12580 1
= 12581 12304
all 12582
spec 23 2402 1418
spec 12583 2399 12584
spec 12579 51 12585
subst 12565 12571 12566 12576 12586
subst 12565 12566 12546 12570 12587
refl 12561
law 12589
subst 12564 12560 12546 12588 12590
+ 12543 1
+ 12290 12577
= 12592 12593
+ 12551 5
+ 12595 1
= 12596 12552
all 12597
spec 23 12274 1418
spec 12598 12275 12599
spec 12594 51 12600
subst 12545 12561 12547 12591 12601
subst 12545 12547 12277 12559 12602
s 12276
= 1 12544
+ 12276 0
s 12606
+ 12543 0
s 12608
= 12609 193
add0 12276
law 12611
refl 12607
law 12613
subst 12610 12606 12276 12612 12614
addS 12276 0
law 12616
subst 12545 12607 12604 12615 12617
refl 12541
law 12619
subst 12605 12541 12604 12618 12620
= 12271 193
= 12270 1
* 1 2399
+ 12624 5
+ 1 12625
* 17 12626
* 5 10970
+ 12628 17
+ 5 12629
* 112 12630
= 12631 1
* 17 12625
+ 70 12633
* 112 12629
+ 148 12635
= 12636 1
+ 2402 12633
+ 3401 12635
= 12639 12301
= 12635 1
* 17 12624
+ 12642 69
* 112 12628
+ 12644 449
= 12645 1
+ 12274 69
+ 12290 449
= 12648 12299
refl 12647
law 12650
subst 12649 69 2399 12529 12651
+ 1 449
= 12645 12653
= 12644 1
* 17 2399
* 1 12656
* 5 11657
= 12658 59
= 11657 1
* 2399 17
spec 12403 17 12404
* 69 17
= 11663 11457
refl 12663
law 12665
subst 12664 69 2399 12529 12666
= 1 11663
* 449 1
* 112 70
= 12669 12670
spec 11222 5 11223
spec 12671 17 12672
subst 12668 12663 12656 12673 12666
subst 12660 12663 12661 12667 12674
subst 12660 12661 12273 12662 12675
refl 12657
law 12677
subst 12659 12656 12273 12676 12678
* 2402 2399
spec 12381 2399 12382
* 70 2399
* 148 10970
= 12683 10971
refl 12682
law 12685
subst 12684 70 2402 12389 12686
= 1 12683
spec 12364 2399 12394
subst 12688 12682 12642 12689 12686
subst 12655 12682 12680 12687 12690
subst 12655 12680 12657 12681 12691
subst 12655 12657 12274 12679 12692
refl 12643
law 12694
subst 12654 12642 12274 12693 12695
subst 12646 12647 12288 12652 12696
+ 12628 1
* 112 12698
+ 12644 354
= 12699 12700
spec 11189 12624 11190
spec 12701 5 12702
subst 12641 12643 12288 12697 12703
refl 12638
law 12705
subst 12640 12633 12288 12704 12706
+ 1 12635
= 12636 12708
refl 12634
law 12710
subst 12709 70 2402 12389 12711
subst 12637 12638 12294 12707 12712
spec 11189 1 11190
spec 10378 12625 12714
subst 12632 12634 12294 12713 12715
subst 12632 12294 12276 12310 12716
= 12270 354
= 12269 1
+ 12625 1
+ 12629 5
= 12721 1
+ 12624 13
+ 12628 8
+ 5 12698
= 12724 12725
* 17 10992
+ 12727 8
+ 12727 1
+ 5 12729
= 12728 12730
all 12731
spec 34 12624 1418
spec 12732 1 12733
spec 12726 5 12734
+ 12624 8
+ 12628 18
= 12737 12698
refl 12736
law 12739
subst 12738 8 13 10556 12740
+ 12629 1
+ 12628 25
= 12742 12743
+ 12727 5
+ 12745 1
= 12746 12728
all 12747
spec 23 12624 1418
spec 12748 5 12749
spec 12744 1 12750
subst 12722 12736 12723 12741 12751
subst 12722 12723 12626 12735 12752
= 12269 13
= 12268 1
* 5 12283
* 17 3402
= 12757 1
+ 5 12624
spec 9699 12624 9700
* 5 2402
+ 3917 12761
* 17 3401
+ 10365 12763
= 12764 1
+ 5 12761
+ 17 12763
= 12767 25
= 12763 1
* 64 17
spec 11292 17 11293
* 59 17
* 69 112
= 12773 11457
refl 12772
law 12775
subst 12774 59 64 2405 12776
= 1 12773
spec 84 17 12367
subst 12778 12772 12761 12779 12776
subst 12769 12772 12770 12777 12780
subst 12769 12770 12624 12771 12781
refl 12766
law 12783
subst 12768 12761 12624 12782 12784
+ 1 12763
= 12764 12786
refl 12762
law 12788
subst 12787 3917 5 2457 12789
subst 12765 12766 12759 12785 12790
spec 10394 2402 10395
subst 12758 12762 12759 12791 12792
subst 12758 12759 12625 12760 12793
= 12268 70
refl 500
law 12796
subst 12795 499 12283 12499 12797
subst 12755 12756 12625 12794 12798
refl 501
law 12800
subst 12754 500 12625 12799 12801
subst 12719 12720 12626 12753 12802
refl 502
law 12804
subst 12718 501 12626 12803 12805
subst 12623 12627 12276 12717 12806
refl 503
law 12808
subst 12622 502 12276 12807 12809
subst 12272 12604 12541 12621 12810
subst 12272 12541 12277 12603 12811
subst 12272 12277 505 12540 12812
gen 12813
gen 12814
gen 12815
mp 509 12267 12816
intro 12817
* 6775 5
* 7656 1
s 12820
= 12819 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
all 12826
imp 12827 89
= 58 465
imp 12829 89
all 12830
spec 8435 193 1418
spec 336 1 1418
mp 336 12832 12833
imp 725 186
imp 8296 12835
spec 3220 17 3222
spec 12836 112 12837
+ 193 5
= 12839 17
spec 514 5 1418
+ 6 17
= 12842 1
+ 51 13
+ 168 5
= 1 12845
= 12845 1
+ 51 17
+ 12848 5
= 12849 1
+ 51 18
= 12851 227
refl 1922
law 12853
subst 12852 8 13 10556 12854
+ 12848 1
+ 51 25
= 12856 12857
spec 1924 5 1925
spec 12858 1 12859
subst 12850 1922 12844 12855 12860
= 12845 13
spec 9699 51 9700
+ 17 51
= 1 12864
= 12864 1
s 4596
= 12867 193
add0 5
law 12869
refl 3239
law 12871
subst 12868 3238 5 12870 12872
addS 5 0
law 12874
subst 12866 3239 6 12873 12875
refl 3234
law 12877
subst 12865 3234 6 12876 12878
subst 5162 3234 1920 12863 12879
refl 7
law 12881
subst 12862 6 1920 12880 12882
subst 12847 1921 12844 12861 12883
subst 12846 7 12844 12884 12882
+ 227 5
spec 1923 5 3904
= 12842 42
refl 12839
law 12889
subst 12888 193 227 3260 12890
subst 12843 12886 12844 12887 12891
subst 12843 12844 7 12885 12892
subst 12843 7 17 1418 12893
mp 12840 12841 12894
intro 12895
mp 516 12838 12896
mp 2550 12897 1418
mp 2343 12834 12898
* 8585 5
s 12190
= 12900 12901
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
* 6775 1
* 6774 6774
* 6774 12910
s 12911
= 12909 12912
imp 12913 89
all 12914
= 227 6774
imp 12916 89
all 12917
imp 12918 89
spec 447 477 1418
= 227 658
imp 12921 89
all 12922
imp 12923 89
imp 345 12924
imp 9881 12925
spec 352 168 1418
spec 12926 465 12927
mp 9877 12928 9912
mp 8482 12929 1418
mp 12919 12920 12930
* 653 780
s 12932
* 12933 5
s 12175
= 12934 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
* 651 8584
* 2857 12943
+ 12944 5
* 8585 12945
= 12946 12901
imp 12947 89
all 12948
imp 12949 89
* 399 6774
* 3366 12951
+ 12952 1
spec 12940 12953 1418
* 6775 12953
* 7656 12952
s 12956
= 12955 12957
spec 12948 12952 1418
= 12946 1
* 6775 12952
+ 12961 12909
* 8585 12944
+ 12963 12900
= 12964 1
+ 12961 12912
* 8584 8584
* 8584 12967
s 12968
+ 12963 12969
= 12970 1
* 606 12952
s 12972
+ 12961 12973
* 7594 12944
s 12975
+ 12963 12976
= 12977 1
+ 6775 606
* 12979 12952
s 12980
+ 8585 7594
* 12982 12944
s 12983
* 1 12944
s 12985
= 12984 12986
= 1 7685
= 7685 1
+ 399 168
* 12990 605
s 12991
+ 651 399
* 12993 612
s 12994
= 12995 1
+ 6774 606
s 12997
= 1 12982
+ 8585 1
+ 8584 1
s 13001
= 13000 13002
spec 11 6774 1418
spec 13003 606 13004
refl 12979
law 13006
subst 12999 12979 12998 13005 13007
= 12995 193
* 12993 1
+ 661 404
= 13010 13011
+ 653 5
* 13013 1
+ 9179 59
= 13014 13015
all 13016
spec 80 399 1418
spec 13017 168 13018
spec 13012 605 13019
refl 12992
law 13021
subst 13009 12991 12997 13020 13022
subst 12996 12998 12979 13008 13023
* 1 612
s 13025
= 7685 13026
+ 399 17
s 13028
= 1 12993
addS 399 17
law 13031
refl 12990
law 13033
subst 13030 12990 13029 13032 13034
= 653 193
+ 651 112
= 1 13037
refl 13028
law 13039
subst 13038 13028 127 1418 13040
refl 651
law 13042
subst 13036 127 13028 13041 13043
subst 10527 13029 12990 13035 13044
refl 7656
law 13046
subst 13027 651 12990 13045 13047
subst 12989 12992 12979 13024 13048
subst 12988 7656 12979 13049 13047
refl 12981
law 13051
subst 12987 12979 7656 13050 13052
+ 12961 12972
s 13054
+ 12963 12975
s 13056
= 13057 193
= 1 12983
* 12982 1
* 8585 1
* 7594 1
+ 13061 13062
= 13060 13063
+ 12933 5
* 13065 1
* 12933 1
+ 13067 59
= 13066 13068
all 13069
spec 80 6775 1418
spec 13070 606 13071
spec 13064 12952 13072
refl 12980
law 13074
subst 13059 12980 13054 13073 13075
refl 13055
law 13077
subst 13058 13054 12980 13076 13078
addS 12961 12972
law 13080
subst 12978 13055 12981 13079 13081
subst 12978 12981 12957 13053 13082
+ 12963 193
= 12970 13084
= 1 12975
= 12975 1
* 168 3366
* 605 12951
* 13088 13089
* 612 12943
* 1 13091
= 13092 12968
* 399 2857
= 1 13094
= 13094 1
* 168 5
* 399 13097
* 651 2848
= 13099 661
refl 13098
law 13101
subst 13100 13097 605 1418 13102
+ 12628 3401
+ 2399 13104
+ 5 13105
= 1 13099
= 13099 1
+ 5 2399
* 3554 13109
* 3556 10974
= 13111 1
+ 13109 13104
+ 10974 1
+ 17 12332
= 13114 13115
spec 10269 2399 10270
spec 13116 13104 13117
* 51 13109
* 112 13109
+ 13119 13120
* 51 10974
* 127 10974
+ 13122 13123
= 13124 1
+ 13109 13120
+ 10974 13123
= 13127 13114
= 13123 1
+ 3401 12628
spec 3409 12628 3410
* 112 2399
+ 148 13132
* 127 10970
+ 146 13134
= 13135 1
+ 3401 13132
+ 3406 13134
= 13138 3407
= 13134 1
* 5 449
* 17 2511
= 13142 70
refl 13141
law 13144
subst 13143 449 10970 11362 13145
* 3401 17
* 3406 1
* 17 3413
= 13148 13149
spec 12365 112 12366
spec 13150 17 13151
* 148 17
* 146 112
= 13154 11457
refl 13153
law 13156
subst 13155 148 3401 3417 13157
= 1 13154
* 146 1
* 127 70
= 13160 13161
spec 11673 5 11674
spec 13162 17 13163
subst 13159 13153 13132 13164 13157
subst 13140 13153 13147 13158 13165
subst 13140 13147 13141 13152 13166
subst 13140 13141 12628 13146 13167
refl 13137
law 13169
subst 13139 13132 12628 13168 13170
+ 1 13134
= 13135 13172
refl 13133
law 13174
subst 13173 148 3401 3417 13175
subst 13136 13137 13130 13171 13176
* 127 25
+ 146 3413
= 13178 13179
* 465 8
+ 2562 10518
= 13181 13182
all 13183
spec 74 112 1418
spec 13184 5 13185
spec 13180 2399 13186
subst 13129 13133 13130 13177 13187
subst 13129 13130 13104 13131 13188
refl 13126
law 13190
subst 13128 13120 13104 13189 13191
+ 1 13123
= 13124 13193
= 13122 1
* 51 2399
+ 228 13196
+ 3205 11743
= 13198 1
+ 5 13196
+ 17 11743
= 13201 25
spec 56 2399 1418
refl 13200
law 13204
subst 13202 13196 2399 13203 13205
+ 1 11743
= 13198 13207
refl 13197
law 13209
subst 13208 228 5 3570 13210
subst 13199 13200 13109 13206 13211
spec 11763 2399 11764
subst 13195 13197 13109 13212 13213
refl 13121
law 13215
subst 13194 13119 13109 13214 13216
subst 13125 13126 13113 13192 13217
spec 3577 13109 3578
subst 13112 13121 13113 13218 13219
subst 13112 13113 13106 13118 13220
* 3554 13097
* 3556 2848
= 13223 3575
= 2848 1
* 12848 5
* 3554 17
= 13227 1
+ 228 69
+ 3205 449
= 13230 1
+ 5 69
+ 17 449
= 13233 25
refl 13232
law 13235
subst 13234 69 2399 12529 13236
= 13230 12653
refl 13229
law 13239
subst 13238 228 5 3570 13240
subst 13231 13232 13109 13237 13241
= 11837 11840
spec 1974 17 1975
spec 13243 5 13244
subst 13228 13229 13109 13242 13245
= 2848 2402
= 399 1
spec 8111 51 8112
= 1 3583
= 3583 1
= 3592 193
refl 12867
law 13253
subst 13252 4596 17 4598 13254
addS 17 0
law 13256
subst 13251 12867 168 13255 13257
refl 12864
law 13259
subst 13250 12864 168 13258 13260
subst 13248 12864 12848 13249 13261
refl 13097
law 13263
subst 13247 168 12848 13262 13264
subst 13225 13226 13109 13246 13265
refl 13222
law 13267
subst 13224 13097 13109 13266 13268
* 1 2848
= 13099 13270
subst 13271 399 3554 3607 13102
subst 13108 13222 13110 13269 13272
subst 13108 13110 13106 13221 13273
subst 13107 13098 13106 13274 13102
* 12848 3551
+ 17 3406
* 3554 13277
= 13278 1
+ 2399 12628
+ 3551 13280
+ 10970 12727
+ 13277 13282
= 13283 1
+ 3401 13280
+ 5 13285
+ 3406 13282
+ 17 13287
= 13288 25
= 13287 1
+ 2399 13130
+ 3406 12727
+ 10970 13292
= 13293 12332
refl 13291
law 13295
subst 13294 13130 13104 13131 13296
+ 3406 12332
+ 10970 3407
= 13298 13299
+ 11103 8
+ 11103 1
+ 5 13302
= 13301 13303
all 13304
spec 34 3401 1418
spec 13305 2399 13306
spec 13300 12628 13307
subst 13290 13291 13105 13297 13308
refl 13286
law 13310
subst 13289 13285 13105 13309 13311
+ 13277 1
+ 17 3407
= 13313 13314
spec 10269 3401 10270
spec 13315 13280 13316
subst 13284 13286 13106 13312 13317
* 51 3551
* 17 3551
+ 13319 13320
* 51 13277
* 112 13277
+ 13322 13323
= 13324 1
+ 3551 13320
+ 13277 13323
= 13327 13313
= 13323 1
+ 69 12763
* 112 3406
+ 449 13331
= 13332 1
+ 2399 12763
+ 10970 13331
= 13335 12332
= 13331 1
* 2399 112
spec 12403 112 12404
* 449 127
= 13340 3414
refl 12773
law 13342
subst 13341 69 2399 12529 13343
= 1 13340
spec 12671 112 12672
subst 13345 12773 12763 13346 13343
subst 13337 12773 13338 13344 13347
subst 13337 13338 12628 13339 13348
refl 13334
law 13350
subst 13336 12763 12628 13349 13351
+ 1 13331
= 13332 13353
refl 13330
law 13355
subst 13354 69 2399 12529 13356
subst 13333 13334 13280 13352 13357
* 112 25
+ 449 354
= 13359 13360
spec 11189 5 11190
spec 13361 3401 13362
subst 13329 13330 13280 13358 13363
refl 13326
law 13365
subst 13328 13320 13280 13364 13366
+ 1 13323
= 13324 13368
= 13322 1
+ 228 12439
* 51 3406
+ 3205 13372
= 13373 1
+ 5 12439
+ 17 13372
= 13376 25
spec 56 3401 1418
refl 13375
law 13379
subst 13377 12439 3401 13378 13380
+ 1 13372
= 13373 13382
refl 13371
law 13384
subst 13383 228 5 3570 13385
subst 13374 13375 3551 13381 13386
spec 11763 3401 11764
subst 13370 13371 3551 13387 13388
refl 13321
law 13390
subst 13369 13319 3551 13389 13391
subst 13325 13326 13281 13367 13392
spec 13243 3551 13244
subst 13279 13321 13281 13393 13394
subst 13279 13281 13106 13318 13395
* 12848 3366
* 3554 2857
= 13398 11837
refl 13397
law 13400
subst 13399 3366 3551 3611 13401
* 1 2857
= 13094 13403
refl 13088
law 13405
subst 13404 168 12848 13262 13406
subst 13096 13397 13276 13402 13407
subst 13096 13276 13106 13396 13408
subst 13096 13106 13098 13275 13409
subst 13096 13098 6774 13103 13410
subst 13095 13088 6774 13411 13406
* 8584 1
= 13413 12968
= 1 13091
= 13091 1
* 605 399
* 13417 6774
* 612 651
* 13419 8584
* 1 8584
= 13420 13421
* 612 1
= 13423 13025
spec 66 605 1418
spec 13424 399 13425
refl 13418
law 13427
subst 13422 13417 6774 13426 13428
= 1 13420
* 13419 1
* 612 661
= 13431 13432
* 780 5
* 13434 1
* 780 59
= 13435 13436
all 13437
spec 86 605 1418
spec 13438 399 13439
spec 13433 6774 13440
subst 13430 13418 13089 13441 13428
subst 13416 13418 12910 13429 13442
refl 13089
law 13444
subst 13415 13089 12910 13443 13445
refl 12911
law 13447
subst 13414 12910 13089 13446 13448
subst 13093 6774 13088 13412 13449
* 2857 1
* 7594 13451
* 13094 13423
= 13452 13453
* 7640 59
* 780 1
* 658 13456
= 13455 13457
all 13458
* 2196 59
* 970 70
= 13460 13461
all 13462
all 13463
spec 455 168 1418
spec 13464 605 13465
spec 13459 3366 13466
spec 13454 12951 13467
subst 13087 13090 12911 13450 13468
refl 12972
law 13470
subst 13086 12972 12911 13469 13471
refl 12966
law 13473
subst 13085 12911 12972 13472 13474
subst 12971 12974 12957 13083 13475
+ 12963 1
= 12964 13477
refl 12962
law 13479
subst 13478 12909 12912 1418 13480
subst 12965 12966 12957 13476 13481
+ 12944 1
* 8585 13483
+ 12963 13061
= 13484 13485
* 12933 8
+ 12934 13067
= 13487 13488
all 13489
spec 74 6775 1418
spec 13490 12952 13491
spec 13486 1 13492
subst 12960 12962 12957 13482 13493
mp 12958 12959 13494
intro 13495
mp 12950 12954 13496
intro 13497
mp 12942 1418 13498
intro 13499
gen 13500
mp 12915 12931 13501
intro 13502
dne 13503
mp 12908 1418 13504
intro 13505
gen 13506
mp 12831 12899 13507
intro 13508
dne 13509
mp 12828 1418 13510
intro 13511
gen 13512
mp 218 1418 13513
intro 13514
dne 13515
intro 13516
intro 13517
intro 13518
intro 13519
gen 13520
gen 13521
gen 13522
gen 13523
mp 498 12818 13524
intro 13525
* 2511 69
= 13527 1
* 112 83
* 112 69
* 127 13530
= 13531 1
* 112 11291
* 146 148
= 1 13534
spec 13162 70 13163
refl 451
law 13537
subst 13535 451 13533 13536 13538
= 13531 3413
= 13530 1
* 17 148
= 1 13542
= 13542 1
= 13542 70
refl 11291
law 13546
subst 13545 70 2402 12389 13547
subst 13544 12761 12624 12782 13548
subst 13543 11291 12624 13549 13547
* 17 64
= 13132 1
* 1 69
= 13141 59
refl 13553
law 13555
subst 13554 69 2399 12529 13556
* 2402 5
spec 12381 5 12382
* 70 5
= 13153 2402
refl 13560
law 13562
subst 13561 70 2402 12389 13563
= 1 13153
spec 12364 5 12394
subst 13565 13560 13551 13566 13563
subst 13552 13560 13558 13564 13567
subst 13552 13558 13553 13559 13568
subst 13552 13553 12624 13557 13569
= 13530 354
refl 83
law 13572
subst 13571 59 64 2405 13573
subst 13541 13551 12624 13570 13574
subst 13541 12624 11291 13550 13575
refl 13529
law 13577
subst 13540 83 11291 13576 13578
subst 13532 13533 451 13539 13579
spec 11672 59 11675
subst 13528 13529 451 13580 13581
gen 13582
gen 13583
gen 13584
gen 13585
mp 456 13526 13586
intro 13587
spec 438 1 1418
mp 345 13589 1418
* 168 1
* 17 1350
s 13592
= 13591 13593
imp 13594 89
all 13595
imp 13596 89
s 59
* 6 13598
= 13599 442
spec 13595 13598 1418
s 64
* 193 13602
* 1 2174
s 13604
= 13603 13605
subst 274 5 193 1418 2908
* 6 5
s 13608
* 281 13609
= 13610 1
+ 2174 13604
+ 2174 13612
+ 2174 13613
+ 1 13614
+ 1 13615
+ 1 13616
+ 51 13617
+ 51 13618
* 193 2804
s 13620
* 6 1205
s 13622
= 1 13623
= 13623 1
+ 13618 51
+ 440 441
+ 440 13627
+ 440 13628
+ 5 13629
+ 5 13630
+ 5 13631
+ 51 13632
+ 13633 51
= 13634 1
+ 13617 51
+ 51 13636
+ 13632 51
+ 51 13638
= 13639 227
= 13638 1
+ 51 13616
+ 1 13642
spec 11793 13616 11795
+ 13616 51
+ 1 13645
+ 13631 51
+ 5 13647
= 13648 8
= 13647 1
+ 51 13615
+ 1 13651
spec 11793 13615 11795
+ 13615 51
+ 1 13654
+ 13630 51
+ 5 13656
= 13657 8
= 13656 1
+ 51 13614
+ 1 13660
spec 11793 13614 11795
+ 13614 51
+ 1 13663
+ 13629 51
+ 5 13665
= 13666 8
= 13665 1
+ 51 13613
+ 2174 13669
+ 440 227
= 13671 4013
spec 4004 51 4005
spec 13672 13613 13673
+ 13613 51
+ 2174 13675
+ 13628 51
+ 440 13677
= 13678 1211
= 13677 1
+ 51 13612
+ 2174 13681
spec 13672 13612 13673
+ 13612 51
+ 2174 13684
+ 13627 51
+ 440 13686
= 13687 1211
= 13686 1
+ 51 13604
+ 2174 13690
spec 13672 13604 13673
+ 13604 51
+ 2174 13693
+ 441 51
+ 440 13695
= 13696 1211
+ 441 1
+ 1 441
= 13698 13699
spec 15 13604 1418
spec 13700 51 13701
refl 13694
law 13703
subst 13697 13693 13690 13702 13704
+ 13627 1
+ 440 13698
= 13706 13707
+ 1350 5
+ 13709 1
= 13710 4001
all 13711
spec 23 2174 1418
spec 13712 13604 13713
spec 13708 51 13714
subst 13689 13694 13691 13705 13715
subst 13689 13691 13681 13692 13716
refl 13685
law 13718
subst 13688 13684 13681 13717 13719
+ 13628 1
+ 440 13706
= 13721 13722
spec 13712 13612 13713
spec 13723 51 13724
subst 13680 13685 13682 13720 13725
subst 13680 13682 13669 13683 13726
refl 13676
law 13728
subst 13679 13675 13669 13727 13729
+ 13629 1
+ 440 13721
= 13731 13732
spec 13712 13613 13713
spec 13733 51 13734
subst 13668 13676 13670 13730 13735
subst 13668 13670 13660 13674 13736
refl 13664
law 13738
subst 13667 13663 13660 13737 13739
+ 13630 1
+ 5 13731
= 13741 13742
spec 22 13614 10312
spec 13743 51 13744
subst 13659 13664 13661 13740 13745
subst 13659 13661 13651 13662 13746
refl 13655
law 13748
subst 13658 13654 13651 13747 13749
+ 13631 1
+ 5 13741
= 13751 13752
spec 22 13615 10312
spec 13753 51 13754
subst 13650 13655 13652 13750 13755
subst 13650 13652 13642 13653 13756
refl 13646
law 13758
subst 13649 13645 13642 13757 13759
+ 13632 1
+ 5 13751
= 13761 13762
spec 22 13616 10312
spec 13763 51 13764
subst 13641 13646 13643 13760 13765
subst 13641 13643 13618 13644 13766
refl 13637
law 13768
subst 13640 13636 13618 13767 13769
+ 13633 1
+ 51 13761
= 13771 13772
spec 1924 13617 1925
spec 13773 51 13774
subst 13635 13637 13619 13770 13775
s 13618
= 1 13634
+ 13618 0
s 13779
+ 13633 0
s 13781
= 13782 193
add0 13618
law 13784
refl 13780
law 13786
subst 13783 13779 13618 13785 13787
addS 13618 0
law 13789
subst 13635 13780 13777 13788 13790
refl 13626
law 13792
subst 13778 13626 13777 13791 13793
= 13623 193
= 13622 1
* 227 3898
+ 5 440
+ 5 13798
+ 51 13799
* 1920 13800
= 13801 1
+ 1 13613
+ 3898 13803
+ 5 13628
+ 13800 13805
= 13806 1
+ 3897 13803
+ 51 13808
+ 13799 13805
+ 51 13810
= 13811 227
= 13810 1
+ 3896 13803
+ 1 13814
+ 13798 13805
+ 5 13816
= 13817 8
= 13816 1
+ 2174 13803
+ 1 13820
+ 440 13805
+ 5 13822
= 13823 8
spec 4000 13613 4006
refl 13821
law 13826
subst 13824 13820 13615 13825 13827
+ 13798 1
= 13829 3999
spec 22 2174 10312
spec 13830 13803 13831
subst 13819 13821 13616 13828 13832
refl 13815
law 13834
subst 13818 13814 13616 13833 13835
+ 13799 1
+ 5 13829
= 13837 13838
spec 22 3896 10312
spec 13839 13803 13840
subst 13813 13815 13617 13836 13841
refl 13809
law 13843
subst 13812 13808 13617 13842 13844
+ 13800 1
+ 51 13837
= 13846 13847
spec 1924 3897 1925
spec 13848 13803 13849
subst 13807 13809 13618 13845 13850
* 51 3898
* 1 3898
+ 13852 13853
* 51 13800
* 5 13800
+ 13855 13856
= 13857 1
+ 3898 13853
+ 13800 13856
= 13860 13846
= 13856 1
* 1 3897
+ 52 13863
* 5 13799
+ 3917 13865
= 13866 1
+ 1 13863
+ 5 13865
= 13869 8
= 13865 1
* 1 3896
+ 2174 13872
* 5 13798
+ 440 13874
= 13875 1211
* 5 8
+ 440 59
= 13877 13878
spec 73 1 3928
spec 13879 2174 13880
refl 13873
law 13882
subst 13876 13872 13612 13881 13883
spec 13879 3896 13880
subst 13871 13873 13613 13884 13885
refl 13868
law 13887
subst 13870 13863 13613 13886 13888
+ 1 13865
= 13866 13890
refl 13864
law 13892
subst 13891 52 1 3921 13893
subst 13867 13868 13803 13889 13894
spec 3927 3897 3929
subst 13862 13864 13803 13895 13896
refl 13859
law 13898
subst 13861 13853 13803 13897 13899
+ 1 13856
= 13857 13901
= 13855 1
* 51 3897
+ 1195 13904
* 51 13799
+ 1195 13906
= 13907 1
+ 51 13904
+ 51 13906
= 13910 227
= 13906 1
* 51 3896
+ 55 13913
* 51 13798
+ 228 13915
= 13916 1
+ 1 13913
+ 5 13915
= 13919 8
= 13915 1
* 51 2174
+ 55 13922
* 51 440
+ 228 13924
= 13925 1
+ 1 13922
+ 5 13924
= 13928 8
spec 56 2174 1418
refl 13927
law 13931
subst 13929 13922 2174 13930 13932
+ 1 13924
= 13925 13934
refl 13923
law 13936
subst 13935 55 1 3253 13937
subst 13926 13927 3896 13933 13938
spec 1954 1 1955
spec 1953 2174 13940
subst 13921 13923 3896 13939 13941
refl 13918
law 13943
subst 13920 13913 3896 13942 13944
+ 1 13915
= 13916 13946
refl 13914
law 13948
subst 13947 55 1 3253 13949
subst 13917 13918 3897 13945 13950
spec 1953 3896 13940
subst 13912 13914 3897 13951 13952
refl 13909
law 13954
subst 13911 13904 3897 13953 13955
+ 1 13906
= 13907 13957
refl 13905
law 13959
subst 13958 1195 51 1938 13960
subst 13908 13909 3898 13956 13961
spec 1950 3897 1956
subst 13903 13905 3898 13962 13963
refl 13854
law 13965
subst 13902 13852 3898 13964 13966
subst 13858 13859 13804 13900 13967
spec 1973 3898 3958
subst 13802 13854 13804 13968 13969
subst 13802 13804 13618 13851 13970
* 227 2804
* 1920 1205
= 13973 1971
refl 13972
law 13975
subst 13974 2804 3898 3974 13976
* 1 1205
= 13622 13978
refl 13620
law 13980
subst 13979 193 227 3260 13981
subst 13796 13972 13797 13977 13982
subst 13796 13797 13618 13971 13983
refl 13621
law 13985
subst 13795 13620 13618 13984 13986
subst 13625 13777 13626 13794 13987
subst 13625 13626 13619 13776 13988
subst 13624 13621 13619 13989 13986
+ 51 3896
* 1918 13991
+ 51 1920
+ 51 13798
* 13993 13994
= 13995 1
+ 1 13803
+ 51 13997
+ 13991 13998
+ 5 13805
+ 51 14000
+ 13994 14001
= 14002 1
+ 3896 13998
+ 51 14004
+ 13798 14001
+ 51 14006
= 14007 227
= 14006 1
+ 2174 13998
+ 1 14010
+ 440 14001
+ 5 14012
= 14013 8
= 14012 1
+ 2174 13997
+ 51 14016
+ 440 14000
+ 51 14018
= 14019 227
= 14018 1
spec 4000 13803 4006
subst 14021 13821 13616 13828 14022
refl 14017
law 14024
subst 14020 14016 13616 14023 14025
spec 13672 13997 13673
subst 14015 14017 13642 14026 14027
refl 14011
law 14029
subst 14014 14010 13642 14028 14030
spec 13830 13998 13831
subst 14009 14011 13643 14031 14032
subst 14009 13643 13618 13644 14033
refl 14005
law 14035
subst 14008 14004 13618 14034 14036
+ 13994 1
+ 51 13829
= 14038 14039
spec 1924 3896 1925
spec 14040 13998 14041
subst 14003 14005 13619 14037 14042
* 51 13991
* 227 13991
+ 14044 14045
* 51 13994
* 1920 13994
+ 14047 14048
= 14049 1
+ 13991 14045
+ 13994 14048
= 14052 14038
= 14048 1
+ 1 13612
+ 13991 14055
+ 5 13627
+ 13994 14057
= 14058 1
+ 3896 14055
+ 51 14060
+ 13798 14057
+ 51 14062
= 14063 227
= 14062 1
+ 2174 14055
+ 1 14066
+ 440 14057
+ 5 14068
= 14069 8
spec 4000 13612 4006
refl 14067
law 14072
subst 14070 14066 13803 14071 14073
spec 13830 14055 13831
subst 14065 14067 13997 14074 14075
refl 14061
law 14077
subst 14064 14060 13997 14076 14078
spec 14040 14055 14041
subst 14059 14061 13998 14079 14080
* 1 13991
+ 14044 14082
* 5 13994
+ 14047 14084
= 14085 1
+ 13991 14082
+ 13994 14084
= 14088 14038
= 14084 1
+ 52 13872
+ 3917 13874
= 14092 1
+ 1 13872
+ 5 13874
= 14095 8
refl 14094
law 14097
subst 14096 13872 13612 13881 14098
+ 1 13874
= 14092 14100
refl 14091
law 14102
subst 14101 52 1 3921 14103
subst 14093 14094 14055 14099 14104
spec 3927 3896 3929
subst 14090 14091 14055 14105 14106
refl 14087
law 14108
subst 14089 14082 14055 14107 14109
+ 1 14084
= 14085 14111
= 14047 1
+ 1195 13913
+ 1195 13915
= 14115 1
+ 51 13913
+ 51 13915
= 14118 227
refl 14117
law 14120
subst 14119 13913 3896 13942 14121
= 14115 13946
refl 14114
law 14124
subst 14123 1195 51 1938 14125
subst 14116 14117 13991 14122 14126
spec 1950 3896 1956
subst 14113 14114 13991 14127 14128
refl 14083
law 14130
subst 14112 14044 13991 14129 14131
subst 14086 14087 14056 14110 14132
spec 1973 13991 3958
subst 14054 14083 14056 14133 14134
subst 14054 14056 13998 14081 14135
refl 14051
law 14137
subst 14053 14045 13998 14136 14138
+ 1 14048
= 14049 14140
refl 14046
law 14142
subst 14141 14044 13991 14129 14143
subst 14050 14051 13999 14139 14144
* 13993 1
+ 55 1971
= 14146 14147
spec 1974 227 1975
spec 14148 13991 14149
subst 13996 14046 13999 14145 14150
subst 13996 13999 13619 14043 14151
* 193 1
s 14153
* 1918 14154
* 13993 13609
= 14156 14146
= 13609 1
+ 3896 51
+ 13798 51
= 14160 1
+ 1 3976
spec 11793 2174 11795
+ 1 4021
+ 5 4023
= 14165 8
refl 14164
law 14167
subst 14166 4021 3976 4022 14168
spec 13830 51 13831
subst 14161 14164 14162 14169 14170
subst 14161 14162 13991 14163 14171
s 3896
= 1 14160
+ 3896 0
s 14175
+ 13798 0
s 14177
= 14178 193
add0 3896
law 14180
refl 14176
law 14182
subst 14179 14175 3896 14181 14183
addS 3896 0
law 14185
subst 14161 14176 14173 14184 14186
refl 14159
law 14188
subst 14174 14159 14173 14187 14189
= 13609 193
= 13608 1
* 227 1
* 1920 5
= 14194 1
+ 55 2174
+ 228 440
= 14197 3919
refl 14196
law 14199
subst 14198 55 1 3253 14200
spec 1973 1 3958
subst 14195 14196 3896 14201 14202
= 13608 64
refl 14153
law 14205
subst 14204 193 227 3260 14206
subst 14192 14193 3896 14203 14207
refl 14154
law 14209
subst 14191 14153 3896 14208 14210
subst 14158 14173 14159 14190 14211
subst 14158 14159 13991 14172 14212
refl 14155
law 14214
subst 14157 14154 13991 14213 14215
* 1 13609
= 13610 14217
s 193
= 281 1
+ 227 51
+ 1920 51
= 14222 1
+ 51 2008
+ 51 3234
= 14225 227
refl 14224
law 14227
subst 14226 2008 227 3233 14228
spec 1923 51 3904
subst 14223 14224 1918 14229 14230
s 227
= 1 14222
+ 227 0
s 14234
+ 1920 0
s 14236
= 14237 193
add0 227
law 14239
refl 14235
law 14241
subst 14238 14234 227 14240 14242
addS 227 0
law 14244
subst 14223 14235 14232 14243 14245
refl 14221
law 14247
subst 14233 14221 14232 14246 14248
= 281 193
refl 14219
law 14251
subst 14250 193 227 3260 14252
subst 14220 14232 14221 14249 14253
subst 14220 14221 1918 14231 14254
* 14219 14154
refl 14256
law 14257
subst 14218 14219 1918 14255 14258
subst 13611 14155 13992 14216 14259
subst 13611 13992 13619 14152 14260
subst 13611 13619 13621 13990 14261
subst 13606 193 5 13607 14262
mp 13600 13601 14263
intro 14264
mp 13597 1418 14265
intro 14266
gen 14267
mp 196 13590 14268
intro 14269
dne 14270
intro 14271
gen 14272
mp 448 13588 14273
intro 14274
spec 198 1 1418
spec 2414 1 2415
mp 345 14277 1418
subst 1090 1 0 1418 2455
mp 2386 14278 14279
intro 14280
mp 192 14276 14281
intro 14282
gen 14283
mp 439 14275 14284
intro 14285
imp 426 89
all 14287
= 8973 17
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 706 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
* 193 5
spec 416 14299 1418
spec 14298 17 14300
imp 714 89
all 14302
imp 14303 89
spec 14302 1 1418
imp 8980 714
* 478 1
+ 14307 5
= 14308 605
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
imp 6453 14313
imp 14314 89
imp 14315 6462
all 14316
= 419 612
imp 14318 89
all 14319
imp 14320 89
imp 14321 89
imp 252 14322
imp 14323 89
= 612 254
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
imp 252 14329
imp 14330 89
imp 14324 14331
all 14332
all 14333
spec 430 112 1418
spec 14334 17 14335
spec 14317 5 14336
spec 14306 1 14337
mp 426 14338 1418
mp 261 14305 14339
intro 14340
mp 14304 1418 14341
intro 14342
gen 14343
mp 14288 14301 14344
intro 14345
dne 14346
gen 14347
gen 14348
gen 14349
mp 437 14286 14350
intro 14351
mp 425 1418 9119
intro 14353
dne 14354
mp 252 1418 14355
mp 423 1418 1418
intro 14357
intro 14358
mp 425 1418 14359
intro 14360
dne 14361
spec 557 1 1418
= 465 1
= 1 9132
subst 14365 419 127 1418 9142
subst 14364 419 254 9143 14366
mp 255 14363 14367
intro 14368
mp 559 1418 14369
intro 14370
gen 14371
mp 422 14362 14372
intro 14373
dne 14374
mp 258 14356 14375
intro 14376
intro 14377
gen 14378
gen 14379
gen 14380
gen 14381
mp 431 14352 14382
intro 14383
= 405 168
imp 14385 89
all 14386
imp 14387 89
imp 14388 89
imp 403 14389
imp 14390 89
imp 14391 89
all 14392
imp 14393 89
imp 415 14394
all 14395
= 7 168
imp 14397 89
all 14398
imp 14399 89
+ 13591 5
= 14401 0
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 14400 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
ind 415
+ 58 0
= 14413 0
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 336 14418
imp 14419 89
spec 14409 0 1418
mp 336 1418 12833
* 193 0
+ 14423 0
= 14424 0
spec 14415 0 1418
* 6 0
+ 14427 0
= 14428 1
mul0 193
law 14430
add0 14423
law 14432
subst 14429 14423 0 14431 14433
mp 14425 14426 14434
intro 14435
mp 14417 14422 14436
intro 14437
mp 14420 14421 14438
intro 14439
mp 14411 14412 14440
+ 661 5
= 14442 399
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 11948 14447
imp 14448 89
imp 14449 89
all 14450
imp 14451 89
mp 409 1418 1418
intro 14453
intro 14454
mp 411 1418 14455
intro 14456
dne 14457
+ 9179 5
= 14459 651
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 12034 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
= 6 399
imp 14470 89
= 3726 651
imp 14472 89
all 14473
imp 14474 89
+ 661 168
= 14476 399
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 14475 14481
imp 14482 89
spec 14467 6 1418
imp 5162 89
imp 14485 3821
imp 2090 14486
spec 210 6 1418
spec 14487 399 14488
mp 8312 14489 1418
mp 14471 14490 1418
mp 14475 1418 14491
+ 404 6
= 14493 168
spec 14478 1 1418
+ 658 168
= 14496 1
s 405
s 9164
= 14499 193
refl 14498
law 14501
subst 14500 405 17 1418 14502
addS 404 5
law 14504
subst 14497 14498 168 14503 14505
mp 14494 14495 14506
intro 14507
mp 14480 14492 14508
intro 14509
mp 14483 14484 14510
intro 14511
mp 14469 1418 14512
intro 14513
+ 661 0
= 14515 399
imp 14516 89
all 14517
imp 14518 89
imp 14519 89
imp 9881 14520
imp 14521 89
spec 14467 0 1418
spec 336 112 1418
mp 9881 1418 14524
* 399 193
+ 14526 0
= 14527 168
spec 14517 193 1418
+ 9599 0
= 14530 1
+ 404 399
= 9446 1
+ 64 1
+ 64 168
= 14534 14535
= 1 651
subst 5067 6 399 1418 5576
refl 399
law 14539
subst 14537 399 6 14538 14540
+ 58 6
refl 14542
law 14543
subst 14536 6 399 14541 14544
subst 14533 14493 168 14506 14545
mulS 399 1
law 14547
add0 14526
law 14549
subst 14531 14526 14532 14548 14550
subst 14531 14532 168 14546 14551
mp 14528 14529 14552
intro 14553
mp 14519 14525 14554
intro 14555
mp 14522 14523 14556
intro 14557
mp 14469 1418 14558
intro 14559
mp 14471 14514 14560
intro 14561
dne 14562
mp 14469 1418 14563
intro 14564
gen 14565
mp 408 14458 14566
intro 14567
dne 14568
intro 14569
mp 411 1418 9337
intro 14571
dne 14572
mp 403 14570 14573
mp 14452 1418 14574
intro 14575
gen 14576
mp 414 1418 14577
intro 14578
dne 14579
intro 14580
gen 14581
mp 14396 14441 14582
gen 14583
mp 417 14384 14584
intro 14585
imp 3826 384
imp 345 14587
all 14588
imp 14589 388
imp 14590 89
imp 14591 89
imp 345 14592
imp 14593 89
imp 14594 89
all 14595
imp 14596 89
imp 396 14597
all 14598
imp 1778 384
imp 345 14600
all 14601
imp 14602 200
imp 14603 89
imp 14604 89
imp 345 14605
imp 14606 89
imp 14607 89
all 14608
imp 14609 89
ind 396
= 59 168
imp 14612 89
all 14613
imp 14614 89
imp 1778 14615
imp 345 14616
all 14617
imp 102 89
imp 14618 14619
imp 14620 89
imp 14621 89
imp 336 14622
imp 14623 89
spec 14608 193 1418
spec 2425 1 2426
spec 2424 0 14626
mp 345 14627 1418
mp 1778 14628 1418
mp 1433 1434 14629
intro 14630
dne 14631
intro 14632
intro 14633
gen 14634
mp 14618 1418 14635
mp 102 14636 8955
intro 14637
mp 14621 14422 14638
intro 14639
mp 14624 14625 14640
intro 14641
mp 14610 14611 14642
= 8 651
imp 14644 89
all 14645
imp 14646 89
imp 14647 384
imp 345 14648
all 14649
imp 14650 2590
imp 14651 89
imp 14652 89
imp 345 14653
imp 14654 89
imp 14655 89
all 14656
imp 14657 89
* 5 168
= 227 14659
imp 14660 89
all 14661
imp 14662 89
* 17 399
= 59 14664
imp 14665 89
all 14666
imp 14667 89
imp 3826 14668
imp 345 14669
all 14670
= 113 14659
imp 14672 89
all 14673
imp 14674 89
imp 14675 89
imp 14671 14676
imp 14677 89
imp 14678 89
imp 14663 14679
imp 14680 89
spec 14656 3968 1418
= 227 168
imp 14683 89
all 14684
imp 14685 89
spec 352 1 1418
spec 351 6 14687
mp 345 14688 1418
spec 336 5 1418
mp 14686 14689 14690
mp 14663 1418 14691
imp 5067 89
= 70 148
imp 14694 89
all 14695
imp 14696 89
imp 2304 14697
spec 365 1 1418
spec 364 5 14699
spec 14698 168 14700
imp 464 271
imp 345 14702
spec 14703 1 1418
mp 345 14704 1418
spec 367 17 12156
spec 209 168 2921
mp 3826 14707 1418
mp 14693 14708 1418
mp 403 14706 14709
mp 380 14705 14710
mp 384 14701 14711
mp 14668 1418 14712
intro 14713
= 64 14659
spec 14666 5 1418
= 2402 14664
subst 1090 1 168 1418 2455
* 1 399
= 404 14719
spec 66 168 1418
spec 14720 5 14721
subst 14717 168 1 14718 14722
mp 14715 14716 14723
intro 14724
mp 14668 1418 14725
intro 14726
mp 14693 14714 14727
intro 14728
dne 14729
intro 14730
intro 14731
gen 14732
mp 14671 1418 14733
= 8 14659
imp 14735 89
all 14736
imp 14737 89
spec 4653 3968 4654
mp 121 14739 1418
spec 375 1 1418
spec 374 6 14741
mp 14686 14742 14690
mp 14738 14740 14743
mp 14675 14734 14744
intro 14745
mp 14678 14692 14746
intro 14747
mp 14681 14682 14748
intro 14749
intro 14750
mp 121 1418 1418
intro 14752
intro 14753
mp 389 1418 14754
intro 14755
dne 14756
mp 121 14751 14757
intro 14758
mp 387 1418 1418
intro 14760
intro 14761
mp 389 1418 14762
intro 14763
dne 14764
mp 387 14759 14765
intro 14766
mp 390 1418 1418
intro 14768
intro 14769
mp 392 1418 14770
intro 14771
dne 14772
mp 390 14767 14773
intro 14774
mp 392 1418 8274
intro 14776
dne 14777
mp 345 14775 14778
intro 14779
mp 393 14780 1418
mp 14658 1418 14781
intro 14782
gen 14783
mp 395 1418 14784
intro 14785
dne 14786
intro 14787
gen 14788
mp 14599 14643 14789
gen 14790
mp 398 14586 14791
intro 14792
+ 10365 1
= 14794 69
imp 14795 89
all 14796
imp 14797 89
= 25 10365
imp 14799 89
all 14800
imp 14801 89
= 113 11176
imp 14803 89
all 14804
imp 14805 89
+ 11176 1
= 14807 5
imp 14808 89
all 14809
imp 14810 89
imp 14811 121
imp 14806 14812
spec 5157 3917 5158
spec 14813 59 14814
= 5 3917
spec 4512 3917 4513
= 1 10365
refl 3917
law 14819
subst 14818 3917 5 2457 14820
mp 14816 14817 14821
mp 14802 14815 14822
= 14807 148
imp 14824 89
all 14825
imp 14826 89
imp 345 14827
imp 2658 14828
= 147 2551
imp 14830 89
all 14831
imp 14832 89
imp 108 14833
imp 2662 14834
all 14835
spec 2584 5 2585
spec 14836 51 14837
spec 14829 1 14838
mp 2546 14839 2596
mp 345 14840 1418
mp 14798 14823 14841
intro 14842
gen 14843
gen 14844
mp 376 14793 14845
intro 14846
+ 12864 1
= 14848 3234
imp 14849 89
all 14850
imp 14851 89
= 11056 18
imp 14853 89
all 14854
imp 14855 89
imp 14856 4651
all 14857
spec 166 5 1418
spec 14858 1 14859
spec 164 51 14860
= 169 3234
imp 14862 89
all 14863
imp 14864 89
= 14848 168
imp 14866 89
all 14867
imp 14868 89
+ 3583 1
= 14870 399
imp 14871 89
all 14872
imp 14873 89
= 14870 5
imp 14875 89
all 14876
imp 14877 89
imp 2090 14878
imp 14874 14879
+ 3588 1
= 14881 17
imp 14882 89
all 14883
imp 14884 89
= 14881 5
imp 14886 89
all 14887
imp 14888 89
imp 108 14889
imp 14885 14890
all 14891
spec 125 3234 1418
spec 14892 6 14893
spec 14880 2008 14894
= 3234 6
imp 12866 14878
spec 110 3234 1418
spec 14897 6 14898
subst 5067 6 1920 12880 5576
subst 12866 1920 6 14900 12863
mp 14896 14899 14901
mp 14869 14895 14902
= 7 3234
imp 14904 89
all 14905
imp 14906 89
spec 2321 2008 2326
mp 173 14908 1418
= 193 2008
spec 3227 2008 3228
subst 3235 2008 227 3233 3250
subst 3226 227 2008 14912 3260
mp 14910 14911 14913
mp 14907 14909 14914
mp 14865 14903 14915
mp 14852 14861 14916
intro 14917
gen 14918
gen 14919
mp 369 14847 14920
intro 14921
= 3413 449
imp 14923 89
all 14924
imp 14925 89
* 112 64
= 14927 69
spec 14924 64 1418
* 127 2399
= 14930 1
* 354 5
* 2551 17
= 14933 2402
refl 14932
law 14935
subst 14934 354 17 1418 14936
= 1 14933
spec 11673 1 11674
spec 11221 5 14939
subst 14938 14932 14927 14940 14936
subst 14931 14932 69 14937 14941
mp 14928 14929 14942
intro 14943
mp 14926 1418 14944
intro 14945
gen 14946
mp 357 1418 14947
intro 14948
dne 14949
intro 14950
gen 14951
gen 14952
gen 14953
mp 366 14922 14954
intro 14955
+ 1195 1
= 14957 69
imp 14958 89
all 14959
imp 14960 89
= 14957 5
imp 14962 89
all 14963
imp 14964 89
imp 14965 345
imp 1199 14966
spec 2425 1195 2426
spec 14967 59 14968
= 51 1195
imp 2380 345
spec 110 51 1418
spec 14971 1195 14972
mp 14970 14973 4076
mp 1199 14969 14974
= 14957 148
imp 14976 89
all 14977
imp 14978 89
imp 345 14979
imp 586 14980
= 9892 2551
imp 14982 89
all 14983
imp 14984 89
imp 108 14985
imp 460 14986
all 14987
spec 9907 5 9908
spec 14988 51 14989
spec 14981 1 14990
mp 341 14991 1418
mp 345 14992 1418
mp 14961 14975 14993
intro 14994
intro 14995
gen 14996
gen 14997
mp 353 14956 14998
intro 14999
imp 97 336
spec 175 0 1418
spec 15001 1 15002
mp 97 15003 1835
gen 15004
mp 337 15000 15005
intro 15006
= 0 235
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 233 15012
imp 15013 89
= 0 291
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 289 15019
imp 15020 89
imp 280 15021
= 0 305
imp 15023 89
all 15024
imp 15025 89
imp 15026 89
imp 304 15027
imp 15028 89
imp 300 15029
imp 15030 89
imp 15022 15031
imp 15032 89
imp 8340 15033
imp 246 15034
all 15035
all 15036
imp 15014 89
imp 15037 15038
imp 15039 89
imp 15040 89
imp 15014 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
spec 330 0 1418
* 51 0
s 15048
= 227 15049
imp 15050 89
all 15051
imp 15052 89
* 1 15049
+ 15054 0
= 0 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15053 15060
imp 15061 89
* 168 0
s 15063
= 7 15064
imp 15065 89
all 15066
imp 15067 89
* 1 15064
+ 15069 5
= 0 15070
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 15068 15075
imp 15076 89
* 283 0
s 15078
= 282 15079
imp 15080 89
all 15081
imp 15082 89
* 1 15079
+ 15084 6
= 0 15085
imp 15086 89
all 15087
imp 15088 89
imp 15089 89
imp 15083 15090
imp 15091 89
imp 280 15092
= 7 15079
imp 15094 89
all 15095
imp 15096 89
+ 15084 5
= 0 15098
imp 15099 89
all 15100
imp 15101 89
imp 15102 89
imp 15097 15103
imp 15104 89
imp 300 15105
imp 15106 89
imp 15093 15107
imp 15108 89
imp 15077 15109
imp 246 15110
all 15111
all 15112
imp 15062 89
imp 15113 15114
imp 15115 89
imp 15116 89
imp 15062 15117
imp 15118 89
spec 15044 0 1418
= 1876 15049
spec 15051 0 1418
= 1 15049
= 15049 193
mul0 51
law 15125
refl 15049
law 15127
subst 15124 15048 0 15126 15128
subst 15123 15049 51 15129 15128
subst 4072 51 15049 15130 1880
mp 15121 15122 15131
intro 15132
mp 15053 1418 15133
* 0 15049
+ 15135 0
= 0 15136
spec 15057 0 1418
= 1 15136
= 15136 1
= 15136 1896
= 15135 1
* 0 51
spec 49 51 1418
= 15135 48
refl 15135
law 15146
subst 15145 15049 51 15129 15147
subst 15142 15143 0 15144 15148
refl 15136
law 15150
subst 15141 15135 0 15149 15151
subst 15140 4057 0 4059 15152
subst 15139 15136 0 15153 15151
mp 15137 15138 15154
intro 15155
mp 15059 15134 15156
intro 15157
mp 15062 1418 15158
mp 15113 1418 8363
mp 15062 15160 15158
intro 15161
mp 15116 15159 15162
intro 15163
mp 15119 15120 15164
intro 15165
mp 15046 15047 15166
intro 15167
mp 332 15007 15168
intro 15169
mp 186 1418 9678
intro 15171
dne 15172
intro 15173
gen 15174
gen 15175
mp 226 15170 15176
intro 15177
imp 388 380
spec 206 5 1418
spec 15179 1 15180
mp 200 15181 1418
mp 204 2922 15182
subst 1090 1 5 1418 2455
mp 104 4514 15184
mp 108 1418 15185
intro 15186
mp 1309 15183 15187
intro 15188
gen 15189
gen 15190
mp 222 15178 15191
intro 15192
spec 2324 1 2325
spec 3219 5 15194
spec 7047 1 7048
mp 108 15196 1418
mp 187 15197 1418
mp 186 15195 15198
mp 204 15199 1418
mp 3134 3135 15200
intro 15201
dne 15202
intro 15203
intro 15204
gen 15205
gen 15206
mp 215 15193 15207
intro 15208
mp 192 14276 1418
spec 1280 1 1418
+ 651 5
= 15212 1
= 1 133
refl 135
law 15215
subst 15214 135 17 1418 15216
subst 1001 17 135 15217 2434
= 15212 128
+ 51 8110
+ 112 193
+ 127 6
= 1 15222
= 15222 1
+ 112 227
+ 127 1920
= 15226 1
+ 51 113
+ 51 7933
= 15229 227
spec 3585 1 3586
refl 15228
law 15232
subst 15230 113 8110 15231 15233
spec 4920 1 4926
subst 15227 15228 15220 15234 15235
= 15222 128
refl 15221
law 15238
subst 15237 193 227 3260 15239
subst 15224 15225 15220 15236 15240
subst 15223 15221 15220 15241 15239
+ 3554 1
+ 3556 5
= 15244 1
+ 3556 1
= 15246 4919
spec 1924 112 1925
spec 15247 1 15248
subst 15245 15228 15220 15234 15249
= 15212 13
refl 755
law 15252
subst 15251 399 3554 3607 15253
subst 15213 15243 15220 15250 15254
subst 15213 15220 15221 15242 15255
subst 15219 193 5 13607 15256
subst 15213 135 17 15218 15257
mp 2223 15211 15258
intro 15259
mp 1282 1418 15260
intro 15261
gen 15262
mp 196 15210 15263
intro 15264
dne 15265
mp 2226 1418 15266
intro 15267
= 112 113
= 1 3591
refl 4596
law 15271
subst 15270 4596 17 4598 15272
subst 15269 0 1 14279 15273
subst 5652 25 5 1418 15274
mp 37 1418 15275
intro 15276
dne 15277
mp 2226 1418 15278
intro 15279
mp 192 15268 15280
intro 15281
dne 15282
mp 2226 1418 15283
intro 15284
gen 15285
mp 107 1418 15286
intro 15287
dne 15288
intro 15289
intro 15290
gen 15291
gen 15292
mp 211 15209 15293
intro 15294
= 8 168
imp 15296 89
all 15297
imp 15298 89
imp 223 15299
all 15300
imp 206 15301
all 15302
imp 97 89
imp 15304 1778
all 15305
ind 206
mp 97 1418 1835
intro 15308
dne 15309
intro 15310
gen 15311
mp 15306 15307 15312
= 25 399
imp 15314 89
all 15315
imp 15316 89
spec 175 1 1418
spec 174 17 15318
spec 2591 1 1418
= 652 6
imp 15321 89
all 15322
imp 15323 89
imp 725 15324
spec 175 17 1418
spec 15325 1 15326
mp 121 15327 1418
subst 2185 193 5 13607 15328
mp 2226 1418 15329
intro 15330
mp 388 15320 15331
mp 380 15319 15332
subst 14647 193 5 13607 15333
mp 15317 1418 15334
intro 15335
gen 15336
mp 196 15210 15337
intro 15338
dne 15339
mp 15299 1418 15340
intro 15341
spec 97 6 1418
subst 3826 0 1 14279 15343
mp 15299 1418 15344
intro 15345
mp 192 15342 15346
intro 15347
dne 15348
intro 15349
gen 15350
intro 15351
gen 15352
mp 15303 15313 15353
mp 207 15295 15354
intro 15355
= 193 0
imp 15357 89
= 6 193
imp 15359 89
all 15360
imp 15361 89
imp 15358 15362
imp 198 15363
all 15364
= 0 0
imp 15366 89
= 0 193
imp 15368 89
all 15369
imp 15370 89
imp 15367 15371
ind 198
mp 15366 1418 2440
intro 15374
dne 15375
intro 15376
mp 15372 15373 15377
= 193 193
spec 15360 1 1418
refl 193
law 15381
mp 15379 15380 15382
intro 15383
intro 15384
intro 15385
gen 15386
mp 15365 15378 15387
mp 199 15356 15388
intro 15389
mp 186 15195 1418
spec 110 1 1418
spec 109 5 15392
subst 274 5 1 1418 2908
mp 1090 15393 15394
mp 204 15391 15395
mp 3134 3135 15396
intro 15397
intro 15398
gen 15399
gen 15400
mp 190 15390 15401
intro 15402
nz 1
law 15404
+ 5 193
= 15406 3238
+ 1 6
= 15408 1896
= 6 0
imp 15409 15410
+ 1 168
= 15412 13
= 168 5
imp 15413 15414
all 15415
spec 46 193 1418
spec 15416 0 15417
spec 15411 5 15418
+ 17 6
= 15420 1
= 1 4596
refl 3238
law 15423
subst 15422 3238 5 12870 15424
subst 12847 5 3238 15425 1418
+ 17 1920
= 15427 1
+ 17 227
= 15429 12857
spec 10598 51 10599
spec 15430 1 15431
subst 15428 1922 12844 12855 15432
= 15420 25
refl 15406
law 15435
subst 15434 193 227 3260 15436
subst 15421 11792 12844 15433 15437
subst 15421 12844 7 12885 15438
subst 15421 7 3238 15426 15439
mp 15407 15419 15440
mp 15357 15405 15441
mp 89 1418 15442
intro 15443
gen 15444
mp 179 1418 15445
intro 15446
dne 15447
intro 15448
gen 15449
mp 182 15403 15450
intro 15451
spec 2317 1 1418
+ 399 5
= 15454 193
= 1 135
refl 25
law 15457
subst 15456 25 5 1418 15458
subst 274 5 25 15459 2908
= 15454 1
+ 51 42
s 25
s 135
= 1 15464
= 15464 1
+ 42 51
+ 5 112
+ 15468 51
= 15469 1
+ 1 12848
spec 11793 17 11795
+ 1 12864
+ 5 3583
= 15474 8
refl 15473
law 15476
subst 15475 12864 12848 13249 15477
+ 15468 1
= 15479 10596
spec 22 17 10312
spec 15480 51 15481
subst 15470 15473 15471 15478 15482
subst 15470 15471 15462 15472 15483
s 42
= 1 15469
+ 42 0
s 15487
+ 15468 0
s 15489
= 15490 193
add0 42
law 15492
refl 15488
law 15494
subst 15491 15487 42 15493 15495
addS 42 0
law 15497
subst 15470 15488 15485 15496 15498
refl 15467
law 15500
subst 15486 15467 15485 15499 15501
= 15464 193
spec 8111 1 8112
refl 15463
law 15505
subst 15503 25 42 15504 15506
subst 15466 15485 15467 15502 15507
subst 15466 15467 15462 15484 15508
subst 15465 15463 15462 15509 15506
+ 3554 5
= 15511 1
+ 51 135
= 15513 227
refl 12857
law 15515
subst 15514 25 42 15504 15516
= 15243 15228
spec 1924 17 1925
spec 15518 1 15519
subst 15512 12857 15462 15517 15520
= 15454 13
refl 169
law 15523
subst 15522 168 12848 13262 15524
subst 15461 12856 15462 15521 15525
subst 15461 15462 15463 15510 15526
subst 15455 25 5 15460 15527
mp 170 15453 15528
intro 15529
mp 2319 1418 15530
intro 15531
gen 15532
mp 107 1418 15533
intro 15534
dne 15535
intro 15536
gen 15537
gen 15538
mp 176 15452 15539
intro 15540
spec 130 1 1418
+ 113 5
= 15543 18
= 11056 113
= 7933 112
imp 15545 15546
= 7806 8
= 7805 5
imp 15548 15549
all 15550
spec 40 113 1418
spec 15551 17 15552
spec 15547 5 15553
+ 7933 17
= 15555 1
+ 1 15468
+ 133 5
= 1 15558
= 15558 1
+ 17 127
+ 15561 5
= 15562 1
+ 5 8110
spec 32 112 10614
+ 17 7933
= 15566 25
refl 10596
law 15568
subst 15567 113 8110 15231 15569
+ 15561 1
+ 17 128
= 15571 15572
spec 10269 112 10270
spec 15573 1 15574
subst 15563 10596 15564 15570 15575
subst 15563 15564 15557 15565 15576
= 15558 13
spec 3585 5 3586
refl 159
law 15580
subst 15578 135 15468 15579 15581
subst 15560 15479 15557 15577 15582
subst 15559 159 15557 15583 15581
+ 8110 5
+ 5 127
+ 15586 17
= 15587 1
+ 1 135
+ 5 133
= 15590 8
refl 15589
law 15592
subst 15591 135 15468 15579 15593
+ 15586 1
= 15595 10759
spec 22 112 10312
spec 15596 5 15597
subst 15588 15589 15557 15594 15598
= 15555 42
refl 15543
law 15601
subst 15600 113 8110 15231 15602
subst 15556 15585 15557 15599 15603
subst 15556 15557 159 15584 15604
subst 15556 159 18 1418 15605
mp 15544 15554 15606
mp 114 15542 15607
intro 15608
mp 132 1418 15609
intro 15610
gen 15611
mp 162 1418 15612
intro 15613
dne 15614
intro 15615
gen 15616
gen 15617
gen 15618
mp 167 15541 15619
intro 15620
= 3495 146
imp 15622 89
all 15623
imp 15624 89
= 3507 3333
imp 15626 89
all 15627
imp 15628 89
+ 3401 3413
+ 3333 15630
= 15631 146
spec 15627 15630 1418
+ 3406 64
+ 3352 15634
= 15635 11457
= 1 10153
refl 568
law 15638
subst 15637 568 127 1418 15639
subst 5119 127 568 15640 9135
* 10153 5
+ 3406 15642
+ 3352 15643
* 10153 1
= 15644 15645
= 1 7933
refl 113
law 15648
subst 15647 113 17 1418 15649
subst 1001 17 113 15650 2434
= 15644 1
+ 3401 11103
+ 10193 15653
+ 64 15654
* 568 113
* 10153 7933
= 1 15657
= 15657 1
+ 5 465
* 15660 8110
+ 17 605
* 15662 15586
= 15663 1
+ 64 3401
+ 10193 11103
+ 15665 15666
+ 2399 3406
* 127 605
+ 10212 15669
+ 15668 15670
= 15671 1
+ 3401 15666
+ 64 15673
+ 3406 15670
+ 2399 15675
= 15676 11007
+ 3406 10239
+ 10212 3407
= 15678 15679
spec 13305 10193 13306
spec 15680 11103 15681
refl 15674
law 15683
subst 15677 15673 15654 15682 15684
+ 15668 1
+ 2399 3407
= 15686 15687
spec 11123 3401 11124
spec 15688 15666 15689
subst 15672 15674 15655 15685 15690
* 5 8110
* 465 8110
+ 15692 15693
* 17 15586
* 605 15586
+ 15695 15696
= 15697 1
+ 15665 15693
+ 15668 15696
= 15700 15686
= 15696 1
+ 10518 3333
+ 10818 3352
= 15704 1
+ 10193 3333
+ 10212 3352
= 15707 10239
spec 10825 112 10826
refl 15706
law 15710
subst 15708 3333 11103 15709 15711
+ 1 3352
= 15704 15713
refl 15703
law 15715
subst 15714 10518 10193 10827 15716
subst 15705 15706 15666 15712 15717
* 605 8
+ 10818 10824
= 15719 15720
* 612 8
* 612 5
+ 15723 13423
= 15722 15724
all 15725
spec 74 465 1418
spec 15726 1 15727
spec 15721 112 15728
subst 15702 15703 15666 15718 15729
refl 15699
law 15731
subst 15701 15693 15666 15730 15732
+ 1 15696
= 15697 15734
= 15695 1
+ 59 3401
+ 69 3406
= 15738 3408
refl 15737
law 15740
subst 15739 59 64 2405 15741
spec 10379 1 10380
spec 72 112 15743
subst 15736 15737 15665 15742 15744
refl 15694
law 15746
subst 15735 15692 15665 15745 15747
subst 15698 15699 15667 15733 15748
* 15662 1
+ 70 10824
= 15750 15751
* 135 1
+ 354 59
= 15753 15754
all 15755
spec 80 5 1418
spec 15756 465 15757
spec 15752 8110 15758
subst 15664 15694 15667 15749 15759
subst 15664 15667 15655 15691 15760
* 15660 113
* 15662 7933
= 15763 15750
refl 15762
law 15765
subst 15764 113 8110 15231 15766
* 1 7933
= 15657 15768
spec 10465 5 10466
refl 15656
law 15771
subst 15769 568 15660 15770 15772
subst 15659 15762 15661 15767 15773
subst 15659 15661 15655 15761 15774
subst 15658 15656 15655 15775 15772
+ 10193 3401
+ 64 15777
+ 11103 15778
+ 10212 3406
+ 2399 15780
+ 15669 15781
= 15782 1
+ 11103 15777
+ 64 15784
+ 15669 15780
+ 2399 15786
= 15787 11007
= 15786 1
+ 11103 3401
+ 10193 15790
+ 15669 3406
+ 10212 15792
= 15793 10239
+ 15669 1
+ 1 15669
= 15795 15796
spec 15 11103 1418
spec 15797 3401 15798
refl 15791
law 15800
subst 15794 15790 15653 15799 15801
+ 15669 10239
+ 10212 15795
= 15803 15804
* 465 612
+ 15806 8
+ 15806 1
+ 5 15808
= 15807 15809
all 15810
spec 34 11103 1418
spec 15811 10193 15812
spec 15805 3401 15813
subst 15789 15791 15654 15802 15814
refl 15785
law 15816
subst 15788 15784 15654 15815 15817
+ 15669 11007
+ 2399 15795
= 15819 15820
spec 15811 64 15812
spec 15821 15777 15822
subst 15783 15785 15655 15818 15823
* 568 1
+ 3401 15825
+ 11103 15826
+ 15669 15643
= 15828 15795
= 15643 1
+ 64 10193
+ 3401 15831
+ 2399 10212
+ 3406 15833
= 15834 1
+ 3401 10193
+ 64 15836
+ 3406 10212
+ 2399 15838
= 15839 11007
spec 3409 10193 3410
refl 15837
law 15842
subst 15840 15836 15777 15841 15843
+ 3406 11007
= 15845 15687
spec 13305 64 13306
spec 15846 10193 15847
subst 15835 15837 15778 15844 15848
= 15643 3407
= 15642 1
* 15660 1
* 15662 5
= 15853 1
+ 59 10518
+ 69 10818
= 15856 1
+ 64 10518
+ 2399 10818
= 15859 11007
refl 15858
law 15861
subst 15860 10518 10193 10827 15862
= 15856 10831
refl 15855
law 15865
subst 15864 59 64 2405 15866
subst 15857 15858 15831 15863 15867
spec 15752 1 15758
subst 15854 15855 15831 15868 15869
= 15642 64
refl 15825
law 15872
subst 15871 568 15660 15770 15873
subst 15851 15852 15831 15870 15874
refl 15826
law 15876
subst 15850 15825 15831 15875 15877
subst 15830 15832 15778 15849 15878
refl 15827
law 15880
subst 15829 15826 15778 15879 15881
+ 1 15643
= 15644 15883
+ 3333 15826
refl 15885
law 15886
subst 15884 3333 11103 15709 15887
subst 15652 15827 15779 15882 15888
subst 15652 15779 15655 15824 15889
subst 15652 15655 15656 15776 15890
subst 15646 113 17 15651 15891
subst 15636 568 127 15641 15892
mp 15632 15633 15893
intro 15894
mp 15629 1418 15895
intro 15896
gen 15897
mp 116 1418 15898
intro 15899
dne 15900
mp 15625 1418 15901
intro 15902
gen 15903
mp 131 1418 15904
intro 15905
dne 15906
intro 15907
intro 15908
gen 15909
gen 15910
gen 15911
gen 15912
mp 158 15621 15913
intro 15914
+ 465 112
+ 15916 1
= 15917 133
imp 15918 89
all 15919
imp 15920 89
+ 605 127
+ 15922 1
= 15923 15916
imp 15924 89
all 15925
imp 15926 89
+ 15916 8
= 15928 133
spec 15925 8 1418
+ 15922 18
= 15931 8110
+ 10153 1
= 15931 15933
= 15931 1
+ 112 465
+ 5 15936
+ 1 15937
+ 568 113
+ 10153 7933
= 1 15940
= 15940 1
+ 15660 8110
+ 15662 15586
= 15944 1
+ 1 15936
+ 5 15946
spec 32 15936 10614
+ 465 8110
+ 5 15949
+ 605 15586
+ 17 15951
= 15952 25
= 15951 1
+ 1 15916
+ 5 15922
= 15956 8
spec 10465 112 10466
refl 15955
law 15959
subst 15957 15916 15936 15958 15960
+ 612 8
+ 5 5909
= 15962 15963
all 15964
spec 34 465 1418
spec 15965 1 15966
spec 4990 112 15967
subst 15954 15955 15946 15961 15968
refl 15950
law 15970
subst 15953 15949 15946 15969 15971
+ 15662 1
+ 17 2680
= 15973 15974
spec 10269 465 10270
spec 15975 8110 15976
subst 15945 15950 15947 15972 15977
subst 15945 15947 15938 15948 15978
+ 15660 113
+ 15662 7933
= 15981 15973
refl 15980
law 15983
subst 15982 113 8110 15231 15984
+ 1 7933
= 15940 15986
refl 15939
law 15988
subst 15987 568 15660 15770 15989
subst 15942 15980 15943 15985 15990
subst 15942 15943 15938 15979 15991
subst 15941 15939 15938 15992 15989
+ 15936 13
+ 127 605
+ 15995 10321
= 15996 1
+ 1 15660
+ 112 15998
+ 5 15662
+ 127 16000
= 16001 1
+ 112 15660
+ 1 16003
+ 127 15662
+ 5 16005
= 16006 8
+ 127 25
= 16008 15572
spec 4924 5 4925
spec 16009 465 16010
refl 16004
law 16012
subst 16007 16003 15937 16011 16013
spec 10760 15660 10761
subst 16002 16004 15938 16014 16015
+ 465 13
+ 112 16017
+ 605 10321
+ 127 16019
= 16020 128
= 16019 1
+ 1 568
+ 5 10153
= 16024 8
refl 16023
law 16026
subst 16025 568 15660 15770 16027
spec 4990 5 15967
subst 16022 16023 15998 16028 16029
refl 16018
law 16031
subst 16021 16017 15998 16030 16032
+ 15995 1
+ 127 2680
= 16034 16035
spec 4944 465 4945
spec 16036 13 16037
subst 15997 16018 15999 16033 16038
subst 15997 15999 15938 16016 16039
+ 15936 8
+ 15995 18
= 16042 16034
refl 16041
law 16044
subst 16043 8 13 10556 16045
+ 1 18
= 15931 16047
refl 15928
law 16049
subst 16048 15916 15936 15958 16050
subst 15935 16041 15994 16046 16051
subst 15935 15994 15938 16040 16052
subst 15935 15938 15939 15993 16053
subst 15934 113 17 15651 16054
subst 15932 568 127 15641 16055
mp 15929 15930 16056
intro 16057
mp 15927 1418 16058
intro 16059
gen 16060
mp 116 1418 16061
intro 16062
dne 16063
mp 15921 1418 16064
intro 16065
gen 16066
mp 131 1418 16067
intro 16068
dne 16069
intro 16070
intro 16071
gen 16072
gen 16073
gen 16074
gen 16075
mp 145 15915 16076
intro 16077
= 10758 17
spec 2572 8 1418
+ 465 18
= 16081 1
= 16081 13
= 1 7805
subst 16084 7933 112 1418 7940
refl 112
law 16086
subst 5060 112 7933 16085 16087
+ 1 15586
+ 7805 5
= 1 16090
= 16090 1
+ 8107 5
= 16093 1
+ 5 3584
spec 32 127 10614
+ 17 568
= 16097 25
spec 4933 1 4934
refl 10759
law 16100
subst 16098 128 3584 16099 16101
+ 8107 1
+ 17 2570
= 16103 16104
spec 10269 127 10270
spec 16105 1 16106
subst 16094 10759 16095 16102 16107
subst 16094 16095 16089 16096 16108
= 16090 13
spec 4933 5 4934
refl 11056
law 16112
subst 16110 7933 15586 16111 16113
subst 16092 15595 16089 16109 16114
subst 16091 11056 16089 16115 16113
+ 127 13
+ 465 10321
= 16118 1
+ 5 7805
= 16120 8
refl 15986
law 16122
subst 16121 7933 15586 16111 16123
spec 4991 1 4992
spec 4923 5 16125
subst 16119 15986 16089 16124 16126
= 16081 2570
refl 10758
law 16129
subst 16128 8 13 10556 16130
subst 16082 16117 16089 16127 16131
subst 16082 16089 11056 16116 16132
subst 16083 7933 112 16088 16133
subst 16082 113 17 15651 16134
mp 16079 16080 16135
intro 16136
mp 2574 1418 16137
intro 16138
gen 16139
mp 116 1418 16140
intro 16141
dne 16142
mp 4651 1418 16143
intro 16144
gen 16145
mp 116 1418 16146
intro 16147
dne 16148
intro 16149
intro 16150
gen 16151
gen 16152
gen 16153
mp 126 16078 16154
intro 16155
= 3238 1
spec 106 0 1418
= 4596 1
subst 16159 5 1 1418 12870
mp 16157 16158 16160
intro 16161
intro 16162
gen 16163
gen 16164
mp 111 16156 16165
intro 16166
= 2008 193
spec 100 51 1418
subst 1088 193 227 3260 15382
subst 3236 227 193 16170 3233
mp 16168 16169 16171
intro 16172
gen 16173
mp 103 16167 16174
intro 16175
spec 95 1 1418
spec 3 1 1418
mp 3 16177 16178
intro 16179
gen 16180
mp 98 16176 16181
intro 16182
= 1896 1
spec 90 0 1418
mp 16184 16185 3242
intro 16186
gen 16187
mp 93 16183 16188
intro 16189
* 69 193
* 5 193
* 17 16192
= 16191 16193
imp 84 16194
all 16195
* 59 0
* 1 0
* 5 16198
= 16197 16199
ind 84
* 69 0
= 16202 1
* 5 0
= 3029 70
= 1 16204
mul0 1
law 16207
refl 16198
law 16209
subst 16206 16198 0 16208 16210
refl 16204
law 16212
subst 16205 0 16198 16211 16213
= 1 3029
mul0 5
law 16216
subst 16215 16204 0 16217 16213
subst 2386 16204 16199 16214 16218
mul0 59
law 16220
subst 16203 0 16199 16219 16221
mp 16200 16201 16222
* 449 6
= 16224 1
+ 82 69
* 449 5
+ 16227 449
= 16228 1
+ 83 69
+ 13530 449
= 16231 1
+ 59 5
* 17 16233
+ 69 17
* 112 16235
= 16236 354
* 17 6
= 1 16238
mulS 5 1
law 16240
refl 16192
law 16242
subst 16239 16192 16233 16241 16243
refl 16234
law 16245
subst 16237 16233 16192 16244 16246
= 1 16236
+ 69 1
* 112 16249
+ 13530 354
= 16250 16251
spec 11189 59 11190
spec 16252 5 16253
subst 16248 16234 16230 16254 16246
subst 16232 16234 16193 16247 16255
= 16228 12653
refl 16226
law 16258
subst 16257 82 83 1418 16259
subst 16229 16230 16193 16256 16260
mulS 69 1
law 16262
subst 16225 16226 16193 16261 16263
intro 16264
gen 16265
mp 16196 16223 16266
gen 16267
gen 16268
mp 87 16190 16269
intro 16270
* 4646 5
= 16272 1
* 1 18
* 5 4646
= 16275 1
+ 2402 64
+ 3401 2399
= 16278 1
+ 70 64
+ 148 2399
= 16281 2977
spec 66 1 1418
spec 65 5 16283
refl 16280
law 16285
subst 16282 64 59 16284 16286
+ 1 2399
= 16278 16288
spec 65 17 16283
refl 16277
law 16291
subst 16289 2402 70 16290 16292
subst 16279 16280 77 16287 16293
* 5 113
+ 3401 59
= 16295 16296
spec 73 17 3928
spec 16297 5 16298
subst 16276 16277 77 16294 16299
* 4646 1
* 1 4646
= 16301 16302
spec 66 18 1418
spec 16303 1 16304
subst 16273 16274 77 16300 16305
gen 16306
gen 16307
gen 16308
mp 81 16271 16309
intro 16310
* 17 15406
* 17 193
+ 69 16313
= 16312 16314
imp 72 16315
all 16316
* 5 1896
+ 59 16204
= 16318 16319
ind 72
* 17 3238
= 16322 1
= 69 1
+ 59 0
+ 69 0
= 16326 16249
refl 16325
law 16328
subst 16327 0 16204 16218 16329
= 1 16326
add0 59
law 16332
subst 16331 16325 59 16333 16329
subst 16324 16325 16319 16330 16334
= 16322 70
refl 16318
law 16337
subst 16336 1896 1 3242 16338
subst 16323 59 16319 16335 16339
mp 16320 16321 16340
* 112 15420
= 16342 1
* 17 9
s 18
* 112 16345
= 16346 1
+ 68 17
* 112 18
+ 16349 112
= 16350 1
+ 71 17
+ 449 148
+ 16353 112
= 16354 1
+ 70 17
+ 69 16356
+ 148 112
+ 449 16358
= 16359 2502
* 112 6
= 1 16361
mulS 17 1
law 16363
refl 16313
law 16365
subst 16362 16313 16356 16364 16366
refl 16357
law 16368
subst 16360 16356 16313 16367 16369
+ 16353 1
+ 449 2977
= 16371 16372
+ 2511 5
+ 16374 1
+ 2511 8
= 16375 16376
all 16377
spec 23 69 1418
spec 16378 70 16379
spec 16373 17 16380
subst 16355 16357 16314 16370 16381
= 16350 8110
refl 16348
law 16384
subst 16383 68 71 1418 16385
subst 16351 16352 16314 16382 16386
mulS 17 8
law 16388
subst 16347 16348 16314 16387 16389
= 16342 354
addS 5 1
law 16392
refl 16312
law 16394
subst 16391 15406 9 16393 16395
subst 16343 16344 16314 16390 16396
intro 16397
gen 16398
mp 16317 16341 16399
gen 16400
gen 16401
mp 75 16311 16402
intro 16403
= 16192 14299
imp 65 16405
all 16406
= 16198 48
ind 65
= 16204 1
subst 3068 48 0 3066 3070
subst 16410 0 48 16411 16208
mp 16408 16409 16412
= 16238 1
= 16235 1
+ 64 5
* 6 17
= 1 16417
spec 62 1 1418
spec 61 5 16419
refl 14299
law 16421
subst 16418 14299 16416 16420 16422
= 16235 42
refl 16233
law 16425
subst 16424 59 64 1418 16426
subst 16415 16416 14299 16423 16427
subst 16414 16233 14299 16428 16241
intro 16429
gen 16430
mp 16407 16413 16431
gen 16432
mp 67 16404 16433
intro 16434
* 6 193
+ 16192 193
= 16436 16437
imp 61 16438
all 16439
+ 16198 0
= 14423 16441
ind 61
= 14427 1
+ 16204 0
= 1 16445
add0 16198
law 16447
refl 16441
law 16449
subst 16446 16441 16198 16448 16450
subst 2386 16198 16441 16451 16211
subst 16444 0 16441 16452 14431
mp 16442 16443 16453
* 168 6
= 16455 1
+ 13097 168
= 16457 1
+ 60 6
+ 69 5
+ 16460 168
= 16461 1
+ 60 5
s 16463
+ 16460 17
s 16465
= 16466 1
+ 16233 1
s 16468
+ 16235 5
s 16470
= 16471 1
+ 16233 193
+ 16235 6
= 16474 15408
refl 16473
law 16476
subst 16475 16233 16192 16244 16477
= 1 16474
addS 16233 1
law 16480
subst 16479 16473 16469 16481 16477
subst 16472 16473 16437 16478 16482
= 16466 193
+ 16460 1
+ 16249 5
= 16485 16486
+ 538 1
+ 2502 5
= 16488 16489
all 16490
spec 29 59 1418
spec 16491 1 16492
spec 16487 5 16493
refl 16464
law 16495
subst 16484 16463 16468 16494 16496
subst 16467 16469 16437 16483 16497
addS 60 5
law 16499
subst 16462 16464 16437 16498 16500
= 16457 15412
subst 16502 58 60 1418 14544
subst 16458 16459 16437 16501 16503
mulS 6 1
law 16505
subst 16456 14542 16437 16504 16506
intro 16507
gen 16508
mp 16440 16454 16509
gen 16510
mp 63 16435 16511
intro 16512
* 51 193
= 16514 193
imp 56 16515
all 16516
= 15048 0
ind 56
mp 16518 16519 15126
* 51 6
= 16521 1
+ 55 51
+ 228 51
= 16524 1
+ 55 0
s 16526
+ 228 0
s 16528
= 16529 1
subst 3252 55 1 1418 3255
= 16529 193
add0 55
law 16533
refl 16527
law 16535
subst 16532 16526 55 16534 16536
subst 16530 3221 193 16531 16537
addS 55 0
law 16539
subst 16525 16527 193 16538 16540
mulS 51 1
law 16542
subst 16522 16523 193 16541 16543
intro 16544
gen 16545
mp 16517 16520 16546
mp 57 16513 16547
intro 16548
= 3917 1
+ 16198 1
+ 16204 5
= 16552 1
= 16552 13
refl 16551
law 16555
subst 16554 16198 0 16208 16556
subst 16553 2 1 16178 16557
mulS 1 0
law 16559
subst 16550 16551 1 16558 16560
gen 16561
mp 54 16549 16562
intro 16563
* 0 193
= 16565 0
imp 49 16566
all 16567
= 1189 0
ind 49
mp 16569 16570 4062
* 0 6
= 16572 1
+ 48 0
+ 3067 0
= 16575 1
add0 48
law 16577
subst 16576 48 0 1418 16578
mulS 0 1
law 16580
subst 16573 16574 0 16579 16581
intro 16582
gen 16583
mp 16568 16571 16584
mp 50 16564 16585
intro 16586
= 113 25
imp 16588 5482
= 128 8
= 127 5
imp 16590 16591
all 16592
spec 40 17 1418
spec 16593 5 16594
spec 16589 1 16595
= 135 1
= 15468 1
spec 14 5 3232
subst 16598 13 8 16599 1418
subst 16597 42 8 16600 15504
mp 36 16596 16601
intro 16602
gen 16603
gen 16604
gen 16605
mp 47 16587 16606
intro 16607
+ 17 193
= 16609 15406
imp 16610 37
imp 38 16611
all 16612
= 3238 1896
imp 16614 104
ind 38
subst 16159 1896 1 3242 1418
subst 2447 3238 1 16617 15425
intro 16618
mp 16615 16616 16619
= 15463 9
inj 25 8
law 16622
+ 112 6
= 16624 1
subst 16625 15406 9 16393 1418
= 1 16624
addS 17 1
law 16628
refl 16609
law 16630
subst 16627 16609 15463 16629 16631
subst 15466 16609 9 16626 16632
mp 16621 16623 16633
mp 36 1418 16634
intro 16635
intro 16636
gen 16637
mp 16613 16620 16638
gen 16639
gen 16640
mp 41 16608 16641
intro 16642
+ 112 18
= 16644 1
+ 4646 5
= 16646 1
+ 10321 1
+ 17 112
+ 16649 1
= 16650 11034
spec 10269 17 10270
spec 16651 1 16652
= 16646 13
spec 8111 5 8112
refl 19
law 16656
subst 16654 18 10321 16655 16657
subst 16647 16648 31 16653 16658
= 1 16646
+ 4646 1
= 16661 11033
spec 11058 5 11059
spec 16662 1 16663
subst 16660 19 20 16664 16657
subst 16645 19 31 16659 16665
gen 16666
gen 16667
gen 16668
mp 35 16643 16669
intro 16670
+ 17 13
+ 135 17
= 1 16673
spec 11058 1 11059
spec 10268 5 16675
refl 26
law 16677
subst 16674 26 16672 16676 16678
= 16644 113
refl 20
law 16681
subst 16680 8 13 10556 16682
subst 16645 16672 26 16679 16683
subst 16647 20 26 16684 16664
gen 16685
gen 16686
gen 16687
mp 30 16671 16688
intro 16689
+ 18 193
+ 17 15406
= 16691 16692
imp 21 16693
all 16694
+ 8 0
+ 5 1896
= 16696 16697
ind 21
+ 18 0
= 16700 1
= 18 25
= 1 3238
refl 1896
law 16704
subst 16703 1896 1 3242 16705
refl 8
law 16707
subst 16702 1 1896 16706 16708
add0 8
law 16710
subst 16701 8 16697 16709 16711
mp 16698 16699 16712
+ 4646 6
= 16714 1
s 19
s 16646
= 16717 1
s 20
s 16644
= 16720 1
+ 17 9
+ 112 16345
= 16723 113
= 1 15420
subst 16725 15406 9 16393 15436
refl 16722
law 16727
subst 16724 9 15406 16726 16728
= 1 16723
addS 17 8
law 16731
subst 16730 16722 16719 16732 16728
subst 16721 16722 16692 16729 16733
= 16717 193
refl 16716
law 16736
subst 16735 19 20 1418 16737
subst 16718 16719 16692 16734 16738
addS 18 1
law 16740
subst 16715 16716 16692 16739 16741
intro 16742
gen 16743
mp 16695 16713 16744
gen 16745
gen 16746
mp 24 16690 16747
intro 16748
= 15406 12839
imp 14 16750
all 16751
= 1896 2
ind 14
+ 0 5
= 1 16755
refl 2
law 16757
subst 16756 2 1 16178 16758
subst 16157 1 2 16759 3242
mp 16753 16754 16760
= 16345 1
s 13
= 1 12842
spec 11 1 1418
spec 10 5 16765
subst 16764 12839 16763 16766 12890
= 16345 193
refl 9
law 16769
subst 16768 8 13 1418 16770
subst 16762 16763 12839 16767 16771
subst 15421 9 12839 16772 16393
intro 16773
gen 16774
mp 16752 16761 16775
gen 16776
mp 16 16749 16777
intro 16778
+ 6 193
s 15406
= 16780 16781
imp 10 16782
all 16783
+ 193 0
= 16785 3237
ind 10
+ 6 0
= 16788 1
subst 15359 1 1896 16706 15382
add0 193
law 16791
subst 16789 193 3237 16790 16792
mp 16786 16787 16793
+ 168 6
= 16795 1
s 7
s 12845
= 16798 1
s 9
s 16345
= 16801 193
refl 16800
law 16803
subst 16802 9 15406 16726 16804
= 16798 193
refl 16797
law 16807
subst 16806 7 9 1418 16808
subst 16799 16800 16781 16805 16809
addS 6 1
law 16811
subst 16796 16797 16781 16810 16812
intro 16813
gen 16814
mp 16784 16794 16815
gen 16816
mp 12 16779 16817
intro 16818
+ 0 193
= 16820 193
imp 3 16821
all 16822
= 4057 0
ind 3
mp 16824 16825 4059
+ 0 6
= 16827 1
s 2
s 16755
= 16830 193
refl 16829
law 16832
subst 16831 2 1 1418 16833
addS 0 1
law 16835
subst 16828 16829 193 16834 16836
intro 16837
gen 16838
mp 16823 16826 16839
mp 4 16819 16840"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 14
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 14 result10
    (link Peanis.Theory.pa target part10.rest 3 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → ((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False)) → ((((∀ n1 : Nat, (((n0 + n1) = (Nat.succ (Nat.succ 0))) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5))) → False)) → False) → False)) → False)) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4)))) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = 0))) → (∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0))))) ∧ ((∃ n1 : Nat, ((n0 + n1) = (Nat.succ (Nat.succ 0)))) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (Nat.succ n5)))))) ∧ ((((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → (((n6 = (Nat.succ 0)) → False) → (n6 = n4))))) → False) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n5)))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)))))))) → (n1 = 0)))))) :=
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
