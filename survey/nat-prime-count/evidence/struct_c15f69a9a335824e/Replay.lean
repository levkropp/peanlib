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
= 23 1
imp 24 8
all 25
imp 26 8
s 4
+ 28 2
v n3
* 22 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
v n4
* 2 32
+ 38 4
= 37 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 36 44
imp 45 8
s 1
+ 47 2
= 48 12
imp 49 8
all 50
imp 51 8
* 4 2
= 53 30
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
s 28
+ 67 2
s 22
* 69 30
s 70
= 68 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 28
= 37 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
imp 66 84
imp 66 8
= 29 71
imp 87 8
all 88
imp 89 8
+ 76 4
= 37 91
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
imp 46 102
imp 27 103
all 104
all 105
s 30
+ 107 2
* 47 4
s 109
= 108 110
imp 111 8
all 112
imp 113 8
* 2 110
+ 115 30
= 12 116
imp 117 8
all 118
imp 119 8
imp 120 8
imp 114 121
imp 122 8
imp 123 8
imp 106 124
imp 125 8
imp 126 8
imp 21 127
imp 128 8
imp 129 8
all 130
imp 131 8
imp 132 8
all 133
imp 134 8
= 2 0
imp 135 136
all 137"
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
= 169 51
imp 1014 89
all 1015
imp 1016 89
imp 1017 416
all 1018
all 1019
* 361 5
s 1021
= 341 1022
imp 1023 89
all 1024
imp 1025 89
* 1 1022
+ 1027 0
= 17 1028
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
imp 1026 1033
imp 1034 89
imp 1035 89
imp 1020 1036
imp 1037 89
imp 1038 89
imp 356 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
= 420 1022
imp 1048 89
all 1049
imp 1050 89
+ 1027 112
= 17 1052
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1051 1057
imp 1058 89
imp 1059 89
imp 1020 1060
imp 1061 89
imp 1062 89
imp 356 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
all 1069
imp 1070 89
= 224 1022
imp 1072 89
all 1073
imp 1074 89
+ 1027 127
= 17 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
imp 1075 1081
imp 1082 89
imp 1083 89
imp 1020 1084
imp 1085 89
imp 1086 89
imp 356 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1071 104
imp 1095 1096
all 1097
hyp
spec 604 51 1099
spec 1098 1 1100
spec 1097 0 1101
mp 1071 1102 1099
= 362 0
imp 1104 89
all 1105
imp 1106 89
= 59 0
imp 1108 89
all 1109
imp 1110 89
imp 372 191
imp 1111 1112
all 1113
imp 1114 89
imp 1107 1115
imp 1116 89
imp 1117 89
imp 1118 1071
imp 444 1119
spec 1000 0 1099
spec 1120 0 1121
mp 1013 1122 1099
= 362 51
imp 1124 89
all 1125
imp 1126 89
spec 181 51 1099
= 2 51
imp 1129 89
all 1130
imp 1131 89
= 362 5
imp 1133 89
all 1134
imp 1135 89
imp 97 1136
imp 1107 1137
imp 108 1136
imp 366 1139
all 1140
spec 125 361 1099
spec 1141 0 1142
spec 1138 51 1143
mp 1107 1099 1099
intro 1145
intro 1146
mp 1116 1099 1147
intro 1148
dne 1149
mp 1107 1144 1150
spec 97 51 1099
mp 1132 1151 1152
mp 1127 1128 1153
intro 1154
mp 1118 1123 1155
mp 1047 1103 1156
intro 1157
gen 1158
intro 1159
= 0 349
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
imp 347 1165
imp 1166 89
= 0 285
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 283 1172
imp 1173 89
= 0 390
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 388 1179
imp 1180 89
imp 379 1181
= 0 404
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
imp 403 1187
imp 1188 89
imp 399 1189
imp 1190 89
imp 1182 1191
imp 1192 89
imp 1174 1193
imp 360 1194
all 1195
all 1196
imp 1167 89
imp 1197 1198
imp 1199 89
imp 1200 89
imp 1167 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
spec 1011 0 1099
* 51 0
s 1208
= 341 1209
imp 1210 89
all 1211
imp 1212 89
* 1 1209
+ 1214 0
= 0 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
imp 1213 1220
imp 1221 89
* 168 0
s 1223
= 7 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 5
= 0 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
* 382 0
s 1238
= 381 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 6
= 0 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 379 1252
= 7 1239
imp 1254 89
all 1255
imp 1256 89
+ 1244 5
= 0 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1257 1263
imp 1264 89
imp 399 1265
imp 1266 89
imp 1253 1267
imp 1268 89
imp 1237 1269
imp 360 1270
all 1271
all 1272
imp 1222 89
imp 1273 1274
imp 1275 89
imp 1276 89
imp 1222 1277
imp 1278 89
spec 1204 0 1099
+ 51 0
= 1281 1209
spec 1211 0 1099
= 1281 1
= 1 1209
= 1209 193
mul0 51
law 1287
refl 1209
law 1289
subst 1286 1208 0 1288 1290
subst 1285 1209 51 1291 1290
add0 51
law 1293
subst 1284 51 1209 1292 1294
mp 1282 1283 1295
intro 1296
mp 1213 1099 1297
* 0 1209
+ 1299 0
= 0 1300
spec 1217 0 1099
= 1 1300
= 1300 1
+ 0 0
add0 0
law 1306
+ 1 0
= 1300 1308
= 1299 1
* 0 51
spec 49 51 1099
= 1299 48
refl 1299
law 1314
subst 1313 1209 51 1291 1315
subst 1310 1311 0 1312 1316
refl 1300
law 1318
subst 1309 1299 0 1317 1319
subst 1304 1305 0 1307 1320
subst 1303 1300 0 1321 1319
mp 1301 1302 1322
intro 1323
mp 1219 1298 1324
intro 1325
mp 1222 1099 1326
= 169 17
imp 1328 89
all 1329
imp 1330 89
spec 181 5 1099
= 2 17
imp 1333 89
all 1334
imp 1335 89
= 420 0
imp 1337 89
all 1338
imp 1339 89
= 420 5
imp 1341 89
all 1342
imp 1343 89
imp 97 1344
imp 1340 1345
= 224 17
imp 1347 89
all 1348
imp 1349 89
= 224 5
imp 1351 89
all 1352
imp 1353 89
imp 108 1354
imp 1350 1355
all 1356
spec 125 6 1099
spec 1357 0 1358
spec 1346 5 1359
mp 360 1360 1099
spec 97 5 1099
mp 1336 1361 1362
mp 1331 1332 1363
intro 1364
dne 1365
intro 1366
intro 1367
gen 1368
gen 1369
mp 1273 1099 1370
mp 1222 1371 1326
intro 1372
mp 1276 1327 1373
intro 1374
mp 1279 1280 1375
intro 1376
mp 1206 1207 1377
intro 1378
mp 1013 1160 1379
intro 1380
s 512
= 169 1382
imp 1383 89
all 1384
imp 1385 89
imp 1386 416
all 1387
all 1388
s 226
* 1390 5
s 1391
= 224 1392
imp 1393 89
all 1394
imp 1395 89
* 1 1392
+ 1397 127
= 17 1398
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
imp 1396 1403
imp 1404 89
imp 1405 89
imp 1389 1406
imp 1407 89
imp 1408 89
imp 356 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
s 915
= 169 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 416
all 1423
all 1424
+ 226 1
s 476
* 1427 5
s 1428
= 1426 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 225
= 17 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
imp 1442 89
imp 1425 1443
imp 1444 89
imp 1445 89
imp 356 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
= 7 706
imp 1455 89
all 1456
imp 1457 89
* 1 706
+ 1459 5
= 475 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1458 1465
imp 1466 89
imp 1467 292
imp 1422 1468
all 1469
all 1470
imp 1471 89
imp 1442 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
s 1382
* 1480 5
s 1481
= 420 1482
imp 1483 89
all 1484
imp 1485 89
* 1 1482
+ 1487 112
= 17 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1486 1493
imp 1494 89
s 948
= 169 1496
imp 1497 89
all 1498
imp 1499 89
imp 828 292
imp 1500 1501
all 1502
all 1503
imp 1504 89
imp 1495 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 948 917
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
imp 914 1518
imp 1519 89
imp 1520 292
imp 908 1521
all 1522
all 1523
imp 1524 89
imp 904 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
all 1533
all 1534
spec 940 5 1099
spec 1535 1 1536
spec 938 246 1537
spec 1513 17 1538
imp 1500 416
all 1540
all 1541
+ 476 1
= 1543 1482
imp 1544 89
all 1545
imp 1546 89
+ 1487 475
= 17 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
imp 1547 1553
imp 1554 89
imp 1555 89
imp 1542 1556
imp 1557 89
imp 1558 89
imp 356 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
v n10
s 1568
= 169 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 416
all 1574
all 1575
+ 1382 1
s 1418
* 1578 5
s 1579
= 1577 1580
imp 1581 89
all 1582
imp 1583 89
* 1 1580
+ 1585 512
= 17 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1584 1591
imp 1592 89
imp 1593 89
imp 1576 1594
imp 1595 89
imp 1596 89
imp 356 1597
imp 1598 89
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
= 362 475
imp 1606 89
all 1607
imp 1608 89
= 59 512
imp 1610 89
all 1611
imp 1612 89
= 1 475
imp 372 1614
imp 1613 1615
all 1616
imp 1617 89
imp 1609 1618
imp 1619 89
+ 1390 1
= 1621 1429
imp 1622 89
all 1623
imp 1624 89
+ 1434 226
= 17 1626
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
imp 1625 1631
imp 1632 89
imp 1620 1633
imp 1620 89
imp 1635 1442
imp 1636 89
imp 1634 1637
imp 1638 89
= 112 349
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 347 1644
imp 1645 89
= 225 285
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
imp 283 1651
imp 1652 89
= 225 390
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 388 1658
imp 1659 89
imp 379 1660
= 225 404
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 403 1666
imp 1667 89
imp 399 1668
imp 1669 89
imp 1661 1670
imp 1671 89
imp 1653 1672
imp 1500 1673
all 1674
all 1675
= 112 1548
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1547 1681
imp 1682 89
imp 1683 89
imp 1676 1684
imp 1685 89
imp 1686 89
imp 1646 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
spec 1603 5 1099
spec 1690 1 1099
* 51 112
s 1695
= 341 1696
imp 1697 89
all 1698
imp 1699 89
* 1 1696
+ 1701 0
= 127 1702
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
imp 1700 1707
imp 1708 89
= 341 476
imp 1710 89
all 1711
imp 1712 89
= 341 1382
imp 1714 89
all 1715
imp 1716 89
* 51 127
s 1718
= 7 1719
imp 1720 89
all 1721
imp 1722 89
* 1 1719
+ 1724 5
= 225 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1723 1730
imp 1731 89
* 51 17
s 1733
= 7 1734
imp 1735 89
all 1736
imp 1737 89
* 1 1734
+ 1739 5
= 112 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1738 1745
imp 1746 89
imp 1732 1747
imp 1717 1748
spec 1470 0 1099
spec 1749 0 1750
spec 450 225 1099
mp 1713 1751 1752
mp 1709 1753 1099
mp 356 1099 1754
= 5 512
imp 1756 89
= 169 915
imp 1758 89
all 1759
imp 1760 89
* 382 225
s 1762
= 381 1763
imp 1764 89
all 1765
imp 1766 89
* 1 1763
+ 1768 6
= 475 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1767 1774
imp 1775 89
+ 382 1
= 1777 1418
imp 1778 89
all 1779
imp 1780 89
s 246
+ 1782 1
= 1783 1496
imp 1784 89
all 1785
imp 1786 89
* 1782 475
s 1788
= 7 1789
imp 1790 89
all 1791
imp 1792 89
* 1 1789
+ 1794 5
= 512 1795
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
imp 1793 1800
imp 1801 89
* 1782 127
s 1803
= 7 1804
imp 1805 89
all 1806
imp 1807 89
* 1 1804
+ 1809 5
= 225 1810
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
imp 1808 1815
imp 1816 89
imp 1802 1817
imp 1787 1818
imp 924 1467
imp 1573 1820
all 1821
spec 1822 6 1099
spec 1819 193 1823
= 1783 6
imp 1825 89
all 1826
imp 1827 89
imp 1344 1828
spec 175 6 1099
spec 1829 512 1830
mp 1761 1831 1099
mp 1781 1824 1832
imp 379 1776
= 7 1763
imp 1835 89
all 1836
imp 1837 89
+ 1768 5
= 475 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 399 1846
imp 1847 89
imp 1834 1848
= 420 948
imp 1850 89
all 1851
imp 1852 89
* 246 475
s 1854
= 7 1855
imp 1856 89
all 1857
imp 1858 89
* 1 1855
+ 1860 5
= 512 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1859 1866
imp 1867 89
= 381 1789
imp 1869 89
all 1870
imp 1871 89
+ 1794 6
= 512 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1872 1878
imp 1879 89
imp 561 1880
imp 563 1802
imp 1882 89
imp 1881 1883
imp 1884 89
imp 1868 1885
imp 1853 1886
= 169 1568
imp 1888 89
all 1889
imp 1890 89
* 382 512
s 1892
= 381 1893
imp 1894 89
all 1895
imp 1896 89
* 1 1893
+ 1898 6
= 915 1899
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
imp 1897 1904
imp 1905 89
imp 379 1906
= 7 1893
imp 1908 89
all 1909
imp 1910 89
+ 1898 5
= 915 1912
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
imp 1911 1917
imp 1918 89
imp 399 1919
imp 1920 89
imp 1907 1921
imp 1922 89
imp 924 1923
imp 1891 1924
all 1925
spec 1926 5 1099
spec 1887 1 1927
mp 1761 1928 1099
all 1822
v n11
s 1931
= 169 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 958
all 1937
all 1938
= 420 1496
imp 1940 89
all 1941
imp 1942 89
imp 333 1868
imp 1943 1944
imp 1939 1945
v n12
s 1947
= 169 1948
imp 1949 89
all 1950
imp 1951 89
* 168 948
s 1953
= 7 1954
imp 1955 89
all 1956
imp 1957 89
* 1 1954
+ 1959 5
= 1568 1960
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
imp 1958 1965
imp 1966 89
imp 1967 924
imp 1952 1968
all 1969
all 1970
imp 1467 924
imp 1573 1972
imp 1971 1973
all 1974
* 168 1568
s 1976
= 7 1977
imp 1978 89
all 1979
imp 1980 89
* 1 1977
+ 1982 5
= 1931 1983
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
imp 1981 1988
imp 1989 89
imp 1990 957
imp 813 1991
all 1992
all 1993
imp 828 957
imp 965 1995
imp 1994 1996
all 1997
all 1998
* 168 1931
s 2000
= 7 2001
imp 2002 89
all 2003
imp 2004 89
* 1 2001
+ 2006 5
= 1947 2007
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 2005 2012
imp 2013 89
= 1568 821
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 819 2019
imp 2020 89
imp 2014 2021
imp 813 2022
all 2023
all 2024
= 915 869
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
imp 867 2030
imp 2031 89
imp 2032 1967
imp 965 2033
imp 2025 2034
all 2035
all 2036
all 2037
* 168 1947
s 2039
= 7 2040
imp 2041 89
all 2042
imp 2043 89
v n13
* 1 2040
+ 2046 5
= 2045 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2044 2052
imp 2053 89
imp 2054 828
imp 813 2055
all 2056
all 2057
imp 972 1990
imp 965 2059
imp 2058 2060
all 2061
all 2062
all 2063
all 2064
v n14
= 2066 950
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
imp 947 2071
imp 2072 89
imp 2073 828
imp 813 2074
all 2075
all 2076
= 1947 821
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 819 2082
imp 2083 89
imp 972 2084
imp 965 2085
imp 2077 2086
all 2087
all 2088
all 2089
all 2090
all 2091
spec 981 225 1099
spec 2092 127 2093
spec 2065 112 2094
spec 2038 17 2095
spec 1999 1382 2096
spec 1975 5 2097
spec 1946 1 2098
mp 1930 2099 1099
mp 1422 2100 1099
mp 292 2101 1099
mp 1467 1929 2102
mp 1834 1099 1099
intro 2104
intro 2105
mp 1849 2103 2106
intro 2107
dne 2108
mp 379 2109 1099
mp 1776 1833 2110
intro 2111
mp 398 1099 2112
spec 1819 1 1823
mp 1781 2114 1832
mp 1847 1099 1099
intro 2116
intro 2117
mp 1849 2103 2118
intro 2119
dne 2120
mp 399 2121 1099
mp 1846 2115 2122
intro 2123
mp 412 2113 2124
intro 2125
intro 2126
= 25 915
imp 2128 89
all 2129
imp 2130 89
= 17 1
imp 2132 89
imp 2133 1344
imp 121 2134
spec 210 5 1099
spec 2135 512 2136
= 420 6
imp 2138 89
all 2139
imp 2140 89
imp 2141 121
spec 636 5 1099
spec 2142 512 2143
mp 1422 2144 1099
mp 2131 2137 2145
mp 1757 2146 1099
mp 1761 2127 2147
mp 415 1099 2148
intro 2149
= 1 5
imp 372 2151
imp 652 2152
all 2153
imp 2154 89
imp 1136 2155
imp 2156 89
* 380 127
s 2158
= 1777 2159
imp 2160 89
all 2161
imp 2162 89
* 1 2159
+ 2164 168
= 225 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2163 2170
imp 2171 89
imp 2157 2172
imp 2157 89
= 169 2159
imp 2175 89
all 2176
imp 2177 89
+ 2164 17
= 225 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2178 2184
imp 2185 89
imp 2174 2186
imp 2187 89
imp 2173 2188
imp 2189 89
refl 5
law 2191
subst 373 5 512 1099 2192
= 362 948
imp 2194 89
all 2195
imp 2196 89
= 59 1568
imp 2198 89
all 2199
imp 2200 89
= 1 948
imp 372 2202
imp 2201 2203
all 2204
imp 2205 89
imp 2197 2206
imp 2207 89
s 1496
* 2209 127
s 2210
= 381 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 6
= 225 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2208 2224
imp 2208 89
= 7 2211
imp 2227 89
all 2228
imp 2229 89
+ 2216 5
= 225 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2226 2238
imp 2239 89
imp 2225 2240
imp 2241 89
* 1418 112
s 2243
= 7 2244
imp 2245 89
all 2246
imp 2247 89
* 1 2244
+ 2249 5
= 127 2250
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
imp 2248 2255
imp 2256 89
= 1577 2244
imp 2258 89
all 2259
imp 2260 89
+ 2249 512
= 127 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
+ 1418 1
* 1496 127
s 2271
= 2270 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 915
= 225 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
= 7 2272
imp 2286 89
all 2287
imp 2288 89
+ 2277 5
= 225 2290
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
imp 2289 2295
imp 2296 89
= 512 1
imp 2297 2298
imp 2285 2299
* 1569 225
s 2301
= 169 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 17
= 475 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
= 7 2302
imp 2316 89
all 2317
imp 2318 89
+ 2307 5
= 475 2320
imp 2321 89
all 2322
imp 2323 89
imp 2324 89
imp 2319 2325
imp 2326 89
imp 2327 104
imp 2315 2328
all 2329
= 169 1855
imp 2331 89
all 2332
imp 2333 89
+ 1860 17
= 512 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2334 2340
imp 2341 89
imp 1868 104
imp 2342 2343
all 2344
all 2345
= 915 314
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 312 2351
imp 2352 89
= 915 326
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 325 2358
imp 2359 89
imp 2360 104
imp 2353 2361
all 2362
all 2363
all 2364
spec 339 112 1099
spec 2365 17 2366
spec 2346 512 2367
spec 2330 475 2368
spec 2300 1 2369
* 1418 225
s 2371
= 1577 2372
imp 2373 89
all 2374
imp 2375 89
* 1 2372
+ 2377 512
= 475 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2376 2383
imp 2384 89
= 2270 1418
imp 2386 89
all 2387
imp 2388 89
+ 1496 1
= 2390 1496
imp 2391 89
all 2392
imp 2393 89
* 1496 475
s 2395
= 7 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 5
= 512 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
imp 2409 2297
imp 2394 2410
spec 1822 512 1099
spec 2411 475 2412
spec 92 1382 1099
mp 2389 2413 2414
mp 2385 2415 1099
mp 2269 2370 2416
= 169 746
imp 2418 89
all 2419
imp 2420 89
* 1 746
+ 2422 17
= 225 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2421 2428
imp 2429 89
subst 2430 5 512 1099 1099
mp 2257 2417 2431
subst 2242 475 1 2432 1099
subst 2190 512 5 2193 2433
mp 415 1099 2434
intro 2435
mp 1757 2150 2436
intro 2437
dne 2438
intro 2439
intro 2440
gen 2441
gen 2442
mp 1425 1099 2443
mp 1442 2444 1099
intro 2445
mp 1445 1755 2446
intro 2447
mp 1448 1694 2448
intro 2449
mp 1692 1693 2450
intro 2451
intro 2452
mp 1620 1099 1099
intro 2454
dne 2455
intro 2456
mp 1634 1099 2457
intro 1099
mp 1636 2458 2459
intro 2460
mp 1639 2453 2461
intro 2462
mp 1471 1099 1099
intro 2464
intro 2465
mp 1473 1099 2466
intro 2467
dne 2468
mp 1471 2463 2469
intro 2470
mp 1442 1099 1099
intro 2472
intro 2473
mp 1473 1099 2474
intro 2475
dne 2476
mp 1442 2471 2477
intro 2478
mp 1474 2479 1099
mp 1605 1099 2480
intro 2481
gen 2482
mp 1476 1099 2483
intro 2484
dne 2485
mp 1567 1099 2486
intro 2487
gen 2488
mp 1479 1539 2489
intro 2490
dne 2491
intro 2492
mp 904 1099 1099
intro 2494
intro 2495
mp 987 1099 2496
intro 2497
dne 2498
mp 904 2493 2499
intro 2500
mp 985 1099 1099
intro 2502
intro 2503
mp 987 1099 2504
intro 2505
dne 2506
mp 985 2501 2507
intro 2508
mp 988 1099 1099
intro 2510
intro 2511
mp 990 1099 2512
intro 2513
dne 2514
mp 988 2509 2515
intro 2516
mp 356 1099 1099
intro 2518
intro 2519
mp 990 1099 2520
intro 2521
dne 2522
mp 356 2517 2523
intro 2524
mp 991 2525 1099
mp 1454 1099 2526
intro 2527
gen 2528
mp 993 1099 2529
intro 2530
dne 2531
mp 1417 1099 2532
intro 2533
gen 2534
mp 996 1099 2535
intro 2536
dne 2537
intro 2538
intro 2539
gen 2540
gen 2541
mp 1001 1381 2542
intro 2543
* 246 512
s 2545
= 7 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 5
= 915 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
imp 2559 89
all 2560
imp 957 89
all 2562
imp 2563 89
= 1568 285
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 283 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
all 2574
spec 473 475 1099
spec 2575 225 2576
spec 2564 5 2577
= 169 2546
imp 2579 89
all 2580
imp 2581 89
+ 2551 17
= 915 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
* 223 915
s 2591
= 7 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 5
= 948 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
= 169 709
imp 2606 89
all 2607
imp 2608 89
* 1 709
+ 2610 17
= 475 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
= 7 709
imp 2619 89
all 2620
imp 2621 89
+ 2610 5
= 475 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2622 2628
imp 2629 89
* 223 475
s 2631
= 169 2632
imp 2633 89
all 2634
imp 2635 89
* 1 2632
+ 2637 17
= 512 2638
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
imp 2636 2643
imp 2644 89
= 7 2632
imp 2646 89
all 2647
imp 2648 89
+ 2637 5
= 512 2650
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
imp 2649 2655
imp 2656 89
imp 2657 104
imp 2645 2658
* 226 512
s 2660
= 169 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 17
= 915 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
= 7 2661
imp 2675 89
all 2676
imp 2677 89
+ 2666 5
= 915 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2678 2684
imp 2685 89
imp 2686 104
imp 2674 2687
all 2688
* 246 915
s 2690
= 169 2691
imp 2692 89
all 2693
imp 2694 89
* 1 2691
+ 2696 17
= 948 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2695 2702
imp 2703 89
= 7 2691
imp 2705 89
all 2706
imp 2707 89
+ 2696 5
= 948 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 2716 104
imp 2704 2717
all 2718
all 2719
= 1568 314
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
imp 312 2725
imp 2726 89
= 1568 326
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 325 2732
imp 2733 89
imp 2734 104
imp 2727 2735
all 2736
all 2737
all 2738
spec 339 225 1099
spec 2739 127 2740
spec 2720 17 2741
spec 2689 1 2742
spec 2659 5 2743
= 420 127
imp 2745 89
all 2746
imp 2747 89
= 224 225
imp 2749 89
all 2750
imp 2751 89
imp 2605 2657
imp 2752 2753
imp 908 1968
all 2755
spec 2756 17 1099
spec 2754 1 2757
mp 2748 2758 1099
mp 2559 2759 1099
mp 2630 2744 2760
mp 2618 2761 1099
subst 2605 1 5 2762 1099
mp 2590 1099 2763
intro 2764
gen 2765
mp 2561 2578 2766
intro 2767
dne 2768
intro 2769
intro 2770
intro 2771
gen 2772
gen 2773
gen 2774
gen 2775
gen 2776
gen 2777
gen 2778
mp 982 2544 2779
intro 2780
imp 693 652
imp 613 2782
all 2783
+ 225 17
+ 2785 1
= 2786 5
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
imp 2793 89
imp 613 2794
imp 2795 89
imp 2796 89
all 2797
+ 475 112
+ 2799 1
= 2800 5
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 655 2805
imp 2806 89
imp 2807 89
imp 613 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
spec 665 113 1099
spec 2813 5 2814
imp 957 292
imp 516 2816
all 2817
all 2818
imp 2819 89
imp 588 2820
imp 2821 89
imp 2822 89
all 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 924 876
imp 908 2829
all 2830
all 2831
imp 2832 89
all 2833
+ 225 1
= 2835 5
imp 2836 89
all 2837
imp 2838 89
= 8 225
imp 2840 89
all 2841
imp 2842 89
imp 2843 652
imp 613 2844
all 2845
+ 475 1
= 2847 5
imp 2848 89
all 2849
imp 2850 89
imp 957 876
imp 516 2852
all 2853
all 2854
imp 2855 89
all 2856
imp 2857 89
imp 2851 2858
imp 2846 2859
imp 613 2860
+ 512 1
= 2862 5
imp 2863 89
all 2864
imp 2865 89
imp 1967 876
imp 813 2867
all 2868
all 2869
imp 2870 89
all 2871
imp 2872 89
imp 2866 2873
imp 655 2874
imp 613 2875
all 2876
+ 915 1
= 2878 5
imp 2879 89
all 2880
imp 2881 89
= 1931 821
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 819 2887
imp 2888 89
imp 2889 876
imp 813 2890
all 2891
all 2892
imp 2893 89
all 2894
imp 2895 89
imp 2882 2896
imp 655 2897
imp 613 2898
all 2899
all 2900
spec 889 127 1099
spec 2901 112 2902
spec 2877 17 2903
spec 2861 1 2904
mp 613 2905 1099
mp 2784 2906 1099
= 2835 2785
imp 2908 89
all 2909
imp 2910 89
= 2847 2799
imp 2912 89
all 2913
imp 2914 89
imp 2804 2851
imp 2915 2916
= 2862 17
imp 2918 89
all 2919
imp 2920 89
imp 108 2866
imp 2921 2922
all 2923
+ 127 5
spec 125 127 1099
spec 2924 2925 2926
spec 2917 1 2927
= 2925 2925
spec 2909 5 1099
refl 2925
law 2931
mp 2929 2930 2932
intro 2933
mp 2911 2928 2934
mp 2790 2935 1099
mp 2839 2907 2936
* 476 5
s 2938
= 1426 2939
imp 2940 89
all 2941
imp 2942 89
* 1 2939
+ 2944 225
= 17 2945
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
imp 2943 2950
imp 2951 89
imp 1967 292
imp 1761 2953
all 2954
all 2955
imp 2956 89
imp 2952 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
* 226 112
s 2966
= 224 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 127
= 5 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
= 127 1460
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
imp 1458 2985
imp 2986 89
= 112 1460
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
imp 1458 2992
imp 2993 89
imp 2987 2994
imp 516 2995
all 2996
all 2997
imp 2998 89
imp 2980 2999
imp 3000 89
imp 3001 89
all 3002
imp 2843 370
imp 613 3004
all 3005
= 8 475
imp 3007 89
all 3008
imp 3009 89
imp 3010 554
imp 613 3011
all 3012
* 476 127
s 3014
= 169 3015
imp 3016 89
all 3017
imp 3018 89
* 1 3015
+ 3020 17
= 5 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3019 3026
imp 3027 89
= 225 821
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 819 3033
imp 3034 89
imp 3035 835
imp 1761 3036
all 3037
all 3038
imp 3039 89
imp 3028 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 648 3045
imp 3013 3046
imp 799 3047
imp 648 697
imp 613 3049
all 3050
= 5 2611
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 2609 3056
imp 3057 89
= 475 917
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 914 3063
imp 3064 89
= 112 917
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 914 3070
imp 3071 89
imp 3065 3072
imp 813 3073
all 3074
all 3075
imp 3076 89
imp 3058 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 693 3082
imp 3051 3083
imp 689 3084
all 3085
spec 851 1 1099
spec 850 5 3087
spec 3086 112 3088
spec 3048 17 3089
mp 609 3090 1099
mp 3006 3091 1099
= 2800 17
imp 3093 89
all 3094
imp 3095 89
= 113 2799
imp 3097 89
all 3098
imp 3099 89
+ 512 127
= 128 3101
imp 3102 89
all 3103
imp 3104 89
+ 3101 1
= 3106 5
imp 3107 89
all 3108
imp 3109 89
imp 3110 861
imp 3105 3111
= 2835 17
imp 3113 89
all 3114
imp 3115 89
imp 108 2839
imp 3116 3117
all 3118
spec 125 17 1099
spec 3119 2785 3120
spec 3112 5 3121
+ 17 225
= 3123 2785
spec 3098 225 1099
+ 1 112
= 113 3126
spec 15 17 1099
spec 3127 225 3128
mp 3124 3125 3129
intro 3130
mp 3100 3122 3131
mp 3096 3132 1099
mp 117 3092 3133
* 1382 5
s 3135
= 1543 3136
imp 3137 89
all 3138
imp 3139 89
* 1 3136
+ 3141 475
= 17 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3140 3147
imp 3148 89
= 169 948
imp 3150 89
all 3151
imp 3152 89
imp 1990 292
imp 3153 3154
all 3155
all 3156
imp 3157 89
imp 3149 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
spec 3164 1 1099
imp 957 2994
imp 516 3168
all 3169
all 3170
imp 3171 89
imp 2980 3172
imp 3173 89
spec 2960 17 1099
mp 2980 1099 1099
= 420 915
imp 3177 89
all 3178
imp 3179 89
= 225 1861
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 1859 3185
imp 3186 89
= 127 1861
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 1859 3192
imp 3193 89
imp 3187 3194
imp 3180 3195
= 225 917
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 914 3201
imp 3202 89
imp 3065 3203
imp 3153 3204
all 3205
spec 3206 5 1099
spec 3196 1 3207
mp 516 3208 1099
* 246 948
s 3210
= 7 3211
imp 3212 89
all 3213
imp 3214 89
* 1 3211
+ 3216 5
= 1568 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3215 3222
imp 3223 89
imp 3224 3187
imp 3180 3225
imp 1990 3065
imp 3153 3227
all 3228
spec 3229 5 1099
spec 3226 1 3230
mp 516 3231 1099
mp 957 3232 1099
mp 2987 3209 3233
intro 3234
intro 3235
gen 3236
gen 3237
mp 3171 3176 3238
intro 3239
mp 3174 3175 3240
intro 3241
mp 2962 3167 3242
intro 3243
intro 3244
mp 2998 1099 1099
intro 3246
intro 3247
mp 3000 1099 3248
intro 3249
dne 3250
mp 2998 3245 3251
intro 3252
intro 3176
intro 3254
mp 3000 1099 3255
intro 3256
dne 3257
mp 2980 3253 3258
intro 3259
mp 3001 3260 1099
mp 3166 1099 3261
intro 3262
gen 3263
mp 3003 3134 3264
intro 3265
dne 3266
mp 2965 1099 3267
intro 3268
gen 3269
mp 2834 2937 3270
intro 3271
dne 3272
intro 3273
mp 2790 1099 1099
intro 3275
intro 3276
mp 2792 1099 3277
intro 3278
dne 3279
mp 2790 3274 3280
intro 3281
mp 2784 1099 1099
intro 3283
intro 3284
mp 2792 1099 3285
intro 3286
dne 3287
mp 2784 3282 3288
intro 3289
mp 2793 1099 1099
intro 3291
intro 3292
mp 2795 1099 3293
intro 3294
dne 3295
mp 2793 3290 3296
intro 3297
mp 613 1099 1099
intro 3299
intro 3300
mp 2795 1099 3301
intro 3302
dne 3303
mp 613 3298 3304
intro 3305
mp 2796 3306 1099
mp 2828 1099 3307
intro 3308
gen 3309
mp 2798 2815 3310
intro 3311
dne 3312
gen 3313
gen 3314
gen 3315
gen 3316
mp 941 2781 3317
intro 3318
= 169 127
imp 3320 89
all 3321
imp 3322 89
imp 924 2994
imp 3323 3324
all 3325
all 3326
imp 3327 89
all 3328
imp 3329 89
imp 648 3330
all 3331
= 25 17
imp 3333 89
all 3334
imp 3335 89
spec 3331 5 1099
spec 92 5 1099
mp 3336 3337 3338
intro 3339
= 169 223
imp 3341 89
all 3342
imp 3343 89
imp 3344 3324
all 3345
all 3346
imp 3347 89
all 3348
imp 3349 89
imp 744 3350
imp 3331 3351
all 3352
imp 360 877
all 3354
all 3355
imp 3356 89
all 3357
imp 3358 89
imp 1336 3359
ind 3331
imp 1467 1174
imp 360 3362
all 3363
all 3364
spec 3357 0 1099
mp 3365 3366 1370
intro 3367
intro 3368
mp 3360 3361 3369
mp 648 1099 1099
= 169 226
imp 3372 89
all 3373
imp 3374 89
imp 957 835
imp 3375 3376
all 3377
all 3378
imp 3379 89
all 3380
imp 3381 89
imp 1868 89
all 3383
imp 924 89
all 3385
imp 3386 89
= 948 285
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
imp 283 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
all 3397
spec 473 225 1099
spec 3398 127 3399
spec 3387 5 3400
imp 1967 3072
imp 480 3402
all 3403
all 3404
imp 3405 89
all 3406
imp 3407 89
* 223 225
s 3409
= 169 3410
imp 3411 89
all 3412
imp 3413 89
* 1 3410
+ 3415 17
= 5 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3414 3421
imp 3422 89
imp 3203 3072
imp 908 3424
all 3425
all 3426
imp 3427 89
imp 3423 3428
imp 3429 89
imp 3430 89
all 3431
= 341 225
imp 3433 89
all 3434
imp 3435 89
= 59 475
imp 3437 89
all 3438
imp 3439 89
imp 2843 3440
imp 613 3441
all 3442
* 226 475
s 3444
= 169 3445
imp 3446 89
all 3447
imp 3448 89
* 1 3445
+ 3450 17
= 5 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
imp 3449 3456
imp 3457 89
= 475 950
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 947 3463
imp 3464 89
= 112 950
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 947 3470
imp 3471 89
imp 3465 3472
imp 516 3473
all 3474
all 3475
imp 3476 89
imp 3458 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 2843 3482
imp 3443 3483
imp 3436 3484
= 341 475
imp 3486 89
all 3487
imp 3488 89
imp 648 1613
imp 613 3490
all 3491
= 5 2583
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 2582 3497
imp 3498 89
= 512 1960
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
imp 1958 3504
imp 3505 89
= 112 1960
imp 3507 89
all 3508
imp 3509 89
imp 3510 89
imp 1958 3511
imp 3512 89
imp 3506 3513
imp 813 3514
all 3515
all 3516
imp 3517 89
imp 3499 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3010 3523
imp 3492 3524
imp 3489 3525
all 3526
= 915 821
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 819 3532
imp 3533 89
imp 3534 835
imp 813 3535
all 3536
all 3537
imp 3538 89
imp 809 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 648 3544
imp 802 3545
imp 799 3546
all 3547
all 3548
spec 851 5 1099
spec 3549 112 3550
spec 3527 17 3551
spec 3485 1 3552
mp 689 3553 1099
= 8 512
imp 3555 89
all 3556
imp 3557 89
imp 3558 3440
imp 613 3559
spec 3560 1 1099
mp 613 3561 1099
= 128 475
imp 3563 89
all 3564
imp 3565 89
= 25 225
imp 3567 89
all 3568
imp 3569 89
imp 2839 108
imp 3570 3571
spec 125 1 1099
spec 124 112 3573
spec 3572 225 3574
mp 693 3575 1099
mp 3566 3576 1099
mp 3010 3562 3577
intro 3578
intro 3579
gen 3580
mp 700 3554 3581
= 2862 127
imp 3583 89
all 3584
imp 3585 89
imp 2882 108
imp 2131 3587
spec 124 475 3573
spec 3588 112 3589
* 223 512
s 3591
= 7 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 5
= 915 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
= 8 915
imp 3606 89
all 3607
imp 3608 89
imp 3605 3609
= 8 948
imp 3611 89
all 3612
imp 3613 89
imp 957 3614
all 3615
= 8 1568
imp 3617 89
all 3618
imp 3619 89
imp 2571 3620
all 3621
all 3622
spec 856 475 1099
spec 3623 225 3624
spec 3616 17 3625
spec 3610 1 3626
mp 1868 3627 1099
mp 3558 3590 3628
mp 3586 3629 1099
mp 693 3582 3630
imp 1990 3472
imp 1386 3632
all 3633
all 3634
imp 3635 89
all 3636
imp 3637 89
spec 3636 1 1099
= 5 225
imp 3640 89
= 420 512
imp 3642 89
all 3643
imp 3644 89
= 475 2709
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 2708 3650
imp 3651 89
= 127 2709
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 2708 3657
imp 3658 89
imp 3652 3659
imp 3645 3660
= 225 1960
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 1958 3666
imp 3667 89
imp 3506 3668
imp 1761 3669
all 3670
spec 3671 5 1099
spec 3661 1 3672
mp 908 3673 1099
* 246 1568
s 3675
= 7 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 5
= 1931 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
imp 3689 3652
imp 3645 3690
imp 2014 3506
imp 1761 3692
all 3693
spec 3694 5 1099
spec 3691 1 3695
mp 908 3696 1099
mp 1967 3697 1099
mp 3203 3674 3698
intro 3699
= 25 475
imp 3701 89
all 3702
imp 3703 89
spec 2135 225 2136
spec 2142 225 2143
mp 480 3706 1099
mp 3704 3705 3707
mp 3641 3708 1099
mp 908 3700 3709
mp 3072 1099 3710
intro 3711
* 6 915
s 3713
= 169 3714
imp 3715 89
all 3716
imp 3717 89
* 1 3714
+ 3719 17
= 127 3720
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
imp 3718 3725
imp 3726 89
subst 373 5 225 1099 2192
* 476 948
s 3729
= 7 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 5
= 1568 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
* 1382 915
s 3744
= 7 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 5
= 127 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
= 224 3730
imp 3759 89
all 3760
imp 3761 89
+ 3735 127
= 1568 3763
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
imp 3762 3768
imp 3769 89
* 1382 1568
s 3771
= 1426 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 225
= 1931 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
= 7 3772
imp 3786 89
all 3787
imp 3788 89
+ 3777 5
= 1931 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3789 3795
imp 3796 89
= 127 1
imp 3797 3798
imp 3785 3799
* 1418 1931
s 3801
= 169 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 17
= 1947 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
= 7 3802
imp 3816 89
all 3817
imp 3818 89
+ 3807 5
= 1947 3820
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
imp 3819 3825
imp 3826 89
imp 3827 104
imp 3815 3828
all 3829
* 246 1947
s 3831
= 169 3832
imp 3833 89
all 3834
imp 3835 89
* 1 3832
+ 3837 17
= 2045 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 89
imp 3836 3843
imp 3844 89
= 7 3832
imp 3846 89
all 3847
imp 3848 89
+ 3837 5
= 2045 3850
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
imp 3849 3855
imp 3856 89
imp 3857 104
imp 3845 3858
all 3859
all 3860
= 2066 314
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 312 3866
imp 3867 89
= 2066 326
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
imp 325 3873
imp 3874 89
imp 3875 104
imp 3868 3876
all 3877
all 3878
all 3879
spec 339 948 1099
spec 3880 915 3881
spec 3861 225 3882
spec 3830 112 3883
spec 3800 1 3884
mp 3770 3885 1099
mp 3743 3886 1099
subst 3758 112 1 3887 1099
intro 3888
* 6 1568
s 3890
= 169 3891
imp 3892 89
all 3893
imp 3894 89
* 1 3891
+ 3896 17
= 1931 3897
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3895 3902
imp 3903 89
refl 225
law 3905
subst 1614 225 5 3728 3906
subst 3904 5 225 3907 1099
mp 3743 3889 3908
subst 3727 225 5 3728 3909
mp 3072 1099 3910
intro 3911
mp 3641 3712 3912
intro 3913
dne 3914
intro 3915
intro 3916
gen 3917
gen 3918
mp 3405 3639 3919
intro 3920
intro 3921
mp 3427 1099 1099
intro 3923
intro 3924
mp 3429 1099 3925
intro 3926
dne 3927
mp 3427 3922 3928
intro 3929
mp 3423 1099 1099
intro 3931
intro 3932
mp 3429 1099 3933
intro 3934
dne 3935
mp 3423 3930 3936
intro 3937
mp 3430 3938 1099
mp 3638 1099 3939
intro 3940
gen 3941
mp 3432 3631 3942
intro 3943
dne 3944
mp 3408 1099 3945
intro 3946
gen 3947
mp 3384 3401 3948
intro 3949
dne 3950
mp 3382 1099 3951
intro 3952
gen 3953
mp 3329 3371 3954
intro 3955
dne 3956
intro 3957
= 25 168
imp 3959 89
all 3960
imp 3961 89
imp 186 108
imp 3962 3963
spec 124 193 3573
spec 3964 17 3965
spec 102 1 1099
mp 102 3966 3967
mp 744 3968 1099
mp 648 3958 3969
intro 3970
intro 3971
gen 3972
mp 3353 3370 3973
mp 3332 3340 3974
intro 3975
intro 3976
intro 3977
gen 3978
gen 3979
gen 3980
gen 3981
mp 890 3319 3982
intro 3983
mp 289 1099 1099
intro 3985
intro 3986
mp 291 1099 3987
intro 3988
dne 3989
+ 5 284
= 3991 127
spec 3568 284 1099
* 5 308
+ 17 3994
= 3995 1
= 1 225
refl 127
law 3998
subst 3997 127 285 1099 3999
= 25 42
spec 15 5 1099
spec 4001 284 4002
subst 3996 285 127 4000 4003
mp 3992 3993 4004
intro 4005
mp 3570 1099 4006
intro 4007
gen 4008
mp 288 3990 4009
intro 4010
dne 4011
intro 4012
gen 4013
gen 4014
gen 4015
gen 4016
mp 857 3984 4017
intro 4018
= 7 127
imp 4020 89
all 4021
imp 4022 89
* 6 225
s 4024
* 4025 1
* 3410 17
s 4027
= 4026 4028
imp 4029 89
all 4030
imp 4031 89
imp 4023 4032
all 4033
imp 4034 89
all 4035
imp 204 697
imp 613 4037
all 4038
* 6 475
s 4040
* 4041 1
* 1855 17
s 4043
= 4042 4044
imp 4045 89
all 4046
imp 4047 89
imp 744 4048
all 4049
imp 4050 89
all 4051
imp 4052 89
imp 4039 4053
imp 689 4054
spec 761 17 1099
spec 4055 5 4056
mp 799 4057 1099
mp 802 4058 1099
= 420 3410
imp 4060 89
all 4061
imp 4062 89
+ 3415 112
= 5 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4063 4069
imp 4070 89
imp 924 3072
imp 908 4072
all 4073
all 4074
imp 4075 89
imp 4071 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
* 308 5
s 4082
* 307 225
+ 4084 17
* 4083 4085
+ 225 4086
= 4087 314
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 312 4092
imp 4093 89
* 3445 112
s 4095
* 3444 512
+ 4097 127
* 4096 4098
+ 512 4099
= 4100 821
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
imp 819 4105
imp 4106 89
imp 828 4107
imp 813 4108
all 4109
all 4110
imp 4111 89
imp 4094 4112
imp 4113 89
s 293
* 278 127
+ 4116 5
* 4115 4117
+ 127 4118
spec 4079 4119 1099
= 25 307
imp 4121 89
all 4122
imp 4123 89
imp 121 2141
spec 175 5 1099
spec 4125 278 4126
= 128 307
imp 4128 89
all 4129
imp 4130 89
= 25 127
imp 4132 89
all 4133
imp 4134 89
= 113 225
imp 4136 89
all 4137
imp 4138 89
imp 2839 121
imp 4139 4140
= 128 17
imp 4142 89
all 4143
imp 4144 89
imp 108 861
imp 4145 4146
all 4147
spec 125 5 1099
spec 4148 112 4149
spec 4141 278 4150
mp 4135 4151 1099
+ 1718 1
= 4153 307
imp 4154 89
all 4155
imp 4156 89
= 128 1718
imp 4158 89
all 4159
imp 4160 89
* 51 225
= 2835 4162
imp 4163 89
all 4164
imp 4165 89
+ 4162 1
= 4167 5
imp 4168 89
all 4169
imp 4170 89
imp 4171 2839
imp 4166 4172
= 2847 17
imp 4174 89
all 4175
imp 4176 89
imp 108 2851
imp 4177 4178
all 4179
spec 125 112 1099
spec 4180 1695 4181
spec 4173 278 4182
= 112 1695
imp 3798 2839
spec 110 112 1099
spec 4185 1695 4186
= 1 1718
spec 56 112 1099
refl 1695
law 4190
subst 4188 1695 112 4189 4191
mp 4184 4187 4192
mp 4161 4183 4193
= 128 127
imp 4195 89
all 4196
imp 4197 89
= 341 246
imp 4199 89
all 4200
imp 4201 89
= 341 223
imp 4203 89
all 4204
imp 4205 89
= 4167 231
imp 4207 89
all 4208
imp 4209 89
imp 2839 4210
imp 4206 4211
= 341 226
imp 4213 89
all 4214
imp 4215 89
+ 1733 1
= 4217 520
imp 4218 89
all 4219
imp 4220 89
imp 108 4221
imp 4216 4222
all 4223
= 4217 148
imp 4225 89
all 4226
imp 4227 89
imp 108 4228
imp 799 4229
all 4230
all 4231
spec 157 51 1099
spec 4232 168 4233
spec 4224 112 4234
spec 4212 112 4235
spec 450 17 1099
mp 4202 4236 4237
spec 92 112 1099
mp 4198 4238 4239
mp 4157 4194 4240
mp 4131 4152 4241
mp 4124 4127 4242
mp 312 1099 4243
* 1 4117
+ 4245 127
* 4246 279
+ 4247 5
= 4119 4248
spec 4089 4246 1099
s 776
* 4251 4085
+ 225 4252
* 1 4085
+ 4254 225
* 4255 308
+ 4256 17
= 4253 4257
* 3410 1
s 4259
* 3409 475
+ 4261 5
* 4260 4262
+ 475 4263
* 1 4262
+ 4265 475
* 4266 3410
+ 4267 5
= 4264 4268
all 4269
* 3445 1
s 4271
* 3444 17
+ 4273 5
* 4272 4274
+ 17 4275
* 1 4274
+ 4277 17
* 4278 3445
+ 4279 5
= 4276 4280
all 4281
all 4282
spec 774 278 1099
spec 4283 127 4284
spec 4270 5 4285
spec 4258 1 4286
mp 4249 4250 4287
intro 4288
mp 4091 4244 4289
intro 4290
mp 4094 1099 4291
* 815 1
= 4293 4099
imp 4294 89
all 4295
imp 4296 89
* 2546 1
= 4298 5
imp 4299 89
all 4300
imp 4301 89
+ 915 5
= 4303 2583
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
imp 2582 4308
imp 4309 89
imp 4302 4310
imp 2590 4311
+ 4261 112
* 4028 4313
= 169 2592
imp 4315 89
all 4316
imp 4317 89
+ 2597 17
= 948 4319
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
imp 4318 4324
imp 4325 89
* 2592 1
= 4327 5
imp 4328 89
all 4329
imp 4330 89
+ 948 5
= 4332 4319
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4318 4337
imp 4338 89
imp 4331 4339
imp 4326 4340
all 4341
= 169 3211
imp 4343 89
all 4344
imp 4345 89
+ 3216 17
= 1568 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
* 3211 1
= 4355 5
imp 4356 89
all 4357
imp 4358 89
+ 1568 5
= 4360 4347
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4346 4365
imp 4366 89
imp 4359 4367
imp 4354 4368
all 4369
all 4370
= 1931 314
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 312 4376
imp 4377 89
+ 1931 5
= 4379 314
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 312 4384
imp 4385 89
imp 780 4386
imp 4378 4387
all 4388
all 4389
all 4390
spec 794 475 1099
spec 4391 225 4392
spec 4371 5 4393
spec 4342 1 4394
spec 4312 4314 4395
mp 828 4396 1099
= 4293 4096
imp 4398 89
all 4399
imp 4400 89
* 476 512
s 4402
* 4403 127
s 4404
= 4298 4405
imp 4406 89
all 4407
imp 4408 89
* 4405 5
= 4298 4410
imp 4411 89
all 4412
imp 4413 89
imp 4409 4414
= 4327 17
imp 4416 89
all 4417
imp 4418 89
= 4327 69
imp 4420 89
all 4421
imp 4422 89
imp 4419 4423
all 4424
spec 633 4025 1099
spec 4425 4028 4426
spec 4415 4313 4427
= 7 475
imp 4429 89
all 4430
imp 4431 89
* 6 512
s 4433
* 4434 1
= 4435 4405
imp 4436 89
all 4437
imp 4438 89
imp 4432 4439
spec 4440 5 1099
mp 813 4441 1099
mp 4401 4428 4442
mp 4297 4397 4443
intro 4444
intro 4445
gen 4446
gen 4447
mp 4111 4292 4448
intro 4449
mp 4114 4120 4450
intro 4451
mp 4081 1099 4452
intro 4453
gen 4454
mp 4036 4059 4455
intro 4456
dne 4457
intro 4458
intro 4459
intro 4460
gen 4461
gen 4462
gen 4463
gen 4464
mp 852 4019 4465
intro 4466
mp 312 1099 1099
intro 4468
intro 4469
mp 320 1099 4470
intro 4471
dne 4472
mp 312 1099 4473
mp 318 1099 1099
intro 4475
intro 4476
mp 320 1099 4477
intro 4478
dne 4479
+ 475 17
= 4481 4064
imp 4482 89
all 4483
imp 4484 89
= 4259 17
imp 4486 89
all 4487
+ 512 112
+ 3450 127
= 4489 4490
imp 4491 89
all 4492
imp 4493 89
* 8 3410
+ 4495 112
= 4481 4496
spec 4492 8 1099
* 18 3445
+ 4499 127
= 3126 4500
* 5 3410
+ 4502 112
= 1 512
refl 475
law 4505
subst 4504 475 4503 1099 4506
* 17 3445
+ 4508 127
+ 4509 1
= 4510 4500
* 3445 5
= 1 4512
refl 4259
law 4514
subst 4513 4259 17 1099 4515
refl 17
law 4517
subst 555 17 4259 4516 4518
+ 4509 4512
= 4520 1
* 127 225
* 1 4522
* 1 225
* 5 4522
* 5 225
+ 4526 112
+ 4525 4527
+ 5 4528
+ 4524 4529
+ 4523 4530
+ 1 4531
= 1 4500
= 4500 1
+ 4525 4526
+ 5 4535
+ 4524 4536
+ 4523 4537
+ 1 4538
+ 4539 112
* 225 475
* 5 4541
* 5 475
* 17 4541
* 17 475
+ 4544 4545
+ 17 4546
+ 4543 4547
+ 4542 4548
+ 5 4549
+ 4550 127
= 4551 1
+ 4538 112
+ 1 4553
+ 4549 127
+ 5 4555
= 4556 8
= 4555 1
+ 4537 112
+ 4523 4559
+ 4548 127
+ 4542 4561
+ 4542 1
= 4562 4563
= 4561 1
+ 4536 112
+ 4524 4566
+ 4547 127
+ 4543 4568
+ 4543 1
= 4569 4570
= 4568 1
+ 4535 112
+ 5 4573
+ 4546 127
+ 17 4575
= 4576 25
+ 4546 1
+ 4545 1
+ 4544 4579
= 4578 4580
* 475 512
* 112 4582
+ 4583 5
+ 4584 1
+ 4583 8
= 4585 4586
all 4587
spec 23 4525 1099
spec 4588 4526 4589
spec 4581 112 4590
refl 4574
law 4592
subst 4577 4573 4528 4591 4593
+ 4547 1
+ 17 4578
= 4595 4596
+ 112 8
= 159 4598
all 4599
spec 23 5 1099
spec 4600 4535 4601
spec 4597 112 4602
subst 4572 4574 4529 4594 4603
refl 4567
law 4605
subst 4571 4566 4529 4604 4606
+ 4548 1
+ 4543 4595
= 4608 4609
* 17 512
+ 4611 5
+ 4612 1
+ 4611 8
= 4613 4614
all 4615
spec 23 4524 1099
spec 4616 4536 4617
spec 4610 112 4618
subst 4565 4567 4530 4607 4619
refl 4560
law 4621
subst 4564 4559 4530 4620 4622
+ 4549 1
+ 4542 4608
= 4624 4625
* 17 4582
+ 4627 5
+ 4628 1
+ 4627 8
= 4629 4630
all 4631
spec 23 4523 1099
spec 4632 4537 4633
spec 4626 112 4634
subst 4558 4560 4531 4623 4635
refl 4554
law 4637
subst 4557 4553 4531 4636 4638
+ 4550 1
+ 5 4624
= 4640 4641
spec 23 1 1099
spec 22 4538 4643
spec 4642 112 4644
subst 4552 4554 4532 4639 4645
+ 1 127
= 4500 4647
= 4499 1
+ 4522 225
+ 51 4650
* 13 4651
+ 5 17
+ 4541 475
+ 51 4654
* 4653 4655
= 4656 1
+ 4523 4524
+ 1 4658
+ 4659 4536
+ 4542 4543
+ 5 4661
+ 4662 4547
= 4663 1
+ 4658 4536
+ 1 4665
+ 4661 4547
+ 5 4667
= 4668 8
+ 4661 1
+ 4542 4570
= 4670 4671
spec 4632 4524 4633
spec 4672 4536 4673
refl 4666
law 4675
subst 4669 4665 4538 4674 4676
+ 4662 1
+ 5 4670
= 4678 4679
spec 22 4658 4643
spec 4680 4536 4681
subst 4664 4666 4539 4677 4682
* 1 4651
* 5 4651
+ 4684 4685
* 5 4655
* 17 4655
+ 4687 4688
= 4689 1
+ 4659 4685
+ 4662 4688
= 4692 4678
= 4688 1
* 5 51
* 5 4650
+ 4695 4696
* 17 51
* 17 4654
+ 4698 4699
= 4700 1
+ 5 4696
+ 17 4699
= 4703 25
+ 4541 1
* 17 4705
+ 4544 70
= 4706 4707
* 112 8
+ 148 622
= 4709 4710
all 4711
spec 74 5 1099
spec 4712 4522 4713
spec 4708 225 4714
refl 4702
law 4716
subst 4704 4696 4535 4715 4717
+ 1 4699
= 4700 4719
spec 53 5 1099
refl 4697
law 4722
subst 4720 4695 5 4721 4723
subst 4701 4702 4536 4718 4724
* 17 341
+ 4698 70
= 4726 4727
spec 4712 51 4713
spec 4728 4650 4729
subst 4694 4697 4536 4725 4730
refl 4691
law 4732
subst 4693 4685 4536 4731 4733
+ 1 4688
= 4689 4735
= 4687 1
* 1 4650
+ 52 4738
* 5 4654
+ 4695 4740
= 4741 1
+ 1 4738
+ 5 4740
= 4744 8
* 5 4705
+ 4542 59
= 4746 4747
spec 74 1 1099
spec 73 4522 4749
spec 4748 225 4750
refl 4743
law 4752
subst 4745 4738 4658 4751 4753
+ 1 4740
= 4741 4755
spec 53 1 1099
refl 4739
law 4758
subst 4756 52 1 4757 4759
subst 4742 4743 4659 4754 4760
* 5 341
+ 4695 59
= 4762 4763
spec 73 51 4749
spec 4764 4650 4765
subst 4737 4739 4659 4761 4766
refl 4686
law 4768
subst 4736 4684 4659 4767 4769
subst 4690 4691 4660 4734 4770
* 4653 1
+ 59 70
= 4772 4773
spec 80 1 1099
spec 79 5 4775
spec 4774 4651 4776
subst 4657 4686 4660 4771 4777
subst 4657 4660 4539 4683 4778
* 13 3410
* 4653 3445
= 4781 4772
= 3445 1
+ 4650 51
+ 4654 51
= 4785 1
+ 51 225
+ 4522 4787
+ 4541 341
+ 51 4705
= 4789 4790
+ 4582 8
+ 4582 1
+ 5 4793
= 4792 4794
all 4795
spec 34 4522 1099
spec 4796 51 4797
spec 4791 225 4798
+ 225 51
+ 4522 4800
+ 475 51
+ 4541 4802
= 4803 4705
+ 1 475
= 2847 4805
spec 15 225 1099
spec 4806 51 4807
refl 4801
law 4809
subst 4804 4800 4787 4808 4810
+ 4654 1
+ 4541 2847
= 4812 4813
+ 4582 5
+ 4815 1
= 4816 4792
all 4817
spec 23 4522 1099
spec 4818 225 4819
spec 4814 51 4820
subst 4786 4801 4788 4811 4821
subst 4786 4788 4651 4799 4822
s 4650
= 1 4785
+ 4650 0
s 4826
+ 4654 0
s 4828
= 4829 193
add0 4650
law 4831
refl 4827
law 4833
subst 4830 4826 4650 4832 4834
addS 4650 0
law 4836
subst 4786 4827 4824 4835 4837
refl 4784
law 4839
subst 4825 4784 4824 4838 4840
= 3445 193
= 3444 1
+ 51 127
* 4844 225
* 4787 475
= 4846 1
+ 225 4522
spec 4806 4522 4807
+ 4162 4522
* 51 475
+ 4851 4541
+ 1 4541
= 4852 4853
spec 56 225 1099
refl 4850
law 4856
subst 4854 4162 225 4855 4857
* 4787 1
* 225 1
+ 55 4860
= 4859 4861
+ 51 5
* 4863 1
+ 55 59
= 4864 4865
all 4866
spec 80 51 1099
spec 4867 127 4868
spec 4862 225 4869
subst 4847 4850 4848 4858 4870
subst 4847 4848 4650 4849 4871
* 1 475
= 3444 4873
= 226 1
+ 127 51
+ 1 225
= 2835 4877
spec 15 127 1099
spec 4878 51 4879
= 1 4800
= 4800 1
+ 127 0
s 4883
+ 225 0
s 4885
= 4886 193
add0 127
law 4888
refl 4884
law 4890
subst 4887 4883 127 4889 4891
addS 127 0
law 4893
subst 4882 4884 223 4892 4894
refl 4876
law 4896
subst 4881 4876 223 4895 4897
subst 4875 4876 4844 4880 4898
refl 3409
law 4900
subst 4874 223 4844 4899 4901
subst 4843 4845 4650 4872 4902
refl 3410
law 4904
subst 4842 3409 4650 4903 4905
subst 4783 4824 4784 4841 4906
subst 4783 4784 4651 4823 4907
refl 4780
law 4909
subst 4782 3410 4651 4908 4910
= 4499 3450
spec 4001 1 4002
refl 4495
law 4914
subst 4912 8 13 4913 4915
subst 4649 4780 4652 4911 4916
subst 4649 4652 4539 4779 4917
refl 4496
law 4919
subst 4648 4495 4539 4918 4920
subst 4534 4540 4532 4646 4921
subst 4533 4496 4532 4922 4920
+ 4529 4659
+ 4545 127
+ 4544 4925
+ 17 4926
+ 4927 4662
= 4928 1
+ 4524 4528
+ 4523 4930
+ 1 4931
+ 5 4932
+ 4543 4926
+ 4542 4934
+ 5 4935
+ 17 4936
= 4937 1
+ 5 4931
+ 1 4939
+ 17 4935
+ 5 4941
= 4942 8
= 4941 1
+ 5 4930
+ 4523 4945
+ 17 4934
+ 4542 4947
= 4948 4563
+ 17 4570
+ 4543 25
= 4950 4951
+ 5 113
= 4598 4953
all 4954
spec 34 5 1099
spec 4955 4524 4956
spec 4952 4528 4957
refl 4946
law 4959
subst 4949 4945 4530 4958 4960
+ 17 4563
+ 4542 25
= 4962 4963
spec 4955 4523 4956
spec 4964 4930 4965
subst 4944 4946 4531 4961 4966
refl 4940
law 4968
subst 4943 4939 4531 4967 4969
spec 4955 1 4956
spec 32 4931 4971
subst 4938 4940 4532 4970 4972
+ 4528 4659
+ 5 4974
+ 4926 4662
+ 17 4976
= 4977 25
= 4976 1
+ 4524 4527
+ 4523 4980
+ 1 4981
+ 4525 4982
+ 4543 4925
+ 4542 4984
+ 5 4985
+ 4544 4986
= 4987 1
+ 4525 4981
+ 1 4989
+ 4544 4985
+ 5 4991
= 4992 8
= 4991 1
+ 4525 4980
+ 4523 4995
+ 4544 4984
+ 4542 4997
= 4998 4563
+ 4544 4570
+ 4544 1
+ 4543 5001
= 5000 5002
+ 4583 1
+ 5 5004
= 4586 5005
all 5006
spec 34 4525 1099
spec 5007 4524 5008
spec 5003 4527 5009
refl 4996
law 5011
subst 4999 4995 4930 5010 5012
+ 4544 4563
+ 4542 5001
= 5014 5015
spec 5007 4523 5008
spec 5016 4980 5017
subst 4994 4996 4931 5013 5018
refl 4990
law 5020
subst 4993 4989 4931 5019 5021
+ 4544 8
+ 5 5001
= 5023 5024
spec 5007 1 5008
spec 5025 4981 5026
subst 4988 4990 4932 5022 5027
+ 4527 4659
+ 4525 5029
+ 4925 4662
+ 4544 5031
= 5032 5001
= 5031 1
+ 4524 112
+ 4523 5035
+ 1 5036
+ 4526 5037
+ 4543 127
+ 4542 5039
+ 5 5040
+ 4545 5041
= 5042 1
+ 4526 5036
+ 1 5044
+ 4545 5040
+ 5 5046
= 5047 8
= 5046 1
+ 4526 5035
+ 4523 5050
+ 4545 5039
+ 4542 5052
= 5053 4563
+ 4545 4570
+ 4543 4579
= 5055 5056
* 112 512
+ 5058 8
+ 5058 1
+ 5 5060
= 5059 5061
all 5062
spec 34 4526 1099
spec 5063 4524 5064
spec 5057 112 5065
refl 5051
law 5067
subst 5054 5050 4980 5066 5068
+ 4545 4563
+ 4542 4579
= 5070 5071
spec 5063 4523 5064
spec 5072 5035 5073
subst 5049 5051 4981 5069 5074
refl 5045
law 5076
subst 5048 5044 4981 5075 5077
+ 4545 8
+ 5 4579
= 5079 5080
spec 5063 1 5064
spec 5081 5036 5082
subst 5043 5045 4982 5078 5083
+ 112 4659
+ 4526 5085
+ 127 4662
+ 4545 5087
= 5088 4579
= 5087 1
+ 112 4658
+ 1 5091
+ 127 4661
+ 5 5093
= 5094 8
= 5093 1
+ 112 4524
+ 4523 5097
+ 127 4543
+ 4542 5099
= 5100 4563
= 128 4647
spec 15 112 1099
spec 5102 4524 5103
refl 5098
law 5105
subst 5101 5097 5035 5104 5106
+ 127 4563
+ 4542 128
= 5108 5109
+ 225 8
+ 5 2835
= 5111 5112
all 5113
spec 34 112 1099
spec 5114 4523 5115
spec 5110 4524 5116
subst 5096 5098 5036 5107 5117
refl 5092
law 5119
subst 5095 5091 5036 5118 5120
+ 127 8
+ 5 128
= 5122 5123
spec 5114 1 5115
spec 5124 4658 5125
subst 5090 5092 5037 5121 5126
refl 5086
law 5128
subst 5089 5085 5037 5127 5129
+ 4925 1
+ 4545 128
= 5131 5132
+ 5058 5
+ 5134 1
= 5135 5059
all 5136
spec 23 4526 1099
spec 5137 112 5138
spec 5133 4659 5139
subst 5034 5086 5038 5130 5140
subst 5034 5038 4982 5084 5141
refl 5030
law 5143
subst 5033 5029 4982 5142 5144
+ 4926 1
+ 4544 5131
= 5146 5147
spec 4588 4527 4589
spec 5148 4659 5149
subst 4979 5030 4983 5145 5150
subst 4979 4983 4932 5028 5151
refl 4975
law 5153
subst 4978 4974 4932 5152 5154
+ 4927 1
+ 17 5146
= 5156 5157
spec 4600 4528 4601
spec 5158 4659 5159
subst 4929 4975 4933 5155 5160
subst 4929 4933 4532 4973 5161
+ 4529 4259
+ 4927 4512
= 5164 5156
= 4512 1
* 4651 1
* 4655 5
= 5168 1
* 4650 1
+ 55 5170
* 4654 5
+ 342 5172
= 5173 1
+ 1 5170
+ 5 5172
= 5176 8
= 5172 1
* 4522 1
+ 5179 4860
* 4541 5
* 475 5
+ 5181 5182
= 5183 1
+ 4523 4860
+ 4542 5182
= 5186 4563
* 475 1
= 5188 4873
spec 66 225 1099
spec 5189 1 5190
refl 5185
law 5192
subst 5187 4860 4524 5191 5193
+ 1 5182
= 5183 5195
= 5181 1
* 127 4524
* 225 4543
= 5199 1
* 1 127
* 5201 225
* 4526 1
* 5 4860
= 5203 5204
spec 86 1 1099
spec 85 127 5206
spec 5205 225 5207
* 127 1
* 5209 225
* 225 5
* 5211 475
= 5212 4873
= 4860 4524
spec 66 127 1099
spec 5214 1 5215
refl 5210
law 5217
subst 5213 5209 5201 5216 5218
= 1 5212
* 5211 1
* 225 59
= 5221 5222
* 5182 1
* 475 59
= 5224 5225
all 5226
spec 86 127 1099
spec 5227 1 5228
spec 5223 225 5229
subst 5220 5210 5198 5230 5218
subst 5200 5210 5202 5219 5231
subst 5200 5202 4523 5208 5232
* 127 4860
* 225 5182
= 5235 4860
refl 5234
law 5237
subst 5236 4860 4524 5191 5238
* 4541 1
* 225 5188
= 5240 5241
spec 5227 225 5228
spec 5242 1 5243
subst 5197 5234 5198 5239 5244
subst 5197 5198 4523 5233 5245
refl 5180
law 5247
subst 5196 5179 4523 5246 5248
subst 5184 5185 4658 5194 5249
* 4654 1
+ 5240 5188
= 5251 5252
* 4815 1
* 4582 1
+ 5255 59
= 5254 5256
all 5257
spec 80 4522 1099
spec 5258 225 5259
spec 5253 1 5260
subst 5178 5180 4658 5250 5261
refl 5175
law 5263
subst 5177 5170 4658 5262 5264
+ 1 5172
= 5173 5266
spec 56 1 1099
refl 5171
law 5269
subst 5267 55 1 5268 5270
subst 5174 5175 4659 5265 5271
* 4655 1
+ 55 5251
= 5273 5274
spec 4867 4650 4868
spec 5275 1 5276
subst 5169 5171 4659 5272 5277
= 4512 64
subst 5279 3410 4651 4908 4515
subst 5166 5167 4659 5278 5280
refl 5163
law 5282
subst 5165 4259 4659 5281 5283
+ 1 4512
= 4520 5285
= 4509 1
= 4509 4647
= 4508 1
= 4508 70
refl 4502
law 5291
subst 5290 3410 4651 4908 5292
subst 5289 4685 4536 4731 5293
refl 4503
law 5295
subst 5288 4502 4536 5294 5296
subst 5287 4566 4529 4604 5297
+ 4503 4259
refl 5299
law 5300
subst 5286 4503 4529 5298 5301
subst 4521 5163 4924 5284 5302
subst 4521 4924 4532 5162 5303
subst 4521 4532 4496 4923 5304
subst 4511 4259 17 4519 5305
subst 4501 4503 475 4507 5306
mp 4497 4498 5307
intro 5308
mp 4494 1099 5309
intro 5310
gen 5311
mp 4488 1099 5312
intro 5313
dne 5314
mp 4485 1099 5315
intro 5316
gen 5317
mp 317 4480 5318
intro 5319
dne 5320
mp 785 4474 5321
intro 5322
intro 5323
intro 5324
gen 5325
gen 5326
gen 5327
gen 5328
gen 5329
mp 795 4467 5330
intro 5331
* 127 112
+ 5333 17
* 891 5334
+ 112 5335
= 5336 1
* 5 112
* 1 5338
* 17 112
* 1 5340
* 112 112
* 17 5342
* 1 5343
+ 17 5340
+ 5 5345
+ 5344 5346
+ 5341 5347
+ 5339 5348
+ 64 5349
* 5 5334
+ 5351 112
* 5352 223
+ 5353 17
= 1 5354
= 5354 1
+ 5344 5345
+ 5341 5357
+ 5339 5358
+ 64 5359
+ 5360 5
* 5 17
* 17 127
* 5 5363
* 112 127
* 5 5365
* 127 127
* 112 5367
* 5 5368
+ 112 5365
+ 5369 5370
+ 5366 5371
+ 5364 5372
+ 5362 5373
+ 5374 17
= 5375 1
+ 5359 5
+ 64 5377
+ 5373 17
+ 5362 5379
+ 5362 1
= 5380 5381
= 5379 1
+ 5358 5
+ 5339 5384
+ 5372 17
+ 5364 5386
+ 5364 1
= 5387 5388
= 5386 1
+ 5357 5
+ 5341 5391
+ 5371 17
+ 5366 5393
+ 5366 1
= 5394 5395
= 5393 1
+ 5345 5
+ 5344 5398
+ 5370 17
+ 5369 5400
+ 5369 1
= 5401 5402
= 5400 1
+ 5 5340
+ 17 5405
+ 112 25
+ 17 113
= 5407 5408
all 5124
spec 34 17 1099
spec 5410 5 5411
spec 5409 5340 5412
+ 5340 5
+ 17 5414
+ 5365 17
+ 112 5416
= 5417 113
+ 5365 1
+ 1 5365
= 5419 5420
spec 15 5340 1099
spec 5421 5 5422
refl 5415
law 5424
subst 5418 5414 5405 5423 5425
+ 5370 1
+ 112 5419
= 5427 5428
+ 2925 1
= 5430 5122
all 5431
spec 23 17 1099
spec 5432 5340 5433
spec 5429 5 5434
subst 5404 5415 5406 5426 5435
subst 5404 5406 5346 5413 5436
refl 5399
law 5438
subst 5403 5398 5346 5437 5439
+ 5371 1
+ 5369 5427
= 5441 5442
* 225 225
* 127 5444
* 17 5445
+ 5446 5
+ 5447 1
+ 5446 8
= 5448 5449
all 5450
spec 23 5344 1099
spec 5451 5345 5452
spec 5443 5 5453
subst 5397 5399 5347 5440 5454
refl 5392
law 5456
subst 5396 5391 5347 5455 5457
+ 5372 1
+ 5366 5441
= 5459 5460
* 17 4522
+ 5462 5
+ 5463 1
+ 5462 8
= 5464 5465
all 5466
spec 23 5341 1099
spec 5467 5357 5468
spec 5461 5 5469
subst 5390 5392 5348 5458 5470
refl 5385
law 5472
subst 5389 5384 5348 5471 5473
+ 5373 1
+ 5364 5459
= 5475 5476
* 112 225
* 17 5478
+ 5479 5
+ 5480 1
+ 5479 8
= 5481 5482
all 5483
spec 23 5339 1099
spec 5484 5358 5485
spec 5477 5 5486
subst 5383 5385 5349 5474 5487
refl 5378
law 5489
subst 5382 5377 5349 5488 5490
+ 5374 1
+ 5362 5475
= 5492 5493
+ 5414 1
+ 5340 8
= 5495 5496
all 5497
spec 23 64 1099
spec 5498 5359 5499
spec 5494 5 5500
subst 5376 5378 5350 5491 5501
= 5354 42
= 5353 1
+ 5341 17
+ 64 5505
+ 51 112
* 5506 5507
+ 5366 112
+ 5362 5509
* 5510 4844
= 5511 1
+ 64 5339
+ 5513 5358
+ 5362 5364
+ 5515 1
+ 5362 5388
= 5516 5517
spec 5498 5339 5499
spec 5518 5358 5519
* 64 5507
* 5505 5507
+ 5521 5522
* 5362 4844
* 5509 4844
+ 5524 5525
= 5526 1
+ 5513 5522
+ 5515 5525
= 5529 5516
= 5525 1
+ 5341 5344
+ 5532 5345
+ 5366 5369
+ 5534 1
+ 5366 5402
= 5535 5536
spec 5467 5344 5468
spec 5537 5345 5538
* 5341 5507
* 17 5507
+ 5540 5541
* 5366 4844
* 112 4844
+ 5543 5544
= 5545 1
+ 5532 5541
+ 5534 5544
= 5548 5535
= 5544 1
+ 4698 5340
* 112 51
+ 5552 5365
= 5553 5420
spec 53 17 1099
refl 5551
law 5556
subst 5554 4698 17 5555 5557
* 112 341
+ 5552 622
= 5559 5560
* 127 8
* 127 5
+ 5563 5209
= 5562 5564
all 5565
spec 74 17 1099
spec 5566 51 5567
spec 5561 112 5568
subst 5550 5551 5345 5558 5569
refl 5547
law 5571
subst 5549 5541 5345 5570 5572
+ 1 5544
= 5545 5574
= 5543 1
* 5341 51
* 5341 112
+ 5577 5578
* 5366 51
* 5366 127
+ 5580 5581
= 5582 1
+ 5341 5578
+ 5366 5581
= 5585 5395
= 5581 1
* 5340 112
* 1 5588
* 5365 127
* 5 5590
= 5591 59
* 5365 1
* 112 5209
= 5593 5594
* 5563 1
* 127 59
= 5596 5597
all 5598
spec 86 17 1099
spec 5599 112 5600
spec 5595 112 5601
refl 5589
law 5603
subst 5592 5588 5343 5602 5604
* 5366 1
* 5 5593
= 5606 5607
spec 85 5340 5206
spec 5608 112 5609
subst 5587 5589 5344 5605 5610
refl 5584
law 5612
subst 5586 5578 5344 5611 5613
+ 1 5581
= 5582 5615
spec 53 5341 1099
refl 5579
law 5618
subst 5616 5577 5341 5617 5619
subst 5583 5584 5532 5614 5620
* 5366 341
+ 5580 5606
= 5622 5623
* 5462 8
* 5462 5
* 5462 1
+ 5626 5627
= 5625 5628
all 5629
spec 74 5341 1099
spec 5630 51 5631
spec 5624 112 5632
subst 5576 5579 5532 5621 5633
refl 5542
law 5635
subst 5575 5540 5532 5634 5636
subst 5546 5547 5533 5573 5637
* 5509 1
+ 5606 622
= 5639 5640
* 5463 1
+ 5627 59
= 5642 5643
all 5644
spec 80 5341 1099
spec 5645 17 5646
spec 5641 5507 5647
subst 5531 5542 5533 5638 5648
subst 5531 5533 5358 5539 5649
refl 5528
law 5651
subst 5530 5522 5358 5650 5652
+ 1 5525
= 5526 5654
= 5524 1
* 64 51
* 64 112
+ 5657 5658
* 5362 51
* 5362 127
+ 5660 5661
= 5662 1
+ 64 5658
+ 5362 5661
= 5665 5381
* 5362 1
* 5 70
= 5667 5668
spec 85 5 5206
spec 5669 112 5670
refl 5664
law 5672
subst 5666 5658 5339 5671 5673
+ 1 5661
= 5662 5675
spec 53 64 1099
refl 5659
law 5678
subst 5676 5657 64 5677 5679
subst 5663 5664 5513 5674 5680
* 5362 341
+ 5660 5667
= 5682 5683
* 5340 8
* 5340 5
* 5340 1
+ 5686 5687
= 5685 5688
all 5689
spec 74 64 1099
spec 5690 51 5691
spec 5684 112 5692
subst 5656 5659 5513 5681 5693
refl 5523
law 5695
subst 5655 5521 5513 5694 5696
subst 5527 5528 5514 5653 5697
* 5510 1
+ 5667 5639
= 5699 5700
* 5414 1
+ 5687 59
= 5702 5703
all 5704
spec 80 64 1099
spec 5705 5505 5706
spec 5701 5507 5707
subst 5512 5523 5514 5698 5708
subst 5512 5514 5360 5520 5709
* 5506 246
* 5510 223
= 5712 5699
= 223 1
+ 112 51
spec 5102 51 5103
= 1 4876
= 4876 1
+ 112 0
s 5719
= 4884 193
add0 112
law 5722
refl 5720
law 5724
subst 5721 5719 112 5723 5725
addS 112 0
law 5727
subst 5718 5720 246 5726 5728
refl 5715
law 5730
subst 5717 5715 246 5729 5731
subst 5714 5715 5507 5716 5732
refl 5711
law 5734
subst 5713 246 5507 5733 5735
* 1 223
= 5353 5737
= 5352 1
+ 64 5341
+ 5740 17
+ 5362 5366
+ 5742 1
+ 5362 5395
= 5743 5744
spec 5498 5341 5499
spec 5745 17 5746
= 5352 3126
= 5351 1
* 1 5405
* 5 25
+ 5362 59
= 5751 5752
spec 73 5 4749
spec 5753 5340 5754
= 5351 59
= 5334 1
= 5334 42
= 5209 5201
spec 66 112 1099
spec 5759 17 5760
refl 764
law 5762
subst 5758 678 5340 5761 5763
subst 5757 5414 5405 5423 5764
refl 767
law 5766
subst 5756 764 5405 5765 5767
subst 5749 5750 5740 5755 5768
refl 768
law 5770
subst 5748 767 5740 5769 5771
subst 5739 5741 5506 5747 5772
refl 769
law 5774
subst 5738 768 5506 5773 5775
subst 5504 5711 5508 5736 5776
subst 5504 5508 5360 5710 5777
refl 770
law 5779
subst 5503 769 5360 5778 5780
subst 5356 5361 5350 5502 5781
subst 5355 770 5350 5782 5780
+ 5344 5405
+ 5341 5784
+ 5339 5785
+ 64 5786
+ 17 5787
+ 17 5365
+ 5369 5789
+ 5366 5790
+ 5364 5791
+ 5362 5792
+ 112 5793
= 5794 1
+ 17 5786
+ 64 5796
+ 112 5792
+ 5362 5798
= 5799 5381
= 5798 1
+ 17 5785
+ 5339 5802
+ 112 5791
+ 5364 5804
= 5805 5388
= 5804 1
+ 17 5784
+ 5341 5808
+ 112 5790
+ 5366 5810
= 5811 5395
= 5810 1
+ 5344 5406
+ 112 5789
+ 5369 5815
= 5816 5402
refl 5814
law 5818
subst 5817 5406 5346 5413 5819
+ 112 5402
+ 5369 113
= 5821 5822
spec 5410 5344 5411
spec 5823 5405 5824
subst 5813 5814 5347 5820 5825
refl 5809
law 5827
subst 5812 5808 5347 5826 5828
+ 112 5395
+ 5366 113
= 5830 5831
spec 5410 5341 5411
spec 5832 5784 5833
subst 5807 5809 5348 5829 5834
refl 5803
law 5836
subst 5806 5802 5348 5835 5837
+ 112 5388
+ 5364 113
= 5839 5840
spec 5410 5339 5411
spec 5841 5785 5842
subst 5801 5803 5349 5838 5843
refl 5797
law 5845
subst 5800 5796 5349 5844 5846
+ 112 5381
+ 5362 113
= 5848 5849
spec 5410 64 5411
spec 5850 5786 5851
subst 5795 5797 5350 5847 5852
= 5336 113
= 5335 1
* 1 112
+ 1 5856
+ 51 5857
* 5858 5405
* 5 127
+ 5 5860
+ 51 5861
* 5862 5789
= 5863 1
+ 5339 5532
+ 64 5865
+ 5405 5866
+ 5364 5534
+ 5362 5868
+ 5789 5869
= 5870 1
+ 5344 5340
+ 5341 5872
+ 5339 5873
+ 64 5874
+ 5 5875
+ 5369 5365
+ 5366 5877
+ 5364 5878
+ 5362 5879
+ 17 5880
= 5881 1
+ 5 5874
+ 64 5883
+ 17 5879
+ 5362 5885
= 5886 5381
= 5885 1
+ 5 5873
+ 5339 5889
+ 17 5878
+ 5364 5891
= 5892 5388
= 5891 1
+ 5 5872
+ 5341 5895
+ 17 5877
+ 5366 5897
= 5898 5395
+ 17 5402
+ 5369 25
= 5900 5901
spec 4955 5344 4956
spec 5902 5340 5903
refl 5896
law 5905
subst 5899 5895 5784 5904 5906
+ 17 5395
+ 5366 25
= 5908 5909
spec 4955 5341 4956
spec 5910 5872 5911
subst 5894 5896 5785 5907 5912
refl 5890
law 5914
subst 5893 5889 5785 5913 5915
+ 17 5388
+ 5364 25
= 5917 5918
spec 4955 5339 4956
spec 5919 5873 5920
subst 5888 5890 5786 5916 5921
refl 5884
law 5923
subst 5887 5883 5786 5922 5924
+ 17 5381
+ 5362 25
= 5926 5927
spec 4955 64 4956
spec 5928 5874 5929
subst 5882 5884 5787 5925 5930
+ 5340 5866
+ 5 5932
+ 5365 5869
+ 17 5934
= 5935 25
= 5934 1
+ 5340 5865
+ 64 5938
+ 5365 5868
+ 5362 5940
= 5941 5381
= 5940 1
+ 5340 5532
+ 5339 5944
+ 5365 5534
+ 5364 5946
= 5947 5388
= 5946 1
+ 5340 5344
+ 5341 5950
+ 5365 5369
+ 5366 5952
= 5953 5395
spec 5421 5344 5422
refl 5951
law 5956
subst 5954 5950 5872 5955 5957
+ 5365 5395
+ 5366 5419
= 5959 5960
+ 4522 8
+ 4522 1
+ 5 5963
= 5962 5964
all 5965
spec 34 5340 1099
spec 5966 5341 5967
spec 5961 5344 5968
subst 5949 5951 5873 5958 5969
refl 5945
law 5971
subst 5948 5944 5873 5970 5972
+ 5365 5388
+ 5364 5419
= 5974 5975
spec 5966 5339 5967
spec 5976 5532 5977
subst 5943 5945 5874 5973 5978
refl 5939
law 5980
subst 5942 5938 5874 5979 5981
+ 5365 5381
+ 5362 5419
= 5983 5984
spec 5966 64 5967
spec 5985 5865 5986
subst 5937 5939 5875 5982 5987
refl 5933
law 5989
subst 5936 5932 5875 5988 5990
+ 5789 1
+ 17 5419
= 5992 5993
spec 4600 5340 4601
spec 5994 5866 5995
subst 5871 5933 5876 5991 5996
subst 5871 5876 5787 5931 5997
* 51 5405
* 5857 5405
+ 5999 6000
* 51 5789
* 5861 5789
+ 6002 6003
= 6004 1
+ 5405 6000
+ 5789 6003
= 6007 5992
= 6003 1
+ 5339 5344
+ 5740 6010
+ 5364 5369
+ 5742 6012
= 6013 1
+ 5341 6010
+ 64 6015
+ 5366 6012
+ 5362 6017
= 6018 5381
+ 5366 5388
+ 5364 5395
= 6020 6021
+ 5462 1
+ 5 6023
= 5465 6024
all 6025
spec 34 5341 1099
spec 6026 5339 6027
spec 6022 5344 6028
refl 6016
law 6030
subst 6019 6015 5865 6029 6031
spec 5745 6010 5746
subst 6014 6016 5866 6032 6033
* 5856 5405
+ 5750 6035
* 5 5789
* 5860 5789
+ 6037 6038
= 6039 1
+ 5740 6035
+ 5742 6038
= 6042 5743
= 6038 1
* 5856 5
* 5856 5340
+ 6045 6046
* 5860 17
* 5860 5365
+ 6048 6049
= 6050 1
+ 5339 6046
+ 5364 6049
= 6053 5388
= 6049 1
* 112 5340
* 1 6056
* 127 5365
* 5 6058
= 6059 59
= 6058 1
* 678 112
* 5333 127
= 6063 5201
refl 6062
law 6065
subst 6064 678 5340 5761 6066
= 1 6063
* 5333 1
* 127 622
= 6069 6070
all 5223
spec 86 112 1099
spec 6072 17 6073
spec 6071 112 6074
subst 6068 6062 6056 6075 6066
subst 6061 6062 5588 6067 6076
subst 6061 5588 5343 5602 6077
refl 6057
law 6079
subst 6060 6056 5343 6078 6080
* 5860 1
* 5 5209
= 6082 6083
spec 85 112 5206
spec 6084 5340 6085
subst 6055 6057 5344 6081 6086
refl 6052
law 6088
subst 6054 6046 5344 6087 6089
+ 1 6049
= 6050 6091
= 6048 1
* 1 148
* 5 146
= 6095 59
spec 5759 5 5760
refl 6094
law 6098
subst 6096 148 5338 6097 6099
spec 6084 5 6085
subst 6093 6094 5339 6100 6101
refl 6047
law 6103
subst 6092 6045 5339 6102 6104
subst 6051 6052 6010 6090 6105
* 5860 25
+ 6048 6082
= 6107 6108
* 17 225
* 6110 8
* 6110 5
* 6110 1
+ 6112 6113
= 6111 6114
all 6115
spec 74 5856 1099
spec 6116 5 6117
spec 6109 5340 6118
subst 6044 6047 6010 6106 6119
refl 6041
law 6121
subst 6043 6035 6010 6120 6122
+ 1 6038
= 6039 6124
refl 6036
law 6126
subst 6125 5750 5740 5755 6127
subst 6040 6041 6011 6123 6128
* 5861 1
+ 59 6082
= 6130 6131
spec 79 5856 4775
spec 6132 5405 6133
subst 6009 6036 6011 6129 6134
subst 6009 6011 5866 6034 6135
refl 6006
law 6137
subst 6008 6000 5866 6136 6138
+ 1 6003
= 6004 6140
= 6002 1
* 51 5340
+ 342 6143
* 51 5365
+ 1733 6145
= 6146 1
+ 5 6143
+ 17 6145
= 6149 25
spec 56 5340 1099
refl 6148
law 6152
subst 6150 6143 5340 6151 6153
+ 1 6145
= 6146 6155
spec 56 5 1099
refl 6144
law 6158
subst 6156 342 5 6157 6159
subst 6147 6148 5405 6154 6160
* 51 25
+ 1733 55
= 6162 6163
* 51 8
+ 342 55
= 6165 6166
all 6167
spec 74 51 1099
spec 6168 5 6169
spec 6164 5340 6170
subst 6142 6144 5405 6161 6171
refl 6001
law 6173
subst 6141 5999 5405 6172 6174
subst 6005 6006 5867 6139 6175
* 5862 1
+ 55 6130
= 6177 6178
spec 4867 5857 4868
spec 6179 5405 6180
subst 5864 6001 5867 6176 6181
subst 5864 5867 5787 5998 6182
* 5858 764
* 5862 5334
= 6185 6177
refl 6184
law 6187
subst 6186 764 5405 5765 6188
* 1 5334
= 5335 6190
= 891 1
+ 5857 51
+ 5861 51
= 6194 1
+ 51 5856
+ 1 6196
+ 5 341
+ 51 8
= 6198 6199
spec 34 1 1099
spec 33 51 6201
spec 6200 5856 6202
+ 5856 51
+ 1 6204
+ 5860 51
+ 5 6206
= 6207 8
+ 5860 1
+ 1 5860
= 6209 6210
spec 15 5856 1099
spec 6211 51 6212
refl 6205
law 6214
subst 6208 6204 6196 6213 6215
+ 5861 1
+ 5 6209
= 6217 6218
spec 22 5856 4643
spec 6219 51 6220
subst 6195 6205 6197 6216 6221
subst 6195 6197 5858 6203 6222
s 5857
= 1 6194
+ 5857 0
s 6226
+ 5861 0
s 6228
= 6229 193
add0 5857
law 6231
refl 6227
law 6233
subst 6230 6226 5857 6232 6234
addS 5857 0
law 6236
subst 6195 6227 6224 6235 6237
refl 6193
law 6239
subst 6225 6193 6224 6238 6240
= 891 193
= 231 1
* 5507 1
* 4844 5
= 6245 1
+ 55 622
+ 342 5563
= 6248 1
+ 1 622
+ 5 5563
= 6251 8
spec 5759 1 5760
refl 6250
law 6254
subst 6252 622 5856 6253 6255
+ 1 5563
= 6248 6257
refl 6247
law 6259
subst 6258 55 1 5268 6260
subst 6249 6250 5857 6256 6261
* 4844 1
+ 55 5209
= 6263 6264
spec 4867 112 4868
spec 6265 1 6266
subst 6246 6247 5857 6262 6267
= 231 64
refl 251
law 6270
subst 6269 246 5507 5733 6271
subst 6243 6244 5857 6268 6272
refl 763
law 6274
subst 6242 251 5857 6273 6275
subst 6192 6224 6193 6241 6276
subst 6192 6193 5858 6223 6277
refl 765
law 6279
subst 6191 763 5858 6278 6280
subst 5855 6184 5859 6189 6281
subst 5855 5859 5787 6183 6282
refl 766
law 6284
subst 5854 765 5787 6283 6285
subst 5337 5788 5350 5853 6286
subst 5337 5350 770 5783 6287
gen 6288
gen 6289
gen 6290
gen 6291
mp 775 5332 6292
intro 6293
imp 744 4032
all 6295
imp 6296 89
all 6297
imp 6298 89
imp 204 6299
all 6300
spec 6300 1 1099
spec 92 1 1099
mp 92 6302 6303
intro 6304
imp 263 4032
all 6306
imp 6307 89
all 6308
imp 6309 89
imp 219 6310
imp 6300 6311
all 6312
= 7 0
imp 6314 89
all 6315
imp 6316 89
imp 6317 753
all 6318
imp 6319 89
all 6320
imp 6321 89
imp 97 6322
ind 6300
* 6 112
s 6325
* 6326 1
* 279 0
s 6328
= 6327 6329
imp 6330 89
all 6331
imp 6332 89
imp 6317 6333
all 6334
spec 6320 0 1099
spec 181 1 1099
imp 97 186
imp 360 6338
= 420 17
imp 6340 89
all 6341
imp 6342 89
imp 108 1344
imp 6343 6344
all 6345
spec 125 193 1099
spec 6346 0 6347
spec 6339 1 6348
mp 6317 6349 1099
spec 97 1 1099
mp 97 6350 6351
mp 180 6337 6352
intro 6353
dne 6354
intro 6355
gen 6356
mp 6335 6336 6357
intro 6358
intro 6359
mp 6323 6324 6360
spec 3964 5 3965
mp 102 6362 3967
mp 219 6363 1099
mp 204 1099 6364
= 7 223
imp 6366 89
all 6367
imp 6368 89
* 3445 17
s 6370
= 4042 6371
imp 6372 89
all 6373
imp 6374 89
imp 6369 6375
all 6376
imp 6377 89
all 6378
imp 6379 89
* 709 5
= 6381 4260
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
all 6386
= 113 112
imp 6388 89
all 6389
imp 6390 89
* 815 5
= 6392 4272
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 4023 6399
imp 4198 6400
imp 3443 6401
imp 3436 6402
imp 3010 1613
imp 613 6404
all 6405
* 910 5
s 4298
= 6407 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 219 6415
imp 3570 6416
imp 6406 6417
imp 3489 6418
all 6419
= 341 512
imp 6421 89
all 6422
imp 6423 89
= 59 915
imp 6425 89
all 6426
imp 6427 89
imp 693 6428
imp 613 6429
all 6430
* 943 5
* 2691 1
s 6433
= 6432 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 219 6441
imp 704 6442
imp 6431 6443
imp 6424 6444
all 6445
all 6446
spec 725 112 1099
spec 6447 17 6448
spec 6420 17 6449
spec 6403 5 6450
mp 689 6451 1099
mp 700 6452 1099
spec 92 17 1099
mp 6391 6453 6454
mp 965 6455 1099
= 7 226
imp 6457 89
all 6458
imp 6459 89
* 4403 17
s 6461
= 4435 6462
imp 6463 89
all 6464
imp 6465 89
imp 6460 6466
all 6467
imp 6468 89
all 6469
imp 6470 89
= 7 476
imp 6472 89
all 6473
imp 6474 89
* 3714 1
* 3745 17
s 6477
= 6476 6478
imp 6479 89
all 6480
imp 6481 89
imp 6475 6482
all 6483
imp 6484 89
all 6485
imp 6486 89
* 127 6462
+ 6488 17
* 4403 6489
s 6490
= 4435 6491
imp 6492 89
all 6493
imp 6494 89
imp 6460 6495
all 6496
* 17 4260
+ 6498 1
spec 6485 6499 1099
* 943 1
= 6501 5
imp 6502 89
all 6503
imp 6504 89
s 4512
* 4096 6506
* 112 6506
+ 6508 5
* 3445 6509
s 6510
= 1 6491
* 4403 1
s 6513
* 127 6514
+ 6515 1
* 4403 6516
s 6517
* 4405 6514
= 6518 6519
* 3745 1
s 6521
* 5 6522
+ 6523 1
* 3745 6524
s 6525
* 3745 5
s 6527
* 6528 6522
= 6526 6529
all 6530
spec 736 3445 1099
spec 6531 112 6532
spec 6520 5 6533
refl 6511
law 6535
subst 6512 6511 6507 6534 6536
= 1 127
imp 6538 89
* 4405 6462
= 4435 6540
imp 6541 89
all 6542
imp 6543 89
* 3745 225
s 6545
= 6501 6546
imp 6547 89
all 6548
imp 6549 89
* 6546 5
= 6501 6551
imp 6552 89
all 6553
imp 6554 89
imp 6550 6555
= 4355 17
imp 6557 89
all 6558
imp 6559 89
= 4355 69
imp 6561 89
all 6562
imp 6563 89
imp 6560 6564
all 6565
* 193 475
s 6567
spec 633 6568 1099
spec 6566 4096 6569
spec 6556 6506 6570
= 7 225
imp 6572 89
all 6573
imp 6574 89
= 6476 6546
imp 6576 89
all 6577
imp 6578 89
imp 4432 6579
spec 6580 1 1099
spec 210 1 1099
spec 209 127 6582
spec 636 1 1099
spec 635 127 6584
mp 6460 6585 1099
mp 2843 6583 6586
mp 6539 6587 1099
mp 6575 6581 6588
mp 4439 6571 6589
mp 6544 1099 6590
intro 6591
* 3745 112
s 6593
* 6546 6594
= 6476 6595
imp 6596 89
all 6597
imp 6598 89
refl 1
law 6600
subst 2151 1 127 1099 6601
* 476 915
s 6603
* 6604 1
= 6605 5
imp 6606 89
all 6607
imp 6608 89
* 6506 4096
= 1 6540
* 4405 1
* 1 4405
= 6612 6613
spec 66 4096 1099
spec 6614 6506 6615
refl 6507
law 6617
subst 6611 6507 6610 6616 6618
* 2661 1
= 6620 6462
imp 6621 89
all 6622
imp 6623 89
= 6605 6594
imp 6625 89
all 6626
imp 6627 89
* 6594 5
= 6605 6629
imp 6630 89
all 6631
imp 6632 89
imp 6628 6633
* 1382 948
s 6635
* 6636 1
= 6637 17
imp 6638 89
all 6639
imp 6640 89
= 6637 69
imp 6642 89
all 6643
imp 6644 89
imp 6641 6645
all 6646
spec 633 2632 1099
spec 6647 6506 6648
spec 6634 4096 6649
* 2632 17
= 6651 6506
spec 6622 17 1099
mp 6652 6653 1099
intro 6654
mp 6624 6650 6655
subst 6609 6610 6507 6619 6656
subst 6599 127 1 6602 6657
mp 6544 1099 6658
intro 6659
mp 6539 6592 6660
intro 6661
dne 6662
subst 6505 6507 6511 6537 6663
intro 6664
gen 6665
mp 6497 6500 6666
intro 6667
mp 6487 1099 6668
intro 6669
gen 6670
mp 6384 1099 6671
intro 6672
dne 6673
mp 6471 1099 6674
intro 6675
gen 6676
mp 6387 6456 6677
intro 6678
dne 6679
mp 6380 1099 6680
intro 6681
gen 6682
mp 6298 6365 6683
intro 6684
dne 6685
intro 6686
intro 6687
gen 6688
mp 6313 6361 6689
mp 6301 6305 6690
intro 6691
intro 6692
gen 6693
gen 6694
mp 762 6294 6695
intro 6696
s 148
* 17 6698
+ 6699 5
* 112 6700
s 6701
= 6702 1
* 17 17
* 5 6704
* 1 6705
* 1 17
+ 6707 5362
+ 6706 6708
+ 51 6709
s 678
* 6711 6698
= 1 6712
= 6712 1
+ 51 5362
+ 51 6707
* 6715 6716
+ 51 5340
+ 51 5338
* 6718 6719
= 6720 1
+ 6706 5362
+ 6716 6722
* 5 5343
+ 6724 5340
+ 6719 6725
= 6726 1
+ 6707 6722
+ 51 6728
+ 5338 6725
+ 51 6730
= 6731 341
+ 6724 1
+ 5338 6733
+ 5338 1
+ 6724 6735
= 6734 6736
+ 5363 8
+ 5363 1
+ 5 6739
= 6738 6740
all 6741
spec 34 6707 1099
spec 6742 6706 6743
spec 6737 5362 6744
refl 6729
law 6746
subst 6732 6728 6709 6745 6747
+ 6719 1
+ 51 6735
= 6749 6750
+ 4863 1
= 6752 6199
all 6753
spec 23 51 1099
spec 6754 6707 6755
spec 6751 6722 6756
subst 6727 6729 6710 6748 6757
* 51 6716
* 5362 6716
+ 6759 6760
* 51 6719
* 5340 6719
+ 6762 6763
= 6764 1
+ 6716 6760
+ 6719 6763
= 6767 6749
= 6763 1
+ 5362 6706
+ 5340 1
+ 1 5340
= 6771 6772
spec 15 5362 1099
spec 6773 6706 6774
* 5362 6707
+ 5660 6776
* 5340 51
* 5340 5338
+ 6778 6779
= 6780 1
+ 5362 6776
+ 5340 6779
= 6783 6771
= 6779 1
* 1 6704
* 5 6786
* 5 5342
* 17 6788
= 6789 1
* 64 6704
spec 5669 6704 5670
* 59 6704
* 69 5342
* 1 5342
= 6794 6795
= 70 6707
spec 66 5 1099
spec 6797 1 6798
refl 6793
law 6800
subst 6796 59 64 6799 6801
= 1 6794
* 148 1
* 112 59
= 6804 6805
all 6806
spec 86 5 1099
spec 6807 1 6808
spec 84 6704 6809
subst 6803 6793 6787 6810 6801
subst 6790 6793 6791 6802 6811
subst 6790 6791 6706 6792 6812
* 17 6707
* 5 6814
* 112 5338
* 17 6816
= 6817 70
= 6816 1
* 6707 17
* 5338 1
* 5 622
= 6821 6822
spec 85 17 5206
spec 6823 17 6824
* 70 17
* 148 112
= 6827 5856
= 622 5856
spec 66 17 1099
spec 6829 1 6830
refl 6826
law 6832
subst 6828 70 6707 6831 6833
= 1 6827
spec 5599 1 5600
spec 6806 17 6836
subst 6835 6826 6814 6837 6833
subst 6819 6826 6820 6834 6838
subst 6819 6820 6786 6825 6839
refl 6815
law 6841
subst 6818 6814 6786 6840 6842
* 17 622
= 5687 6844
spec 6807 17 6808
spec 6845 6707 6846
subst 6785 6815 6787 6843 6847
subst 6785 6787 6706 6813 6848
refl 6782
law 6850
subst 6784 6776 6706 6849 6851
+ 1 6779
= 6780 6853
spec 53 5362 1099
refl 6777
law 6856
subst 6854 5660 5362 6855 6857
subst 6781 6782 6770 6852 6858
* 5340 341
+ 6778 5687
= 6860 6861
* 5365 8
* 5365 5
+ 6864 5593
= 6863 6865
all 6866
spec 74 5362 1099
spec 6867 51 6868
spec 6862 6707 6869
subst 6769 6777 6770 6859 6870
subst 6769 6770 6722 6775 6871
refl 6766
law 6873
subst 6768 6760 6722 6872 6874
+ 1 6763
= 6764 6876
= 6762 1
* 51 51
* 51 6707
+ 6879 6880
* 51 5338
+ 6879 6882
= 6883 1
+ 51 6880
+ 51 6882
= 6886 341
spec 56 6707 1099
refl 6885
law 6889
subst 6887 6880 6707 6888 6890
+ 1 6882
= 6883 6892
spec 56 51 1099
refl 6881
law 6895
subst 6893 6879 51 6894 6896
subst 6884 6885 6716 6891 6897
* 51 341
+ 6879 55
= 6899 6900
spec 6168 51 6169
spec 6901 6707 6902
subst 6878 6881 6716 6898 6903
refl 6761
law 6905
subst 6877 6759 6716 6904 6906
subst 6765 6766 6723 6875 6907
* 6718 1
+ 55 5687
= 6909 6910
spec 4867 5362 4868
spec 6911 6716 6912
subst 6721 6761 6723 6908 6913
subst 6721 6723 6710 6758 6914
* 6715 727
* 6718 6698
= 6917 6909
= 6698 1
+ 6707 51
+ 1 5338
= 6735 6921
spec 15 6707 1099
spec 6922 51 6923
s 6707
+ 5338 51
= 1 6926
= 6926 1
+ 6707 0
s 6929
+ 5338 0
s 6931
= 6932 193
add0 6707
law 6934
refl 6930
law 6936
subst 6933 6929 6707 6935 6937
addS 6707 0
law 6939
subst 6928 6930 6925 6938 6940
refl 6920
law 6942
subst 6927 6920 6925 6941 6943
= 6698 193
refl 727
law 6946
subst 6945 70 6707 6831 6947
subst 6919 6925 6920 6944 6948
subst 6919 6920 6716 6924 6949
refl 6916
law 6951
subst 6918 727 6716 6950 6952
* 1 6698
= 6712 6954
= 6711 1
+ 5362 51
spec 6773 51 6774
s 5362
+ 5340 51
= 1 6960
= 6960 1
+ 5362 0
s 6963
+ 5340 0
s 6965
= 6966 193
add0 5362
law 6968
refl 6964
law 6970
subst 6967 6963 5362 6969 6971
addS 5362 0
law 6973
subst 6962 6964 6959 6972 6974
refl 6957
law 6976
subst 6961 6957 6959 6975 6977
= 6711 193
spec 6829 5 6830
refl 732
law 6981
subst 6979 69 5362 6980 6982
subst 6956 6959 6957 6978 6983
subst 6956 6957 6715 6958 6984
refl 733
law 6986
subst 6955 732 6715 6985 6987
subst 6714 6916 6717 6953 6988
subst 6714 6717 6710 6915 6989
subst 6713 733 6710 6990 6987
+ 6709 51
+ 5338 5340
+ 6724 6993
+ 6994 51
= 6995 1
+ 51 6708
+ 6706 6997
+ 6724 341
+ 51 6733
= 6999 7000
* 17 5368
+ 7002 8
+ 7002 1
+ 5 7004
= 7003 7005
all 7006
spec 34 6706 1099
spec 7007 51 7008
spec 7001 6708 7009
+ 6708 51
+ 6706 7011
+ 6993 51
+ 6724 7013
= 7014 6733
= 7013 1
+ 6707 6715
+ 5338 341
= 7018 6750
spec 6742 51 6743
spec 7019 5362 7020
+ 6707 6957
+ 5338 6960
= 7023 6735
refl 7022
law 7025
subst 7024 6957 6715 6958 7026
+ 6993 1
+ 5338 6771
= 7028 7029
+ 5363 5
+ 7031 1
= 7032 6738
all 7033
spec 23 6707 1099
spec 7034 5362 7035
spec 7030 51 7036
subst 7016 7022 7017 7027 7037
subst 7016 7017 6997 7021 7038
refl 7012
law 7040
subst 7015 7011 6997 7039 7041
+ 6994 1
+ 6724 7028
= 7043 7044
+ 7002 5
+ 7046 1
= 7047 7003
all 7048
spec 23 6706 1099
spec 7049 6708 7050
spec 7045 51 7051
subst 6996 7012 6998 7042 7052
subst 6996 6998 6710 7010 7053
s 6709
= 1 6995
+ 6709 0
s 7057
+ 6994 0
s 7059
= 7060 193
add0 6709
law 7062
refl 7058
law 7064
subst 7061 7057 6709 7063 7065
addS 6709 0
law 7067
subst 6996 7058 7055 7066 7068
refl 6992
law 7070
subst 7056 6992 7055 7069 7071
= 6702 193
= 6701 1
* 1 5362
+ 7075 5
+ 1 7076
* 17 7077
* 5 5340
+ 7079 17
+ 5 7080
* 112 7081
= 7082 1
* 17 7076
+ 70 7084
* 112 7080
+ 148 7086
= 7087 1
+ 6707 7084
+ 5338 7086
= 7090 6735
= 7086 1
* 17 7075
+ 7093 69
* 112 7079
+ 7095 678
= 7096 1
+ 6706 69
+ 6724 678
= 7099 6733
refl 7098
law 7101
subst 7100 69 5362 6980 7102
+ 1 678
= 7096 7104
= 7095 1
* 17 5362
* 1 7107
* 5 6056
= 7109 59
= 6056 1
* 5362 17
spec 6845 17 6846
* 69 17
= 6062 5856
refl 7114
law 7116
subst 7115 69 5362 6980 7117
= 1 6062
* 678 1
* 112 70
= 7120 7121
spec 5599 5 5600
spec 7122 17 7123
subst 7119 7114 7107 7124 7117
subst 7111 7114 7112 7118 7125
subst 7111 7112 6705 7113 7126
refl 7108
law 7128
subst 7110 7107 6705 7127 7129
* 6707 5362
spec 6823 5362 6824
* 70 5362
* 148 5340
= 7134 5341
refl 7133
law 7136
subst 7135 70 6707 6831 7137
= 1 7134
spec 6806 5362 6836
subst 7139 7133 7093 7140 7137
subst 7106 7133 7131 7138 7141
subst 7106 7131 7108 7132 7142
subst 7106 7108 6706 7130 7143
refl 7094
law 7145
subst 7105 7093 6706 7144 7146
subst 7097 7098 6722 7103 7147
+ 7079 1
* 112 7149
+ 7095 622
= 7150 7151
spec 5566 7075 5567
spec 7152 5 7153
subst 7092 7094 6722 7148 7154
refl 7089
law 7156
subst 7091 7084 6722 7155 7157
+ 1 7086
= 7087 7159
refl 7085
law 7161
subst 7160 70 6707 6831 7162
subst 7088 7089 6728 7158 7163
spec 5566 1 5567
spec 4711 7076 7165
subst 7083 7085 6728 7164 7166
subst 7083 6728 6709 6745 7167
= 6701 622
= 6700 1
+ 7076 1
+ 7080 5
= 7172 1
+ 7075 13
+ 7079 8
+ 5 7149
= 7175 7176
* 17 5365
+ 7178 8
+ 7178 1
+ 5 7180
= 7179 7181
all 7182
spec 34 7075 1099
spec 7183 1 7184
spec 7177 5 7185
+ 7075 8
+ 7079 18
= 7188 7149
refl 7187
law 7190
subst 7189 8 13 4913 7191
+ 7080 1
+ 7079 25
= 7193 7194
+ 7178 5
+ 7196 1
= 7197 7179
all 7198
spec 23 7075 1099
spec 7199 5 7200
spec 7195 1 7201
subst 7173 7187 7174 7192 7202
subst 7173 7174 7077 7186 7203
= 6700 13
= 6699 1
* 5 6716
* 17 6719
= 7208 1
+ 5 7075
spec 4001 7075 4002
* 5 6707
+ 4695 7212
* 17 5338
+ 4698 7214
= 7215 1
+ 5 7212
+ 17 7214
= 7218 25
= 7214 1
* 64 17
spec 5669 17 5670
* 59 17
* 69 112
= 7224 5856
refl 7223
law 7226
subst 7225 59 64 6799 7227
= 1 7224
spec 84 17 6809
subst 7229 7223 7212 7230 7227
subst 7220 7223 7221 7228 7231
subst 7220 7221 7075 7222 7232
refl 7217
law 7234
subst 7219 7212 7075 7233 7235
+ 1 7214
= 7215 7237
refl 7213
law 7239
subst 7238 4695 5 4721 7240
subst 7216 7217 7210 7236 7241
spec 4728 6707 4729
subst 7209 7213 7210 7242 7243
subst 7209 7210 7076 7211 7244
= 6699 70
refl 728
law 7247
subst 7246 727 6716 6950 7248
subst 7206 7207 7076 7245 7249
refl 729
law 7251
subst 7205 728 7076 7250 7252
subst 7170 7171 7077 7204 7253
refl 730
law 7255
subst 7169 729 7077 7254 7256
subst 7074 7078 6709 7168 7257
refl 731
law 7259
subst 7073 730 6709 7258 7260
subst 6703 7055 6992 7072 7261
subst 6703 6992 6710 7054 7262
subst 6703 6710 733 6991 7263
gen 7264
gen 7265
gen 7266
mp 737 6697 7267
intro 7268
* 1855 5
* 2632 1
s 7271
= 7270 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
= 58 225
imp 7280 89
all 7281
spec 3442 193 1099
spec 450 1 1099
mp 450 7283 7284
= 113 127
imp 7286 89
all 7287
imp 7288 89
imp 861 186
imp 3323 7290
spec 6346 17 6347
spec 7291 112 7292
+ 193 5
= 7294 17
spec 742 5 1099
+ 6 17
= 7297 1
+ 51 13
+ 168 5
= 1 7300
= 7300 1
+ 51 17
+ 7303 5
= 7304 1
+ 51 18
= 7306 341
refl 6199
law 7308
subst 7307 8 13 4913 7309
+ 7303 1
+ 51 25
= 7311 7312
spec 6754 5 6755
spec 7313 1 7314
subst 7305 6199 7299 7310 7315
= 7300 13
= 168 1
+ 5 51
spec 4001 51 4002
+ 17 51
= 1 7321
= 7321 1
+ 5 0
s 7324
+ 17 0
s 7326
= 7327 193
add0 5
law 7329
refl 7325
law 7331
subst 7328 7324 5 7330 7332
addS 5 0
law 7334
subst 7323 7325 6 7333 7335
refl 7319
law 7337
subst 7322 7319 6 7336 7338
subst 7318 7319 4863 7320 7339
refl 7
law 7341
subst 7317 6 4863 7340 7342
subst 7302 6752 7299 7316 7343
subst 7301 7 7299 7344 7342
+ 341 5
spec 6754 1 6755
spec 6753 5 7347
= 7297 42
= 6 1
+ 1 51
spec 15 1 1099
spec 14 51 7352
= 1 7319
= 7319 1
s 1308
= 7325 193
add0 1
law 7358
refl 7356
law 7360
subst 7357 1308 1 7359 7361
addS 1 0
law 7363
subst 7355 7356 193 7362 7364
refl 7351
law 7366
subst 7354 7351 193 7365 7367
subst 7350 7351 341 7353 7368
refl 7294
law 7370
subst 7349 193 341 7369 7371
subst 7298 7346 7299 7348 7372
subst 7298 7299 7 7345 7373
subst 7298 7 17 1099 7374
mp 7295 7296 7375
intro 7376
mp 744 7293 7377
mp 7289 7378 1099
mp 4023 7285 7379
* 3592 5
s 6620
= 7381 7382
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
* 1855 1
* 1854 1854
* 1854 7391
s 7392
= 7390 7393
imp 7394 89
all 7395
= 341 1854
imp 7397 89
all 7398
imp 7399 89
spec 676 705 1099
= 341 231
imp 7402 89
all 7403
imp 7404 89
imp 613 7405
imp 4206 7406
spec 620 168 1099
spec 7407 225 7408
mp 4202 7409 4237
mp 3489 7410 1099
mp 7400 7401 7411
* 226 915
s 7413
* 7414 5
s 6605
= 7415 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
* 223 17
* 223 3591
* 7424 7425
+ 7426 5
* 3592 7427
= 7428 7382
imp 7429 89
all 7430
imp 7431 89
* 246 5
* 246 1854
* 7433 7434
+ 7435 1
spec 7421 7436 1099
* 1855 7436
* 2632 7435
s 7439
= 7438 7440
spec 7430 7435 1099
= 7428 1
* 1855 7435
+ 7444 7390
* 3592 7426
+ 7446 7381
= 7447 1
+ 7444 7393
* 3591 3591
* 3591 7450
s 7451
+ 7446 7452
= 7453 1
* 814 7435
s 7455
+ 7444 7456
* 2545 7426
s 7458
+ 7446 7459
= 7460 1
+ 1855 814
* 7462 7435
s 7463
+ 3592 2545
* 7465 7426
s 7466
* 1 7426
s 7468
= 7467 7469
= 1 2661
= 2661 1
+ 246 168
* 7473 475
s 7474
+ 223 246
* 7476 512
s 7477
= 7478 1
+ 1854 814
s 7480
= 1 7465
+ 3592 1
+ 3591 1
s 7484
= 7483 7485
spec 11 1854 1099
spec 7486 814 7487
refl 7462
law 7489
subst 7482 7462 7481 7488 7490
= 7478 193
* 7476 1
+ 234 251
= 7493 7494
+ 226 5
* 7496 1
* 226 1
+ 7498 59
= 7497 7499
all 7500
spec 80 246 1099
spec 7501 168 7502
spec 7495 475 7503
refl 7475
law 7505
subst 7492 7474 7480 7504 7506
subst 7479 7481 7462 7491 7507
* 1 512
s 7509
= 2661 7510
+ 246 17
s 7512
= 1 7476
addS 246 17
law 7515
refl 7473
law 7517
subst 7514 7473 7513 7516 7518
= 226 193
+ 223 112
= 1 7521
refl 7512
law 7523
subst 7522 7512 127 1099 7524
refl 223
law 7526
subst 7520 127 7512 7525 7527
subst 4875 7513 7473 7519 7528
refl 2632
law 7530
subst 7511 223 7473 7529 7531
subst 7472 7475 7462 7508 7532
subst 7471 2632 7462 7533 7531
refl 7464
law 7535
subst 7470 7462 2632 7534 7536
+ 7444 7455
s 7538
+ 7446 7458
s 7540
= 7541 193
= 1 7466
* 7465 1
* 3592 1
* 2545 1
+ 7545 7546
= 7544 7547
+ 7414 5
* 7549 1
* 7414 1
+ 7551 59
= 7550 7552
all 7553
spec 80 1855 1099
spec 7554 814 7555
spec 7548 7435 7556
refl 7463
law 7558
subst 7543 7463 7538 7557 7559
refl 7539
law 7561
subst 7542 7538 7463 7560 7562
addS 7444 7455
law 7564
subst 7461 7539 7464 7563 7565
subst 7461 7464 7440 7537 7566
+ 7446 193
= 7453 7568
= 1 7458
= 7458 1
* 168 7433
* 475 7434
* 7572 7573
* 512 7425
* 1 7575
= 7576 7451
* 246 7424
= 1 7578
= 7578 1
* 168 5
* 246 7581
* 246 17
* 223 7583
= 7584 234
refl 7582
law 7586
subst 7585 7581 475 1099 7587
+ 7079 5338
+ 5362 7589
+ 5 7590
= 1 7584
= 7584 1
+ 5 5362
* 5507 7594
* 4844 5345
= 7596 1
+ 7594 7589
+ 5345 1
+ 17 6771
= 7599 7600
spec 4600 5362 4601
spec 7601 7589 7602
* 51 7594
* 112 7594
+ 7604 7605
* 51 5345
* 127 5345
+ 7607 7608
= 7609 1
+ 7594 7605
+ 5345 7608
= 7612 7599
= 7608 1
+ 5338 7079
+ 1 5363
= 6739 7616
spec 15 5338 1099
spec 7617 7079 7618
* 112 5362
+ 148 7620
* 127 5340
+ 146 7622
= 7623 1
+ 5338 7620
+ 5363 7622
= 7626 6739
= 7622 1
* 5 678
* 17 5333
= 7630 70
refl 7629
law 7632
subst 7631 678 5340 5761 7633
* 5338 17
* 5363 1
* 17 5209
= 7636 7637
spec 6807 112 6808
spec 7638 17 7639
* 148 17
* 146 112
= 7642 5856
refl 7641
law 7644
subst 7643 148 5338 6097 7645
= 1 7642
* 146 1
* 127 70
= 7648 7649
spec 6072 5 6073
spec 7650 17 7651
subst 7647 7641 7620 7652 7645
subst 7628 7641 7635 7646 7653
subst 7628 7635 7629 7640 7654
subst 7628 7629 7079 7634 7655
refl 7625
law 7657
subst 7627 7620 7079 7656 7658
+ 1 7622
= 7623 7660
refl 7621
law 7662
subst 7661 148 5338 6097 7663
subst 7624 7625 7615 7659 7664
* 127 25
+ 146 5209
= 7666 7667
* 225 8
+ 5211 4860
= 7669 7670
all 7671
spec 74 112 1099
spec 7672 5 7673
spec 7668 5362 7674
subst 7614 7621 7615 7665 7675
subst 7614 7615 7589 7619 7676
refl 7611
law 7678
subst 7613 7605 7589 7677 7679
+ 1 7608
= 7609 7681
= 7607 1
* 51 5362
+ 342 7684
+ 1733 6143
= 7686 1
+ 5 7684
+ 17 6143
= 7689 25
spec 56 5362 1099
refl 7688
law 7692
subst 7690 7684 5362 7691 7693
+ 1 6143
= 7686 7695
refl 7685
law 7697
subst 7696 342 5 6157 7698
subst 7687 7688 7594 7694 7699
spec 6164 5362 6170
subst 7683 7685 7594 7700 7701
refl 7606
law 7703
subst 7682 7604 7594 7702 7704
subst 7610 7611 7598 7680 7705
spec 6265 7594 6266
subst 7597 7606 7598 7706 7707
subst 7597 7598 7591 7603 7708
* 5507 7581
* 4844 7583
= 7711 6263
= 7583 1
* 7303 5
* 5507 17
= 7715 1
+ 342 69
+ 1733 678
= 7718 1
+ 5 69
+ 17 678
= 7721 25
refl 7720
law 7723
subst 7722 69 5362 6980 7724
= 7718 7104
refl 7717
law 7727
subst 7726 342 5 6157 7728
subst 7719 7720 7594 7725 7729
= 6244 6247
spec 4867 17 4868
spec 7731 5 7732
subst 7716 7717 7594 7730 7733
= 7583 6707
= 246 1
spec 3127 51 3128
= 1 5715
= 5715 1
= 5720 193
add0 17
law 7741
refl 7327
law 7743
subst 7740 7326 17 7742 7744
addS 17 0
law 7746
subst 7739 7327 168 7745 7747
refl 7321
law 7749
subst 7738 7321 168 7748 7750
subst 7736 7321 7303 7737 7751
refl 7581
law 7753
subst 7735 168 7303 7752 7754
subst 7713 7714 7594 7734 7755
refl 7710
law 7757
subst 7712 7581 7594 7756 7758
* 1 7583
= 7584 7760
subst 7761 246 5507 5733 7587
subst 7593 7710 7595 7759 7762
subst 7593 7595 7591 7709 7763
subst 7592 7582 7591 7764 7587
+ 5 5338
* 7303 7766
+ 17 5363
* 5507 7768
= 7769 1
+ 5362 7079
+ 7766 7771
+ 5340 7178
+ 7768 7773
= 7774 1
+ 5338 7771
+ 5 7776
+ 5363 7773
+ 17 7778
= 7779 25
= 7778 1
+ 5362 7615
+ 5363 7178
+ 5340 7783
= 7784 6771
refl 7782
law 7786
subst 7785 7615 7589 7619 7787
+ 5363 6771
+ 5340 6739
= 7789 7790
+ 5478 8
+ 5478 1
+ 5 7793
= 7792 7794
all 7795
spec 34 5338 1099
spec 7796 5362 7797
spec 7791 7079 7798
subst 7781 7782 7590 7788 7799
refl 7777
law 7801
subst 7780 7776 7590 7800 7802
+ 7768 1
+ 17 6739
= 7804 7805
spec 4600 5338 4601
spec 7806 7771 7807
subst 7775 7777 7591 7803 7808
* 51 7766
* 17 7766
+ 7810 7811
* 51 7768
* 112 7768
+ 7813 7814
= 7815 1
+ 7766 7811
+ 7768 7814
= 7818 7804
= 7814 1
+ 69 7214
* 112 5363
+ 678 7822
= 7823 1
+ 5362 7214
+ 5340 7822
= 7826 6771
= 7822 1
* 5362 112
spec 6845 112 6846
* 678 127
= 7831 5201
refl 7224
law 7833
subst 7832 69 5362 6980 7834
= 1 7831
spec 7122 112 7123
subst 7836 7224 7214 7837 7834
subst 7828 7224 7829 7835 7838
subst 7828 7829 7079 7830 7839
refl 7825
law 7841
subst 7827 7214 7079 7840 7842
+ 1 7822
= 7823 7844
refl 7821
law 7846
subst 7845 69 5362 6980 7847
subst 7824 7825 7771 7843 7848
* 112 25
+ 678 622
= 7850 7851
spec 5566 5 5567
spec 7852 5338 7853
subst 7820 7821 7771 7849 7854
refl 7817
law 7856
subst 7819 7811 7771 7855 7857
+ 1 7814
= 7815 7859
= 7813 1
+ 342 6882
* 51 5363
+ 1733 7863
= 7864 1
+ 5 6882
+ 17 7863
= 7867 25
spec 56 5338 1099
refl 7866
law 7870
subst 7868 6882 5338 7869 7871
+ 1 7863
= 7864 7873
refl 7862
law 7875
subst 7874 342 5 6157 7876
subst 7865 7866 7766 7872 7877
spec 6164 5338 6170
subst 7861 7862 7766 7878 7879
refl 7812
law 7881
subst 7860 7810 7766 7880 7882
subst 7816 7817 7772 7858 7883
spec 7731 7766 7732
subst 7770 7812 7772 7884 7885
subst 7770 7772 7591 7809 7886
* 7303 7433
* 5507 7424
= 7889 6244
= 7424 1
* 5507 5
* 4844 17
= 7893 1
+ 342 148
+ 1733 146
= 7896 1
+ 5 148
+ 17 146
= 7899 25
refl 7898
law 7901
subst 7900 148 5338 6097 7902
+ 1 146
= 7896 7904
refl 7895
law 7906
subst 7905 342 5 6157 7907
subst 7897 7898 7766 7903 7908
spec 6265 5 6266
subst 7894 7895 7766 7909 7910
= 7424 6707
refl 7433
law 7913
subst 7912 246 5507 5733 7914
subst 7891 7892 7766 7911 7915
refl 7888
law 7917
subst 7890 7433 7766 7916 7918
* 1 7424
= 7578 7920
refl 7572
law 7922
subst 7921 168 7303 7752 7923
subst 7580 7888 7767 7919 7924
subst 7580 7767 7591 7887 7925
subst 7580 7591 7582 7765 7926
subst 7580 7582 1854 7588 7927
subst 7579 7572 1854 7928 7923
* 3591 1
= 7930 7451
= 1 7575
= 7575 1
* 475 246
* 7934 1854
* 512 223
* 7936 3591
* 1 3591
= 7937 7938
* 512 1
= 7940 7509
spec 66 475 1099
spec 7941 246 7942
refl 7935
law 7944
subst 7939 7934 1854 7943 7945
= 1 7937
* 7936 1
* 512 234
= 7948 7949
* 915 5
* 7951 1
* 915 59
= 7952 7953
all 7954
spec 86 475 1099
spec 7955 246 7956
spec 7950 1854 7957
subst 7947 7935 7573 7958 7945
subst 7933 7935 7391 7946 7959
refl 7573
law 7961
subst 7932 7573 7391 7960 7962
refl 7392
law 7964
subst 7931 7391 7573 7963 7965
subst 7577 1854 7572 7929 7966
* 7424 1
* 2545 7968
* 7578 7940
= 7969 7970
* 2591 59
* 915 1
* 231 7973
= 7972 7974
all 7975
* 226 17
* 7977 59
* 520 70
= 7978 7979
all 7980
all 7981
spec 684 168 1099
spec 7982 475 7983
spec 7976 7433 7984
spec 7971 7434 7985
subst 7571 7574 7392 7967 7986
refl 7455
law 7988
subst 7570 7455 7392 7987 7989
refl 7449
law 7991
subst 7569 7392 7455 7990 7992
subst 7454 7457 7440 7567 7993
+ 7446 1
= 7447 7995
refl 7445
law 7997
subst 7996 7390 7393 1099 7998
subst 7448 7449 7440 7994 7999
+ 7426 1
* 3592 8001
+ 7446 7545
= 8002 8003
* 7414 8
+ 7415 7551
= 8005 8006
all 8007
spec 74 1855 1099
spec 8008 7435 8009
spec 8004 1 8010
subst 7443 7445 7440 8000 8011
mp 7441 7442 8012
intro 8013
mp 7432 7437 8014
intro 8015
mp 7423 1099 8016
intro 8017
gen 8018
mp 7396 7412 8019
intro 8020
dne 8021
mp 7389 1099 8022
intro 8023
gen 8024
mp 7282 7380 8025
intro 8026
dne 8027
mp 7279 1099 8028
intro 8029
gen 8030
mp 218 1099 8031
intro 8032
dne 8033
intro 8034
intro 8035
intro 8036
intro 8037
gen 8038
gen 8039
gen 8040
gen 8041
mp 726 7269 8042
intro 8043
* 5333 69
= 8045 1
* 112 83
* 112 69
* 127 8048
= 8049 1
* 112 5668
* 146 148
= 1 8052
spec 7650 70 7651
refl 680
law 8055
subst 8053 680 8051 8054 8056
= 8049 5209
= 8048 1
* 17 148
= 1 8060
= 8060 1
= 8060 70
refl 5668
law 8064
subst 8063 70 6707 6831 8065
subst 8062 7212 7075 7233 8066
subst 8061 5668 7075 8067 8065
* 17 64
= 7620 1
* 1 69
= 7629 59
refl 8071
law 8073
subst 8072 69 5362 6980 8074
* 6707 5
spec 6823 5 6824
* 70 5
= 7641 6707
refl 8078
law 8080
subst 8079 70 6707 6831 8081
= 1 7641
spec 6806 5 6836
subst 8083 8078 8069 8084 8081
subst 8070 8078 8076 8082 8085
subst 8070 8076 8071 8077 8086
subst 8070 8071 7075 8075 8087
= 8048 622
refl 83
law 8090
subst 8089 59 64 6799 8091
subst 8059 8069 7075 8088 8092
subst 8059 7075 5668 8068 8093
refl 8047
law 8095
subst 8058 83 5668 8094 8096
subst 8050 8051 680 8057 8097
spec 6071 59 6074
subst 8046 8047 680 8098 8099
gen 8100
gen 8101
gen 8102
gen 8103
mp 685 8044 8104
intro 8105
spec 667 1 1099
mp 613 8107 1099
* 168 1
* 17 6704
s 8110
= 8109 8111
imp 8112 89
all 8113
imp 8114 89
s 59
* 6 8116
= 8117 671
spec 8113 8116 1099
s 64
* 193 8120
* 1 1
* 1 8122
s 8123
= 8121 8124
subst 373 5 193 1099 2192
* 6 5
s 8127
* 380 8128
= 8129 1
+ 8122 8123
+ 8122 8131
+ 8122 8132
+ 1 8133
+ 1 8134
+ 1 8135
+ 51 8136
+ 51 8137
* 193 193
* 193 8139
s 8140
* 6 6
* 6 8142
s 8143
= 1 8144
= 8144 1
+ 8137 51
+ 669 670
+ 669 8148
+ 669 8149
+ 5 8150
+ 5 8151
+ 5 8152
+ 51 8153
+ 8154 51
= 8155 1
+ 8136 51
+ 51 8157
+ 8153 51
+ 51 8159
= 8160 341
= 8159 1
+ 51 8135
+ 1 8163
spec 6200 8135 6202
+ 8135 51
+ 1 8166
+ 8152 51
+ 5 8168
= 8169 8
= 8168 1
+ 51 8134
+ 1 8172
spec 6200 8134 6202
+ 8134 51
+ 1 8175
+ 8151 51
+ 5 8177
= 8178 8
= 8177 1
+ 51 8133
+ 1 8181
spec 6200 8133 6202
+ 8133 51
+ 1 8184
+ 8150 51
+ 5 8186
= 8187 8
= 8186 1
+ 51 8132
+ 8122 8190
+ 669 341
+ 669 1
+ 51 8193
= 8192 8194
+ 6704 8
+ 6704 1
+ 5 8197
= 8196 8198
all 8199
spec 34 8122 1099
spec 8200 51 8201
spec 8195 8132 8202
+ 8132 51
+ 8122 8204
+ 8149 51
+ 669 8206
= 8207 8193
= 8206 1
+ 51 8131
+ 8122 8210
spec 8195 8131 8202
+ 8131 51
+ 8122 8213
+ 8148 51
+ 669 8215
= 8216 8193
= 8215 1
+ 51 8123
+ 8122 8219
spec 8195 8123 8202
+ 8123 51
+ 8122 8222
+ 670 51
+ 669 8224
= 8225 8193
+ 670 1
+ 1 670
= 8227 8228
spec 15 8123 1099
spec 8229 51 8230
refl 8223
law 8232
subst 8226 8222 8219 8231 8233
+ 8148 1
+ 669 8227
= 8235 8236
+ 6704 5
+ 8238 1
= 8239 8196
all 8240
spec 23 8122 1099
spec 8241 8123 8242
spec 8237 51 8243
subst 8218 8223 8220 8234 8244
subst 8218 8220 8210 8221 8245
refl 8214
law 8247
subst 8217 8213 8210 8246 8248
+ 8149 1
+ 669 8235
= 8250 8251
spec 8241 8131 8242
spec 8252 51 8253
subst 8209 8214 8211 8249 8254
subst 8209 8211 8190 8212 8255
refl 8205
law 8257
subst 8208 8204 8190 8256 8258
+ 8150 1
+ 669 8250
= 8260 8261
spec 8241 8132 8242
spec 8262 51 8263
subst 8189 8205 8191 8259 8264
subst 8189 8191 8181 8203 8265
refl 8185
law 8267
subst 8188 8184 8181 8266 8268
+ 8151 1
+ 5 8260
= 8270 8271
spec 22 8133 4643
spec 8272 51 8273
subst 8180 8185 8182 8269 8274
subst 8180 8182 8172 8183 8275
refl 8176
law 8277
subst 8179 8175 8172 8276 8278
+ 8152 1
+ 5 8270
= 8280 8281
spec 22 8134 4643
spec 8282 51 8283
subst 8171 8176 8173 8279 8284
subst 8171 8173 8163 8174 8285
refl 8167
law 8287
subst 8170 8166 8163 8286 8288
+ 8153 1
+ 5 8280
= 8290 8291
spec 22 8135 4643
spec 8292 51 8293
subst 8162 8167 8164 8289 8294
subst 8162 8164 8137 8165 8295
refl 8158
law 8297
subst 8161 8157 8137 8296 8298
+ 8154 1
+ 51 8290
= 8300 8301
spec 6754 8136 6755
spec 8302 51 8303
subst 8156 8158 8138 8299 8304
s 8137
= 1 8155
+ 8137 0
s 8308
+ 8154 0
s 8310
= 8311 193
add0 8137
law 8313
refl 8309
law 8315
subst 8312 8308 8137 8314 8316
addS 8137 0
law 8318
subst 8156 8309 8306 8317 8319
refl 8147
law 8321
subst 8307 8147 8306 8320 8322
= 8144 193
= 8143 1
+ 1 8122
+ 1 8326
+ 51 8327
* 341 8328
+ 5 669
+ 5 8330
+ 51 8331
* 4863 8332
= 8333 1
+ 1 8132
+ 8328 8335
+ 5 8149
+ 8332 8337
= 8338 1
+ 8327 8335
+ 51 8340
+ 8331 8337
+ 51 8342
= 8343 341
= 8342 1
+ 8326 8335
+ 1 8346
+ 8330 8337
+ 5 8348
= 8349 8
= 8348 1
+ 8122 8335
+ 1 8352
+ 669 8337
+ 5 8354
= 8355 8
+ 669 8
+ 5 8193
= 8357 8358
spec 8200 1 8201
spec 8359 8132 8360
refl 8353
law 8362
subst 8356 8352 8134 8361 8363
+ 8330 1
= 8365 8358
spec 22 8122 4643
spec 8366 8335 8367
subst 8351 8353 8135 8364 8368
refl 8347
law 8370
subst 8350 8346 8135 8369 8371
+ 8331 1
+ 5 8365
= 8373 8374
spec 22 8326 4643
spec 8375 8335 8376
subst 8345 8347 8136 8372 8377
refl 8341
law 8379
subst 8344 8340 8136 8378 8380
+ 8332 1
+ 51 8373
= 8382 8383
spec 6754 8327 6755
spec 8384 8335 8385
subst 8339 8341 8137 8381 8386
* 51 8328
* 1 8328
+ 8388 8389
* 51 8332
* 5 8332
+ 8391 8392
= 8393 1
+ 8328 8389
+ 8332 8392
= 8396 8382
= 8392 1
* 1 8327
+ 52 8399
* 5 8331
+ 4695 8401
= 8402 1
+ 1 8399
+ 5 8401
= 8405 8
= 8401 1
* 1 8326
+ 8122 8408
* 5 8330
+ 669 8410
= 8411 8193
* 5 8
+ 669 59
= 8413 8414
spec 73 1 4749
spec 8415 8122 8416
refl 8409
law 8418
subst 8412 8408 8131 8417 8419
spec 8415 8326 8416
subst 8407 8409 8132 8420 8421
refl 8404
law 8423
subst 8406 8399 8132 8422 8424
+ 1 8401
= 8402 8426
refl 8400
law 8428
subst 8427 52 1 4757 8429
subst 8403 8404 8335 8425 8430
spec 4764 8327 4765
subst 8398 8400 8335 8431 8432
refl 8395
law 8434
subst 8397 8389 8335 8433 8435
+ 1 8392
= 8393 8437
= 8391 1
* 51 8327
+ 6879 8440
* 51 8331
+ 6879 8442
= 8443 1
+ 51 8440
+ 51 8442
= 8446 341
= 8442 1
* 51 8326
+ 55 8449
* 51 8330
+ 342 8451
= 8452 1
+ 1 8449
+ 5 8451
= 8455 8
= 8451 1
* 51 8122
+ 55 8458
* 51 669
+ 342 8460
= 8461 1
+ 1 8458
+ 5 8460
= 8464 8
spec 56 8122 1099
refl 8463
law 8467
subst 8465 8458 8122 8466 8468
+ 1 8460
= 8461 8470
refl 8459
law 8472
subst 8471 55 1 5268 8473
subst 8462 8463 8326 8469 8474
spec 6168 1 6169
spec 6167 8122 8476
subst 8457 8459 8326 8475 8477
refl 8454
law 8479
subst 8456 8449 8326 8478 8480
+ 1 8451
= 8452 8482
refl 8450
law 8484
subst 8483 55 1 5268 8485
subst 8453 8454 8327 8481 8486
spec 6167 8326 8476
subst 8448 8450 8327 8487 8488
refl 8445
law 8490
subst 8447 8440 8327 8489 8491
+ 1 8442
= 8443 8493
refl 8441
law 8495
subst 8494 6879 51 6894 8496
subst 8444 8445 8328 8492 8497
spec 6901 8327 6902
subst 8439 8441 8328 8498 8499
refl 8390
law 8501
subst 8438 8388 8328 8500 8502
subst 8394 8395 8336 8436 8503
spec 4867 1 4868
spec 4866 8328 8505
subst 8334 8390 8336 8504 8506
subst 8334 8336 8137 8387 8507
* 341 8139
* 4863 8142
= 8510 4864
= 8142 1
* 341 341
* 4863 4863
= 8514 1
+ 341 8326
spec 6753 8326 7347
* 1 341
+ 6899 8518
* 51 4863
* 5 4863
+ 8520 8521
= 8522 1
+ 341 8518
+ 4863 8521
= 8525 6752
= 8521 1
+ 52 8122
+ 4695 669
+ 1 669
= 8529 8530
refl 8528
law 8532
subst 8531 52 1 4757 8533
spec 4764 1 4765
subst 8527 8528 8326 8534 8535
refl 8524
law 8537
subst 8526 8518 8326 8536 8538
+ 1 8521
= 8522 8540
= 8520 1
+ 6879 342
= 8543 1
+ 51 55
+ 51 342
= 8546 341
refl 8545
law 8548
subst 8547 55 1 5268 8549
+ 1 342
= 8543 8551
refl 6900
law 8553
subst 8552 6879 51 6894 8554
subst 8544 8545 341 8550 8555
spec 6901 1 6902
subst 8542 6900 341 8556 8557
refl 8519
law 8559
subst 8541 6899 341 8558 8560
subst 8523 8524 8516 8539 8561
spec 4866 341 8505
subst 8515 8519 8516 8562 8563
subst 8515 8516 8328 8517 8564
* 341 193
* 4863 6
= 8567 4864
refl 8566
law 8569
subst 8568 193 341 7369 8570
* 1 6
= 8142 8572
refl 8139
law 8574
subst 8573 193 341 7369 8575
subst 8512 8566 8513 8571 8576
subst 8512 8513 8328 8565 8577
refl 8509
law 8579
subst 8511 8139 8328 8578 8580
* 1 8142
= 8143 8582
refl 8140
law 8584
subst 8583 193 341 7369 8585
subst 8325 8509 8329 8581 8586
subst 8325 8329 8137 8508 8587
refl 8141
law 8589
subst 8324 8140 8137 8588 8590
subst 8146 8306 8147 8323 8591
subst 8146 8147 8138 8305 8592
subst 8145 8141 8138 8593 8590
+ 51 341
+ 51 8326
* 8595 8596
+ 51 4863
+ 51 8330
* 8598 8599
= 8600 1
+ 1 8335
+ 51 8602
+ 8596 8603
+ 5 8337
+ 51 8605
+ 8599 8606
= 8607 1
+ 8326 8603
+ 51 8609
+ 8330 8606
+ 51 8611
= 8612 341
= 8611 1
+ 8122 8603
+ 1 8615
+ 669 8606
+ 5 8617
= 8618 8
= 8617 1
+ 8122 8602
+ 51 8621
+ 669 8605
+ 51 8623
= 8624 341
= 8623 1
spec 8359 8335 8360
subst 8626 8353 8135 8364 8627
refl 8622
law 8629
subst 8625 8621 8135 8628 8630
spec 8195 8602 8202
subst 8620 8622 8163 8631 8632
refl 8616
law 8634
subst 8619 8615 8163 8633 8635
spec 8366 8603 8367
subst 8614 8616 8164 8636 8637
subst 8614 8164 8137 8165 8638
refl 8610
law 8640
subst 8613 8609 8137 8639 8641
+ 8599 1
+ 51 8365
= 8643 8644
spec 6754 8326 6755
spec 8645 8603 8646
subst 8608 8610 8138 8642 8647
* 51 8596
* 341 8596
+ 8649 8650
* 51 8599
* 4863 8599
+ 8652 8653
= 8654 1
+ 8596 8650
+ 8599 8653
= 8657 8643
= 8653 1
+ 1 8131
+ 8596 8660
+ 5 8148
+ 8599 8662
= 8663 1
+ 8326 8660
+ 51 8665
+ 8330 8662
+ 51 8667
= 8668 341
= 8667 1
+ 8122 8660
+ 1 8671
+ 669 8662
+ 5 8673
= 8674 8
spec 8359 8131 8360
refl 8672
law 8677
subst 8675 8671 8335 8676 8678
spec 8366 8660 8367
subst 8670 8672 8602 8679 8680
refl 8666
law 8682
subst 8669 8665 8602 8681 8683
spec 8645 8660 8646
subst 8664 8666 8603 8684 8685
* 1 8596
+ 8649 8687
* 5 8599
+ 8652 8689
= 8690 1
+ 8596 8687
+ 8599 8689
= 8693 8643
= 8689 1
+ 52 8408
+ 4695 8410
= 8697 1
+ 1 8408
+ 5 8410
= 8700 8
refl 8699
law 8702
subst 8701 8408 8131 8417 8703
+ 1 8410
= 8697 8705
refl 8696
law 8707
subst 8706 52 1 4757 8708
subst 8698 8699 8660 8704 8709
spec 4764 8326 4765
subst 8695 8696 8660 8710 8711
refl 8692
law 8713
subst 8694 8687 8660 8712 8714
+ 1 8689
= 8690 8716
= 8652 1
+ 6879 8449
+ 6879 8451
= 8720 1
+ 51 8449
+ 51 8451
= 8723 341
refl 8722
law 8725
subst 8724 8449 8326 8478 8726
= 8720 8482
refl 8719
law 8729
subst 8728 6879 51 6894 8730
subst 8721 8722 8596 8727 8731
spec 6901 8326 6902
subst 8718 8719 8596 8732 8733
refl 8688
law 8735
subst 8717 8649 8596 8734 8736
subst 8691 8692 8661 8715 8737
spec 4866 8596 8505
subst 8659 8688 8661 8738 8739
subst 8659 8661 8603 8686 8740
refl 8656
law 8742
subst 8658 8650 8603 8741 8743
+ 1 8653
= 8654 8745
refl 8651
law 8747
subst 8746 8649 8596 8734 8748
subst 8655 8656 8604 8744 8749
* 8598 1
+ 55 4864
= 8751 8752
spec 4867 341 4868
spec 8753 8596 8754
subst 8601 8651 8604 8750 8755
subst 8601 8604 8138 8648 8756
* 193 1
s 8758
* 8595 8759
* 8598 8128
= 8761 8751
= 8128 1
+ 8326 51
+ 8330 51
= 8765 1
+ 51 8122
+ 1 8767
spec 6200 8122 6202
+ 8122 51
+ 1 8770
+ 669 51
+ 5 8772
= 8773 8
= 8193 8530
spec 15 8122 1099
spec 8775 51 8776
refl 8771
law 8778
subst 8774 8770 8767 8777 8779
spec 8366 51 8367
subst 8766 8771 8768 8780 8781
subst 8766 8768 8596 8769 8782
s 8326
= 1 8765
+ 8326 0
s 8786
+ 8330 0
s 8788
= 8789 193
add0 8326
law 8791
refl 8787
law 8793
subst 8790 8786 8326 8792 8794
addS 8326 0
law 8796
subst 8766 8787 8784 8795 8797
refl 8764
law 8799
subst 8785 8764 8784 8798 8800
= 8128 193
= 8127 1
* 341 1
* 4863 5
= 8805 1
+ 55 8122
+ 342 669
= 8808 8530
refl 8807
law 8810
subst 8809 55 1 5268 8811
spec 4866 1 8505
subst 8806 8807 8326 8812 8813
= 8127 64
refl 8758
law 8816
subst 8815 193 341 7369 8817
subst 8803 8804 8326 8814 8818
refl 8759
law 8820
subst 8802 8758 8326 8819 8821
subst 8763 8784 8764 8801 8822
subst 8763 8764 8596 8783 8823
refl 8760
law 8825
subst 8762 8759 8596 8824 8826
* 1 8128
= 8129 8828
s 193
= 380 1
+ 341 51
+ 4863 51
= 8833 1
+ 51 7351
+ 51 7319
= 8836 341
refl 8835
law 8838
subst 8837 7351 341 7353 8839
spec 6753 51 7347
subst 8834 8835 8595 8840 8841
s 341
= 1 8833
+ 341 0
s 8845
+ 4863 0
s 8847
= 8848 193
add0 341
law 8850
refl 8846
law 8852
subst 8849 8845 341 8851 8853
addS 341 0
law 8855
subst 8834 8846 8843 8854 8856
refl 8832
law 8858
subst 8844 8832 8843 8857 8859
= 380 193
refl 8830
law 8862
subst 8861 193 341 7369 8863
subst 8831 8843 8832 8860 8864
subst 8831 8832 8595 8842 8865
* 8830 8759
refl 8867
law 8868
subst 8829 8830 8595 8866 8869
subst 8130 8760 8597 8827 8870
subst 8130 8597 8138 8757 8871
subst 8130 8138 8141 8594 8872
subst 8125 193 5 8126 8873
mp 8118 8119 8874
intro 8875
mp 8115 1099 8876
intro 8877
gen 8878
mp 196 8108 8879
intro 8880
dne 8881
intro 8882
gen 8883
mp 677 8106 8884
intro 8885
spec 198 1 1099
= 0 1
imp 8888 89
imp 613 8889
spec 189 0 1099
spec 8890 1 8891
mp 613 8892 1099
subst 2151 1 0 1099 6601
mp 8888 8893 8894
intro 8895
mp 192 8887 8896
intro 8897
gen 8898
mp 668 8886 8899
intro 8900
= 8 246
imp 8902 89
all 8903
imp 8904 89
imp 8905 652
imp 613 8906
all 8907
imp 8908 656
imp 8909 89
imp 8910 89
imp 613 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 664 8916
all 8917
= 8 0
imp 8919 89
all 8920
imp 8921 89
imp 8922 652
imp 613 8923
all 8924
imp 8925 200
imp 8926 89
imp 8927 89
imp 613 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
ind 664
= 59 168
imp 8935 89
all 8936
imp 8937 89
imp 8922 8938
imp 613 8939
all 8940
imp 102 89
imp 8941 8942
imp 8943 89
imp 8944 89
imp 450 8945
imp 8946 89
spec 8931 193 1099
mp 450 1099 7284
= 341 0
imp 8950 89
all 8951
imp 8952 89
spec 181 0 1099
imp 108 613
imp 609 8955
all 8956
spec 125 51 1099
spec 8957 1 8958
spec 8956 0 8959
mp 613 8960 1099
mp 8922 8961 1099
mp 8953 8954 8962
intro 8963
dne 8964
intro 8965
intro 8966
gen 8967
mp 8941 1099 8968
mp 102 8969 3967
intro 8970
mp 8944 8949 8971
intro 8972
mp 8947 8948 8973
intro 8974
mp 8933 8934 8975
= 8 223
imp 8977 89
all 8978
imp 8979 89
imp 8980 652
imp 613 8981
all 8982
imp 861 89
imp 8983 8984
imp 8985 89
imp 8986 89
imp 613 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
* 5 168
= 341 8993
imp 8994 89
all 8995
imp 8996 89
* 17 246
= 59 8998
imp 8999 89
all 9000
imp 9001 89
imp 8905 9002
imp 613 9003
all 9004
= 113 8993
imp 9006 89
all 9007
imp 9008 89
imp 9009 89
imp 9005 9010
imp 9011 89
imp 9012 89
imp 8997 9013
imp 9014 89
spec 8990 8572 1099
= 341 168
imp 9017 89
all 9018
imp 9019 89
spec 620 1 1099
spec 619 6 9021
mp 613 9022 1099
spec 450 5 1099
mp 9020 9023 9024
mp 8997 1099 9025
= 1 168
imp 9027 89
= 70 112
imp 9029 89
all 9030
imp 9031 89
= 70 148
imp 9033 89
all 9034
imp 9035 89
imp 9032 9036
spec 633 1 1099
spec 632 5 9038
spec 9037 168 9039
imp 693 370
imp 613 9041
spec 9042 1 1099
mp 613 9043 1099
spec 635 17 6584
spec 209 168 6582
mp 8905 9046 1099
mp 9028 9047 1099
mp 263 9045 9048
mp 648 9044 9049
mp 652 9040 9050
mp 9002 1099 9051
intro 9052
= 64 8993
spec 9000 5 1099
= 6707 8998
subst 2151 1 168 1099 6601
* 1 246
= 251 9058
spec 66 168 1099
spec 9059 5 9060
subst 9056 168 1 9057 9061
mp 9054 9055 9062
intro 9063
mp 9002 1099 9064
intro 9065
mp 9028 9053 9066
intro 9067
dne 9068
intro 9069
intro 9070
gen 9071
mp 9005 1099 9072
= 8 8993
imp 9074 89
all 9075
imp 9076 89
spec 3119 1 3120
spec 4147 8572 9078
mp 121 9079 1099
spec 643 1 1099
spec 642 6 9081
mp 9020 9082 9024
mp 9077 9080 9083
mp 9009 9073 9084
intro 9085
mp 9012 9026 9086
intro 9087
mp 9015 9016 9088
intro 9089
intro 9090
mp 121 1099 1099
intro 9092
intro 9093
mp 657 1099 9094
intro 9095
dne 9096
mp 121 9091 9097
intro 9098
mp 655 1099 1099
intro 9100
intro 9101
mp 657 1099 9102
intro 9103
dne 9104
mp 655 9099 9105
intro 9106
mp 658 1099 1099
intro 9108
intro 9109
mp 660 1099 9110
intro 9111
dne 9112
mp 658 9107 9113
intro 9114
mp 660 1099 3301
intro 9116
dne 9117
mp 613 9115 9118
intro 9119
mp 661 9120 1099
mp 8992 1099 9121
intro 9122
gen 9123
mp 663 1099 9124
intro 9125
dne 9126
intro 9127
gen 9128
mp 8918 8976 9129
gen 9130
mp 666 8901 9131
intro 9132
+ 4698 1
= 9134 69
imp 9135 89
all 9136
imp 9137 89
= 25 4698
imp 9139 89
all 9140
imp 9141 89
= 113 5552
imp 9143 89
all 9144
imp 9145 89
+ 5552 1
= 9147 5
imp 9148 89
all 9149
imp 9150 89
imp 9151 121
imp 9146 9152
spec 4148 4695 4149
spec 9153 59 9154
= 5 4695
imp 2132 121
spec 110 5 1099
spec 9157 4695 9158
= 1 4698
refl 4695
law 9161
subst 9160 4695 5 4721 9162
mp 9156 9159 9163
mp 9142 9155 9164
= 9147 148
imp 9166 89
all 9167
imp 9168 89
imp 613 9169
imp 6391 9170
= 147 5563
imp 9172 89
all 9173
imp 9174 89
imp 108 9175
imp 4198 9176
all 9177
= 2835 112
imp 9179 89
all 9180
imp 9181 89
* 225 17
+ 9183 1
= 9184 148
imp 9185 89
all 9186
imp 9187 89
imp 108 9188
imp 9182 9189
all 9190
all 9191
spec 157 5 1099
spec 9192 5 9193
spec 9178 51 9194
spec 9171 1 9195
mp 3336 9196 3338
mp 613 9197 1099
mp 9138 9165 9198
intro 9199
gen 9200
gen 9201
mp 644 9133 9202
intro 9203
+ 7321 1
= 9205 7319
imp 9206 89
all 9207
imp 9208 89
= 5430 18
imp 9210 89
all 9211
imp 9212 89
imp 9213 4145
all 9214
spec 166 5 1099
spec 9215 1 9216
spec 164 51 9217
= 169 7319
imp 9219 89
all 9220
imp 9221 89
= 9205 168
imp 9223 89
all 9224
imp 9225 89
+ 5715 1
= 9227 246
imp 9228 89
all 9229
imp 9230 89
= 9227 5
imp 9232 89
all 9233
imp 9234 89
imp 1344 9235
imp 9231 9236
+ 4876 1
= 9238 17
imp 9239 89
all 9240
imp 9241 89
= 9238 5
imp 9243 89
all 9244
imp 9245 89
imp 108 9246
imp 9242 9247
all 9248
spec 125 7319 1099
spec 9249 6 9250
spec 9237 7351 9251
= 7319 6
imp 7323 9235
spec 110 7319 1099
spec 9254 6 9255
refl 6
law 9257
subst 9027 6 4863 7340 9258
subst 7323 4863 6 9259 7320
mp 9253 9256 9260
mp 9226 9252 9261
= 7 7319
imp 9263 89
all 9264
imp 9265 89
= 420 168
imp 9267 89
all 9268
imp 9269 89
imp 186 1344
imp 9270 9271
spec 1357 193 1358
spec 9272 7351 9273
mp 173 9274 1099
= 193 7351
imp 7350 186
spec 110 193 1099
spec 9277 7351 9278
subst 7354 7351 341 7353 7367
subst 7350 341 7351 9280 7369
mp 9276 9279 9281
mp 9266 9275 9282
mp 9222 9262 9283
mp 9209 9218 9284
intro 9285
gen 9286
gen 9287
mp 637 9204 9288
intro 9289
= 5209 678
imp 9291 89
all 9292
imp 9293 89
* 112 64
= 9295 69
spec 9292 64 1099
* 127 5362
= 9298 1
* 622 5
* 5563 17
= 9301 6707
refl 9300
law 9303
subst 9302 622 17 1099 9304
= 1 9301
spec 6072 1 6073
spec 5598 5 9307
subst 9306 9300 9295 9308 9304
subst 9299 9300 69 9305 9309
mp 9296 9297 9310
intro 9311
mp 9294 1099 9312
intro 9313
gen 9314
mp 625 1099 9315
intro 9316
dne 9317
intro 9318
gen 9319
gen 9320
gen 9321
mp 634 9290 9322
intro 9323
+ 6879 1
= 9325 69
imp 9326 89
all 9327
imp 9328 89
= 341 6879
imp 9330 89
all 9331
imp 9332 89
= 9325 5
imp 9334 89
all 9335
imp 9336 89
imp 9337 613
imp 9333 9338
spec 8957 6879 8958
spec 9339 59 9340
= 51 6879
= 51 1
imp 9343 613
spec 110 51 1099
spec 9344 6879 9345
= 1 6879
refl 6879
law 9348
subst 9347 6879 51 6894 9349
mp 9342 9346 9350
mp 9333 9341 9351
= 9325 148
imp 9353 89
all 9354
imp 9355 89
imp 613 9356
imp 799 9357
= 4217 5563
imp 9359 89
all 9360
imp 9361 89
imp 108 9362
imp 689 9363
all 9364
spec 4232 5 4233
spec 9365 51 9366
spec 9358 1 9367
mp 609 9368 1099
mp 613 9369 1099
mp 9329 9352 9370
intro 9371
intro 9372
gen 9373
gen 9374
mp 621 9324 9375
intro 9376
= 420 1392
imp 9378 89
all 9379
imp 9380 89
+ 1397 112
= 17 9382
imp 9383 89
all 9384
imp 9385 89
imp 9386 89
imp 9381 9387
imp 9388 89
imp 9389 89
imp 1389 9390
imp 9391 89
imp 9392 89
imp 356 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9398 89
all 9399
imp 9400 89
imp 9401 104
imp 1417 9402
all 9403
all 9404
imp 604 9405
all 9406
= 224 343
imp 9408 89
all 9409
imp 9410 89
+ 348 127
= 17 9412
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
imp 9411 9417
imp 9418 89
imp 9419 89
imp 419 9420
imp 9421 89
imp 9422 89
imp 356 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 9428 89
all 9429
imp 9430 89
imp 444 104
imp 9431 9432
all 9433
all 9434
ind 604
spec 445 1 1099
mp 444 9437 1099
subst 2151 1 0 9438 6601
spec 445 5 1099
mp 9431 9440 1099
subst 2132 0 1 9439 9441
intro 9442
intro 9443
gen 9444
gen 9445
mp 9435 9436 9446
imp 1761 416
all 9448
all 9449
= 420 2939
imp 9451 89
all 9452
imp 9453 89
+ 2944 112
= 17 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 9454 9460
imp 9461 89
imp 9462 89
imp 9450 9463
imp 9464 89
imp 9465 89
imp 356 9466
imp 9467 89
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
all 9472
imp 9473 89
= 362 127
imp 9475 89
all 9476
imp 9477 89
imp 372 6538
imp 697 9479
all 9480
imp 9481 89
imp 9478 9482
imp 9483 89
= 17 193
imp 9484 9485
imp 9484 89
imp 9487 2132
imp 9488 89
imp 9486 9489
imp 9490 89
imp 9491 89
imp 9474 9492
imp 9493 89
imp 9494 89
all 9495
= 420 1429
imp 9497 89
all 9498
imp 9499 89
+ 1434 112
= 17 9501
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9500 9506
imp 9507 89
imp 9508 89
imp 1425 9509
imp 9510 89
imp 9511 89
imp 356 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 3153 416
all 9521
all 9522
= 420 3136
imp 9524 89
all 9525
imp 9526 89
+ 3141 112
= 17 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 9527 9533
imp 9534 89
imp 9535 89
imp 9523 9536
imp 9537 89
imp 9538 89
imp 356 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
= 362 225
imp 9548 89
all 9549
imp 9550 89
imp 372 3997
imp 3440 9552
all 9553
imp 9554 89
imp 9551 9555
imp 9556 89
imp 9557 194
imp 9557 89
imp 9559 104
imp 9560 89
imp 9558 9561
imp 9562 89
imp 9563 89
imp 9547 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
imp 9520 9569
spec 575 17 1099
spec 9570 5 9571
mp 1417 9572 1099
imp 9557 9485
imp 9559 2132
imp 9575 89
imp 9574 9576
imp 9577 89
imp 9578 89
imp 9547 9579
imp 9580 89
imp 9581 89
all 9582
= 224 1429
imp 9584 89
all 9585
imp 9586 89
+ 1434 127
= 17 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
imp 9595 89
imp 1425 9596
imp 9597 89
imp 9598 89
imp 356 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 1495 89
imp 1542 9608
imp 9609 89
imp 9610 89
imp 356 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 1891 416
all 9620
all 9621
* 1418 5
s 9623
= 420 9624
imp 9625 89
all 9626
imp 9627 89
* 1 9624
+ 9629 112
= 17 9630
imp 9631 89
all 9632
imp 9633 89
imp 9634 89
imp 9628 9635
imp 9636 89
imp 9637 89
imp 9622 9638
imp 9639 89
imp 9640 89
imp 356 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 1620 194
imp 1635 104
imp 9651 89
imp 9650 9652
imp 9653 89
imp 9654 89
imp 9649 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
imp 9619 9660
spec 575 112 1099
spec 9661 5 9662
mp 9607 9663 1099
= 112 17
mp 9575 1099 1099
intro 9666
intro 9667
mp 9577 1099 9668
intro 9669
dne 9670
mp 9559 9671 1099
subst 555 17 1 9672 4518
= 224 3136
imp 9674 89
all 9675
imp 9676 89
+ 3141 127
= 17 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9677 9683
imp 9684 89
imp 9685 89
imp 9523 9686
imp 9687 89
imp 9688 89
imp 356 9689
imp 9690 89
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
all 9695
imp 9696 89
= 1426 9624
imp 9698 89
all 9699
imp 9700 89
+ 9629 225
= 17 9702
imp 9703 89
all 9704
imp 9705 89
imp 9706 89
imp 9701 9707
imp 9708 89
imp 9709 89
imp 9622 9710
imp 9711 89
imp 9712 89
imp 356 9713
imp 9714 89
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 9649 2132
imp 9721 9722
= 169 1931
imp 9724 89
all 9725
imp 9726 89
imp 9727 416
all 9728
all 9729
* 1496 5
s 9731
= 224 9732
imp 9733 89
all 9734
imp 9735 89
* 1 9732
+ 9737 127
= 17 9738
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
imp 9736 9743
imp 9744 89
imp 9745 89
imp 9730 9746
imp 9747 89
imp 9748 89
imp 356 9749
imp 9750 89
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
all 9755
imp 9756 89
= 420 9732
imp 9758 89
all 9759
imp 9760 89
+ 9737 112
= 17 9762
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 9761 9767
imp 9768 89
imp 9769 89
imp 9730 9770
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
imp 9781 104
imp 9757 9782
all 9783
spec 9784 5 1099
spec 9723 1 9785
mp 9697 9786 1099
mp 9547 9787 1099
subst 2132 1 17 9673 9788
= 112 6
imp 9557 9790
= 112 5
imp 9559 9792
imp 9793 89
imp 9791 9794
mp 9793 1099 1099
intro 9796
intro 9797
mp 9795 1099 9798
intro 9799
dne 9800
mp 9559 9801 1099
subst 3798 5 17 9789 9802
mp 9665 1099 9803
intro 9804
mp 9574 1099 1099
intro 9806
intro 9807
mp 9577 1099 9808
intro 9809
dne 9810
mp 9557 9811 1099
subst 555 17 193 9812 4518
= 168 193
subst 9814 5 1 9788 9258
subst 7318 193 17 9813 9815
mp 9791 1099 1099
intro 9817
intro 9818
mp 9795 1099 9819
intro 9820
dne 9821
mp 9557 9822 1099
subst 3798 6 17 9816 9823
mp 9665 1099 9824
intro 9825
mp 9559 9805 9826
intro 9827
dne 9828
intro 9829
mp 9578 1099 1099
intro 9831
intro 9832
mp 9580 1099 9833
intro 9834
dne 9835
mp 9578 9830 9836
intro 9837
mp 9547 1099 1099
intro 9839
intro 9840
mp 9580 1099 9841
intro 9842
dne 9843
mp 9547 9838 9844
intro 9845
mp 9581 9846 1099
mp 9665 1099 9847
intro 9848
gen 9849
mp 9583 9664 9850
intro 9851
dne 9852
intro 9853
mp 9491 1099 1099
intro 9855
intro 9856
mp 9493 1099 9857
intro 9858
dne 9859
mp 9491 9854 9860
intro 9861
mp 9474 1099 1099
intro 9863
intro 9864
mp 9493 1099 9865
intro 9866
dne 9867
mp 9474 9862 9868
intro 9869
mp 9494 9870 1099
mp 37 1099 9871
intro 9872
gen 9873
mp 9496 9573 9874
intro 9875
dne 9876
intro 9877
intro 9878
gen 9879
gen 9880
intro 9881
gen 9882
mp 9407 9447 9883
mp 605 9377 9884
intro 9885
imp 9496 89
= 112 193
imp 9557 9888
= 112 1
imp 9559 9890
imp 9891 89
imp 9889 9892
imp 9893 89
imp 9894 89
imp 9547 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
s 7977
= 7 9901
imp 9902 89
all 9903
imp 9904 89
* 1 9901
+ 9906 5
= 112 9907
imp 9908 89
all 9909
imp 9910 89
imp 9911 89
imp 9905 9912
imp 9913 89
imp 9914 89
all 9915
imp 1653 89
all 9917
imp 9918 89
all 9919
spec 473 5 1099
spec 9920 1 9921
spec 471 112 9922
= 127 193
imp 1620 9924
imp 1635 3798
imp 9926 89
imp 9925 9927
imp 9928 89
imp 9929 89
imp 9649 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
spec 9933 1 1099
= 127 349
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
imp 347 9941
imp 9942 89
= 475 285
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 283 9948
imp 9949 89
= 475 390
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 388 9955
imp 9956 89
imp 379 9957
= 475 404
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 403 9963
imp 9964 89
imp 399 9965
imp 9966 89
imp 9958 9967
imp 9968 89
imp 9950 9969
imp 1761 9970
all 9971
all 9972
= 169 2939
imp 9974 89
all 9975
imp 9976 89
+ 2944 17
= 127 9978
imp 9979 89
all 9980
imp 9981 89
imp 9982 89
imp 9977 9983
imp 9984 89
imp 9985 89
imp 9973 9986
imp 9987 89
imp 9988 89
imp 9943 9989
imp 9990 89
imp 9991 89
all 9992
imp 9993 89
spec 9545 17 1099
= 341 1734
imp 9996 89
all 9997
imp 9998 89
+ 1739 0
= 112 10000
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 9999 10005
imp 10006 89
* 382 127
s 10008
= 381 10009
imp 10010 89
all 10011
imp 10012 89
* 1 10009
+ 10014 6
= 225 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 10013 10020
imp 10021 89
imp 379 10022
= 7 10009
imp 10024 89
all 10025
imp 10026 89
+ 10014 5
= 225 10028
imp 10029 89
all 10030
imp 10031 89
imp 10032 89
imp 10027 10033
imp 10034 89
imp 399 10035
imp 10036 89
imp 10023 10037
imp 10038 89
imp 972 10039
imp 516 10040
all 10041
all 10042
imp 10043 9915
imp 10044 89
imp 10045 89
imp 10007 10046
imp 10047 89
spec 9992 5 1099
mp 10007 1099 1099
= 420 1418
imp 10051 89
all 10052
imp 10053 89
* 1782 225
s 10055
= 381 10056
imp 10057 89
all 10058
imp 10059 89
* 1 10056
+ 10061 6
= 475 10062
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
imp 10060 10067
imp 10068 89
imp 561 10069
= 7 10056
imp 10071 89
all 10072
imp 10073 89
+ 10061 5
= 475 10075
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
imp 10074 10080
imp 10081 89
imp 563 10082
imp 10083 89
imp 10070 10084
imp 10085 89
imp 2630 10086
imp 10054 10087
* 382 475
s 10089
= 381 10090
imp 10091 89
all 10092
imp 10093 89
* 1 10090
+ 10095 6
= 512 10096
imp 10097 89
all 10098
imp 10099 89
imp 10100 89
imp 10094 10101
imp 10102 89
imp 379 10103
= 7 10090
imp 10105 89
all 10106
imp 10107 89
+ 10095 5
= 512 10109
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
imp 10108 10114
imp 10115 89
imp 399 10116
imp 10117 89
imp 10104 10118
imp 10119 89
imp 828 10120
imp 1500 10121
all 10122
spec 10123 5 1099
spec 10088 1 10124
= 2862 1382
imp 10126 89
all 10127
imp 10128 89
imp 2882 1344
imp 3180 10130
spec 1357 475 1358
spec 10131 476 10132
mp 516 10133 1099
spec 102 475 1099
mp 10129 10134 10135
mp 1386 10125 10136
mp 972 10137 1099
intro 10138
intro 10139
gen 10140
gen 10141
mp 10043 1099 10142
mp 9914 10143 1099
intro 10144
mp 10045 10050 10145
intro 10146
mp 10048 10049 10147
intro 10148
mp 9994 9995 10149
intro 10150
mp 9547 1099 10151
* 1390 17
s 10153
= 381 10154
imp 10155 89
all 10156
imp 10157 89
* 1 10154
+ 10159 6
= 112 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10158 10165
imp 10166 89
= 224 10154
imp 10168 89
all 10169
imp 10170 89
+ 10159 127
= 112 10172
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 10171 10177
imp 10178 89
* 1427 112
s 10180
= 1426 10181
imp 10182 89
all 10183
imp 10184 89
* 1 10181
+ 10186 225
= 127 10187
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 10185 10192
imp 10193 89
= 7 10181
imp 10195 89
all 10196
imp 10197 89
+ 10186 5
= 127 10199
imp 10200 89
all 10201
imp 10202 89
imp 10203 89
imp 10198 10204
imp 10205 89
imp 10206 3798
imp 10194 10207
* 1480 127
s 10209
= 169 10210
imp 10211 89
all 10212
imp 10213 89
* 1 10210
+ 10215 17
= 225 10216
imp 10217 89
all 10218
imp 10219 89
imp 10220 89
imp 10214 10221
imp 10222 89
= 7 10210
imp 10224 89
all 10225
imp 10226 89
+ 10215 5
= 225 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10227 10233
imp 10234 89
imp 10235 104
imp 10223 10236
all 10237
imp 2630 104
imp 2618 10239
all 10240
all 10241
= 512 314
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 312 10247
imp 10248 89
= 512 326
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 325 10254
imp 10255 89
imp 10256 104
imp 10249 10257
all 10258
all 10259
all 10260
spec 339 17 1099
spec 10261 5 10262
spec 10242 223 10263
spec 10238 112 10264
spec 10208 193 10265
mp 10179 10266 1099
imp 9557 10167
= 7 10154
imp 10269 89
all 10270
imp 10271 89
+ 10159 5
= 112 10273
imp 10274 89
all 10275
imp 10276 89
imp 10277 89
imp 10272 10278
imp 10279 89
imp 9559 10280
imp 10281 89
imp 10268 10282
= 1426 226
imp 10284 89
all 10285
imp 10286 89
= 1543 476
imp 10288 89
all 10289
imp 10290 89
* 476 112
s 10292
= 7 10293
imp 10294 89
all 10295
imp 10296 89
* 1 10293
+ 10298 5
= 127 10299
imp 10300 89
all 10301
imp 10302 89
imp 10303 89
imp 10297 10304
imp 10305 89
= 381 10181
imp 10307 89
all 10308
imp 10309 89
+ 10186 6
= 127 10311
imp 10312 89
all 10313
imp 10314 89
imp 10315 89
imp 10310 10316
imp 10317 89
imp 1620 10318
imp 1635 10206
imp 10320 89
imp 10319 10321
imp 10322 89
imp 10306 10323
imp 10291 10324
imp 1386 10040
all 10326
spec 10327 127 1099
spec 10325 1 10328
spec 92 223 1099
mp 10287 10329 10330
mp 9914 10331 1099
mp 10268 1099 1099
intro 10333
intro 10334
mp 10283 10332 10335
intro 10336
dne 10337
mp 9557 10338 1099
mp 10167 10267 10339
intro 10340
mp 9889 1099 10341
spec 10208 1 10265
mp 10179 10343 1099
mp 10281 1099 1099
intro 10345
intro 10346
mp 10283 10332 10347
intro 10348
dne 10349
mp 9559 10350 1099
mp 10280 10344 10351
intro 10352
mp 9891 10342 10353
intro 10354
mp 9894 10152 10355
intro 10356
mp 9897 9936 10357
intro 10358
mp 9935 1099 10359
intro 10360
gen 10361
mp 9916 9923 10362
intro 10363
dne 10364
intro 10365
mp 499 1099 1099
intro 10367
intro 10368
mp 501 1099 10369
intro 10370
dne 10371
mp 499 10366 10372
intro 10373
mp 483 1099 1099
intro 10375
intro 10376
mp 501 1099 10377
intro 10378
dne 10379
mp 483 10374 10380
intro 10381
mp 502 1099 1099
intro 10383
intro 10384
mp 504 1099 10385
intro 10386
dne 10387
mp 502 10382 10388
intro 10389
mp 504 1099 2520
intro 10391
dne 10392
mp 356 10390 10393
intro 10394
mp 505 10395 1099
mp 9900 1099 10396
intro 10397
gen 10398
mp 507 1099 10399
intro 10400
dne 10401
mp 9887 1099 10402
intro 10403
gen 10404
mp 510 1099 10405
intro 10406
dne 10407
intro 10408
gen 10409
gen 10410
mp 576 9886 10411
intro 10412
imp 301 89
all 10414
+ 776 5
= 10416 17
imp 10417 89
all 10418
imp 10419 89
imp 10420 89
imp 325 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
* 193 5
spec 462 10427 1099
spec 10426 17 10428
imp 333 89
all 10430
imp 10431 89
spec 10430 1 1099
= 10416 225
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
imp 325 10438
imp 10439 89
imp 10440 333
* 706 1
+ 10442 5
= 10443 475
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
imp 1458 10448
imp 10449 89
imp 10450 1467
all 10451
= 294 512
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 283 10457
imp 10458 89
= 512 285
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 283 10464
imp 10465 89
imp 10459 10466
all 10467
all 10468
spec 467 112 1099
spec 10469 17 10470
spec 10452 5 10471
spec 10441 1 10472
mp 301 10473 1099
mp 292 10433 10474
intro 10475
mp 10432 1099 10476
intro 10477
gen 10478
mp 10415 10429 10479
intro 10480
dne 10481
gen 10482
gen 10483
gen 10484
mp 474 10413 10485
intro 10486
mp 283 1099 1099
intro 10488
intro 10489
mp 300 1099 10490
intro 10491
dne 10492
mp 283 1099 10493
mp 298 1099 1099
intro 10495
intro 10496
mp 300 1099 10497
intro 10498
dne 10499
spec 316 1 1099
= 225 1
+ 4082 17
= 10503 42
= 776 313
spec 66 279 1099
spec 10505 1 10506
refl 294
law 10508
subst 10504 293 284 10507 10509
= 1 10503
subst 10511 294 127 1099 10509
subst 10502 294 285 10510 10512
mp 286 10501 10513
intro 10514
mp 318 1099 10515
intro 10516
gen 10517
mp 297 10500 10518
intro 10519
dne 10520
mp 289 10494 10521
intro 10522
intro 10523
gen 10524
gen 10525
gen 10526
gen 10527
mp 468 10487 10528
intro 10529
= 264 168
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 263 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 461 10540
all 10541
= 7 168
imp 10543 89
all 10544
imp 10545 89
+ 8109 5
= 10547 0
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
ind 461
+ 58 0
= 10559 0
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 450 10564
imp 10565 89
spec 10555 0 1099
* 193 0
+ 10568 0
= 10569 0
spec 10561 0 1099
* 6 0
+ 10572 0
= 10573 1
mul0 193
law 10575
add0 10568
law 10577
subst 10574 10568 0 10576 10578
mp 10570 10571 10579
intro 10580
mp 10563 8949 10581
intro 10582
mp 10566 10567 10583
intro 10584
mp 10557 10558 10585
+ 234 5
= 10587 246
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 6369 10592
imp 10593 89
imp 10594 89
all 10595
imp 10596 89
mp 455 1099 1099
intro 10598
intro 10599
mp 457 1099 10600
intro 10601
dne 10602
+ 7498 5
= 10604 223
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 6460 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
= 6 246
imp 10615 89
= 1777 223
imp 10617 89
all 10618
imp 10619 89
+ 234 168
= 10621 246
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
imp 10620 10626
imp 10627 89
spec 10612 6 1099
imp 7318 89
= 1783 5
imp 10631 89
all 10632
imp 10633 89
imp 10630 10634
imp 1344 10635
spec 210 6 1099
spec 10636 246 10637
mp 3344 10638 1099
mp 10616 10639 1099
mp 10620 1099 10640
+ 251 6
= 10642 168
spec 10623 1 1099
+ 231 168
= 10645 1
s 264
+ 231 17
s 10648
= 10649 193
refl 10647
law 10651
subst 10650 264 17 1099 10652
addS 251 5
law 10654
subst 10646 10647 168 10653 10655
mp 10643 10644 10656
intro 10657
mp 10625 10641 10658
intro 10659
mp 10628 10629 10660
intro 10661
mp 10614 1099 10662
intro 10663
+ 234 0
= 10665 246
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 4206 10670
imp 10671 89
spec 10612 0 1099
spec 450 112 1099
mp 4206 1099 10674
* 246 193
+ 10676 0
= 10677 168
spec 10667 193 1099
* 223 6
+ 10680 0
= 10681 1
+ 251 246
+ 231 223
= 10684 1
+ 64 1
+ 64 168
= 10686 10687
= 1 223
subst 9027 6 246 1099 9258
refl 246
law 10691
subst 10689 246 6 10690 10692
+ 58 6
refl 10694
law 10695
subst 10688 6 246 10693 10696
subst 10685 10642 168 10656 10697
mulS 246 1
law 10699
add0 10676
law 10701
subst 10682 10676 10683 10700 10702
subst 10682 10683 168 10698 10703
mp 10678 10679 10704
intro 10705
mp 10669 10675 10706
intro 10707
mp 10672 10673 10708
intro 10709
mp 10614 1099 10710
intro 10711
mp 10616 10664 10712
intro 10713
dne 10714
mp 10614 1099 10715
intro 10716
gen 10717
mp 454 10603 10718
intro 10719
dne 10720
intro 10721
mp 263 1099 1099
intro 10723
intro 10724
mp 457 1099 10725
intro 10726
dne 10727
mp 263 10722 10728
mp 10597 1099 10729
intro 10730
gen 10731
mp 460 1099 10732
intro 10733
dne 10734
intro 10735
gen 10736
mp 10542 10586 10737
gen 10738
mp 463 10530 10739
intro 10740
imp 97 450
spec 175 0 1099
spec 10742 1 10743
mp 97 10744 6351
gen 10745
mp 451 10741 10746
intro 10747
= 5 0
= 17 0
= 224 1734
imp 10751 89
all 10752
imp 10753 89
+ 1739 127
= 112 10755
imp 10756 89
all 10757
imp 10758 89
imp 10759 89
imp 10754 10760
imp 10761 89
imp 1747 9890
imp 10762 10763
= 169 1696
imp 10765 89
all 10766
imp 10767 89
+ 1701 17
= 127 10769
imp 10770 89
all 10771
imp 10772 89
imp 10773 89
imp 10768 10774
imp 10775 89
= 7 1696
imp 10777 89
all 10778
imp 10779 89
+ 1701 5
= 127 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10780 10786
imp 10787 89
imp 10788 104
imp 10776 10789
all 10790
= 475 314
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 312 10796
imp 10797 89
= 475 326
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 325 10803
imp 10804 89
imp 10805 104
imp 10798 10806
all 10807
all 10808
all 10809
spec 339 5 1099
spec 10810 1 10811
spec 337 0 10812
spec 10791 17 10813
spec 10764 0 10814
mp 432 10815 1099
mp 356 10816 1099
intro 10817
mp 432 1099 1099
intro 10819
intro 10820
mp 434 1099 10821
intro 10822
dne 10823
mp 432 10818 10824
intro 10825
mp 419 1099 1099
intro 10827
intro 10828
mp 434 1099 10829
intro 10830
dne 10831
mp 419 10826 10832
intro 10833
mp 435 1099 1099
intro 10835
intro 10836
mp 437 1099 10837
intro 10838
dne 10839
mp 435 10834 10840
intro 10841
mp 437 1099 2520
intro 10843
dne 10844
mp 356 10842 10845
intro 10846
mp 438 10847 1099
mp 10750 1099 10848
intro 10849
gen 10850
mp 440 1099 10851
intro 10852
dne 10853
mp 10749 1099 10854
intro 10855
gen 10856
mp 443 1099 10857
intro 10858
dne 10859
intro 10860
gen 10861
mp 446 10748 10862
intro 10863
+ 776 17
= 10865 225
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 312 10870
imp 10871 89
+ 4259 112
= 10873 475
imp 10874 89
all 10875
imp 10876 89
imp 10877 89
imp 4063 10878
imp 10879 89
= 7 3410
imp 10881 89
all 10882
imp 10883 89
+ 4259 5
= 10885 475
imp 10886 89
all 10887
imp 10888 89
imp 10889 89
imp 10884 10890
imp 10891 89
imp 10892 2132
imp 10880 10893
+ 4271 17
= 10895 512
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 3449 10900
imp 10901 89
= 7 3445
imp 10903 89
all 10904
imp 10905 89
+ 4271 5
= 10907 512
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10906 10912
imp 10913 89
imp 10914 104
imp 10902 10915
all 10916
= 252 915
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
imp 250 10922
imp 10923 89
= 264 915
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 263 10929
imp 10930 89
imp 10931 104
imp 10924 10932
all 10933
all 10934
spec 276 127 1099
spec 10935 278 10936
spec 10917 5 10937
spec 10894 1 10938
+ 3415 5
= 475 10940
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 10884 10945
imp 10946 89
imp 10947 10892
+ 4293 5
= 10949 512
imp 10950 89
all 10951
imp 10952 89
imp 10953 89
imp 819 10954
imp 10955 89
imp 828 10956
all 10957
= 915 285
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 283 10963
imp 10964 89
= 294 915
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 283 10970
imp 10971 89
imp 10965 10972
all 10973
all 10974
spec 305 127 1099
spec 10975 112 10976
spec 10958 17 10977
spec 10948 5 10978
mp 321 10979 1099
mp 10872 10939 10980
spec 10948 1 10978
mp 333 10982 1099
mp 10440 10981 10983
intro 10984
intro 10985
gen 10986
gen 10987
gen 10988
gen 10989
gen 10990
mp 340 10864 10991
intro 10992
mp 291 1099 10490
intro 10994
dne 10995
mp 283 1099 10996
spec 10867 1 1099
= 10503 1
subst 10999 285 127 4000 10510
mp 295 10998 11000
intro 11001
mp 10869 1099 11002
intro 11003
gen 11004
mp 288 3990 11005
intro 11006
dne 11007
mp 298 10997 11008
intro 11009
intro 11010
gen 11011
gen 11012
gen 11013
gen 11014
mp 306 10993 11015
intro 11016
imp 236 89
all 11018
= 232 10648
= 4647 3126
= 127 112
imp 11021 11022
= 4877 13
= 225 5
imp 11024 11025
all 11026
spec 46 112 1099
spec 11027 17 11028
spec 11023 231 11029
+ 7977 127
= 11031 1
= 475 1
+ 7498 112
+ 7977 112
= 11034 11035
imp 648 2132
imp 121 11037
spec 214 5 1099
spec 11038 1 11039
= 420 226
imp 11041 89
all 11042
imp 11043 89
= 224 476
imp 11045 89
all 11046
imp 11047 89
+ 520 112
= 11049 475
+ 7498 127
= 11051 475
imp 11052 204
imp 11050 11053
imp 11048 11054
= 1426 1382
imp 11056 89
all 11057
imp 11058 89
+ 2938 127
= 11060 512
* 476 1
+ 11062 225
= 11063 512
imp 11064 204
imp 11061 11065
imp 11059 11066
all 11067
= 1543 1418
imp 11069 89
all 11070
imp 11071 89
+ 3135 225
= 11073 915
* 1382 1
+ 11075 17
= 11076 915
imp 11077 204
imp 11074 11078
imp 11072 11079
all 11080
all 11081
= 224 1496
imp 11083 89
all 11084
imp 11085 89
+ 9623 112
= 11087 948
* 1418 1
+ 11089 17
= 11090 948
imp 11091 204
imp 11088 11092
imp 11086 11093
all 11094
all 11095
all 11096
= 232 1568
= 235 1568
imp 11099 204
imp 11098 11100
imp 230 11101
all 11102
all 11103
all 11104
all 11105
spec 244 225 1099
spec 11106 127 11107
spec 11097 17 11108
spec 11082 112 11109
spec 11068 1 11110
spec 11055 5 11111
mp 11044 11112 1099
mp 236 11113 1099
mp 233 11114 1099
mp 108 11040 11115
= 1426 476
imp 11117 89
all 11118
imp 11119 89
= 11031 475
= 11034 475
imp 11122 648
imp 11121 11123
imp 11120 11124
= 1543 1382
imp 11126 89
all 11127
imp 11128 89
+ 2938 225
= 11130 512
+ 11062 127
= 11132 512
imp 11133 204
imp 11131 11134
imp 11129 11135
all 11136
= 1577 1418
imp 11138 89
all 11139
imp 11140 89
+ 3135 475
= 11142 915
imp 11143 11078
imp 11141 11144
all 11145
all 11146
spec 11097 112 11108
spec 11147 17 11148
spec 11137 5 11149
spec 11125 1 11150
mp 230 11151 1099
mp 233 11152 1099
mp 236 11153 1099
mp 204 11116 11154
subst 373 5 1 11155 2192
subst 2151 1 5 11156 6601
refl 10648
law 11158
subst 11036 5 1 11157 11159
= 1 11049
refl 235
law 11162
subst 11161 235 225 1099 11163
subst 11033 235 10648 11160 11164
subst 11032 225 10648 11165 1099
mp 11020 11030 11166
mp 9665 1099 11167
intro 11168
gen 11169
mp 11019 1099 11170
intro 11171
dne 11172
mp 37 1099 11173
intro 11174
gen 11175
mp 255 1099 11176
intro 11177
dne 11178
intro 11179
mp 268 1099 1099
intro 11181
intro 11182
mp 270 1099 11183
intro 11184
dne 11185
mp 268 11180 11186
intro 11187
mp 270 1099 10725
intro 11189
dne 11190
mp 263 11188 11191
intro 11192
mp 271 11193 1099
intro 11194
mp 256 1099 1099
intro 11196
intro 11197
mp 258 1099 11198
intro 11199
dne 11200
mp 256 11195 11201
intro 11202
mp 250 1099 1099
intro 11204
intro 11205
mp 258 1099 11206
intro 11207
dne 11208
mp 250 11203 11209
intro 11210
mp 259 11211 1099
intro 11212
intro 11213
gen 11214
gen 11215
gen 11216
gen 11217
mp 277 11017 11218
intro 11219
s 11031
+ 11221 1
= 11222 11031
imp 11223 89
all 11224
imp 11225 89
spec 181 232 1099
+ 11049 1
= 11228 11031
imp 11229 89
all 11230
imp 11231 89
= 11222 11049
imp 11233 89
all 11234
imp 11235 89
+ 10292 225
s 11237
+ 11238 1
* 476 17
+ 11240 127
= 11239 11241
imp 11242 89
all 11243
imp 11244 89
+ 11241 1
= 11246 5
imp 11247 89
all 11248
imp 11249 89
= 11239 5
imp 11251 89
all 11252
imp 11253 89
imp 11250 11254
imp 11245 11255
* 1382 127
+ 11257 475
s 11258
+ 11259 1
= 11260 17
imp 11261 89
all 11262
imp 11263 89
= 11260 5
imp 11265 89
all 11266
imp 11267 89
imp 108 11268
imp 11264 11269
all 11270
s 232
spec 125 11272 1099
spec 11271 235 11273
spec 11256 232 11274
+ 7977 226
+ 11276 1
= 11277 11049
imp 11278 89
all 11279
imp 11280 89
= 11222 11276
imp 11282 89
all 11283
imp 11284 89
+ 10292 476
= 11239 11286
imp 11287 89
all 11288
imp 11289 89
+ 11286 1
= 11291 5
imp 11292 89
all 11293
imp 11294 89
imp 11295 11254
imp 11290 11296
spec 11271 10684 11273
spec 11297 235 11298
+ 7977 223
+ 11300 1
= 11301 11276
imp 11302 89
all 11303
imp 11304 89
= 11222 11300
imp 11306 89
all 11307
imp 11308 89
+ 10292 226
= 11239 11310
imp 11311 89
all 11312
imp 11313 89
+ 11310 1
= 11315 5
imp 11316 89
all 11317
imp 11318 89
imp 11319 11254
imp 11314 11320
+ 231 246
spec 11271 11322 11273
spec 11321 10684 11323
= 11272 11322
= 11221 1
imp 11326 11254
spec 110 11272 1099
spec 11327 11322 11328
= 1 11300
addS 231 112
law 11331
refl 11322
law 11333
subst 11330 11322 11272 11332 11334
mp 11325 11329 11335
mp 11309 11324 11336
+ 7977 1
= 11338 7977
imp 11339 89
all 11340
imp 11341 89
+ 10292 1
= 11343 10292
imp 11344 89
all 11345
imp 11346 89
= 1426 5
imp 11348 89
all 11349
imp 11350 89
+ 10292 5
= 11315 11352
imp 11353 89
all 11354
imp 11355 89
imp 11351 11356
imp 11347 11357
+ 11257 1
= 11359 11257
imp 11360 89
all 11361
imp 11362 89
+ 11257 17
+ 11364 1
+ 11257 5
= 11365 11366
imp 11367 89
all 11368
imp 11369 89
imp 108 11370
imp 11363 11371
all 11372
+ 2371 1
= 11374 112
imp 11375 89
all 11376
imp 11377 89
+ 2371 17
+ 11379 1
= 11380 135
imp 11381 89
all 11382
imp 11383 89
imp 108 11384
imp 11378 11385
all 11386
all 11387
spec 144 231 1099
spec 11388 231 11389
spec 11373 246 11390
spec 11358 223 11391
spec 92 231 1099
mp 11342 11392 11393
mp 230 11394 1099
mp 11305 11337 11395
mp 11285 11299 11396
+ 520 1
= 11398 11049
imp 11399 89
all 11400
imp 11401 89
= 11277 520
imp 11403 89
all 11404
imp 11405 89
= 11291 11240
imp 11407 89
all 11408
imp 11409 89
+ 11240 1
= 11411 5
imp 11412 89
all 11413
imp 11414 89
imp 11415 11295
imp 11410 11416
+ 11257 1382
+ 11418 1
= 11419 17
imp 11420 89
all 11421
imp 11422 89
= 11419 5
imp 11424 89
all 11425
imp 11426 89
imp 108 11427
imp 11423 11428
all 11429
spec 125 10684 1099
spec 11430 234 11431
spec 11417 235 11432
* 226 168
+ 11434 1
= 11435 520
imp 11436 89
all 11437
imp 11438 89
= 11277 11434
imp 11440 89
all 11441
imp 11442 89
* 476 246
= 11291 11444
imp 11445 89
all 11446
imp 11447 89
+ 11444 1
= 11449 5
imp 11450 89
all 11451
imp 11452 89
imp 11453 11295
imp 11448 11454
spec 11430 10680 11431
spec 11455 234 11456
= 10684 10680
= 11276 1
imp 11459 11295
spec 110 10684 1099
spec 11460 10680 11461
= 1 11434
mulS 223 5
law 11464
refl 10680
law 11466
subst 11463 10680 10684 11465 11467
mp 11458 11462 11468
mp 11443 11457 11469
= 11449 2938
imp 11471 89
all 11472
imp 11473 89
imp 1344 11474
imp 10291 11475
= 1577 1382
imp 11477 89
all 11478
imp 11479 89
* 1382 17
+ 11481 1
= 11482 3135
imp 11483 89
all 11484
imp 11485 89
imp 108 11486
imp 11480 11487
all 11488
= 2270 112
imp 11490 89
all 11491
imp 11492 89
* 1418 17
+ 11494 1
= 11495 148
imp 11496 89
all 11497
imp 11498 89
imp 108 11499
imp 11493 11500
all 11501
all 11502
spec 157 223 1099
spec 11503 223 11504
spec 11489 6 11505
spec 11476 1 11506
mp 10287 11507 10330
mp 186 11508 1099
mp 11439 11470 11509
mp 11406 11433 11510
= 235 235
spec 11400 17 1099
mp 11512 11513 11163
intro 11514
mp 11402 11511 11515
mp 11281 11397 11516
mp 11236 11275 11517
= 235 232
= 11049 1
imp 11520 11250
spec 110 235 1099
spec 11521 232 11522
= 1 11031
refl 232
law 11525
subst 11524 232 225 1099 11526
subst 11520 225 232 11527 1099
mp 11519 11523 11528
mp 11232 11518 11529
mp 11226 11227 11530
intro 11531
imp 204 89
spec 221 1 1099
spec 220 5 11534
mp 11533 11535 1099
mp 186 11532 11536
intro 11537
dne 11538
intro 11539
intro 11540
intro 11541
gen 11542
gen 11543
gen 11544
gen 11545
gen 11546
gen 11547
mp 245 11220 11548
intro 11549
imp 2151 89
spec 209 5 6582
imp 656 648
spec 206 5 1099
spec 11553 1 11554
mp 200 11555 1099
mp 204 11552 11556
spec 9157 1 9158
subst 2151 1 5 1099 6601
mp 104 11558 11559
mp 108 1099 11560
intro 11561
mp 11551 11557 11562
intro 11563
gen 11564
gen 11565
mp 222 11550 11566
intro 11567
spec 1357 1 1358
spec 6345 5 11569
spec 2135 1 2136
mp 108 11571 1099
mp 187 11572 1099
mp 186 11570 11573
mp 204 11574 1099
mp 1331 1332 11575
intro 11576
dne 11577
intro 11578
intro 11579
gen 11580
gen 11581
mp 215 11568 11582
intro 11583
mp 192 8887 1099
= 224 112
imp 11586 89
all 11587
imp 11588 89
spec 11587 1 1099
+ 223 5
= 11591 1
= 1 133
refl 135
law 11594
subst 11593 135 17 1099 11595
subst 555 17 135 11596 4518
= 11591 128
+ 51 3126
+ 112 193
+ 127 6
= 1 11601
= 11601 1
+ 112 341
+ 127 4863
= 11605 1
+ 51 113
+ 51 2925
= 11608 341
spec 5102 1 5103
refl 11607
law 11611
subst 11609 113 3126 11610 11612
+ 127 341
+ 51 128
= 11614 11615
spec 5114 51 5115
spec 11616 1 11617
subst 11606 11607 11599 11613 11618
= 11601 128
refl 11600
law 11621
subst 11620 193 341 7369 11622
subst 11603 11604 11599 11619 11623
subst 11602 11600 11599 11624 11622
+ 5507 1
+ 4844 5
= 11627 1
+ 4844 1
= 11629 11615
spec 6754 112 6755
spec 11630 1 11631
subst 11628 11607 11599 11613 11632
= 11591 13
refl 420
law 11635
subst 11634 246 5507 5733 11636
subst 11592 11626 11599 11633 11637
subst 11592 11599 11600 11625 11638
subst 11598 193 5 8126 11639
subst 11592 135 17 11597 11640
mp 6340 11590 11641
intro 11642
mp 11589 1099 11643
intro 11644
gen 11645
mp 196 11585 11646
intro 11647
dne 11648
mp 6343 1099 11649
intro 11650
= 112 113
= 1 5719
refl 7326
law 11654
subst 11653 7326 17 7742 11655
subst 11652 0 1 8894 11656
subst 9890 25 5 1099 11657
mp 37 1099 11658
intro 11659
dne 11660
mp 6343 1099 11661
intro 11662
mp 192 11651 11663
intro 11664
dne 11665
mp 6343 1099 11666
intro 11667
gen 11668
mp 107 1099 11669
intro 11670
dne 11671
intro 11672
intro 11673
gen 11674
gen 11675
mp 211 11584 11676
intro 11677
imp 186 89
= 8 168
imp 11680 89
all 11681
imp 11682 89
imp 11679 11683
all 11684
imp 206 11685
all 11686
imp 97 89
imp 11688 8922
all 11689
ind 206
mp 97 1099 6351
intro 11692
dne 11693
intro 11694
gen 11695
mp 11690 11691 11696
= 25 246
imp 11698 89
all 11699
imp 11700 89
spec 175 1 1099
spec 174 17 11702
imp 8984 693
spec 11704 1 1099
= 224 6
imp 11706 89
all 11707
imp 11708 89
imp 861 11709
spec 175 17 1099
spec 11710 1 11711
mp 121 11712 1099
subst 1354 193 5 8126 11713
mp 6343 1099 11714
intro 11715
mp 656 11705 11716
mp 648 11703 11717
subst 8980 193 5 8126 11718
mp 11701 1099 11719
intro 11720
gen 11721
mp 196 11585 11722
intro 11723
dne 11724
mp 11683 1099 11725
intro 11726
spec 97 6 1099
subst 8905 0 1 8894 11728
mp 11683 1099 11729
intro 11730
mp 192 11727 11731
intro 11732
dne 11733
intro 11734
gen 11735
intro 11736
gen 11737
mp 11687 11697 11738
mp 207 11678 11739
intro 11740
= 193 0
imp 11742 89
= 6 193
imp 11744 89
all 11745
imp 11746 89
imp 11743 11747
imp 198 11748
all 11749
= 0 0
imp 11751 89
= 0 193
imp 11753 89
all 11754
imp 11755 89
imp 11752 11756
ind 198
refl 0
law 11759
mp 11751 1099 11760
intro 11761
dne 11762
intro 11763
mp 11757 11758 11764
= 193 193
spec 11745 1 1099
refl 193
law 11768
mp 11766 11767 11769
intro 11770
intro 11771
intro 11772
gen 11773
mp 11750 11765 11774
mp 199 11741 11775
intro 11776
mp 186 11570 1099
spec 110 1 1099
spec 109 5 11779
subst 373 5 1 1099 2192
mp 2151 11780 11781
mp 204 11778 11782
mp 1331 1332 11783
intro 11784
intro 11785
gen 11786
gen 11787
mp 190 11777 11788
intro 11789
nz 1
law 11791
+ 5 193
= 11793 7324
+ 1 6
= 11795 1308
= 6 0
imp 11796 11797
+ 1 168
= 11799 13
= 168 5
imp 11800 11801
all 11802
spec 46 193 1099
spec 11803 0 11804
spec 11798 5 11805
+ 17 6
= 11807 1
= 1 7326
refl 7324
law 11810
subst 11809 7324 5 7330 11811
subst 7302 5 7324 11812 1099
+ 17 4863
= 11814 1
+ 17 341
= 11816 7312
spec 4955 51 4956
spec 11817 1 11818
subst 11815 6199 7299 7310 11819
= 11807 25
refl 11793
law 11822
subst 11821 193 341 7369 11823
subst 11808 6198 7299 11820 11824
subst 11808 7299 7 7345 11825
subst 11808 7 7324 11813 11826
mp 11794 11806 11827
mp 11742 11792 11828
mp 89 1099 11829
intro 11830
gen 11831
mp 179 1099 11832
intro 11833
dne 11834
intro 11835
gen 11836
mp 182 11790 11837
intro 11838
spec 9268 1 1099
+ 246 5
= 11841 193
= 1 135
refl 25
law 11844
subst 11843 25 5 1099 11845
subst 373 5 25 11846 2192
= 11841 1
+ 51 42
s 25
s 135
= 1 11851
= 11851 1
+ 42 51
+ 5 112
+ 11855 51
= 11856 1
+ 1 7303
spec 6200 17 6202
+ 1 7321
+ 5 5715
= 11861 8
refl 11860
law 11863
subst 11862 7321 7303 7737 11864
+ 11855 1
= 11866 4953
spec 22 17 4643
spec 11867 51 11868
subst 11857 11860 11858 11865 11869
subst 11857 11858 11849 11859 11870
s 42
= 1 11856
+ 42 0
s 11874
+ 11855 0
s 11876
= 11877 193
add0 42
law 11879
refl 11875
law 11881
subst 11878 11874 42 11880 11882
addS 42 0
law 11884
subst 11857 11875 11872 11883 11885
refl 11854
law 11887
subst 11873 11854 11872 11886 11888
= 11851 193
spec 3127 1 3128
refl 11850
law 11892
subst 11890 25 42 11891 11893
subst 11853 11872 11854 11889 11894
subst 11853 11854 11849 11871 11895
subst 11852 11850 11849 11896 11893
+ 5507 5
= 11898 1
+ 51 135
= 11900 341
refl 7312
law 11902
subst 11901 25 42 11891 11903
= 11626 11607
spec 6754 17 6755
spec 11905 1 11906
subst 11899 7312 11849 11904 11907
= 11841 13
refl 169
law 11910
subst 11909 168 7303 7752 11911
subst 11848 7311 11849 11908 11912
subst 11848 11849 11850 11897 11913
subst 11842 25 5 11847 11914
mp 170 11840 11915
intro 11916
mp 9270 1099 11917
intro 11918
gen 11919
mp 107 1099 11920
intro 11921
dne 11922
intro 11923
gen 11924
gen 11925
mp 176 11839 11926
intro 11927
spec 130 1 1099
+ 113 5
= 11930 18
= 5430 113
= 2925 112
imp 11932 11933
= 2786 8
= 2785 5
imp 11935 11936
all 11937
spec 40 113 1099
spec 11938 17 11939
spec 11934 5 11940
+ 2925 17
= 11942 1
+ 1 11855
+ 133 5
= 1 11945
= 11945 1
+ 17 127
+ 11948 5
= 11949 1
+ 5 3126
spec 32 112 4971
+ 17 2925
= 11953 25
refl 4953
law 11955
subst 11954 113 3126 11610 11956
+ 11948 1
+ 17 128
= 11958 11959
spec 4600 112 4601
spec 11960 1 11961
subst 11950 4953 11951 11957 11962
subst 11950 11951 11944 11952 11963
= 11945 13
spec 5102 5 5103
refl 159
law 11967
subst 11965 135 11855 11966 11968
subst 11947 11866 11944 11964 11969
subst 11946 159 11944 11970 11968
+ 3126 5
+ 5 127
+ 11973 17
= 11974 1
+ 1 135
+ 5 133
= 11977 8
refl 11976
law 11979
subst 11978 135 11855 11966 11980
+ 11973 1
= 11982 5123
spec 22 112 4643
spec 11983 5 11984
subst 11975 11976 11944 11981 11985
= 11942 42
refl 11930
law 11988
subst 11987 113 3126 11610 11989
subst 11943 11972 11944 11986 11990
subst 11943 11944 159 11971 11991
subst 11943 159 18 1099 11992
mp 11931 11941 11993
mp 114 11929 11994
intro 11995
mp 132 1099 11996
intro 11997
gen 11998
mp 162 1099 11999
intro 12000
dne 12001
intro 12002
gen 12003
gen 12004
gen 12005
mp 167 11928 12006
intro 12007
* 225 112
+ 12009 1
= 12010 146
imp 12011 89
all 12012
imp 12013 89
* 475 127
+ 12015 1
= 12016 12009
imp 12017 89
all 12018
imp 12019 89
+ 5338 5209
+ 12009 12021
= 12022 146
spec 12018 12021 1099
+ 5363 64
+ 12015 12025
= 12026 5856
= 1 4481
refl 781
law 12029
subst 12028 781 127 1099 12030
subst 3997 127 781 12031 3999
* 4481 5
+ 5363 12033
+ 12015 12034
* 4481 1
= 12035 12036
= 1 2925
refl 113
law 12039
subst 12038 113 17 1099 12040
subst 555 17 113 12041 4518
= 12035 1
+ 5338 5478
+ 4524 12044
+ 64 12045
* 781 113
* 4481 2925
= 1 12048
= 12048 1
+ 5 225
* 12051 3126
+ 17 475
* 12053 11973
= 12054 1
+ 64 5338
+ 4524 5478
+ 12056 12057
+ 5362 5363
* 127 475
+ 4543 12060
+ 12059 12061
= 12062 1
+ 5338 12057
+ 64 12064
+ 5363 12061
+ 5362 12066
= 12067 5381
+ 5363 4570
+ 4543 6739
= 12069 12070
spec 7796 4524 7797
spec 12071 5478 12072
refl 12065
law 12074
subst 12068 12064 12045 12073 12075
+ 12059 1
+ 5362 6739
= 12077 12078
spec 5498 5338 5499
spec 12079 12057 12080
subst 12063 12065 12046 12076 12081
* 5 3126
* 225 3126
+ 12083 12084
* 17 11973
* 475 11973
+ 12086 12087
= 12088 1
+ 12056 12084
+ 12059 12087
= 12091 12077
= 12087 1
+ 4860 12009
+ 5182 12015
= 12095 1
+ 4524 12009
+ 4543 12015
= 12098 4570
spec 5189 112 5190
refl 12097
law 12101
subst 12099 12009 5478 12100 12102
+ 1 12015
= 12095 12104
refl 12094
law 12106
subst 12105 4860 4524 5191 12107
subst 12096 12097 12057 12103 12108
* 475 8
+ 5182 5188
= 12110 12111
* 512 8
* 512 5
+ 12114 7940
= 12113 12115
all 12116
spec 74 225 1099
spec 12117 1 12118
spec 12112 112 12119
subst 12093 12094 12057 12109 12120
refl 12090
law 12122
subst 12092 12084 12057 12121 12123
+ 1 12087
= 12088 12125
= 12086 1
+ 59 5338
+ 69 5363
= 12129 7616
refl 12128
law 12131
subst 12130 59 64 6799 12132
spec 4712 1 4713
spec 72 112 12134
subst 12127 12128 12056 12133 12135
refl 12085
law 12137
subst 12126 12083 12056 12136 12138
subst 12089 12090 12058 12124 12139
* 12053 1
+ 70 5188
= 12141 12142
* 135 1
+ 622 59
= 12144 12145
all 12146
spec 80 5 1099
spec 12147 225 12148
spec 12143 3126 12149
subst 12055 12085 12058 12140 12150
subst 12055 12058 12046 12082 12151
* 12051 113
* 12053 2925
= 12154 12141
refl 12153
law 12156
subst 12155 113 3126 11610 12157
* 1 2925
= 12048 12159
spec 4806 5 4807
refl 12047
law 12162
subst 12160 781 12051 12161 12163
subst 12050 12153 12052 12158 12164
subst 12050 12052 12046 12152 12165
subst 12049 12047 12046 12166 12163
+ 4524 5338
+ 64 12168
+ 5478 12169
+ 4543 5363
+ 5362 12171
+ 12060 12172
= 12173 1
+ 5478 12168
+ 64 12175
+ 12060 12171
+ 5362 12177
= 12178 5381
= 12177 1
+ 5478 5338
+ 4524 12181
+ 12060 5363
+ 4543 12183
= 12184 4570
+ 12060 1
+ 1 12060
= 12186 12187
spec 15 5478 1099
spec 12188 5338 12189
refl 12182
law 12191
subst 12185 12181 12044 12190 12192
+ 12060 4570
+ 4543 12186
= 12194 12195
* 225 512
+ 12197 8
+ 12197 1
+ 5 12199
= 12198 12200
all 12201
spec 34 5478 1099
spec 12202 4524 12203
spec 12196 5338 12204
subst 12180 12182 12045 12193 12205
refl 12176
law 12207
subst 12179 12175 12045 12206 12208
+ 12060 5381
+ 5362 12186
= 12210 12211
spec 12202 64 12203
spec 12212 12168 12213
subst 12174 12176 12046 12209 12214
* 781 1
+ 5338 12216
+ 5478 12217
+ 12060 12034
= 12219 12186
= 12034 1
+ 64 4524
+ 5338 12222
+ 5362 4543
+ 5363 12224
= 12225 1
+ 5338 4524
+ 64 12227
+ 5363 4543
+ 5362 12229
= 12230 5381
spec 7617 4524 7618
refl 12228
law 12233
subst 12231 12227 12168 12232 12234
+ 5363 5381
= 12236 12078
spec 7796 64 7797
spec 12237 4524 12238
subst 12226 12228 12169 12235 12239
= 12034 6739
= 12033 1
* 12051 1
* 12053 5
= 12244 1
+ 59 4860
+ 69 5182
= 12247 1
+ 64 4860
+ 5362 5182
= 12250 5381
refl 12249
law 12252
subst 12251 4860 4524 5191 12253
= 12247 5195
refl 12246
law 12256
subst 12255 59 64 6799 12257
subst 12248 12249 12222 12254 12258
spec 12143 1 12149
subst 12245 12246 12222 12259 12260
= 12033 64
refl 12216
law 12263
subst 12262 781 12051 12161 12264
subst 12242 12243 12222 12261 12265
refl 12217
law 12267
subst 12241 12216 12222 12266 12268
subst 12221 12223 12169 12240 12269
refl 12218
law 12271
subst 12220 12217 12169 12270 12272
+ 1 12034
= 12035 12274
+ 12009 12217
refl 12276
law 12277
subst 12275 12009 5478 12100 12278
subst 12043 12218 12170 12273 12279
subst 12043 12170 12046 12215 12280
subst 12043 12046 12047 12167 12281
subst 12037 113 17 12042 12282
subst 12027 781 127 12032 12283
mp 12023 12024 12284
intro 12285
mp 12020 1099 12286
intro 12287
gen 12288
mp 116 1099 12289
intro 12290
dne 12291
mp 12014 1099 12292
intro 12293
gen 12294
mp 131 1099 12295
intro 12296
dne 12297
intro 12298
intro 12299
gen 12300
gen 12301
gen 12302
gen 12303
mp 158 12008 12304
intro 12305
+ 225 112
+ 12307 1
= 12308 133
imp 12309 89
all 12310
imp 12311 89
+ 475 127
+ 12313 1
= 12314 12307
imp 12315 89
all 12316
imp 12317 89
+ 12307 8
= 12319 133
spec 12316 8 1099
+ 12313 18
= 12322 3126
+ 4481 1
= 12322 12324
= 12322 1
+ 112 225
+ 5 12327
+ 1 12328
+ 781 113
+ 4481 2925
= 1 12331
= 12331 1
+ 12051 3126
+ 12053 11973
= 12335 1
+ 1 12327
+ 5 12337
spec 32 12327 4971
+ 225 3126
+ 5 12340
+ 475 11973
+ 17 12342
= 12343 25
= 12342 1
+ 1 12307
+ 5 12313
= 12347 8
spec 4806 112 4807
refl 12346
law 12350
subst 12348 12307 12327 12349 12351
+ 475 8
+ 5 2847
= 12353 12354
+ 512 8
+ 5 2862
= 12356 12357
all 12358
spec 34 225 1099
spec 12359 1 12360
spec 12355 112 12361
subst 12345 12346 12337 12352 12362
refl 12341
law 12364
subst 12344 12340 12337 12363 12365
+ 12053 1
+ 17 2847
= 12367 12368
spec 4600 225 4601
spec 12369 3126 12370
subst 12336 12341 12338 12366 12371
subst 12336 12338 12329 12339 12372
+ 12051 113
+ 12053 2925
= 12375 12367
refl 12374
law 12377
subst 12376 113 3126 11610 12378
+ 1 2925
= 12331 12380
refl 12330
law 12382
subst 12381 781 12051 12161 12383
subst 12333 12374 12334 12379 12384
subst 12333 12334 12329 12373 12385
subst 12332 12330 12329 12386 12383
+ 12327 13
+ 127 475
+ 12389 4653
= 12390 1
+ 1 12051
+ 112 12392
+ 5 12053
+ 127 12394
= 12395 1
+ 112 12051
+ 1 12397
+ 127 12053
+ 5 12399
= 12400 8
+ 127 25
= 12402 11959
spec 5114 5 5115
spec 12403 225 12404
refl 12398
law 12406
subst 12401 12397 12328 12405 12407
spec 5124 12051 5125
subst 12396 12398 12329 12408 12409
+ 225 13
+ 112 12411
+ 475 4653
+ 127 12413
= 12414 128
= 12413 1
+ 1 781
+ 5 4481
= 12418 8
refl 12417
law 12420
subst 12419 781 12051 12161 12421
spec 12355 5 12361
subst 12416 12417 12392 12422 12423
refl 12412
law 12425
subst 12415 12411 12392 12424 12426
+ 12389 1
+ 127 2847
= 12428 12429
+ 781 1
= 12431 5111
all 12432
spec 23 112 1099
spec 12433 225 12434
spec 12430 13 12435
subst 12391 12412 12393 12427 12436
subst 12391 12393 12329 12410 12437
+ 12327 8
+ 12389 18
= 12440 12428
refl 12439
law 12442
subst 12441 8 13 4913 12443
+ 1 18
= 12322 12445
refl 12319
law 12447
subst 12446 12307 12327 12349 12448
subst 12326 12439 12388 12444 12449
subst 12326 12388 12329 12438 12450
subst 12326 12329 12330 12387 12451
subst 12325 113 17 12042 12452
subst 12323 781 127 12032 12453
mp 12320 12321 12454
intro 12455
mp 12318 1099 12456
intro 12457
gen 12458
mp 116 1099 12459
intro 12460
dne 12461
mp 12312 1099 12462
intro 12463
gen 12464
mp 131 1099 12465
intro 12466
dne 12467
intro 12468
intro 12469
gen 12470
gen 12471
gen 12472
gen 12473
mp 145 12306 12474
intro 12475
= 5122 17
spec 9180 8 1099
+ 225 18
= 12479 1
= 12479 13
= 1 2785
subst 12482 2925 112 1099 2932
refl 112
law 12484
subst 6538 112 2925 12483 12485
+ 1 11973
+ 2785 5
= 1 12488
= 12488 1
+ 3123 5
= 12491 1
+ 5 4647
spec 32 127 4971
+ 17 781
= 12495 25
spec 4878 1 4879
refl 5123
law 12498
subst 12496 128 4647 12497 12499
+ 3123 1
+ 17 2835
= 12501 12502
spec 4600 127 4601
spec 12503 1 12504
subst 12492 5123 12493 12500 12505
subst 12492 12493 12487 12494 12506
= 12488 13
spec 4878 5 4879
refl 5430
law 12510
subst 12508 2925 11973 12509 12511
subst 12490 11982 12487 12507 12512
subst 12489 5430 12487 12513 12511
+ 127 13
+ 225 4653
= 12516 1
+ 5 2785
= 12518 8
refl 12380
law 12520
subst 12519 2925 11973 12509 12521
all 12355
spec 34 127 1099
spec 12523 1 12524
spec 5113 5 12525
subst 12517 12380 12487 12522 12526
= 12479 2835
refl 5122
law 12529
subst 12528 8 13 4913 12530
subst 12480 12515 12487 12527 12531
subst 12480 12487 5430 12514 12532
subst 12481 2925 112 12486 12533
subst 12480 113 17 12042 12534
mp 12477 12478 12535
intro 12536
mp 9182 1099 12537
intro 12538
gen 12539
mp 116 1099 12540
intro 12541
dne 12542
mp 4145 1099 12543
intro 12544
gen 12545
mp 116 1099 12546
intro 12547
dne 12548
intro 12549
intro 12550
gen 12551
gen 12552
gen 12553
mp 126 12476 12554
intro 12555
= 7324 1
spec 106 0 1099
= 7326 1
subst 12559 5 1 1099 7330
mp 12557 12558 12560
intro 12561
intro 12562
gen 12563
gen 12564
mp 111 12556 12565
intro 12566
= 7351 193
spec 100 51 1099
= 1 6
subst 12570 193 341 7369 11769
subst 7355 341 193 12571 7353
mp 12568 12569 12572
intro 12573
gen 12574
mp 103 12567 12575
intro 12576
spec 95 1 1099
spec 3 1 1099
mp 3 12578 12579
intro 12580
gen 12581
mp 98 12577 12582
intro 12583
= 1308 1
spec 90 0 1099
mp 12585 12586 7359
intro 12587
gen 12588
mp 93 12584 12589
intro 12590
* 69 193
* 5 193
* 17 12593
= 12592 12594
imp 84 12595
all 12596
* 59 0
* 1 0
* 5 12599
= 12598 12600
ind 84
* 69 0
= 12603 1
* 5 0
* 17 0
= 12606 70
= 1 12605
mul0 1
law 12609
refl 12599
law 12611
subst 12608 12599 0 12610 12612
refl 12605
law 12614
subst 12607 0 12599 12613 12615
= 1 12606
mul0 5
law 12618
subst 12617 12605 0 12619 12615
subst 8888 12605 12600 12616 12620
mul0 59
law 12622
subst 12604 0 12600 12621 12623
mp 12601 12602 12624
* 678 6
= 12626 1
+ 82 69
* 678 5
+ 12629 678
= 12630 1
+ 83 69
+ 8048 678
= 12633 1
+ 59 5
* 17 12635
+ 69 17
* 112 12637
= 12638 622
* 17 6
= 1 12640
mulS 5 1
law 12642
refl 12593
law 12644
subst 12641 12593 12635 12643 12645
refl 12636
law 12647
subst 12639 12635 12593 12646 12648
= 1 12638
+ 69 1
* 112 12651
+ 8048 622
= 12652 12653
spec 5566 59 5567
spec 12654 5 12655
subst 12650 12636 12632 12656 12648
subst 12634 12636 12594 12649 12657
= 12630 7104
refl 12628
law 12660
subst 12659 82 83 1099 12661
subst 12631 12632 12594 12658 12662
mulS 69 1
law 12664
subst 12627 12628 12594 12663 12665
intro 12666
gen 12667
mp 12597 12625 12668
gen 12669
gen 12670
mp 87 12591 12671
intro 12672
+ 112 17
* 12674 5
= 12675 1
* 1 18
* 5 12674
= 12678 1
+ 6707 64
+ 5338 5362
= 12681 1
+ 70 64
+ 148 5362
+ 148 1
= 12684 12685
spec 66 1 1099
spec 65 5 12687
refl 12683
law 12689
subst 12686 64 59 12688 12690
+ 1 5362
= 12681 12692
spec 65 17 12687
refl 12680
law 12695
subst 12693 6707 70 12694 12696
subst 12682 12683 77 12691 12697
* 5 113
+ 5338 59
= 12699 12700
spec 73 17 4749
spec 12701 5 12702
subst 12679 12680 77 12698 12703
* 12674 1
* 1 12674
= 12705 12706
spec 66 18 1099
spec 12707 1 12708
subst 12676 12677 77 12704 12709
gen 12710
gen 12711
gen 12712
mp 81 12673 12713
intro 12714
* 17 11793
* 17 193
+ 69 12717
= 12716 12718
imp 72 12719
all 12720
* 5 1308
+ 59 12605
= 12722 12723
ind 72
* 17 7324
= 12726 1
= 69 1
+ 59 0
+ 69 0
= 12730 12651
refl 12729
law 12732
subst 12731 0 12605 12620 12733
= 1 12730
add0 59
law 12736
subst 12735 12729 59 12737 12733
subst 12728 12729 12723 12734 12738
= 12726 70
refl 12722
law 12741
subst 12740 1308 1 7359 12742
subst 12727 59 12723 12739 12743
mp 12724 12725 12744
* 112 11807
= 12746 1
* 17 9
s 18
* 112 12749
= 12750 1
+ 68 17
* 112 18
+ 12753 112
= 12754 1
+ 71 17
+ 678 148
+ 12757 112
= 12758 1
+ 70 17
+ 69 12760
+ 148 112
+ 678 12762
+ 678 1
= 12763 12764
* 112 6
= 1 12766
mulS 17 1
law 12768
refl 12717
law 12770
subst 12767 12717 12760 12769 12771
refl 12761
law 12773
subst 12765 12760 12717 12772 12774
+ 12757 1
+ 678 12685
= 12776 12777
+ 5333 5
+ 12779 1
+ 5333 8
= 12780 12781
all 12782
spec 23 69 1099
spec 12783 70 12784
spec 12778 17 12785
subst 12759 12761 12718 12775 12786
= 12754 3126
refl 12752
law 12789
subst 12788 68 71 1099 12790
subst 12755 12756 12718 12787 12791
mulS 17 8
law 12793
subst 12751 12752 12718 12792 12794
= 12746 622
addS 5 1
law 12797
refl 12716
law 12799
subst 12796 11793 9 12798 12800
subst 12747 12748 12718 12795 12801
intro 12802
gen 12803
mp 12721 12745 12804
gen 12805
gen 12806
mp 75 12715 12807
intro 12808
= 12593 10427
imp 65 12810
all 12811
= 12599 48
ind 65
= 12605 1
* 0 5
= 1 12816
spec 49 1 1099
refl 48
law 12819
subst 12817 48 0 12818 12820
subst 12815 0 48 12821 12610
mp 12813 12814 12822
= 12640 1
= 12637 1
+ 64 5
* 6 17
= 1 12827
spec 62 1 1099
spec 61 5 12829
refl 10427
law 12831
subst 12828 10427 12826 12830 12832
= 12637 42
refl 12635
law 12835
subst 12834 59 64 1099 12836
subst 12825 12826 10427 12833 12837
subst 12824 12635 10427 12838 12643
intro 12839
gen 12840
mp 12812 12823 12841
gen 12842
mp 67 12809 12843
intro 12844
* 6 193
+ 12593 193
= 12846 12847
imp 61 12848
all 12849
+ 12599 0
= 10568 12851
ind 61
= 10572 1
+ 12605 0
= 1 12855
add0 12599
law 12857
refl 12851
law 12859
subst 12856 12851 12599 12858 12860
subst 8888 12599 12851 12861 12613
subst 12854 0 12851 12862 10576
mp 12852 12853 12863
* 168 6
= 12865 1
+ 7581 168
= 12867 1
+ 60 6
+ 69 5
+ 12870 168
= 12871 1
+ 60 5
s 12873
+ 12870 17
s 12875
= 12876 1
+ 12635 1
s 12878
+ 12637 5
s 12880
= 12881 1
+ 12635 193
+ 12637 6
= 12884 11795
refl 12883
law 12886
subst 12885 12635 12593 12646 12887
= 1 12884
addS 12635 1
law 12890
subst 12889 12883 12879 12891 12887
subst 12882 12883 12847 12888 12892
= 12876 193
+ 12870 1
+ 12651 5
= 12895 12896
+ 764 1
+ 12764 5
= 12898 12899
all 12900
spec 29 59 1099
spec 12901 1 12902
spec 12897 5 12903
refl 12874
law 12905
subst 12894 12873 12878 12904 12906
subst 12877 12879 12847 12893 12907
addS 60 5
law 12909
subst 12872 12874 12847 12908 12910
= 12867 11799
subst 12912 58 60 1099 10696
subst 12868 12869 12847 12911 12913
mulS 6 1
law 12915
subst 12866 10694 12847 12914 12916
intro 12917
gen 12918
mp 12850 12864 12919
gen 12920
mp 63 12845 12921
intro 12922
* 51 193
= 12924 193
imp 56 12925
all 12926
= 1208 0
ind 56
mp 12928 12929 1288
* 51 6
= 12931 1
+ 55 51
+ 342 51
= 12934 1
+ 55 0
s 12936
+ 342 0
s 12938
= 12939 1
s 55
= 343 193
refl 12941
law 12943
subst 12942 55 1 1099 12944
= 12939 193
add0 55
law 12947
refl 12937
law 12949
subst 12946 12936 55 12948 12950
subst 12940 12941 193 12945 12951
addS 55 0
law 12953
subst 12935 12937 193 12952 12954
mulS 51 1
law 12956
subst 12932 12933 193 12955 12957
intro 12958
gen 12959
mp 12927 12930 12960
mp 57 12923 12961
intro 12962
= 4695 1
+ 12599 1
+ 12605 5
= 12966 1
= 12966 13
refl 12965
law 12969
subst 12968 12599 0 12610 12970
subst 12967 2 1 12579 12971
mulS 1 0
law 12973
subst 12964 12965 1 12972 12974
gen 12975
mp 54 12963 12976
intro 12977
* 0 193
= 12979 0
imp 49 12980
all 12981
* 0 0
= 12983 0
ind 49
mul0 0
law 12986
mp 12984 12985 12987
* 0 6
= 12989 1
+ 48 0
+ 12816 0
= 12992 1
add0 48
law 12994
subst 12993 48 0 1099 12995
mulS 0 1
law 12997
subst 12990 12991 0 12996 12998
intro 12999
gen 13000
mp 12982 12988 13001
mp 50 12978 13002
intro 13003
= 113 25
imp 13005 9665
= 128 8
= 127 5
imp 13007 13008
all 13009
spec 40 17 1099
spec 13010 5 13011
spec 13006 1 13012
= 135 1
= 11855 1
spec 14 5 7352
subst 13015 13 8 13016 1099
subst 13014 42 8 13017 11891
mp 36 13013 13018
intro 13019
gen 13020
gen 13021
gen 13022
mp 47 13004 13023
intro 13024
+ 17 193
= 13026 11793
imp 13027 37
imp 38 13028
all 13029
= 7324 1308
imp 13031 104
ind 38
subst 12559 1308 1 7359 1099
subst 2132 7324 1 13034 11812
intro 13035
mp 13032 13033 13036
= 11850 9
inj 25 8
law 13039
+ 112 6
= 13041 1
subst 13042 11793 9 12798 1099
= 1 13041
addS 17 1
law 13045
refl 13026
law 13047
subst 13044 13026 11850 13046 13048
subst 11853 13026 9 13043 13049
mp 13038 13040 13050
mp 36 1099 13051
intro 13052
intro 13053
gen 13054
mp 13030 13037 13055
gen 13056
gen 13057
mp 41 13025 13058
intro 13059
+ 112 18
= 13061 1
+ 12674 5
= 13063 1
+ 4653 1
+ 17 112
+ 13066 1
= 13067 5408
spec 4600 17 4601
spec 13068 1 13069
= 13063 13
spec 3127 5 3128
refl 19
law 13073
subst 13071 18 4653 13072 13074
subst 13064 13065 31 13070 13075
= 1 13063
+ 12674 1
= 13078 5407
spec 5432 5 5433
spec 13079 1 13080
subst 13077 19 20 13081 13074
subst 13062 19 31 13076 13082
gen 13083
gen 13084
gen 13085
mp 35 13060 13086
intro 13087
+ 17 13
+ 135 17
= 1 13090
spec 5432 1 5433
spec 4599 5 13092
refl 26
law 13094
subst 13091 26 13089 13093 13095
= 13061 113
refl 20
law 13098
subst 13097 8 13 4913 13099
subst 13062 13089 26 13096 13100
subst 13064 20 26 13101 13081
gen 13102
gen 13103
gen 13104
mp 30 13088 13105
intro 13106
+ 18 193
+ 17 11793
= 13108 13109
imp 21 13110
all 13111
+ 8 0
+ 5 1308
= 13113 13114
ind 21
+ 18 0
= 13117 1
= 18 25
= 1 7324
refl 1308
law 13121
subst 13120 1308 1 7359 13122
refl 8
law 13124
subst 13119 1 1308 13123 13125
add0 8
law 13127
subst 13118 8 13114 13126 13128
mp 13115 13116 13129
+ 12674 6
= 13131 1
s 19
s 13063
= 13134 1
s 20
s 13061
= 13137 1
+ 17 9
+ 112 12749
= 13140 113
= 1 11807
subst 13142 11793 9 12798 11823
refl 13139
law 13144
subst 13141 9 11793 13143 13145
= 1 13140
addS 17 8
law 13148
subst 13147 13139 13136 13149 13145
subst 13138 13139 13109 13146 13150
= 13134 193
refl 13133
law 13153
subst 13152 19 20 1099 13154
subst 13135 13136 13109 13151 13155
addS 18 1
law 13157
subst 13132 13133 13109 13156 13158
intro 13159
gen 13160
mp 13112 13130 13161
gen 13162
gen 13163
mp 24 13107 13164
intro 13165
= 11793 7294
imp 14 13167
all 13168
= 1308 2
ind 14
+ 0 5
= 1 13172
refl 2
law 13174
subst 13173 2 1 12579 13175
subst 12557 1 2 13176 7359
mp 13170 13171 13177
= 12749 1
s 13
= 1 7297
spec 11 1 1099
spec 10 5 13182
subst 13181 7294 13180 13183 7371
= 12749 193
refl 9
law 13186
subst 13185 8 13 1099 13187
subst 13179 13180 7294 13184 13188
subst 11808 9 7294 13189 12798
intro 13190
gen 13191
mp 13169 13178 13192
gen 13193
mp 16 13166 13194
intro 13195
+ 6 193
s 11793
= 13197 13198
imp 10 13199
all 13200
+ 193 0
= 13202 7356
ind 10
+ 6 0
= 13205 1
subst 11744 1 1308 13123 11769
add0 193
law 13208
subst 13206 193 7356 13207 13209
mp 13203 13204 13210
+ 168 6
= 13212 1
s 7
s 7300
= 13215 1
s 9
s 12749
= 13218 193
refl 13217
law 13220
subst 13219 9 11793 13143 13221
= 13215 193
refl 13214
law 13224
subst 13223 7 9 1099 13225
subst 13216 13217 13198 13222 13226
addS 6 1
law 13228
subst 13213 13214 13198 13227 13229
intro 13230
gen 13231
mp 13201 13211 13232
gen 13233
mp 12 13196 13234
intro 13235
+ 0 193
= 13237 193
imp 3 13238
all 13239
= 1305 0
ind 3
mp 13241 13242 1307
+ 0 6
= 13244 1
s 2
s 13172
= 13247 193
refl 13246
law 13249
subst 13248 2 1 1099 13250
addS 0 1
law 13252
subst 13245 13246 193 13251 13253
intro 13254
gen 13255
mp 13240 13243 13256
mp 4 13236 13257"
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
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (Nat.succ 0)) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4))) → False)) → False) → False)) → False)) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3)))) → False)) → False) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n5 : Nat, ((n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)) → False)) → False) → False)) → False)) → False)) → False))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = 0))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (Nat.succ 0))) → (((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ n4)) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + (Nat.succ n4)))))) ∧ ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n3)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → (((n5 = (Nat.succ 0)) → False) → (n5 = n3))))) → False) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n5 : Nat, (n1 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n4)))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)))))))) → (n0 = 0))) :=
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
