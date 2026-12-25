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
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n3
= 12 13
imp 14 7
all 15
imp 16 7
= 3 1
imp 18 7
= 3 5
imp 19 20
imp 17 21
all 22
imp 23 7
imp 10 24
imp 25 7
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
* 3 28
+ 33 1
= 5 34
imp 35 7
all 36
imp 37 7
imp 38 7
imp 32 39
imp 40 7
s 5
+ 42 3
v n6
= 43 44
imp 45 7
all 46
imp 47 7
s 11
+ 49 3
* 42 13
s 51
= 50 52
imp 53 7
all 54
imp 55 7
v n4
* 3 52
+ 58 11
= 57 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 56 64
imp 65 7
v n7
* 11 67
s 68
+ 69 3
s 42
* 71 13
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 57 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 48 87
all 88
all 89
s 13
+ 91 3
s 57
* 93 11
s 94
= 92 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 13
= 5 101
imp 102 7
all 103
imp 104 7
imp 105 7
imp 99 106
imp 107 7
imp 108 7
imp 90 109
imp 110 7
imp 111 7
imp 41 112
imp 113 7
imp 114 7
all 115
imp 116 7
imp 117 7
all 118
imp 119 7
* 57 3
= 121 11
imp 122 7
all 123
imp 124 7
imp 120 125
all 126
imp 127 7
+ 44 1
= 43 129
imp 130 7
all 131
imp 132 7
imp 133 87
all 134
all 135
+ 57 1
s 137
* 138 11
s 139
= 92 140
imp 141 7
all 142
imp 143 7
* 3 140
+ 145 13
= 5 146
imp 147 7
all 148
imp 149 7
imp 150 7
imp 144 151
imp 152 7
imp 153 7
imp 136 154
imp 155 7
imp 156 7
imp 41 157
imp 158 7
imp 159 7
all 160
imp 161 7
imp 162 7
all 163
imp 164 7
imp 165 125
all 166
= 13 3
imp 165 168
all 169
imp 167 170
imp 128 171
imp 26 172
all 173
all 174
all 175"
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
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
s 51
+ 246 1
* 51 5
s 248
= 247 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
= 184 0
imp 263 89
all 264
imp 265 89
* 183 127
s 267
= 7 268
imp 269 89
all 270
imp 271 89
* 1 268
+ 273 5
= 142 274
imp 275 89
all 276
imp 277 89
imp 278 89
imp 272 279
imp 280 89
v n5
* 5 282
s 283
+ 284 1
s 183
* 286 127
s 287
= 285 288
imp 289 89
all 290
imp 291 89
* 1 288
+ 293 283
= 142 294
imp 295 89
all 296
imp 297 89
imp 298 89
imp 292 299
imp 300 89
imp 281 301
imp 266 302
all 303
all 304
imp 262 89
imp 305 306
imp 307 89
imp 308 89
imp 262 309
imp 310 89
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
all 317
+ 51 1
= 319 6
imp 320 89
all 321
imp 322 89
all 323
= 319 17
imp 325 89
all 326
imp 327 89
= 319 5
imp 329 89
all 330
imp 331 89
= 319 69
imp 333 89
all 334
imp 335 89
imp 332 336
imp 328 337
all 338
all 339
* 127 1
= 341 17
imp 342 89
all 343
imp 344 89
= 341 69
imp 346 89
all 347
imp 348 89
imp 345 349
all 350
all 351
all 352
imp 188 123
all 354
all 355
= 25 69
imp 357 89
all 358
imp 359 89
imp 332 360
all 361
all 362
= 8 127
imp 364 89
all 365
imp 366 89
= 59 17
imp 368 89
all 369
imp 370 89
imp 367 371
imp 332 372
all 373
imp 136 89
imp 374 375
imp 376 89
imp 377 89
imp 332 378
imp 379 89
imp 380 89
all 381
imp 382 89
all 383
all 384
s 127
= 7 386
imp 387 89
all 388
imp 389 89
* 386 1
+ 391 5
= 392 17
imp 393 89
all 394
imp 395 89
imp 396 89
imp 390 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
* 268 1
+ 405 5
= 406 142
imp 407 89
all 408
imp 409 89
imp 410 89
imp 272 411
imp 412 89
imp 413 281
all 414
all 415
all 416
all 417
imp 281 89
all 419
imp 420 89
all 421
all 422
all 423
imp 332 212
all 425
* 5 5
* 5 427
s 428
= 58 429
imp 430 89
all 431
imp 432 89
imp 332 433
all 434
* 127 17
* 436 59
* 163 70
= 437 438
all 439
all 440
all 441
all 442
= 319 142
imp 444 89
all 445
imp 446 89
= 8 142
imp 448 89
all 449
imp 450 89
= 59 282
imp 452 89
all 453
imp 454 89
imp 451 455
imp 332 456
all 457
= 25 127
imp 459 89
all 460
imp 461 89
= 7 17
imp 463 89
all 464
imp 465 89
* 183 282
s 467
* 468 5
* 386 282
s 470
* 471 1
s 472
= 469 473
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 466 480
imp 462 481
imp 458 482
imp 447 483
all 484
all 485
all 486
all 487
s 70
* 5 489
+ 490 1
* 17 491
s 492
s 69
* 494 489
= 493 495
all 496
all 497
all 498
= 59 127
imp 500 89
all 501
imp 502 89
imp 219 503
imp 332 504
all 505
= 7 127
imp 507 89
all 508
imp 509 89
* 6 142
s 511
* 512 1
* 386 142
s 514
* 515 17
s 516
= 513 517
imp 518 89
all 519
imp 520 89
imp 510 521
all 522
imp 523 89
all 524
imp 525 89
imp 506 526
imp 328 527
all 528
all 529
s 391
+ 436 5
* 531 532
+ 17 533
* 1 532
+ 535 17
* 536 386
+ 537 5
= 534 538
all 539
all 540
all 541
all 542
= 184 515
imp 544 89
all 545
imp 546 89
* 1 515
+ 548 17
= 282 549
imp 550 89
all 551
imp 552 89
imp 553 89
imp 547 554
imp 555 89
* 515 1
= 557 5
imp 558 89
all 559
imp 560 89
+ 282 5
= 562 549
imp 563 89
all 564
imp 565 89
imp 566 89
imp 547 567
imp 568 89
imp 561 569
imp 556 570
all 571
all 572
all 573
all 574
all 575
= 319 127
imp 577 89
all 578
imp 579 89
= 59 142
imp 581 89
all 582
imp 583 89
imp 367 584
imp 332 585
all 586
= 5 549
imp 588 89
all 589
imp 590 89
imp 591 89
imp 547 592
imp 593 89
= 184 282
imp 595 89
all 596
imp 597 89
v n6
* 183 599
s 600
= 7 601
imp 602 89
all 603
imp 604 89
v n7
* 1 601
+ 607 5
= 606 608
imp 609 89
all 610
imp 611 89
imp 612 89
imp 605 613
imp 614 89
= 127 608
imp 616 89
all 617
imp 618 89
imp 619 89
imp 605 620
imp 621 89
imp 615 622
imp 598 623
all 624
all 625
imp 626 89
imp 594 627
imp 628 89
imp 629 89
all 630
imp 631 89
imp 367 632
imp 587 633
imp 580 634
all 635
all 636
all 637
all 638
imp 281 451
all 640
all 641
all 642
all 643
imp 215 466
all 645
all 646
s 142
+ 648 1
s 282
= 649 650
imp 651 89
all 652
imp 653 89
* 648 5
+ 655 127
= 656 282
* 648 1
+ 658 17
= 659 282
imp 660 219
imp 657 661
imp 654 662
all 663
all 664
all 665
all 666
all 667
all 668
= 184 386
imp 670 89
all 671
imp 672 89
+ 391 17
= 674 142
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
= 392 142
imp 682 89
all 683
imp 684 89
imp 685 89
imp 390 686
imp 687 89
imp 688 119
imp 681 689
all 690
all 691
all 692
all 693
imp 281 413
all 695
all 696
all 697
all 698
= 7 515
imp 700 89
all 701
imp 702 89
+ 548 5
= 282 704
imp 705 89
all 706
imp 707 89
imp 708 89
imp 703 709
imp 710 89
imp 711 119
imp 556 712
all 713
all 714
all 715
all 716
all 717
= 143 5
imp 719 89
all 720
imp 721 89
* 183 142
s 723
= 7 724
imp 725 89
all 726
imp 727 89
* 1 724
+ 729 5
= 127 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 728 735
imp 736 89
imp 615 737
imp 598 738
all 739
all 740
imp 741 89
all 742
imp 743 89
imp 722 744
imp 374 745
imp 332 746
all 747
all 748
all 749
all 750
+ 386 1
s 655
= 752 753
imp 754 89
all 755
imp 756 89
* 1 753
+ 758 127
= 17 759
imp 760 89
all 761
imp 762 89
imp 763 89
imp 757 764
imp 765 89
= 184 599
imp 767 89
all 768
imp 769 89
* 183 606
s 771
= 7 772
imp 773 89
all 774
imp 775 89
v n8
* 1 772
+ 778 5
= 777 779
imp 780 89
all 781
imp 782 89
imp 783 89
imp 776 784
imp 785 89
imp 786 281
imp 770 787
all 788
all 789
imp 790 89
imp 766 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
all 799
all 800
all 801
all 802
* 183 777
s 804
= 7 805
imp 806 89
all 807
imp 808 89
v n9
* 1 805
+ 811 5
= 810 812
imp 813 89
all 814
imp 815 89
imp 816 89
imp 809 817
imp 818 89
imp 819 615
imp 598 820
all 821
all 822
= 184 127
imp 824 89
all 825
imp 826 89
= 282 730
imp 828 89
all 829
imp 830 89
imp 831 89
imp 728 832
imp 833 89
imp 834 615
imp 827 835
imp 823 836
all 837
all 838
all 839
all 840
all 841
all 842
all 843
* 5 606
s 845
+ 846 1
= 847 288
imp 848 89
all 849
imp 850 89
+ 293 845
= 142 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 851 857
imp 858 89
imp 281 859
imp 770 860
all 861
all 862
imp 766 89
imp 863 864
imp 865 89
imp 866 89
imp 262 867
imp 868 89
imp 869 89
all 870
imp 871 89
imp 872 89
all 873
imp 874 89
s 599
= 184 876
imp 877 89
all 878
imp 879 89
imp 880 860
all 881
all 882
* 127 282
s 884
+ 885 1
s 648
* 887 5
s 888
= 886 889
imp 890 89
all 891
imp 892 89
* 1 889
+ 894 884
= 17 895
imp 896 89
all 897
imp 898 89
imp 899 89
imp 893 900
imp 901 89
imp 902 89
imp 883 903
imp 904 89
imp 905 89
imp 262 906
imp 907 89
imp 908 89
all 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 875 914
all 915
all 916
all 917
imp 875 89
all 919
imp 920 89
all 921
all 922
= 70 5
imp 924 89
all 925
imp 926 89
imp 207 123
imp 927 928
all 929
all 930
= 48 5
imp 932 89
all 933
imp 934 89
imp 935 206
all 936
imp 371 119
imp 927 938
all 939
all 940
= 59 51
imp 942 89
all 943
imp 944 89
= 1 51
imp 945 946
all 947
* 5 599
s 949
+ 950 1
= 951 288
imp 952 89
all 953
imp 954 89
+ 293 949
= 142 956
imp 957 89
all 958
imp 959 89
imp 960 89
imp 955 961
imp 962 89
imp 281 963
imp 266 964
all 965
all 966
= 752 249
imp 968 89
all 969
imp 970 89
+ 254 127
= 17 972
imp 973 89
all 974
imp 975 89
imp 976 89
imp 971 977
imp 978 89
imp 979 89
imp 967 980
imp 981 89
imp 982 89
imp 262 983
imp 984 89
imp 985 89
all 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 946
all 992
all 993
= 247 5
imp 995 89
all 996
imp 997 89
imp 946 89
= 1 5
imp 999 1000
imp 371 1001
all 1002
imp 1003 89
imp 998 1004
imp 1005 89
imp 1006 89
imp 1000 89
imp 1008 89
imp 999 1009
imp 1010 89
imp 1011 89
imp 371 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1007 1017
imp 998 1018
all 1019
= 5 0
imp 1021 89
imp 207 1022
imp 927 1023
all 1024
all 1025
imp 466 89
imp 998 1027
imp 1028 89
imp 1029 89
imp 371 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1007 1035
imp 998 1036
all 1037
= 341 5
imp 1039 89
all 1040
imp 1041 89
imp 927 1042
imp 345 1043
all 1044
all 1045
all 1046
* 0 0
+ 1048 1
= 1049 0
imp 1050 89
all 1051
imp 1052 89
* 51 51
= 319 1054
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1053 1059
imp 1060 89
imp 201 89
imp 1062 219
all 1063
all 1064
s 427
+ 1066 1
* 6 6
= 1067 1068
imp 1069 89
all 1070
imp 1071 89
all 1072
+ 427 1
= 1074 427
imp 1075 89
all 1076
imp 1077 89
imp 1072 89
imp 1078 1079
imp 1080 89
all 1081
= 1074 17
imp 1083 89
all 1084
imp 1085 89
= 184 1068
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1086 1091
imp 1092 89
= 1074 386
imp 1094 89
all 1095
imp 1096 89
s 386
+ 1098 1
= 1099 1068
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
imp 1097 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1093 1109
all 1110
all 1111
imp 1093 89
all 1113
imp 1114 89
all 1115
= 5 51
imp 1117 89
imp 202 1007
imp 1118 1119
imp 927 1120
all 1121
all 1122
= 247 17
imp 1124 89
all 1125
imp 1126 89
imp 201 1007
imp 1127 1128
imp 927 1129
all 1130
all 1131
= 649 127
imp 1133 89
all 1134
imp 1135 89
s 161
+ 1137 1
= 1138 163
imp 1139 89
all 1140
imp 1141 89
imp 123 1142
imp 328 1143
imp 1136 1144
all 1145
all 1146
all 1147
all 1148
= 7 427
imp 1150 89
all 1151
imp 1152 89
imp 998 1153
all 1154
imp 1093 466
imp 1127 1156
all 1157
all 1158
all 1156
imp 998 1160
all 1161
* 17 17
+ 1163 1
= 1164 127
imp 1165 89
all 1166
imp 1167 89
= 1074 127
imp 1169 89
all 1170
imp 1171 89
= 752 1068
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1172 1177
imp 1178 89
imp 1179 123
imp 1168 1180
all 1181
all 1182
all 1183
all 1180
imp 371 89
imp 1185 1186
imp 998 1187
all 1188
imp 1189 89
imp 998 1190
imp 1191 89
imp 1006 1192
imp 1192 1006
imp 1194 89
imp 1193 1195
imp 1196 89
all 1197
imp 503 89
imp 219 1199
imp 998 1200
all 1201
= 1 17
imp 999 1203
imp 503 1204
all 1205
imp 1206 89
imp 1127 1207
imp 1208 89
imp 1202 1209
imp 1090 1210
imp 1127 1211
all 1212
all 1213
= 247 246
imp 1215 89
all 1216
imp 1217 89
= 59 246
imp 1219 89
all 1220
imp 1221 89
= 1 246
imp 999 1223
imp 1222 1224
all 1225
imp 1226 89
imp 1218 1227
imp 1228 89
imp 1006 1186
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 999 1234
all 1235
imp 927 119
imp 119 927
imp 1238 89
imp 1237 1239
imp 1240 89
imp 1006 1241
imp 1209 1242
all 1243
all 1244
imp 231 89
all 1246
imp 1247 89
imp 1248 206
all 1249
imp 371 371
imp 102 1251
all 1252
imp 1253 89
imp 92 1254
imp 1255 89
imp 1256 89
imp 102 1257
imp 1258 89
all 1259
+ 69 1
= 1261 127
imp 1262 89
imp 510 1263
imp 1264 89
imp 1265 89
all 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 332 1271
all 1272
all 1273
= 17 0
= 1 127
imp 1275 1276
+ 341 5
= 1278 142
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
imp 510 1283
imp 1284 89
imp 580 1285
imp 1286 89
imp 1277 1287
imp 1288 89
imp 1265 1289
all 1290
all 1291
all 1292
all 1293
imp 1021 1203
+ 70 5
= 1296 127
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 466 1301
imp 1302 89
imp 328 1303
imp 1304 89
imp 1295 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
all 1310
all 1311
imp 503 371
imp 584 1313
all 1314
imp 1315 89
imp 371 1316
imp 1317 89
imp 1318 89
imp 503 1319
imp 1320 89
imp 584 371
imp 503 1322
all 1323
imp 1324 89
imp 503 1325
imp 1326 89
imp 1327 89
imp 371 1328
imp 1329 89
imp 1321 1330
all 1331
all 1332
all 1333
= 341 18
imp 1335 89
all 1336
imp 1337 89
imp 1338 1042
imp 345 1339
all 1340
all 1341
all 1342
imp 1338 345
imp 1042 1344
all 1345
all 1346
all 1347
+ 17 163
+ 0 341
= 1349 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 927
all 1358
all 1359
* 282 5
+ 142 1361
* 282 1
+ 127 1363
= 1362 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
all 1369
imp 1370 89
+ 127 1361
+ 17 1363
= 1372 1373
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
= 1362 1373
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1380 1387
imp 1371 1388
all 1389
all 1390
all 1391
all 1392
* 142 5
+ 127 1394
* 142 1
+ 17 1396
= 1395 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
+ 17 1394
+ 127 1396
= 1405 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1404 1413
all 1414
all 1415
all 1416
= 1396 127
imp 1418 89
all 1419
imp 1420 89
imp 1404 1380
imp 1421 1422
all 1423
all 1424
all 1425
all 1426
imp 927 1357
all 1428
all 1429
imp 455 371
imp 584 1431
all 1432
imp 1433 89
imp 584 1434
imp 1435 89
imp 1436 89
imp 503 1437
imp 1438 89
imp 503 1431
all 1440
imp 1441 89
imp 584 1442
imp 1443 89
imp 1444 89
imp 371 1445
imp 1446 89
imp 1439 1447
imp 1371 1448
all 1449
all 1450
all 1451
all 1452
imp 1275 1021
= 7 142
imp 1455 89
all 1456
imp 1457 89
+ 436 1
= 1459 142
imp 1460 89
imp 1458 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 580 1466
imp 1467 89
imp 1454 1468
imp 1469 89
imp 1265 1470
all 1471
all 1472
all 1473
all 1474
imp 1021 206
imp 328 1268
imp 1477 89
imp 1476 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
all 1483
all 1484
= 752 282
imp 1486 89
all 1487
imp 1488 89
* 142 127
+ 1490 17
= 1491 282
imp 1492 89
imp 1489 1493
imp 1494 89
= 7 282
imp 1496 89
all 1497
imp 1498 89
+ 1394 1
= 1500 282
imp 1501 89
imp 1499 1502
imp 1503 89
= 127 5
= 17 1
imp 1506 89
imp 1505 1507
imp 1508 89
imp 1504 1509
imp 1495 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
imp 1289 1265
imp 1470 1518
imp 580 1519
all 1520
all 1521
all 1522
all 1523
imp 1289 1262
imp 1470 1525
all 1526
all 1527
all 1528
all 1529
+ 142 341
= 1349 1531
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1307 1538
all 1539
all 1540
all 1541
= 127 0
= 5 17
imp 1543 1544
= 184 142
imp 1546 89
all 1547
imp 1548 89
+ 1396 17
= 1550 127
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 447 1557
imp 1558 89
imp 1545 1559
imp 1560 89
imp 455 1322
all 1562
imp 1563 89
imp 503 1564
imp 1565 89
imp 1566 89
imp 584 1567
imp 1568 89
imp 1447 1569
imp 1561 1570
all 1571
all 1572
all 1573
all 1574
imp 1321 89
all 1576
imp 1577 89
imp 462 1578
all 1579
all 1580
all 1581
all 1578
all 1583
* 436 1
= 1585 163
imp 1586 89
all 1587
imp 1588 89
imp 927 1589
all 1590
all 1591
all 1592
imp 1275 89
imp 1589 927
imp 1594 1595
all 1596
all 1597
all 1598
= 341 282
imp 1600 89
all 1601
imp 1602 89
= 341 142
imp 1604 89
all 1605
imp 1606 89
= 59 599
imp 1608 89
all 1609
imp 1610 89
imp 455 584
imp 1611 1612
all 1613
imp 1614 89
imp 1607 1615
imp 1616 89
imp 1617 89
imp 1603 1618
imp 1619 89
* 17 282
= 59 1621
imp 1622 89
all 1623
imp 1624 89
* 17 142
= 59 1626
imp 1627 89
all 1628
imp 1629 89
* 17 127
= 59 1631
imp 1632 89
all 1633
imp 1634 89
imp 1630 1635
imp 1625 1636
imp 1620 1637
all 1638
all 1639
all 1640
all 1641
all 1642
all 1238
all 1644
imp 371 946
imp 503 1646
all 1647
= 55 17
imp 1649 89
all 1650
imp 1651 89
imp 371 945
imp 503 1653
all 1654
imp 1655 89
imp 97 1656
imp 1657 89
imp 1658 89
imp 1652 1659
imp 1660 89
imp 1648 1661
all 1662
all 1663
imp 503 946
imp 371 1665
all 1666
= 59 436
imp 1668 89
all 1669
imp 1670 89
imp 1671 503
imp 503 1671
imp 1673 89
imp 1672 1674
imp 1675 89
imp 1667 1676
all 1677
all 1678
all 1679
imp 584 946
imp 371 1681
all 1682
imp 1671 371
imp 371 1671
imp 1685 89
imp 1684 1686
imp 1687 89
imp 1683 1688
all 1689
all 1690
all 1691
= 247 127
imp 1693 89
all 1694
imp 1695 89
imp 999 1276
imp 584 1697
all 1698
imp 1699 89
imp 1696 1700
imp 1701 89
imp 345 89
imp 1703 1042
imp 349 1704
imp 1704 349
imp 1706 89
imp 1705 1707
imp 1708 89
imp 1702 1709
all 1710
all 1711
all 1712
= 752 889
imp 1714 89
all 1715
imp 1716 89
+ 894 127
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
imp 883 1726
imp 1727 89
imp 1728 89
imp 262 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
= 184 606
imp 1738 89
all 1739
imp 1740 89
* 5 777
s 1742
+ 1743 1
= 1744 288
imp 1745 89
all 1746
imp 1747 89
+ 293 1742
= 142 1749
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1748 1754
imp 1755 89
imp 281 1756
imp 1741 1757
all 1758
all 1759
* 650 5
s 1761
= 752 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 127
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1760 1776
imp 1777 89
imp 1778 89
imp 262 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
* 1 127
= 5 1788
imp 1789 89
imp 1787 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1737 1795
all 1796
all 1797
all 1798
= 649 1762
imp 1800 89
all 1801
imp 1802 89
+ 1767 142
= 17 1804
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
imp 1803 1809
imp 1810 89
imp 1811 89
imp 1760 1812
imp 1813 89
imp 1814 89
imp 262 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
all 1821
imp 1822 89
imp 1787 119
imp 1823 1824
all 1825
all 1826
all 1827
all 1828
s 606
= 184 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 1757
all 1835
all 1836
s 650
* 1838 5
s 1839
= 752 1840
imp 1841 89
all 1842
imp 1843 89
* 1 1840
+ 1845 127
= 17 1846
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1844 1851
imp 1852 89
imp 1853 89
imp 1837 1854
imp 1855 89
imp 1856 89
imp 262 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
* 5 127
= 1 1866
imp 1865 1867
imp 1823 1868
all 1869
all 1870
all 1871
all 1872
= 1396 5
imp 1874 89
all 1875
imp 1876 89
imp 1877 1421
imp 875 1878
all 1879
all 1880
imp 1209 1881
all 1882
all 1883
v n10
* 5 1885
s 1886
+ 1887 1
= 1888 288
imp 1889 89
all 1890
imp 1891 89
+ 293 1886
= 142 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 281 1900
imp 770 1901
all 1902
all 1903
imp 1904 864
imp 1905 89
imp 1906 89
imp 262 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 127 1
imp 1915 1916
all 1917
imp 1918 89
imp 451 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 927 1924
imp 1787 1925
all 1926
all 1927
all 1928
imp 1006 1929
all 1930
* 5 810
s 1932
+ 1933 1
= 1934 288
imp 1935 89
all 1936
imp 1937 89
+ 293 1932
= 142 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 281 1946
imp 770 1947
all 1948
all 1949
imp 1950 864
imp 1951 89
imp 1952 89
imp 262 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
+ 777 599
= 184 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 1947
all 1967
all 1968
* 282 127
s 1970
+ 1971 1
+ 599 142
s 1973
* 1974 5
s 1975
= 1972 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 1970
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1969 1990
imp 1991 89
imp 1992 89
imp 262 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 1961 2001
all 2002
all 2003
imp 875 2004
all 2005
all 2006
all 2007
= 184 777
imp 2009 89
all 2010
imp 2011 89
imp 2012 1947
all 2013
all 2014
* 876 5
s 2016
= 649 2017
imp 2018 89
all 2019
imp 2020 89
* 1 2017
+ 2022 142
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2021 2028
imp 2029 89
imp 2030 89
imp 2015 2031
imp 2032 89
imp 2033 89
imp 262 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 1741 1947
all 2043
all 2044
imp 2045 1776
imp 2046 89
imp 2047 89
imp 262 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 927
imp 2042 2057
imp 147 2058
all 2059
all 2060
all 2061
all 2062
all 2063
imp 1787 927
all 2065
imp 1961 1506
all 2067
imp 2068 89
imp 367 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2066 2074
imp 2074 2066
imp 2076 89
imp 2075 2077
imp 2078 89
imp 1702 2079
all 2080
all 2081
all 2082
= 8 183
imp 2084 89
all 2085
imp 2086 89
imp 770 1757
all 2088
all 2089
imp 2090 864
imp 2091 89
imp 2092 89
imp 262 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
= 142 1
imp 2101 2102
all 2103
imp 2104 89
imp 2087 2105
imp 2106 89
imp 2107 89
all 2108
imp 1737 1877
all 2110
imp 2109 89
imp 2111 2112
imp 2112 2111
imp 2114 89
imp 2113 2115
imp 1865 927
all 2117
= 8 386
imp 2119 89
all 2120
imp 2121 89
imp 2122 2069
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2118 2127
imp 2127 2118
imp 2129 89
imp 2128 2130
imp 2131 89
imp 1702 2132
= 247 142
imp 2134 89
all 2135
imp 2136 89
= 1 142
imp 999 2138
imp 455 2139
all 2140
imp 2141 89
imp 2137 2142
imp 2143 89
all 2057
imp 1915 1506
all 2146
imp 2147 89
imp 367 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2145 2153
imp 2153 2145
imp 2155 89
imp 2154 2156
imp 2157 89
imp 2144 2158
all 2159
hyp
spec 2082 5 2161
spec 2160 208 2162
spec 2133 17 2163
mp 1209 2164 2161
mp 2113 2161 2161
intro 2166
intro 2167
mp 2116 2165 2168
intro 2169
dne 2170
+ 599 51
= 184 2172
imp 2173 89
all 2174
imp 2175 89
imp 2176 860
all 2177
all 2178
+ 142 51
s 2180
* 2181 5
s 2182
= 752 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 127
= 17 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
imp 2196 89
imp 2179 2197
imp 2198 89
imp 2199 89
imp 262 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
+ 606 51
= 184 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 1757
all 2214
all 2215
+ 282 51
s 2217
* 2218 5
s 2219
= 752 2220
imp 2221 89
all 2222
imp 2223 89
* 1 2220
+ 2225 127
= 17 2226
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
imp 2224 2231
imp 2232 89
imp 2233 89
imp 2216 2234
imp 2235 89
imp 2236 89
imp 262 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
= 1363 5
imp 2246 89
all 2247
imp 2248 89
imp 2245 2249
spec 2250 1 2161
imp 598 1757
all 2252
all 2253
* 386 5
s 2255
= 649 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 142
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
imp 2269 89
imp 2254 2270
imp 2271 89
imp 2272 89
imp 262 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
+ 5 51
= 183 1
+ 51 5
+ 17 51
= 1 2285
= 25 42
spec 15 5 2161
spec 2287 51 2288
refl 2282
law 2290
subst 2286 2282 2284 2289 2291
= 2285 1
+ 5 0
s 2294
+ 17 0
s 2296
= 2297 208
add0 5
law 2299
refl 2295
law 2301
subst 2298 2294 5 2300 2302
addS 5 0
law 2304
subst 2293 2295 6 2303 2305
subst 2286 2282 6 2306 2291
subst 2283 2282 2284 2289 2307
subst 2283 2284 2282 2292 2308
subst 2281 6 2282 2309 2161
mp 2208 2251 2310
intro 2311
gen 2312
mp 2111 2171 2313
imp 2245 2102
all 2315
= 282 1
imp 2056 2317
spec 2318 1 2161
imp 598 1947
all 2320
all 2321
imp 2322 2270
imp 2323 89
imp 2324 89
imp 262 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
+ 127 51
= 2334 1
= 752 17
imp 2336 89
all 2337
imp 2338 89
= 25 386
imp 2340 89
all 2341
imp 2342 89
imp 367 1506
imp 136 2344
spec 229 5 2161
spec 2345 183 2346
mp 2343 2347 2161
imp 462 89
imp 375 510
spec 646 5 2161
spec 2350 17 2351
= 752 2017
imp 2353 89
all 2354
imp 2355 89
+ 2022 127
= 17 2357
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
imp 2356 2362
imp 2363 89
imp 2364 89
imp 2015 2365
imp 2366 89
imp 2367 89
imp 262 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
* 599 1
= 2377 5
imp 2378 89
all 2379
imp 2380 89
imp 2376 2381
all 2382
= 599 1
imp 1915 2384
all 2385
imp 2386 89
imp 451 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2383 2392
imp 2392 2383
imp 2394 89
imp 2393 2395
= 247 282
imp 2397 89
all 2398
imp 2399 89
= 1 282
imp 999 2401
imp 1611 2402
all 2403
imp 2404 89
imp 2400 2405
imp 2406 89
= 184 810
imp 2408 89
all 2409
imp 2410 89
imp 2411 1901
all 2412
all 2413
* 1830 5
s 2415
= 752 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 127
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2414 2430
imp 2431 89
imp 2432 89
imp 262 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 927
all 2442
= 8 282
imp 2444 89
all 2445
imp 2446 89
v n11
* 5 2448
s 2449
+ 2450 1
= 2451 288
imp 2452 89
all 2453
imp 2454 89
+ 293 2449
= 142 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 281 2463
imp 770 2464
all 2465
all 2466
imp 2467 864
imp 2468 89
imp 2469 89
imp 262 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 1506
all 2479
imp 2480 89
imp 2447 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2443 2486
imp 2486 2443
imp 2488 89
imp 2487 2489
imp 2490 89
imp 2407 2491
= 247 599
imp 2493 89
all 2494
imp 2495 89
= 59 606
imp 2497 89
all 2498
imp 2499 89
= 1 599
imp 999 2501
imp 2500 2502
all 2503
imp 2504 89
imp 2496 2505
imp 2506 89
imp 1741 2464
all 2508
all 2509
imp 2510 1776
imp 2511 89
imp 2512 89
imp 262 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 927
all 2522
v n12
* 5 2524
s 2525
+ 2526 1
= 2527 288
imp 2528 89
all 2529
imp 2530 89
+ 293 2525
= 142 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 281 2539
imp 770 2540
all 2541
all 2542
imp 2543 864
imp 2544 89
imp 2545 89
imp 262 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 1506
all 2555
imp 2556 89
imp 367 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2523 2562
imp 2562 2523
imp 2564 89
imp 2563 2565
imp 2566 89
imp 2507 2567
all 2568
spec 2082 127 2161
spec 2569 17 2570
spec 2492 142 2571
mp 2144 2572 2161
mp 2394 2161 2161
intro 2574
intro 2575
mp 2396 2573 2576
intro 2577
dne 2578
all 2318
imp 2580 89
imp 462 2581
imp 2582 89
spec 2390 5 2161
mp 462 2161 2161
mp 2580 2585 2161
intro 2586
mp 2583 2584 2587
intro 2588
mp 2392 2579 2589
mp 2383 2161 2590
intro 2591
mp 2349 2352 2592
mp 2339 2348 2593
refl 5
law 2595
subst 1203 5 183 2594 2596
+ 51 17
= 1 386
= 386 1
+ 1 127
= 128 2601
spec 15 17 2161
spec 2602 51 2603
= 1 2334
+ 127 0
s 2606
= 2607 208
add0 17
law 2609
refl 2297
law 2611
subst 2608 2296 17 2610 2612
addS 17 0
law 2614
subst 2335 2297 183 2613 2615
refl 2285
law 2617
subst 2605 2285 183 2616 2618
subst 2600 2285 2598 2604 2619
refl 183
law 2621
subst 2599 183 2598 2620 2622
subst 2335 2598 183 2623 2604
subst 2335 183 5 2597 2624
subst 2333 2285 5 2625 2161
mp 2101 2319 2626
intro 2627
gen 2628
intro 2629
mp 2104 2161 2161
intro 2631
intro 2632
mp 2106 2161 2633
intro 2634
dne 2635
mp 2104 2630 2636
intro 2637
mp 2087 2161 2161
intro 2639
intro 2640
mp 2106 2161 2641
intro 2642
dne 2643
mp 2087 2638 2644
intro 2645
mp 2107 2646 2161
mp 2316 2161 2647
intro 2648
gen 2649
mp 2109 2314 2650
intro 2651
dne 2652
intro 2653
intro 2654
intro 2655
gen 2656
gen 2657
gen 2658
intro 2659
imp 1787 89
all 2661
imp 1961 89
all 2663
imp 2664 89
spec 922 17 2161
spec 2665 5 2666
imp 2478 2102
all 2668
imp 2669 89
imp 2447 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 1042 2675
imp 2376 2676
= 8 599
imp 2678 89
all 2679
imp 2680 89
imp 2554 1916
all 2682
imp 2683 89
imp 2681 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 927 2689
imp 2441 2690
all 2691
v n13
* 5 2693
s 2694
+ 2695 1
= 2696 288
imp 2697 89
all 2698
imp 2699 89
+ 293 2694
= 142 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 281 2708
imp 770 2709
all 2710
all 2711
imp 2712 864
imp 2713 89
imp 2714 89
imp 262 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 1916
all 2724
imp 2725 89
imp 451 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 927 2731
imp 2521 2732
all 2733
all 2734
spec 1930 127 2161
mp 2144 2736 2161
spec 2735 17 2737
spec 2692 5 2738
spec 2677 1 2739
mp 1787 2740 2161
imp 2376 1042
spec 2742 1 2161
mp 1787 2743 2161
mp 927 2741 2744
mp 1924 2161 2745
intro 2746
gen 2747
mp 2662 2667 2748
intro 2749
dne 2750
intro 2751
mp 2075 2161 2752
imp 1915 89
all 2754
imp 2478 89
all 2756
imp 2757 89
spec 922 142 2161
spec 2758 1 2759
imp 2521 2102
spec 2761 1 2161
mp 1915 2762 2161
refl 127
law 2764
subst 2138 127 1 2763 2765
+ 650 1
= 2767 2416
imp 2768 89
all 2769
imp 2770 89
+ 2421 282
= 17 2772
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
imp 2771 2777
imp 2778 89
imp 2779 89
imp 2414 2780
imp 2781 89
imp 2782 89
imp 262 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
= 25 282
imp 2792 89
all 2793
imp 2794 89
= 128 599
imp 2796 89
all 2797
imp 2798 89
imp 2510 1812
imp 2800 89
imp 2801 89
imp 262 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
= 184 1885
imp 2811 89
all 2812
imp 2813 89
imp 2814 2464
all 2815
all 2816
s 777
* 2818 5
s 2819
= 752 2820
imp 2821 89
all 2822
imp 2823 89
* 1 2820
+ 2825 127
= 17 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2824 2831
imp 2832 89
imp 2833 89
imp 2817 2834
imp 2835 89
imp 2836 89
imp 262 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 927
imp 2810 2846
imp 2799 2847
= 143 606
imp 2849 89
all 2850
imp 2851 89
imp 2012 2540
all 2853
all 2854
imp 2855 2031
imp 2856 89
imp 2857 89
imp 262 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
= 184 2448
imp 2867 89
all 2868
imp 2869 89
imp 2870 2540
all 2871
all 2872
s 810
* 2874 5
s 2875
= 752 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 127
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2873 2890
imp 2891 89
imp 2892 89
imp 262 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 927
imp 2866 2902
imp 2852 2903
all 2904
+ 282 1
= 2906 127
imp 2907 89
all 2908
imp 2909 89
imp 2411 2709
all 2911
all 2912
= 649 2416
imp 2914 89
all 2915
imp 2916 89
+ 2421 142
= 17 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2917 2923
imp 2924 89
imp 2925 89
imp 2913 2926
imp 2927 89
imp 2928 89
imp 262 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 1741 2709
all 2938
all 2939
imp 2940 1776
imp 2941 89
imp 2942 89
imp 262 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 927
imp 2937 2952
imp 2910 2953
all 2954
all 2955
v n14
* 5 2957
s 2958
+ 2959 1
= 2960 288
imp 2961 89
all 2962
imp 2963 89
+ 293 2958
= 142 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2964 2970
imp 2971 89
imp 281 2972
imp 2012 2973
all 2974
all 2975
imp 2976 2031
imp 2977 89
imp 2978 89
imp 262 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 1741 2973
all 2988
all 2989
imp 2990 1776
imp 2991 89
imp 2992 89
imp 262 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 927
imp 2987 3002
imp 147 3003
all 3004
all 3005
all 3006
spec 2063 282 2161
spec 3007 5 3008
spec 2956 142 3009
spec 2905 1 3010
spec 2848 17 3011
mp 2795 3012 2161
mp 1915 3013 2161
mp 2791 3014 2161
subst 584 1 127 2766 3015
mp 1421 2161 3016
intro 3017
gen 3018
mp 2755 2760 3019
intro 3020
dne 3021
intro 3022
mp 1918 2161 2161
intro 3024
intro 3025
mp 1920 2161 3026
intro 3027
dne 3028
mp 1918 3023 3029
intro 3030
mp 451 2161 2161
intro 3032
intro 3033
mp 1920 2161 3034
intro 3035
dne 3036
mp 451 3031 3037
intro 3038
mp 1921 3039 2161
mp 345 2161 3040
intro 3041
gen 3042
mp 1923 2161 3043
intro 3044
dne 3045
intro 3046
gen 3047
intro 3048
mp 2076 2753 3049
intro 3050
intro 3051
gen 3052
gen 3053
gen 3054
mp 2083 2660 3055
intro 3056
imp 2554 89
all 3058
imp 3059 89
spec 922 282 2161
spec 3060 1 3061
imp 2411 2464
all 3063
all 3064
imp 3065 2780
imp 3066 89
imp 3067 89
imp 262 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
* 599 127
s 3077
+ 3078 1
= 3079 2416
imp 3080 89
all 3081
imp 3082 89
+ 2421 3077
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 3065 3092
imp 3093 89
imp 3094 89
imp 262 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 2814 2540
all 3104
all 3105
* 606 142
s 3107
+ 3108 1
= 3109 2820
imp 3110 89
all 3111
imp 3112 89
+ 2825 3107
= 17 3114
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
imp 3113 3119
imp 3120 89
imp 3121 89
imp 3106 3122
imp 3123 89
imp 3124 89
imp 262 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3106 2834
imp 3134 89
imp 3135 89
imp 262 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
= 1394 1
imp 3144 3145
imp 3133 3146
imp 2870 2709
all 3148
all 3149
= 649 2876
imp 3151 89
all 3152
imp 3153 89
+ 2881 142
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 89
imp 3150 3163
imp 3164 89
imp 3165 89
imp 262 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
imp 3150 2890
imp 3175 89
imp 3176 89
imp 262 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 119
imp 3174 3186
all 3187
imp 2990 1812
imp 3189 89
imp 3190 89
imp 262 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3001 119
imp 3199 3200
all 3201
all 3202
spec 1828 599 2161
spec 3203 142 3204
spec 3188 341 3205
spec 3147 17 3206
imp 598 2540
all 3208
all 3209
= 3109 2256
imp 3211 89
all 3212
imp 3213 89
+ 2261 3107
= 17 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3214 3220
imp 3221 89
imp 3222 89
imp 3210 3223
imp 3224 89
imp 3225 89
imp 262 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 1741 2540
all 3235
all 3236
imp 3237 1776
imp 3238 89
imp 3239 89
imp 262 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
+ 2448 606
= 184 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 2540
all 3254
all 3255
* 606 127
s 3257
+ 3258 1
+ 810 282
s 3260
* 3261 5
s 3262
= 3259 3263
imp 3264 89
all 3265
imp 3266 89
* 1 3263
+ 3268 3257
= 17 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 3267 3274
imp 3275 89
imp 3276 89
imp 3256 3277
imp 3278 89
imp 3279 89
imp 262 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3248 3288
+ 2524 599
= 184 3290
imp 3291 89
all 3292
imp 3293 89
imp 3294 2709
all 3295
all 3296
* 777 127
s 3298
+ 3299 1
+ 1885 142
s 3301
* 3302 5
s 3303
= 3300 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 3298
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3297 3318
imp 3319 89
imp 3320 89
imp 262 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 2723 3329
all 3330
+ 876 1
= 3332 2820
imp 3333 89
all 3334
imp 3335 89
+ 2825 599
= 17 3337
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
imp 3336 3342
imp 3343 89
imp 3344 89
imp 2817 3345
imp 3346 89
imp 3347 89
imp 262 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 770 2973
all 3357
all 3358
imp 3359 864
imp 3360 89
imp 3361 89
imp 262 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
+ 2693 599
= 184 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 2973
all 3376
all 3377
+ 2448 142
s 3379
* 3380 5
s 3381
= 1972 3382
imp 3383 89
all 3384
imp 3385 89
* 1 3382
+ 3387 1970
= 17 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3386 3393
imp 3394 89
imp 3395 89
imp 3378 3396
imp 3397 89
imp 3398 89
imp 262 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3370 3407
all 3408
all 3409
imp 2901 3410
v n15
* 5 3412
s 3413
+ 3414 1
= 3415 288
imp 3416 89
all 3417
imp 3418 89
+ 293 3413
= 142 3420
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
imp 3419 3425
imp 3426 89
imp 281 3427
imp 770 3428
all 3429
all 3430
imp 3431 864
imp 3432 89
imp 3433 89
imp 262 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 1966 3428
all 3443
all 3444
imp 3445 1990
imp 3446 89
imp 3447 89
imp 262 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3442 3456
all 3457
all 3458
imp 2723 3459
all 3460
spec 2007 599 2161
spec 3461 282 3462
spec 3411 127 3463
mp 3356 3464 2161
spec 3331 5 3465
spec 3289 1 3466
mp 2478 3467 2161
subst 3234 562 142 2161 3468
mp 3103 3207 3469
mp 3076 3470 2161
= 341 341
= 1396 1394
imp 3473 89
spec 3474 1 2161
refl 341
law 3476
mp 3472 3475 3477
intro 3478
subst 2249 341 17 3471 3479
mp 1421 2161 3480
intro 3481
gen 3482
mp 2757 3062 3483
intro 3484
dne 3485
mp 345 2161 3486
intro 3487
gen 3488
mp 146 2161 3489
intro 3490
dne 3491
intro 3492
intro 3493
intro 3494
gen 3495
gen 3496
gen 3497
gen 3498
gen 3499
mp 2064 3057 3500
intro 3501
imp 880 1947
all 3503
all 3504
imp 3505 1726
imp 3506 89
imp 3507 89
imp 262 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
+ 777 876
= 184 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 1947
all 3522
all 3523
+ 599 648
s 3525
* 3526 5
s 3527
= 1972 3528
imp 3529 89
all 3530
imp 3531 89
* 1 3528
+ 3533 1970
= 17 3534
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 3541 89
imp 3524 3542
imp 3543 89
imp 3544 89
imp 262 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 3516 3553
all 3554
imp 2003 3555
all 3556
imp 266 1757
all 3558
all 3559
imp 3560 980
imp 3561 89
imp 3562 89
imp 262 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
+ 606 0
= 184 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 1757
all 3577
all 3578
s 1490
+ 3580 1
+ 282 0
s 3582
* 3583 5
s 3584
= 3581 3585
imp 3586 89
all 3587
imp 3588 89
* 1 3585
+ 3590 1490
= 17 3591
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
imp 3589 3596
imp 3597 89
imp 3598 89
imp 3579 3599
imp 3600 89
imp 3601 89
imp 262 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3571 3610
all 3611
ind 2003
+ 777 0
= 184 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 1947
all 3619
all 3620
+ 599 0
s 3622
* 3623 5
s 3624
= 752 3625
imp 3626 89
all 3627
imp 3628 89
* 1 3625
+ 3630 127
= 17 3631
imp 3632 89
all 3633
imp 3634 89
imp 3635 89
imp 3629 3636
imp 3637 89
imp 3638 89
imp 3621 3639
imp 3640 89
imp 3641 89
imp 262 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
= 1 69
= 70 17
imp 266 1947
all 3653
all 3654
imp 3655 980
imp 3656 89
imp 3657 89
imp 262 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 946
spec 993 127 2161
spec 3667 1 3668
mp 3571 3669 2161
refl 1
law 3671
subst 1000 1 51 3670 3672
spec 53 5 2161
subst 3652 51 1 3673 3674
refl 59
law 3676
subst 3651 59 5 3675 3677
= 2767 2256
imp 3679 89
all 3680
imp 3681 89
+ 2261 282
= 17 3683
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
imp 3682 3688
imp 3689 89
imp 3690 89
imp 2322 3691
imp 3692 89
imp 3693 89
imp 262 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
= 1 2606
refl 2296
law 3704
subst 3703 2296 17 2610 3705
subst 3702 17 2296 3706 2161
subst 3650 5 59 3678 3707
intro 3708
gen 3709
mp 3612 3613 3710
imp 1741 1901
all 3712
all 3713
imp 3714 1776
imp 3715 89
imp 3716 89
imp 262 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
* 1 282
= 5 3726
imp 3727 89
imp 3725 3728
imp 3729 89
imp 3730 89
all 3731
imp 1834 1901
all 3733
all 3734
imp 3735 1854
imp 3736 89
imp 3737 89
imp 262 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 2012 2464
all 3747
all 3748
imp 3749 2365
imp 3750 89
imp 3751 89
imp 262 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
* 1 599
= 5 3761
imp 3762 89
imp 3760 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3746 3768
imp 880 2464
all 3770
all 3771
imp 3772 1726
imp 3773 89
imp 3774 89
imp 262 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
* 1 606
= 5 3784
imp 3785 89
imp 3248 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3783 3791
all 3792
spec 1798 142 2161
spec 3793 5 3794
spec 3769 1 3795
mp 3516 3796 2161
+ 810 1830
= 184 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 1901
all 3803
all 3804
* 599 142
s 3806
+ 3807 1
+ 606 650
s 3809
* 3810 5
s 3811
= 3808 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 3806
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
imp 3825 89
imp 3805 3826
imp 3827 89
imp 3828 89
imp 262 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
+ 1885 2818
= 184 3838
imp 3839 89
all 3840
imp 3841 89
imp 3842 2464
all 3843
all 3844
s 3517
* 3846 5
s 3847
= 752 3848
imp 3849 89
all 3850
imp 3851 89
* 1 3848
+ 3853 127
= 17 3854
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
imp 3852 3859
imp 3860 89
imp 3861 89
imp 3845 3862
imp 3863 89
imp 3864 89
imp 262 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
* 341 282
* 1394 599
= 3875 1
* 127 3726
* 142 949
= 3878 1396
subst 1203 5 3726 2161 2596
refl 3877
law 3881
subst 3879 3726 5 3880 3882
* 1 884
= 1 3878
= 3878 1
* 1788 282
* 5 142
* 3888 1
* 5 1396
= 3889 3890
spec 86 1 2161
spec 85 127 3892
spec 3891 282 3893
= 3875 3761
* 1 142
= 1396 3896
spec 66 127 2161
spec 3897 1 3898
refl 3874
law 3900
subst 3895 341 1788 3899 3901
= 1 3875
* 1394 1
* 142 59
= 3904 3905
* 1361 1
* 282 59
= 3907 3908
all 3909
spec 86 127 2161
spec 3910 1 3911
spec 3906 282 3912
subst 3903 3874 3877 3913 3901
subst 3886 3874 3887 3902 3914
subst 3886 3887 3884 3894 3915
subst 3885 3877 3884 3916 3882
subst 3876 3887 3884 3894 3902
subst 3876 3884 3877 3917 3918
subst 3876 3877 163 3883 3919
imp 598 2464
all 3921
all 3922
* 3107 810
s 3924
+ 3925 1
= 3926 2256
imp 3927 89
all 3928
imp 3929 89
+ 2261 3924
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 3938 89
imp 3923 3939
imp 3940 89
imp 3941 89
imp 262 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
s 148
+ 142 183
+ 282 127
s 3953
= 3954 1
+ 17 142
+ 51 3956
+ 282 386
= 1 3958
= 3958 1
+ 142 2598
+ 51 127
+ 282 3962
= 3963 1
+ 51 148
+ 51 3953
= 3966 319
+ 1 282
= 2906 3968
spec 15 142 2161
spec 3969 17 3970
refl 3965
law 3972
subst 3967 148 3956 3971 3973
+ 282 319
+ 51 2906
= 3975 3976
+ 599 8
+ 599 1
+ 5 3979
= 3978 3980
all 3981
spec 34 142 2161
spec 3982 51 3983
spec 3977 17 3984
subst 3964 3965 3957 3974 3985
= 3958 2906
refl 3952
law 3988
subst 3987 183 2598 2620 3989
subst 3960 3961 3957 3986 3990
subst 3959 3952 3957 3991 3989
+ 3956 51
+ 127 282
+ 3994 51
= 3995 1
+ 51 142
+ 17 3997
+ 127 319
+ 51 128
= 3999 4000
+ 142 8
+ 5 143
= 4002 4003
all 4004
spec 34 17 2161
spec 4005 51 4006
spec 4001 142 4007
+ 17 2180
+ 127 2217
= 4010 128
spec 3969 51 3970
refl 4009
law 4013
subst 4011 2180 3997 4012 4014
+ 3994 1
+ 127 2906
= 4016 4017
+ 142 5
+ 4019 1
= 4020 4002
all 4021
spec 23 17 2161
spec 4022 142 4023
spec 4018 51 4024
subst 3996 4009 3998 4015 4025
subst 3996 3998 3957 4008 4026
s 3956
= 1 3995
+ 3956 0
s 4030
+ 3994 0
s 4032
= 4033 208
add0 3956
law 4035
refl 4031
law 4037
subst 4034 4030 3956 4036 4038
addS 3956 0
law 4040
subst 3996 4031 4028 4039 4041
refl 3993
law 4043
subst 4029 3993 4028 4042 4044
= 3954 208
refl 3951
law 4047
subst 4046 148 3956 3971 4048
subst 3955 4028 3993 4045 4049
subst 3955 3993 3957 4027 4050
subst 3955 3957 3952 3992 4051
+ 810 606
= 184 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 1901
all 4058
all 4059
+ 606 282
s 4061
* 4062 5
s 4063
= 3079 4064
imp 4065 89
all 4066
imp 4067 89
* 1 4064
+ 4069 3077
= 17 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4068 4075
imp 4076 89
imp 4077 89
imp 4060 4078
imp 4079 89
imp 4080 89
imp 262 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
+ 1885 777
= 184 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 2464
all 4095
all 4096
s 1962
* 4098 5
s 4099
= 752 4100
imp 4101 89
all 4102
imp 4103 89
* 1 4100
+ 4105 127
= 17 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4104 4111
imp 4112 89
imp 4113 89
imp 4097 4114
imp 4115 89
imp 4116 89
imp 262 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
s 4090
= 184 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 2464
all 4131
all 4132
* 127 810
s 4134
+ 4135 1
s 4098
* 4137 5
s 4138
= 4136 4139
imp 4140 89
all 4141
imp 4142 89
* 1 4139
+ 4144 4134
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4143 4150
imp 4151 89
imp 4152 89
imp 4133 4153
imp 4154 89
imp 4155 89
imp 262 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4125 4164
imp 880 2540
all 4166
all 4167
* 127 1885
s 4169
+ 4170 1
= 4171 889
imp 4172 89
all 4173
imp 4174 89
+ 894 4169
= 17 4176
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
imp 4175 4181
imp 4182 89
imp 4183 89
imp 4168 4184
imp 4185 89
imp 4186 89
imp 262 4187
imp 4188 89
imp 4189 89
all 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 2554 4195
all 4196
spec 917 282 2161
spec 4197 148 4198
spec 4165 341 4199
= 3259 4100
imp 4201 89
all 4202
imp 4203 89
+ 4105 3257
= 17 4205
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
imp 4204 4210
imp 4211 89
imp 4212 89
imp 4097 4213
imp 4214 89
imp 4215 89
imp 262 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 3760 4224
spec 4225 1 2161
mp 3725 4226 2161
mp 4089 4200 4227
subst 3950 3951 3952 4052 4228
subst 3873 3874 163 3920 4229
intro 4230
mp 3727 2161 2161
intro 4232
intro 4233
mp 3729 2161 4234
intro 4235
dne 4236
mp 3727 4231 4237
intro 4238
mp 3725 2161 2161
intro 4240
intro 4241
mp 3729 2161 4242
intro 4243
dne 4244
mp 3725 4239 4245
intro 4246
mp 3730 4247 2161
mp 3837 2161 4248
intro 4249
gen 4250
mp 3732 3797 4251
intro 4252
dne 4253
intro 4254
gen 4255
intro 4256
gen 4257
mp 3557 3711 4258
intro 4259
gen 4260
gen 4261
gen 4262
mp 2008 3502 4263
intro 4264
= 8 648
imp 4266 89
all 4267
imp 4268 89
imp 4269 1919
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 927 4274
imp 1865 4275
all 4276
all 4277
imp 1928 4278
all 4279
imp 266 860
all 4281
all 4282
imp 4283 980
imp 4284 89
imp 4285 89
imp 262 4286
imp 4287 89
imp 4288 89
all 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 1961 1916
all 4295
imp 4296 89
imp 1248 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 927 4302
imp 4294 4303
all 4304
all 4305
ind 1928
= 2 0
imp 4308 89
all 4309
imp 4310 89
imp 3571 1506
all 4312
imp 4313 89
imp 4311 4314
imp 4315 89
spec 4300 0 2161
spec 112 0 2161
mp 4311 2161 4318
subst 1916 51 1 3673 2161
intro 4320
gen 4321
mp 4313 4319 4322
intro 4323
mp 4316 4317 4324
intro 4325
intro 4326
= 70 51
imp 4328 89
all 4329
imp 4330 89
spec 947 5 2161
imp 3571 946
spec 993 17 2161
spec 4333 1 4334
mp 4294 4335 2161
subst 1042 1 51 4336 2161
mp 4331 4332 4337
mp 1117 4327 4338
intro 4339
intro 4340
gen 4341
gen 4342
mp 4306 4307 4343
imp 1006 1199
imp 4345 89
imp 4346 89
all 4347
spec 1235 5 2161
mp 1118 4349 2161
= 8 650
imp 4351 89
all 4352
imp 4353 89
imp 4354 2670
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
= 1363 127
imp 4360 89
all 4361
imp 455 2138
imp 2138 455
imp 4364 89
imp 4363 4365
spec 1244 1 2161
spec 1243 142 4367
mp 1006 4368 2161
mp 2407 4369 2161
mp 4363 2161 2161
intro 4371
intro 4372
mp 4366 4370 4373
intro 4374
dne 4375
= 184 2818
imp 4377 89
all 4378
imp 4379 89
imp 4380 1947
all 4381
all 4382
s 876
* 4384 5
s 4385
= 649 4386
imp 4387 89
all 4388
imp 4389 89
* 1 4386
+ 4391 142
= 17 4392
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
imp 4390 4397
imp 4398 89
imp 4399 89
imp 4383 4400
imp 4401 89
imp 4402 89
imp 262 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
= 184 2874
imp 4412 89
all 4413
imp 4414 89
imp 4415 1901
all 4416
all 4417
s 1830
* 4419 5
s 4420
= 752 4421
imp 4422 89
all 4423
imp 4424 89
* 1 4421
+ 4426 127
= 17 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4425 4432
imp 4433 89
imp 4434 89
imp 4418 4435
imp 4436 89
imp 4437 89
imp 262 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
= 70 599
imp 4447 89
all 4448
imp 4449 89
imp 927 4450
imp 4446 4451
= 341 606
imp 4453 89
all 4454
imp 4455 89
imp 1042 4456
imp 2478 4457
all 4458
spec 1883 1 2161
spec 1882 142 4460
mp 1006 4461 2161
spec 4459 386 4462
spec 4452 5 4463
mp 4411 4464 2161
= 70 142
imp 4466 89
all 4467
imp 4468 89
imp 1877 927
imp 4469 4470
spec 1046 1 2161
spec 1045 17 4472
spec 4471 5 4473
mp 503 4474 2161
mp 345 4475 2161
mp 371 4465 4476
mp 455 4376 4477
subst 584 1 142 4478 2161
= 8 876
imp 4480 89
all 4481
imp 4482 89
imp 2554 2317
all 4484
imp 4485 89
imp 4483 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 2845 89
all 4492
spec 3060 142 3061
= 8 1830
imp 4495 89
all 4496
imp 4497 89
imp 2723 2384
all 4499
imp 4500 89
imp 4498 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
= 8 606
imp 4507 89
all 4508
imp 4509 89
imp 4510 2726
imp 4511 89
imp 4512 89
all 4513
= 8 777
imp 4515 89
all 4516
imp 4517 89
imp 3370 2102
all 4519
imp 4520 89
imp 4518 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 1042 4526
imp 2901 4527
= 184 2524
imp 4529 89
all 4530
imp 4531 89
imp 4532 2709
all 4533
all 4534
s 1885
* 4536 5
s 4537
= 752 4538
imp 4539 89
all 4540
imp 4541 89
* 1 4538
+ 4543 127
= 17 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4542 4549
imp 4550 89
imp 4551 89
imp 4535 4552
imp 4553 89
imp 4554 89
imp 262 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
= 8 810
imp 4564 89
all 4565
imp 4566 89
imp 3442 1916
all 4568
imp 4569 89
imp 4567 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 927 4575
imp 4563 4576
all 4577
spec 4578 5 2161
spec 4528 1 4579
mp 2845 4580 2161
= 1363 142
imp 4582 89
all 4583
spec 343 1 2161
= 777 208
imp 4586 89
all 4587
= 606 0
imp 4589 89
spec 213 606 2161
= 0 606
= 319 777
imp 4593 89
all 4594
imp 4595 89
= 0 1
imp 4597 89
imp 332 4598
spec 204 0 2161
spec 4599 606 4600
= 247 777
imp 4602 89
all 4603
imp 4604 89
= 319 246
imp 4606 89
all 4607
imp 4608 89
imp 998 332
imp 4609 4610
imp 123 332
imp 328 4612
all 4613
spec 140 51 2161
spec 4614 246 4615
spec 4611 606 4616
spec 117 51 2161
mp 4609 4617 4618
= 59 810
imp 4620 89
all 4621
imp 4622 89
= 1 777
imp 999 4624
imp 4623 4625
all 4626
imp 4627 89
imp 4605 4628
mp 4605 2161 2161
intro 4630
intro 4631
mp 4629 2161 4632
intro 4633
dne 4634
mp 4605 4619 4635
mp 4596 4601 4636
refl 606
law 4638
subst 4624 606 0 2161 4639
mp 4592 4637 4640
intro 4641
mp 4590 4591 4642
= 163 17
* 163 208
= 4645 235
* 161 208
* 127 208
= 4647 4648
= 161 127
imp 4649 4650
* 1970 208
= 4652 236
= 1970 5
imp 4653 4654
all 4655
spec 244 163 2161
spec 4656 17 4657
spec 4651 1 4658
* 161 1
= 4660 341
* 161 810
= 4662 1
* 3298 5
* 17 777
* 810 142
* 4666 17
= 4667 1
* 599 5
* 606 17
= 4670 1
s 2524
= 184 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 2709
all 4677
all 4678
+ 2818 1
s 4536
* 4681 5
s 4682
= 4680 4683
imp 4684 89
all 4685
imp 4686 89
* 1 4683
+ 4688 777
= 17 4689
imp 4690 89
all 4691
imp 4692 89
imp 4693 89
imp 4687 4694
imp 4695 89
imp 4696 89
imp 4679 4697
imp 4698 89
imp 4699 89
imp 262 4700
imp 4701 89
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
= 2767 4538
imp 4709 89
all 4710
imp 4711 89
+ 4543 282
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 89
imp 4535 4721
imp 4722 89
imp 4723 89
imp 262 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
= 184 2693
imp 4733 89
all 4734
imp 4735 89
imp 4736 2973
all 4737
all 4738
s 2448
* 4740 5
s 4741
= 3332 4742
imp 4743 89
all 4744
imp 4745 89
* 1 4742
+ 4747 599
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4746 4753
imp 4754 89
imp 4755 89
imp 4739 4756
imp 4757 89
imp 4758 89
imp 262 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
s 2693
= 184 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 2973
all 4773
all 4774
s 4740
* 4776 5
s 4777
= 752 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 127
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
imp 262 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
= 1 4134
imp 4803 4804
imp 4767 4805
= 184 2957
imp 4807 89
all 4808
imp 4809 89
imp 4810 3428
all 4811
all 4812
* 4672 5
s 4814
= 649 4815
imp 4816 89
all 4817
imp 4818 89
* 1 4815
+ 4820 142
= 17 4821
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 4819 4826
imp 4827 89
imp 4828 89
imp 4813 4829
imp 4830 89
imp 4831 89
imp 262 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
s 2957
= 184 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 3428
all 4846
all 4847
s 4672
* 4849 5
s 4850
= 752 4851
imp 4852 89
all 4853
imp 4854 89
* 1 4851
+ 4856 127
= 17 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4855 4862
imp 4863 89
imp 4864 89
imp 4848 4865
imp 4866 89
imp 4867 89
imp 262 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
= 1 1886
imp 4876 4877
imp 4840 4878
all 4879
v n16
* 5 4881
s 4882
+ 4883 1
= 4884 288
imp 4885 89
all 4886
imp 4887 89
+ 293 4882
= 142 4889
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
imp 4888 4894
imp 4895 89
imp 281 4896
imp 1741 4897
all 4898
all 4899
imp 4900 1812
imp 4901 89
imp 4902 89
imp 262 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 1834 4897
all 4912
all 4913
imp 4914 1854
imp 4915 89
imp 4916 89
imp 262 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
= 1 2449
imp 4925 4926
imp 4911 4927
all 4928
all 4929
spec 1872 777 2161
spec 4930 606 4931
spec 4880 17 4932
spec 4806 282 4933
mp 4732 4934 2161
mp 4708 4935 2161
subst 4671 282 4665 4936 2161
* 1 17
= 4667 4938
refl 4664
law 4940
subst 4939 3298 599 2161 4941
subst 4668 4669 4665 4937 4942
* 127 777
* 5 4944
= 1 4667
* 4944 5
* 142 810
* 4948 17
= 4949 1
* 127 1742
* 17 810
* 142 4952
= 4953 1
* 1866 777
* 1626 1
* 17 1396
= 4956 4957
* 163 1
* 127 59
= 4959 4960
all 4961
spec 86 5 2161
spec 4962 127 4963
spec 4958 777 4964
* 163 777
* 1 810
= 4662 4967
spec 3897 5 3898
refl 4966
law 4970
subst 4968 163 1866 4969 4971
= 1 4662
* 142 70
= 4660 4974
spec 3910 5 3911
spec 4975 777 4976
subst 4973 4966 4951 4977 4971
subst 4954 4966 4955 4972 4978
subst 4954 4955 4945 4965 4979
* 777 5
* 127 4981
* 810 17
* 142 4983
= 4984 1396
* 810 1
= 4986 4967
spec 66 777 2161
spec 4987 5 4988
refl 4982
law 4990
subst 4985 4981 1742 4989 4991
* 4948 1
* 142 4986
= 4993 4994
spec 3910 777 3911
spec 4995 5 4996
subst 4950 4982 4951 4992 4997
subst 4950 4951 4945 4980 4998
spec 4987 127 4988
subst 4939 3298 4944 5000 4941
subst 4668 4947 4945 4999 5001
subst 4946 4664 4945 5002 4941
subst 4663 4955 4945 4965 4972
subst 4663 4945 4664 5003 5004
subst 4663 4664 4665 4943 5005
subst 4661 777 208 2161 5006
mp 4646 4659 5007
mp 4644 2161 5008
intro 5009
gen 5010
mp 4588 4643 5011
intro 5012
dne 5013
mp 924 4585 5014
intro 5015
mp 345 2161 5016
intro 5017
gen 5018
mp 4584 2161 5019
intro 5020
dne 5021
mp 927 4581 5022
= 8 2818
imp 5024 89
all 5025
imp 5026 89
= 606 1
imp 3370 5028
all 5029
imp 5030 89
imp 5027 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
= 7 1830
imp 5037 89
all 5038
imp 5039 89
imp 880 2709
all 5041
all 5042
imp 5043 1726
imp 5044 89
imp 5045 89
imp 262 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 2384
all 5055
imp 5056 89
imp 5040 5057
imp 5058 89
spec 5034 208 2161
spec 190 1 2161
spec 189 599 5061
mp 4510 5062 2161
mp 5040 2161 5063
imp 3001 89
all 5065
imp 3442 89
all 5067
imp 5068 89
spec 922 777 2161
spec 5069 5 5070
= 606 5
= 777 1
* 1885 282
= 5074 1
* 1885 5
= 5076 1
imp 1834 2973
all 5078
all 5079
= 649 1840
imp 5081 89
all 5082
imp 5083 89
+ 1845 142
= 17 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 5080 5093
imp 5094 89
imp 5095 89
imp 262 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 2012 3428
all 5105
all 5106
imp 5107 2031
imp 5108 89
imp 5109 89
imp 262 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 4380 3428
all 5119
all 5120
= 752 4386
imp 5122 89
all 5123
imp 5124 89
+ 4391 127
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 5133 89
imp 5121 5134
imp 5135 89
imp 5136 89
imp 262 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 4877
imp 5118 5146
imp 2411 4897
all 5148
all 5149
imp 5150 2926
imp 5151 89
imp 5152 89
imp 262 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 4415 4897
all 5162
all 5163
imp 5164 4435
imp 5165 89
imp 5166 89
imp 262 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 4926
imp 5161 5176
all 5177
v n17
* 5 5179
s 5180
+ 5181 1
= 5182 288
imp 5183 89
all 5184
imp 5185 89
+ 293 5180
= 142 5187
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
imp 5186 5192
imp 5193 89
imp 281 5194
imp 1741 5195
all 5196
all 5197
imp 5198 1812
imp 5199 89
imp 5200 89
imp 262 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 1834 5195
all 5210
all 5211
imp 5212 1854
imp 5213 89
imp 5214 89
imp 262 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
= 1 2525
imp 5223 5224
imp 5209 5225
all 5226
all 5227
spec 1872 810 2161
spec 5228 17 5229
spec 5178 1 5230
spec 5147 5 5231
mp 3001 5232 2161
mp 5104 5233 2161
subst 1203 5 4967 5234 2596
* 1885 1
* 1 1885
= 5236 5237
spec 66 810 2161
spec 5238 1 5239
subst 5077 4967 5 5235 5240
= 5074 5236
imp 5107 2365
imp 5243 89
imp 5244 89
imp 262 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 2317
spec 5254 1 2161
mp 3001 5255 2161
refl 4666
law 5257
subst 5242 142 1 5256 5258
subst 5075 4986 5 5241 5259
= 1 5074
subst 5261 4666 606 2161 5258
subst 5073 4666 5 5260 5262
mp 5072 2161 5263
intro 5264
gen 5265
mp 5066 5071 5266
intro 5267
dne 5268
intro 5269
gen 5270
mp 5056 5064 5271
intro 5272
mp 5059 5060 5273
intro 5274
intro 5275
mp 2725 2161 2161
intro 5277
intro 5278
mp 4511 2161 5279
intro 5280
dne 5281
mp 2725 5276 5282
intro 5283
mp 4510 2161 2161
intro 5285
intro 5286
mp 4511 2161 5287
intro 5288
dne 5289
mp 4510 5284 5290
intro 5291
mp 4512 5292 2161
mp 5036 2161 5293
intro 5294
gen 5295
mp 4514 5023 5296
intro 5297
dne 5298
mp 4506 2161 5299
intro 5300
gen 5301
mp 4493 4494 5302
intro 5303
dne 5304
mp 4491 2161 5305
intro 5306
gen 5307
mp 4362 4479 5308
intro 5309
dne 5310
intro 5311
mp 503 2161 2161
intro 5313
intro 5314
mp 4345 2161 5315
intro 5316
dne 5317
mp 503 5312 5318
intro 5319
mp 1006 2161 2161
intro 5321
intro 5322
mp 4345 2161 5323
intro 5324
dne 5325
mp 1006 5320 5326
intro 5327
mp 4346 5328 2161
mp 4359 2161 5329
intro 5330
gen 5331
mp 4348 4350 5332
intro 5333
dne 5334
mp 4274 2161 5335
intro 5336
= 2 386
imp 5338 89
all 5339
imp 5340 89
imp 3666 1506
all 5342
imp 5343 89
imp 5341 5344
imp 5345 89
spec 4272 0 2161
spec 112 183 2161
mp 5341 2161 5348
imp 266 1901
all 5350
all 5351
imp 5352 980
imp 5353 89
imp 5354 89
imp 262 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 946
spec 993 142 2161
spec 5364 1 5365
mp 3666 5366 2161
subst 1000 1 51 5367 3672
subst 1916 51 1 5368 2161
intro 5369
gen 5370
mp 5343 5349 5371
intro 5372
mp 5346 5347 5373
intro 5374
mp 4274 2161 5375
intro 5376
mp 1118 5337 5377
intro 5378
dne 5379
intro 5380
intro 5381
gen 5382
gen 5383
intro 5384
gen 5385
mp 4280 4344 5386
intro 5387
gen 5388
mp 1931 4265 5389
intro 5390
imp 1737 1878
all 5392
imp 1880 5393
all 5394
imp 1042 345
imp 991 5396
all 5397
ind 1880
= 17 51
= 247 51
imp 5401 89
all 5402
imp 5403 89
spec 196 51 2161
mp 1696 2161 2161
intro 5406
intro 5407
mp 1701 2161 5408
intro 5409
dne 5410
subst 998 17 51 2161 5411
mp 5404 5405 5412
intro 5413
= 341 51
imp 5415 89
all 5416
imp 5417 89
spec 947 17 2161
imp 4294 946
spec 993 5 2161
spec 5420 1 5421
mp 991 5422 2161
subst 1877 1 51 5423 2161
mp 5418 5419 5424
mp 5400 5414 5425
intro 5426
dne 5427
intro 5428
intro 5429
gen 5430
mp 5398 5399 5431
imp 4584 89
imp 5433 89
imp 2249 89
= 1363 3888
imp 5436 89
all 5437
imp 5438 89
imp 5435 5433
imp 5439 5440
imp 5440 5439
imp 5442 89
imp 5441 5443
= 2377 69
imp 5445 89
all 5446
imp 5447 89
= 2377 17
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5453 2381
imp 5448 5454
imp 5454 5448
imp 5456 89
imp 5455 5457
imp 5458 89
imp 2507 5459
= 247 606
imp 5461 89
all 5462
imp 5463 89
= 59 777
imp 5465 89
all 5466
imp 5467 89
= 1 606
imp 999 5469
imp 5468 5470
all 5471
imp 5472 89
imp 5464 5473
imp 5474 89
* 606 1
= 5476 69
imp 5477 89
all 5478
imp 5479 89
= 5476 17
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
= 5476 5
imp 5486 89
all 5487
imp 5488 89
imp 5485 5489
imp 5480 5490
imp 5490 5480
imp 5492 89
imp 5491 5493
imp 5494 89
imp 5475 5495
all 5496
spec 1712 142 2161
spec 5497 1 5498
spec 5460 127 5499
mp 2407 5500 2161
mp 5441 2161 2161
intro 5502
intro 5503
mp 5444 5501 5504
intro 5505
dne 5506
imp 1837 5093
imp 5508 89
imp 5509 89
imp 262 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 4383 5134
imp 5519 89
imp 5520 89
imp 262 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 1 3888
imp 5529 5530
imp 2042 5531
imp 2414 2926
imp 5533 89
imp 5534 89
imp 262 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
= 1 283
imp 4446 5544
imp 5543 5545
all 5546
imp 1834 2464
all 5548
all 5549
imp 5550 1854
imp 5551 89
imp 5552 89
imp 262 5553
imp 5554 89
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
= 1 949
imp 5561 5562
imp 2810 5563
all 5564
all 5565
spec 1872 127 2161
spec 5566 17 5567
spec 5547 1 5568
spec 5532 5 5569
mp 1787 5570 2161
mp 5518 5571 2161
subst 2381 5 1788 5572 2161
mp 5439 5507 5573
= 2377 282
imp 5575 89
all 5576
imp 5577 89
imp 2381 5578
imp 2376 5579
spec 5580 1 2161
mp 1787 5581 2161
mp 2249 5582 2161
mp 5433 2161 5583
intro 5584
mp 5435 5574 5585
mp 5433 2161 5586
intro 5587
mp 5433 2161 2161
intro 5589
mp 5434 5588 5590
intro 5591
dne 5592
mp 5433 2161 5593
intro 5594
gen 5595
mp 2662 2667 5596
intro 5597
dne 5598
intro 5599
intro 5600
gen 5601
intro 5602
gen 5603
mp 5395 5432 5604
intro 5605
gen 5606
gen 5607
mp 1884 5391 5608
intro 5609
* 142 599
s 5611
+ 5612 1
= 5613 1840
imp 5614 89
all 5615
imp 5616 89
+ 1845 5611
= 17 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5617 5623
imp 5624 89
imp 5625 89
imp 1837 5626
imp 5627 89
imp 5628 89
imp 262 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5529 119
imp 4411 5638
= 649 4421
imp 5640 89
all 5641
imp 5642 89
+ 4426 142
= 17 5644
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
imp 5643 5649
imp 5650 89
imp 5651 89
imp 4418 5652
imp 5653 89
imp 5654 89
imp 262 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 4446 119
imp 5663 5664
all 5665
imp 2521 119
imp 2810 5667
all 5668
all 5669
spec 1828 127 2161
spec 5670 183 5671
spec 5666 1 5672
spec 5639 1866 5673
mp 1865 5674 2161
* 127 606
s 5676
+ 5677 1
= 5678 4386
imp 5679 89
all 5680
imp 5681 89
+ 4391 5676
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5682 5688
imp 5689 89
imp 5690 89
imp 4383 5691
imp 5692 89
imp 5693 89
imp 262 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 2376 5702
imp 880 1901
all 5704
all 5705
s 4944
+ 5707 1
= 5708 889
imp 5709 89
all 5710
imp 5711 89
+ 894 4944
= 17 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5712 5718
imp 5719 89
imp 5720 89
imp 5706 5721
imp 5722 89
imp 5723 89
imp 262 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 1915 5732
all 5733
spec 917 127 2161
spec 5734 17 5735
spec 5703 5 5736
mp 1823 5737 2161
mp 5637 5675 5738
intro 5739
intro 5740
gen 5741
gen 5742
gen 5743
gen 5744
mp 1873 5610 5745
intro 5746
imp 1865 119
imp 5518 5748
all 5749
all 5750
imp 1827 5751
all 5752
= 649 249
imp 5754 89
all 5755
imp 5756 89
+ 254 142
= 17 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5757 5763
imp 5764 89
imp 5765 89
imp 4283 5766
imp 5767 89
imp 5768 89
imp 262 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
all 5775
imp 5776 89
imp 4294 119
imp 5777 5778
all 5779
all 5780
ind 1827
subst 1000 1 51 4336 3672
spec 4333 5 4334
mp 5777 5784 2161
subst 1506 51 1 5783 5785
intro 5786
intro 5787
gen 5788
gen 5789
mp 5781 5782 5790
= 17 3896
imp 5792 89
imp 2376 5793
imp 5794 89
imp 5795 89
all 5796
imp 2441 3728
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5529 5802
imp 5706 1726
imp 5804 89
imp 5805 89
imp 262 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 2521 3763
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5814 5819
all 5820
spec 1798 127 2161
spec 5821 17 5822
spec 5803 5 5823
mp 5518 5824 2161
= 17 3726
imp 5826 89
imp 2441 5827
imp 5828 89
imp 5829 89
all 5830
imp 2845 3763
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 4446 5836
spec 3793 127 3794
spec 5837 5 5838
mp 4411 5839 2161
= 127 17
* 17 599
= 5842 1
mp 5826 2161 2161
intro 5844
intro 5845
mp 5828 2161 5846
intro 5847
dne 5848
refl 17
law 5850
subst 1276 17 3726 5849 5851
= 5842 3761
= 2767 2820
imp 5854 89
all 5855
imp 5856 89
+ 2825 282
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5857 5863
imp 5864 89
imp 5865 89
imp 2817 5866
imp 5867 89
imp 5868 89
imp 262 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 2845 1506
imp 5877 5878
imp 2873 3163
imp 5880 89
imp 5881 89
imp 262 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
all 5888
imp 5889 89
imp 2901 119
imp 5890 5891
all 5892
spec 5893 5 2161
spec 5879 1 5894
= 127 283
imp 5896 89
imp 5543 5897
mp 5543 2161 2161
intro 5899
intro 5900
mp 5898 2161 5901
intro 5902
dne 5903
mp 5543 5895 5904
mp 2441 2161 2161
intro 5906
intro 5907
mp 5828 2161 5908
intro 5909
dne 5910
mp 2441 5905 5911
refl 283
law 5913
subst 5853 5 1 5912 5914
subst 5843 3726 17 5852 5915
mp 5896 2161 2161
intro 5917
intro 5918
mp 5898 2161 5919
intro 5920
dne 5921
subst 2102 283 17 5916 5922
mp 5841 2161 5923
intro 5924
gen 5925
mp 5831 5840 5926
intro 5927
dne 5928
mp 37 2161 5929
intro 5930
gen 5931
mp 5797 5825 5932
intro 5933
dne 5934
intro 5935
intro 5936
gen 5937
gen 5938
intro 5939
gen 5940
mp 5753 5791 5941
gen 5942
mp 1829 5747 5943
intro 5944
imp 5797 89
= 127 3726
imp 5947 89
imp 2441 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
* 650 17
s 5954
= 7 5955
imp 5956 89
all 5957
imp 5958 89
* 1 5955
+ 5960 5
= 127 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5959 5966
imp 5967 89
imp 5968 89
all 5969
= 282 274
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 272 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
all 5980
spec 423 5 2161
spec 5981 1 5982
spec 421 127 5983
= 142 3761
imp 5985 89
imp 2845 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
spec 5989 1 2161
= 142 255
imp 5993 89
all 5994
imp 5995 89
imp 5996 89
imp 253 5997
imp 5998 89
= 599 274
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 272 6004
imp 6005 89
= 599 1939
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 1938 6011
imp 6012 89
imp 6006 6013
imp 2012 6014
all 6015
all 6016
= 184 2017
imp 6018 89
all 6019
imp 6020 89
+ 2022 17
= 142 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6021 6027
imp 6028 89
imp 6029 89
imp 6017 6030
imp 6031 89
imp 6032 89
imp 5999 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
spec 2439 17 2161
* 51 17
s 6040
= 247 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 51
= 127 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
* 286 142
s 6055
= 1744 6056
imp 6057 89
all 6058
imp 6059 89
* 1 6056
+ 6061 1742
= 282 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6060 6067
imp 6068 89
imp 834 6069
imp 1741 6070
all 6071
all 6072
imp 6073 5969
imp 6074 89
imp 6075 89
imp 6054 6076
imp 6077 89
spec 6036 5 2161
mp 6054 2161 2161
= 752 2818
imp 6081 89
all 6082
imp 6083 89
= 7 471
imp 6085 89
all 6086
imp 6087 89
* 1 471
+ 6089 5
= 599 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6088 6095
imp 6096 89
* 1098 282
s 6098
= 1934 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 1932
= 599 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
imp 6097 6112
imp 6084 6113
* 286 599
s 6115
= 1888 6116
imp 6117 89
all 6118
imp 6119 89
* 1 6116
+ 6121 1886
= 606 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6120 6127
imp 6128 89
imp 615 6129
imp 4415 6130
all 6131
spec 6132 5 2161
spec 6114 1 6133
+ 606 1
= 6135 1830
imp 6136 89
all 6137
imp 6138 89
= 752 777
imp 6140 89
all 6141
imp 6142 89
+ 777 1
= 6144 5
imp 6145 89
all 6146
imp 6147 89
= 752 5
imp 6149 89
all 6150
imp 6151 89
imp 6148 6152
imp 6143 6153
= 649 17
imp 6155 89
all 6156
imp 6157 89
= 649 5
imp 6159 89
all 6160
imp 6161 89
imp 123 6162
imp 6158 6163
all 6164
spec 140 6 2161
spec 6165 599 6166
spec 6154 876 6167
mp 1741 6168 2161
spec 117 599 2161
mp 6139 6169 6170
mp 1834 6134 6171
mp 834 6172 2161
intro 6173
intro 6174
gen 6175
gen 6176
mp 6073 2161 6177
mp 5968 6178 2161
intro 6179
mp 6075 6080 6180
intro 6181
mp 6078 6079 6182
intro 6183
mp 6038 6039 6184
intro 6185
mp 2441 2161 6186
* 1838 17
s 6188
= 951 6189
imp 6190 89
all 6191
imp 6192 89
* 1 6189
+ 6194 949
= 127 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6193 6200
imp 6201 89
= 649 6189
imp 6203 89
all 6204
imp 6205 89
+ 6194 142
= 127 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
* 4384 127
s 6215
= 2767 6216
imp 6217 89
all 6218
imp 6219 89
* 1 6216
+ 6221 282
= 142 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6220 6227
imp 6228 89
= 7 6216
imp 6230 89
all 6231
imp 6232 89
+ 6221 5
= 142 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6233 6239
imp 6240 89
imp 6241 2102
imp 6229 6242
* 4419 142
s 6244
= 184 6245
imp 6246 89
all 6247
imp 6248 89
* 1 6245
+ 6250 17
= 282 6251
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
imp 6249 6256
imp 6257 89
= 7 6245
imp 6259 89
all 6260
imp 6261 89
+ 6250 5
= 282 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6262 6268
imp 6269 89
imp 6270 119
imp 6258 6271
all 6272
= 184 471
imp 6274 89
all 6275
imp 6276 89
+ 6089 17
= 599 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6277 6283
imp 6284 89
imp 6097 119
imp 6285 6286
all 6287
all 6288
= 606 549
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
imp 547 6294
imp 6295 89
= 606 704
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 703 6301
imp 6302 89
imp 6303 119
imp 6296 6304
all 6305
all 6306
all 6307
spec 717 17 2161
spec 6308 5 6309
spec 6289 648 6310
spec 6273 127 6311
spec 6243 3726 6312
mp 6214 6313 2161
= 2767 650
imp 6315 89
all 6316
imp 6317 89
= 3332 876
imp 6319 89
all 6320
imp 6321 89
* 876 127
s 6323
= 7 6324
imp 6325 89
all 6326
imp 6327 89
* 1 6324
+ 6329 5
= 142 6330
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
imp 6328 6335
imp 6336 89
= 847 6216
imp 6338 89
all 6339
imp 6340 89
+ 6221 845
= 142 6342
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 6341 6347
imp 6348 89
imp 6337 6349
imp 6322 6350
imp 1834 6070
all 6352
spec 6353 142 2161
spec 6351 1 6354
spec 107 648 2161
mp 6318 6355 6356
mp 5968 6357 2161
mp 6202 6314 6358
mp 5947 6187 6359
intro 6360
mp 5950 5992 6361
intro 6362
mp 5991 2161 6363
intro 6364
gen 6365
mp 5970 5984 6366
intro 6367
dne 6368
intro 6369
mp 1725 2161 2161
intro 6371
intro 6372
mp 1727 2161 6373
intro 6374
dne 6375
mp 1725 6370 6376
intro 6377
mp 883 2161 2161
intro 6379
intro 6380
mp 1727 2161 6381
intro 6382
dne 6383
mp 883 6378 6384
intro 6385
mp 1728 2161 2161
intro 6387
intro 6388
mp 1730 2161 6389
intro 6390
dne 6391
mp 1728 6386 6392
intro 6393
mp 262 2161 2161
intro 6395
intro 6396
mp 1730 2161 6397
intro 6398
dne 6399
mp 262 6394 6400
intro 6401
mp 1731 6402 2161
mp 5953 2161 6403
intro 6404
gen 6405
mp 1733 2161 6406
intro 6407
dne 6408
mp 5946 2161 6409
intro 6410
gen 6411
mp 1736 2161 6412
intro 6413
dne 6414
intro 6415
gen 6416
gen 6417
gen 6418
mp 1799 5945 6419
intro 6420
imp 349 1042
imp 1042 349
imp 6423 89
imp 6422 6424
imp 584 1665
all 6426
imp 455 946
imp 371 6428
all 6429
= 59 161
imp 6431 89
all 6432
imp 6433 89
imp 6434 371
imp 371 6434
imp 6436 89
imp 6435 6437
imp 6438 89
imp 6430 6439
all 6440
spec 1691 5 2161
spec 6441 1 6442
spec 1689 17 6443
mp 2141 2161 2161
intro 6445
intro 6446
mp 2143 2161 6447
intro 6448
dne 6449
spec 2140 1 6450
mp 584 6451 2161
mp 999 6452 2161
subst 584 1 127 6453 2161
mp 1421 2161 6454
intro 6455
dne 6456
intro 6457
intro 6458
gen 6459
mp 6427 6444 6460
mp 6422 2161 2161
intro 6462
intro 6463
mp 6425 6461 6464
intro 6465
dne 6466
mp 349 6467 2161
intro 6468
intro 6469
mp 1705 2161 6470
= 70 4938
spec 66 5 2161
spec 6472 1 6473
subst 3651 59 64 6474 3677
= 1396 17
imp 6476 89
all 6477
imp 6478 89
= 1396 69
imp 6480 89
all 6481
imp 6482 89
imp 6479 6483
= 1363 17
imp 6485 89
all 6486
imp 6487 89
= 1363 69
imp 6489 89
all 6490
imp 6491 89
imp 6488 6492
all 6493
spec 352 17 2161
spec 6494 1 6495
spec 6484 5 6496
mp 1703 2161 2161
mp 1042 6497 6498
subst 1877 64 59 6475 6499
mp 349 2161 6500
intro 6501
= 1396 163
imp 6503 89
all 6504
imp 6505 89
imp 1421 6506
spec 6494 5 6495
spec 6507 1 6508
mp 345 6509 2161
mp 349 2161 6510
intro 6511
mp 1703 6502 6512
intro 6513
dne 6514
intro 6515
mp 1706 6471 6516
intro 6517
intro 6518
gen 6519
gen 6520
gen 6521
mp 1713 6421 6522
intro 6523
imp 1635 371
imp 371 1635
imp 6526 89
imp 6525 6527
* 127 142
= 59 6529
imp 6530 89
all 6531
imp 6532 89
imp 6533 503
imp 503 6533
imp 6535 89
imp 6534 6536
imp 6537 89
imp 6430 6538
imp 6434 584
imp 584 6434
imp 6541 89
imp 6540 6542
imp 6543 89
imp 1667 6544
all 6545
spec 1679 5 2161
spec 6546 17 6547
spec 6539 1 6548
mp 1683 6549 2161
mp 6525 2161 2161
intro 6551
intro 6552
mp 6528 6550 6553
intro 6554
dne 6555
* 5 17
= 341 1788
spec 66 17 2161
spec 6558 5 6559
subst 927 69 6557 6560 2161
mp 1635 6556 6561
intro 6562
mp 1684 2161 6563
= 1 436
refl 69
law 6566
subst 6565 69 6557 6560 6567
= 70 127
imp 6569 89
all 6570
imp 6571 89
= 70 163
imp 6573 89
all 6574
imp 6575 89
imp 6572 6576
spec 352 1 2161
spec 351 5 6578
spec 6577 17 6579
mp 371 6580 2161
subst 927 6557 69 6568 6581
intro 6582
mp 1685 6564 6583
intro 6584
intro 6585
gen 6586
gen 6587
gen 6588
mp 1692 6524 6589
intro 6590
* 17 51
spec 53 17 2161
= 59 163
imp 6594 89
all 6595
imp 6596 89
imp 503 945
imp 371 6598
all 6599
imp 6600 89
imp 1652 6601
imp 6602 89
imp 6603 89
imp 97 6604
imp 6605 89
= 55 127
imp 6607 89
all 6608
imp 6609 89
imp 584 945
imp 503 6611
all 6612
imp 6613 89
imp 6610 6614
imp 6615 89
imp 6616 89
imp 1652 6617
imp 6618 89
= 59 1490
imp 6620 89
all 6621
imp 6622 89
* 142 51
= 59 6624
imp 6625 89
all 6626
imp 6627 89
imp 6623 6628
imp 6434 6629
imp 6619 6630
= 55 142
imp 6632 89
all 6633
imp 6634 89
imp 455 945
imp 584 6636
all 6637
imp 6638 89
imp 6635 6639
imp 6640 89
imp 6641 89
imp 6610 6642
imp 6643 89
= 59 6592
imp 6645 89
all 6646
imp 6647 89
imp 1630 6648
imp 1635 6649
imp 6644 6650
all 6651
imp 1611 584
imp 455 6653
all 6654
imp 6655 89
imp 1603 6656
imp 6657 89
imp 6658 89
imp 1607 6659
imp 6660 89
imp 1625 1635
imp 1630 6662
imp 6661 6663
all 6664
all 6665
spec 1642 1 2161
spec 1641 5 6667
spec 6666 51 6668
spec 6652 17 6669
spec 6631 1 6670
spec 1663 1 2161
spec 1662 5 6672
mp 1667 6673 2161
mp 6606 6671 6674
= 4938 70
spec 6595 17 2161
= 1 163
spec 6558 1 6559
refl 70
law 6680
subst 6678 70 4938 6679 6681
mp 6676 6677 6682
intro 6683
mp 6597 6675 6684
mp 1671 6685 2161
subst 927 6592 17 6593 6686
intro 6687
mp 1672 2161 6688
= 70 1394
imp 6690 89
all 6691
imp 6692 89
imp 4469 6693
spec 351 17 6578
spec 6694 5 6695
mp 503 6696 2161
intro 6697
mp 1673 6689 6698
intro 6699
intro 6700
gen 6701
gen 6702
gen 6703
mp 1680 6591 6704
intro 6705
spec 97 5 2161
mp 1652 2161 6707
spec 97 1 2161
mp 97 2161 6709
spec 1644 1 2161
spec 1238 51 6711
spec 6426 1 2161
mp 503 6713 2161
mp 371 6714 2161
mp 946 6712 6715
intro 6716
intro 6717
gen 6718
mp 1655 6710 6719
intro 6720
mp 1658 6708 6721
intro 6722
intro 6723
gen 6724
gen 6725
mp 1664 6706 6726
intro 6727
spec 92 5 2161
subst 1042 5 1 2161 6729
intro 6730
gen 6731
gen 6732
mp 1645 6728 6733
intro 6734
* 127 599
= 59 6736
imp 6737 89
all 6738
imp 6739 89
= 59 884
imp 6741 89
all 6742
imp 6743 89
* 142 606
= 59 6745
imp 6746 89
all 6747
imp 6748 89
= 59 5611
imp 6750 89
all 6751
imp 6752 89
imp 6753 371
imp 6749 6754
all 6755
imp 6756 89
imp 6744 6757
imp 6758 89
imp 6759 89
imp 6740 6760
imp 6761 89
imp 6762 89
all 6763
* 282 777
= 59 6765
imp 6766 89
all 6767
imp 6768 89
imp 6769 1313
all 6770
imp 6771 89
imp 371 6772
imp 6773 89
imp 6774 89
imp 6749 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
spec 1583 3888 2161
spec 6780 1866 6781
= 70 6529
imp 6783 89
all 6784
imp 6785 89
= 341 884
imp 6787 89
all 6788
imp 6789 89
= 341 6736
imp 6791 89
all 6792
imp 6793 89
mp 6759 2161 2161
intro 6795
intro 6796
mp 6761 2161 6797
intro 6798
dne 6799
mp 6756 2161 2161
intro 6801
intro 6802
mp 6758 6800 6803
intro 6804
dne 6805
spec 6755 17 6806
= 1621 1621
spec 6792 282 2161
refl 1621
law 6810
mp 6808 6809 6811
intro 6812
mp 6794 6807 6813
= 1626 1626
spec 6788 142 2161
refl 1626
law 6817
mp 6815 6816 6818
intro 6819
mp 6790 6814 6820
* 142 282
= 341 6822
imp 6823 89
all 6824
imp 6825 89
= 70 6822
imp 6827 89
all 6828
imp 6829 89
imp 1042 1877
imp 1421 6831
imp 927 2249
imp 6488 6833
all 6834
spec 1046 17 2161
spec 6835 5 6836
spec 6832 6529 6837
= 341 5611
imp 6839 89
all 6840
imp 6841 89
= 341 6745
imp 6843 89
all 6844
imp 6845 89
* 282 606
= 59 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 503
imp 6769 6852
= 70 5611
imp 6854 89
all 6855
imp 6856 89
all 6853
imp 6858 89
imp 6857 6859
= 70 6745
imp 6861 89
all 6862
imp 6863 89
imp 6860 89
imp 6865 89
imp 6864 6866
mp 6865 2161 2161
intro 6868
intro 6869
mp 6867 2161 6870
intro 6871
dne 6872
mp 6858 2161 2161
intro 6874
intro 6875
mp 6860 6873 6876
intro 6877
dne 6878
spec 6853 17 6879
mp 6846 6880 2161
mp 6842 6881 2161
mp 345 6838 6882
* 282 599
= 59 6884
imp 6885 89
all 6886
imp 6887 89
* 282 17
* 6889 1
= 6890 1361
imp 6891 89
all 6892
imp 6893 89
imp 927 6894
* 599 17
* 6896 1
= 6897 4669
imp 6898 89
all 6899
imp 6900 89
imp 927 6901
all 6902
spec 1592 127 2161
spec 6903 1 6904
spec 6895 142 6905
imp 2500 1611
imp 5468 6907
= 1363 599
imp 6909 89
all 6910
imp 6911 89
all 6908
imp 6913 89
imp 6912 6914
= 1363 606
imp 6916 89
all 6917
imp 6918 89
imp 6915 89
imp 6920 89
imp 6919 6921
mp 6920 2161 2161
intro 6923
intro 6924
mp 6922 2161 6925
intro 6926
dne 6927
mp 6913 2161 2161
intro 6929
intro 6930
mp 6915 6928 6931
intro 6932
dne 6933
spec 6908 1 6934
= 3904 6745
imp 6936 89
all 6937
imp 6938 89
imp 1543 89
= 142 0
imp 6941 89
imp 6894 927
imp 6942 6943
= 282 0
imp 6945 89
imp 6901 927
imp 6946 6947
all 6948
spec 1598 127 2161
spec 6949 1 6950
spec 6944 599 6951
mp 6940 6952 2161
= 1 1394
subst 6954 341 5 2161 3477
mp 6864 2161 2161
intro 6956
intro 6957
mp 6867 2161 6958
intro 6959
dne 6960
subst 6769 5 341 6955 6961
mp 6939 6953 6962
mp 2500 6935 6963
= 3904 5611
imp 6965 89
all 6966
imp 6967 89
spec 6944 282 6951
mp 6940 6969 2161
mp 6857 2161 2161
intro 6971
intro 6972
mp 6860 6873 6973
intro 6974
dne 6975
subst 6851 5 341 6955 6976
mp 6968 6970 6977
mp 1611 6964 6978
mp 455 6906 6979
subst 6888 341 5 2161 6980
mp 6830 6883 6981
mp 6826 2161 6982
intro 6983
gen 6984
mp 1041 6821 6985
intro 6986
dne 6987
mp 6786 2161 6988
intro 6989
gen 6990
mp 6764 6782 6991
intro 6992
dne 6993
mp 1635 2161 6994
intro 6995
= 1 1631
= 1788 0
subst 1203 5 0 2161 2596
spec 49 17 2161
subst 6998 0 5 6999 7000
refl 6557
law 7002
subst 6997 6557 0 7001 7003
spec 102 1 2161
subst 927 0 6557 7004 7005
mp 1635 2161 7006
intro 7007
mp 1022 6996 7008
intro 7009
dne 7010
intro 7011
intro 7012
intro 7013
gen 7014
gen 7015
gen 7016
gen 7017
gen 7018
mp 1643 6735 7019
intro 7020
= 142 208
imp 7022 89
all 7023
spec 213 127 2161
mp 6940 7025 2161
* 161 282
= 7027 1
* 1490 5
* 282 142
* 7030 17
= 7031 1
= 1363 3726
spec 66 142 2161
spec 7033 17 7034
subst 7032 161 1626 7035 2161
* 5 6529
= 1 7031
* 6529 5
* 6822 17
= 7040 1
* 127 3888
* 142 1621
= 7043 1
* 1866 142
spec 4958 142 4964
* 163 142
= 7027 3726
refl 7047
law 7049
subst 7048 163 1866 4969 7050
= 1 7027
spec 4975 142 4976
subst 7052 7047 7042 7053 7050
subst 7044 7047 7045 7051 7054
subst 7044 7045 7037 7046 7055
* 127 1394
* 142 6889
= 7058 1396
spec 7033 5 7034
refl 7057
law 7061
subst 7059 1394 3888 7060 7062
* 6822 1
* 142 1363
= 7064 7065
spec 3910 142 3911
spec 7066 5 7067
subst 7041 7057 7042 7063 7068
subst 7041 7042 7037 7056 7069
= 7031 4938
spec 7033 127 7034
refl 7029
law 7073
subst 7071 1490 6529 7072 7074
subst 7032 7039 7037 7070 7075
subst 7038 7029 7037 7076 7074
subst 7028 7045 7037 7046 7051
subst 7028 7037 7029 7077 7078
subst 7028 7029 1626 7036 7079
subst 4661 142 208 2161 7080
mp 4646 4659 7081
mp 4644 2161 7082
intro 7083
gen 7084
mp 7024 7026 7085
intro 7086
dne 7087
mp 924 4585 7088
intro 7089
mp 345 2161 7090
intro 7091
gen 7092
mp 1588 2161 7093
intro 7094
dne 7095
intro 7096
intro 7097
gen 7098
gen 7099
gen 7100
mp 1599 7021 7101
intro 7102
* 1490 1
= 7104 161
imp 7105 89
all 7106
imp 7107 89
spec 7106 1 2161
= 7029 1
* 127 70
* 142 163
= 7112 1396
refl 7111
law 7114
subst 7113 70 5 2161 7115
* 1 1631
= 1 7112
= 7112 1
* 127 4938
* 142 1866
= 7121 1
* 1 436
* 5 1490
= 7124 59
spec 3897 17 3898
refl 7123
law 7127
subst 7125 436 1631 7126 7128
* 1788 17
spec 3891 17 3893
* 341 17
* 1394 127
= 7133 1788
refl 7132
law 7135
subst 7134 341 1788 3899 7136
= 1 7133
spec 3906 17 3912
subst 7138 7132 7120 7139 7136
subst 7122 7132 7130 7137 7140
subst 7122 7130 7123 7131 7141
subst 7122 7123 7117 7129 7142
subst 7113 70 4938 6679 7115
subst 7119 7120 7117 7143 7144
subst 7118 7111 7117 7145 7115
* 1631 1
= 7039 1
* 17 1788
= 7042 1
* 4938 127
* 1866 1
* 5 341
= 7152 7153
spec 85 17 3892
spec 7154 127 7155
* 70 127
= 7047 3896
refl 7157
law 7159
subst 7158 70 4938 6679 7160
= 1 7047
all 3906
spec 86 17 2161
spec 7163 1 7164
spec 4961 127 7165
subst 7162 7157 7149 7166 7160
subst 7150 7157 7151 7161 7167
subst 7150 7151 7117 7156 7168
* 17 341
= 7057 341
refl 7170
law 7172
subst 7171 341 1788 3899 7173
* 6529 1
* 127 1396
= 7175 7176
spec 7163 127 7164
spec 7177 1 7178
subst 7148 7170 7149 7174 7179
subst 7148 7149 7117 7169 7180
= 7029 64
refl 1585
law 7183
subst 7182 436 1631 7126 7184
subst 7110 7147 7117 7181 7185
subst 7110 7117 7111 7146 7186
subst 7110 7111 163 7116 7187
mp 1586 7109 7188
intro 7189
mp 7108 2161 7190
intro 7191
gen 7192
mp 926 2161 7193
intro 7194
dne 7195
intro 7196
gen 7197
gen 7198
gen 7199
mp 1593 7103 7200
intro 7201
= 25 17
imp 7203 89
all 7204
imp 7205 89
= 128 127
imp 7207 89
all 7208
imp 7209 89
imp 455 1313
all 7211
imp 7212 89
imp 371 7213
imp 7214 89
imp 7215 89
imp 584 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
imp 7210 7221
= 25 142
imp 7223 89
all 7224
imp 7225 89
imp 7226 1578
all 7227
spec 1581 5 2161
spec 7228 5 7229
spec 7222 1 7230
spec 107 5 2161
mp 7206 7231 7232
gen 7233
gen 7234
mp 1584 7202 7235
intro 7236
imp 2343 1578
all 7238
all 7239
imp 1581 7240
all 7241
= 25 0
imp 7243 89
all 7244
imp 7245 89
imp 7246 1578
all 7247
all 7248
ind 1581
imp 503 1251
all 7251
imp 7252 89
imp 92 7253
imp 7254 89
imp 7255 89
imp 371 7256
imp 7257 89
spec 1576 1 2161
imp 3652 89
all 7260
imp 7261 89
imp 503 503
imp 371 7263
all 7264
imp 7265 89
imp 7262 7266
imp 7267 89
imp 7268 89
imp 927 7269
imp 7270 89
spec 1249 5 2161
mp 7246 7272 2161
subst 1203 5 0 7273 2596
spec 1259 1 2161
subst 7271 0 5 7274 7275
mp 7258 7259 7276
intro 7277
intro 7278
gen 7279
gen 7280
mp 7249 7250 7281
imp 1275 1000
= 1278 17
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
imp 510 7288
imp 7289 89
imp 580 7290
imp 7291 89
imp 7283 7292
imp 7293 89
imp 7294 89
all 7295
spec 1311 1 2161
spec 1310 5 7297
imp 1569 89
all 7299
imp 7300 89
imp 1447 89
all 7302
imp 2795 1578
= 25 599
imp 7305 89
all 7306
imp 7307 89
imp 7308 1578
all 7309
spec 7310 1 2161
spec 7304 17 7311
= 7 648
imp 7313 89
all 7314
imp 7315 89
spec 355 1 2161
spec 354 127 7317
= 128 648
imp 7319 89
all 7320
imp 7321 89
imp 722 201
imp 1549 7323
imp 123 6152
imp 2339 7325
all 7326
spec 140 208 2161
spec 7327 17 7328
spec 7324 386 7329
mp 7291 2161 2161
intro 7331
intro 7332
mp 7293 2161 7333
intro 7334
dne 7335
= 0 17
imp 7337 89
= 2 127
imp 7339 89
all 7340
imp 7341 89
imp 4598 332
imp 112 7343
spec 225 0 2161
spec 7344 17 7345
spec 112 17 2161
mp 7342 7346 7347
refl 0
law 7349
subst 206 0 17 2161 7350
mp 1275 2161 7351
intro 7352
mp 7338 7348 7353
mp 580 7336 7354
mp 510 2161 2161
intro 7356
intro 7357
mp 7289 7355 7358
intro 7359
dne 7360
mp 510 7330 7361
mp 7322 7362 2161
mp 7316 7318 7363
mp 451 7312 7364
imp 1611 1431
all 7366
imp 7367 89
imp 584 7368
imp 7369 89
imp 7370 89
imp 455 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
spec 7374 1 2161
= 17 127
imp 6941 7378
= 319 282
imp 7380 89
all 7381
imp 7382 89
+ 1363 127
= 7384 142
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 1489 7389
imp 7390 89
imp 7383 7391
imp 7392 89
imp 7379 7393
imp 7394 89
imp 1611 371
imp 584 7396
all 7397
imp 7398 89
imp 455 7399
imp 7400 89
imp 7401 89
imp 503 7402
imp 7403 89
imp 7404 7373
imp 7395 7405
= 5 142
imp 6945 7407
= 319 599
imp 7409 89
all 7410
imp 7411 89
+ 2377 17
= 7413 282
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
imp 770 7418
imp 7419 89
imp 7412 7420
imp 7421 89
imp 7408 7422
imp 7423 89
imp 2500 371
imp 503 7425
all 7426
imp 7427 89
imp 1611 7428
imp 7429 89
imp 7430 89
imp 371 7431
imp 7432 89
imp 2500 7396
all 7434
imp 7435 89
imp 455 7436
imp 7437 89
imp 7438 89
imp 1611 7439
imp 7440 89
imp 7433 7441
imp 7424 7442
all 7443
= 599 0
imp 7445 1544
= 319 606
imp 7447 89
all 7448
imp 7449 89
+ 5476 17
= 7451 127
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 1741 7456
imp 7457 89
imp 7450 7458
imp 7459 89
imp 7446 7460
imp 7461 89
imp 5468 371
imp 503 7463
all 7464
imp 7465 89
imp 2500 7466
imp 7467 89
imp 7468 89
imp 371 7469
imp 7470 89
imp 5468 1322
all 7472
imp 7473 89
imp 503 7474
imp 7475 89
imp 7476 89
imp 2500 7477
imp 7478 89
imp 7471 7479
imp 7462 7480
all 7481
all 7482
spec 1574 127 2161
spec 7483 17 7484
spec 7444 5 7485
spec 7406 1 7486
mp 1561 7487 2161
mp 1447 7488 2161
mp 1569 7377 7489
intro 7490
mp 7376 2161 7491
intro 7492
gen 7493
mp 7303 7365 7494
intro 7495
dne 7496
mp 7301 2161 7497
intro 7498
gen 7499
mp 7296 7298 7500
intro 7501
dne 7502
mp 1578 2161 7503
intro 7504
subst 7271 0 5 6999 7275
mp 7258 7259 7506
intro 7507
mp 1578 2161 7508
intro 7509
mp 1022 7505 7510
intro 7511
dne 7512
intro 7513
gen 7514
gen 7515
intro 7516
gen 7517
mp 7242 7282 7518
mp 1582 7237 7519
intro 7520
imp 455 7396
all 7522
imp 7523 89
imp 455 7524
imp 7525 89
imp 7526 89
imp 584 7527
imp 7528 89
imp 7529 7373
imp 1611 1313
all 7531
imp 7532 89
imp 371 7533
imp 7534 89
imp 7535 89
imp 455 7536
imp 7537 89
imp 503 7396
all 7539
imp 7540 89
imp 455 7541
imp 7542 89
imp 7543 89
imp 371 7544
imp 7545 89
imp 7538 7546
all 7547
spec 1333 17 2161
spec 7548 127 7549
spec 7530 1 7550
+ 142 1363
= 1372 7552
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
all 7557
imp 7558 89
+ 142 4669
+ 282 2377
= 7560 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
all 7566
imp 7567 89
imp 7404 7529
imp 7568 7569
* 606 5
+ 282 7571
+ 127 5476
= 7572 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
all 7578
imp 7579 89
imp 455 7425
all 7581
imp 7582 89
imp 1611 7583
imp 7584 89
imp 7585 89
imp 584 7586
imp 7587 89
imp 7588 7433
imp 7580 7589
all 7590
+ 142 4981
* 777 1
+ 127 7593
= 7592 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 584 7463
all 7602
imp 7603 89
imp 2500 7604
imp 7605 89
imp 7606 89
imp 503 7607
imp 7608 89
imp 7609 7471
imp 7601 7610
all 7611
all 7612
spec 1452 127 2161
spec 7613 5 7614
spec 7591 17 7615
spec 7570 1 7616
imp 6941 1276
+ 1363 5
= 7619 142
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 1499 7624
imp 7625 89
imp 7383 7626
imp 7627 89
imp 7618 7628
imp 7629 89
+ 17 4669
= 7631 7561
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
imp 7630 7638
imp 1021 2138
= 1296 282
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 466 7645
imp 7646 89
imp 328 7647
imp 7648 89
imp 7640 7649
imp 7650 89
+ 599 341
= 1349 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7651 7659
all 7660
spec 1541 17 2161
spec 7661 127 7662
spec 7639 5 7663
mp 1561 7664 2161
mp 7559 7617 7665
mp 1447 7666 2161
mp 1439 7551 7667
intro 7668
intro 7669
gen 7670
gen 7671
gen 7672
gen 7673
mp 1575 7521 7674
intro 7675
imp 1275 206
+ 163 1
= 7678 142
imp 7679 89
imp 1458 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
imp 580 7685
imp 7686 89
imp 7677 7687
imp 7688 89
imp 7689 89
all 7690
= 1261 282
imp 7692 89
imp 510 7693
imp 7694 89
imp 7695 89
all 7696
imp 7697 89
imp 328 7698
imp 7699 89
imp 1476 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
spec 1484 17 2161
spec 7705 5 7706
+ 282 1396
= 1395 7708
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
spec 7713 1 2161
+ 5 70
* 17 0
+ 127 7718
= 7717 7719
spec 1533 0 2161
= 1349 1
+ 163 17
= 7723 1
* 127 0
+ 142 7725
= 1 7726
= 7726 1
add0 127
law 7729
= 7726 143
mul0 17
law 7732
refl 7719
law 7734
subst 7731 7718 0 7733 7735
subst 7728 2606 127 7730 7736
subst 7727 7719 127 7737 7735
= 5 127
imp 1275 7739
+ 341 17
= 7741 142
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 827 7746
imp 7747 89
imp 580 7748
imp 7749 89
imp 7740 7750
imp 7751 89
imp 1543 1021
= 162 282
imp 7754 89
imp 1499 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 447 7760
imp 7761 89
imp 7753 7762
imp 7763 89
imp 1543 2138
+ 1396 5
= 7766 282
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 1458 7771
imp 7772 89
imp 447 7773
imp 7774 89
imp 7765 7775
imp 7776 89
imp 7777 7679
imp 7764 7778
imp 6941 1021
= 7 599
imp 7781 89
all 7782
imp 7783 89
+ 6889 1
= 7785 599
imp 7786 89
imp 7784 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7383 7792
imp 7793 89
imp 7780 7794
imp 7795 89
imp 6941 2401
= 7619 599
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 1499 7802
imp 7803 89
imp 7383 7804
imp 7805 89
imp 7797 7806
imp 7807 89
imp 7808 1501
imp 7796 7809
all 7810
= 1459 606
imp 7812 89
imp 1458 7813
imp 7814 89
imp 7815 89
all 7816
imp 7817 89
imp 580 7818
imp 7819 89
imp 1454 7820
imp 7821 89
imp 1275 2501
= 1278 606
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 510 7828
imp 7829 89
imp 580 7830
imp 7831 89
imp 7823 7832
imp 7833 89
= 1261 599
imp 7834 7835
imp 7822 7836
all 7837
all 7838
spec 1529 127 2161
spec 7839 17 7840
spec 7811 1 7841
spec 7779 5 7842
mp 7689 7843 2161
mp 7752 7844 2161
subst 7724 127 7719 7738 7845
+ 4938 5
= 1 7723
= 7723 42
refl 1296
law 7850
subst 7849 70 4938 6679 7851
subst 7848 1296 7847 7852 7851
+ 5 4938
spec 2287 4938 2288
= 1349 25
refl 7717
law 7857
subst 7856 70 4938 6679 7858
subst 7722 7854 7847 7855 7859
subst 7722 7847 1296 7853 7860
subst 7722 1296 7719 7846 7861
mp 7720 7721 7862
intro 7863
mp 1535 7716 7864
intro 7865
mp 7715 2161 7866
intro 7867
gen 7868
mp 7691 7707 7869
intro 7870
dne 7871
intro 7872
gen 7873
gen 7874
gen 7875
mp 1542 7676 7876
intro 7877
imp 1543 1275
+ 1490 1
= 7880 282
imp 7881 89
imp 1499 7882
imp 7883 89
imp 7884 89
all 7885
imp 7886 89
imp 447 7887
imp 7888 89
imp 7879 7889
imp 7890 89
imp 7777 1463
imp 7891 7892
imp 447 7893
imp 7808 1504
imp 7796 7895
imp 7383 7896
all 7897
imp 7835 89
imp 510 7899
imp 7900 89
imp 7834 7901
imp 7822 7902
imp 580 7903
all 7904
all 7905
spec 1523 127 2161
spec 7906 17 7907
spec 7898 5 7908
spec 7894 1 7909
mp 580 7910 7354
mp 1470 7911 2161
mp 1289 7912 2161
mp 1262 2161 2161
intro 7914
intro 7915
mp 1264 7913 7916
intro 7917
dne 7918
mp 1262 2161 7919
intro 7920
= 532 1
mp 1277 2161 2161
intro 7923
intro 7924
mp 1288 2161 7925
intro 7926
dne 7927
mp 1275 7928 2161
spec 3 1 2161
= 532 13
= 436 1
* 0 5
spec 49 5 2161
= 436 4938
subst 7935 17 0 2161 6567
subst 7932 7933 0 7934 7936
refl 1261
law 7938
subst 7931 69 0 7937 7939
subst 7922 2 1 7930 7940
subst 7922 1 127 7929 7941
mp 1262 2161 7942
intro 7943
mp 1594 7921 7944
intro 7945
dne 7946
intro 7947
intro 7948
gen 7949
gen 7950
gen 7951
gen 7952
mp 1530 7878 7953
intro 7954
mp 1467 2161 2161
intro 7956
intro 7957
mp 1469 2161 7958
intro 7959
dne 7960
mp 580 7961 2161
= 532 142
imp 7963 89
imp 1549 7964
imp 7965 89
= 1550 282
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 1549 7971
imp 7972 89
imp 1489 7968
imp 7974 89
+ 7030 1
= 7976 599
imp 7977 89
imp 7784 7978
imp 7979 89
imp 1544 89
imp 1916 7981
+ 1490 5
= 7983 282
imp 7984 89
imp 598 7985
imp 7986 89
= 752 599
imp 7988 89
all 7989
imp 7990 89
+ 7030 17
= 7992 599
imp 7993 89
imp 7991 7994
imp 7995 89
+ 1361 1
= 7997 599
imp 7998 89
imp 7784 7999
imp 8000 89
= 142 5
imp 8002 1507
imp 8003 89
imp 8001 8004
imp 7996 8005
= 649 606
imp 8007 89
all 8008
imp 8009 89
* 599 282
+ 8011 127
= 8012 606
imp 8013 89
imp 8010 8014
imp 8015 89
= 7 606
imp 8017 89
all 8018
imp 8019 89
+ 4669 1
= 8021 606
imp 8022 89
imp 8020 8023
imp 8024 89
= 282 5
imp 1916 89
imp 8026 8027
imp 8028 89
imp 8025 8029
imp 8016 8030
all 8031
* 606 599
+ 8033 17
= 8034 777
imp 8035 89
imp 6143 8036
imp 8037 89
= 7 777
imp 8039 89
all 8040
imp 8041 89
+ 7571 1
= 8043 777
imp 8044 89
imp 8042 8045
imp 8046 89
= 599 5
imp 8048 1507
imp 8049 89
imp 8047 8050
imp 8038 8051
all 8052
all 8053
= 752 810
imp 8055 89
all 8056
imp 8057 89
+ 3298 17
= 8059 810
imp 8060 89
imp 8058 8061
imp 8062 89
= 7 810
imp 8064 89
all 8065
imp 8066 89
+ 4981 1
= 8068 810
imp 8069 89
imp 8067 8070
imp 8071 89
imp 8072 1509
imp 8063 8073
all 8074
all 8075
all 8076
= 1491 1885
imp 8078 89
imp 1489 8079
imp 8080 89
= 1500 1885
imp 8082 89
imp 1499 8083
imp 8084 89
imp 8085 1509
imp 8081 8086
all 8087
all 8088
all 8089
all 8090
spec 1516 282 2161
spec 8091 142 8092
spec 8077 127 8093
spec 8054 5 8094
spec 8032 1 8095
spec 8006 17 8096
mp 7987 8097 2161
mp 7975 8098 2161
mp 1544 2161 2161
intro 8100
intro 8101
mp 7982 8099 8102
intro 8103
dne 8104
subst 7980 5 17 8105 2161
intro 8106
mp 1489 2161 2161
mp 7967 8108 2161
intro 8109
mp 7975 8107 8110
mp 1495 2161 8111
intro 8112
gen 8113
mp 7969 2161 8114
intro 8115
dne 8116
intro 8117
mp 7970 2161 2161
intro 8119
intro 8120
mp 7972 2161 8121
intro 8122
dne 8123
mp 7970 8118 8124
intro 8125
mp 1549 2161 2161
intro 8127
intro 8128
mp 7972 2161 8129
intro 8130
dne 8131
mp 1549 8126 8132
intro 8133
imp 1543 7407
imp 447 7973
imp 8136 89
imp 8135 8137
mp 8136 2161 2161
intro 8139
intro 8140
mp 8138 2161 8141
intro 8142
dne 8143
mp 447 8144 2161
mp 7973 8134 8145
intro 8146
mp 1460 2161 2161
intro 8148
intro 8149
mp 1462 2161 8150
intro 8151
dne 8152
mp 1460 8147 8153
intro 8154
mp 1458 2161 2161
intro 8156
intro 8157
mp 1462 2161 8158
intro 8159
dne 8160
mp 1458 8155 8161
intro 8162
mp 1463 8163 2161
mp 7966 2161 8164
intro 8165
gen 8166
mp 1465 7962 8167
intro 8168
dne 8169
intro 8170
intro 8171
intro 8172
gen 8173
gen 8174
gen 8175
gen 8176
mp 1524 7955 8177
intro 8178
= 282 208
imp 8180 89
all 8181
spec 425 142 2161
= 319 386
imp 8184 89
all 8185
imp 8186 89
= 319 648
imp 8188 89
all 8189
imp 8190 89
imp 6162 332
imp 8191 8192
spec 4614 183 4615
spec 8193 142 8194
imp 112 323
spec 190 0 2161
spec 8196 17 8197
mp 7342 8198 7347
mp 8187 8195 8199
intro 8108
intro 8201
mp 1494 2161 8202
intro 8203
dne 8204
mp 1489 8200 8205
mp 7383 8183 8206
= 142 17
imp 1505 89
imp 8208 8209
imp 8210 89
= 649 6
imp 8212 89
all 8213
imp 8214 89
* 208 142
+ 8216 127
= 8217 599
imp 8218 89
imp 8215 8219
imp 8220 89
* 208 17
+ 8222 5
= 8223 599
imp 8224 89
imp 188 8225
imp 8226 89
= 128 282
imp 8228 89
all 8229
imp 8230 89
= 3979 5
imp 8232 89
all 8233
imp 8234 89
imp 2681 2317
imp 8235 8236
spec 229 142 2161
spec 8237 17 8238
= 752 183
imp 8240 89
all 8241
imp 8242 89
* 6 127
+ 8244 17
= 8245 606
+ 58 142
= 8247 606
imp 8248 451
imp 8246 8249
imp 8243 8250
= 649 386
imp 8252 89
all 8253
imp 8254 89
* 183 5
+ 8256 127
= 8257 777
* 183 1
+ 8259 282
= 8260 777
imp 8261 219
imp 8258 8262
imp 8255 8263
all 8264
= 2767 648
imp 8266 89
all 8267
imp 8268 89
+ 2255 142
= 8270 810
= 674 810
imp 8272 219
imp 8271 8273
imp 8269 8274
all 8275
all 8276
= 656 1885
= 659 1885
imp 8279 219
imp 8278 8280
imp 654 8281
all 8282
all 8283
all 8284
= 656 2448
= 659 2448
imp 8287 219
imp 8286 8288
imp 654 8289
all 8290
all 8291
all 8292
all 8293
spec 668 599 2161
spec 8294 1 8295
spec 8285 5 8296
spec 8277 127 8297
spec 8265 17 8298
spec 8251 142 8299
mp 188 8300 2161
mp 8224 8301 2161
mp 8218 8302 2161
mp 2910 8239 8303
= 2767 183
imp 8305 89
all 8306
imp 8307 89
* 6 282
+ 8309 142
= 8310 606
+ 58 17
= 8312 606
imp 8313 2681
imp 8311 8314
imp 8308 8315
= 3332 386
imp 8317 89
all 8318
imp 8319 89
+ 8256 282
= 8321 777
+ 8259 127
= 8323 777
imp 8324 219
imp 8322 8325
imp 8320 8326
all 8327
+ 1830 1
= 8329 648
imp 8330 89
all 8331
imp 8332 89
+ 2255 599
= 8334 810
imp 8335 8273
imp 8333 8336
all 8337
all 8338
spec 8285 127 8296
spec 8339 5 8340
spec 8328 142 8341
spec 8316 17 8342
mp 8215 8343 2161
mp 8218 8344 2161
mp 8224 8345 2161
mp 8231 8304 8346
mp 8208 2161 8347
+ 8216 5
= 8217 8349
+ 1 142
= 8351 42
imp 8352 8208
= 3968 13
imp 8354 8026
all 8355
spec 46 127 2161
spec 8356 5 8357
spec 8353 8216 8358
= 8310 1
= 8245 8312
refl 142
law 8362
subst 2401 142 17 8347 8363
refl 8223
law 8365
subst 8361 17 142 8364 8366
= 1 8245
subst 8368 8223 599 2161 8366
subst 5028 8223 8349 8367 8369
subst 8360 599 8349 8370 2161
mp 8350 8359 8371
mp 1505 8348 8372
intro 8373
intro 8374
mp 8224 2161 2161
intro 8376
intro 8377
mp 8226 2161 8378
intro 8379
dne 8380
mp 8224 8375 8381
intro 8382
mp 188 2161 2161
intro 8384
intro 8385
mp 8226 2161 8386
intro 8387
dne 8388
mp 188 8383 8389
intro 8390
+ 1788 17
= 8392 606
imp 8393 89
imp 6152 8394
imp 8395 89
subst 8396 282 208 2161 2161
mp 8227 8391 8397
intro 8398
mp 8218 2161 2161
intro 8400
intro 8401
mp 8220 2161 8402
intro 8403
dne 8404
mp 8218 8399 8405
intro 8406
mp 8215 2161 2161
intro 8408
intro 8409
mp 8220 2161 8410
intro 8411
dne 8412
mp 8215 8407 8413
intro 8414
= 2767 5
imp 8416 89
all 8417
imp 8418 89
+ 3726 142
= 8420 606
imp 8421 89
imp 8419 8422
imp 8423 89
subst 8424 282 208 2161 2161
mp 8221 8415 8425
mp 8211 2161 8426
intro 8427
gen 8428
mp 8182 8207 8429
intro 8430
dne 8431
intro 8432
intro 8433
gen 8434
gen 8435
gen 8436
gen 8437
gen 8438
gen 8439
mp 1517 8179 8440
intro 8441
= 1261 142
imp 8443 89
imp 510 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 332 8452
spec 1273 5 2161
spec 8453 1 8454
spec 7344 1 7345
spec 112 1 2161
mp 112 8456 8457
subst 206 0 1 2161 7350
mp 206 2161 8459
intro 8460
mp 4598 8458 8461
mp 332 8455 8462
imp 7691 89
imp 1543 206
imp 1504 89
all 8466
imp 8467 89
imp 447 8468
imp 8469 89
imp 8465 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
spec 8473 5 2161
imp 1463 7891
imp 1504 7796
all 8478
imp 7901 7822
all 8480
all 8481
spec 1474 127 2161
spec 8482 17 8483
spec 8479 5 8484
spec 8477 1 8485
mp 1265 8486 2161
mp 1470 8476 8487
intro 8488
mp 8475 2161 8489
intro 8490
gen 8491
mp 1267 2161 8492
intro 8493
dne 8494
mp 8464 2161 8495
intro 8496
gen 8497
mp 1270 8463 8498
intro 8499
dne 8500
mp 1483 2161 8501
intro 8502
= 0 0
imp 206 8504
* 5 0
+ 8506 1
= 8507 17
imp 8508 89
imp 466 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 332 8514
imp 8515 89
imp 8505 8516
imp 8517 89
spec 1481 0 2161
intro 7350
mp 8505 2161 8520
spec 4599 1 4600
mp 332 8522 2161
subst 1000 1 0 2161 3672
mp 4597 8523 8524
intro 8525
dne 8526
intro 8527
mp 8515 8521 8528
intro 8529
mp 8518 8519 8530
intro 8531
mp 1483 2161 8532
intro 8533
mp 207 8503 8534
intro 8535
dne 8536
gen 8537
gen 8538
mp 1485 8442 8539
intro 8540
spec 4599 17 4600
= 319 183
imp 8543 89
all 8544
imp 8545 89
imp 201 332
imp 8546 8547
spec 4614 208 4615
spec 8548 17 8549
spec 8196 1 8197
mp 112 8551 8457
mp 323 8550 8552
mp 1264 2161 7358
intro 8554
dne 8555
mp 510 8553 8556
mp 580 8542 8557
subst 1276 17 0 2161 5851
mp 7337 8558 8559
intro 8560
dne 8561
intro 8562
mp 1454 2161 8563
spec 1464 1 2161
mp 1265 8565 2161
intro 8566
intro 8567
mp 1467 8564 8568
intro 8569
intro 8570
gen 8571
gen 8572
gen 8573
gen 8574
mp 1475 8541 8575
intro 8576
+ 127 69
+ 0 70
= 8578 8579
imp 8580 89
all 8581
imp 8582 89
imp 8583 89
all 8584
imp 8585 89
spec 1359 1 2161
spec 1358 5 8587
+ 142 69
= 8589 8579
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
+ 142 70
= 8578 8597
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
+ 142 163
+ 282 341
= 8605 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
all 8611
imp 8612 89
+ 282 163
+ 17 341
= 8614 8615
imp 8616 89
all 8617
imp 8618 89
imp 8619 89
all 8620
imp 8621 89
= 8605 8615
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
imp 8622 8629
imp 8613 8630
+ 282 1394
= 8632 1406
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
= 8632 1397
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
all 8644
imp 8645 89
imp 1404 8646
imp 8639 8647
all 8648
spec 1392 1 2161
spec 1391 5 8650
spec 8649 17 8651
spec 8631 0 8652
+ 127 70
= 8589 8654
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
= 1349 8606
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8622 8668
spec 1416 1 2161
spec 1415 17 8670
spec 8669 5 8671
= 70 282
imp 8673 89
all 8674
imp 8675 89
+ 282 4669
+ 17 2377
= 8677 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 8685 8622
imp 8676 8686
= 341 599
imp 8688 89
all 8689
imp 8690 89
+ 127 7571
+ 17 5476
= 8692 8693
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 1404
imp 8691 8701
all 8702
spec 1426 1 2161
spec 1425 127 8704
spec 8703 17 8705
spec 8687 5 8706
mp 1436 2161 2161
intro 8708
intro 8709
mp 1438 2161 8710
intro 8711
dne 8712
mp 584 2161 2161
intro 8714
intro 8715
mp 1435 8713 8716
intro 8717
dne 8718
mp 584 8707 8719
mp 1371 8720 2161
mp 8661 8672 8721
mp 8604 8653 8722
spec 1429 1 2161
spec 1428 17 8724
mp 1438 2161 5315
intro 8726
dne 8727
mp 503 8725 8728
mp 8596 8723 8729
mp 8586 8588 8730
mp 371 2161 8731
mp 584 2161 8719
imp 1611 503
imp 455 8734
all 8735
imp 8736 89
imp 8676 8737
imp 8738 89
imp 8739 89
imp 4469 8740
mp 8739 2161 2161
intro 8742
intro 8743
mp 8741 2161 8744
intro 8745
dne 8746
mp 8736 2161 2161
intro 8748
intro 8749
mp 8738 8747 8750
intro 8751
dne 8752
spec 8735 1 8753
+ 282 69
= 8755 8579
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
spec 1358 127 8587
= 8755 8597
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
+ 599 163
= 8771 8606
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
all 8776
imp 8777 89
= 8771 8615
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
all 8783
imp 8784 89
imp 8622 8785
imp 8778 8786
+ 606 1394
= 8788 1406
imp 8789 89
all 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
= 8788 1397
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 1404 8802
imp 8795 8803
all 8804
spec 1391 127 8650
spec 8805 17 8806
spec 8787 0 8807
+ 282 70
= 8589 8809
imp 8810 89
all 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
spec 8669 127 8671
= 7572 8693
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
all 8822
imp 8823 89
imp 8824 8622
imp 4450 8825
+ 127 4981
+ 17 7593
= 8827 8828
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 1404
imp 4456 8836
all 8837
spec 1425 142 8704
spec 8838 17 8839
spec 8826 127 8840
mp 455 8841 2161
+ 142 2377
= 8677 8843
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
+ 599 7571
= 8851 8693
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
+ 17 7571
+ 599 5476
= 8859 8860
imp 8861 89
all 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8858 8867
+ 17 4981
= 8869 7594
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8835 8876
all 8877
spec 1416 142 2161
spec 8878 127 8879
spec 8868 17 8880
mp 8850 8881 2161
mp 7568 8842 8882
mp 8816 8817 8883
mp 8770 8808 8884
mp 503 8725 2161
mp 8596 8885 8886
mp 8762 8763 8887
mp 584 8754 8888
mp 455 8889 2161
intro 8890
intro 8891
gen 8892
mp 1441 8733 8893
intro 8894
mp 1444 8732 8895
intro 8896
intro 8897
intro 8898
gen 8899
gen 8900
gen 8901
gen 8902
mp 1453 8577 8903
intro 8904
+ 0 1396
= 1395 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
+ 17 7725
= 8914 1350
imp 8915 89
all 8916
imp 8917 89
spec 8911 0 2161
+ 5 7718
= 8920 8579
spec 8916 1 2161
= 8914 1
= 163 1
+ 0 163
= 1 8925
= 8925 1
+ 0 4938
spec 3 4938 2161
= 8925 2
refl 8579
law 8931
subst 8930 70 4938 6679 8932
subst 8927 8928 4938 8929 8933
subst 8926 8579 4938 8934 8932
subst 8924 4938 8579 8935 6679
subst 6678 70 5 2161 6681
subst 1506 70 8579 8936 8937
= 8914 25
refl 8920
law 8940
subst 8939 7718 0 7733 8941
subst 8923 2294 5 2300 8942
subst 8923 5 8579 8938 8943
mp 8921 8922 8944
intro 8945
mp 8918 8919 8946
intro 8947
mp 8913 2161 8948
intro 8949
gen 8950
mp 926 2161 8951
intro 8952
dne 8953
intro 8954
gen 8955
gen 8956
mp 1430 8905 8957
intro 8958
+ 127 2377
= 7560 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
+ 142 5476
= 7572 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
all 8973
imp 8974 89
+ 599 4981
+ 282 7593
= 8976 8977
imp 8978 89
all 8979
imp 8980 89
imp 8981 89
all 8982
imp 8983 89
* 606 436
+ 282 8985
= 8986 8968
imp 8987 89
all 8988
imp 8989 89
spec 8982 69 2161
* 599 69
+ 142 8992
* 599 70
+ 127 8994
= 8993 8995
spec 8988 70 2161
= 8986 1
* 6896 5
+ 142 8999
* 3257 17
+ 282 9001
= 9002 1
+ 282 6896
= 9004 1
= 7560 1
+ 127 6897
* 3257 5
+ 142 9008
= 9009 1
* 1 5842
+ 9011 127
* 606 163
+ 142 9013
= 1 9014
= 9014 1
+ 127 9011
= 143 8351
spec 15 127 2161
spec 9018 9011 9019
= 9014 143
= 9013 1
* 599 4938
* 606 1866
= 9024 1
* 1 6896
* 5 3257
= 9027 59
= 5476 3784
spec 66 599 2161
spec 9029 17 9030
refl 9026
law 9032
subst 9028 6896 5842 9031 9033
* 3761 17
* 845 1
* 5 5476
= 9036 9037
spec 85 599 3892
spec 9038 17 9039
* 2377 17
* 7571 127
= 9042 1788
spec 9029 1 9030
refl 9041
law 9045
subst 9043 2377 3761 9044 9046
= 1 9042
* 7571 1
* 606 59
= 9049 9050
* 4981 1
* 777 59
= 9052 9053
all 9054
spec 86 599 2161
spec 9055 1 9056
spec 9051 17 9057
subst 9048 9041 9023 9058 9046
subst 9025 9041 9035 9047 9059
subst 9025 9035 9026 9040 9060
subst 9025 9026 9011 9034 9061
= 9013 5476
refl 8994
law 9064
subst 9063 70 4938 6679 9065
subst 9022 9023 9011 9062 9066
refl 8995
law 9068
subst 9021 8994 9011 9067 9069
subst 9016 9017 9012 9020 9070
subst 9015 8995 9012 9071 9069
= 9009 143
= 9008 1
* 5842 1
* 5676 5
= 9076 1
* 17 3761
* 127 845
= 9079 1
* 4938 599
spec 7154 599 7155
* 70 599
* 163 606
= 9084 3784
refl 9083
law 9086
subst 9085 70 4938 6679 9087
= 1 9084
spec 4961 599 7165
subst 9089 9083 9078 9090 9087
subst 9080 9083 9081 9088 9091
subst 9080 9081 9011 9082 9092
* 17 2377
* 127 7571
= 9095 341
refl 9094
law 9097
subst 9096 2377 3761 9044 9098
* 5676 1
* 127 5476
= 9100 9101
spec 7163 599 7164
spec 9102 1 9103
subst 9077 9094 9078 9099 9104
subst 9077 9078 9011 9093 9105
= 9008 64
refl 6897
law 9108
subst 9107 6896 5842 9031 9109
subst 9074 9075 9011 9106 9110
refl 9007
law 9112
subst 9073 6897 9011 9111 9113
subst 9010 9017 9012 9020 9114
subst 9010 9012 8995 9072 9115
+ 142 64
= 7560 9117
= 1 3257
refl 6896
law 9120
subst 9119 6896 282 2161 9121
refl 1364
law 9123
subst 9118 282 6896 9122 9124
subst 9006 9007 8995 9116 9125
subst 9005 1364 8995 9126 2161
+ 282 4938
= 9002 9128
refl 9000
law 9130
subst 9129 6896 282 2161 9131
subst 9003 1362 8995 9127 9132
* 5 5842
+ 9134 142
= 1 9002
+ 142 9134
spec 3969 9134 3970
= 9002 2906
= 9001 1
* 5842 5
* 5676 17
= 9142 1
* 17 949
* 17 606
* 127 9145
= 9146 1
* 6557 599
= 7147 7170
spec 4962 17 4963
spec 9149 599 9150
* 69 599
* 436 606
= 9153 3784
refl 9152
law 9155
subst 9154 69 6557 6560 9156
= 1 9153
= 1585 7111
spec 7163 5 7164
spec 9159 599 9160
subst 9158 9152 9144 9161 9156
subst 9147 9152 9148 9157 9162
subst 9147 9148 9134 9151 9163
* 17 4669
* 127 4670
= 9166 341
spec 9029 5 9030
refl 9165
law 9169
subst 9167 4669 949 9168 9170
spec 9102 5 9103
subst 9143 9165 9144 9171 9172
subst 9143 9144 9134 9164 9173
= 9001 4938
refl 8999
law 9176
subst 9175 6896 5842 9031 9177
subst 9140 9141 9134 9174 9178
subst 9139 8999 9134 9179 9131
subst 9003 9137 9135 9138 9180
subst 9136 9000 9135 9181 9131
= 8986 2906
= 8985 1
* 599 6557
* 606 1631
= 9186 1
* 5 6896
* 17 3257
= 9189 70
refl 9188
law 9191
subst 9190 6896 5842 9031 9192
* 949 17
* 9145 1
* 17 5476
= 9195 9196
spec 4962 599 4963
spec 9197 17 9198
* 4669 17
* 4670 127
= 9201 1788
refl 9200
law 9203
subst 9202 4669 949 9168 9204
= 1 9201
* 4670 1
* 606 70
= 9207 9208
spec 9055 5 9056
spec 9209 17 9210
subst 9206 9200 9185 9211 9204
subst 9187 9200 9194 9205 9212
subst 9187 9194 9188 9199 9213
subst 9187 9188 9134 9193 9214
= 8985 5476
refl 8992
law 9217
subst 9216 69 6557 6560 9218
subst 9184 9185 9134 9215 9219
refl 8993
law 9221
subst 9183 8992 9134 9220 9222
subst 8998 9137 9135 9138 9223
subst 8998 9135 9000 9182 9224
subst 8998 9000 8995 9133 9225
mp 8996 8997 9226
intro 9227
mp 8990 8991 9228
intro 9229
mp 8984 2161 9230
intro 9231
gen 9232
mp 1367 2161 9233
intro 9234
dne 9235
mp 8975 2161 9236
intro 9237
gen 9238
mp 1370 2161 9239
intro 9240
dne 9241
mp 8967 2161 9242
intro 9243
gen 9244
mp 1420 2161 9245
intro 9246
dne 9247
intro 9248
intro 9249
gen 9250
gen 9251
gen 9252
gen 9253
mp 1427 8959 9254
intro 9255
spec 7566 1 2161
= 1397 1395
spec 7554 5 2161
+ 142 6889
= 1 9260
refl 1395
law 9262
subst 9261 1395 1397 2161 9263
mp 9258 9259 9264
intro 9265
mp 7556 9257 9266
intro 9267
mp 7568 2161 9268
intro 9269
gen 9270
mp 1400 2161 9271
intro 9272
dne 9273
mp 7559 2161 9274
intro 9275
gen 9276
mp 1403 2161 9277
intro 9278
dne 9279
intro 9280
gen 9281
gen 9282
gen 9283
mp 1417 9256 9284
intro 9285
= 8677 8960
imp 9287 89
all 9288
imp 9289 89
imp 9290 89
all 9291
imp 9292 89
= 8851 8968
imp 9294 89
all 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
+ 606 4981
= 9301 8977
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
all 9306
imp 9307 89
* 810 5
+ 777 9309
+ 599 4986
= 9310 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
* 777 148
+ 606 9319
= 9320 8977
imp 9321 89
all 9322
imp 9323 89
spec 9316 150 2161
* 606 150
+ 599 9326
* 606 25
+ 142 9328
= 9327 9329
spec 9322 25 2161
= 9320 1
+ 599 3257
+ 9333 7571
* 777 142
+ 606 9335
* 777 17
+ 9336 9337
= 9338 1
+ 282 4670
+ 9340 7571
+ 599 3298
+ 9342 9337
= 9343 1
+ 7572 4670
+ 599 9337
+ 9346 3298
= 9347 1
+ 8968 4670
+ 282 4981
+ 9350 3298
= 9351 1
+ 9145 142
+ 3784 9353
* 777 150
+ 282 9355
= 1 9356
= 9356 1
+ 3784 9145
+ 142 9359
+ 1742 4944
+ 282 9361
= 9362 1
+ 142 9145
+ 3784 9364
+ 282 4944
+ 1742 9366
+ 1742 1
= 9367 9368
spec 3969 9145 3970
refl 9365
law 9371
subst 9369 9364 9353 9370 9372
+ 282 9368
+ 1742 2906
= 9374 9375
spec 3982 3784 3983
spec 9376 9145 9377
subst 9363 9365 9354 9373 9378
= 9356 2906
= 9355 1
* 606 42
+ 5 127
* 777 9383
= 9384 1
+ 5476 4670
+ 4981 3298
= 9387 1
+ 3784 4670
+ 1742 3298
= 9390 9368
* 1 777
= 7593 9392
spec 66 606 2161
spec 9393 17 9394
refl 9389
law 9396
subst 9391 4670 9145 9395 9397
+ 1 3298
= 9387 9399
spec 9393 1 9394
refl 9386
law 9402
subst 9400 5476 3784 9401 9403
subst 9388 9389 9359 9398 9404
* 777 8
+ 4981 7593
= 9406 9407
* 810 8
+ 9309 4986
= 9409 9410
all 9411
spec 74 606 2161
spec 9412 1 9413
spec 9408 17 9414
subst 9385 9386 9359 9405 9415
= 9355 7593
spec 2602 1 2603
refl 9328
law 9419
subst 9417 25 42 9418 9420
subst 9381 9382 9359 9416 9421
refl 9329
law 9423
subst 9380 9328 9359 9422 9424
subst 9358 9360 9354 9379 9425
subst 9357 9329 9354 9426 9424
+ 3784 142
+ 9428 9145
+ 1742 282
+ 9430 4944
= 9431 1
+ 9430 1
= 9433 9375
+ 4952 5
+ 9435 1
+ 4952 8
= 9436 9437
all 9438
spec 23 3784 2161
spec 9439 142 9440
spec 9434 9145 9441
subst 9432 9365 9354 9373 9442
+ 9428 4670
+ 9430 3298
= 9445 9433
refl 9444
law 9447
subst 9446 4670 9145 9395 9448
= 9351 9399
= 9350 1
+ 142 3784
spec 3969 3784 3970
= 9350 2906
refl 8968
law 9455
subst 9454 5476 3784 9401 9456
subst 9451 9452 9428 9453 9457
refl 9349
law 9459
subst 9450 8968 9428 9458 9460
subst 9352 9444 9429 9449 9461
subst 9352 9429 9354 9443 9462
subst 9352 9354 9329 9427 9463
= 9347 9399
refl 9345
law 9466
subst 9465 7572 8968 2161 9467
subst 9348 9349 9329 9464 9468
+ 9145 282
+ 845 9470
= 1 9347
+ 845 282
+ 9473 9145
+ 4665 599
+ 9475 4944
= 9476 1
+ 282 9145
+ 845 9478
+ 599 4944
+ 4665 9480
+ 4665 1
= 9481 9482
+ 1 599
= 3979 9484
spec 15 282 2161
spec 9485 9145 9486
refl 9479
law 9488
subst 9483 9478 9470 9487 9489
+ 9475 1
+ 4665 3979
= 9491 9492
+ 4134 5
+ 9494 1
+ 4134 8
= 9495 9496
all 9497
spec 23 845 2161
spec 9498 282 9499
spec 9493 9145 9500
subst 9477 9479 9471 9490 9501
+ 9473 4670
+ 9475 3298
= 9504 9491
refl 9503
law 9506
subst 9505 4670 9145 9395 9507
= 9346 1
+ 282 845
spec 9485 845 9486
= 9346 3979
spec 9393 5 9394
refl 7572
law 9514
subst 9512 7571 845 9513 9515
subst 9509 9510 9473 9511 9516
subst 9465 7572 9473 9517 9467
subst 9348 9503 9474 9508 9518
subst 9348 9474 9471 9502 9519
subst 9472 9345 9471 9520 9467
+ 9470 845
+ 4944 599
+ 9523 4665
= 9524 1
+ 9145 9473
+ 4944 9482
+ 4944 1
+ 4665 9528
= 9527 9529
+ 4948 8
+ 4948 1
+ 5 9532
= 9531 9533
all 9534
spec 34 9145 2161
spec 9535 845 9536
spec 9530 282 9537
+ 9145 9510
+ 599 4665
+ 4944 9540
= 9541 9528
refl 9539
law 9543
subst 9542 9510 9473 9511 9544
+ 9523 1
+ 4944 3979
= 9546 9547
+ 4948 5
+ 9549 1
= 9550 9531
all 9551
spec 23 9145 2161
spec 9552 282 9553
spec 9548 845 9554
subst 9525 9539 9526 9545 9555
subst 9525 9526 9471 9538 9556
+ 9470 7571
+ 9523 9337
= 9559 9546
refl 9558
law 9561
subst 9560 7571 845 9513 9562
+ 1 9337
= 9343 9564
= 9342 1
= 9342 3979
refl 9340
law 9568
subst 9567 4670 9145 9395 9569
subst 9566 9478 9470 9487 9570
refl 9341
law 9572
subst 9565 9340 9470 9571 9573
subst 9344 9558 9522 9563 9574
subst 9344 9522 9471 9557 9575
subst 9344 9471 9345 9521 9576
subst 9344 9345 9329 9469 9577
= 9338 9564
refl 9334
law 9580
subst 9579 9333 9340 2161 9581
subst 9339 9341 9329 9578 9582
+ 5676 599
+ 845 9584
= 1 9338
+ 9584 845
* 142 777
+ 9588 606
+ 9589 4665
= 9590 1
+ 845 599
+ 5676 9592
+ 9588 9482
+ 9588 1
+ 4665 9595
= 9594 9596
* 282 810
+ 9598 8
+ 9598 1
+ 5 9600
= 9599 9601
all 9602
spec 34 5676 2161
spec 9603 845 9604
spec 9597 599 9605
+ 599 845
+ 5676 9607
+ 606 4665
+ 9588 9609
= 9610 9595
+ 1 606
= 6135 9612
spec 15 599 2161
spec 9613 845 9614
refl 9608
law 9616
subst 9611 9607 9592 9615 9617
+ 9589 1
+ 9588 6135
= 9619 9620
+ 9598 5
+ 9622 1
= 9623 9599
all 9624
spec 23 5676 2161
spec 9625 599 9626
spec 9621 845 9627
subst 9591 9608 9593 9618 9628
subst 9591 9593 9585 9606 9629
+ 9584 7571
+ 9589 9337
= 9632 9619
refl 9631
law 9634
subst 9633 7571 845 9513 9635
= 9336 1
+ 599 5676
spec 9613 5676 9614
= 9336 6135
spec 9393 127 9394
refl 9333
law 9642
subst 9640 3257 5676 9641 9643
subst 9637 9638 9584 9639 9644
subst 9579 9333 9584 9645 9581
subst 9339 9631 9587 9636 9646
subst 9339 9587 9585 9630 9647
subst 9586 9334 9585 9648 9581
+ 845 5676
+ 599 9650
+ 4665 9588
+ 606 9652
= 9653 1
+ 845 9638
+ 606 9588
+ 4665 9656
= 9657 9482
refl 9655
law 9659
subst 9658 9638 9584 9639 9660
+ 606 9482
+ 4665 6135
= 9662 9663
+ 777 8
+ 5 6144
= 9665 9666
all 9667
spec 34 599 2161
spec 9668 845 9669
spec 9664 5676 9670
subst 9654 9655 9585 9661 9671
= 9320 6135
= 9319 1
* 606 9383
* 777 3956
= 9676 1
+ 7571 3257
+ 9337 9335
= 9679 1
+ 845 3257
+ 4665 9335
= 9682 9482
refl 9681
law 9684
subst 9683 3257 5676 9641 9685
+ 1 9335
= 9679 9687
refl 9678
law 9689
subst 9688 7571 845 9513 9690
subst 9680 9681 9650 9686 9691
* 777 25
+ 9337 7593
= 9693 9694
spec 9412 5 9413
spec 9695 127 9696
subst 9677 9678 9650 9692 9697
= 9319 7593
spec 9018 5 9019
refl 9326
law 9701
subst 9699 150 9383 9700 9702
subst 9674 9675 9650 9698 9703
refl 9327
law 9705
subst 9673 9326 9650 9704 9706
subst 9332 9651 9585 9672 9707
subst 9332 9585 9334 9649 9708
subst 9332 9334 9329 9583 9709
mp 9330 9331 9710
intro 9711
mp 9324 9325 9712
intro 9713
mp 9318 2161 9714
intro 9715
gen 9716
mp 8971 2161 9717
intro 9718
dne 9719
mp 9308 2161 9720
intro 9721
gen 9722
mp 8974 2161 9723
intro 9724
dne 9725
mp 9300 2161 9726
intro 9727
gen 9728
mp 1367 2161 9729
intro 9730
dne 9731
mp 9293 2161 9732
intro 9733
gen 9734
mp 1370 2161 9735
intro 9736
dne 9737
intro 9738
intro 9739
gen 9740
gen 9741
gen 9742
gen 9743
mp 1393 9286 9744
intro 9745
+ 127 161
= 1396 9747
imp 9748 89
all 9749
imp 9750 89
= 1396 161
imp 9752 89
all 9753
imp 9754 89
= 1363 4019
imp 9756 89
all 9757
imp 9758 89
imp 9759 5433
imp 2249 9760
= 2377 18
imp 9762 89
all 9763
imp 9764 89
imp 9765 5452
imp 2381 9766
all 9767
spec 1347 127 2161
spec 9768 17 9769
spec 9761 163 9770
= 163 163
spec 9753 5 2161
refl 163
law 9774
mp 9772 9773 9775
intro 9776
mp 9755 9771 9777
= 341 1349
spec 9749 1 2161
= 1 9747
refl 1349
law 9782
subst 9781 1349 1350 2161 9783
+ 0 1394
= 1 9785
= 9785 1
+ 0 1788
spec 3 1788 2161
= 9785 2
refl 1350
law 9791
subst 9790 341 1788 3899 9792
subst 9787 9788 1788 9789 9793
subst 9786 1350 1788 9794 9792
subst 3145 1788 1350 9795 3899
subst 3145 1350 1349 9784 9796
mp 9779 9780 9797
intro 9798
mp 9751 9778 9799
mp 1421 2161 9800
intro 9801
gen 9802
mp 1353 2161 9803
intro 9804
dne 9805
mp 345 2161 9806
intro 9807
gen 9808
mp 1356 2161 9809
intro 9810
dne 9811
intro 9812
gen 9813
gen 9814
mp 1360 9746 9815
intro 9816
+ 5 17
= 341 9818
imp 9819 89
all 9820
imp 9821 89
= 1396 18
imp 9823 89
all 9824
imp 9825 89
imp 9826 1877
imp 6479 9827
= 1363 18
imp 9829 89
all 9830
imp 9831 89
imp 9832 2249
imp 6488 9833
all 9834
spec 1342 17 2161
spec 9835 1 9836
spec 9828 5 9837
mp 1042 9838 2161
spec 2287 1 2288
subst 1877 8 13 9840 2161
mp 9822 9839 9841
intro 9842
intro 9843
gen 9844
gen 9845
gen 9846
mp 1348 9817 9847
intro 9848
+ 127 17
= 1396 9850
imp 9851 89
all 9852
imp 4362 89
+ 142 127
+ 9855 1
= 9856 142
imp 9857 89
all 9858
imp 9859 89
spec 102 142 2161
subst 2381 0 17 8559 9861
intro 9862
= 128 0
imp 9864 89
all 9865
imp 9866 89
spec 1249 17 2161
+ 127 142
+ 9869 1
+ 0 142
= 9870 9871
imp 9872 89
all 9873
imp 9874 89
+ 0 5
= 4020 9876
imp 9877 89
all 9878
imp 9879 89
= 143 0
imp 9881 89
all 9882
imp 9883 89
imp 9880 9884
+ 562 1
= 9886 18
imp 9887 89
all 9888
imp 9889 89
= 2906 17
imp 9891 89
all 9892
imp 9893 89
imp 9890 9894
all 9895
spec 181 17 2161
spec 9896 0 9897
spec 9885 127 9898
= 9856 9871
imp 9900 89
all 9901
imp 9902 89
= 9870 9855
imp 9904 89
all 9905
imp 9906 89
+ 142 282
+ 9908 1
+ 282 142
= 9909 9910
imp 9911 89
all 9912
imp 9913 89
+ 9910 1
= 9915 5
imp 9916 89
all 9917
imp 9918 89
= 9909 5
imp 9920 89
all 9921
imp 9922 89
imp 9919 9923
imp 9914 9924
+ 0 127
+ 282 599
+ 9927 1
= 9928 17
imp 9929 89
all 9930
imp 9931 89
= 9928 5
imp 9933 89
all 9934
imp 9935 89
imp 123 9936
imp 9932 9937
all 9938
+ 17 127
spec 140 9940 2161
spec 9939 9850 9941
spec 9925 9926 9942
= 9940 9850
= 9869 1
imp 9945 9923
spec 125 9940 2161
spec 9946 9850 9947
= 1 9855
spec 9018 17 9019
refl 9850
law 9951
subst 9949 9850 9940 9950 9952
mp 9944 9948 9953
mp 9907 9943 9954
= 143 9871
imp 9956 89
all 9957
imp 9958 89
= 9915 282
imp 9960 89
all 9961
imp 9962 89
= 2906 5
imp 9964 89
all 9965
imp 9966 89
imp 9967 9919
imp 9963 9968
+ 599 282
+ 9970 1
= 9971 17
imp 9972 89
all 9973
imp 9974 89
= 9971 5
imp 9976 89
all 9977
imp 9978 89
imp 123 9979
imp 9975 9980
all 9981
spec 140 9850 2161
spec 9982 127 9983
spec 9969 9926 9984
mp 9860 9985 2161
= 127 9926
imp 2102 9967
spec 125 127 2161
spec 9988 9926 9989
= 1 9871
spec 3 127 2161
refl 9926
law 9993
subst 9991 9926 127 9992 9994
mp 9987 9990 9995
mp 9959 9986 9996
mp 9903 9955 9997
mp 9875 9899 9998
mp 9867 9868 9999
mp 1275 9863 10000
intro 10001
= 7997 142
imp 10003 89
all 10004
imp 10005 89
= 9856 1361
imp 10007 89
all 10008
imp 10009 89
= 9915 6896
imp 10011 89
all 10012
imp 10013 89
+ 6896 1
= 10015 5
imp 10016 89
all 10017
imp 10018 89
imp 10019 9919
imp 10014 10020
spec 9982 1396 9983
spec 10021 127 10022
= 9850 1396
= 9855 1
imp 10025 9919
spec 125 9850 2161
spec 10026 1396 10027
= 1 1361
refl 1396
law 10030
subst 10029 1396 9850 2161 10031
mp 10024 10028 10032
mp 10010 10023 10033
= 7785 142
imp 10035 89
all 10036
imp 10037 89
= 7997 6889
imp 10039 89
all 10040
imp 10041 89
= 10015 3077
imp 10043 89
all 10044
imp 10045 89
+ 3077 1
= 10047 5
imp 10048 89
all 10049
imp 10050 89
imp 10051 10019
imp 10046 10052
+ 3257 1
= 10054 17
imp 10055 89
all 10056
imp 10057 89
= 10054 5
imp 10059 89
all 10060
imp 10061 89
imp 123 10062
imp 10058 10063
all 10064
spec 140 1396 2161
spec 10065 1394 10066
spec 10053 127 10067
= 2906 282
imp 10069 89
all 10070
imp 10071 89
= 3979 599
imp 10073 89
all 10074
imp 10075 89
= 10015 4669
imp 10077 89
all 10078
imp 10079 89
imp 123 10080
imp 10076 10081
= 6135 606
imp 10083 89
all 10084
imp 10085 89
+ 4670 1
= 10087 7571
imp 10088 89
all 10089
imp 10090 89
imp 123 10091
imp 10086 10092
all 10093
= 6144 127
imp 10095 89
all 10096
imp 10097 89
+ 9337 1
= 10099 163
imp 10100 89
all 10101
imp 10102 89
imp 123 10103
imp 10098 10104
all 10105
all 10106
spec 172 142 2161
spec 10107 142 10108
spec 10094 1 10109
spec 10082 5 10110
spec 107 142 2161
mp 10072 10111 10112
imp 375 367
spec 221 5 2161
spec 10114 1 10115
mp 215 10116 2161
mp 219 10113 10117
mp 10042 10068 10118
= 1394 127
= 6889 1
imp 10121 10051
spec 125 1394 2161
spec 10122 127 10123
mp 10120 10124 2161
mp 10038 10119 10125
mp 10006 10034 10126
mp 9860 10002 10127
mp 9854 2161 10128
intro 10129
= 2377 142
imp 10131 89
all 10132
imp 10133 89
spec 10132 1 2161
= 7552 9855
+ 1 4669
= 10137 8351
= 4669 142
imp 10138 10139
+ 1 4670
= 10141 13
= 4670 5
imp 10142 10143
all 10144
spec 46 1363 2161
spec 10145 127 10146
spec 10140 142 10147
= 8677 1
+ 6889 1363
+ 3077 4669
= 10151 1
* 282 25
* 599 150
= 10154 1
= 10154 2377
refl 10153
law 10157
subst 10156 25 5 2161 10158
subst 10155 1361 9855 2161 10159
= 1 10154
* 599 128
+ 3077 2377
= 10162 10163
* 606 8
+ 7571 5476
= 10165 10166
all 10167
spec 74 282 2161
spec 10168 17 10169
spec 10164 1 10170
subst 10161 10153 10150 10171 10158
subst 10152 10153 9855 10160 10172
= 8677 10137
= 1 3077
refl 6889
law 10176
subst 10175 6889 142 2161 10177
refl 7552
law 10179
subst 10174 142 6889 10178 10180
subst 10149 10150 9855 10173 10181
mp 10136 10148 10182
mp 4360 10135 10183
intro 10184
mp 10134 2161 10185
intro 10186
gen 10187
mp 122 2161 10188
intro 10189
dne 10190
mp 9854 2161 10191
intro 10192
mp 215 10130 10193
intro 10194
dne 10195
mp 9854 2161 10196
intro 10197
gen 10198
mp 9853 2161 10199
intro 10200
dne 10201
mp 6479 2161 10202
intro 10203
gen 10204
mp 344 2161 10205
intro 10206
dne 10207
intro 10208
intro 10209
gen 10210
gen 10211
gen 10212
mp 1343 9849 10213
intro 10214
mp 1318 2161 2161
intro 10216
intro 10217
mp 1320 2161 10218
intro 10219
dne 10220
mp 371 2161 2161
intro 10222
intro 10223
mp 1317 10221 10224
intro 10225
dne 10226
mp 371 2161 10227
mp 1320 2161 5315
intro 10229
dne 10230
mp 503 2161 10231
imp 584 503
imp 455 10233
all 10234
imp 10235 89
imp 6572 10236
imp 10237 89
imp 10238 89
imp 4469 10239
mp 10238 2161 2161
intro 10241
intro 10242
mp 10240 2161 10243
intro 10244
dne 10245
mp 10235 2161 2161
intro 10247
intro 10248
mp 10237 10246 10249
intro 10250
dne 10251
spec 10234 1 10252
mp 584 10253 2161
mp 503 10254 2161
intro 10255
intro 10256
gen 10257
mp 1324 10232 10258
intro 10259
mp 1327 10228 10260
intro 10261
intro 10262
gen 10263
gen 10264
gen 10265
mp 1334 10215 10266
intro 10267
imp 1289 89
all 10269
imp 10270 89
imp 7777 89
all 10272
imp 10273 89
spec 10272 1 2161
imp 1463 7777
imp 1504 7808
all 10277
imp 7901 7834
all 10279
all 10280
spec 1293 127 2161
spec 10281 17 10282
spec 10278 5 10283
spec 10276 1 10284
mp 1265 10285 2161
mp 1289 10275 10286
intro 10287
mp 10274 2161 10288
intro 10289
gen 10290
mp 1267 2161 10291
intro 10292
dne 10293
mp 10271 2161 10294
intro 10295
gen 10296
mp 1270 8463 10297
intro 10298
dne 10299
mp 1310 2161 10300
intro 10301
= 5 5
imp 206 10303
+ 59 17
= 10305 17
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 201 10310
imp 10311 89
imp 332 10312
imp 10313 89
imp 10304 10314
imp 10315 89
spec 1308 5 2161
intro 2596
mp 10304 2161 10318
mp 10313 10319 8528
intro 10320
mp 10316 10317 10321
intro 10322
mp 1310 2161 10323
intro 10324
mp 207 10302 10325
intro 10326
dne 10327
gen 10328
gen 10329
mp 1312 10268 10330
intro 10331
mp 1277 2161 8563
mp 510 2161 8556
spec 1280 5 2161
mp 1264 2161 7916
intro 10336
dne 10337
mp 1262 10335 10338
intro 10339
mp 1282 10334 10340
intro 10341
intro 10342
mp 1286 10333 10343
intro 10344
intro 10345
gen 10346
gen 10347
gen 10348
gen 10349
mp 1294 10332 10350
intro 10351
spec 425 1 2161
mp 332 10353 2161
imp 7685 89
all 10355
imp 10356 89
imp 7698 89
all 10358
imp 10359 89
subst 1203 5 208 2161 2596
= 7 183
imp 10362 89
all 10363
imp 10364 89
+ 8259 5
= 10366 142
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 10365 10371
imp 10372 89
imp 10373 89
all 10374
spec 403 1 2161
spec 402 17 10376
+ 2255 1
= 10378 282
imp 10379 89
imp 7316 10380
imp 10381 89
imp 10382 89
all 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
= 7 650
imp 10389 89
all 10390
imp 10391 89
+ 655 1
= 10393 599
imp 10394 89
imp 10392 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
spec 10401 1 2161
imp 673 10368
imp 10405 89
spec 10383 5 2161
mp 673 2161 2161
mp 10367 10408 2161
intro 10409
mp 10406 10407 10410
intro 10411
mp 10385 10404 10412
intro 10413
mp 10403 2161 10414
intro 10415
gen 10416
mp 10369 2161 10417
intro 10418
dne 10419
intro 10420
mp 10370 2161 2161
intro 10422
intro 10423
mp 10372 2161 10424
intro 10425
dne 10426
mp 10370 10421 10427
intro 10428
mp 10365 2161 2161
intro 10430
intro 10431
mp 10372 2161 10432
intro 10433
dne 10434
mp 10365 10429 10435
intro 10436
mp 10373 10437 2161
mp 10388 2161 10438
intro 10439
gen 10440
mp 10375 10377 10441
intro 10442
dne 10443
subst 10360 208 5 10361 10444
mp 10357 2161 10445
intro 10446
gen 10447
mp 211 10354 10448
intro 10449
dne 10450
intro 10451
gen 10452
gen 10453
mp 1274 10352 10454
intro 10455
mp 102 2161 7005
spec 92 1 2161
mp 92 2161 10458
intro 2161
intro 10460
gen 10461
mp 1253 10459 10462
intro 10463
mp 1256 10457 10464
intro 10465
gen 10466
mp 1260 10456 10467
intro 10468
spec 229 1 2161
spec 228 0 10470
mp 1248 10471 2161
mp 112 10472 8457
intro 10473
gen 10474
mp 1250 10469 10475
intro 10476
mp 1003 2161 2161
intro 10478
intro 10479
mp 1005 2161 10480
intro 10481
dne 10482
spec 1002 5 10483
mp 927 10484 2161
= 51 5
= 51 1
imp 10487 89
imp 998 10488
spec 204 51 2161
spec 10489 5 10490
mp 1127 2161 2161
intro 10492
intro 10493
mp 1208 2161 10494
intro 10495
dne 10496
mp 1127 10491 10497
subst 1203 5 51 2161 2596
mp 10486 10498 10499
intro 10500
mp 1118 10485 10501
intro 10502
mp 1237 2161 10503
mp 1238 10504 6731
intro 10505
intro 10506
intro 10507
gen 10508
gen 10509
mp 1245 10477 10510
intro 10511
imp 466 1235
all 10513
all 10514
= 7 6
imp 10516 89
all 10517
imp 10518 89
imp 10365 1235
spec 10514 208 2161
spec 10520 1 10521
spec 107 208 2161
mp 10519 10522 10523
gen 10524
intro 10525
all 10520
imp 10514 10527
all 10528
= 7 0
imp 10530 89
all 10531
imp 10532 89
imp 10533 1235
all 10534
ind 10514
spec 196 1 2161
imp 112 201
imp 266 10538
spec 7327 0 7328
spec 10539 1 10540
mp 10533 10541 2161
mp 112 10542 8457
mp 195 10537 10543
intro 10544
dne 10545
intro 10546
gen 10547
mp 10535 10536 10548
spec 1037 1 2161
imp 10488 998
imp 332 10551
spec 225 51 2161
spec 10552 1 10553
mp 332 10554 8462
refl 51
law 10556
subst 946 51 1 2161 10557
mp 946 2161 10558
intro 10559
mp 10488 10555 10560
mp 998 10550 10561
mp 1007 10562 2161
imp 4348 89
imp 510 1235
spec 10565 1 2161
mp 466 10566 2161
spec 10489 1 10490
mp 998 10568 2161
subst 1000 1 51 2161 3672
mp 10487 10569 10570
intro 10571
mp 999 10567 10572
imp 584 89
imp 1006 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
spec 10577 1 2161
imp 1042 927
imp 6572 10581
spec 1045 5 4472
spec 10582 17 10583
mp 371 10584 2161
mp 6572 10585 2161
mp 503 5321 10586
intro 10587
mp 4346 10580 10588
intro 10589
intro 10590
mp 1230 2161 10224
intro 10592
dne 10593
mp 371 10591 10594
intro 10595
mp 1230 2161 5323
intro 10597
dne 10598
mp 1006 10596 10599
intro 10600
mp 1231 10601 2161
mp 10579 2161 10602
intro 10603
gen 10604
mp 1233 10573 10605
intro 10606
dne 10607
intro 10608
mp 466 2161 2161
intro 10610
intro 10611
mp 1028 2161 10612
intro 10613
dne 10614
mp 466 10609 10615
intro 10616
mp 998 2161 2161
intro 10618
intro 10619
mp 1028 2161 10620
intro 10621
dne 10622
mp 998 10617 10623
intro 10624
mp 1029 2161 2161
intro 10626
intro 10627
mp 1031 2161 10628
intro 10629
dne 10630
mp 1029 10625 10631
intro 10632
mp 1031 2161 10224
intro 10634
dne 10635
mp 371 10633 10636
intro 10637
mp 1032 10638 2161
mp 10564 2161 10639
intro 10640
gen 10641
mp 1034 10563 10642
intro 10643
dne 10644
mp 1234 2161 10645
intro 10646
imp 92 89
imp 1006 10648
imp 10649 89
spec 1232 1 2161
mp 92 5321 10458
intro 10652
mp 10650 10651 10653
intro 10654
mp 1234 2161 10655
intro 10656
mp 1007 10647 10657
intro 10658
dne 10659
mp 1234 2161 10660
intro 10661
* 246 1
= 10663 5
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 1229 10668
imp 10669 89
spec 1232 246 2161
mp 1229 2161 2161
spec 102 246 2161
subst 10667 0 1 8524 10673
mp 10667 10672 10674
intro 10675
mp 10670 10671 10676
intro 10677
mp 1234 2161 10678
intro 10679
mp 207 10662 10680
intro 10681
dne 10682
intro 10683
intro 10684
imp 1458 1235
spec 10686 1 2161
imp 136 201
imp 827 10688
spec 7327 5 7328
spec 10689 17 10690
mp 466 10691 2161
= 752 6
imp 10693 89
all 10694
imp 10695 89
imp 10696 136
spec 355 5 2161
spec 10697 17 10698
mp 673 10699 2161
mp 462 10692 10700
mp 510 10687 10701
intro 10702
gen 10703
mp 10514 10685 10704
intro 10705
gen 10706
intro 10707
gen 10708
mp 10529 10549 10709
mp 10515 10526 10710
mp 1236 10512 10711
intro 10712
= 8 51
imp 10714 89
all 10715
imp 10716 89
imp 1222 89
imp 10717 10718
imp 998 10719
all 10720
s 246
+ 10722 1
* 246 246
= 10723 10724
imp 10725 89
all 10726
imp 10727 89
= 10723 1068
imp 10729 89
all 10730
imp 10731 89
imp 219 10718
imp 998 10733
all 10734
imp 10735 1229
imp 10732 10736
imp 1218 10737
spec 1213 246 2161
spec 10738 51 10739
+ 246 0
= 10741 246
spec 1216 0 2161
= 10741 1
+ 51 51
= 1 10745
= 10745 1
+ 51 0
s 10748
= 10749 208
add0 51
law 10751
refl 10749
law 10753
subst 10750 10748 51 10752 10754
addS 51 0
law 10756
subst 10747 10749 246 10755 10757
refl 10745
law 10759
subst 10746 10745 246 10758 10760
refl 246
law 10762
subst 1223 246 10745 10761 10763
+ 10745 0
add0 10745
law 10766
+ 1 0
= 10741 10768
refl 10741
law 10770
subst 10769 246 10745 10761 10771
subst 10744 10765 10745 10767 10772
subst 10744 10745 246 10764 10773
mp 10742 10743 10774
intro 10775
mp 1218 10740 10776
+ 10722 51
= 10778 10724
spec 10726 51 2161
= 10778 1
+ 51 10745
+ 51 10782
= 1 10724
= 10724 1
* 10745 10745
= 10786 1
+ 10745 10745
+ 10745 1
+ 51 319
= 10789 10790
+ 2284 1
+ 51 8
= 10792 10793
all 10794
spec 23 51 2161
spec 10795 51 10796
spec 10791 10745 10797
* 51 10745
+ 10799 10799
= 10800 1
+ 10745 10799
= 10802 10789
= 10799 1
+ 1054 1054
= 10805 1
+ 51 1054
= 10807 319
spec 56 51 2161
refl 10807
law 10810
subst 10808 1054 51 10809 10811
+ 1 1054
= 10805 10813
refl 10805
law 10815
subst 10814 1054 51 10809 10816
subst 10806 10807 10745 10812 10817
* 51 319
+ 1054 55
= 10819 10820
* 51 8
+ 248 55
= 10822 10823
all 10824
spec 74 51 2161
spec 10825 51 10826
spec 10821 51 10827
subst 10804 10805 10745 10818 10828
refl 10802
law 10830
subst 10803 10799 10745 10829 10831
+ 1 10799
= 10800 10833
refl 10800
law 10835
subst 10834 10799 10745 10829 10836
subst 10801 10802 10788 10832 10837
* 10745 1
+ 55 55
= 10839 10840
* 2284 1
+ 55 59
= 10842 10843
all 10844
spec 80 51 2161
spec 10845 51 10846
spec 10841 10745 10847
subst 10787 10800 10788 10838 10848
subst 10787 10788 10783 10798 10849
* 10745 246
= 10851 10839
refl 10851
law 10853
subst 10852 246 10745 10761 10854
* 1 246
= 10724 10856
refl 10724
law 10858
subst 10857 246 10745 10761 10859
subst 10785 10851 10786 10855 10860
subst 10785 10786 10783 10850 10861
subst 10784 10724 10783 10862 10859
+ 10782 51
= 10864 1
+ 10745 51
+ 51 10866
= 10867 319
spec 10791 51 10797
refl 10867
law 10870
subst 10868 10866 10782 10869 10871
+ 10782 1
+ 51 10789
= 10873 10874
spec 10795 10745 10796
spec 10875 51 10876
subst 10865 10867 10783 10872 10877
+ 1 51
= 10778 10879
= 10722 1
s 10745
= 1 10866
= 10866 1
s 10765
= 10885 208
refl 10885
law 10887
subst 10886 10765 10745 10767 10888
addS 10745 0
law 10890
subst 10884 10885 10882 10889 10891
refl 10866
law 10893
subst 10883 10866 10882 10892 10894
= 10722 208
refl 10722
law 10897
subst 10896 246 10745 10761 10898
subst 10881 10882 10866 10895 10899
subst 10881 10866 10782 10869 10900
refl 10778
law 10902
subst 10880 10722 10782 10901 10903
subst 10781 10864 10783 10878 10904
subst 10781 10783 10724 10863 10905
mp 10779 10780 10906
intro 10907
mp 10728 10777 10908
imp 123 998
imp 1127 10910
all 10911
spec 140 246 2161
spec 10912 1 10913
spec 10911 51 10914
mp 998 10915 2161
mp 10717 10916 2161
mp 5404 5405 10917
intro 10918
intro 10919
intro 10920
gen 10921
mp 10721 10909 10922
mp 1229 10713 10923
intro 10924
= 1074 142
imp 10926 89
all 10927
imp 10928 89
= 649 1068
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10929 10934
imp 10935 89
imp 10936 123
all 10937
imp 10938 1199
imp 998 10939
all 10940
imp 10941 89
imp 1127 10942
imp 10943 89
imp 1209 10944
imp 10944 1209
imp 10946 89
imp 10945 10947
spec 1197 5 2161
mp 10946 2161 2161
intro 10950
intro 10951
mp 10948 10949 10952
intro 10953
dne 10954
imp 367 10574
imp 998 10956
spec 10957 1 2161
mp 998 10958 2161
imp 6152 89
imp 10960 367
spec 1064 5 2161
spec 10961 1 10962
imp 10936 89
all 10964
spec 1115 17 2161
= 649 142
imp 10967 89
all 10968
imp 10969 89
spec 196 127 2161
* 386 386
+ 10972 1
= 10973 142
imp 10974 89
all 10975
imp 10976 89
= 649 10972
imp 10978 89
all 10979
imp 10980 89
* 648 648
= 2767 10982
imp 10983 89
all 10984
imp 10985 89
+ 10982 1
= 10987 5
imp 10988 89
all 10989
imp 10990 89
imp 10991 8419
imp 10986 10992
= 3332 17
imp 10994 89
all 10995
imp 10996 89
= 3332 5
imp 10998 89
all 10999
imp 11000 89
imp 123 11001
imp 10997 11002
all 11003
* 183 183
spec 140 386 2161
spec 11004 11005 11006
spec 10993 127 11007
mp 10981 11008 2161
= 10973 427
imp 11010 89
all 11011
imp 11012 89
= 10987 1163
imp 11014 89
all 11015
imp 11016 89
= 1164 5
imp 11018 89
all 11019
imp 11020 89
imp 11021 10991
imp 11017 11022
* 650 650
+ 11024 1
= 11025 17
imp 11026 89
all 11027
imp 11028 89
= 11025 5
imp 11030 89
all 11031
imp 11032 89
imp 123 11033
imp 11029 11034
all 11035
* 1 1
spec 140 11005 2161
spec 11036 11037 11038
spec 11023 127 11039
= 10987 69
imp 11041 89
all 11042
imp 11043 89
imp 6162 11044
imp 6158 11045
= 2767 127
imp 11047 89
all 11048
imp 11049 89
+ 5954 1
= 11051 163
imp 11052 89
all 11053
imp 11054 89
imp 123 11055
imp 11050 11056
all 11057
= 3332 127
imp 11059 89
all 11060
imp 11061 89
* 876 17
+ 11063 1
= 11064 163
imp 11065 89
all 11066
imp 11067 89
imp 123 11068
imp 11062 11069
all 11070
all 11071
spec 172 183 2161
spec 11072 1 11073
spec 11058 183 11074
spec 11046 1 11075
imp 136 6162
imp 1136 11077
= 2767 17
imp 11079 89
all 11080
imp 11081 89
imp 123 8419
imp 11082 11083
all 11084
spec 140 183 2161
spec 11085 5 11086
spec 11078 1 11087
mp 2339 11088 2161
= 1074 282
imp 11090 89
all 11091
imp 11092 89
= 2767 1068
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11093 11098
imp 11099 89
imp 11100 136
spec 11101 1 2161
mp 10936 11102 2161
mp 123 11089 11103
mp 6152 11076 11104
mp 6152 11105 11104
mp 11013 11040 11106
mp 10929 2161 2161
intro 11108
intro 11109
mp 10935 2161 11110
intro 11111
dne 11112
mp 10929 11107 11113
mp 10977 11009 11114
mp 10970 10971 11115
mp 89 2161 11116
intro 11117
gen 11118
mp 10965 10966 11119
intro 11120
dne 11121
intro 11122
mp 1062 10963 11123
mp 219 10959 11124
mp 503 11125 2161
intro 11126
intro 11127
intro 11128
gen 11129
mp 10941 10492 11130
intro 11131
mp 10944 10955 11132
intro 11133
intro 11134
intro 11135
gen 11136
gen 11137
mp 1214 10925 11138
intro 11139
mp 1005 2161 10620
intro 11141
dne 11142
mp 998 2161 11143
imp 1179 89
all 11145
spec 1115 5 2161
imp 6152 1007
imp 1696 11148
imp 1042 11149
spec 1131 5 2161
spec 11150 17 11151
mp 6572 11152 2161
mp 1127 11153 2161
imp 201 6152
imp 8243 11155
spec 6165 208 6166
spec 11156 17 11157
imp 136 10696
spec 190 5 2161
spec 11159 1 11160
imp 10936 136
spec 11162 1 2161
mp 1179 11163 2161
mp 123 11161 11164
mp 188 11158 11165
imp 10936 1458
spec 1161 17 2161
mp 1696 11168 5411
spec 11167 1 11169
mp 1179 11170 2161
mp 510 11166 11171
mp 827 11154 11172
mp 1702 11173 2161
mp 89 2161 11174
intro 11175
gen 11176
mp 11146 11147 11177
intro 11178
dne 11179
intro 11180
intro 11181
intro 11182
gen 11183
mp 1189 11144 11184
intro 11185
intro 11186
mp 1193 2161 11187
mp 998 10550 2161
mp 1007 11189 2161
imp 11100 123
all 11191
imp 11192 10574
imp 998 11193
spec 11194 1 2161
spec 1025 1 2161
spec 1024 17 11196
= 64 17
spec 501 5 2161
= 6557 1
subst 11200 59 17 2161 6475
mp 11198 11199 11201
intro 11202
mp 503 11197 11203
spec 4611 17 4616
mp 4609 11205 4618
mp 1696 11206 2161
mp 580 8542 11207
mp 7337 11208 8559
intro 11209
mp 1594 11204 11210
mp 206 11211 8459
intro 11212
mp 4598 8458 11213
mp 332 10554 11214
imp 6152 1507
spec 204 5 2161
spec 11216 17 11217
mp 827 11218 2161
subst 3652 51 1 10570 3674
subst 3651 59 5 11220 3677
subst 1506 59 17 2161 11221
mp 1544 11219 11222
intro 11223
mp 946 11224 10558
intro 11225
mp 10488 11215 11226
mp 998 11195 11227
= 1164 142
imp 11229 89
all 11230
imp 11231 89
* 127 127
+ 11233 1
= 11234 282
imp 11235 89
all 11236
imp 11237 89
imp 11238 11101
= 1164 599
imp 11240 89
all 11241
imp 11242 89
= 1074 599
imp 11244 89
all 11245
imp 11246 89
= 3332 1068
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11247 11252
imp 11253 89
imp 11254 123
imp 11243 11255
all 11256
spec 1183 127 2161
spec 11257 5 11258
spec 11239 1 11259
all 1461
imp 11261 89
= 1164 436
imp 11263 89
all 11264
imp 11265 89
= 11234 1490
imp 11267 89
all 11268
imp 11269 89
= 7880 5
imp 11271 89
all 11272
imp 11273 89
= 11234 5
imp 11275 89
all 11276
imp 11277 89
imp 11274 11278
imp 11270 11279
* 142 142
+ 11281 1
= 11282 17
imp 11283 89
all 11284
imp 11285 89
= 11282 5
imp 11287 89
all 11288
imp 11289 89
imp 123 11290
imp 11286 11291
all 11292
spec 140 427 2161
spec 11293 69 11294
spec 11280 127 11295
= 128 142
imp 11297 89
all 11298
imp 11299 89
= 11234 1394
imp 11301 89
all 11302
imp 11303 89
imp 136 11304
imp 11300 11305
= 143 282
imp 11307 89
all 11308
imp 11309 89
= 162 1361
imp 11311 89
all 11312
imp 11313 89
imp 123 11314
imp 11310 11315
all 11316
= 7785 163
imp 11318 89
all 11319
imp 11320 89
imp 123 11321
imp 2910 11322
all 11323
all 11324
spec 172 5 2161
spec 11325 17 11326
spec 11317 5 11327
spec 11306 5 11328
imp 132 89
imp 722 89
imp 11331 451
spec 221 17 2161
spec 11332 5 11333
mp 11330 11334 2161
mp 462 11329 11335
mp 7206 11336 7232
mp 11266 11296 11337
= 69 127
imp 7932 11274
spec 125 69 2161
spec 11340 127 11341
mp 11339 11342 2161
mp 11262 11338 11343
mp 11232 11260 11344
mp 10936 11345 2161
intro 11346
gen 11347
mp 10938 11228 11348
mp 503 11349 11203
mp 89 2161 11350
intro 11351
all 11162
spec 11194 5 2161
mp 1127 11354 2161
= 11234 142
imp 11356 89
all 11357
imp 11358 89
= 11282 282
imp 11360 89
all 11361
imp 11362 89
imp 11100 722
imp 11363 11364
spec 11257 17 11258
spec 11365 1 11366
= 11234 436
imp 11368 89
all 11369
imp 11370 89
= 11282 1490
imp 11372 89
all 11373
imp 11374 89
imp 11274 11290
imp 11375 11376
* 282 282
+ 11378 1
= 11379 17
imp 11380 89
all 11381
imp 11382 89
= 11379 5
imp 11384 89
all 11385
imp 11386 89
imp 123 11387
imp 11383 11388
all 11389
spec 140 1163 2161
spec 11390 69 11391
spec 11377 127 11392
= 143 142
imp 11394 89
all 11395
imp 11396 89
= 11282 1394
imp 11398 89
all 11399
imp 11400 89
imp 722 11401
imp 11397 11402
= 7785 1361
imp 11404 89
all 11405
imp 11406 89
imp 123 11407
imp 10072 11408
all 11409
= 3979 127
imp 11411 89
all 11412
imp 11413 89
= 10015 163
imp 11415 89
all 11416
imp 11417 89
imp 123 11418
imp 11414 11419
all 11420
all 11421
spec 172 17 2161
spec 11422 17 11423
spec 11410 17 11424
spec 11403 5 11425
spec 107 17 2161
mp 7210 11426 11427
mp 132 11428 2161
mp 11371 11393 11429
mp 11262 11430 11343
mp 11359 11367 11431
mp 10936 11432 2161
intro 11433
gen 11434
mp 11353 11355 11435
mp 6572 11436 2161
mp 89 2161 11437
intro 11438
mp 215 11352 11439
intro 11440
dne 11441
mp 89 2161 11442
intro 11443
gen 11444
mp 370 2161 11445
intro 11446
dne 11447
intro 11448
mp 466 11449 10615
intro 11450
mp 998 11451 10623
intro 11452
mp 1029 11453 10631
intro 11454
mp 371 11455 10636
intro 11456
mp 1032 11457 2161
mp 89 2161 11458
intro 11459
gen 11460
mp 1034 11190 11461
intro 11462
dne 11463
intro 11464
dne 11465
intro 11466
mp 1189 2161 2161
intro 11468
intro 11469
mp 1191 2161 11470
intro 11471
dne 11472
mp 1189 11467 11473
intro 11474
mp 1191 2161 10620
intro 11476
dne 11477
mp 998 11475 11478
intro 11479
mp 1192 11480 2161
intro 11481
mp 1194 11188 11482
intro 11483
gen 11484
mp 1198 11140 11485
intro 11486
spec 1064 1 2161
spec 1063 5 11488
= 752 127
imp 11490 89
all 11491
imp 11492 89
spec 196 17 2161
+ 1068 1
= 11495 127
imp 11496 89
all 11497
imp 11498 89
= 649 11005
imp 11500 89
all 11501
imp 11502 89
+ 11005 1
= 11504 5
imp 11505 89
all 11506
imp 11507 89
imp 11508 6162
imp 11503 11509
* 208 208
spec 11085 11511 11086
spec 11510 17 11512
mp 1176 2161 2161
intro 11514
intro 11515
mp 1178 2161 11516
intro 11517
dne 11518
mp 1176 11513 11519
= 11495 1163
imp 11521 89
all 11522
imp 11523 89
= 11504 11233
imp 11525 89
all 11526
imp 11527 89
imp 11278 11508
imp 11528 11529
= 10973 17
imp 11531 89
all 11532
imp 11533 89
= 10973 5
imp 11535 89
all 11536
imp 11537 89
imp 123 11538
imp 11534 11539
all 11540
spec 140 11511 2161
spec 11541 427 11542
spec 11530 17 11543
= 11504 163
imp 11545 89
all 11546
imp 11547 89
imp 201 11548
imp 827 11549
= 752 142
imp 11551 89
all 11552
imp 11553 89
* 386 17
+ 11555 1
= 11556 1394
imp 11557 89
all 11558
imp 11559 89
imp 123 11560
imp 11554 11561
all 11562
* 648 17
+ 11564 1
= 11565 163
imp 11566 89
all 11567
imp 11568 89
imp 123 11569
imp 1136 11570
all 11571
all 11572
spec 172 208 2161
spec 11573 5 11574
spec 11563 208 11575
spec 11550 5 11576
mp 466 11577 2161
mp 466 11578 2161
mp 11524 11544 11579
mp 1168 11580 2161
mp 11499 11520 11581
mp 11493 11494 11582
intro 11583
mp 1027 11489 11584
intro 11585
intro 11586
gen 11587
gen 11588
gen 11589
mp 1184 11487 11590
intro 11591
imp 1179 510
imp 1696 11593
spec 1158 5 2161
spec 11594 1 11595
mp 1127 11596 2161
mp 1093 11597 2161
intro 11598
gen 11599
intro 11600
gen 11601
mp 1162 11592 11602
intro 11603
spec 2350 1 2351
= 184 17
imp 11606 89
all 11607
imp 11608 89
spec 196 5 2161
= 1164 17
imp 11611 89
all 11612
imp 11613 89
= 184 1163
imp 11615 89
all 11616
imp 11617 89
= 752 11233
imp 11619 89
all 11620
imp 11621 89
imp 11278 6152
imp 11622 11623
spec 6165 427 6166
spec 11624 5 11625
spec 1154 5 2161
mp 1127 11627 2161
mp 11618 11626 11628
= 1164 427
imp 11630 89
all 11631
imp 11632 89
= 11234 1163
imp 11634 89
all 11635
imp 11636 89
imp 11021 11278
imp 11637 11638
spec 11293 11037 11294
spec 11639 5 11640
= 11234 69
imp 11642 89
all 11643
imp 11644 89
imp 136 11645
imp 132 11646
spec 11325 1 11326
spec 170 5 11648
spec 11647 1 11649
mp 123 11650 2161
mp 123 11651 2161
mp 11633 11641 11652
mp 1086 2161 2161
intro 11654
intro 11655
mp 1092 2161 11656
intro 11657
dne 11658
mp 1086 11653 11659
mp 11614 11629 11660
mp 11609 11610 11661
intro 11662
mp 215 11605 11663
intro 11664
intro 11665
gen 11666
gen 11667
mp 1159 11604 11668
intro 11669
+ 249 1
= 11671 427
imp 11672 89
all 11673
imp 11674 89
= 7 249
imp 11676 89
all 11677
imp 11678 89
= 184 6041
imp 11680 89
all 11681
imp 11682 89
+ 6041 1
= 11684 5
imp 11685 89
all 11686
imp 11687 89
imp 11688 201
imp 11683 11689
s 55
spec 7327 11691 7328
spec 11690 11037 11692
= 208 11691
= 6 1
imp 11695 201
spec 125 208 2161
spec 11696 11691 11697
= 1 249
= 249 1
spec 15 1 2161
spec 14 51 11701
= 1 2282
= 2282 1
s 10768
= 2295 208
add0 1
law 11707
refl 11705
law 11709
subst 11706 10768 1 11708 11710
addS 1 0
law 11712
subst 11704 11705 208 11711 11713
refl 10879
law 11715
subst 11703 10879 208 11714 11716
= 249 208
spec 56 1 2161
refl 11691
law 11720
subst 11718 55 1 11719 11721
subst 11700 208 10879 11717 11722
subst 11700 10879 319 11702 11723
subst 11699 11691 319 11724 11721
subst 11695 10879 319 11702 11717
subst 11695 319 11691 11725 11726
mp 11694 11698 11727
mp 11679 11693 11728
= 11684 1163
imp 11730 89
all 11731
imp 11732 89
imp 11021 11688
imp 11733 11734
* 51 127
s 11736
+ 11737 1
= 11738 17
imp 11739 89
all 11740
imp 11741 89
= 11738 5
imp 11743 89
all 11744
imp 11745 89
imp 123 11746
imp 11742 11747
all 11748
spec 140 11691 2161
spec 11749 11037 11750
spec 11735 11037 11751
= 11684 69
imp 11753 89
all 11754
imp 11755 89
imp 123 11756
imp 328 11757
imp 1127 11758
= 11684 163
imp 11760 89
all 11761
imp 11762 89
imp 123 11763
imp 328 11764
imp 1696 11765
all 11766
all 11767
spec 1148 51 2161
spec 11768 1 11769
spec 11767 1 11770
spec 11759 1 11771
mp 998 11772 2161
spec 4611 1 4616
mp 4609 11774 4618
mp 998 11775 2161
mp 332 11773 11776
spec 107 1 2161
mp 107 11777 11778
mp 11675 11752 11779
= 11037 11037
= 427 1
imp 11782 11021
spec 125 11037 2161
spec 11783 11037 11784
refl 11037
law 11786
mp 11781 11785 11787
mp 1078 11780 11788
mp 11675 11729 11789
intro 11790
gen 11791
mp 1155 11670 11792
intro 11793
= 1138 11564
imp 11795 89
all 11796
imp 11797 89
* 650 127
= 1972 11799
imp 11800 89
all 11801
imp 11802 89
+ 11799 1
= 11804 5
imp 11805 89
all 11806
imp 11807 89
= 1972 5
imp 11809 89
all 11810
imp 11811 89
imp 11808 11812
imp 11803 11813
= 3808 17
imp 11815 89
all 11816
imp 11817 89
= 3808 5
imp 11819 89
all 11820
imp 11821 89
imp 123 11822
imp 11818 11823
all 11824
s 163
spec 140 11826 2161
spec 11825 2255 11827
spec 11814 70 11828
+ 161 51
+ 11830 1
= 11831 11564
imp 11832 89
all 11833
imp 11834 89
= 1138 11830
imp 11836 89
all 11837
imp 11838 89
+ 1970 51
= 1972 11840
imp 11841 89
all 11842
imp 11843 89
+ 11840 1
= 11845 5
imp 11846 89
all 11847
imp 11848 89
imp 11849 11812
imp 11844 11850
+ 163 51
spec 11825 11852 11827
spec 11851 2255 11853
= 11826 11852
= 1137 1
imp 11856 11812
spec 125 11826 2161
spec 11857 11852 11858
+ 51 1866
= 1 11830
= 11830 1
+ 1866 51
+ 1626 1
+ 1 1626
= 11864 11865
spec 15 1866 2161
spec 11866 51 11867
= 11830 10879
refl 11852
law 11870
subst 11869 163 1866 4969 11871
subst 11862 11863 11860 11868 11872
subst 11861 11852 11860 11873 11871
s 1866
+ 1626 51
= 1 11876
= 11876 1
+ 1866 0
s 11879
+ 1626 0
s 11881
= 11882 208
add0 1866
law 11884
refl 11880
law 11886
subst 11883 11879 1866 11885 11887
addS 1866 0
law 11889
subst 11878 11880 11875 11888 11890
refl 11863
law 11892
subst 11877 11863 11875 11891 11893
= 1137 208
refl 11826
law 11896
subst 11895 163 1866 4969 11897
subst 11856 11875 11863 11894 11898
subst 11856 11863 11860 11868 11899
subst 11856 11860 11852 11874 11900
mp 11855 11859 11901
mp 11839 11854 11902
+ 161 17
+ 11904 1
= 11905 11564
imp 11906 89
all 11907
imp 11908 89
= 11831 11904
imp 11910 89
all 11911
imp 11912 89
+ 1970 127
= 11845 11914
imp 11915 89
all 11916
imp 11917 89
+ 11914 1
= 11919 5
imp 11920 89
all 11921
imp 11922 89
imp 11923 11849
imp 11918 11924
+ 3806 51
+ 11926 1
= 11927 17
imp 11928 89
all 11929
imp 11930 89
= 11927 5
imp 11932 89
all 11933
imp 11934 89
imp 123 11935
imp 11931 11936
all 11937
+ 163 5
spec 140 11852 2161
spec 11938 11939 11940
spec 11925 2255 11941
= 162 161
imp 11943 89
all 11944
imp 11945 89
+ 1970 1
= 11947 1970
imp 11948 89
all 11949
imp 11950 89
+ 1970 5
= 11845 11952
imp 11953 89
all 11954
imp 11955 89
imp 332 11956
imp 11951 11957
+ 3806 1
= 11959 3806
imp 11960 89
all 11961
imp 11962 89
+ 3806 17
+ 11964 1
+ 3806 5
= 11965 11966
imp 11967 89
all 11968
imp 11969 89
imp 123 11970
imp 11963 11971
all 11972
* 606 282
+ 11974 1
= 11975 127
imp 11976 89
all 11977
imp 11978 89
+ 11974 17
+ 11980 1
= 11981 150
imp 11982 89
all 11983
imp 11984 89
imp 123 11985
imp 11979 11986
all 11987
all 11988
spec 159 163 2161
spec 11989 163 11990
spec 11973 51 11991
spec 11958 5 11992
spec 107 163 2161
mp 11946 11993 11994
mp 328 11995 2161
mp 11913 11942 11996
= 11939 2255
= 11904 1
imp 11999 11923
spec 125 11939 2161
spec 12000 2255 12001
+ 5 1866
= 1 11564
= 11564 1
* 3962 5
* 3997 17
= 12007 1
+ 248 163
+ 6040 161
= 12010 1
+ 5 163
+ 17 161
= 12013 25
refl 12012
law 12015
subst 12014 163 1866 4969 12016
+ 1 161
= 12010 12018
spec 56 5 2161
refl 12009
law 12021
subst 12019 248 5 12020 12022
subst 12011 12012 12003 12017 12023
* 3997 1
+ 55 1396
= 12025 12026
spec 10845 127 10846
spec 12027 5 12028
subst 12008 12009 12003 12024 12029
= 11564 4938
= 648 1
spec 9018 51 9019
= 1 2180
= 2180 1
+ 142 0
s 12036
= 12037 208
refl 2607
law 12039
subst 12038 2606 127 7730 12040
addS 127 0
law 12042
subst 12035 2607 386 12041 12043
refl 2334
law 12045
subst 12034 2334 386 12044 12046
subst 12032 2334 3962 12033 12047
refl 2255
law 12049
subst 12031 386 3962 12048 12050
subst 12005 12006 12003 12030 12051
subst 12004 2255 12003 12052 12050
+ 1866 5
spec 11866 5 11867
= 11904 42
refl 11939
law 12057
subst 12056 163 1866 4969 12058
subst 11999 12054 12003 12055 12059
subst 11999 12003 2255 12053 12060
mp 11998 12002 12061
mp 11909 11997 12062
mp 11835 11903 12063
mp 11798 11829 12064
= 2767 142
imp 12066 89
all 12067
imp 12068 89
= 11804 1394
imp 12070 89
all 12071
imp 12072 89
imp 136 12073
imp 12069 12074
= 3332 282
imp 12076 89
all 12077
imp 12078 89
= 11064 1361
imp 12080 89
all 12081
imp 12082 89
imp 123 12083
imp 12079 12084
all 12085
= 8329 127
imp 12087 89
all 12088
imp 12089 89
* 1830 17
+ 12091 1
= 12092 163
imp 12093 89
all 12094
imp 12095 89
imp 123 12096
imp 12090 12097
all 12098
all 12099
spec 172 386 2161
spec 12100 17 12101
spec 12086 5 12102
spec 12075 1 12103
mp 1136 12104 2161
mp 123 12105 2161
mp 11569 12065 12106
intro 12107
intro 12108
intro 12109
gen 12110
gen 12111
gen 12112
gen 12113
mp 1149 11794 12114
intro 12115
imp 5400 89
imp 1507 1007
imp 12117 12118
imp 1042 12119
spec 1122 5 2161
spec 12120 1 12121
mp 927 12122 2161
mp 1127 10491 2161
mp 10486 12124 10499
intro 12125
mp 1118 12123 12126
spec 11216 1 11217
mp 201 12128 2161
mp 202 12127 12129
intro 12130
intro 12131
intro 12132
gen 12133
gen 12134
mp 1132 12116 12135
intro 12136
mp 1118 10485 2161
mp 119 2161 12138
intro 12139
intro 12140
intro 12141
intro 12142
gen 12143
gen 12144
mp 1123 12137 12145
intro 12146
= 1074 183
imp 12148 89
all 12149
imp 12150 89
+ 286 1
= 12152 1068
imp 12153 89
all 12154
imp 12155 89
imp 12156 89
imp 12151 12157
imp 12158 89
imp 12159 89
all 12160
imp 12161 89
imp 1115 12162
all 12163
= 1074 0
imp 12165 89
all 12166
imp 12167 89
= 319 1068
imp 12169 89
all 12170
imp 12171 89
imp 12172 89
imp 12168 12173
imp 12174 89
imp 12175 89
all 12176
imp 12177 89
ind 1115
spec 12176 0 2161
mp 1061 12180 2161
intro 12181
mp 12178 12179 12182
= 1074 648
imp 12184 89
all 12185
imp 12186 89
+ 887 1
= 12188 1068
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 12187 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
imp 1179 12198
spec 1111 5 2161
spec 12199 1 12200
mp 1093 12201 2161
mp 1109 2161 12202
intro 12203
gen 12204
mp 1114 2161 12205
intro 12206
dne 12207
intro 12208
gen 12209
mp 12164 12183 12210
mp 1116 12147 12211
intro 12212
= 11495 183
imp 12214 89
all 12215
imp 12216 89
s 6
* 12218 12218
= 12152 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
spec 1107 208 2161
* 286 286
= 7 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 11508 12233
imp 12234 89
= 8 11005
imp 12236 89
all 12237
imp 12238 89
= 1068 1
imp 12239 12240
imp 11508 12241
spec 229 11511 2161
spec 12242 6 12243
= 1099 5
imp 12245 89
all 12246
imp 12247 89
imp 12248 89
imp 12249 2122
spec 1064 6 2161
spec 12250 11511 12251
mp 12157 12252 2161
mp 12217 12244 12253
mp 1090 2161 2161
intro 12255
intro 12256
mp 1092 2161 12257
intro 12258
dne 12259
mp 1090 12254 12260
spec 1081 208 2161
subst 12235 11511 6 12261 12262
mp 12226 12227 12263
intro 12264
mp 1109 2161 12265
intro 12266
spec 1107 1 2161
= 25 183
imp 12269 89
all 12270
imp 12271 89
imp 136 11021
imp 1168 12273
= 11234 17
imp 12275 89
all 12276
imp 12277 89
imp 123 11278
imp 12278 12279
all 12280
spec 140 11037 2161
spec 12281 5 12282
spec 12274 6 12283
mp 1086 12284 11659
spec 117 5 2161
mp 12272 12285 12286
mp 12151 2161 12287
mp 12156 12288 2161
intro 12289
mp 12159 12268 12290
intro 12291
mp 1109 2161 12292
intro 12293
mp 12157 12267 12294
intro 12295
dne 12296
intro 12297
gen 12298
gen 12299
mp 1112 12213 12300
intro 12301
spec 107 11037 2161
mp 1078 2161 12303
spec 1072 1 2161
mp 1072 12304 12305
intro 12306
gen 12307
mp 1082 12302 12308
intro 12309
s 11037
+ 1 1
+ 12311 12312
= 12313 11511
spec 1070 12312 2161
+ 5 5
+ 1066 12316
= 12317 1
+ 1 11037
+ 1 12319
+ 51 12320
= 1 1068
* 319 319
* 2284 2284
= 12324 1
+ 319 12319
spec 10795 1 10796
spec 10794 12319 12327
* 1 319
+ 10819 12329
* 51 2284
* 5 2284
+ 12331 12332
= 12333 1
+ 319 12329
+ 2284 12332
= 12336 10792
= 12332 1
+ 52 11037
* 5 51
+ 12340 427
+ 1 427
= 12341 12342
spec 53 1 2161
refl 12339
law 12345
subst 12343 52 1 12344 12346
* 5 319
+ 12340 59
= 12348 12349
spec 74 1 2161
spec 73 51 12351
spec 12350 1 12352
subst 12338 12339 12319 12347 12353
refl 12335
law 12355
subst 12337 12329 12319 12354 12356
+ 1 12332
= 12333 12358
= 12331 1
+ 1054 248
= 12361 1
+ 51 55
+ 51 248
= 12364 319
refl 12363
law 12366
subst 12365 55 1 11719 12367
+ 1 248
= 12361 12369
refl 10820
law 12371
subst 12370 1054 51 10809 12372
subst 12362 12363 319 12368 12373
spec 10821 1 10827
subst 12360 10820 319 12374 12375
refl 12330
law 12377
subst 12359 10819 319 12376 12378
subst 12334 12335 12326 12357 12379
spec 10845 1 10846
spec 10844 319 12381
subst 12325 12330 12326 12380 12382
subst 12325 12326 12321 12328 12383
* 319 208
* 2284 6
= 12386 10842
refl 12385
law 12388
subst 12387 208 319 11726 12389
* 1 6
= 1068 12391
refl 11511
law 12393
subst 12392 208 319 11726 12394
subst 12240 12385 12323 12390 12395
subst 12240 12323 12321 12384 12396
subst 12322 11511 12321 12397 12394
+ 51 11037
+ 12399 12312
+ 51 427
+ 12401 12316
= 12402 1
+ 11037 12312
+ 51 12404
+ 427 12316
+ 51 12406
= 12407 319
= 12406 1
+ 11037 1
+ 1 12410
+ 427 5
+ 5 12412
= 12413 8
= 1074 12342
spec 15 11037 2161
spec 12415 1 12416
refl 12411
law 12418
subst 12414 12410 12319 12417 12419
+ 427 8
+ 5 1074
= 12421 12422
+ 1163 8
+ 5 1164
= 12424 12425
all 12426
spec 34 11037 2161
spec 12427 1 12428
spec 12423 1 12429
subst 12409 12411 12320 12420 12430
refl 12405
law 12432
subst 12408 12404 12320 12431 12433
+ 12401 1
+ 51 1074
= 12435 12436
spec 10795 11037 10796
spec 12437 12312 12438
subst 12403 12405 12321 12434 12439
+ 1 12316
= 12317 12441
= 1066 1
+ 11037 51
spec 12415 51 12416
+ 427 51
= 1 12446
= 12446 1
+ 11037 0
s 12449
+ 427 0
s 12451
= 12452 208
add0 11037
law 12454
refl 12450
law 12456
subst 12453 12449 11037 12455 12457
addS 11037 0
law 12459
subst 12448 12450 12311 12458 12460
refl 12444
law 12462
subst 12447 12444 12311 12461 12463
subst 12443 12444 12399 12445 12464
refl 12313
law 12466
subst 12442 12311 12399 12465 12467
subst 12318 12400 12321 12440 12468
subst 12318 12321 11511 12398 12469
mp 12314 12315 12470
intro 12471
gen 12472
mp 1073 12310 12473
intro 12474
imp 219 89
spec 646 1 2161
spec 645 5 12477
mp 12476 12478 2161
mp 201 2161 12479
intro 12480
dne 12481
intro 12482
gen 12483
gen 12484
mp 1065 12475 12485
intro 12486
+ 1048 0
= 12488 0
spec 1051 0 2161
= 12488 1
+ 0 0
add0 0
law 12493
= 12488 10768
mul0 0
law 12496
refl 12488
law 12498
subst 12495 1048 0 12497 12499
subst 12491 12492 0 12494 12500
mp 12489 12490 12501
intro 12502
mp 1053 2161 12503
= 10748 1054
spec 1056 0 2161
= 10748 1
= 1 1054
refl 1054
law 12509
subst 12508 1054 51 10809 12510
subst 12507 51 1054 12511 10752
mp 12505 12506 12512
intro 12513
mp 1058 12504 12514
intro 12515
mp 1061 12487 12516
intro 12517
= 3905 17
spec 4361 59 2161
* 282 69
= 12521 1
* 6889 5
= 12523 1
= 12523 64
refl 3904
law 12526
subst 12525 1394 127 2161 12527
subst 12524 341 17 2161 12528
= 1 12523
* 282 70
= 6890 12531
* 4669 1
* 599 59
= 12533 12534
all 12535
spec 86 142 2161
spec 12536 5 12537
spec 12532 1 12538
subst 12530 3904 3905 12539 12527
subst 12522 3904 17 12529 12540
mp 12519 12520 12541
intro 12542
mp 9854 2161 12543
intro 12544
gen 12545
mp 344 2161 12546
intro 12547
dne 12548
mp 6479 2161 12549
intro 12550
gen 12551
mp 344 2161 12552
intro 12553
dne 12554
intro 12555
intro 12556
gen 12557
gen 12558
gen 12559
mp 1047 12518 12560
intro 12561
spec 1019 1 2161
mp 998 12563 2161
mp 1007 12564 2161
imp 510 89
imp 998 12566
imp 12567 89
imp 12568 89
imp 503 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
spec 12572 1 2161
spec 1024 5 11196
mp 371 12576 2161
= 0 5
spec 4599 5 4600
spec 4611 5 4616
mp 4609 12580 4618
mp 1127 12581 2161
mp 328 12579 12582
mp 12578 12583 6999
intro 12584
mp 1022 12577 12585
mp 206 12586 8459
intro 12587
mp 4598 8458 12588
mp 332 10554 12589
mp 10488 12590 10560
mp 998 2161 12591
spec 225 1 2161
spec 224 5 12593
spec 930 1 2161
spec 929 5 12595
mp 371 12596 2161
mp 1022 12597 12585
mp 219 12594 12598
mp 1008 12599 2161
mp 466 12592 12600
intro 12601
mp 1029 10222 12602
intro 12603
mp 1032 12575 12604
intro 12605
intro 12606
mp 1008 2161 2161
intro 12608
intro 12609
mp 1010 2161 12610
intro 12611
dne 12612
mp 1008 12607 12613
intro 12614
mp 999 2161 2161
intro 12616
intro 12617
mp 1010 2161 12618
intro 12619
dne 12620
mp 999 12615 12621
intro 12622
mp 1011 2161 2161
intro 12624
intro 12625
mp 1013 2161 12626
intro 12627
dne 12628
mp 1011 12623 12629
intro 12630
mp 1013 2161 10224
intro 12632
dne 12633
mp 371 12631 12634
intro 12635
mp 1014 12636 2161
mp 12574 2161 12637
intro 12638
gen 12639
mp 1016 12565 12640
intro 12641
dne 12642
intro 12643
intro 12644
gen 12645
mp 1038 12562 12646
intro 12647
spec 936 1 2161
subst 371 5 0 2161 2161
mp 935 12649 12650
mp 206 2161 12651
intro 12652
intro 12653
intro 12654
gen 12655
gen 12656
mp 1026 12648 12657
intro 12658
imp 1203 89
imp 12660 89
imp 999 12661
imp 12662 89
imp 12663 89
imp 503 12664
imp 12665 89
imp 12666 89
all 12667
imp 12668 89
spec 12667 1 2161
mp 1008 12616 2161
intro 12671
mp 1011 10222 12672
intro 12673
mp 1014 12670 12674
intro 12675
mp 12669 2161 12676
intro 12677
dne 12678
intro 12679
intro 12680
gen 12681
mp 1003 10618 12682
intro 12683
mp 1006 2161 12684
intro 12685
dne 12686
intro 12687
intro 12688
gen 12689
mp 1020 12659 12690
intro 12691
= 649 6041
imp 12693 89
all 12694
imp 12695 89
+ 6046 142
= 127 12697
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 12696 12702
imp 12703 89
= 7 6041
imp 12705 89
all 12706
imp 12707 89
+ 6046 5
= 127 12709
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 12708 12714
imp 12715 89
imp 12716 1916
imp 12704 12717
= 184 11737
imp 12719 89
all 12720
imp 12721 89
* 1 11737
+ 12723 17
= 142 12724
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
imp 12722 12729
imp 12730 89
= 7 11737
imp 12732 89
all 12733
imp 12734 89
+ 12723 5
= 142 12736
imp 12737 89
all 12738
imp 12739 89
imp 12740 89
imp 12735 12741
imp 12742 89
imp 12743 119
imp 12731 12744
all 12745
= 599 549
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 547 12751
imp 12752 89
= 599 704
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
imp 703 12758
imp 12759 89
imp 12760 119
imp 12753 12761
all 12762
all 12763
all 12764
spec 717 5 2161
spec 12765 1 12766
spec 715 0 12767
spec 12746 17 12768
spec 12718 51 12769
mp 979 12770 2161
mp 262 12771 2161
intro 12772
mp 979 2161 2161
intro 12774
intro 12775
mp 981 2161 12776
intro 12777
dne 12778
mp 979 12773 12779
intro 12780
mp 967 2161 2161
intro 12782
intro 12783
mp 981 2161 12784
intro 12785
dne 12786
mp 967 12781 12787
intro 12788
mp 982 2161 2161
intro 12790
intro 12791
mp 984 2161 12792
intro 12793
dne 12794
mp 982 12789 12795
intro 12796
mp 984 2161 6397
intro 12798
dne 12799
mp 262 12797 12800
intro 12801
mp 985 12802 2161
mp 5400 2161 12803
intro 12804
gen 12805
mp 987 2161 12806
intro 12807
dne 12808
mp 1117 2161 12809
intro 12810
gen 12811
mp 990 2161 12812
intro 12813
dne 12814
intro 12815
gen 12816
gen 12817
mp 994 12692 12818
intro 12819
spec 940 1 2161
spec 939 51 12821
mp 945 12822 2161
mp 97 12823 6709
intro 12824
gen 12825
mp 948 12820 12826
intro 12827
spec 2345 1 2346
imp 207 136
imp 1042 12830
spec 930 5 2161
spec 12831 1 12832
mp 927 12833 2161
mp 207 12834 2161
mp 123 12829 12835
mp 1022 12597 2161
mp 219 12836 12837
mp 119 2161 12838
intro 12839
subst 119 0 5 6999 2161
intro 12841
= 48 17
imp 12843 89
all 12844
imp 12845 89
spec 936 5 2161
subst 503 1 0 2161 2161
mp 12846 12847 12848
mp 1021 12842 12849
subst 1000 1 5 12850 3672
mp 119 2161 12851
intro 12852
mp 207 12840 12853
intro 12854
dne 12855
mp 119 2161 12856
intro 12857
subst 1506 0 1 8524 2161
intro 12859
mp 206 12860 12651
mp 119 2161 12861
intro 12862
mp 1022 12858 12863
intro 12864
dne 12865
intro 12866
intro 12867
gen 12868
gen 12869
mp 941 12828 12870
intro 12871
spec 49 1 2161
= 1 7933
refl 48
law 12875
subst 12874 48 5 2161 12876
subst 1506 48 0 12873 12877
mp 1021 2161 12878
intro 12879
gen 12880
mp 934 2161 12881
intro 12882
dne 12883
intro 12884
gen 12885
mp 937 12872 12886
intro 12887
= 7678 17
imp 12889 89
all 12890
imp 12891 89
= 128 163
imp 12893 89
all 12894
imp 12895 89
= 143 161
imp 12897 89
all 12898
imp 12899 89
= 162 5
imp 12901 89
all 12902
imp 12903 89
imp 12904 722
imp 12900 12905
imp 123 9967
imp 9894 12907
all 12908
spec 140 17 2161
spec 12909 70 12910
spec 12906 5 12911
= 143 1394
imp 12913 89
all 12914
imp 12915 89
imp 332 12916
spec 362 17 2161
spec 12917 1 12918
mp 332 12919 8462
mp 12896 12912 12920
imp 8924 12904
spec 125 70 2161
spec 12922 5 12923
mp 924 12924 2161
mp 12892 12921 12925
intro 12926
= 163 341
subst 12928 1 0 2161 6681
subst 8924 7718 0 7733 12929
subst 1506 70 0 12930 8937
mp 1021 2161 12931
intro 12932
mp 207 12927 12933
mp 132 2161 12934
intro 12935
gen 12936
mp 926 2161 12937
intro 12938
dne 12939
intro 12940
intro 12941
gen 12942
gen 12943
mp 931 12888 12944
intro 12945
imp 1737 89
all 12947
imp 12948 89
imp 921 12949
all 12950
imp 991 89
all 12952
imp 12953 89
ind 921
spec 12952 51 2161
spec 317 1 2161
mp 317 12956 12957
intro 12958
mp 12954 12955 12959
imp 1865 89
all 12961
imp 12962 89
spec 12961 4938 2161
s 6736
+ 12965 1
= 12966 1840
imp 12967 89
all 12968
imp 12969 89
+ 1845 6736
= 17 12971
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 12970 12976
imp 12977 89
imp 12978 89
imp 1837 12979
imp 12980 89
imp 12981 89
imp 262 12982
imp 12983 89
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
all 12988
imp 12989 89
imp 1787 12990
= 5678 889
imp 12992 89
all 12993
imp 12994 89
+ 894 5676
= 17 12996
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 12995 13001
imp 13002 89
imp 13003 89
imp 3505 13004
imp 13005 89
imp 13006 89
imp 262 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
imp 1961 13015
all 13016
spec 917 17 2161
spec 13017 5 13018
spec 12991 1 13019
mp 875 13020 2161
mp 914 12964 13021
intro 13022
mp 12963 2161 13023
intro 13024
gen 13025
mp 920 2161 13026
intro 13027
dne 13028
intro 13029
gen 13030
mp 12951 12960 13031
gen 13032
mp 923 12946 13033
intro 13034
s 6847
+ 13036 1
= 13037 4386
imp 13038 89
all 13039
imp 13040 89
+ 4391 6847
= 17 13042
imp 13043 89
all 13044
imp 13045 89
imp 13046 89
imp 13041 13047
imp 13048 89
imp 13049 89
imp 4383 13050
imp 13051 89
imp 13052 89
imp 262 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
all 13059
imp 13060 89
= 7 468
imp 13062 89
all 13063
imp 13064 89
* 1 468
+ 13066 5
= 599 13067
imp 13068 89
all 13069
imp 13070 89
imp 13071 89
imp 13065 13072
imp 13073 89
imp 13074 281
imp 4380 13075
all 13076
all 13077
imp 13078 89
imp 13049 13079
imp 13080 89
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 615 281
imp 4415 13087
all 13088
all 13089
imp 13090 89
imp 4434 13091
imp 13092 89
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
all 13097
imp 13098 89
= 810 779
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 776 13104
imp 13105 89
imp 13106 281
imp 770 13107
all 13108
all 13109
imp 13110 89
imp 766 13111
imp 13112 89
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
all 13117
imp 13118 89
all 13119
all 13120
spec 802 5 2161
spec 13121 1 13122
spec 800 386 13123
spec 13099 1626 13124
* 599 777
s 13126
+ 13127 1
= 13128 4421
imp 13129 89
all 13130
imp 13131 89
+ 4426 13126
= 17 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13132 13138
imp 13139 89
imp 13140 89
imp 4418 13141
imp 13142 89
imp 13143 89
imp 262 13144
imp 13145 89
imp 13146 89
all 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
= 184 4536
imp 13153 89
all 13154
imp 13155 89
imp 13156 2464
all 13157
all 13158
* 606 810
s 13160
+ 13161 1
s 2818
* 13163 5
s 13164
= 13162 13165
imp 13166 89
all 13167
imp 13168 89
* 1 13165
+ 13170 13160
= 17 13171
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
imp 13169 13176
imp 13177 89
imp 13178 89
imp 13159 13179
imp 13180 89
imp 13181 89
imp 262 13182
imp 13183 89
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
all 13188
imp 13189 89
= 127 255
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 253 13195
imp 13196 89
= 282 1893
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 1892 13202
imp 13203 89
imp 5977 13204
imp 4415 13205
all 13206
all 13207
= 127 13133
imp 13209 89
all 13210
imp 13211 89
imp 13212 89
imp 13132 13213
imp 13214 89
imp 13215 89
imp 13208 13216
imp 13217 89
imp 13218 89
imp 13197 13219
imp 13220 89
imp 13221 89
all 13222
imp 13223 89
spec 13188 5 2161
spec 13222 1 2161
= 247 11737
imp 13227 89
all 13228
imp 13229 89
+ 12723 51
= 142 13231
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
imp 13230 13236
imp 13237 89
= 319 876
imp 13239 89
all 13240
imp 13241 89
= 319 1830
imp 13243 89
all 13244
imp 13245 89
* 51 142
s 13247
= 7 13248
imp 13249 89
all 13250
imp 13251 89
* 1 13248
+ 13253 5
= 282 13254
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 13252 13259
imp 13260 89
imp 13261 12716
imp 13246 13262
spec 13077 0 2161
spec 13263 51 13264
spec 323 282 2161
mp 13242 13265 13266
mp 13238 13267 2161
mp 262 2161 13268
= 5 606
imp 13270 89
* 286 282
s 13272
= 1934 13273
imp 13274 89
all 13275
imp 13276 89
* 1 13273
+ 13278 1932
= 599 13279
imp 13280 89
all 13281
imp 13282 89
imp 13283 89
imp 13277 13284
imp 13285 89
= 12152 2818
imp 13287 89
all 13288
imp 13289 89
= 1099 2874
imp 13291 89
all 13292
imp 13293 89
* 1098 599
s 13295
= 7 13296
imp 13297 89
all 13298
imp 13299 89
* 1 13296
+ 13301 5
= 606 13302
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 13300 13307
imp 13308 89
* 1098 142
s 13310
= 7 13311
imp 13312 89
all 13313
imp 13314 89
* 1 13311
+ 13316 5
= 282 13317
imp 13318 89
all 13319
imp 13320 89
imp 13321 89
imp 13315 13322
imp 13323 89
imp 13309 13324
imp 13294 13325
imp 786 13074
imp 13156 13327
all 13328
spec 13329 6 2161
spec 13326 9392 13330
= 1099 6
imp 13332 89
all 13333
imp 13334 89
imp 6152 13335
spec 190 6 2161
spec 13336 606 13337
mp 2012 13338 2161
mp 13290 13331 13339
* 386 599
s 13341
= 7 13342
imp 13343 89
all 13344
imp 13345 89
* 1 13342
+ 13347 5
= 606 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 13346 13353
imp 13354 89
= 1888 13296
imp 13356 89
all 13357
imp 13358 89
+ 13301 1886
= 606 13360
imp 13361 89
all 13362
imp 13363 89
imp 13364 89
imp 13359 13365
imp 13366 89
imp 13355 13367
imp 8058 13368
* 286 606
s 13370
= 2451 13371
imp 13372 89
all 13373
imp 13374 89
* 1 13371
+ 13376 2449
= 777 13377
imp 13378 89
all 13379
imp 13380 89
imp 13381 89
imp 13375 13382
imp 13383 89
imp 786 13384
imp 2814 13385
all 13386
spec 13387 5 2161
spec 13369 1 13388
mp 2012 13389 2161
all 13329
= 184 4740
imp 13392 89
all 13393
imp 13394 89
imp 13395 820
all 13396
all 13397
= 752 2874
imp 13399 89
all 13400
imp 13401 89
imp 711 13355
imp 13402 13403
imp 13398 13404
* 183 810
s 13406
= 7 13407
imp 13408 89
all 13409
imp 13410 89
* 1 13407
+ 13412 5
= 1885 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13411 13418
imp 13419 89
imp 13420 786
imp 4676 13421
all 13422
all 13423
imp 13074 786
imp 13156 13425
imp 13424 13426
all 13427
* 183 1885
s 13429
= 7 13430
imp 13431 89
all 13432
imp 13433 89
* 1 13430
+ 13435 5
= 2448 13436
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13434 13441
imp 13442 89
imp 13443 819
imp 598 13444
all 13445
all 13446
imp 615 819
imp 827 13448
imp 13447 13449
all 13450
all 13451
* 183 2448
s 13453
= 7 13454
imp 13455 89
all 13456
imp 13457 89
* 1 13454
+ 13459 5
= 2524 13460
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 13458 13465
imp 13466 89
= 1885 608
imp 13468 89
all 13469
imp 13470 89
imp 13471 89
imp 605 13472
imp 13473 89
imp 13467 13474
imp 598 13475
all 13476
all 13477
= 777 730
imp 13479 89
all 13480
imp 13481 89
imp 13482 89
imp 728 13483
imp 13484 89
imp 13485 13420
imp 827 13486
imp 13478 13487
all 13488
all 13489
all 13490
* 183 2524
s 13492
= 7 13493
imp 13494 89
all 13495
imp 13496 89
* 1 13493
+ 13498 5
= 2693 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13497 13504
imp 13505 89
imp 13506 615
imp 598 13507
all 13508
all 13509
imp 834 13443
imp 827 13511
imp 13510 13512
all 13513
all 13514
all 13515
all 13516
= 2957 812
imp 13518 89
all 13519
imp 13520 89
imp 13521 89
imp 809 13522
imp 13523 89
imp 13524 615
imp 598 13525
all 13526
all 13527
= 2524 608
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
imp 605 13533
imp 13534 89
imp 834 13535
imp 827 13536
imp 13528 13537
all 13538
all 13539
all 13540
all 13541
all 13542
spec 843 282 2161
spec 13543 142 13544
spec 13517 127 13545
spec 13491 17 13546
spec 13452 1830 13547
spec 13428 5 13548
spec 13405 1 13549
mp 13391 13550 2161
mp 4380 13551 2161
mp 281 13552 2161
mp 13074 13390 13553
mp 13286 13340 13554
intro 13555
= 25 777
imp 13557 89
all 13558
imp 13559 89
imp 1507 6152
imp 136 13561
spec 225 5 2161
spec 13562 606 13563
spec 10697 606 10698
mp 4380 13565 2161
mp 13560 13564 13566
mp 13271 13567 2161
mp 2012 13556 13568
mp 1946 2161 13569
intro 13570
* 17 1885
s 13572
+ 13573 1
* 12218 142
s 13575
= 13574 13576
imp 13577 89
all 13578
imp 13579 89
* 1 13576
+ 13581 13572
= 282 13582
imp 13583 89
all 13584
imp 13585 89
imp 13586 89
imp 13580 13587
imp 13588 89
subst 1203 5 606 2161 2596
s 2874
* 13591 142
s 13592
= 1888 13593
imp 13594 89
all 13595
imp 13596 89
* 1 13593
+ 13598 1886
= 282 13599
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 13597 13604
imp 13605 89
* 2818 127
s 13607
= 7 13608
imp 13609 89
all 13610
imp 13611 89
* 1 13608
+ 13613 5
= 142 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13612 13619
imp 13620 89
= 8329 13608
imp 13622 89
all 13623
imp 13624 89
+ 13613 606
= 142 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 13625 13631
imp 13632 89
* 2874 142
s 13634
= 4680 13635
imp 13636 89
all 13637
imp 13638 89
* 1 13635
+ 13640 777
= 282 13641
imp 13642 89
all 13643
imp 13644 89
imp 13645 89
imp 13639 13646
imp 13647 89
= 7 13635
imp 13649 89
all 13650
imp 13651 89
+ 13640 5
= 282 13653
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 13652 13658
imp 13659 89
imp 13660 5028
imp 13648 13661
* 4536 282
s 13663
= 184 13664
imp 13665 89
all 13666
imp 13667 89
* 1 13664
+ 13669 17
= 599 13670
imp 13671 89
all 13672
imp 13673 89
imp 13674 89
imp 13668 13675
imp 13676 89
= 7 13664
imp 13678 89
all 13679
imp 13680 89
+ 13669 5
= 599 13682
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 13681 13687
imp 13688 89
imp 13689 119
imp 13677 13690
all 13691
= 184 13342
imp 13693 89
all 13694
imp 13695 89
+ 13347 17
= 606 13697
imp 13698 89
all 13699
imp 13700 89
imp 13701 89
imp 13696 13702
imp 13703 89
imp 13355 119
imp 13704 13705
all 13706
all 13707
= 777 549
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 547 13713
imp 13714 89
= 777 704
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 703 13720
imp 13721 89
imp 13722 119
imp 13715 13723
all 13724
all 13725
all 13726
spec 717 127 2161
spec 13727 17 13728
spec 13708 606 13729
spec 13692 599 13730
spec 13662 1 13731
* 2818 282
s 13733
= 8329 13734
imp 13735 89
all 13736
imp 13737 89
* 1 13734
+ 13739 606
= 599 13740
imp 13741 89
all 13742
imp 13743 89
imp 13744 89
imp 13738 13745
imp 13746 89
= 4680 2818
imp 13748 89
all 13749
imp 13750 89
+ 2874 1
= 13752 2874
imp 13753 89
all 13754
imp 13755 89
* 2874 599
s 13757
= 7 13758
imp 13759 89
all 13760
imp 13761 89
* 1 13758
+ 13763 5
= 606 13764
imp 13765 89
all 13766
imp 13767 89
imp 13768 89
imp 13762 13769
imp 13770 89
imp 13771 13660
imp 13756 13772
spec 13329 606 2161
spec 13773 599 13774
spec 107 1830 2161
mp 13751 13775 13776
mp 13747 13777 2161
mp 13633 13732 13778
= 184 512
imp 13780 89
all 13781
imp 13782 89
* 1 512
+ 13784 17
= 282 13785
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13783 13790
imp 13791 89
subst 13792 5 606 2161 2161
mp 13621 13779 13793
subst 13606 599 1 13794 2161
subst 13589 606 5 13590 13795
mp 1946 2161 13796
intro 13797
mp 13271 13571 13798
intro 13799
dne 13800
intro 13801
intro 13802
gen 13803
gen 13804
mp 4383 2161 13805
mp 13049 13806 2161
intro 13807
mp 13052 13269 13808
intro 13809
mp 13055 13226 13810
intro 13811
mp 13224 13225 13812
intro 13813
intro 13814
mp 13078 2161 2161
intro 13816
intro 13817
mp 13080 2161 13818
intro 13819
dne 13820
mp 13078 13815 13821
intro 13822
mp 13049 2161 2161
intro 13824
intro 13825
mp 13080 2161 13826
intro 13827
dne 13828
mp 13049 13823 13829
intro 13830
mp 13081 13831 2161
mp 13190 2161 13832
intro 13833
gen 13834
mp 13083 2161 13835
intro 13836
dne 13837
mp 13152 2161 13838
intro 13839
gen 13840
mp 13086 13125 13841
intro 13842
dne 13843
intro 13844
mp 766 2161 2161
intro 13846
intro 13847
mp 865 2161 13848
intro 13849
dne 13850
mp 766 13845 13851
intro 13852
mp 863 2161 2161
intro 13854
intro 13855
mp 865 2161 13856
intro 13857
dne 13858
mp 863 13853 13859
intro 13860
mp 866 2161 2161
intro 13862
intro 13863
mp 868 2161 13864
intro 13865
dne 13866
mp 866 13861 13867
intro 13868
mp 868 2161 6397
intro 13870
dne 13871
mp 262 13869 13872
intro 13873
mp 869 13874 2161
mp 13061 2161 13875
intro 13876
gen 13877
mp 871 2161 13878
intro 13879
dne 13880
mp 5637 2161 13881
intro 13882
gen 13883
mp 874 2161 13884
intro 13885
dne 13886
intro 13887
gen 13888
gen 13889
gen 13890
mp 918 13035 13891
intro 13892
* 386 606
s 13894
= 7 13895
imp 13896 89
all 13897
imp 13898 89
* 1 13895
+ 13900 5
= 777 13901
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 13899 13906
imp 13907 89
imp 13908 89
all 13909
imp 819 89
all 13911
imp 13912 89
= 1885 274
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 272 13918
imp 13919 89
imp 13920 89
all 13921
imp 13922 89
all 13923
spec 423 599 2161
spec 13924 282 13925
spec 13913 5 13926
= 184 13895
imp 13928 89
all 13929
imp 13930 89
+ 13900 17
= 777 13932
imp 13933 89
all 13934
imp 13935 89
imp 13936 89
imp 13931 13937
imp 13938 89
* 648 777
s 13940
= 7 13941
imp 13942 89
all 13943
imp 13944 89
* 1 13941
+ 13946 5
= 810 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13945 13952
imp 13953 89
* 648 599
s 13955
= 184 13956
imp 13957 89
all 13958
imp 13959 89
* 1 13956
+ 13961 17
= 606 13962
imp 13963 89
all 13964
imp 13965 89
imp 13966 89
imp 13960 13967
imp 13968 89
= 7 13956
imp 13970 89
all 13971
imp 13972 89
+ 13961 5
= 606 13974
imp 13975 89
all 13976
imp 13977 89
imp 13978 89
imp 13973 13979
imp 13980 89
imp 13981 119
imp 13969 13982
* 650 606
s 13984
= 184 13985
imp 13986 89
all 13987
imp 13988 89
* 1 13985
+ 13990 17
= 777 13991
imp 13992 89
all 13993
imp 13994 89
imp 13995 89
imp 13989 13996
imp 13997 89
= 7 13985
imp 13999 89
all 14000
imp 14001 89
+ 13990 5
= 777 14003
imp 14004 89
all 14005
imp 14006 89
imp 14007 89
imp 14002 14008
imp 14009 89
imp 14010 119
imp 13998 14011
all 14012
* 386 777
s 14014
= 184 14015
imp 14016 89
all 14017
imp 14018 89
* 1 14015
+ 14020 17
= 810 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14019 14026
imp 14027 89
= 7 14015
imp 14029 89
all 14030
imp 14031 89
+ 14020 5
= 810 14033
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 14032 14038
imp 14039 89
imp 14040 119
imp 14028 14041
all 14042
all 14043
= 1885 549
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 547 14049
imp 14050 89
= 1885 704
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
imp 703 14056
imp 14057 89
imp 14058 119
imp 14051 14059
all 14060
all 14061
all 14062
spec 717 282 2161
spec 14063 142 14064
spec 14044 17 14065
spec 14013 1 14066
spec 13983 5 14067
= 649 282
imp 14069 89
all 14070
imp 14071 89
imp 13954 13981
imp 14072 14073
imp 770 13421
all 14075
spec 14076 17 2161
spec 14074 1 14077
mp 11554 14078 2161
mp 13908 14079 2161
mp 6097 14068 14080
mp 6285 14081 2161
subst 13954 1 5 14082 2161
mp 13939 2161 14083
intro 14084
gen 14085
mp 13910 13927 14086
intro 14087
dne 14088
intro 14089
intro 14090
intro 14091
gen 14092
gen 14093
gen 14094
gen 14095
gen 14096
gen 14097
gen 14098
mp 844 13893 14099
intro 14100
imp 451 371
imp 332 14102
all 14103
+ 282 17
+ 14105 1
= 14106 5
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14104 14111
imp 14112 89
imp 14113 89
imp 332 14114
imp 14115 89
imp 14116 89
all 14117
+ 599 127
+ 14119 1
= 14120 5
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 374 14125
imp 14126 89
imp 14127 89
imp 332 14128
imp 14129 89
imp 14130 89
all 14131
imp 14132 89
spec 384 128 2161
spec 14133 5 14134
imp 819 281
imp 1741 14136
all 14137
all 14138
imp 14139 89
imp 1811 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
all 14146
imp 14147 89
imp 786 737
imp 770 14149
all 14150
all 14151
imp 14152 89
all 14153
imp 2447 371
imp 332 14155
all 14156
imp 819 737
imp 1741 14158
all 14159
all 14160
imp 14161 89
all 14162
imp 14163 89
imp 8235 14164
imp 14157 14165
imp 332 14166
= 6135 5
imp 14168 89
all 14169
imp 14170 89
imp 13420 737
imp 598 14172
all 14173
all 14174
imp 14175 89
all 14176
imp 14177 89
imp 14171 14178
imp 374 14179
imp 332 14180
all 14181
= 2448 608
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
imp 605 14187
imp 14188 89
imp 14189 737
imp 598 14190
all 14191
all 14192
imp 14193 89
all 14194
imp 14195 89
imp 6148 14196
imp 374 14197
imp 332 14198
all 14199
all 14200
spec 750 142 2161
spec 14201 127 14202
spec 14182 17 14203
spec 14167 1 14204
mp 332 14205 2161
mp 14104 14206 2161
= 2906 14105
imp 14208 89
all 14209
imp 14210 89
= 3979 14119
imp 14212 89
all 14213
imp 14214 89
imp 14124 8235
imp 14215 14216
= 6135 17
imp 14218 89
all 14219
imp 14220 89
imp 123 14171
imp 14221 14222
all 14223
spec 140 142 2161
spec 14224 4019 14225
spec 14217 1 14226
= 4019 4019
spec 14209 5 2161
refl 4019
law 14230
mp 14228 14229 14231
intro 14232
mp 14211 14227 14233
mp 14110 14234 2161
mp 9967 14207 14235
= 2767 2017
imp 14237 89
all 14238
imp 14239 89
+ 2022 282
= 17 14241
imp 14242 89
all 14243
imp 14244 89
imp 14245 89
imp 14240 14246
imp 14247 89
imp 13420 281
imp 2012 14249
all 14250
all 14251
imp 14252 89
imp 14248 14253
imp 14254 89
imp 14255 89
all 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
s 11799
= 649 14262
imp 14263 89
all 14264
imp 14265 89
* 1 14262
+ 14267 142
= 5 14268
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 14266 14273
imp 14274 89
= 142 13067
imp 14276 89
all 14277
imp 14278 89
imp 14279 89
imp 13065 14280
imp 14281 89
= 127 13067
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 13065 14287
imp 14288 89
imp 14282 14289
imp 1741 14290
all 14291
all 14292
imp 14293 89
imp 14275 14294
imp 14295 89
imp 14296 89
all 14297
imp 2447 503
imp 332 14299
all 14300
imp 2681 584
imp 332 14302
all 14303
* 876 142
s 14305
= 184 14306
imp 14307 89
all 14308
imp 14309 89
* 1 14306
+ 14311 17
= 5 14312
imp 14313 89
all 14314
imp 14315 89
imp 14316 89
imp 14310 14317
imp 14318 89
= 282 608
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 605 14324
imp 14325 89
imp 14326 622
imp 2012 14327
all 14328
all 14329
imp 14330 89
imp 14319 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 367 14336
imp 14304 14337
imp 580 14338
imp 367 455
imp 332 14340
all 14341
= 5 6278
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
imp 6277 14347
imp 14348 89
= 599 779
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 776 14354
imp 14355 89
= 127 779
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 776 14361
imp 14362 89
imp 14356 14363
imp 598 14364
all 14365
all 14366
imp 14367 89
imp 14349 14368
imp 14369 89
imp 14370 89
all 14371
imp 14372 89
imp 451 14373
imp 14342 14374
imp 447 14375
all 14376
spec 638 1 2161
spec 637 5 14378
spec 14377 127 14379
spec 14339 17 14380
mp 328 14381 2161
mp 14301 14382 2161
= 14120 17
imp 14384 89
all 14385
imp 14386 89
= 128 14119
imp 14388 89
all 14389
imp 14390 89
+ 606 142
= 143 14392
imp 14393 89
all 14394
imp 14395 89
+ 14392 1
= 14397 5
imp 14398 89
all 14399
imp 14400 89
imp 14401 722
imp 14396 14402
spec 12909 14105 12910
spec 14403 5 14404
+ 17 282
= 14406 14105
spec 14389 282 2161
spec 2602 282 2603
mp 14407 14408 14409
intro 14410
mp 14391 14405 14411
mp 14387 14412 2161
mp 132 14383 14413
= 3332 2416
imp 14415 89
all 14416
imp 14417 89
+ 2421 599
= 17 14419
imp 14420 89
all 14421
imp 14422 89
imp 14423 89
imp 14418 14424
imp 14425 89
imp 13443 281
imp 2411 14427
all 14428
all 14429
imp 14430 89
imp 14426 14431
imp 14432 89
imp 14433 89
all 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
spec 14437 1 2161
imp 819 14289
imp 1741 14441
all 14442
all 14443
imp 14444 89
imp 14275 14445
imp 14446 89
spec 14256 17 2161
mp 14275 2161 2161
= 282 13348
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 13346 14454
imp 14455 89
= 142 13348
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 13346 14461
imp 14462 89
imp 14456 14463
imp 6143 14464
= 282 779
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 776 14470
imp 14471 89
imp 14356 14472
imp 2411 14473
all 14474
spec 14475 5 2161
spec 14465 1 14476
mp 1741 14477 2161
* 386 810
s 14479
= 7 14480
imp 14481 89
all 14482
imp 14483 89
* 1 14480
+ 14485 5
= 1885 14486
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 14484 14491
imp 14492 89
imp 14493 14456
imp 6143 14494
imp 13443 14356
imp 2411 14496
all 14497
spec 14498 5 2161
spec 14495 1 14499
mp 1741 14500 2161
mp 819 14501 2161
mp 14282 14478 14502
intro 14503
intro 14504
gen 14505
gen 14506
mp 14444 14449 14507
intro 14508
mp 14447 14448 14509
intro 14510
mp 14258 14440 14511
intro 14512
intro 14513
mp 14293 2161 2161
intro 14515
intro 14516
mp 14295 2161 14517
intro 14518
dne 14519
mp 14293 14514 14520
intro 14521
intro 14449
intro 14523
mp 14295 2161 14524
intro 14525
dne 14526
mp 14275 14522 14527
intro 14528
mp 14296 14529 2161
mp 14439 2161 14530
intro 14531
gen 14532
mp 14298 14414 14533
intro 14534
dne 14535
mp 14261 2161 14536
intro 14537
gen 14538
mp 14154 14236 14539
intro 14540
dne 14541
intro 14542
mp 14110 2161 2161
intro 14544
intro 14545
mp 14112 2161 14546
intro 14547
dne 14548
mp 14110 14543 14549
intro 14550
mp 14104 2161 2161
intro 14552
intro 14553
mp 14112 2161 14554
intro 14555
dne 14556
mp 14104 14551 14557
intro 14558
mp 14113 2161 2161
intro 14560
intro 14561
mp 14115 2161 14562
intro 14563
dne 14564
mp 14113 14559 14565
intro 14566
mp 332 2161 2161
intro 14568
intro 14569
mp 14115 2161 14570
intro 14571
dne 14572
mp 332 14567 14573
intro 14574
mp 14116 14575 2161
mp 14148 2161 14576
intro 14577
gen 14578
mp 14118 14135 14579
intro 14580
dne 14581
gen 14582
gen 14583
gen 14584
gen 14585
mp 803 14101 14586
intro 14587
imp 786 14289
imp 1549 14589
all 14590
all 14591
imp 14592 89
all 14593
imp 14594 89
imp 367 14595
all 14596
spec 14596 5 2161
mp 7206 14598 7232
intro 14599
= 184 648
imp 14601 89
all 14602
imp 14603 89
imp 14604 14589
all 14605
all 14606
imp 14607 89
all 14608
imp 14609 89
imp 510 14610
imp 14596 14611
all 14612
= 2 17
imp 14614 89
all 14615
imp 14616 89
imp 266 738
all 14618
all 14619
imp 14620 89
all 14621
imp 14622 89
imp 14617 14623
ind 14596
= 0 274
imp 14626 89
all 14627
imp 14628 89
imp 14629 89
imp 272 14630
imp 14631 89
imp 13074 14632
imp 266 14633
all 14634
all 14635
spec 14621 0 2161
= 752 0
imp 14638 89
all 14639
imp 14640 89
imp 112 6152
imp 14641 14642
spec 6165 0 6166
spec 14643 5 14644
mp 266 14645 2161
spec 112 5 2161
mp 14617 14646 14647
mp 11609 11610 14648
intro 14649
dne 14650
intro 14651
intro 14652
gen 14653
gen 14654
mp 14636 14637 14655
intro 14656
intro 14657
mp 14624 14625 14658
mp 367 2161 2161
= 184 650
imp 14661 89
all 14662
imp 14663 89
imp 819 622
imp 14664 14665
all 14666
all 14667
imp 14668 89
all 14669
imp 14670 89
imp 13355 89
all 14672
imp 786 89
all 14674
imp 14675 89
= 810 274
imp 14677 89
all 14678
imp 14679 89
imp 14680 89
imp 272 14681
imp 14682 89
imp 14683 89
all 14684
imp 14685 89
all 14686
spec 423 282 2161
spec 14687 142 14688
spec 14676 5 14689
imp 13420 14363
imp 880 14691
all 14692
all 14693
imp 14694 89
all 14695
imp 14696 89
* 648 282
s 14698
= 184 14699
imp 14700 89
all 14701
imp 14702 89
* 1 14699
+ 14704 17
= 5 14705
imp 14706 89
all 14707
imp 14708 89
imp 14709 89
imp 14703 14710
imp 14711 89
imp 14472 14363
imp 770 14713
all 14714
all 14715
imp 14716 89
imp 14712 14717
imp 14718 89
imp 14719 89
all 14720
imp 2447 1611
imp 332 14722
all 14723
* 650 599
s 14725
= 184 14726
imp 14727 89
all 14728
imp 14729 89
* 1 14726
+ 14731 17
= 5 14732
imp 14733 89
all 14734
imp 14735 89
imp 14736 89
imp 14730 14737
imp 14738 89
= 599 812
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
imp 809 14744
imp 14745 89
= 127 812
imp 14747 89
all 14748
imp 14749 89
imp 14750 89
imp 809 14751
imp 14752 89
imp 14746 14753
imp 1741 14754
all 14755
all 14756
imp 14757 89
imp 14739 14758
imp 14759 89
imp 14760 89
all 14761
imp 14762 89
imp 2447 14763
imp 14724 14764
imp 7383 14765
imp 367 2500
imp 332 14767
all 14768
= 5 13932
imp 14770 89
all 14771
imp 14772 89
imp 14773 89
imp 13931 14774
imp 14775 89
= 606 13413
imp 14777 89
all 14778
imp 14779 89
imp 14780 89
imp 13411 14781
imp 14782 89
= 127 13413
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 13411 14788
imp 14789 89
imp 14783 14790
imp 598 14791
all 14792
all 14793
imp 14794 89
imp 14776 14795
imp 14796 89
imp 14797 89
all 14798
imp 14799 89
imp 2681 14800
imp 14769 14801
imp 7412 14802
all 14803
= 777 608
imp 14805 89
all 14806
imp 14807 89
imp 14808 89
imp 605 14809
imp 14810 89
imp 14811 622
imp 598 14812
all 14813
all 14814
imp 14815 89
imp 594 14816
imp 14817 89
imp 14818 89
all 14819
imp 14820 89
imp 367 14821
imp 587 14822
imp 580 14823
all 14824
all 14825
spec 638 5 2161
spec 14826 127 14827
spec 14804 17 14828
spec 14766 1 14829
mp 447 14830 2161
imp 4510 1611
imp 332 14832
spec 14833 1 2161
mp 332 14834 2161
= 143 599
imp 14836 89
all 14837
imp 14838 89
imp 9967 123
imp 2795 14840
spec 140 1 2161
spec 139 127 14842
spec 14841 282 14843
mp 451 14844 2161
mp 14839 14845 2161
mp 2681 14835 14846
intro 14847
intro 14848
gen 14849
mp 458 14831 14850
= 6135 142
imp 14852 89
all 14853
imp 14854 89
imp 6148 123
imp 13560 14856
spec 139 599 14842
spec 14857 127 14858
* 648 606
s 14860
= 7 14861
imp 14862 89
all 14863
imp 14864 89
* 1 14861
+ 14866 5
= 777 14867
imp 14868 89
all 14869
imp 14870 89
imp 14871 89
imp 14865 14872
imp 14873 89
imp 14874 4518
imp 819 4567
all 14876
= 8 1885
imp 14878 89
all 14879
imp 14880 89
imp 13920 14881
all 14882
all 14883
spec 643 599 2161
spec 14884 282 14885
spec 14877 17 14886
spec 14875 1 14887
mp 13355 14888 2161
mp 4510 14859 14889
mp 14855 14890 2161
mp 451 14851 14891
imp 13443 14753
imp 1834 14893
all 14894
all 14895
imp 14896 89
all 14897
imp 14898 89
spec 14897 1 2161
= 5 282
imp 14901 89
= 752 606
imp 14903 89
all 14904
imp 14905 89
= 599 14033
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 14032 14911
imp 14912 89
= 142 14033
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 14032 14918
imp 14919 89
imp 14913 14920
imp 14906 14921
= 282 13413
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 13411 14927
imp 14928 89
imp 14783 14929
imp 2012 14930
all 14931
spec 14932 5 2161
spec 14922 1 14933
mp 770 14934 2161
* 386 1885
s 14936
= 7 14937
imp 14938 89
all 14939
imp 14940 89
* 1 14937
+ 14942 5
= 2448 14943
imp 14944 89
all 14945
imp 14946 89
imp 14947 89
imp 14941 14948
imp 14949 89
imp 14950 14913
imp 14906 14951
imp 13467 14783
imp 2012 14953
all 14954
spec 14955 5 2161
spec 14952 1 14956
mp 770 14957 2161
mp 13420 14958 2161
mp 14472 14935 14959
intro 14960
spec 13562 282 13563
spec 10697 282 10698
mp 880 14963 2161
mp 7308 14962 14964
mp 14902 14965 2161
mp 770 14961 14966
mp 14363 2161 14967
intro 14968
* 6 777
s 14970
= 184 14971
imp 14972 89
all 14973
imp 14974 89
* 1 14971
+ 14976 17
= 142 14977
imp 14978 89
all 14979
imp 14980 89
imp 14981 89
imp 14975 14982
imp 14983 89
subst 1203 5 282 2161 2596
* 876 810
s 14986
= 7 14987
imp 14988 89
all 14989
imp 14990 89
* 1 14987
+ 14992 5
= 1885 14993
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 14991 14998
imp 14999 89
* 1830 777
s 15001
= 7 15002
imp 15003 89
all 15004
imp 15005 89
* 1 15002
+ 15007 5
= 142 15008
imp 15009 89
all 15010
imp 15011 89
imp 15012 89
imp 15006 15013
imp 15014 89
= 649 14987
imp 15016 89
all 15017
imp 15018 89
+ 14992 142
= 1885 15020
imp 15021 89
all 15022
imp 15023 89
imp 15024 89
imp 15019 15025
imp 15026 89
* 1830 1885
s 15028
= 2767 15029
imp 15030 89
all 15031
imp 15032 89
* 1 15029
+ 15034 282
= 2448 15035
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 15033 15040
imp 15041 89
= 7 15029
imp 15043 89
all 15044
imp 15045 89
+ 15034 5
= 2448 15047
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 15046 15052
imp 15053 89
imp 15054 2102
imp 15042 15055
* 2818 2448
s 15057
= 184 15058
imp 15059 89
all 15060
imp 15061 89
* 1 15058
+ 15063 17
= 2524 15064
imp 15065 89
all 15066
imp 15067 89
imp 15068 89
imp 15062 15069
imp 15070 89
= 7 15058
imp 15072 89
all 15073
imp 15074 89
+ 15063 5
= 2524 15076
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15075 15081
imp 15082 89
imp 15083 119
imp 15071 15084
all 15085
* 386 2524
s 15087
= 184 15088
imp 15089 89
all 15090
imp 15091 89
* 1 15088
+ 15093 17
= 2693 15094
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
imp 15092 15099
imp 15100 89
= 7 15088
imp 15102 89
all 15103
imp 15104 89
+ 15093 5
= 2693 15106
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
imp 15105 15111
imp 15112 89
imp 15113 119
imp 15101 15114
all 15115
all 15116
= 2957 549
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
imp 547 15122
imp 15123 89
= 2957 704
imp 15125 89
all 15126
imp 15127 89
imp 15128 89
imp 703 15129
imp 15130 89
imp 15131 119
imp 15124 15132
all 15133
all 15134
all 15135
spec 717 810 2161
spec 15136 777 15137
spec 15117 282 15138
spec 15086 127 15139
spec 15056 1 15140
mp 15027 15141 2161
mp 15000 15142 2161
subst 15015 127 1 15143 2161
intro 15144
* 6 1885
s 15146
= 184 15147
imp 15148 89
all 15149
imp 15150 89
* 1 15147
+ 15152 17
= 2448 15153
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
imp 15151 15158
imp 15159 89
refl 282
law 15161
subst 2501 282 5 14985 15162
subst 15160 5 282 15163 2161
mp 15000 15145 15164
subst 14984 282 5 14985 15165
mp 14363 2161 15166
intro 15167
mp 14902 14969 15168
intro 15169
dne 15170
intro 15171
intro 15172
gen 15173
gen 15174
mp 14694 14900 15175
intro 15176
intro 15177
mp 14716 2161 2161
intro 15179
intro 15180
mp 14718 2161 15181
intro 15182
dne 15183
mp 14716 15178 15184
intro 15185
mp 14712 2161 2161
intro 15187
intro 15188
mp 14718 2161 15189
intro 15190
dne 15191
mp 14712 15186 15192
intro 15193
mp 14719 15194 2161
mp 14899 2161 15195
intro 15196
gen 15197
mp 14721 14892 15198
intro 15199
dne 15200
mp 14697 2161 15201
intro 15202
gen 15203
mp 14673 14690 15204
intro 15205
dne 15206
mp 14671 2161 15207
intro 15208
gen 15209
mp 14594 14660 15210
intro 15211
dne 15212
intro 15213
imp 201 123
imp 12272 15215
spec 139 208 14842
spec 15216 17 15217
spec 117 1 2161
mp 117 15218 15219
mp 510 15220 2161
mp 367 15214 15221
intro 15222
intro 15223
gen 15224
mp 14613 14659 15225
mp 14597 14600 15226
intro 15227
intro 15228
intro 15229
gen 15230
gen 15231
gen 15232
gen 15233
mp 751 14588 15234
intro 15235
+ 557 5
= 15237 282
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 703 15242
imp 15243 89
+ 557 17
= 15245 282
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 547 15250
imp 15251 89
= 752 14699
imp 15253 89
all 15254
imp 15255 89
* 14699 1
+ 15257 127
= 15258 599
imp 15259 89
all 15260
imp 15261 89
imp 15262 89
imp 15256 15263
imp 15264 89
= 7 14699
imp 15266 89
all 15267
imp 15268 89
+ 15257 5
= 15270 599
imp 15271 89
all 15272
imp 15273 89
imp 15274 89
imp 15269 15275
imp 15276 89
imp 15277 1506
imp 15265 15278
* 14726 1
+ 15280 17
= 15281 606
imp 15282 89
all 15283
imp 15284 89
imp 15285 89
imp 14730 15286
imp 15287 89
= 7 14726
imp 15289 89
all 15290
imp 15291 89
+ 15280 5
= 15293 606
imp 15294 89
all 15295
imp 15296 89
imp 15297 89
imp 15292 15298
imp 15299 89
imp 15300 119
imp 15288 15301
all 15302
= 674 777
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 673 15308
imp 15309 89
= 392 777
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 390 15315
imp 15316 89
imp 15317 119
imp 15310 15318
all 15319
all 15320
spec 693 142 2161
spec 15321 267 15322
spec 15303 5 15323
spec 15279 1 15324
+ 14704 5
= 599 15326
imp 15327 89
all 15328
imp 15329 89
imp 15330 89
imp 15269 15331
imp 15332 89
imp 15333 15277
* 601 1
+ 15335 5
= 15336 606
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 605 15341
imp 15342 89
imp 615 15343
all 15344
= 777 274
imp 15346 89
all 15347
imp 15348 89
imp 15349 89
imp 272 15350
imp 15351 89
= 406 777
imp 15353 89
all 15354
imp 15355 89
imp 15356 89
imp 272 15357
imp 15358 89
imp 15352 15359
all 15360
all 15361
spec 698 142 2161
spec 15362 127 15363
spec 15345 17 15364
spec 15334 5 15365
mp 556 15366 2161
mp 15252 15325 15367
spec 15334 1 15365
mp 711 15369 2161
mp 15244 15368 15370
intro 15371
intro 15372
gen 15373
gen 15374
gen 15375
gen 15376
gen 15377
mp 718 15236 15378
intro 15379
mp 272 2161 2161
intro 15381
intro 15382
mp 280 2161 15383
intro 15384
dne 15385
mp 272 2161 15386
mp 278 2161 2161
intro 15388
intro 15389
mp 280 2161 15390
intro 15391
dne 15392
spec 15247 1 2161
* 515 5
+ 15395 17
= 15396 1
subst 2401 142 274 2161 8363
= 15396 42
= 557 548
spec 66 268 2161
spec 15400 1 15401
refl 406
law 15403
subst 15399 405 273 15402 15404
subst 15397 274 142 15398 15405
mp 407 15394 15406
intro 15407
mp 15249 2161 15408
intro 15409
gen 15410
mp 277 15393 15411
intro 15412
dne 15413
mp 410 15387 15414
intro 15415
intro 15416
gen 15417
gen 15418
gen 15419
gen 15420
mp 699 15380 15421
intro 15422
imp 660 89
all 15424
+ 655 17
= 656 15426
= 8351 2601
= 142 127
imp 15428 15429
spec 8356 17 8357
spec 15430 655 15431
+ 5954 142
= 15433 1
* 650 1
+ 15435 127
+ 5954 127
= 15436 15437
= 752 650
imp 15439 89
all 15440
imp 15441 89
= 649 876
imp 15443 89
all 15444
imp 15445 89
+ 1761 127
= 15447 599
+ 15435 142
= 15449 599
imp 15450 219
imp 15448 15451
imp 15446 15452
= 2767 1830
imp 15454 89
all 15455
imp 15456 89
+ 2016 142
= 15458 606
* 876 1
+ 15460 282
= 15461 606
imp 15462 219
imp 15459 15463
imp 15457 15464
all 15465
= 3332 2818
imp 15467 89
all 15468
imp 15469 89
+ 2415 282
= 15471 777
* 1830 1
+ 15473 17
= 15474 777
imp 15475 219
imp 15472 15476
imp 15470 15477
all 15478
all 15479
= 649 2874
imp 15481 89
all 15482
imp 15483 89
+ 2819 127
= 15485 810
* 2818 1
+ 15487 17
= 15488 810
imp 15489 219
imp 15486 15490
imp 15484 15491
all 15492
all 15493
all 15494
all 8285
spec 668 282 2161
spec 15496 142 15497
spec 15495 17 15498
spec 15480 127 15499
spec 15466 1 15500
spec 15453 5 15501
mp 15442 15502 2161
mp 660 15503 2161
mp 657 15504 2161
mp 123 12829 15505
= 2767 876
imp 15507 89
all 15508
imp 15509 89
= 15433 599
= 15436 599
imp 15512 367
imp 15511 15513
imp 15510 15514
= 3332 1830
imp 15516 89
all 15517
imp 15518 89
+ 2016 282
= 15520 606
+ 15460 142
= 15522 606
imp 15523 219
imp 15521 15524
imp 15519 15525
all 15526
= 8329 2818
imp 15528 89
all 15529
imp 15530 89
+ 2415 599
= 15532 777
imp 15533 15476
imp 15531 15534
all 15535
all 15536
spec 15495 127 15498
spec 15537 17 15538
spec 15527 5 15539
spec 15515 1 15540
mp 654 15541 2161
mp 657 15542 2161
mp 660 15543 2161
mp 219 15506 15544
subst 1203 5 1 15545 2596
subst 1000 1 5 15546 3672
refl 15426
law 15548
subst 15438 5 1 15547 15549
= 1 15447
refl 659
law 15552
subst 15551 659 282 2161 15553
subst 2384 659 15426 15550 15554
subst 15434 282 15426 15555 2161
mp 15427 15432 15556
mp 5841 2161 15557
intro 15558
gen 15559
mp 15425 2161 15560
intro 15561
dne 15562
mp 37 2161 15563
intro 15564
gen 15565
mp 677 2161 15566
intro 15567
dne 15568
intro 15569
mp 685 2161 2161
intro 15571
intro 15572
mp 687 2161 15573
intro 15574
dne 15575
mp 685 15570 15576
intro 15577
mp 390 2161 2161
intro 15579
intro 15580
mp 687 2161 15581
intro 15582
dne 15583
mp 390 15578 15584
intro 15585
mp 688 15586 2161
intro 15587
mp 678 2161 2161
intro 15589
intro 15590
mp 680 2161 15591
intro 15592
dne 15593
mp 678 15588 15594
intro 15595
intro 10408
intro 15597
mp 680 2161 15598
intro 15599
dne 15600
mp 673 15596 15601
intro 15602
mp 681 15603 2161
intro 15604
intro 15605
gen 15606
gen 15607
gen 15608
gen 15609
mp 694 15423 15610
intro 15611
s 15433
+ 15613 1
= 15614 15433
imp 15615 89
all 15616
imp 15617 89
spec 196 656 2161
+ 15447 1
= 15620 15433
imp 15621 89
all 15622
imp 15623 89
= 15614 15447
imp 15625 89
all 15626
imp 15627 89
+ 6323 282
s 15629
+ 15630 1
+ 11063 142
= 15631 15632
imp 15633 89
all 15634
imp 15635 89
+ 15632 1
= 15637 5
imp 15638 89
all 15639
imp 15640 89
= 15631 5
imp 15642 89
all 15643
imp 15644 89
imp 15641 15645
imp 15636 15646
* 1830 142
+ 15648 599
s 15649
+ 15650 1
= 15651 17
imp 15652 89
all 15653
imp 15654 89
= 15651 5
imp 15656 89
all 15657
imp 15658 89
imp 123 15659
imp 15655 15660
all 15661
s 656
spec 140 15663 2161
spec 15662 659 15664
spec 15647 656 15665
+ 5954 650
+ 15667 1
= 15668 15447
imp 15669 89
all 15670
imp 15671 89
= 15614 15667
imp 15673 89
all 15674
imp 15675 89
+ 6323 876
= 15631 15677
imp 15678 89
all 15679
imp 15680 89
+ 15677 1
= 15682 5
imp 15683 89
all 15684
imp 15685 89
imp 15686 15645
imp 15681 15687
+ 655 648
spec 15662 15689 15664
spec 15688 659 15690
+ 5954 648
+ 15692 1
= 15693 15667
imp 15694 89
all 15695
imp 15696 89
= 15614 15692
imp 15698 89
all 15699
imp 15700 89
+ 6323 650
= 15631 15702
imp 15703 89
all 15704
imp 15705 89
+ 15702 1
= 15707 5
imp 15708 89
all 15709
imp 15710 89
imp 15711 15645
imp 15706 15712
+ 655 386
spec 15662 15714 15664
spec 15713 15689 15715
= 15663 15714
= 15613 1
imp 15718 15645
spec 125 15663 2161
spec 15719 15714 15720
= 1 15692
addS 655 127
law 15723
refl 15714
law 15725
subst 15722 15714 15663 15724 15726
mp 15717 15721 15727
mp 15701 15716 15728
= 11051 5954
imp 15730 89
all 15731
imp 15732 89
+ 6323 1
= 15734 6323
imp 15735 89
all 15736
imp 15737 89
+ 6323 5
= 15707 15739
imp 15740 89
all 15741
imp 15742 89
imp 8419 15743
imp 15738 15744
+ 15648 1
= 15746 15648
imp 15747 89
all 15748
imp 15749 89
+ 15648 17
+ 15751 1
+ 15648 5
= 15752 15753
imp 15754 89
all 15755
imp 15756 89
imp 123 15757
imp 15750 15758
all 15759
+ 13733 1
= 15761 127
imp 15762 89
all 15763
imp 15764 89
+ 13733 17
+ 15766 1
= 15767 150
imp 15768 89
all 15769
imp 15770 89
imp 123 15771
imp 15765 15772
all 15773
all 15774
spec 159 655 2161
spec 15775 655 15776
spec 15760 386 15777
spec 15745 648 15778
spec 107 655 2161
mp 15733 15779 15780
mp 654 15781 2161
mp 15697 15729 15782
mp 15676 15691 15783
+ 1761 1
= 15785 15447
imp 15786 89
all 15787
imp 15788 89
= 15668 1761
imp 15790 89
all 15791
imp 15792 89
= 15682 11063
imp 15794 89
all 15795
imp 15796 89
= 11064 5
imp 15798 89
all 15799
imp 15800 89
imp 15801 15686
imp 15797 15802
+ 15648 1830
+ 15804 1
= 15805 17
imp 15806 89
all 15807
imp 15808 89
= 15805 5
imp 15810 89
all 15811
imp 15812 89
imp 123 15813
imp 15809 15814
all 15815
spec 140 15689 2161
spec 15816 658 15817
spec 15803 659 15818
* 650 183
+ 15820 1
= 15821 1761
imp 15822 89
all 15823
imp 15824 89
= 15668 15820
imp 15826 89
all 15827
imp 15828 89
* 876 386
= 15682 15830
imp 15831 89
all 15832
imp 15833 89
+ 15830 1
= 15835 5
imp 15836 89
all 15837
imp 15838 89
imp 15839 15686
imp 15834 15840
* 648 6
spec 15816 15842 15817
spec 15841 658 15843
= 15689 15842
= 15667 1
imp 15846 15686
spec 125 15689 2161
spec 15847 15842 15848
= 1 15820
mulS 648 5
law 15851
refl 15842
law 15853
subst 15850 15842 15689 15852 15854
mp 15845 15849 15855
mp 15829 15844 15856
= 15835 2016
imp 15858 89
all 15859
imp 15860 89
imp 6152 15861
imp 6322 15862
= 8329 1830
imp 15864 89
all 15865
imp 15866 89
= 12092 2415
imp 15868 89
all 15869
imp 15870 89
imp 123 15871
imp 15867 15872
all 15873
= 4680 127
imp 15875 89
all 15876
imp 15877 89
* 2818 17
+ 15879 1
= 15880 163
imp 15881 89
all 15882
imp 15883 89
imp 123 15884
imp 15878 15885
all 15886
all 15887
spec 172 648 2161
spec 15888 648 15889
spec 15874 6 15890
spec 15863 1 15891
mp 6318 15892 6356
mp 201 15893 2161
mp 15825 15857 15894
mp 15793 15819 15895
= 659 659
spec 15787 17 2161
mp 15897 15898 15553
intro 15899
mp 15789 15896 15900
mp 15672 15784 15901
mp 15628 15666 15902
= 659 656
= 15447 1
imp 15905 15641
spec 125 659 2161
spec 15906 656 15907
= 1 15433
refl 656
law 15910
subst 15909 656 282 2161 15911
subst 15905 282 656 15912 2161
mp 15904 15908 15913
mp 15624 15903 15914
mp 15618 15619 15915
intro 15916
mp 201 15917 12479
intro 15918
dne 15919
intro 15920
intro 15921
intro 15922
gen 15923
gen 15924
gen 15925
gen 15926
gen 15927
gen 15928
mp 669 15612 15929
intro 15930
mp 219 12594 10117
imp 1506 136
spec 125 5 2161
spec 15933 1 15934
subst 1000 1 5 2161 3672
mp 119 15935 15936
mp 123 2161 15937
intro 15938
mp 1008 15932 15939
intro 15940
gen 15941
gen 15942
mp 647 15931 15943
intro 15944
+ 5 273
= 15946 142
spec 2793 273 2161
* 5 515
+ 17 15949
= 15950 1
spec 2287 273 2288
subst 15951 274 142 15398 15952
mp 15947 15948 15953
intro 15954
mp 2795 2161 15955
intro 15956
gen 15957
mp 277 15393 15958
intro 15959
dne 15960
intro 15961
gen 15962
gen 15963
gen 15964
gen 15965
mp 644 15945 15966
intro 15967
s 8309
* 15969 1
* 14699 17
s 15971
= 15970 15972
imp 15973 89
all 15974
imp 15975 89
imp 1458 15976
all 15977
imp 15978 89
all 15979
imp 219 455
imp 332 15981
all 15982
* 6 599
s 15984
* 15985 1
* 13342 17
s 15987
= 15986 15988
imp 15989 89
all 15990
imp 15991 89
imp 510 15992
all 15993
imp 15994 89
all 15995
imp 15996 89
imp 15983 15997
imp 447 15998
spec 529 17 2161
spec 15999 5 16000
mp 580 16001 2161
mp 587 16002 2161
+ 14704 127
= 5 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 15256 16009
imp 16010 89
imp 786 14363
imp 770 16012
all 16013
all 16014
imp 16015 89
imp 16011 16016
imp 16017 89
imp 16018 89
all 16019
imp 16020 89
s 15395
* 514 282
+ 16023 17
* 16022 16024
+ 282 16025
= 16026 549
imp 16027 89
all 16028
imp 16029 89
imp 16030 89
imp 547 16031
imp 16032 89
* 14726 127
s 16034
* 14725 606
+ 16036 142
* 16035 16037
+ 606 16038
= 16039 608
imp 16040 89
all 16041
imp 16042 89
imp 16043 89
imp 605 16044
imp 16045 89
imp 615 16046
imp 598 16047
all 16048
all 16049
imp 16050 89
imp 16033 16051
imp 16052 89
s 405
* 267 142
+ 16055 5
* 16054 16056
+ 142 16057
spec 16019 16058 2161
= 25 514
imp 16060 89
all 16061
imp 16062 89
spec 11159 267 11160
= 143 514
imp 16065 89
all 16066
imp 16067 89
imp 9967 136
imp 8231 16069
= 143 17
imp 16071 89
all 16072
imp 16073 89
imp 123 722
imp 16074 16075
all 16076
spec 140 5 2161
spec 16077 127 16078
spec 16070 267 16079
mp 7226 16080 2161
+ 13247 1
= 16082 514
imp 16083 89
all 16084
imp 16085 89
= 143 13247
imp 16087 89
all 16088
imp 16089 89
* 51 282
= 2906 16091
imp 16092 89
all 16093
imp 16094 89
+ 16091 1
= 16096 5
imp 16097 89
all 16098
imp 16099 89
imp 16100 9967
imp 16095 16101
= 3979 17
imp 16103 89
all 16104
imp 16105 89
imp 123 8235
imp 16106 16107
all 16108
spec 140 127 2161
spec 16109 11736 16110
spec 16102 267 16111
= 127 11736
spec 9988 11736 9989
= 1 13247
spec 56 127 2161
refl 11736
law 16117
subst 16115 11736 127 16116 16118
mp 16113 16114 16119
mp 16090 16112 16120
= 16096 655
imp 16122 89
all 16123
imp 16124 89
imp 9967 16125
imp 8191 16126
= 319 650
imp 16128 89
all 16129
imp 16130 89
+ 6040 1
= 16132 1761
imp 16133 89
all 16134
imp 16135 89
imp 123 16136
imp 16131 16137
all 16138
= 16132 163
imp 16140 89
all 16141
imp 16142 89
imp 123 16143
imp 580 16144
all 16145
all 16146
spec 172 51 2161
spec 16147 183 16148
spec 16139 127 16149
spec 16127 127 16150
spec 323 17 2161
mp 8187 16151 16152
spec 107 127 2161
mp 11397 16153 16154
mp 16086 16121 16155
mp 16068 16081 16156
mp 16063 16064 16157
mp 547 2161 16158
* 1 16056
+ 16160 142
* 16161 268
+ 16162 5
= 16058 16163
spec 16028 16161 2161
s 557
* 16166 16024
+ 282 16167
* 1 16024
+ 16169 282
* 16170 515
+ 16171 17
= 16168 16172
s 15257
* 14698 599
+ 16175 5
* 16174 16176
+ 599 16177
* 1 16176
+ 16179 599
* 16180 14699
+ 16181 5
= 16178 16182
all 16183
s 15280
* 14725 17
+ 16186 5
* 16185 16187
+ 17 16188
* 1 16187
+ 16190 17
* 16191 14726
+ 16192 5
= 16189 16193
all 16194
all 16195
spec 542 267 2161
spec 16196 142 16197
spec 16184 5 16198
spec 16173 1 16199
mp 16164 16165 16200
intro 16201
mp 16030 16159 16202
intro 16203
mp 16033 2161 16204
= 15335 16038
imp 16206 89
all 16207
imp 16208 89
* 13895 1
= 16210 5
imp 16211 89
all 16212
imp 16213 89
+ 777 5
= 16215 13932
imp 16216 89
all 16217
imp 16218 89
imp 16219 89
imp 13931 16220
imp 16221 89
imp 16214 16222
imp 13939 16223
+ 16175 127
* 15972 16225
= 184 13941
imp 16227 89
all 16228
imp 16229 89
+ 13946 17
= 810 16231
imp 16232 89
all 16233
imp 16234 89
imp 16235 89
imp 16230 16236
imp 16237 89
* 13941 1
= 16239 5
imp 16240 89
all 16241
imp 16242 89
+ 810 5
= 16244 16231
imp 16245 89
all 16246
imp 16247 89
imp 16248 89
imp 16230 16249
imp 16250 89
imp 16243 16251
imp 16238 16252
all 16253
= 184 14480
imp 16255 89
all 16256
imp 16257 89
+ 14485 17
= 1885 16259
imp 16260 89
all 16261
imp 16262 89
imp 16263 89
imp 16258 16264
imp 16265 89
* 14480 1
= 16267 5
imp 16268 89
all 16269
imp 16270 89
+ 1885 5
= 16272 16259
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 16258 16277
imp 16278 89
imp 16271 16279
imp 16266 16280
all 16281
all 16282
= 2448 549
imp 16284 89
all 16285
imp 16286 89
imp 16287 89
imp 547 16288
imp 16289 89
+ 2448 5
= 16291 549
imp 16292 89
all 16293
imp 16294 89
imp 16295 89
imp 547 16296
imp 16297 89
imp 561 16298
imp 16290 16299
all 16300
all 16301
all 16302
spec 575 599 2161
spec 16303 282 16304
spec 16283 5 16305
spec 16254 1 16306
spec 16224 16226 16307
mp 615 16308 2161
= 15335 16035
imp 16310 89
all 16311
imp 16312 89
* 876 606
s 16314
* 16315 142
s 16316
= 16210 16317
imp 16318 89
all 16319
imp 16320 89
* 16317 5
= 16210 16322
imp 16323 89
all 16324
imp 16325 89
imp 16321 16326
= 16239 17
imp 16328 89
all 16329
imp 16330 89
= 16239 69
imp 16332 89
all 16333
imp 16334 89
imp 16331 16335
all 16336
spec 352 15969 2161
spec 16337 15972 16338
spec 16327 16225 16339
* 6 606
s 16341
* 16342 1
= 16343 16317
imp 16344 89
all 16345
imp 16346 89
imp 7784 16347
spec 16348 5 2161
mp 598 16349 2161
mp 16313 16340 16350
mp 16209 16309 16351
intro 16352
intro 16353
gen 16354
gen 16355
mp 16050 16205 16356
intro 16357
mp 16053 16059 16358
intro 16359
mp 16021 2161 16360
intro 16361
gen 16362
mp 15980 16003 16363
intro 16364
dne 16365
intro 16366
intro 16367
intro 16368
gen 16369
gen 16370
gen 16371
gen 16372
mp 639 15968 16373
intro 16374
mp 547 2161 2161
intro 16376
intro 16377
mp 555 2161 16378
intro 16379
dne 16380
mp 547 2161 16381
mp 553 2161 2161
intro 16383
intro 16384
mp 555 2161 16385
intro 16386
dne 16387
+ 599 17
= 16389 16004
imp 16390 89
all 16391
imp 16392 89
= 15257 17
imp 16394 89
all 16395
+ 606 127
+ 14731 142
= 16397 16398
imp 16399 89
all 16400
imp 16401 89
* 8 14699
+ 16403 127
= 16389 16404
spec 16400 8 2161
* 18 14726
+ 16407 142
= 2601 16408
* 5 14699
+ 16410 127
refl 599
law 16412
subst 5469 599 16411 2161 16413
* 17 14726
+ 16415 142
+ 16416 1
= 16417 16408
* 14726 5
= 1 16419
refl 15257
law 16421
subst 16420 15257 17 2161 16422
subst 1276 17 15257 16423 5851
+ 16416 16419
= 16425 1
* 1 6822
* 5 6822
+ 283 127
+ 16428 16429
+ 5 16430
+ 3726 16431
+ 16427 16432
+ 1 16433
= 1 16408
= 16408 1
+ 16428 283
+ 5 16437
+ 3726 16438
+ 16427 16439
+ 1 16440
+ 16441 127
* 5 6884
* 17 6884
+ 16444 5842
+ 17 16445
+ 949 16446
+ 16443 16447
+ 5 16448
+ 16449 142
= 16450 1
+ 16440 127
+ 1 16452
+ 16448 142
+ 5 16454
= 16455 8
= 16454 1
+ 16439 127
+ 16427 16458
+ 16447 142
+ 16443 16460
+ 16443 1
= 16461 16462
= 16460 1
+ 16438 127
+ 3726 16465
+ 16446 142
+ 949 16467
+ 949 1
= 16468 16469
= 16467 1
+ 16437 127
+ 5 16472
+ 16445 142
+ 17 16474
= 16475 25
+ 16445 1
+ 5842 1
+ 16444 16478
= 16477 16479
* 599 606
* 127 16481
+ 16482 5
+ 16483 1
+ 16482 8
= 16484 16485
all 16486
spec 23 16428 2161
spec 16487 283 16488
spec 16480 127 16489
refl 16473
law 16491
subst 16476 16472 16430 16490 16492
+ 16446 1
+ 17 16477
= 16494 16495
+ 127 8
= 174 16497
all 16498
spec 23 5 2161
spec 16499 16437 16500
spec 16496 127 16501
subst 16471 16473 16431 16493 16502
refl 16466
law 16504
subst 16470 16465 16431 16503 16505
+ 16447 1
+ 949 16494
= 16507 16508
+ 9145 5
+ 16510 1
+ 9145 8
= 16511 16512
all 16513
spec 23 3726 2161
spec 16514 16438 16515
spec 16509 127 16516
subst 16464 16466 16432 16506 16517
refl 16459
law 16519
subst 16463 16458 16432 16518 16520
+ 16448 1
+ 16443 16507
= 16522 16523
* 17 16481
+ 16525 5
+ 16526 1
+ 16525 8
= 16527 16528
all 16529
spec 23 16427 2161
spec 16530 16439 16531
spec 16524 127 16532
subst 16457 16459 16433 16521 16533
refl 16453
law 16535
subst 16456 16452 16433 16534 16536
+ 16449 1
+ 5 16522
= 16538 16539
spec 23 1 2161
spec 22 16440 16541
spec 16540 127 16542
subst 16451 16453 16434 16537 16543
= 16408 8351
= 16407 1
+ 6822 282
+ 51 16547
* 13 16548
+ 6884 599
+ 51 16550
* 9818 16551
= 16552 1
+ 16427 3726
+ 1 16554
+ 16555 16438
+ 16443 949
+ 5 16557
+ 16558 16446
= 16559 1
+ 16554 16438
+ 1 16561
+ 16557 16446
+ 5 16563
= 16564 8
+ 16557 1
+ 16443 16469
= 16566 16567
spec 16530 3726 16531
spec 16568 16438 16569
refl 16562
law 16571
subst 16565 16561 16440 16570 16572
+ 16558 1
+ 5 16566
= 16574 16575
spec 22 16554 16541
spec 16576 16438 16577
subst 16560 16562 16441 16573 16578
* 1 16548
* 5 16548
+ 16580 16581
* 5 16551
* 17 16551
+ 16583 16584
= 16585 1
+ 16555 16581
+ 16558 16584
= 16588 16574
= 16584 1
* 5 16547
+ 12340 16591
* 17 16550
+ 6592 16593
= 16594 1
+ 5 16591
+ 17 16593
= 16597 25
+ 6884 1
* 17 16599
+ 16444 70
= 16600 16601
* 127 8
+ 163 341
= 16603 16604
all 16605
spec 74 5 2161
spec 16606 6822 16607
spec 16602 282 16608
refl 16596
law 16610
subst 16598 16591 16437 16609 16611
+ 1 16593
= 16594 16613
refl 16592
law 16615
subst 16614 12340 5 3674 16616
subst 16595 16596 16438 16612 16617
* 17 319
+ 6592 70
= 16619 16620
spec 16606 51 16607
spec 16621 16547 16622
subst 16590 16592 16438 16618 16623
refl 16587
law 16625
subst 16589 16581 16438 16624 16626
+ 1 16584
= 16585 16628
= 16583 1
* 1 16547
+ 52 16631
* 5 16550
+ 12340 16633
= 16634 1
+ 1 16631
+ 5 16633
= 16637 8
* 5 16599
+ 16443 59
= 16639 16640
spec 73 6822 12351
spec 16641 282 16642
refl 16636
law 16644
subst 16638 16631 16554 16643 16645
+ 1 16633
= 16634 16647
refl 16632
law 16649
subst 16648 52 1 12344 16650
subst 16635 16636 16555 16646 16651
spec 12350 16547 12352
subst 16630 16632 16555 16652 16653
refl 16582
law 16655
subst 16629 16580 16555 16654 16656
subst 16586 16587 16556 16627 16657
* 9818 1
+ 59 70
= 16659 16660
spec 80 1 2161
spec 79 5 16662
spec 16661 16548 16663
subst 16553 16582 16556 16658 16664
subst 16553 16556 16441 16579 16665
* 13 14699
* 9818 14726
= 16668 16659
= 14726 1
+ 16547 51
+ 16550 51
= 16672 1
+ 51 282
+ 6822 16674
+ 6884 319
+ 51 16599
= 16676 16677
+ 16481 8
+ 16481 1
+ 5 16680
= 16679 16681
all 16682
spec 34 6822 2161
spec 16683 51 16684
spec 16678 282 16685
+ 6822 2217
+ 6884 2172
= 16688 16599
spec 9485 51 9486
refl 16687
law 16691
subst 16689 2217 16674 16690 16692
+ 16550 1
+ 6884 3979
= 16694 16695
+ 16481 5
+ 16697 1
= 16698 16679
all 16699
spec 23 6822 2161
spec 16700 282 16701
spec 16696 51 16702
subst 16673 16687 16675 16693 16703
subst 16673 16675 16548 16686 16704
s 16547
= 1 16672
+ 16547 0
s 16708
+ 16550 0
s 16710
= 16711 208
add0 16547
law 16713
refl 16709
law 16715
subst 16712 16708 16547 16714 16716
addS 16547 0
law 16718
subst 16673 16709 16706 16717 16719
refl 16671
law 16721
subst 16707 16671 16706 16720 16722
= 14726 208
= 14725 1
* 3997 282
* 16674 599
= 16727 1
+ 282 6822
spec 9485 6822 9486
+ 16091 6822
* 51 599
+ 16732 6884
+ 1 6884
= 16733 16734
spec 56 282 2161
refl 16731
law 16737
subst 16735 16091 282 16736 16738
* 16674 1
+ 55 1363
= 16740 16741
spec 10845 142 10846
spec 16742 282 16743
subst 16728 16731 16729 16739 16744
subst 16728 16729 16547 16730 16745
= 14725 3761
= 650 1
= 1 2217
= 2217 1
= 3583 208
add0 142
law 16752
refl 12037
law 16754
subst 16751 12036 142 16753 16755
addS 142 0
law 16757
subst 16750 12037 648 16756 16758
refl 2180
law 16760
subst 16749 2180 648 16759 16761
subst 16748 2180 3997 4012 16762
refl 14698
law 16764
subst 16747 648 3997 16763 16765
subst 16725 16726 16547 16746 16766
refl 14699
law 16768
subst 16724 14698 16547 16767 16769
subst 16670 16706 16671 16723 16770
subst 16670 16671 16548 16705 16771
refl 16667
law 16773
subst 16669 14699 16548 16772 16774
= 16407 14731
refl 16403
law 16777
subst 16776 8 13 9840 16778
subst 16546 16667 16549 16775 16779
subst 16546 16549 16441 16666 16780
refl 16404
law 16782
subst 16545 16403 16441 16781 16783
subst 16436 16442 16434 16544 16784
subst 16435 16404 16434 16785 16783
+ 16431 16555
+ 5842 142
+ 16444 16788
+ 17 16789
+ 16790 16558
= 16791 1
+ 3726 16430
+ 16427 16793
+ 1 16794
+ 5 16795
+ 949 16789
+ 16443 16797
+ 5 16798
+ 17 16799
= 16800 1
+ 5 16794
+ 1 16802
+ 17 16798
+ 5 16804
= 16805 8
= 16804 1
+ 5 16793
+ 16427 16808
+ 17 16797
+ 16443 16810
= 16811 16462
+ 17 16469
+ 949 25
= 16813 16814
+ 5 128
= 16497 16816
all 16817
spec 34 5 2161
spec 16818 3726 16819
spec 16815 16430 16820
refl 16809
law 16822
subst 16812 16808 16432 16821 16823
+ 17 16462
+ 16443 25
= 16825 16826
spec 16818 16427 16819
spec 16827 16793 16828
subst 16807 16809 16433 16824 16829
refl 16803
law 16831
subst 16806 16802 16433 16830 16832
spec 16818 1 16819
spec 32 16794 16834
subst 16801 16803 16434 16833 16835
+ 16430 16555
+ 5 16837
+ 16789 16558
+ 17 16839
= 16840 25
= 16839 1
+ 3726 16429
+ 16427 16843
+ 1 16844
+ 16428 16845
+ 949 16788
+ 16443 16847
+ 5 16848
+ 16444 16849
= 16850 1
+ 16428 16844
+ 1 16852
+ 16444 16848
+ 5 16854
= 16855 8
= 16854 1
+ 16428 16843
+ 16427 16858
+ 16444 16847
+ 16443 16860
= 16861 16462
+ 16444 16469
+ 16444 1
+ 949 16864
= 16863 16865
+ 16482 1
+ 5 16867
= 16485 16868
all 16869
spec 34 16428 2161
spec 16870 3726 16871
spec 16866 16429 16872
refl 16859
law 16874
subst 16862 16858 16793 16873 16875
+ 16444 16462
+ 16443 16864
= 16877 16878
spec 16870 16427 16871
spec 16879 16843 16880
subst 16857 16859 16794 16876 16881
refl 16853
law 16883
subst 16856 16852 16794 16882 16884
+ 16444 8
+ 5 16864
= 16886 16887
spec 16870 1 16871
spec 16888 16844 16889
subst 16851 16853 16795 16885 16890
+ 16429 16555
+ 16428 16892
+ 16788 16558
+ 16444 16894
= 16895 16864
= 16894 1
+ 3726 127
+ 16427 16898
+ 1 16899
+ 283 16900
+ 949 142
+ 16443 16902
+ 5 16903
+ 5842 16904
= 16905 1
+ 283 16899
+ 1 16907
+ 5842 16903
+ 5 16909
= 16910 8
= 16909 1
+ 283 16898
+ 16427 16913
+ 5842 16902
+ 16443 16915
= 16916 16462
+ 5842 16469
+ 949 16478
= 16918 16919
+ 5676 8
+ 5676 1
+ 5 16922
= 16921 16923
all 16924
spec 34 283 2161
spec 16925 3726 16926
spec 16920 127 16927
refl 16914
law 16929
subst 16917 16913 16843 16928 16930
+ 5842 16462
+ 16443 16478
= 16932 16933
spec 16925 16427 16926
spec 16934 16898 16935
subst 16912 16914 16844 16931 16936
refl 16908
law 16938
subst 16911 16907 16844 16937 16939
+ 5842 8
+ 5 16478
= 16941 16942
spec 16925 1 16926
spec 16943 16899 16944
subst 16906 16908 16845 16940 16945
+ 127 16555
+ 283 16947
+ 142 16558
+ 5842 16949
= 16950 16478
= 16949 1
+ 127 16554
+ 1 16953
+ 142 16557
+ 5 16955
= 16956 8
= 16955 1
+ 127 3726
+ 16427 16959
+ 142 949
+ 16443 16961
= 16962 16462
spec 9018 3726 9019
refl 16960
law 16965
subst 16963 16959 16898 16964 16966
+ 142 16462
+ 16443 143
= 16968 16969
+ 282 8
+ 5 2906
= 16971 16972
all 16973
spec 34 127 2161
spec 16974 16427 16975
spec 16970 3726 16976
subst 16958 16960 16899 16967 16977
refl 16954
law 16979
subst 16957 16953 16899 16978 16980
spec 16974 1 16975
spec 4004 16554 16982
subst 16952 16954 16900 16981 16983
refl 16948
law 16985
subst 16951 16947 16900 16984 16986
+ 16788 1
+ 5842 143
= 16988 16989
+ 5676 5
+ 16991 1
= 16992 16921
all 16993
spec 23 283 2161
spec 16994 127 16995
spec 16990 16555 16996
subst 16897 16948 16901 16987 16997
subst 16897 16901 16845 16946 16998
refl 16893
law 17000
subst 16896 16892 16845 16999 17001
+ 16789 1
+ 16444 16988
= 17003 17004
spec 16487 16429 16488
spec 17005 16555 17006
subst 16842 16893 16846 17002 17007
subst 16842 16846 16795 16891 17008
refl 16838
law 17010
subst 16841 16837 16795 17009 17011
+ 16790 1
+ 17 17003
= 17013 17014
spec 16499 16430 16500
spec 17015 16555 17016
subst 16792 16838 16796 17012 17017
subst 16792 16796 16434 16836 17018
+ 16431 15257
+ 16790 16419
= 17021 17013
= 16419 1
* 16548 1
* 16551 5
= 17025 1
* 16547 1
+ 55 17027
* 16550 5
+ 248 17029
= 17030 1
+ 1 17027
+ 5 17029
= 17033 8
= 17029 1
+ 7064 1363
* 6884 5
+ 17037 4669
= 17038 1
+ 16427 1363
+ 16443 4669
= 17041 16462
= 2377 3761
spec 66 282 2161
spec 17043 1 17044
refl 17040
law 17046
subst 17042 1363 3726 17045 17047
= 17038 10137
= 17037 1
* 142 3726
* 282 949
= 17052 1
* 3896 282
* 283 1
* 5 1363
= 17055 17056
spec 85 142 3892
spec 17057 282 17058
* 1396 282
* 1361 599
= 17061 3761
spec 7033 1 7034
refl 17060
law 17064
subst 17062 1396 3896 17063 17065
= 1 17061
spec 12536 1 12537
spec 3909 282 17068
subst 17067 17060 17051 17069 17065
subst 17053 17060 17054 17066 17070
subst 17053 17054 16427 17059 17071
* 282 4669
= 17073 1363
refl 7065
law 17075
subst 17074 1363 3726 17045 17076
* 6884 1
* 282 2377
= 17078 17079
spec 12536 282 12537
spec 17080 1 17081
subst 17050 7065 17051 17077 17082
subst 17050 17051 16427 17072 17083
refl 17036
law 17085
subst 17049 7064 16427 17084 17086
subst 17039 17040 16554 17048 17087
* 16550 1
+ 17078 2377
= 17089 17090
* 16697 1
* 16481 1
+ 17093 59
= 17092 17094
all 17095
spec 80 6822 2161
spec 17096 282 17097
spec 17091 1 17098
subst 17035 17036 16554 17088 17099
refl 17032
law 17101
subst 17034 17027 16554 17100 17102
+ 1 17029
= 17030 17104
refl 17028
law 17106
subst 17105 55 1 11719 17107
subst 17031 17032 16555 17103 17108
* 16551 1
+ 55 17089
= 17110 17111
spec 10845 16547 10846
spec 17112 1 17113
subst 17026 17028 16555 17109 17114
= 16419 64
subst 17116 14699 16548 16772 16422
subst 17023 17024 16555 17115 17117
refl 17020
law 17119
subst 17022 15257 16555 17118 17120
+ 1 16419
= 16425 17122
= 16416 1
= 16416 8351
= 16415 1
= 16415 70
refl 16410
law 17128
subst 17127 14699 16548 16772 17129
subst 17126 16581 16438 16624 17130
refl 16411
law 17132
subst 17125 16410 16438 17131 17133
subst 17124 16465 16431 16503 17134
+ 16411 15257
refl 17136
law 17137
subst 17123 16411 16431 17135 17138
subst 16426 17020 16787 17121 17139
subst 16426 16787 16434 17019 17140
subst 16426 16434 16404 16786 17141
subst 16418 15257 17 16424 17142
subst 16409 16411 599 16414 17143
mp 16405 16406 17144
intro 17145
mp 16402 2161 17146
intro 17147
gen 17148
mp 16396 2161 17149
intro 17150
dne 17151
mp 16393 2161 17152
intro 17153
gen 17154
mp 552 16388 17155
intro 17156
dne 17157
mp 566 16382 17158
intro 17159
intro 17160
intro 17161
gen 17162
gen 17163
gen 17164
gen 17165
gen 17166
mp 576 16375 17167
intro 17168
* 753 1491
+ 127 17170
= 17171 1
* 1 1866
* 17 11233
* 1 17174
+ 17 1631
+ 5 17176
+ 17175 17177
+ 7117 17178
+ 17173 17179
+ 64 17180
* 5 1491
+ 17182 127
* 17183 648
+ 17184 17
= 1 17185
= 17185 1
+ 17175 17176
+ 7117 17188
+ 17173 17189
+ 64 17190
+ 17191 5
* 5 1626
* 127 11281
* 5 17194
+ 127 6529
+ 17195 17196
+ 7037 17197
+ 17193 17198
+ 6557 17199
+ 17200 17
= 17201 1
+ 17190 5
+ 64 17203
+ 17199 17
+ 6557 17205
+ 6557 1
= 17206 17207
= 17205 1
+ 17189 5
+ 17173 17210
+ 17198 17
+ 17193 17212
+ 17193 1
= 17213 17214
= 17212 1
+ 17188 5
+ 7117 17217
+ 17197 17
+ 7037 17219
+ 7037 1
= 17220 17221
= 17219 1
+ 17176 5
+ 17175 17224
+ 17196 17
+ 17195 17226
+ 17195 1
= 17227 17228
= 17226 1
+ 5 1631
+ 17 17231
+ 127 25
+ 17 128
= 17233 17234
spec 4005 5 4006
spec 17235 1631 17236
+ 1631 5
+ 17 17238
+ 6529 17
+ 127 17240
= 17241 128
+ 6529 1
+ 1 6529
= 17243 17244
spec 15 1631 2161
spec 17245 5 17246
refl 17239
law 17248
subst 17242 17238 17231 17247 17249
+ 17196 1
+ 127 17243
= 17251 17252
spec 4022 1631 4023
spec 17253 5 17254
subst 17230 17239 17232 17250 17255
subst 17230 17232 17177 17237 17256
refl 17225
law 17258
subst 17229 17224 17177 17257 17259
+ 17197 1
+ 17195 17251
= 17261 17262
* 142 11378
* 17 17264
+ 17265 5
+ 17266 1
+ 17265 8
= 17267 17268
all 17269
spec 23 17175 2161
spec 17270 17176 17271
spec 17263 5 17272
subst 17223 17225 17178 17260 17273
refl 17218
law 17275
subst 17222 17217 17178 17274 17276
+ 17198 1
+ 7037 17261
= 17278 17279
* 17 6822
+ 17281 5
+ 17282 1
+ 17281 8
= 17283 17284
all 17285
spec 23 7117 2161
spec 17286 17188 17287
spec 17280 5 17288
subst 17216 17218 17179 17277 17289
refl 17211
law 17291
subst 17215 17210 17179 17290 17292
+ 17199 1
+ 17193 17278
= 17294 17295
* 17 884
+ 17297 5
+ 17298 1
+ 17297 8
= 17299 17300
all 17301
spec 23 17173 2161
spec 17302 17189 17303
spec 17296 5 17304
subst 17209 17211 17180 17293 17305
refl 17204
law 17307
subst 17208 17203 17180 17306 17308
+ 17200 1
+ 6557 17294
= 17310 17311
+ 17238 1
+ 1631 8
= 17313 17314
all 17315
spec 23 64 2161
spec 17316 17190 17317
spec 17312 5 17318
subst 17202 17204 17181 17309 17319
= 17185 42
= 17184 1
+ 7117 17
+ 64 17323
* 17324 3962
+ 7037 127
+ 6557 17326
* 17327 3997
= 17328 1
+ 64 17173
+ 17330 17189
+ 6557 17193
+ 17332 1
+ 6557 17214
= 17333 17334
spec 17316 17173 17317
spec 17335 17189 17336
* 64 3962
* 17323 3962
+ 17338 17339
* 6557 3997
* 17326 3997
+ 17341 17342
= 17343 1
+ 17330 17339
+ 17332 17342
= 17346 17333
= 17342 1
+ 7117 17175
+ 17349 17176
+ 7037 17195
+ 17351 1
+ 7037 17228
= 17352 17353
spec 17286 17175 17287
spec 17354 17176 17355
* 7117 3962
* 17 3962
+ 17357 17358
* 7037 3997
* 127 3997
+ 17360 17361
= 17362 1
+ 17349 17358
+ 17351 17361
= 17365 17352
= 17361 1
+ 6592 1631
* 127 51
+ 17369 6529
= 17370 17244
refl 17368
law 17372
subst 17371 6592 17 6593 17373
* 127 319
+ 17369 341
= 17375 17376
* 142 8
+ 1394 1396
= 17378 17379
all 17380
spec 74 17 2161
spec 17381 51 17382
spec 17377 127 17383
subst 17367 17368 17176 17374 17384
refl 17364
law 17386
subst 17366 17358 17176 17385 17387
+ 1 17361
= 17362 17389
= 17360 1
* 7117 51
* 7117 127
+ 17392 17393
* 7037 51
* 7037 142
+ 17395 17396
= 17397 1
+ 7117 17393
+ 7037 17396
= 17400 17221
= 17396 1
* 1631 127
* 1 17403
* 6529 142
* 5 17405
= 17406 59
spec 7177 127 7178
refl 17404
law 17409
subst 17407 17403 17174 17408 17410
* 7037 1
* 5 7175
= 17412 17413
spec 85 1631 3892
spec 17414 127 17415
subst 17402 17404 17175 17411 17416
refl 17399
law 17418
subst 17401 17393 17175 17417 17419
+ 1 17396
= 17397 17421
spec 53 7117 2161
refl 17394
law 17424
subst 17422 17392 7117 17423 17425
subst 17398 17399 17349 17420 17426
* 7037 319
+ 17395 17412
= 17428 17429
* 17281 8
* 17281 5
* 17281 1
+ 17432 17433
= 17431 17434
all 17435
spec 74 7117 2161
spec 17436 51 17437
spec 17430 127 17438
subst 17391 17394 17349 17427 17439
refl 17359
law 17441
subst 17390 17357 17349 17440 17442
subst 17363 17364 17350 17388 17443
* 17326 1
+ 17412 341
= 17445 17446
* 17282 1
+ 17433 59
= 17448 17449
all 17450
spec 80 7117 2161
spec 17451 17 17452
spec 17447 3962 17453
subst 17348 17359 17350 17444 17454
subst 17348 17350 17189 17356 17455
refl 17345
law 17457
subst 17347 17339 17189 17456 17458
+ 1 17342
= 17343 17460
= 17341 1
* 64 51
* 64 127
+ 17463 17464
* 6557 51
* 6557 142
+ 17466 17467
= 17468 1
+ 64 17464
+ 6557 17467
= 17471 17207
* 6557 1
* 5 70
= 17473 17474
spec 85 5 3892
spec 17475 127 17476
refl 17470
law 17478
subst 17472 17464 17173 17477 17479
+ 1 17467
= 17468 17481
spec 53 64 2161
refl 17465
law 17484
subst 17482 17463 64 17483 17485
subst 17469 17470 17330 17480 17486
* 6557 319
+ 17466 17473
= 17488 17489
* 1631 8
* 1631 5
+ 17492 7147
= 17491 17493
all 17494
spec 74 64 2161
spec 17495 51 17496
spec 17490 127 17497
subst 17462 17465 17330 17487 17498
refl 17340
law 17500
subst 17461 17338 17330 17499 17501
subst 17344 17345 17331 17459 17502
* 17327 1
+ 17473 17445
= 17504 17505
* 17238 1
+ 7147 59
= 17507 17508
all 17509
spec 80 64 2161
spec 17510 17323 17511
spec 17506 3962 17512
subst 17329 17340 17331 17503 17513
subst 17329 17331 17191 17337 17514
* 17324 386
* 17327 648
= 17517 17504
refl 17516
law 17519
subst 17518 386 3962 12048 17520
* 1 648
= 17184 17522
= 17183 1
+ 64 7117
+ 17525 17
+ 6557 7037
+ 17527 1
+ 6557 17221
= 17528 17529
spec 17316 7117 17317
spec 17530 17 17531
= 17183 2601
= 17182 1
* 1 17231
* 5 25
+ 6557 59
= 17536 17537
spec 73 5 12351
spec 17538 1631 17539
= 17182 59
= 1491 1
= 1491 42
refl 532
law 17544
subst 17543 436 1631 7126 17545
subst 17542 17238 17231 17247 17546
refl 535
law 17548
subst 17541 532 17231 17547 17549
subst 17534 17535 17525 17540 17550
refl 536
law 17552
subst 17533 535 17525 17551 17553
subst 17524 17526 17324 17532 17554
refl 537
law 17556
subst 17523 536 17324 17555 17557
subst 17322 17516 17325 17521 17558
subst 17322 17325 17191 17515 17559
refl 538
law 17561
subst 17321 537 17191 17560 17562
subst 17187 17192 17181 17320 17563
subst 17186 538 17181 17564 17562
+ 17175 17231
+ 7117 17566
+ 17173 17567
+ 64 17568
+ 17 17569
+ 17 6529
+ 17195 17571
+ 7037 17572
+ 17193 17573
+ 6557 17574
+ 127 17575
= 17576 1
+ 17 17568
+ 64 17578
+ 127 17574
+ 6557 17580
= 17581 17207
= 17580 1
+ 17 17567
+ 17173 17584
+ 127 17573
+ 17193 17586
= 17587 17214
= 17586 1
+ 17 17566
+ 7117 17590
+ 127 17572
+ 7037 17592
= 17593 17221
= 17592 1
+ 17175 17232
+ 127 17571
+ 17195 17597
= 17598 17228
refl 17596
law 17600
subst 17599 17232 17177 17237 17601
+ 127 17228
+ 17195 128
= 17603 17604
spec 4005 17175 4006
spec 17605 17231 17606
subst 17595 17596 17178 17602 17607
refl 17591
law 17609
subst 17594 17590 17178 17608 17610
+ 127 17221
+ 7037 128
= 17612 17613
spec 4005 7117 4006
spec 17614 17566 17615
subst 17589 17591 17179 17611 17616
refl 17585
law 17618
subst 17588 17584 17179 17617 17619
+ 127 17214
+ 17193 128
= 17621 17622
spec 4005 17173 4006
spec 17623 17567 17624
subst 17583 17585 17180 17620 17625
refl 17579
law 17627
subst 17582 17578 17180 17626 17628
+ 127 17207
+ 6557 128
= 17630 17631
spec 4005 64 4006
spec 17632 17568 17633
subst 17577 17579 17181 17629 17634
= 17171 128
= 17170 1
+ 1 1788
+ 51 17638
* 17639 17231
+ 5 3888
+ 51 17641
* 17642 17571
= 17643 1
+ 17173 17349
+ 64 17645
+ 17231 17646
+ 17193 17351
+ 6557 17648
+ 17571 17649
= 17650 1
+ 17175 1631
+ 7117 17652
+ 17173 17653
+ 64 17654
+ 5 17655
+ 17195 6529
+ 7037 17657
+ 17193 17658
+ 6557 17659
+ 17 17660
= 17661 1
+ 5 17654
+ 64 17663
+ 17 17659
+ 6557 17665
= 17666 17207
= 17665 1
+ 5 17653
+ 17173 17669
+ 17 17658
+ 17193 17671
= 17672 17214
= 17671 1
+ 5 17652
+ 7117 17675
+ 17 17657
+ 7037 17677
= 17678 17221
+ 17 17228
+ 17195 25
= 17680 17681
spec 16818 17175 16819
spec 17682 1631 17683
refl 17676
law 17685
subst 17679 17675 17566 17684 17686
+ 17 17221
+ 7037 25
= 17688 17689
spec 16818 7117 16819
spec 17690 17652 17691
subst 17674 17676 17567 17687 17692
refl 17670
law 17694
subst 17673 17669 17567 17693 17695
+ 17 17214
+ 17193 25
= 17697 17698
spec 16818 17173 16819
spec 17699 17653 17700
subst 17668 17670 17568 17696 17701
refl 17664
law 17703
subst 17667 17663 17568 17702 17704
+ 17 17207
+ 6557 25
= 17706 17707
spec 16818 64 16819
spec 17708 17654 17709
subst 17662 17664 17569 17705 17710
+ 1631 17646
+ 5 17712
+ 6529 17649
+ 17 17714
= 17715 25
= 17714 1
+ 1631 17645
+ 64 17718
+ 6529 17648
+ 6557 17720
= 17721 17207
= 17720 1
+ 1631 17349
+ 17173 17724
+ 6529 17351
+ 17193 17726
= 17727 17214
= 17726 1
+ 1631 17175
+ 7117 17730
+ 6529 17195
+ 7037 17732
= 17733 17221
spec 17245 17175 17246
refl 17731
law 17736
subst 17734 17730 17652 17735 17737
+ 6529 17221
+ 7037 17243
= 17739 17740
+ 6822 8
+ 6822 1
+ 5 17743
= 17742 17744
all 17745
spec 34 1631 2161
spec 17746 7117 17747
spec 17741 17175 17748
subst 17729 17731 17653 17738 17749
refl 17725
law 17751
subst 17728 17724 17653 17750 17752
+ 6529 17214
+ 17193 17243
= 17754 17755
spec 17746 17173 17747
spec 17756 17349 17757
subst 17723 17725 17654 17753 17758
refl 17719
law 17760
subst 17722 17718 17654 17759 17761
+ 6529 17207
+ 6557 17243
= 17763 17764
spec 17746 64 17747
spec 17765 17645 17766
subst 17717 17719 17655 17762 17767
refl 17713
law 17769
subst 17716 17712 17655 17768 17770
+ 17571 1
+ 17 17243
= 17772 17773
spec 16499 1631 16500
spec 17774 17646 17775
subst 17651 17713 17656 17771 17776
subst 17651 17656 17569 17711 17777
* 51 17231
* 17638 17231
+ 17779 17780
* 51 17571
* 17641 17571
+ 17782 17783
= 17784 1
+ 17231 17780
+ 17571 17783
= 17787 17772
= 17783 1
+ 17173 17175
+ 17525 17790
+ 17193 17195
+ 17527 17792
= 17793 1
+ 7117 17790
+ 64 17795
+ 7037 17792
+ 6557 17797
= 17798 17207
+ 7037 17214
+ 17193 17221
= 17800 17801
+ 17281 1
+ 5 17803
= 17284 17804
all 17805
spec 34 7117 2161
spec 17806 17173 17807
spec 17802 17175 17808
refl 17796
law 17810
subst 17799 17795 17645 17809 17811
spec 17530 17790 17531
subst 17794 17796 17646 17812 17813
* 1788 17231
+ 17535 17815
* 5 17571
* 3888 17571
+ 17817 17818
= 17819 1
+ 17525 17815
+ 17527 17818
= 17822 17528
= 17818 1
* 1788 5
* 1788 1631
+ 17825 17826
* 3888 17
* 3888 6529
+ 17828 17829
= 17830 1
+ 17173 17826
+ 17193 17829
= 17833 17214
= 17829 1
* 127 1631
* 1 17836
* 142 6529
* 5 17838
= 17839 59
= 17838 1
* 436 127
* 1490 142
= 17843 3896
refl 17842
law 17845
subst 17844 436 1631 7126 17846
= 1 17843
* 142 341
= 7104 17849
spec 3910 17 3911
spec 17850 127 17851
subst 17848 17842 17836 17852 17846
subst 17841 17842 17403 17847 17853
subst 17841 17403 17174 17408 17854
refl 17837
law 17856
subst 17840 17836 17174 17855 17857
spec 3891 1631 3893
subst 17835 17837 17175 17858 17859
refl 17832
law 17861
subst 17834 17826 17175 17860 17862
+ 1 17829
= 17830 17864
= 17828 1
* 1 163
* 5 161
= 17868 59
refl 17867
law 17870
subst 17869 163 1866 4969 17871
spec 3891 5 3893
subst 17866 17867 17173 17872 17873
refl 17827
law 17875
subst 17865 17825 17173 17874 17876
subst 17831 17832 17790 17863 17877
* 3888 25
+ 17828 3889
= 17879 17880
* 1621 8
* 1621 5
* 1621 1
+ 17883 17884
= 17882 17885
all 17886
spec 74 1788 2161
spec 17887 5 17888
spec 17881 1631 17889
subst 17824 17827 17790 17878 17890
refl 17821
law 17892
subst 17823 17815 17790 17891 17893
+ 1 17818
= 17819 17895
refl 17816
law 17897
subst 17896 17535 17525 17540 17898
subst 17820 17821 17791 17894 17899
* 17641 1
+ 59 3889
= 17901 17902
spec 79 1788 16662
spec 17903 17231 17904
subst 17789 17816 17791 17900 17905
subst 17789 17791 17646 17814 17906
refl 17786
law 17908
subst 17788 17780 17646 17907 17909
+ 1 17783
= 17784 17911
= 17782 1
* 51 1631
+ 248 17914
* 51 6529
+ 6040 17916
= 17917 1
+ 5 17914
+ 17 17916
= 17920 25
spec 56 1631 2161
refl 17919
law 17923
subst 17921 17914 1631 17922 17924
+ 1 17916
= 17917 17926
refl 17915
law 17928
subst 17927 248 5 12020 17929
subst 17918 17919 17231 17925 17930
* 51 25
+ 6040 55
= 17932 17933
spec 10825 5 10826
spec 17934 1631 17935
subst 17913 17915 17231 17931 17936
refl 17781
law 17938
subst 17912 17779 17231 17937 17939
subst 17785 17786 17647 17910 17940
* 17642 1
+ 55 17901
= 17942 17943
spec 10845 17638 10846
spec 17944 17231 17945
subst 17644 17781 17647 17941 17946
subst 17644 17647 17569 17778 17947
* 17639 532
* 17642 1491
= 17950 17942
refl 17949
law 17952
subst 17951 532 17231 17547 17953
* 1 1491
= 17170 17955
= 753 1
+ 17638 51
+ 17641 51
= 17959 1
+ 51 1788
+ 1 17961
+ 5 319
= 17963 10793
spec 34 1 2161
spec 33 51 17965
spec 17964 1788 17966
+ 1788 51
+ 1 17968
+ 3888 51
+ 5 17970
= 17971 8
+ 3888 1
+ 1 3888
= 17973 17974
spec 15 1788 2161
spec 17975 51 17976
refl 17969
law 17978
subst 17972 17968 17961 17977 17979
+ 17641 1
+ 5 17973
= 17981 17982
spec 22 1788 16541
spec 17983 51 17984
subst 17960 17969 17962 17980 17985
subst 17960 17962 17639 17967 17986
s 17638
= 1 17959
+ 17638 0
s 17990
+ 17641 0
s 17992
= 17993 208
add0 17638
law 17995
refl 17991
law 17997
subst 17994 17990 17638 17996 17998
addS 17638 0
law 18000
subst 17960 17991 17988 17999 18001
refl 17958
law 18003
subst 17989 17958 17988 18002 18004
= 753 208
= 655 1
* 3962 1
* 3997 5
= 18009 1
+ 55 341
+ 248 1394
= 18012 1
+ 1 341
+ 5 1394
= 18015 8
refl 18014
law 18017
subst 18016 341 1788 3899 18018
+ 1 1394
= 18012 18020
refl 18011
law 18022
subst 18021 55 1 11719 18023
subst 18013 18014 17638 18019 18024
spec 12027 1 12028
subst 18010 18011 17638 18025 18026
= 655 64
refl 391
law 18029
subst 18028 386 3962 12048 18030
subst 18007 18008 17638 18027 18031
refl 531
law 18033
subst 18006 391 17638 18032 18034
subst 17957 17988 17958 18005 18035
subst 17957 17958 17639 17987 18036
refl 533
law 18038
subst 17956 531 17639 18037 18039
subst 17637 17949 17640 17954 18040
subst 17637 17640 17569 17948 18041
refl 534
law 18043
subst 17636 533 17569 18042 18044
subst 17172 17570 17181 17635 18045
subst 17172 17181 538 17565 18046
gen 18047
gen 18048
gen 18049
gen 18050
mp 543 17169 18051
intro 18052
imp 510 15976
all 18054
imp 18055 89
all 18056
imp 18057 89
imp 219 18058
all 18059
spec 18059 1 2161
mp 107 18061 11778
intro 18062
imp 390 15976
all 18064
imp 18065 89
all 18066
imp 18067 89
imp 466 18068
imp 18059 18069
all 18070
imp 10533 521
all 18072
imp 18073 89
all 18074
imp 18075 89
imp 112 18076
ind 18059
s 8244
* 18079 1
* 268 0
s 18081
= 18080 18082
imp 18083 89
all 18084
imp 18085 89
imp 10533 18086
all 18087
spec 18074 0 2161
mp 18088 18089 10548
intro 18090
intro 18091
mp 18077 18078 18092
spec 15216 5 15217
mp 117 18094 15219
mp 466 18095 2161
mp 219 2161 18096
* 14726 17
s 18098
= 15986 18099
imp 18100 89
all 18101
imp 18102 89
imp 7316 18103
all 18104
imp 18105 89
all 18106
imp 18107 89
* 471 5
= 18109 16174
imp 18110 89
all 18111
imp 18112 89
imp 18113 89
all 18114
* 601 5
= 18116 16185
imp 18117 89
all 18118
imp 18119 89
imp 18120 89
all 18121
imp 18122 89
imp 1458 18123
imp 11397 18124
imp 14724 18125
imp 7383 18126
imp 2681 2500
imp 332 18128
all 18129
* 772 5
s 16210
= 18131 18132
imp 18133 89
all 18134
imp 18135 89
imp 18136 89
all 18137
imp 18138 89
imp 466 18139
imp 2795 18140
imp 18130 18141
imp 7412 18142
all 18143
imp 451 5468
imp 332 18145
all 18146
* 805 5
* 14015 1
s 18149
= 18148 18150
imp 18151 89
all 18152
imp 18153 89
imp 18154 89
all 18155
imp 18156 89
imp 466 18157
imp 462 18158
imp 18147 18159
imp 7450 18160
all 18161
all 18162
spec 487 127 2161
spec 18163 17 18164
spec 18144 17 18165
spec 18127 5 18166
mp 447 18167 2161
mp 458 18168 2161
mp 7210 18169 11427
mp 827 18170 2161
* 16315 17
s 18172
= 16343 18173
imp 18174 89
all 18175
imp 18176 89
imp 10392 18177
all 18178
imp 18179 89
all 18180
imp 18181 89
= 7 876
imp 18183 89
all 18184
imp 18185 89
* 14971 1
* 15002 17
s 18188
= 18187 18189
imp 18190 89
all 18191
imp 18192 89
imp 18186 18193
all 18194
imp 18195 89
all 18196
imp 18197 89
* 142 18173
+ 18199 17
* 16315 18200
s 18201
= 16343 18202
imp 18203 89
all 18204
imp 18205 89
imp 10392 18206
all 18207
* 17 16174
+ 18209 1
spec 18196 18210 2161
* 805 1
= 18212 5
imp 18213 89
all 18214
imp 18215 89
s 16419
* 16035 18217
* 127 18217
+ 18219 5
* 14726 18220
s 18221
= 1 18202
* 16315 1
s 18224
* 142 18225
+ 18226 1
* 16315 18227
s 18228
* 16317 18225
= 18229 18230
* 15002 1
s 18232
* 5 18233
+ 18234 1
* 15002 18235
s 18236
* 15002 5
s 18238
* 18239 18233
= 18237 18240
all 18241
spec 498 14726 2161
spec 18242 127 18243
spec 18231 5 18244
refl 18222
law 18246
subst 18223 18222 18218 18245 18247
imp 2138 89
* 16317 18173
= 16343 18250
imp 18251 89
all 18252
imp 18253 89
* 15002 282
s 18255
= 18212 18256
imp 18257 89
all 18258
imp 18259 89
* 18256 5
= 18212 18261
imp 18262 89
all 18263
imp 18264 89
imp 18260 18265
= 16267 17
imp 18267 89
all 18268
imp 18269 89
= 16267 69
imp 18271 89
all 18272
imp 18273 89
imp 18270 18274
all 18275
* 208 599
s 18277
spec 352 18278 2161
spec 18276 16035 18279
spec 18266 18217 18280
= 18187 18256
imp 18282 89
all 18283
imp 18284 89
imp 7784 18285
spec 18286 1 2161
spec 224 142 12593
spec 354 142 7317
mp 10392 18289 2161
mp 2447 18288 18290
mp 18249 18291 2161
mp 1499 18287 18292
mp 16347 18281 18293
mp 18254 2161 18294
intro 18295
* 15002 127
s 18297
* 18256 18298
= 18187 18299
imp 18300 89
all 18301
imp 18302 89
subst 1000 1 142 2161 3672
* 876 777
s 18305
* 18306 1
= 18307 5
imp 18308 89
all 18309
imp 18310 89
* 18217 16035
= 1 18250
* 16317 1
* 1 16317
= 18314 18315
spec 66 16035 2161
spec 18316 18217 18317
refl 18218
law 18319
subst 18313 18218 18312 18318 18320
* 13985 1
= 18322 18173
imp 18323 89
all 18324
imp 18325 89
= 18307 18298
imp 18327 89
all 18328
imp 18329 89
* 18298 5
= 18307 18331
imp 18332 89
all 18333
imp 18334 89
imp 18330 18335
* 1830 810
s 18337
* 18338 1
= 18339 17
imp 18340 89
all 18341
imp 18342 89
= 18339 69
imp 18344 89
all 18345
imp 18346 89
imp 18343 18347
all 18348
spec 352 13956 2161
spec 18349 18217 18350
spec 18336 16035 18351
* 13956 17
= 18353 18217
spec 18324 17 2161
mp 18354 18355 2161
intro 18356
mp 18326 18352 18357
subst 18311 18312 18218 18321 18358
subst 18303 142 1 18304 18359
mp 18254 2161 18360
intro 18361
mp 18249 18296 18362
intro 18363
dne 18364
subst 18216 18218 18222 18248 18365
intro 18366
gen 18367
mp 18208 18211 18368
intro 18369
mp 18198 2161 18370
intro 18371
gen 18372
mp 18112 2161 18373
intro 18374
dne 18375
mp 18182 2161 18376
intro 18377
gen 18378
mp 18115 18171 18379
intro 18380
dne 18381
mp 18108 2161 18382
intro 18383
gen 18384
mp 18057 18097 18385
intro 18386
dne 18387
intro 18388
intro 18389
gen 18390
mp 18071 18093 18391
mp 18060 18063 18392
intro 18393
intro 18394
gen 18395
gen 18396
mp 530 18053 18397
intro 18398
* 17 11826
+ 18400 5
* 127 18401
s 18402
= 18403 1
* 5 1163
* 1 18405
+ 4938 6557
+ 18406 18407
+ 51 18408
s 436
* 18410 11826
= 1 18411
= 18411 1
+ 51 6557
+ 51 4938
* 18414 18415
+ 51 1631
* 18417 11860
= 18418 1
+ 18406 6557
+ 18415 18420
* 5 17174
+ 18422 1631
+ 11860 18423
= 18424 1
+ 4938 18420
+ 51 18426
+ 1866 18423
+ 51 18428
= 18429 319
+ 18422 1
+ 1866 18431
+ 1866 1
+ 18422 18433
= 18432 18434
+ 1626 8
+ 5 11864
= 18436 18437
all 18438
spec 34 4938 2161
spec 18439 18406 18440
spec 18435 6557 18441
refl 18427
law 18443
subst 18430 18426 18408 18442 18444
+ 11860 1
+ 51 18433
= 18446 18447
spec 10795 4938 10796
spec 18448 18420 18449
subst 18425 18427 18409 18445 18450
* 51 18415
* 6557 18415
+ 18452 18453
* 51 11860
* 1631 11860
+ 18455 18456
= 18457 1
+ 18415 18453
+ 11860 18456
= 18460 18446
= 18456 1
+ 6557 18406
+ 1631 1
+ 1 1631
= 18464 18465
spec 15 6557 2161
spec 18466 18406 18467
* 6557 4938
+ 17466 18469
* 1631 51
* 1631 1866
+ 18471 18472
= 18473 1
+ 6557 18469
+ 1631 18472
= 18476 18464
= 18472 1
* 1 1163
* 5 18479
* 5 11233
* 17 18481
= 18482 1
* 64 1163
spec 17475 1163 17476
* 59 1163
* 69 11233
* 1 11233
= 18487 18488
refl 18486
law 18490
subst 18489 59 64 6474 18491
= 1 18487
spec 4962 1 4963
spec 84 1163 18494
subst 18493 18486 18480 18495 18491
subst 18483 18486 18484 18492 18496
subst 18483 18484 18406 18485 18497
* 17 4938
* 5 18499
* 127 1866
* 17 18501
= 18502 70
= 18501 1
* 4938 17
spec 7154 17 7155
* 70 17
* 163 127
= 18508 1788
refl 18507
law 18510
subst 18509 70 4938 6679 18511
= 1 18508
spec 4961 17 7165
subst 18513 18507 18499 18514 18511
subst 18504 18507 18505 18512 18515
subst 18504 18505 18479 18506 18516
refl 18500
law 18518
subst 18503 18499 18479 18517 18519
spec 9149 4938 9150
subst 18478 18500 18480 18520 18521
subst 18478 18480 18406 18498 18522
refl 18475
law 18524
subst 18477 18469 18406 18523 18525
+ 1 18472
= 18473 18527
spec 53 6557 2161
refl 18470
law 18530
subst 18528 17466 6557 18529 18531
subst 18474 18475 18463 18526 18532
* 1631 319
+ 18471 7147
= 18534 18535
* 6529 8
+ 7039 7175
= 18537 18538
all 18539
spec 74 6557 2161
spec 18540 51 18541
spec 18536 4938 18542
subst 18462 18470 18463 18533 18543
subst 18462 18463 18420 18468 18544
refl 18459
law 18546
subst 18461 18453 18420 18545 18547
+ 1 18456
= 18457 18549
= 18455 1
* 51 4938
+ 1054 18552
* 51 1866
+ 1054 18554
= 18555 1
+ 51 18552
+ 51 18554
= 18558 319
spec 56 4938 2161
refl 18557
law 18561
subst 18559 18552 4938 18560 18562
+ 1 18554
= 18555 18564
refl 18553
law 18566
subst 18565 1054 51 10809 18567
subst 18556 18557 18415 18563 18568
spec 10821 4938 10827
subst 18551 18553 18415 18569 18570
refl 18454
law 18572
subst 18550 18452 18415 18571 18573
subst 18458 18459 18421 18548 18574
* 18417 1
+ 55 7147
= 18576 18577
spec 10845 6557 10846
spec 18578 18415 18579
subst 18419 18454 18421 18575 18580
subst 18419 18421 18409 18451 18581
* 18414 489
* 18417 11826
= 18584 18576
= 11826 1
+ 4938 51
+ 1 1866
= 18433 18588
spec 15 4938 2161
spec 18589 51 18590
s 4938
= 1 11863
= 11863 1
+ 4938 0
s 18595
= 11880 208
add0 4938
law 18598
refl 18596
law 18600
subst 18597 18595 4938 18599 18601
addS 4938 0
law 18603
subst 18594 18596 18592 18602 18604
refl 18587
law 18606
subst 18593 18587 18592 18605 18607
= 11826 208
refl 489
law 18610
subst 18609 70 4938 6679 18611
subst 18586 18592 18587 18608 18612
subst 18586 18587 18415 18591 18613
refl 18583
law 18615
subst 18585 489 18415 18614 18616
* 1 11826
= 18411 18618
= 18410 1
+ 6557 51
spec 18466 51 18467
s 6557
+ 1631 51
= 1 18624
= 18624 1
+ 6557 0
s 18627
+ 1631 0
s 18629
= 18630 208
add0 6557
law 18632
refl 18628
law 18634
subst 18631 18627 6557 18633 18635
addS 6557 0
law 18637
subst 18626 18628 18623 18636 18638
refl 18621
law 18640
subst 18625 18621 18623 18639 18641
= 18410 208
refl 494
law 18644
subst 18643 69 6557 6560 18645
subst 18620 18623 18621 18642 18646
subst 18620 18621 18414 18622 18647
refl 495
law 18649
subst 18619 494 18414 18648 18650
subst 18413 18583 18416 18617 18651
subst 18413 18416 18409 18582 18652
subst 18412 495 18409 18653 18650
+ 18408 51
+ 1866 1631
+ 18422 18656
+ 18657 51
= 18658 1
+ 51 18407
+ 18406 18660
+ 18422 319
+ 51 18431
= 18662 18663
* 17 17194
+ 18665 8
+ 18665 1
+ 5 18667
= 18666 18668
all 18669
spec 34 18406 2161
spec 18670 51 18671
spec 18664 18407 18672
+ 18407 51
+ 18406 18674
+ 18656 51
+ 18422 18676
= 18677 18431
= 18676 1
+ 4938 18414
+ 1866 319
= 18681 18447
spec 18439 51 18440
spec 18682 6557 18683
+ 4938 18621
+ 1866 18624
= 18686 18433
refl 18685
law 18688
subst 18687 18621 18414 18622 18689
+ 18656 1
+ 1866 18464
= 18691 18692
+ 1626 5
+ 18694 1
= 18695 18436
all 18696
spec 23 4938 2161
spec 18697 6557 18698
spec 18693 51 18699
subst 18679 18685 18680 18690 18700
subst 18679 18680 18660 18684 18701
refl 18675
law 18703
subst 18678 18674 18660 18702 18704
+ 18657 1
+ 18422 18691
= 18706 18707
+ 18665 5
+ 18709 1
= 18710 18666
all 18711
spec 23 18406 2161
spec 18712 18407 18713
spec 18708 51 18714
subst 18659 18675 18661 18705 18715
subst 18659 18661 18409 18673 18716
s 18408
= 1 18658
+ 18408 0
s 18720
+ 18657 0
s 18722
= 18723 208
add0 18408
law 18725
refl 18721
law 18727
subst 18724 18720 18408 18726 18728
addS 18408 0
law 18730
subst 18659 18721 18718 18729 18731
refl 18655
law 18733
subst 18719 18655 18718 18732 18734
= 18403 208
= 18402 1
* 1 6557
+ 18738 5
+ 1 18739
* 17 18740
* 5 1631
+ 18742 17
+ 5 18743
* 127 18744
= 18745 1
* 17 18739
+ 70 18747
* 127 18743
+ 163 18749
= 18750 1
+ 4938 18747
+ 1866 18749
= 18753 18433
= 18749 1
* 17 18738
+ 18756 69
* 127 18742
+ 18758 436
= 18759 1
+ 18406 69
+ 18422 436
= 18762 18431
refl 18761
law 18764
subst 18763 69 6557 6560 18765
+ 1 436
= 18759 18767
= 18758 1
* 17 6557
* 1 18770
* 5 17836
= 18772 59
= 17836 1
* 6557 17
spec 9149 17 9150
* 69 17
= 17842 1788
refl 18777
law 18779
subst 18778 69 6557 6560 18780
= 1 17842
spec 9159 17 9160
subst 18782 18777 18770 18783 18780
subst 18774 18777 18775 18781 18784
subst 18774 18775 18405 18776 18785
refl 18771
law 18787
subst 18773 18770 18405 18786 18788
* 4938 6557
spec 7154 6557 7155
* 70 6557
* 163 1631
= 18793 7117
refl 18792
law 18795
subst 18794 70 4938 6679 18796
= 1 18793
spec 4961 6557 7165
subst 18798 18792 18756 18799 18796
subst 18769 18792 18790 18797 18800
subst 18769 18790 18771 18791 18801
subst 18769 18771 18406 18789 18802
refl 18757
law 18804
subst 18768 18756 18406 18803 18805
subst 18760 18761 18420 18766 18806
+ 18742 1
* 127 18808
+ 18758 341
= 18809 18810
spec 17381 18738 17382
spec 18811 5 18812
subst 18755 18757 18420 18807 18813
refl 18752
law 18815
subst 18754 18747 18420 18814 18816
+ 1 18749
= 18750 18818
refl 18748
law 18820
subst 18819 70 4938 6679 18821
subst 18751 18752 18426 18817 18822
spec 17381 1 17382
spec 16605 18739 18824
subst 18746 18748 18426 18823 18825
subst 18746 18426 18408 18442 18826
= 18402 341
= 18401 1
+ 18739 1
+ 18743 5
= 18831 1
+ 18738 13
+ 18742 8
+ 5 18808
= 18834 18835
* 17 6529
+ 18837 8
+ 18837 1
+ 5 18839
= 18838 18840
all 18841
spec 34 18738 2161
spec 18842 1 18843
spec 18836 5 18844
+ 18738 8
+ 18742 18
= 18847 18808
refl 18846
law 18849
subst 18848 8 13 9840 18850
+ 18743 1
+ 18742 25
= 18852 18853
+ 18837 5
+ 18855 1
= 18856 18838
all 18857
spec 23 18738 2161
spec 18858 5 18859
spec 18854 1 18860
subst 18832 18846 18833 18851 18861
subst 18832 18833 18740 18845 18862
= 18401 13
= 18400 1
* 5 18415
* 17 11860
= 18867 1
+ 5 18738
spec 2287 18738 2288
* 5 4938
+ 12340 18871
* 17 1866
+ 6592 18873
= 18874 1
+ 5 18871
+ 17 18873
= 18877 25
= 18873 1
* 64 17
spec 17475 17 17476
* 59 17
* 69 127
= 18883 1788
refl 18882
law 18885
subst 18884 59 64 6474 18886
= 1 18883
spec 84 17 18494
subst 18888 18882 18871 18889 18886
subst 18879 18882 18880 18887 18890
subst 18879 18880 18738 18881 18891
refl 18876
law 18893
subst 18878 18871 18738 18892 18894
+ 1 18873
= 18874 18896
refl 18872
law 18898
subst 18897 12340 5 3674 18899
subst 18875 18876 18869 18895 18900
spec 16621 4938 16622
subst 18868 18872 18869 18901 18902
subst 18868 18869 18739 18870 18903
= 18400 70
refl 490
law 18906
subst 18905 489 18415 18614 18907
subst 18865 18866 18739 18904 18908
refl 491
law 18910
subst 18864 490 18739 18909 18911
subst 18829 18830 18740 18863 18912
refl 492
law 18914
subst 18828 491 18740 18913 18915
subst 18737 18741 18408 18827 18916
refl 493
law 18918
subst 18736 492 18408 18917 18919
subst 18404 18718 18655 18735 18920
subst 18404 18655 18409 18717 18921
subst 18404 18409 495 18654 18922
gen 18923
gen 18924
gen 18925
mp 499 18399 18926
intro 18927
* 13342 5
* 13956 1
s 18930
= 18929 18931
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
all 18936
imp 18937 89
= 58 282
imp 18939 89
all 18940
spec 14723 208 2161
spec 323 1 2161
mp 323 18942 18943
spec 7324 127 7329
+ 208 5
= 18946 17
spec 508 5 2161
+ 6 17
= 18949 1
+ 51 13
+ 183 5
= 1 18952
= 18952 1
+ 2598 5
= 18955 1
+ 51 18
= 18957 319
refl 10793
law 18959
subst 18958 8 13 9840 18960
+ 2598 1
+ 51 25
= 18962 18963
spec 10795 5 10796
spec 18964 1 18965
subst 18956 10793 18951 18961 18966
= 18952 13
refl 7
law 18969
subst 18968 6 2284 2308 18970
subst 18954 10792 18951 18967 18971
subst 18953 7 18951 18972 18970
+ 319 5
spec 10794 5 12327
= 18949 42
refl 18946
law 18977
subst 18976 208 319 11726 18978
subst 18950 18974 18951 18975 18979
subst 18950 18951 7 18973 18980
subst 18950 7 17 2161 18981
mp 18947 18948 18982
intro 18983
mp 510 18945 18984
mp 11300 18985 2161
mp 1458 18944 18986
* 14861 5
s 18322
= 18988 18989
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
* 13342 1
* 13341 13341
* 13341 18998
s 18999
= 18997 19000
imp 19001 89
all 19002
= 319 13341
imp 19004 89
all 19005
imp 19006 89
spec 434 467 2161
= 319 655
imp 19009 89
all 19010
imp 19011 89
imp 332 19012
imp 8191 19013
spec 339 183 2161
spec 19014 282 19015
mp 8187 19016 16152
mp 7412 19017 2161
mp 19007 19008 19018
* 650 777
s 19020
* 19021 5
s 18307
= 19022 19023
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
all 19028
imp 19029 89
* 648 14860
* 11564 19031
+ 19032 5
* 14861 19033
= 19034 18989
imp 19035 89
all 19036
imp 19037 89
* 386 13341
* 2255 19039
+ 19040 1
spec 19028 19041 2161
* 13342 19041
* 13956 19040
s 19044
= 19043 19045
spec 19036 19040 2161
= 19034 1
* 13342 19040
+ 19049 18997
* 14861 19032
+ 19051 18988
= 19052 1
+ 19049 19000
* 14860 14860
* 14860 19055
s 19056
+ 19051 19057
= 19058 1
* 600 19040
s 19060
+ 19049 19061
* 13894 19032
s 19063
+ 19051 19064
= 19065 1
+ 13342 600
* 19067 19040
s 19068
+ 14861 13894
* 19070 19032
s 19071
* 1 19032
s 19073
= 19072 19074
= 1 13985
= 13985 1
+ 386 183
* 19078 599
s 19079
+ 648 386
* 19081 606
s 19082
= 19083 1
+ 13341 600
s 19085
= 1 19070
+ 14861 1
+ 14860 1
s 19089
= 19088 19090
spec 11 13341 2161
spec 19091 600 19092
refl 19067
law 19094
subst 19087 19067 19086 19093 19095
= 19083 208
* 19081 1
+ 658 391
= 19098 19099
+ 650 5
* 19101 1
+ 15435 59
= 19102 19103
all 19104
spec 80 386 2161
spec 19105 183 19106
spec 19100 599 19107
refl 19080
law 19109
subst 19097 19079 19085 19108 19110
subst 19084 19086 19067 19096 19111
s 3784
= 13985 19113
+ 386 17
s 19115
= 1 19081
addS 386 17
law 19118
refl 19078
law 19120
subst 19117 19078 19116 19119 19121
= 650 208
+ 648 127
= 1 19124
refl 19115
law 19126
subst 19125 19115 142 2161 19127
refl 648
law 19129
subst 19123 142 19115 19128 19130
subst 16748 19116 19078 19122 19131
refl 13956
law 19133
subst 19114 648 19078 19132 19134
subst 19077 19080 19067 19112 19135
subst 19076 13956 19067 19136 19134
refl 19069
law 19138
subst 19075 19067 13956 19137 19139
+ 19049 19060
s 19141
+ 19051 19063
s 19143
= 19144 208
= 1 19071
* 19070 1
* 14861 1
* 13894 1
+ 19148 19149
= 19147 19150
+ 19021 5
* 19152 1
* 19021 1
+ 19154 59
= 19153 19155
all 19156
spec 80 13342 2161
spec 19157 600 19158
spec 19151 19040 19159
refl 19068
law 19161
subst 19146 19068 19141 19160 19162
refl 19142
law 19164
subst 19145 19141 19068 19163 19165
addS 19049 19060
law 19167
subst 19066 19142 19069 19166 19168
subst 19066 19069 19045 19140 19169
+ 19051 208
= 19058 19171
= 1 19063
= 19063 1
* 183 2255
* 599 19039
* 19175 19176
* 606 19031
* 1 19178
= 19179 19056
* 386 11564
= 1 19181
= 19181 1
* 386 8256
* 648 11555
= 19185 658
refl 19184
law 19187
subst 19186 8256 599 2161 19188
+ 18742 1866
+ 6557 19190
+ 5 19191
= 1 19185
= 19185 1
+ 5 6557
* 3962 19195
* 3997 17176
= 19197 1
+ 19195 19190
+ 17176 1
+ 17 18464
= 19200 19201
spec 16499 6557 16500
spec 19202 19190 19203
* 51 19195
* 127 19195
+ 19205 19206
* 51 17176
* 142 17176
+ 19208 19209
= 19210 1
+ 19195 19206
+ 17176 19209
= 19213 19200
= 19209 1
+ 1866 18742
spec 11866 18742 11867
* 127 6557
+ 163 19218
* 142 1631
+ 161 19220
= 19221 1
+ 1866 19218
+ 1626 19220
= 19224 11864
= 19220 1
* 5 436
* 17 1490
= 19228 70
refl 19227
law 19230
subst 19229 436 1631 7126 19231
* 1866 17
spec 4958 17 4964
* 163 17
* 161 127
= 19236 1788
refl 19235
law 19238
subst 19237 163 1866 4969 19239
= 1 19236
spec 4975 17 4976
subst 19241 19235 19218 19242 19239
subst 19226 19235 19233 19240 19243
subst 19226 19233 19227 19234 19244
subst 19226 19227 18742 19232 19245
refl 19223
law 19247
subst 19225 19218 18742 19246 19248
+ 1 19220
= 19221 19250
refl 19219
law 19252
subst 19251 163 1866 4969 19253
subst 19222 19223 19216 19249 19254
* 142 25
+ 161 1396
= 19256 19257
* 282 8
+ 1361 1363
= 19259 19260
all 19261
spec 74 127 2161
spec 19262 5 19263
spec 19258 6557 19264
subst 19215 19219 19216 19255 19265
subst 19215 19216 19190 19217 19266
refl 19212
law 19268
subst 19214 19206 19190 19267 19269
+ 1 19209
= 19210 19271
= 19208 1
* 51 6557
+ 248 19274
+ 6040 17914
= 19276 1
+ 5 19274
+ 17 17914
= 19279 25
spec 56 6557 2161
refl 19278
law 19282
subst 19280 19274 6557 19281 19283
+ 1 17914
= 19276 19285
refl 19275
law 19287
subst 19286 248 5 12020 19288
subst 19277 19278 19195 19284 19289
spec 17934 6557 17935
subst 19273 19275 19195 19290 19291
refl 19207
law 19293
subst 19272 19205 19195 19292 19294
subst 19211 19212 19199 19270 19295
spec 12027 19195 12028
subst 19198 19207 19199 19296 19297
subst 19198 19199 19192 19204 19298
* 3962 8256
* 3997 11555
= 19301 12025
= 11555 1
* 2598 5
* 3962 17
= 19305 1
+ 248 69
+ 6040 436
= 19308 1
+ 5 69
+ 17 436
= 19311 25
refl 19310
law 19313
subst 19312 69 6557 6560 19314
= 19308 18767
refl 19307
law 19317
subst 19316 248 5 12020 19318
subst 19309 19310 19195 19315 19319
= 18008 18011
spec 10845 17 10846
spec 19321 5 19322
subst 19306 19307 19195 19320 19323
= 11555 4938
refl 8256
law 19326
subst 19325 183 2598 2620 19327
subst 19303 19304 19195 19324 19328
refl 19300
law 19330
subst 19302 8256 19195 19329 19331
* 1 11555
= 19185 19333
subst 19334 386 3962 12048 19188
subst 19194 19300 19196 19332 19335
subst 19194 19196 19192 19299 19336
subst 19193 19184 19192 19337 19188
* 2598 12003
+ 17 1626
* 3962 19340
= 19341 1
+ 6557 18742
+ 12003 19343
+ 1631 18837
+ 19340 19345
= 19346 1
+ 1866 19343
+ 5 19348
+ 1626 19345
+ 17 19350
= 19351 25
= 19350 1
+ 6557 19216
+ 1626 18837
+ 1631 19355
= 19356 18464
refl 19354
law 19358
subst 19357 19216 19190 19217 19359
+ 1626 18464
+ 1631 11864
= 19361 19362
+ 884 8
+ 884 1
+ 5 19365
= 19364 19366
all 19367
spec 34 1866 2161
spec 19368 6557 19369
spec 19363 18742 19370
subst 19353 19354 19191 19360 19371
refl 19349
law 19373
subst 19352 19348 19191 19372 19374
+ 19340 1
+ 17 11864
= 19376 19377
spec 16499 1866 16500
spec 19378 19343 19379
subst 19347 19349 19192 19375 19380
* 51 12003
* 17 12003
+ 19382 19383
* 51 19340
* 127 19340
+ 19385 19386
= 19387 1
+ 12003 19383
+ 19340 19386
= 19390 19376
= 19386 1
+ 69 18873
* 127 1626
+ 436 19394
= 19395 1
+ 6557 18873
+ 1631 19394
= 19398 18464
= 19394 1
* 6557 127
spec 9149 127 9150
* 436 142
= 19403 3896
refl 18883
law 19405
subst 19404 69 6557 6560 19406
= 1 19403
spec 9159 127 9160
subst 19408 18883 18873 19409 19406
subst 19400 18883 19401 19407 19410
subst 19400 19401 18742 19402 19411
refl 19397
law 19413
subst 19399 18873 18742 19412 19414
+ 1 19394
= 19395 19416
refl 19393
law 19418
subst 19417 69 6557 6560 19419
subst 19396 19397 19343 19415 19420
* 127 25
+ 436 341
= 19422 19423
spec 17381 5 17382
spec 19424 1866 19425
subst 19392 19393 19343 19421 19426
refl 19389
law 19428
subst 19391 19383 19343 19427 19429
+ 1 19386
= 19387 19431
= 19385 1
+ 248 18554
* 51 1626
+ 6040 19435
= 19436 1
+ 5 18554
+ 17 19435
= 19439 25
spec 56 1866 2161
refl 19438
law 19442
subst 19440 18554 1866 19441 19443
+ 1 19435
= 19436 19445
refl 19434
law 19447
subst 19446 248 5 12020 19448
subst 19437 19438 12003 19444 19449
spec 17934 1866 17935
subst 19433 19434 12003 19450 19451
refl 19384
law 19453
subst 19432 19382 12003 19452 19454
subst 19388 19389 19344 19430 19455
spec 19321 12003 19322
subst 19342 19384 19344 19456 19457
subst 19342 19344 19192 19381 19458
* 2598 2255
* 3962 11564
= 19461 18008
refl 19460
law 19463
subst 19462 2255 12003 12052 19464
* 1 11564
= 19181 19466
refl 19175
law 19468
subst 19467 183 2598 2620 19469
subst 19183 19460 19339 19465 19470
subst 19183 19339 19192 19459 19471
subst 19183 19192 19184 19338 19472
subst 19183 19184 13341 19189 19473
subst 19182 19175 13341 19474 19469
* 14860 1
= 19476 19056
= 1 19178
= 19178 1
* 599 386
* 19480 13341
* 606 648
* 19482 14860
* 1 14860
= 19483 19484
spec 9029 386 9030
refl 19481
law 19487
subst 19485 19480 13341 19486 19488
= 1 19483
* 19482 1
* 606 658
= 19491 19492
spec 9055 386 9056
spec 19493 13341 19494
subst 19490 19481 19176 19495 19488
subst 19479 19481 18998 19489 19496
refl 19176
law 19498
subst 19478 19176 18998 19497 19499
refl 18999
law 19501
subst 19477 18998 19176 19500 19502
subst 19180 13341 19175 19475 19503
* 11564 1
* 13894 19505
* 19181 5476
= 19506 19507
* 13940 59
* 655 7593
= 19509 19510
all 19511
* 5954 59
* 1761 70
= 19513 19514
all 19515
all 19516
spec 442 183 2161
spec 19517 599 19518
spec 19512 2255 19519
spec 19508 19039 19520
subst 19174 19177 18999 19504 19521
refl 19060
law 19523
subst 19173 19060 18999 19522 19524
refl 19054
law 19526
subst 19172 18999 19060 19525 19527
subst 19059 19062 19045 19170 19528
+ 19051 1
= 19052 19530
refl 19050
law 19532
subst 19531 18997 19000 2161 19533
subst 19053 19054 19045 19529 19534
+ 19032 1
* 14861 19536
+ 19051 19148
= 19537 19538
* 19021 8
+ 19022 19154
= 19540 19541
all 19542
spec 74 13342 2161
spec 19543 19040 19544
spec 19539 1 19545
subst 19048 19050 19045 19535 19546
mp 19046 19047 19547
intro 19548
mp 19038 19042 19549
intro 19550
mp 19030 2161 19551
intro 19552
gen 19553
mp 19003 19019 19554
intro 19555
dne 19556
mp 18996 2161 19557
intro 19558
gen 19559
mp 18941 18987 19560
intro 19561
dne 19562
mp 18938 2161 19563
intro 19564
gen 19565
mp 465 2161 19566
intro 19567
dne 19568
intro 19569
intro 19570
intro 19571
intro 19572
gen 19573
gen 19574
gen 19575
gen 19576
mp 488 18928 19577
intro 19578
* 1490 69
= 19580 1
* 127 83
* 127 69
* 142 19583
= 19584 1
* 127 17474
* 161 163
= 1 19587
spec 4975 70 4976
refl 438
law 19590
subst 19588 438 19586 19589 19591
= 19584 1396
= 19583 1
* 17 163
= 1 19595
= 19595 1
= 19595 70
refl 17474
law 19599
subst 19598 70 4938 6679 19600
subst 19597 18871 18738 18892 19601
subst 19596 17474 18738 19602 19600
* 17 64
= 19218 1
* 1 69
= 19227 59
refl 19606
law 19608
subst 19607 69 6557 6560 19609
* 4938 5
spec 7154 5 7155
* 70 5
= 19235 4938
refl 19613
law 19615
subst 19614 70 4938 6679 19616
= 1 19235
spec 4961 5 7165
subst 19618 19613 19604 19619 19616
subst 19605 19613 19611 19617 19620
subst 19605 19611 19606 19612 19621
subst 19605 19606 18738 19610 19622
= 19583 341
refl 83
law 19625
subst 19624 59 64 6474 19626
subst 19594 19604 18738 19623 19627
subst 19594 18738 17474 19603 19628
refl 19582
law 19630
subst 19593 83 17474 19629 19631
subst 19585 19586 438 19592 19632
spec 17850 59 17851
subst 19581 19582 438 19633 19634
gen 19635
gen 19636
gen 19637
gen 19638
mp 443 19579 19639
intro 19640
* 17 1163
s 19642
= 8259 19643
imp 19644 89
all 19645
imp 19646 89
s 59
* 6 19648
= 19649 429
spec 19645 19648 2161
s 64
* 208 19652
* 1 11037
s 19654
= 19653 19655
* 6 5
s 19657
* 12218 19658
= 19659 1
+ 11037 19654
+ 11037 19661
+ 11037 19662
+ 1 19663
+ 1 19664
+ 1 19665
+ 51 19666
+ 51 19667
* 208 11511
s 19669
* 6 1068
s 19671
= 1 19672
= 19672 1
+ 19667 51
+ 427 428
+ 427 19676
+ 427 19677
+ 5 19678
+ 5 19679
+ 5 19680
+ 51 19681
+ 19682 51
= 19683 1
+ 19666 51
+ 51 19685
+ 19681 51
+ 51 19687
= 19688 319
= 19687 1
+ 51 19665
+ 1 19691
spec 17964 19665 17966
+ 19665 51
+ 1 19694
+ 19680 51
+ 5 19696
= 19697 8
= 19696 1
+ 51 19664
+ 1 19700
spec 17964 19664 17966
+ 19664 51
+ 1 19703
+ 19679 51
+ 5 19705
= 19706 8
= 19705 1
+ 51 19663
+ 1 19709
spec 17964 19663 17966
+ 19663 51
+ 1 19712
+ 19678 51
+ 5 19714
= 19715 8
= 19714 1
+ 51 19662
+ 11037 19718
+ 427 319
= 19720 12436
spec 12427 51 12428
spec 19721 19662 19722
+ 19662 51
+ 11037 19724
+ 19677 51
+ 427 19726
= 19727 1074
= 19726 1
+ 51 19661
+ 11037 19730
spec 19721 19661 19722
+ 19661 51
+ 11037 19733
+ 19676 51
+ 427 19735
= 19736 1074
= 19735 1
+ 51 19654
+ 11037 19739
spec 19721 19654 19722
+ 19654 51
+ 11037 19742
+ 428 51
+ 427 19744
= 19745 1074
+ 428 1
+ 1 428
= 19747 19748
spec 15 19654 2161
spec 19749 51 19750
refl 19743
law 19752
subst 19746 19742 19739 19751 19753
+ 19676 1
+ 427 19747
= 19755 19756
+ 1163 5
+ 19758 1
= 19759 12424
all 19760
spec 23 11037 2161
spec 19761 19654 19762
spec 19757 51 19763
subst 19738 19743 19740 19754 19764
subst 19738 19740 19730 19741 19765
refl 19734
law 19767
subst 19737 19733 19730 19766 19768
+ 19677 1
+ 427 19755
= 19770 19771
spec 19761 19661 19762
spec 19772 51 19773
subst 19729 19734 19731 19769 19774
subst 19729 19731 19718 19732 19775
refl 19725
law 19777
subst 19728 19724 19718 19776 19778
+ 19678 1
+ 427 19770
= 19780 19781
spec 19761 19662 19762
spec 19782 51 19783
subst 19717 19725 19719 19779 19784
subst 19717 19719 19709 19723 19785
refl 19713
law 19787
subst 19716 19712 19709 19786 19788
+ 19679 1
+ 5 19780
= 19790 19791
spec 22 19663 16541
spec 19792 51 19793
subst 19708 19713 19710 19789 19794
subst 19708 19710 19700 19711 19795
refl 19704
law 19797
subst 19707 19703 19700 19796 19798
+ 19680 1
+ 5 19790
= 19800 19801
spec 22 19664 16541
spec 19802 51 19803
subst 19699 19704 19701 19799 19804
subst 19699 19701 19691 19702 19805
refl 19695
law 19807
subst 19698 19694 19691 19806 19808
+ 19681 1
+ 5 19800
= 19810 19811
spec 22 19665 16541
spec 19812 51 19813
subst 19690 19695 19692 19809 19814
subst 19690 19692 19667 19693 19815
refl 19686
law 19817
subst 19689 19685 19667 19816 19818
+ 19682 1
+ 51 19810
= 19820 19821
spec 10795 19666 10796
spec 19822 51 19823
subst 19684 19686 19668 19819 19824
s 19667
= 1 19683
+ 19667 0
s 19828
+ 19682 0
s 19830
= 19831 208
add0 19667
law 19833
refl 19829
law 19835
subst 19832 19828 19667 19834 19836
addS 19667 0
law 19838
subst 19684 19829 19826 19837 19839
refl 19675
law 19841
subst 19827 19675 19826 19840 19842
= 19672 208
= 19671 1
* 319 12321
+ 5 427
+ 5 19847
+ 51 19848
* 2284 19849
= 19850 1
+ 1 19662
+ 12321 19852
+ 5 19677
+ 19849 19854
= 19855 1
+ 12320 19852
+ 51 19857
+ 19848 19854
+ 51 19859
= 19860 319
= 19859 1
+ 12319 19852
+ 1 19863
+ 19847 19854
+ 5 19865
= 19866 8
= 19865 1
+ 11037 19852
+ 1 19869
+ 427 19854
+ 5 19871
= 19872 8
spec 12423 19662 12429
refl 19870
law 19875
subst 19873 19869 19664 19874 19876
+ 19847 1
= 19878 12422
spec 22 11037 16541
spec 19879 19852 19880
subst 19868 19870 19665 19877 19881
refl 19864
law 19883
subst 19867 19863 19665 19882 19884
+ 19848 1
+ 5 19878
= 19886 19887
spec 22 12319 16541
spec 19888 19852 19889
subst 19862 19864 19666 19885 19890
refl 19858
law 19892
subst 19861 19857 19666 19891 19893
+ 19849 1
+ 51 19886
= 19895 19896
spec 10795 12320 10796
spec 19897 19852 19898
subst 19856 19858 19667 19894 19899
* 51 12321
* 1 12321
+ 19901 19902
* 51 19849
* 5 19849
+ 19904 19905
= 19906 1
+ 12321 19902
+ 19849 19905
= 19909 19895
= 19905 1
* 1 12320
+ 52 19912
* 5 19848
+ 12340 19914
= 19915 1
+ 1 19912
+ 5 19914
= 19918 8
= 19914 1
* 1 12319
+ 11037 19921
* 5 19847
+ 427 19923
= 19924 1074
* 5 8
+ 427 59
= 19926 19927
spec 73 1 12351
spec 19928 11037 19929
refl 19922
law 19931
subst 19925 19921 19661 19930 19932
spec 19928 12319 19929
subst 19920 19922 19662 19933 19934
refl 19917
law 19936
subst 19919 19912 19662 19935 19937
+ 1 19914
= 19915 19939
refl 19913
law 19941
subst 19940 52 1 12344 19942
subst 19916 19917 19852 19938 19943
spec 12350 12320 12352
subst 19911 19913 19852 19944 19945
refl 19908
law 19947
subst 19910 19902 19852 19946 19948
+ 1 19905
= 19906 19950
= 19904 1
* 51 12320
+ 1054 19953
* 51 19848
+ 1054 19955
= 19956 1
+ 51 19953
+ 51 19955
= 19959 319
= 19955 1
* 51 12319
+ 55 19962
* 51 19847
+ 248 19964
= 19965 1
+ 1 19962
+ 5 19964
= 19968 8
= 19964 1
* 51 11037
+ 55 19971
* 51 427
+ 248 19973
= 19974 1
+ 1 19971
+ 5 19973
= 19977 8
spec 56 11037 2161
refl 19976
law 19980
subst 19978 19971 11037 19979 19981
+ 1 19973
= 19974 19983
refl 19972
law 19985
subst 19984 55 1 11719 19986
subst 19975 19976 12319 19982 19987
spec 10825 1 10826
spec 10824 11037 19989
subst 19970 19972 12319 19988 19990
refl 19967
law 19992
subst 19969 19962 12319 19991 19993
+ 1 19964
= 19965 19995
refl 19963
law 19997
subst 19996 55 1 11719 19998
subst 19966 19967 12320 19994 19999
spec 10824 12319 19989
subst 19961 19963 12320 20000 20001
refl 19958
law 20003
subst 19960 19953 12320 20002 20004
+ 1 19955
= 19956 20006
refl 19954
law 20008
subst 20007 1054 51 10809 20009
subst 19957 19958 12321 20005 20010
spec 10821 12320 10827
subst 19952 19954 12321 20011 20012
refl 19903
law 20014
subst 19951 19901 12321 20013 20015
subst 19907 19908 19853 19949 20016
spec 10844 12321 12381
subst 19851 19903 19853 20017 20018
subst 19851 19853 19667 19900 20019
* 319 11511
* 2284 1068
= 20022 10842
refl 20021
law 20024
subst 20023 11511 12321 12397 20025
* 1 1068
= 19671 20027
refl 19669
law 20029
subst 20028 208 319 11726 20030
subst 19845 20021 19846 20026 20031
subst 19845 19846 19667 20020 20032
refl 19670
law 20034
subst 19844 19669 19667 20033 20035
subst 19674 19826 19675 19843 20036
subst 19674 19675 19668 19825 20037
subst 19673 19670 19668 20038 20035
+ 51 12319
* 10790 20040
+ 51 2284
+ 51 19847
* 20042 20043
= 20044 1
+ 1 19852
+ 51 20046
+ 20040 20047
+ 5 19854
+ 51 20049
+ 20043 20050
= 20051 1
+ 12319 20047
+ 51 20053
+ 19847 20050
+ 51 20055
= 20056 319
= 20055 1
+ 11037 20047
+ 1 20059
+ 427 20050
+ 5 20061
= 20062 8
= 20061 1
+ 11037 20046
+ 51 20065
+ 427 20049
+ 51 20067
= 20068 319
= 20067 1
spec 12423 19852 12429
subst 20070 19870 19665 19877 20071
refl 20066
law 20073
subst 20069 20065 19665 20072 20074
spec 19721 20046 19722
subst 20064 20066 19691 20075 20076
refl 20060
law 20078
subst 20063 20059 19691 20077 20079
spec 19879 20047 19880
subst 20058 20060 19692 20080 20081
subst 20058 19692 19667 19693 20082
refl 20054
law 20084
subst 20057 20053 19667 20083 20085
+ 20043 1
+ 51 19878
= 20087 20088
spec 10795 12319 10796
spec 20089 20047 20090
subst 20052 20054 19668 20086 20091
* 51 20040
* 319 20040
+ 20093 20094
* 51 20043
* 2284 20043
+ 20096 20097
= 20098 1
+ 20040 20094
+ 20043 20097
= 20101 20087
= 20097 1
+ 1 19661
+ 20040 20104
+ 5 19676
+ 20043 20106
= 20107 1
+ 12319 20104
+ 51 20109
+ 19847 20106
+ 51 20111
= 20112 319
= 20111 1
+ 11037 20104
+ 1 20115
+ 427 20106
+ 5 20117
= 20118 8
spec 12423 19661 12429
refl 20116
law 20121
subst 20119 20115 19852 20120 20122
spec 19879 20104 19880
subst 20114 20116 20046 20123 20124
refl 20110
law 20126
subst 20113 20109 20046 20125 20127
spec 20089 20104 20090
subst 20108 20110 20047 20128 20129
* 1 20040
+ 20093 20131
* 5 20043
+ 20096 20133
= 20134 1
+ 20040 20131
+ 20043 20133
= 20137 20087
= 20133 1
+ 52 19921
+ 12340 19923
= 20141 1
+ 1 19921
+ 5 19923
= 20144 8
refl 20143
law 20146
subst 20145 19921 19661 19930 20147
+ 1 19923
= 20141 20149
refl 20140
law 20151
subst 20150 52 1 12344 20152
subst 20142 20143 20104 20148 20153
spec 12350 12319 12352
subst 20139 20140 20104 20154 20155
refl 20136
law 20157
subst 20138 20131 20104 20156 20158
+ 1 20133
= 20134 20160
= 20096 1
+ 1054 19962
+ 1054 19964
= 20164 1
+ 51 19962
+ 51 19964
= 20167 319
refl 20166
law 20169
subst 20168 19962 12319 19991 20170
= 20164 19995
refl 20163
law 20173
subst 20172 1054 51 10809 20174
subst 20165 20166 20040 20171 20175
spec 10821 12319 10827
subst 20162 20163 20040 20176 20177
refl 20132
law 20179
subst 20161 20093 20040 20178 20180
subst 20135 20136 20105 20159 20181
spec 10844 20040 12381
subst 20103 20132 20105 20182 20183
subst 20103 20105 20047 20130 20184
refl 20100
law 20186
subst 20102 20094 20047 20185 20187
+ 1 20097
= 20098 20189
refl 20095
law 20191
subst 20190 20093 20040 20178 20192
subst 20099 20100 20048 20188 20193
* 20042 1
+ 55 10842
= 20195 20196
spec 10845 319 10846
spec 20197 20040 20198
subst 20045 20095 20048 20194 20199
subst 20045 20048 19668 20092 20200
* 208 1
s 20202
* 10790 20203
* 20042 19658
= 20205 20195
= 19658 1
+ 12319 51
+ 19847 51
= 20209 1
+ 1 12399
spec 17964 11037 17966
+ 1 12444
+ 5 12446
= 20214 8
refl 20213
law 20216
subst 20215 12444 12399 12445 20217
spec 19879 51 19880
subst 20210 20213 20211 20218 20219
subst 20210 20211 20040 20212 20220
s 12319
= 1 20209
+ 12319 0
s 20224
+ 19847 0
s 20226
= 20227 208
add0 12319
law 20229
refl 20225
law 20231
subst 20228 20224 12319 20230 20232
addS 12319 0
law 20234
subst 20210 20225 20222 20233 20235
refl 20208
law 20237
subst 20223 20208 20222 20236 20238
= 19658 208
= 19657 1
* 319 1
* 2284 5
= 20243 1
+ 55 11037
+ 248 427
= 20246 12342
refl 20245
law 20248
subst 20247 55 1 11719 20249
spec 10844 1 12381
subst 20244 20245 12319 20250 20251
= 19657 64
refl 20202
law 20254
subst 20253 208 319 11726 20255
subst 20241 20242 12319 20252 20256
refl 20203
law 20258
subst 20240 20202 12319 20257 20259
subst 20207 20222 20208 20239 20260
subst 20207 20208 20040 20221 20261
refl 20204
law 20263
subst 20206 20203 20040 20262 20264
* 1 19658
= 19659 20266
s 208
= 12218 1
+ 319 51
+ 2284 51
= 20271 1
+ 51 10879
+ 51 2282
= 20274 319
refl 20273
law 20276
subst 20275 10879 319 11702 20277
spec 10794 51 12327
subst 20272 20273 10790 20278 20279
s 319
= 1 20271
+ 319 0
s 20283
+ 2284 0
s 20285
= 20286 208
add0 319
law 20288
refl 20284
law 20290
subst 20287 20283 319 20289 20291
addS 319 0
law 20293
subst 20272 20284 20281 20292 20294
refl 20270
law 20296
subst 20282 20270 20281 20295 20297
= 12218 208
refl 20268
law 20300
subst 20299 208 319 11726 20301
subst 20269 20281 20270 20298 20302
subst 20269 20270 10790 20280 20303
* 20268 20203
refl 20305
law 20306
subst 20267 20268 10790 20304 20307
subst 19660 20204 20041 20265 20308
subst 19660 20041 19668 20201 20309
subst 19660 19668 19670 20039 20310
subst 19656 208 5 10361 20311
mp 19650 19651 20312
intro 20313
mp 19647 2161 20314
intro 20315
gen 20316
mp 211 10354 20317
intro 20318
dne 20319
intro 20320
gen 20321
mp 435 19641 20322
intro 20323
spec 213 1 2161
mp 207 20325 8526
intro 20326
gen 20327
mp 426 20324 20328
intro 20329
imp 413 89
all 20331
= 15237 17
imp 20333 89
all 20334
imp 20335 89
imp 20336 89
imp 703 20337
imp 20338 89
imp 20339 89
all 20340
imp 20341 89
* 208 5
spec 403 20343 2161
spec 20342 17 20344
imp 711 89
all 20346
imp 20347 89
spec 20346 1 2161
imp 15244 711
* 468 1
+ 20351 5
= 20352 599
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
imp 13065 20357
imp 20358 89
imp 20359 13074
all 20360
= 406 606
imp 20362 89
all 20363
imp 20364 89
imp 20365 89
imp 272 20366
imp 20367 89
= 606 274
imp 20369 89
all 20370
imp 20371 89
imp 20372 89
imp 272 20373
imp 20374 89
imp 20368 20375
all 20376
all 20377
spec 417 127 2161
spec 20378 17 20379
spec 20361 5 20380
spec 20350 1 20381
mp 413 20382 2161
mp 281 20349 20383
intro 20384
mp 20348 2161 20385
intro 20386
gen 20387
mp 20332 20345 20388
intro 20389
dne 20390
gen 20391
gen 20392
gen 20393
mp 424 20330 20394
intro 20395
mp 412 2161 15383
intro 20397
dne 20398
mp 272 2161 20399
mp 410 2161 2161
intro 20401
intro 20402
mp 412 2161 20403
intro 20404
dne 20405
spec 551 1 2161
= 1 15396
subst 20408 406 142 2161 15404
subst 2317 406 274 15405 20409
mp 275 20407 20410
intro 20411
mp 553 2161 20412
intro 20413
gen 20414
mp 409 20406 20415
intro 20416
dne 20417
mp 278 20400 20418
intro 20419
intro 20420
gen 20421
gen 20422
gen 20423
gen 20424
mp 418 20396 20425
intro 20426
= 392 183
imp 20428 89
all 20429
imp 20430 89
imp 20431 89
imp 390 20432
imp 20433 89
imp 20434 89
all 20435
imp 20436 89
imp 402 20437
all 20438
= 10366 0
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
imp 10365 20444
imp 20445 89
imp 20446 89
all 20447
imp 20448 89
ind 402
+ 58 0
= 20451 0
imp 20452 89
all 20453
imp 20454 89
imp 20455 89
imp 323 20456
imp 20457 89
spec 20447 0 2161
mp 323 2161 18943
* 208 0
+ 20461 0
= 20462 0
spec 20453 0 2161
* 6 0
+ 20465 0
= 20466 1
mul0 208
law 20468
add0 20461
law 20470
subst 20467 20461 0 20469 20471
mp 20463 20464 20472
intro 20473
mp 20455 20460 20474
intro 20475
mp 20458 20459 20476
intro 20477
mp 20449 20450 20478
+ 658 5
= 20480 386
imp 20481 89
all 20482
imp 20483 89
imp 20484 89
imp 7316 20485
imp 20486 89
imp 20487 89
all 20488
imp 20489 89
mp 396 2161 2161
intro 20491
intro 20492
mp 398 2161 20493
intro 20494
dne 20495
+ 15435 5
= 20497 648
imp 20498 89
all 20499
imp 20500 89
imp 20501 89
imp 10392 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
= 6 386
imp 20508 89
= 12152 648
imp 20510 89
all 20511
imp 20512 89
+ 658 183
= 20514 386
imp 20515 89
all 20516
imp 20517 89
imp 20518 89
imp 20513 20519
imp 20520 89
spec 20505 6 2161
imp 2283 89
imp 20523 12248
imp 6152 20524
spec 225 6 2161
spec 20525 386 20526
mp 14604 20527 2161
mp 20509 20528 2161
mp 20513 2161 20529
+ 391 6
= 20531 183
spec 20516 1 2161
+ 655 183
= 20534 1
s 392
s 15426
= 20537 208
refl 20536
law 20539
subst 20538 392 17 2161 20540
addS 391 5
law 20542
subst 20535 20536 183 20541 20543
mp 20532 20533 20544
intro 20545
mp 20518 20530 20546
intro 20547
mp 20521 20522 20548
intro 20549
mp 20507 2161 20550
intro 20551
+ 658 0
= 20553 386
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
imp 8191 20558
imp 20559 89
spec 20505 0 2161
spec 323 127 2161
mp 8191 2161 20562
* 386 208
+ 20564 0
= 20565 183
spec 20555 208 2161
+ 15842 0
= 20568 1
+ 391 386
= 15689 1
+ 64 1
+ 64 183
= 20572 20573
= 1 648
= 1 183
refl 6
law 20577
subst 20576 6 386 2161 20578
refl 386
law 20580
subst 20575 386 6 20579 20581
+ 58 6
refl 20583
law 20584
subst 20574 6 386 20582 20585
subst 20571 20531 183 20544 20586
mulS 386 1
law 20588
add0 20564
law 20590
subst 20569 20564 20570 20589 20591
subst 20569 20570 183 20587 20592
mp 20566 20567 20593
intro 20594
mp 20557 20563 20595
intro 20596
mp 20560 20561 20597
intro 20598
mp 20507 2161 20599
intro 20600
mp 20509 20552 20601
intro 20602
dne 20603
mp 20507 2161 20604
intro 20605
gen 20606
mp 395 20496 20607
intro 20608
dne 20609
intro 20610
mp 398 2161 15581
intro 20612
dne 20613
mp 390 20611 20614
mp 20490 2161 20615
intro 20616
gen 20617
mp 401 2161 20618
intro 20619
dne 20620
intro 20621
gen 20622
mp 20439 20479 20623
gen 20624
mp 404 20427 20625
intro 20626
imp 2122 371
imp 332 20628
all 20629
imp 20630 375
imp 20631 89
imp 20632 89
imp 332 20633
imp 20634 89
imp 20635 89
all 20636
imp 20637 89
imp 383 20638
all 20639
imp 1248 371
imp 332 20641
all 20642
imp 20643 215
imp 20644 89
imp 20645 89
imp 332 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
ind 383
= 59 183
imp 20653 89
all 20654
imp 20655 89
imp 1248 20656
imp 332 20657
all 20658
imp 117 89
imp 20659 20660
imp 20661 89
imp 20662 89
imp 323 20663
imp 20664 89
spec 20649 208 2161
= 319 0
imp 20667 89
all 20668
imp 20669 89
spec 196 0 2161
spec 4614 1 4615
spec 4613 0 20672
mp 332 20673 2161
mp 1248 20674 2161
mp 20670 20671 20675
intro 20676
dne 20677
intro 20678
intro 20679
gen 20680
mp 20659 2161 20681
mp 117 20682 15219
intro 20683
mp 20662 20460 20684
intro 20685
mp 20665 20666 20686
intro 20687
mp 20651 20652 20688
imp 4269 371
imp 332 20690
all 20691
imp 20692 11331
imp 20693 89
imp 20694 89
imp 332 20695
imp 20696 89
imp 20697 89
all 20698
imp 20699 89
* 5 183
= 319 20701
imp 20702 89
all 20703
imp 20704 89
* 17 386
= 59 20706
imp 20707 89
all 20708
imp 20709 89
imp 2122 20710
imp 332 20711
all 20712
= 128 20701
imp 20714 89
all 20715
imp 20716 89
imp 20717 89
imp 20713 20718
imp 20719 89
imp 20720 89
imp 20705 20721
imp 20722 89
spec 20698 12391 2161
spec 339 1 2161
spec 338 6 20725
mp 332 20726 2161
spec 323 5 2161
mp 8546 20727 20728
mp 20705 2161 20729
imp 20576 89
spec 6577 183 6579
imp 451 503
imp 332 20733
spec 20734 1 2161
mp 332 20735 2161
spec 354 17 7317
spec 224 183 12593
mp 2122 20738 2161
mp 20731 20739 2161
mp 390 20737 20740
mp 367 20736 20741
mp 371 20732 20742
mp 20710 2161 20743
intro 20744
= 64 20701
spec 20708 5 2161
= 4938 20706
subst 1000 1 183 2161 3672
* 1 386
= 391 20750
spec 66 183 2161
spec 20751 5 20752
subst 20748 183 1 20749 20753
mp 20746 20747 20754
intro 20755
mp 20710 2161 20756
intro 20757
mp 20731 20745 20758
intro 20759
dne 20760
intro 20761
intro 20762
gen 20763
mp 20713 2161 20764
= 8 20701
imp 20766 89
all 20767
imp 20768 89
spec 12909 1 12910
spec 16076 12391 20770
mp 136 20771 2161
spec 362 1 2161
spec 361 6 20773
mp 8546 20774 20728
mp 20769 20772 20775
mp 20717 20765 20776
intro 20777
mp 20720 20730 20778
intro 20779
mp 20723 20724 20780
intro 20781
intro 20782
mp 136 2161 2161
intro 20784
intro 20785
mp 376 2161 20786
intro 20787
dne 20788
mp 136 20783 20789
intro 20790
mp 374 2161 2161
intro 20792
intro 20793
mp 376 2161 20794
intro 20795
dne 20796
mp 374 20791 20797
intro 20798
mp 377 2161 2161
intro 20800
intro 20801
mp 379 2161 20802
intro 20803
dne 20804
mp 377 20799 20805
intro 20806
mp 379 2161 14570
intro 20808
dne 20809
mp 332 20807 20810
intro 20811
mp 380 20812 2161
mp 20700 2161 20813
intro 20814
gen 20815
mp 382 2161 20816
intro 20817
dne 20818
intro 20819
gen 20820
mp 20640 20689 20821
gen 20822
mp 385 20627 20823
intro 20824
+ 6592 1
= 20826 69
imp 20827 89
all 20828
imp 20829 89
= 25 6592
imp 20831 89
all 20832
imp 20833 89
= 128 17369
imp 20835 89
all 20836
imp 20837 89
+ 17369 1
= 20839 5
imp 20840 89
all 20841
imp 20842 89
imp 20843 136
imp 20838 20844
spec 16077 12340 16078
spec 20845 59 20846
= 5 12340
spec 15933 12340 15934
= 1 6592
refl 12340
law 20851
subst 20850 12340 5 3674 20852
mp 20848 20849 20853
mp 20834 20847 20854
= 20839 163
imp 20856 89
all 20857
imp 20858 89
imp 332 20859
imp 7210 20860
= 162 1394
imp 20862 89
all 20863
imp 20864 89
imp 123 20865
imp 11397 20866
all 20867
spec 11325 5 11326
spec 20868 51 20869
spec 20861 1 20870
mp 7206 20871 7232
mp 332 20872 2161
mp 20830 20855 20873
intro 20874
gen 20875
gen 20876
mp 363 20825 20877
intro 20878
+ 2285 1
= 20880 2282
imp 20881 89
all 20882
imp 20883 89
= 4020 18
imp 20885 89
all 20886
imp 20887 89
imp 20888 16074
all 20889
spec 181 5 2161
spec 20890 1 20891
spec 179 51 20892
= 184 2282
imp 20894 89
all 20895
imp 20896 89
= 20880 183
imp 20898 89
all 20899
imp 20900 89
+ 2334 1
= 20902 386
imp 20903 89
all 20904
imp 20905 89
= 20902 5
imp 20907 89
all 20908
imp 20909 89
imp 6152 20910
imp 20906 20911
+ 2180 1
= 20913 17
imp 20914 89
all 20915
imp 20916 89
= 20913 5
imp 20918 89
all 20919
imp 20920 89
imp 123 20921
imp 20917 20922
all 20923
spec 140 2282 2161
spec 20924 6 20925
spec 20912 10879 20926
= 2282 6
imp 2293 20910
spec 125 2282 2161
spec 20929 6 20930
subst 20576 6 2284 2308 20578
subst 2293 2284 6 20932 2289
mp 20928 20931 20933
mp 20901 20927 20934
= 7 2282
imp 20936 89
all 20937
imp 20938 89
spec 11156 10879 11157
mp 188 20940 2161
= 208 10879
spec 11696 10879 11697
subst 11703 10879 319 11702 11716
subst 11695 319 10879 20944 11726
mp 20942 20943 20945
mp 20939 20941 20946
mp 20897 20935 20947
mp 20884 20893 20948
intro 20949
gen 20950
gen 20951
mp 356 20879 20952
intro 20953
= 1396 436
imp 20955 89
all 20956
imp 20957 89
* 127 64
= 20959 69
spec 20956 64 2161
* 142 6557
= 20962 1
* 341 5
* 1394 17
= 20965 4938
refl 20964
law 20967
subst 20966 341 17 2161 20968
= 1 20965
spec 3906 5 3912
subst 20970 20964 20959 20971 20968
subst 20963 20964 69 20969 20972
mp 20960 20961 20973
intro 20974
mp 20958 2161 20975
intro 20976
gen 20977
mp 344 2161 20978
intro 20979
dne 20980
intro 20981
gen 20982
gen 20983
gen 20984
mp 353 20954 20985
intro 20986
+ 1054 1
= 20988 69
imp 20989 89
all 20990
imp 20991 89
= 20988 5
imp 20993 89
all 20994
imp 20995 89
imp 20996 332
imp 1058 20997
spec 4614 1054 4615
spec 20998 59 20999
= 51 1054
imp 10487 332
spec 125 51 2161
spec 21002 1054 21003
mp 21001 21004 12511
mp 1058 21000 21005
= 20988 163
imp 21007 89
all 21008
imp 21009 89
imp 332 21010
imp 580 21011
= 16132 1394
imp 21013 89
all 21014
imp 21015 89
imp 123 21016
imp 447 21017
all 21018
spec 16147 5 16148
spec 21019 51 21020
spec 21012 1 21021
mp 328 21022 2161
mp 332 21023 2161
mp 20992 21006 21024
intro 21025
intro 21026
gen 21027
gen 21028
mp 340 20987 21029
intro 21030
gen 8552
mp 324 21031 21032
intro 21033
= 51 255
imp 21035 89
all 21036
imp 21037 89
imp 21038 89
imp 253 21039
imp 21040 89
= 51 274
imp 21042 89
all 21043
imp 21044 89
imp 21045 89
imp 272 21046
imp 21047 89
s 3888
+ 21049 1
= 21050 288
imp 21051 89
all 21052
imp 21053 89
+ 293 3888
= 51 21055
imp 21056 89
all 21057
imp 21058 89
imp 21059 89
imp 21054 21060
imp 21061 89
imp 21048 21062
imp 266 21063
all 21064
all 21065
imp 21041 89
imp 21066 21067
imp 21068 89
imp 21069 89
imp 21041 21070
imp 21071 89
imp 21072 89
all 21073
imp 21074 89
spec 315 51 2161
s 1054
= 247 21077
imp 21078 89
all 21079
imp 21080 89
* 1 21077
+ 21082 51
= 51 21083
imp 21084 89
all 21085
imp 21086 89
imp 21087 89
imp 21081 21088
imp 21089 89
* 183 51
s 21091
= 7 21092
imp 21093 89
all 21094
imp 21095 89
* 1 21092
+ 21097 5
= 51 21098
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
imp 21096 21103
imp 21104 89
+ 11875 1
* 286 51
s 21107
= 21106 21108
imp 21109 89
all 21110
imp 21111 89
* 1 21108
+ 21113 1866
= 51 21114
imp 21115 89
all 21116
imp 21117 89
imp 21118 89
imp 21112 21119
imp 21120 89
imp 21105 21121
imp 266 21122
all 21123
all 21124
imp 21090 89
imp 21125 21126
imp 21127 89
imp 21128 89
imp 21090 21129
imp 21130 89
spec 21073 51 2161
= 10741 21077
spec 21079 0 2161
= 1 21077
= 21077 1
= 21077 208
refl 21077
law 21138
subst 21137 1054 51 10809 21139
subst 21136 246 10745 10761 21140
subst 21135 21077 10745 21141 21139
subst 10744 10745 21077 21142 10773
mp 21133 21134 21143
intro 21144
mp 21081 2161 21145
* 0 21077
+ 21147 51
= 51 21148
spec 21085 0 2161
= 1 21148
= 21148 1
+ 0 51
spec 3 51 2161
= 21148 10879
= 21147 1
* 0 10745
spec 49 10745 2161
= 21147 48
refl 21147
law 21160
subst 21159 21077 10745 21141 21161
subst 21156 21157 0 21158 21162
refl 21148
law 21164
subst 21155 21147 0 21163 21165
subst 21152 21153 51 21154 21166
subst 21151 21148 51 21167 21165
mp 21149 21150 21168
intro 21169
mp 21087 21146 21170
intro 21171
mp 21090 2161 21172
mp 21125 2161 14655
mp 21090 21174 21172
intro 21175
mp 21128 21173 21176
intro 21177
mp 21131 21132 21178
intro 21179
mp 21075 21076 21180
intro 21181
gen 21182
mp 318 21034 21183
intro 21184
= 236 235
= 235 4648
imp 21187 7378
imp 11300 21188
= 4648 236
imp 21190 1505
imp 16074 21191
all 21192
spec 241 5 2161
spec 21193 17 21194
spec 21189 1 21195
mp 462 21196 11335
* 127 6
= 1 21198
refl 235
law 21200
subst 21199 235 236 2161 21201
mp 21186 21197 21202
subst 1203 5 17 21203 2596
mp 37 2161 21204
intro 21205
= 4648 235
imp 21207 5841
imp 147 21208
* 142 208
= 21210 236
imp 21211 8002
imp 9894 21212
all 21213
spec 241 17 2161
spec 21214 5 21215
spec 21209 1 21216
mp 132 21217 2161
mp 237 21218 2161
mp 37 2161 21219
intro 21220
mp 11330 21206 21221
intro 21222
dne 21223
intro 21224
gen 21225
gen 21226
gen 21227
mp 245 21185 21228
intro 21229
= 12391 0
= 142 143
= 1 12036
refl 2606
law 21234
subst 21233 2606 127 7730 21235
subst 21232 0 1 8524 21236
subst 2102 128 17 2161 21237
intro 21238
= 20572 0
= 17207 0
imp 21241 206
spec 233 64 2161
spec 21242 1 21243
+ 6557 5
= 21245 1
= 1 20701
mulS 1 5
law 21248
refl 12391
law 21250
subst 21247 12391 20572 21249 21251
subst 21246 12391 0 2161 21252
mp 21240 21244 21253
mp 206 21239 21254
intro 21255
+ 21198 12391
+ 21198 0
= 21257 21258
+ 1 20701
= 21260 10768
= 20701 0
imp 21261 21262
+ 1 20706
= 21264 13
= 20706 5
imp 21265 21266
all 21267
spec 46 12391 2161
spec 21268 0 21269
spec 21263 21198 21270
* 142 183
+ 21272 20701
= 21273 1
* 128 6
* 4019 183
= 21276 1
* 17 6
* 127 183
= 21279 1
+ 21272 0
= 1 21281
add0 21198
law 21283
refl 21258
law 21285
subst 21282 21258 21198 21284 21286
= 1 21272
refl 21198
law 21289
subst 21288 21198 21278 2161 21290
subst 21280 21198 21258 21287 21291
* 1 183
= 21276 21293
refl 21275
law 21295
subst 21294 128 17 2161 21296
subst 21277 21278 21258 21292 21297
+ 1866 127
+ 64 21299
+ 1 21300
= 1 21276
* 2601 2284
+ 5 142
* 21304 2598
= 21305 1
+ 1 64
+ 21307 21299
+ 19195 1
+ 5 17207
= 21309 21310
spec 22 64 16541
spec 21311 21299 21312
* 1 2284
* 127 2284
+ 21314 21315
* 5 2598
* 142 2598
+ 21317 21318
= 21319 1
+ 21307 21315
+ 19195 21318
= 21322 21309
= 21318 1
+ 127 1866
spec 9018 1866 9019
+ 17369 163
+ 6624 161
= 21328 1
+ 127 163
+ 142 161
= 21331 143
refl 21330
law 21333
subst 21332 163 1866 4969 21334
= 21328 12018
spec 53 127 2161
refl 21327
law 21338
subst 21336 17369 127 21337 21339
subst 21329 21330 21325 21335 21340
* 142 319
+ 6624 1396
= 21342 21343
spec 19262 51 19263
spec 21344 5 21345
subst 21324 21327 21325 21341 21346
subst 21324 21325 21299 21326 21347
refl 21321
law 21349
subst 21323 21315 21299 21348 21350
+ 1 21318
= 21319 21352
= 21317 1
+ 52 64
+ 12340 6557
+ 1 6557
= 21356 21357
refl 21355
law 21359
subst 21358 52 1 12344 21360
spec 12350 5 12352
subst 21354 21355 21307 21361 21362
refl 21316
law 21364
subst 21353 21314 21307 21363 21365
subst 21320 21321 21308 21351 21366
* 21304 1
+ 59 1396
= 21368 21369
spec 79 127 16662
spec 21370 2284 21371
subst 21306 21316 21308 21367 21372
subst 21306 21308 21301 21313 21373
* 2601 6
* 21304 183
= 21376 21368
refl 21375
law 21378
subst 21377 6 2284 2308 21379
spec 9018 1 9019
subst 21294 128 2601 21381 21296
subst 21277 21375 21303 21380 21382
subst 21277 21303 21301 21374 21383
subst 21302 21275 21301 21384 21296
+ 21299 21307
+ 1626 142
+ 21387 19195
= 21388 1
+ 64 127
+ 1 21390
+ 1866 21391
+ 6557 142
+ 5 21393
+ 1626 21394
= 21395 1
+ 1866 21390
+ 1 21397
+ 1626 21393
+ 5 21399
= 21400 8
+ 1626 17207
+ 6557 11864
= 21402 21403
spec 19368 64 19369
spec 21404 127 21405
refl 21398
law 21407
subst 21401 21397 21300 21406 21408
spec 19368 1 19369
spec 18438 21390 21410
subst 21396 21398 21301 21409 21411
+ 127 21307
+ 1866 21413
+ 142 19195
+ 1626 21415
= 21416 11864
= 21415 1
+ 127 64
+ 1 21419
+ 142 6557
+ 5 21421
= 21422 8
spec 9018 64 9019
refl 21420
law 21425
subst 21423 21419 21390 21424 21426
spec 4004 64 16982
subst 21418 21420 21391 21427 21428
refl 21414
law 21430
subst 21417 21413 21391 21429 21431
+ 21387 1
+ 1626 143
= 21433 21434
+ 884 5
+ 21436 1
= 21437 19364
all 21438
spec 23 1866 2161
spec 21439 127 21440
spec 21435 21307 21441
subst 21389 21414 21392 21432 21442
subst 21389 21392 21301 21412 21443
+ 21299 12391
+ 21387 20701
= 21446 21433
= 20701 1
= 20701 59
subst 21449 6 2284 2308 21251
subst 21448 21314 21307 21363 21450
refl 21445
law 21452
subst 21447 12391 21307 21451 21453
= 21273 21260
= 21272 1
= 21272 1396
subst 21457 6 2284 2308 21290
subst 21456 21315 21299 21348 21458
refl 21257
law 21460
subst 21455 21198 21299 21459 21461
subst 21274 21445 21386 21454 21462
subst 21274 21386 21301 21444 21463
subst 21274 21301 21275 21385 21464
subst 21274 21275 21258 21298 21465
mp 21259 21271 21466
mp 21231 21256 21467
mp 5841 2161 21468
intro 21469
gen 21470
mp 131 2161 21471
intro 21472
dne 21473
intro 21474
intro 21475
gen 21476
gen 21477
gen 21478
mp 242 21230 21479
intro 21480
+ 5 208
= 21482 0
= 208 0
imp 21483 21484
imp 232 21485
all 21486
= 10768 0
imp 21488 8504
ind 232
mp 21489 21490 8520
= 9 0
nz 8
law 21493
s 18
= 21495 1
+ 17 6
= 1 21497
addS 5 1
law 21499
refl 21482
law 21501
subst 21498 21482 9 21500 21502
subst 21496 21482 0 2161 21503
mp 21492 21494 21504
intro 21505
dne 21506
intro 21507
intro 21508
gen 21509
mp 21487 21491 21510
gen 21511
mp 234 21481 21512
intro 21513
spec 6165 1 6166
spec 7326 5 21515
spec 13562 1 13563
mp 123 21517 2161
mp 202 21518 2161
mp 201 21516 21519
mp 219 21520 2161
mp 11609 11610 21521
intro 21522
dne 21523
intro 21524
intro 21525
gen 21526
gen 21527
mp 230 21514 21528
intro 21529
mp 207 20325 2161
spec 1134 1 2161
+ 648 5
= 21533 1
= 1 148
refl 150
law 21536
subst 21535 150 17 2161 21537
subst 1276 17 150 21538 5851
= 21533 143
+ 51 2601
+ 127 208
+ 142 6
= 1 21543
= 21543 1
+ 142 2284
= 21546 1
+ 51 4019
= 21548 319
refl 4000
law 21550
subst 21549 128 2601 21381 21551
+ 142 319
+ 51 143
= 21553 21554
spec 16974 51 16975
spec 21555 1 21556
subst 21547 4000 21541 21552 21557
= 21543 143
refl 21542
law 21560
subst 21559 208 319 11726 21561
subst 21545 3999 21541 21558 21562
subst 21544 21542 21541 21563 21561
+ 3962 1
+ 3997 5
= 21566 1
+ 3997 1
= 21568 21554
spec 10795 127 10796
spec 21569 1 21570
subst 21567 4000 21541 21552 21571
= 21533 13
refl 752
law 21574
subst 21573 386 3962 12048 21575
subst 21534 21565 21541 21572 21576
subst 21534 21541 21542 21564 21577
subst 21540 208 5 10361 21578
subst 21534 150 17 21539 21579
mp 2336 21532 21580
intro 21581
mp 1136 2161 21582
intro 21583
gen 21584
mp 211 21531 21585
intro 21586
dne 21587
mp 2339 2161 21588
intro 21589
= 127 128
subst 21591 0 1 8524 3706
subst 1916 25 5 2161 21592
mp 37 2161 21593
intro 21594
dne 21595
mp 2339 2161 21596
intro 21597
mp 207 21590 21598
intro 21599
dne 21600
mp 2339 2161 21601
intro 21602
gen 21603
mp 122 2161 21604
intro 21605
dne 21606
intro 21607
intro 21608
gen 21609
gen 21610
mp 226 21530 21611
intro 21612
imp 1062 2087
all 21614
imp 221 21615
all 21616
imp 112 89
imp 21618 1248
all 21619
ind 221
mp 112 2161 8457
intro 21622
dne 21623
intro 21624
gen 21625
mp 21620 21621 21626
spec 189 17 5061
spec 11332 1 2161
imp 722 8215
spec 190 17 2161
spec 21630 1 21631
mp 136 21632 2161
subst 6162 208 5 10361 21633
mp 2339 2161 21634
intro 21635
mp 375 21629 21636
mp 367 21628 21637
subst 4269 208 5 10361 21638
mp 2343 2161 21639
intro 21640
gen 21641
mp 211 21531 21642
intro 21643
dne 21644
mp 2087 2161 21645
intro 21646
spec 112 6 2161
subst 2122 0 1 8524 21648
mp 2087 2161 21649
intro 21650
mp 207 21647 21651
intro 21652
dne 21653
intro 21654
gen 21655
intro 21656
gen 21657
mp 21617 21627 21658
mp 222 21613 21659
intro 21660
imp 21484 89
= 6 208
imp 21663 89
all 21664
imp 21665 89
imp 21662 21666
imp 213 21667
all 21668
imp 8504 89
= 0 208
imp 21671 89
all 21672
imp 21673 89
imp 21670 21674
ind 213
mp 8504 2161 7350
intro 21677
dne 21678
intro 21679
mp 21675 21676 21680
= 208 208
spec 21664 1 2161
refl 208
law 21684
mp 21682 21683 21685
intro 21686
intro 21687
intro 21688
gen 21689
mp 21669 21681 21690
mp 214 21661 21691
intro 21692
mp 201 21516 2161
spec 125 1 2161
spec 124 5 21695
subst 1203 5 1 2161 2596
mp 1000 21696 21697
mp 219 21694 21698
mp 11609 11610 21699
intro 21700
intro 21701
gen 21702
gen 21703
mp 205 21693 21704
intro 21705
nz 1
law 21707
= 21482 2294
+ 1 6
= 21710 10768
= 6 0
imp 21711 21712
+ 1 183
= 21714 13
= 183 5
imp 21715 21716
all 21717
spec 46 208 2161
spec 21718 0 21719
spec 21713 5 21720
= 21497 1
= 1 2296
refl 2294
law 21724
subst 21723 2294 5 2300 21725
subst 18954 5 2294 21726 2161
+ 17 2284
= 21728 1
+ 17 319
= 21730 18963
spec 16818 51 16819
spec 21731 1 21732
subst 21729 10793 18951 18961 21733
= 21497 25
subst 21735 208 319 11726 21502
subst 21722 17963 18951 21734 21736
subst 21722 18951 7 18973 21737
subst 21722 7 2294 21727 21738
mp 21709 21721 21739
mp 21484 21708 21740
mp 89 2161 21741
intro 21742
gen 21743
mp 194 2161 21744
intro 21745
dne 21746
intro 21747
gen 21748
mp 197 21706 21749
intro 21750
spec 8241 1 2161
+ 386 5
= 21753 208
= 1 150
refl 25
law 21756
subst 21755 25 5 2161 21757
subst 1203 5 25 21758 2596
= 21753 1
+ 51 42
s 25
s 150
= 1 21763
= 21763 1
+ 42 51
+ 9383 51
= 21767 1
+ 1 2598
spec 17964 17 17966
+ 1 2285
+ 5 2334
= 21772 8
refl 21771
law 21774
subst 21773 2285 2598 2604 21775
+ 9383 1
= 21777 16816
spec 22 17 16541
spec 21778 51 21779
subst 21768 21771 21769 21776 21780
subst 21768 21769 21761 21770 21781
s 42
= 1 21767
+ 42 0
s 21785
+ 9383 0
s 21787
= 21788 208
add0 42
law 21790
refl 21786
law 21792
subst 21789 21785 42 21791 21793
addS 42 0
law 21795
subst 21768 21786 21783 21794 21796
refl 21766
law 21798
subst 21784 21766 21783 21797 21799
= 21763 208
refl 21762
law 21802
subst 21801 25 42 9418 21803
subst 21765 21783 21766 21800 21804
subst 21765 21766 21761 21782 21805
subst 21764 21762 21761 21806 21803
+ 3962 5
= 21808 1
+ 51 150
= 21810 319
refl 18963
law 21812
subst 21811 25 42 9418 21813
= 21565 4000
spec 10795 17 10796
spec 21815 1 21816
subst 21809 18963 21761 21814 21817
= 21753 13
refl 184
law 21820
subst 21819 183 2598 2620 21821
subst 21760 18962 21761 21818 21822
subst 21760 21761 21762 21807 21823
subst 21754 25 5 21759 21824
mp 185 21752 21825
intro 21826
mp 8243 2161 21827
intro 21828
gen 21829
mp 122 2161 21830
intro 21831
dne 21832
intro 21833
gen 21834
gen 21835
mp 191 21751 21836
intro 21837
spec 145 1 2161
+ 128 5
= 21840 18
= 4020 128
= 4019 127
imp 21842 21843
= 14106 8
= 14105 5
imp 21845 21846
all 21847
spec 40 128 2161
spec 21848 17 21849
spec 21844 5 21850
+ 4019 17
= 21852 1
+ 1 9383
+ 148 5
= 1 21855
= 21855 1
+ 3956 5
= 21858 1
+ 5 2601
spec 32 127 16834
+ 17 4019
= 21862 25
refl 16816
law 21864
subst 21863 128 2601 21381 21865
+ 3956 1
+ 17 143
= 21867 21868
spec 16499 127 16500
spec 21869 1 21870
subst 21859 16816 21860 21866 21871
subst 21859 21860 21854 21861 21872
= 21855 13
refl 174
law 21875
subst 21874 150 9383 9700 21876
subst 21857 21777 21854 21873 21877
subst 21856 174 21854 21878 21876
+ 2601 5
+ 21304 17
= 21881 1
+ 1 150
+ 5 148
= 21884 8
refl 21883
law 21886
subst 21885 150 9383 9700 21887
+ 21304 1
= 21889 4003
spec 22 127 16541
spec 21890 5 21891
subst 21882 21883 21854 21888 21892
= 21852 42
refl 21840
law 21895
subst 21894 128 2601 21381 21896
subst 21853 21880 21854 21893 21897
subst 21853 21854 174 21879 21898
subst 21853 174 18 2161 21899
mp 21841 21851 21900
mp 129 21839 21901
intro 21902
mp 147 2161 21903
intro 21904
gen 21905
mp 177 2161 21906
intro 21907
dne 21908
intro 21909
gen 21910
gen 21911
gen 21912
mp 182 21838 21913
intro 21914
= 11947 161
imp 21916 89
all 21917
imp 21918 89
= 11959 1970
imp 21920 89
all 21921
imp 21922 89
+ 1866 1396
+ 1970 21924
= 21925 161
spec 21921 21924 2161
+ 1626 64
+ 3806 21928
= 21929 1788
= 1 16389
refl 562
law 21932
subst 21931 562 142 2161 21933
subst 2401 142 562 21934 8363
* 16389 5
+ 1626 21936
+ 3806 21937
* 16389 1
= 21938 21939
= 1 4019
refl 128
law 21942
subst 21941 128 17 2161 21943
subst 1276 17 128 21944 5851
= 21938 1
+ 1866 884
+ 3726 21947
+ 64 21948
* 562 128
* 16389 4019
= 1 21951
= 21951 1
+ 5 282
* 21954 2601
+ 17 599
* 21956 21304
= 21957 1
+ 64 1866
+ 3726 884
+ 21959 21960
+ 6557 1626
+ 949 5611
+ 21962 21963
= 21964 1
+ 1866 21960
+ 64 21966
+ 1626 21963
+ 6557 21968
= 21969 17207
+ 1626 16469
+ 949 11864
= 21971 21972
spec 19368 3726 19369
spec 21973 884 21974
refl 21967
law 21976
subst 21970 21966 21948 21975 21977
+ 21962 1
= 21979 21403
spec 17316 1866 17317
spec 21980 21960 21981
subst 21965 21967 21949 21978 21982
* 5 2601
* 282 2601
+ 21984 21985
* 17 21304
* 599 21304
+ 21987 21988
= 21989 1
+ 21959 21985
+ 21962 21988
= 21992 21979
= 21988 1
+ 1363 1970
+ 4669 3806
= 21996 1
+ 3726 1970
+ 949 3806
= 21999 16469
spec 17043 127 17044
refl 21998
law 22002
subst 22000 1970 884 22001 22003
+ 1 3806
= 21996 22005
refl 21995
law 22007
subst 22006 1363 3726 17045 22008
subst 21997 21998 21960 22004 22009
* 599 8
+ 4669 2377
= 22011 22012
spec 10168 1 10169
spec 22013 127 22014
subst 21994 21995 21960 22010 22015
refl 21991
law 22017
subst 21993 21985 21960 22016 22018
+ 1 21988
= 21989 22020
= 21987 1
+ 59 1866
+ 69 1626
= 22024 11865
refl 22023
law 22026
subst 22025 59 64 6474 22027
spec 16606 1 16607
spec 72 127 22029
subst 22022 22023 21959 22028 22030
refl 21986
law 22032
subst 22021 21984 21959 22031 22033
subst 21990 21991 21961 22019 22034
* 21956 1
+ 70 2377
= 22036 22037
* 150 1
+ 341 59
= 22039 22040
all 22041
spec 80 5 2161
spec 22042 282 22043
spec 22038 2601 22044
subst 21958 21986 21961 22035 22045
subst 21958 21961 21949 21983 22046
* 21954 128
* 21956 4019
= 22049 22036
refl 22048
law 22051
subst 22050 128 2601 21381 22052
* 1 4019
= 21951 22054
spec 9485 5 9486
refl 21950
law 22057
subst 22055 562 21954 22056 22058
subst 21953 22048 21955 22053 22059
subst 21953 21955 21949 22047 22060
subst 21952 21950 21949 22061 22058
+ 3726 1866
+ 64 22063
+ 884 22064
+ 949 1626
+ 6557 22066
+ 5611 22067
= 22068 1
+ 884 22063
+ 64 22070
+ 5611 22066
+ 6557 22072
= 22073 17207
= 22072 1
+ 884 1866
+ 3726 22076
+ 5611 1626
+ 949 22078
= 22079 16469
+ 5611 1
+ 1 5611
= 22081 22082
spec 15 884 2161
spec 22083 1866 22084
refl 22077
law 22086
subst 22080 22076 21947 22085 22087
+ 5611 16469
+ 949 22081
= 22089 22090
+ 6847 8
+ 6847 1
+ 5 22093
= 22092 22094
all 22095
spec 34 884 2161
spec 22096 3726 22097
spec 22091 1866 22098
subst 22075 22077 21948 22088 22099
refl 22071
law 22101
subst 22074 22070 21948 22100 22102
+ 5611 17207
+ 6557 22081
= 22104 22105
spec 22096 64 22097
spec 22106 22063 22107
subst 22069 22071 21949 22103 22108
* 562 1
+ 1866 22110
+ 884 22111
+ 5611 21937
= 22113 22081
= 21937 1
+ 64 3726
+ 1866 22116
+ 6557 949
+ 1626 22118
= 22119 1
+ 1866 3726
+ 64 22121
+ 1626 949
+ 6557 22123
= 22124 17207
spec 11866 3726 11867
refl 22122
law 22127
subst 22125 22121 22063 22126 22128
spec 21404 3726 21405
subst 22120 22122 22064 22129 22130
= 21937 11864
= 21936 1
* 21954 1
* 21956 5
= 22135 1
+ 59 1363
+ 69 4669
= 22138 1
+ 64 1363
+ 6557 4669
= 22141 17207
refl 22140
law 22143
subst 22142 1363 3726 17045 22144
= 22138 10137
refl 22137
law 22147
subst 22146 59 64 6474 22148
subst 22139 22140 22116 22145 22149
spec 22038 1 22044
subst 22136 22137 22116 22150 22151
= 21936 64
refl 22110
law 22154
subst 22153 562 21954 22056 22155
subst 22133 22134 22116 22152 22156
refl 22111
law 22158
subst 22132 22110 22116 22157 22159
subst 22115 22117 22064 22131 22160
refl 22112
law 22162
subst 22114 22111 22064 22161 22163
+ 1 21937
= 21938 22165
+ 1970 22111
refl 22167
law 22168
subst 22166 1970 884 22001 22169
subst 21946 22112 22065 22164 22170
subst 21946 22065 21949 22109 22171
subst 21946 21949 21950 22062 22172
subst 21940 128 17 21945 22173
subst 21930 562 142 21935 22174
mp 21926 21927 22175
intro 22176
mp 21923 2161 22177
intro 22178
gen 22179
mp 131 2161 22180
intro 22181
dne 22182
mp 21919 2161 22183
intro 22184
gen 22185
mp 146 2161 22186
intro 22187
dne 22188
intro 22189
intro 22190
gen 22191
gen 22192
gen 22193
gen 22194
mp 173 21915 22195
intro 22196
+ 3953 1
= 22198 148
imp 22199 89
all 22200
imp 22201 89
+ 1973 1
= 22203 3953
imp 22204 89
all 22205
imp 22206 89
+ 3953 8
= 22208 148
spec 22205 8 2161
+ 1973 18
= 22211 2601
+ 16389 1
= 22211 22213
= 22211 1
+ 5 3994
+ 1 22216
+ 562 128
+ 16389 4019
= 1 22219
= 22219 1
+ 21954 2601
+ 21956 21304
= 22223 1
+ 1 3994
+ 5 22225
spec 32 3994 16834
+ 282 2601
+ 5 22228
+ 599 21304
+ 17 22230
= 22231 25
= 22230 1
+ 1 3953
+ 5 1973
= 22235 8
spec 9485 127 9486
refl 22234
law 22238
subst 22236 3953 3994 22237 22239
+ 606 8
+ 5 6135
= 22241 22242
all 22243
spec 34 282 2161
spec 22244 1 22245
spec 3981 127 22246
subst 22233 22234 22225 22240 22247
refl 22229
law 22249
subst 22232 22228 22225 22248 22250
+ 21956 1
+ 17 3979
= 22252 22253
spec 16499 282 16500
spec 22254 2601 22255
subst 22224 22229 22226 22251 22256
subst 22224 22226 22217 22227 22257
+ 21954 128
+ 21956 4019
= 22260 22252
refl 22259
law 22262
subst 22261 128 2601 21381 22263
+ 1 4019
= 22219 22265
refl 22218
law 22267
subst 22266 562 21954 22056 22268
subst 22221 22259 22222 22264 22269
subst 22221 22222 22217 22258 22270
subst 22220 22218 22217 22271 22268
+ 3994 13
+ 142 599
+ 22274 9818
= 22275 1
+ 1 21954
+ 127 22277
+ 5 21956
+ 142 22279
= 22280 1
+ 127 21954
+ 1 22282
+ 142 21956
+ 5 22284
= 22285 8
+ 142 25
= 22287 21868
spec 16974 5 16975
spec 22288 282 22289
refl 22283
law 22291
subst 22286 22282 22216 22290 22292
spec 4004 21954 16982
subst 22281 22283 22217 22293 22294
+ 282 13
+ 127 22296
+ 599 9818
+ 142 22298
= 22299 143
= 22298 1
+ 1 562
+ 5 16389
= 22303 8
refl 22302
law 22305
subst 22304 562 21954 22056 22306
spec 3981 5 22246
subst 22301 22302 22277 22307 22308
refl 22297
law 22310
subst 22300 22296 22277 22309 22311
+ 22274 1
+ 142 3979
= 22313 22314
= 9886 16971
all 22316
spec 23 127 2161
spec 22317 282 22318
spec 22315 13 22319
subst 22276 22297 22278 22312 22320
subst 22276 22278 22217 22295 22321
+ 3994 8
+ 22274 18
= 22324 22313
refl 22323
law 22326
subst 22325 8 13 9840 22327
+ 1 18
= 22211 22329
refl 22208
law 22331
subst 22330 3953 3994 22237 22332
subst 22215 22323 22273 22328 22333
subst 22215 22273 22217 22322 22334
subst 22215 22217 22218 22272 22335
subst 22214 128 17 21945 22336
subst 22212 562 142 21935 22337
mp 22209 22210 22338
intro 22339
mp 22207 2161 22340
intro 22341
gen 22342
mp 131 2161 22343
intro 22344
dne 22345
mp 22202 2161 22346
intro 22347
gen 22348
mp 146 2161 22349
intro 22350
dne 22351
intro 22352
intro 22353
gen 22354
gen 22355
gen 22356
gen 22357
mp 160 22197 22358
intro 22359
= 4002 17
spec 2908 8 2161
+ 282 18
= 22363 1
= 22363 13
= 1 14105
subst 22366 4019 127 2161 14231
subst 2138 127 4019 22367 2765
+ 1 21304
+ 14105 5
= 1 22370
= 22370 1
+ 14406 5
= 22373 1
+ 5 8351
spec 32 142 16834
+ 17 562
= 22377 25
spec 3969 1 3970
refl 4003
law 22380
subst 22378 143 8351 22379 22381
+ 14406 1
+ 17 2906
= 22383 22384
spec 16499 142 16500
spec 22385 1 22386
subst 22374 4003 22375 22382 22387
subst 22374 22375 22369 22376 22388
= 22370 13
spec 3969 5 3970
refl 4020
law 22392
subst 22390 4019 21304 22391 22393
subst 22372 21889 22369 22389 22394
subst 22371 4020 22369 22395 22393
+ 142 13
+ 282 9818
= 22398 1
+ 5 14105
= 22400 8
refl 22265
law 22402
subst 22401 4019 21304 22391 22403
spec 3982 1 3983
spec 16973 5 22405
subst 22399 22265 22369 22404 22406
= 22363 2906
refl 4002
law 22409
subst 22408 8 13 9840 22410
subst 22364 22397 22369 22407 22411
subst 22364 22369 4020 22396 22412
subst 22365 4019 127 22368 22413
subst 22364 128 17 21945 22414
mp 22361 22362 22415
intro 22416
mp 2910 2161 22417
intro 22418
gen 22419
mp 131 2161 22420
intro 22421
dne 22422
mp 16074 2161 22423
intro 22424
gen 22425
mp 131 2161 22426
intro 22427
dne 22428
intro 22429
intro 22430
gen 22431
gen 22432
gen 22433
mp 141 22360 22434
intro 22435
= 2294 1
spec 121 0 2161
= 2296 1
subst 22439 5 1 2161 2300
mp 22437 22438 22440
intro 22441
intro 22442
gen 22443
gen 22444
mp 126 22436 22445
intro 22446
= 10879 208
spec 115 51 2161
= 1 6
subst 22450 208 319 11726 21685
subst 11704 319 208 22451 11702
mp 22448 22449 22452
intro 22453
gen 22454
mp 118 22447 22455
intro 22456
spec 110 1 2161
mp 3 22458 7930
intro 22459
gen 22460
mp 113 22457 22461
intro 22462
= 10768 1
spec 105 0 2161
mp 22464 22465 11708
intro 22466
gen 22467
mp 108 22463 22468
intro 22469
* 1 0
= 22471 0
spec 100 0 2161
mul0 1
law 22474
mp 22472 22473 22475
intro 22476
gen 22477
mp 103 22470 22478
intro 22479
spec 95 1 2161
mp 56 22481 11719
intro 22482
gen 22483
mp 98 22480 22484
intro 22485
spec 90 51 2161
mp 53 22487 12344
intro 22488
gen 22489
mp 93 22486 22490
intro 22491
* 69 208
* 17 236
= 22493 22494
imp 84 22495
all 22496
* 59 0
* 5 22471
= 22498 22499
ind 84
* 69 0
= 22502 1
= 7718 70
= 1 8506
refl 22471
law 22506
subst 22505 22471 0 22475 22507
refl 8506
law 22509
subst 22504 0 22471 22508 22510
= 1 7718
mul0 5
law 22513
subst 22512 8506 0 22514 22510
subst 4597 8506 22499 22511 22515
mul0 59
law 22517
subst 22503 0 22499 22516 22518
mp 22500 22501 22519
* 436 6
= 22521 1
+ 82 69
* 436 5
+ 22524 436
= 22525 1
+ 83 69
+ 19583 436
= 22528 1
+ 59 5
* 17 22530
+ 69 17
* 127 22532
= 22533 341
= 1 21278
mulS 5 1
law 22536
refl 236
law 22538
subst 22535 236 22530 22537 22539
refl 22531
law 22541
subst 22534 22530 236 22540 22542
= 1 22533
* 127 1261
+ 19583 341
= 22545 22546
spec 17381 59 17382
spec 22547 5 22548
subst 22544 22531 22527 22549 22542
subst 22529 22531 22494 22543 22550
= 22525 18767
refl 22523
law 22553
subst 22552 82 83 2161 22554
subst 22526 22527 22494 22551 22555
mulS 69 1
law 22557
subst 22522 22523 22494 22556 22558
intro 22559
gen 22560
mp 22497 22520 22561
gen 22562
gen 22563
mp 87 22492 22564
intro 22565
* 9850 5
= 22567 1
* 1 18
* 5 9850
= 22570 1
+ 4938 64
+ 1866 6557
= 22573 1
+ 70 64
+ 163 6557
= 22576 7678
spec 66 1 2161
spec 65 5 22578
refl 22575
law 22580
subst 22577 64 59 22579 22581
= 22573 21357
spec 65 17 22578
refl 22572
law 22585
subst 22583 4938 70 22584 22586
subst 22574 22575 77 22582 22587
* 5 128
+ 1866 59
= 22589 22590
spec 73 17 12351
spec 22591 5 22592
subst 22571 22572 77 22588 22593
* 9850 1
* 1 9850
= 22595 22596
spec 66 18 2161
spec 22597 1 22598
subst 22568 22569 77 22594 22599
gen 22600
gen 22601
gen 22602
mp 81 22566 22603
intro 22604
* 17 21482
+ 69 235
= 22606 22607
imp 72 22608
all 22609
* 5 10768
+ 59 8506
= 22611 22612
ind 72
* 17 2294
= 22615 1
= 69 1
+ 59 0
+ 69 0
= 22619 1261
refl 22618
law 22621
subst 22620 0 8506 22515 22622
= 1 22619
add0 59
law 22625
subst 22624 22618 59 22626 22622
subst 22617 22618 22612 22623 22627
= 22615 70
refl 22611
law 22630
subst 22629 10768 1 11708 22631
subst 22616 59 22612 22628 22632
mp 22613 22614 22633
* 127 21497
= 22635 1
* 17 9
* 127 21495
= 22638 1
+ 68 17
* 127 18
+ 22641 127
= 22642 1
+ 71 17
+ 436 163
+ 22645 127
= 22646 1
+ 70 17
+ 69 22648
+ 163 127
+ 436 22650
= 22651 1459
mulS 17 1
law 22653
subst 21199 235 22648 22654 21201
refl 22649
law 22656
subst 22652 22648 235 22655 22657
+ 22645 1
+ 436 7678
= 22659 22660
+ 7983 1
+ 1490 8
= 22662 22663
all 22664
spec 23 69 2161
spec 22665 70 22666
spec 22661 17 22667
subst 22647 22649 22607 22658 22668
= 22642 2601
refl 22640
law 22671
subst 22670 68 71 2161 22672
subst 22643 22644 22607 22669 22673
mulS 17 8
law 22675
subst 22639 22640 22607 22674 22676
= 22635 341
refl 22606
law 22679
subst 22678 21482 9 21500 22680
subst 22636 22637 22607 22677 22681
intro 22682
gen 22683
mp 22610 22634 22684
gen 22685
gen 22686
mp 75 22605 22687
intro 22688
= 236 20343
imp 65 22690
all 22691
= 22471 48
ind 65
= 8506 1
subst 12874 48 0 12873 12876
subst 22695 0 48 22696 22475
mp 22693 22694 22697
= 21278 1
= 22532 1
+ 64 5
* 6 17
= 1 22702
spec 62 1 2161
spec 61 5 22704
refl 20343
law 22706
subst 22703 20343 22701 22705 22707
= 22532 42
refl 22530
law 22710
subst 22709 59 64 2161 22711
subst 22700 22701 20343 22708 22712
subst 22699 22530 20343 22713 22537
intro 22714
gen 22715
mp 22692 22698 22716
gen 22717
mp 67 22689 22718
intro 22719
* 6 208
+ 236 208
= 22721 22722
imp 61 22723
all 22724
+ 22471 0
= 20461 22726
ind 61
= 20465 1
+ 8506 0
= 1 22730
add0 22471
law 22732
refl 22726
law 22734
subst 22731 22726 22471 22733 22735
subst 4597 22471 22726 22736 22508
subst 22729 0 22726 22737 20469
mp 22727 22728 22738
* 183 6
= 22740 1
+ 8256 183
= 22742 1
+ 60 6
+ 69 5
+ 22745 183
= 22746 1
+ 60 5
s 22748
+ 22745 17
s 22750
= 22751 1
+ 22530 1
s 22753
+ 22532 5
s 22755
= 22756 1
+ 22530 208
+ 22532 6
= 22759 21710
refl 22758
law 22761
subst 22760 22530 236 22540 22762
= 1 22759
addS 22530 1
law 22765
subst 22764 22758 22754 22766 22762
subst 22757 22758 22722 22763 22767
= 22751 208
+ 22745 1
+ 1261 5
= 22770 22771
+ 532 1
+ 1459 5
= 22773 22774
all 22775
spec 29 59 2161
spec 22776 1 22777
spec 22772 5 22778
refl 22749
law 22780
subst 22769 22748 22753 22779 22781
subst 22752 22754 22722 22768 22782
addS 60 5
law 22784
subst 22747 22749 22722 22783 22785
= 22742 21714
subst 22787 58 60 2161 20585
subst 22743 22744 22722 22786 22788
mulS 6 1
law 22790
subst 22741 20583 22722 22789 22791
intro 22792
gen 22793
mp 22725 22739 22794
gen 22795
mp 63 22720 22796
intro 22797
* 51 208
= 22799 208
imp 56 22800
all 22801
* 51 0
= 22803 0
ind 56
mul0 51
law 22806
mp 22804 22805 22807
* 51 6
= 22809 1
+ 55 51
+ 248 51
= 22812 1
+ 55 0
s 22814
+ 248 0
s 22816
= 22817 1
subst 11718 55 1 2161 11721
= 22817 208
add0 55
law 22821
refl 22815
law 22823
subst 22820 22814 55 22822 22824
subst 22818 11691 208 22819 22825
addS 55 0
law 22827
subst 22813 22815 208 22826 22828
mulS 51 1
law 22830
subst 22810 22811 208 22829 22831
intro 22832
gen 22833
mp 22802 22808 22834
mp 57 22798 22835
intro 22836
= 12340 1
+ 22471 1
+ 8506 5
= 22840 1
= 22840 13
refl 22839
law 22843
subst 22842 22471 0 22475 22844
subst 22841 2 1 7930 22845
mulS 1 0
law 22847
subst 22838 22839 1 22846 22848
gen 22849
mp 54 22837 22850
intro 22851
* 0 208
= 22853 0
imp 49 22854
all 22855
= 1048 0
ind 49
mp 22857 22858 12497
* 0 6
= 22860 1
+ 48 0
+ 7933 0
= 22863 1
add0 48
law 22865
subst 22864 48 0 2161 22866
mulS 0 1
law 22868
subst 22861 22862 0 22867 22869
intro 22870
gen 22871
mp 22856 22859 22872
mp 50 22852 22873
intro 22874
= 128 25
imp 22876 5841
= 143 8
imp 22878 8002
all 22879
spec 40 17 2161
spec 22880 5 22881
spec 22877 1 22882
= 150 1
= 9383 1
spec 14 5 11701
subst 22885 13 8 22886 2161
subst 22884 42 8 22887 9418
mp 36 22883 22888
intro 22889
gen 22890
gen 22891
gen 22892
mp 47 22875 22893
intro 22894
+ 17 208
= 22896 21482
imp 22897 37
imp 38 22898
all 22899
= 2294 10768
imp 22901 119
ind 38
subst 22439 10768 1 11708 2161
subst 1506 2294 1 22904 21726
intro 22905
mp 22902 22903 22906
= 21762 9
inj 25 8
law 22909
+ 127 6
= 22911 1
subst 22912 21482 9 21500 2161
= 1 22911
addS 17 1
law 22915
refl 22896
law 22917
subst 22914 22896 21762 22916 22918
subst 21765 22896 9 22913 22919
mp 22908 22910 22920
mp 36 2161 22921
intro 22922
intro 22923
gen 22924
mp 22900 22907 22925
gen 22926
gen 22927
mp 41 22895 22928
intro 22929
+ 127 18
= 22931 1
+ 9850 5
= 22933 1
+ 9818 1
+ 9940 1
= 22936 17234
spec 16499 17 16500
spec 22937 1 22938
= 22933 13
spec 2602 5 2603
refl 19
law 22942
subst 22940 18 9818 22941 22943
subst 22934 22935 31 22939 22944
= 1 22933
+ 9850 1
= 22947 17233
spec 4022 5 4023
spec 22948 1 22949
subst 22946 19 20 22950 22943
subst 22932 19 31 22945 22951
gen 22952
gen 22953
gen 22954
mp 35 22930 22955
intro 22956
+ 17 13
+ 150 17
= 1 22959
spec 4022 1 4023
spec 16498 5 22961
refl 26
law 22963
subst 22960 26 22958 22962 22964
= 22931 128
refl 20
law 22967
subst 22966 8 13 9840 22968
subst 22932 22958 26 22965 22969
subst 22934 20 26 22970 22950
gen 22971
gen 22972
gen 22973
mp 30 22957 22974
intro 22975
+ 18 208
+ 17 21482
= 22977 22978
imp 21 22979
all 22980
+ 8 0
+ 5 10768
= 22982 22983
ind 21
+ 18 0
= 22986 1
= 18 25
= 1 2294
refl 10768
law 22990
subst 22989 10768 1 11708 22991
refl 8
law 22993
subst 22988 1 10768 22992 22994
add0 8
law 22996
subst 22987 8 22983 22995 22997
mp 22984 22985 22998
+ 9850 6
= 23000 1
s 19
s 22933
= 23003 1
s 20
s 22931
= 23006 1
+ 17 9
+ 127 21495
= 23009 128
refl 23008
law 23011
subst 23010 9 21482 21503 23012
= 1 23009
addS 17 8
law 23015
subst 23014 23008 23005 23016 23012
subst 23007 23008 22978 23013 23017
= 23003 208
refl 23002
law 23020
subst 23019 19 20 2161 23021
subst 23004 23005 22978 23018 23022
addS 18 1
law 23024
subst 23001 23002 22978 23023 23025
intro 23026
gen 23027
mp 22981 22999 23028
gen 23029
gen 23030
mp 24 22976 23031
intro 23032
= 21482 18946
imp 14 23034
all 23035
= 10768 2
ind 14
= 1 9876
refl 2
law 23040
subst 23039 2 1 7930 23041
subst 22437 1 2 23042 11708
mp 23037 23038 23043
s 13
= 1 18949
spec 11 1 2161
spec 10 5 23047
subst 23046 18946 23045 23048 18978
= 21495 208
refl 9
law 23051
subst 23050 8 13 2161 23052
subst 21496 23045 18946 23049 23053
subst 21722 9 18946 23054 21500
intro 23055
gen 23056
mp 23036 23044 23057
gen 23058
mp 16 23033 23059
intro 23060
+ 6 208
s 21482
= 23062 23063
imp 10 23064
all 23065
+ 208 0
= 23067 11705
ind 10
+ 6 0
= 23070 1
subst 21663 1 10768 22992 21685
add0 208
law 23073
subst 23071 208 11705 23072 23074
mp 23068 23069 23075
+ 183 6
= 23077 1
s 7
s 18952
= 23080 1
s 9
s 21495
= 23083 208
refl 23082
law 23085
subst 23084 9 21482 21503 23086
= 23080 208
refl 23079
law 23089
subst 23088 7 9 2161 23090
subst 23081 23082 23063 23087 23091
addS 6 1
law 23093
subst 23078 23079 23063 23092 23094
intro 23095
gen 23096
mp 23066 23076 23097
gen 23098
mp 12 23061 23099
intro 23100
+ 0 208
= 23102 208
imp 3 23103
all 23104
= 12492 0
ind 3
mp 23106 23107 12494
+ 0 6
= 23109 1
s 2
s 9876
= 23112 208
refl 23111
law 23114
subst 23113 2 1 2161 23115
addS 0 1
law 23117
subst 23110 23111 208 23116 23118
intro 23119
gen 23120
mp 23105 23108 23121
mp 4 23101 23122"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 1
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 5
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 13
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 11
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 10
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 5
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 13 result9
    (link Peanis.Theory.pa target part9.rest 11 result10
    (link Peanis.Theory.pa target part10.rest 3 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 10 result15
    (link Peanis.Theory.pa target part15.rest 5 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n2 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (n2 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))) → False) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n2 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (n2 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n5))) + n3)))))))) → (n0 = n3))))))))) :=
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
