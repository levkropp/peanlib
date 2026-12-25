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
= 4 5
bot
imp 6 7
all 8
imp 9 7
* 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
= 3 1
imp 17 7
= 3 5
imp 18 19
imp 16 20
all 21
imp 22 7
imp 10 23
imp 24 7
= 12 1
imp 26 7
= 5 1
imp 28 7
* 1 5
s 30
= 4 31
imp 32 7
all 33
imp 34 7
* 3 31
+ 36 1
= 12 37
imp 38 7
all 39
imp 40 7
imp 41 7
imp 35 42
imp 43 7
s 12
+ 45 3
= 46 2
imp 47 7
all 48
imp 49 7
s 5
+ 51 3
v n3
* 45 53
s 54
= 52 55
imp 56 7
all 57
imp 58 7
v n4
* 3 55
+ 61 5
= 60 62
imp 63 7
all 64
imp 65 7
imp 66 7
imp 59 67
imp 68 7
v n6
* 5 70
s 71
+ 72 3
s 45
* 74 53
s 75
= 73 76
imp 77 7
all 78
imp 79 7
* 3 76
+ 81 71
= 60 82
imp 83 7
all 84
imp 85 7
imp 86 7
imp 80 87
imp 88 7
imp 69 89
imp 50 90
all 91
all 92
s 53
+ 94 3
s 2
* 96 5
s 97
= 95 98
imp 99 7
all 100
imp 101 7
* 3 98
+ 103 53
= 12 104
imp 105 7
all 106
imp 107 7
imp 108 7
imp 102 109
imp 110 7
imp 111 7
imp 93 112
imp 113 7
imp 114 7
imp 44 115
imp 116 7
imp 117 7
all 118
imp 119 7
imp 120 7
all 121
imp 122 7
* 53 12
= 124 3
imp 123 125
all 126
= 12 3
= 5 3
imp 129 7
imp 128 130
imp 131 7
imp 127 132
imp 132 127
imp 134 7
imp 133 135
imp 136 7
imp 29 137
imp 27 138
imp 25 139
all 140
all 141
all 142"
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
= 247 127
imp 248 89
all 249
imp 250 89
= 59 142
imp 252 89
all 253
imp 254 89
= 1 51
imp 256 89
= 1 127
imp 257 258
imp 255 259
all 260
imp 261 89
imp 251 262
imp 263 89
= 5 51
imp 265 89
* 17 17
= 59 267
* 127 1
= 269 17
imp 270 89
all 271
imp 272 89
= 5 17
= 1 17
imp 275 89
imp 274 276
imp 277 89
imp 273 278
imp 268 279
imp 257 280
imp 266 281
imp 264 282
all 283
all 284
all 285
imp 231 89
all 287
imp 288 89
imp 289 206
all 290
= 59 17
imp 292 89
all 293
imp 294 89
imp 295 295
imp 102 296
all 297
imp 298 89
imp 92 299
imp 300 89
imp 301 89
imp 102 302
imp 303 89
all 304
+ 51 1
= 306 5
imp 307 89
all 308
imp 309 89
imp 310 212
all 311
= 306 6
imp 313 89
all 314
imp 315 89
all 316
s 127
= 7 318
imp 319 89
all 320
imp 321 89
* 318 1
+ 323 5
= 324 17
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
imp 331 89
all 332
imp 333 89
all 334
all 335
= 7 127
imp 337 89
all 338
imp 339 89
+ 69 1
= 341 127
imp 342 89
imp 340 343
imp 344 89
imp 345 89
all 346
imp 347 89
imp 348 89
all 349
imp 350 89
imp 310 351
all 352
all 353
= 17 0
imp 355 258
= 306 127
imp 357 89
all 358
imp 359 89
+ 269 5
= 361 142
imp 362 89
all 363
imp 364 89
imp 365 89
imp 340 366
imp 367 89
imp 360 368
imp 369 89
imp 356 370
imp 371 89
imp 345 372
all 373
all 374
all 375
all 376
= 5 0
imp 378 275
= 306 17
imp 380 89
all 381
imp 382 89
= 7 17
imp 384 89
all 385
imp 386 89
+ 70 5
= 388 127
imp 389 89
all 390
imp 391 89
imp 392 89
imp 387 393
imp 394 89
imp 383 395
imp 396 89
imp 379 397
imp 398 89
imp 399 89
all 400
imp 401 89
all 402
all 403
imp 188 123
all 405
all 406
= 59 127
imp 408 89
all 409
imp 410 89
imp 411 295
imp 255 412
all 413
imp 414 89
imp 295 415
imp 416 89
imp 417 89
imp 411 418
imp 419 89
imp 255 295
imp 411 421
all 422
imp 423 89
imp 411 424
imp 425 89
imp 426 89
imp 295 427
imp 428 89
imp 420 429
all 430
all 431
all 432
= 269 18
imp 434 89
all 435
imp 436 89
= 269 5
imp 438 89
all 439
imp 440 89
imp 437 441
imp 273 442
all 443
all 444
all 445
imp 437 273
imp 441 447
all 448
all 449
all 450
+ 17 163
+ 0 269
= 452 453
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
= 70 5
imp 461 89
all 462
imp 463 89
imp 460 464
all 465
all 466
v n5
* 468 5
+ 142 469
* 468 1
+ 127 471
= 470 472
imp 473 89
all 474
imp 475 89
imp 476 89
all 477
imp 478 89
+ 127 469
+ 17 471
= 480 481
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
= 470 481
imp 489 89
all 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 488 495
imp 479 496
all 497
all 498
all 499
all 500
* 142 5
+ 127 502
* 142 1
+ 17 504
= 503 505
imp 506 89
all 507
imp 508 89
imp 509 89
all 510
imp 511 89
+ 17 502
+ 127 504
= 513 514
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 512 521
all 522
all 523
all 524
= 504 127
imp 526 89
all 527
imp 528 89
imp 512 488
imp 529 530
all 531
all 532
all 533
all 534
imp 464 460
all 536
all 537
= 59 468
imp 539 89
all 540
imp 541 89
imp 542 295
imp 255 543
all 544
imp 545 89
imp 255 546
imp 547 89
imp 548 89
imp 411 549
imp 550 89
imp 411 543
all 552
imp 553 89
imp 255 554
imp 555 89
imp 556 89
imp 295 557
imp 558 89
imp 551 559
imp 479 560
all 561
all 562
all 563
all 564
imp 355 378
= 7 142
imp 567 89
all 568
imp 569 89
* 127 17
+ 571 1
= 572 142
imp 573 89
imp 570 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 360 579
imp 580 89
imp 566 581
imp 582 89
imp 345 583
all 584
all 585
all 586
all 587
imp 378 206
imp 383 348
imp 590 89
imp 589 591
imp 592 89
imp 593 89
all 594
imp 595 89
all 596
all 597
imp 215 387
all 599
all 600
s 142
+ 602 1
s 468
= 603 604
imp 605 89
all 606
imp 607 89
* 602 5
+ 609 127
= 610 468
* 602 1
+ 612 17
= 613 468
imp 614 219
imp 611 615
imp 608 616
all 617
all 618
all 619
all 620
all 621
all 622
+ 318 1
= 624 468
imp 625 89
all 626
imp 627 89
* 142 127
+ 629 17
= 630 468
imp 631 89
imp 628 632
imp 633 89
= 7 468
imp 635 89
all 636
imp 637 89
+ 502 1
= 639 468
imp 640 89
imp 638 641
imp 642 89
= 127 5
= 17 1
imp 645 89
imp 644 646
imp 647 89
imp 643 648
imp 634 649
all 650
all 651
all 652
all 653
all 654
all 655
imp 372 345
imp 583 657
imp 360 658
all 659
all 660
all 661
all 662
imp 372 342
imp 583 664
all 665
all 666
all 667
all 668
+ 142 269
= 452 670
imp 671 89
all 672
imp 673 89
imp 674 89
all 675
imp 676 89
imp 399 677
all 678
all 679
all 680
= 127 0
imp 682 274
= 306 142
imp 684 89
all 685
imp 686 89
= 184 142
imp 688 89
all 689
imp 690 89
+ 504 17
= 692 127
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 687 699
imp 700 89
imp 683 701
imp 702 89
imp 542 421
all 704
imp 705 89
imp 411 706
imp 707 89
imp 708 89
imp 255 709
imp 710 89
imp 559 711
imp 703 712
all 713
all 714
all 715
all 716
= 25 127
imp 718 89
all 719
imp 720 89
imp 420 89
all 722
imp 723 89
imp 721 724
all 725
all 726
all 727
all 724
all 729
imp 464 441
imp 273 731
all 732
all 733
all 734
* 571 1
= 736 163
imp 737 89
all 738
imp 739 89
imp 464 740
all 741
all 742
all 743
imp 355 89
imp 740 464
imp 745 746
all 747
all 748
all 749
= 269 468
imp 751 89
all 752
imp 753 89
= 269 142
imp 755 89
all 756
imp 757 89
v n6
= 59 759
imp 760 89
all 761
imp 762 89
imp 542 255
imp 763 764
all 765
imp 766 89
imp 758 767
imp 768 89
imp 769 89
imp 754 770
imp 771 89
* 17 468
= 59 773
imp 774 89
all 775
imp 776 89
* 17 142
= 59 778
imp 779 89
all 780
imp 781 89
* 17 127
= 59 783
imp 784 89
all 785
imp 786 89
imp 782 787
imp 777 788
imp 772 789
all 790
all 791
all 792
all 793
all 794
imp 119 464
all 796
all 797
imp 295 256
imp 411 799
all 800
= 55 17
imp 802 89
all 803
imp 804 89
= 59 51
imp 806 89
all 807
imp 808 89
imp 295 809
imp 411 810
all 811
imp 812 89
imp 97 813
imp 814 89
imp 815 89
imp 805 816
imp 817 89
imp 801 818
all 819
all 820
= 269 69
imp 822 89
all 823
imp 824 89
imp 273 825
all 826
all 827
all 828
imp 411 256
imp 295 830
all 831
= 59 571
imp 833 89
all 834
imp 835 89
imp 836 411
imp 411 836
imp 838 89
imp 837 839
imp 840 89
imp 832 841
all 842
all 843
all 844
imp 255 256
imp 295 846
all 847
imp 836 295
imp 295 836
imp 850 89
imp 849 851
imp 852 89
imp 848 853
all 854
all 855
all 856
imp 273 89
imp 858 441
imp 825 859
imp 859 825
imp 861 89
imp 860 862
imp 863 89
imp 264 864
all 865
all 866
all 867
imp 268 278
imp 257 869
imp 266 870
imp 264 871
all 872
all 873
all 874
= 306 69
imp 876 89
all 877
imp 878 89
imp 310 879
imp 383 880
all 881
all 882
= 25 69
imp 884 89
all 885
imp 886 89
imp 310 887
all 888
all 889
= 8 127
imp 891 89
all 892
imp 893 89
imp 894 295
imp 310 895
all 896
imp 136 89
imp 897 898
imp 899 89
imp 900 89
imp 310 901
imp 902 89
imp 903 89
all 904
imp 905 89
all 906
all 907
* 183 127
s 909
= 7 910
imp 911 89
all 912
imp 913 89
* 910 1
+ 915 5
= 916 142
imp 917 89
all 918
imp 919 89
imp 920 89
imp 914 921
imp 922 89
* 1 910
+ 924 5
= 142 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 914 930
imp 931 89
imp 923 932
all 933
all 934
all 935
all 936
imp 932 89
all 938
imp 939 89
all 940
all 941
all 942
* 5 5
* 5 944
s 945
= 58 946
imp 947 89
all 948
imp 949 89
imp 310 950
all 951
* 571 59
* 163 70
= 953 954
all 955
all 956
all 957
all 958
= 8 142
imp 960 89
all 961
imp 962 89
imp 963 542
imp 310 964
all 965
* 183 468
s 967
* 968 5
* 318 468
s 970
* 971 1
s 972
= 969 973
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 387 980
imp 721 981
imp 966 982
imp 687 983
all 984
all 985
all 986
all 987
s 70
* 5 989
+ 990 1
* 17 991
s 992
s 69
* 994 989
= 993 995
all 996
all 997
all 998
imp 219 411
imp 310 1000
all 1001
* 6 142
s 1003
* 1004 1
* 318 142
s 1006
* 1007 17
s 1008
= 1005 1009
imp 1010 89
all 1011
imp 1012 89
imp 340 1013
all 1014
imp 1015 89
all 1016
imp 1017 89
imp 1002 1018
imp 383 1019
all 1020
all 1021
s 323
+ 571 5
* 1023 1024
+ 17 1025
* 1 1024
+ 1027 17
* 1028 318
+ 1029 5
= 1026 1030
all 1031
all 1032
all 1033
all 1034
= 184 1007
imp 1036 89
all 1037
imp 1038 89
* 1 1007
+ 1040 17
= 468 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
imp 1039 1046
imp 1047 89
* 1007 1
= 1049 5
imp 1050 89
all 1051
imp 1052 89
+ 468 5
= 1054 1041
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
imp 1039 1059
imp 1060 89
imp 1053 1061
imp 1048 1062
all 1063
all 1064
all 1065
all 1066
all 1067
imp 894 255
imp 310 1069
all 1070
= 5 1041
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1039 1076
imp 1077 89
= 184 468
imp 1079 89
all 1080
imp 1081 89
* 183 759
s 1083
= 7 1084
imp 1085 89
all 1086
imp 1087 89
v n7
* 1 1084
+ 1090 5
= 1089 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1088 1096
imp 1097 89
= 127 1091
imp 1099 89
all 1100
imp 1101 89
imp 1102 89
imp 1088 1103
imp 1104 89
imp 1098 1105
imp 1082 1106
all 1107
all 1108
imp 1109 89
imp 1078 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
imp 894 1115
imp 1071 1116
imp 360 1117
all 1118
all 1119
all 1120
all 1121
imp 932 963
all 1123
all 1124
all 1125
all 1126
= 184 318
imp 1128 89
all 1129
imp 1130 89
+ 323 17
= 1132 142
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
imp 1131 1137
imp 1138 89
= 324 142
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
imp 322 1144
imp 1145 89
imp 1146 119
imp 1139 1147
all 1148
all 1149
all 1150
all 1151
imp 932 923
all 1153
all 1154
all 1155
all 1156
= 7 1007
imp 1158 89
all 1159
imp 1160 89
+ 1040 5
= 468 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
imp 1161 1167
imp 1168 89
imp 1169 119
imp 1048 1170
all 1171
all 1172
all 1173
all 1174
all 1175
= 143 5
imp 1177 89
all 1178
imp 1179 89
* 183 142
s 1181
= 7 1182
imp 1183 89
all 1184
imp 1185 89
* 1 1182
+ 1187 5
= 127 1188
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 1186 1193
imp 1194 89
imp 1098 1195
imp 1082 1196
all 1197
all 1198
imp 1199 89
all 1200
imp 1201 89
imp 1180 1202
imp 897 1203
imp 310 1204
all 1205
all 1206
all 1207
all 1208
s 609
= 624 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 127
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
= 184 759
imp 1224 89
all 1225
imp 1226 89
* 183 1089
s 1228
= 7 1229
imp 1230 89
all 1231
imp 1232 89
v n8
* 1 1229
+ 1235 5
= 1234 1236
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1233 1241
imp 1242 89
imp 1243 932
imp 1227 1244
all 1245
all 1246
imp 1247 89
imp 1223 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
all 1256
all 1257
all 1258
all 1259
* 183 1234
s 1261
= 7 1262
imp 1263 89
all 1264
imp 1265 89
v n9
* 1 1262
+ 1268 5
= 1267 1269
imp 1270 89
all 1271
imp 1272 89
imp 1273 89
imp 1266 1274
imp 1275 89
imp 1276 1098
imp 1082 1277
all 1278
all 1279
= 184 127
imp 1281 89
all 1282
imp 1283 89
= 468 1188
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
imp 1186 1289
imp 1290 89
imp 1291 1098
imp 1284 1292
imp 1280 1293
all 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
* 51 5
s 1302
= 247 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 51
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
* 5 1089
s 1317
+ 1318 1
s 183
* 1320 127
s 1321
= 1319 1322
imp 1323 89
all 1324
imp 1325 89
* 1 1322
+ 1327 1317
= 142 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
imp 932 1335
imp 1227 1336
all 1337
all 1338
imp 1223 89
imp 1339 1340
imp 1341 89
imp 1342 89
imp 1316 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
s 759
= 184 1352
imp 1353 89
all 1354
imp 1355 89
imp 1356 1336
all 1357
all 1358
* 127 468
s 1360
+ 1361 1
s 602
* 1363 5
s 1364
= 1362 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 1360
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
imp 1378 89
imp 1359 1379
imp 1380 89
imp 1381 89
imp 1316 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1351 1390
all 1391
all 1392
all 1393
= 184 0
imp 1395 89
all 1396
imp 1397 89
* 5 468
s 1399
+ 1400 1
= 1401 1322
imp 1402 89
all 1403
imp 1404 89
+ 1327 1399
= 142 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 932 1413
imp 1398 1414
all 1415
all 1416
imp 1316 89
imp 1417 1418
imp 1419 89
imp 1420 89
imp 1316 1421
imp 1422 89
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
all 1427
imp 1428 89
all 1429
= 184 51
imp 1431 89
all 1432
imp 1433 89
imp 1434 1414
all 1435
all 1436
* 246 5
s 1438
= 624 1439
imp 1440 89
all 1441
imp 1442 89
* 1 1439
+ 1444 127
= 17 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
imp 1443 1450
imp 1451 89
imp 1452 89
imp 1437 1453
imp 1454 89
imp 1455 89
imp 1316 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
all 1464
= 184 246
imp 1466 89
all 1467
imp 1468 89
imp 1469 1414
all 1470
all 1471
* 127 127
s 1473
+ 1474 1
s 246
* 1476 5
s 1477
= 1475 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 1473
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 89
imp 1472 1492
imp 1493 89
imp 1494 89
imp 1316 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
all 1503
* 5 759
s 1505
+ 1506 1
= 1507 1322
imp 1508 89
all 1509
imp 1510 89
+ 1327 1505
= 142 1512
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 932 1519
imp 1398 1520
all 1521
all 1522
= 624 1303
imp 1524 89
all 1525
imp 1526 89
+ 1308 127
= 17 1528
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
imp 1527 1533
imp 1534 89
imp 1535 89
imp 1523 1536
imp 1537 89
imp 1538 89
imp 1316 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 256
all 1548
all 1549
= 624 1365
imp 1551 89
all 1552
imp 1553 89
+ 1370 127
= 17 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 1562 89
imp 1359 1563
imp 1564 89
imp 1565 89
imp 1316 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
= 184 1089
imp 1575 89
all 1576
imp 1577 89
* 5 1234
s 1579
+ 1580 1
= 1581 1322
imp 1582 89
all 1583
imp 1584 89
+ 1327 1579
= 142 1586
imp 1587 89
all 1588
imp 1589 89
imp 1590 89
imp 1585 1591
imp 1592 89
imp 932 1593
imp 1578 1594
all 1595
all 1596
* 604 5
s 1598
= 624 1599
imp 1600 89
all 1601
imp 1602 89
* 1 1599
+ 1604 127
= 17 1605
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
imp 1603 1610
imp 1611 89
imp 1612 89
imp 1597 1613
imp 1614 89
imp 1615 89
imp 1316 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
* 1 127
= 5 1625
imp 1626 89
imp 1624 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1574 1632
all 1633
all 1634
all 1635
= 603 1599
imp 1637 89
all 1638
imp 1639 89
+ 1604 142
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
imp 1648 89
imp 1597 1649
imp 1650 89
imp 1651 89
imp 1316 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1624 119
imp 1660 1661
all 1662
all 1663
all 1664
all 1665
imp 645 202
imp 1667 89
imp 1469 1520
all 1669
all 1670
= 624 1478
imp 1672 89
all 1673
imp 1674 89
+ 1483 127
= 17 1676
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
imp 1675 1681
imp 1682 89
imp 1683 89
imp 1671 1684
imp 1685 89
imp 1686 89
imp 1316 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
= 571 1
imp 1695 1696
all 1697
imp 1668 1698
imp 1698 1668
hyp
* 1 1
= 69 1702
= 17 51
imp 1704 89
= 247 5
imp 1706 89
all 1707
imp 1708 89
= 1 5
imp 257 1710
imp 295 1711
all 1712
imp 1713 89
imp 1709 1714
imp 1715 89
= 247 17
imp 1717 89
all 1718
imp 1719 89
imp 257 275
imp 411 1721
all 1722
imp 1723 89
imp 1720 1724
imp 1725 89
= 127 51
imp 1727 89
= 269 944
imp 1710 89
imp 644 1730
imp 1731 89
imp 1729 1732
imp 257 1733
imp 1728 1734
imp 1726 1735
spec 874 1 1701
spec 873 17 1737
spec 1736 5 1738
mp 1716 1739 1701
mp 1705 1740 1701
mp 266 1741 1701
spec 1697 1702 1701
spec 1503 1 1701
mp 1503 1743 1744
mp 1703 1742 1745
intro 1746
mp 1700 1701 1747
= 629 1
* 5 17
= 783 1
* 142 142
s 1752
+ 1753 1
= 1754 1478
imp 1755 89
all 1756
imp 1757 89
+ 1483 1752
= 17 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1758 1764
imp 1765 89
imp 1766 89
imp 1671 1767
imp 1768 89
imp 1769 89
imp 1316 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1469 1336
all 1779
all 1780
= 603 1478
imp 1782 89
all 1783
imp 1784 89
+ 1483 142
= 17 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1785 1791
imp 1792 89
imp 1793 89
imp 1781 1794
imp 1795 89
imp 1796 89
imp 1316 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1781 1684
imp 1806 89
imp 1807 89
imp 1316 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 119
imp 1805 1817
imp 1469 1594
all 1819
all 1820
imp 1821 1794
imp 1822 89
imp 1823 89
imp 1316 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1821 1684
imp 1833 89
imp 1834 89
imp 1316 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 1843 119
imp 1832 1844
all 1845
* 5 1267
s 1847
+ 1848 1
= 1849 1322
imp 1850 89
all 1851
imp 1852 89
+ 1327 1847
= 142 1854
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
imp 1853 1859
imp 1860 89
imp 932 1861
imp 1578 1862
all 1863
all 1864
imp 1865 1649
imp 1866 89
imp 1867 89
imp 1316 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1865 1613
imp 1877 89
imp 1878 89
imp 1316 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 119
imp 1876 1888
all 1889
all 1890
spec 1665 5 1701
spec 1891 246 1892
spec 1846 1 1893
spec 1818 944 1894
mp 1695 1895 1701
spec 1503 5 1701
mp 1778 1896 1897
refl 1
law 1899
subst 1710 1 944 1898 1900
= 783 70
imp 37 89
imp 644 1903
mp 37 1701 1701
intro 1905
intro 1906
mp 1904 1701 1907
intro 1908
dne 1909
refl 1750
law 1911
subst 1902 17 5 1910 1912
subst 1751 944 1 1901 1913
= 629 1625
mp 644 1701 1701
intro 1916
intro 1917
mp 1904 1701 1918
intro 1919
dne 1920
refl 571
law 1922
subst 1915 127 5 1921 1923
subst 1749 1750 1 1914 1924
intro 1925
gen 1926
intro 1927
mp 1699 1748 1928
intro 1929
intro 1930
intro 1931
intro 1932
gen 1933
gen 1934
gen 1935
intro 1936
s 1089
= 184 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 1594
all 1943
all 1944
s 604
* 1946 5
s 1947
= 603 1948
imp 1949 89
all 1950
imp 1951 89
* 1 1948
+ 1953 142
= 17 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
imp 1961 89
imp 1945 1962
imp 1963 89
imp 1964 89
imp 1316 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
= 624 1948
imp 1974 89
all 1975
imp 1976 89
+ 1953 127
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1945 1986
imp 1987 89
imp 1988 89
imp 1316 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 119
imp 1973 1998
all 1999
all 2000
imp 1664 2001
all 2002
imp 1398 1336
all 2004
all 2005
= 603 1303
imp 2007 89
all 2008
imp 2009 89
+ 1308 142
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 2018 89
imp 2006 2019
imp 2020 89
imp 2021 89
imp 1316 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2006 1536
imp 2031 89
imp 2032 89
imp 1316 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 119
imp 2030 2042
all 2043
all 2044
ind 1664
imp 1398 1594
all 2047
all 2048
imp 2049 1536
imp 2050 89
imp 2051 89
imp 1316 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 256
spec 1549 17 1701
spec 2061 1 2062
mp 2041 2063 1701
subst 1710 1 51 2064 1900
spec 2061 5 2062
mp 2030 2066 1701
subst 645 51 1 2065 2067
intro 2068
intro 2069
gen 2070
gen 2071
mp 2045 2046 2072
= 184 1234
imp 2074 89
all 2075
imp 2076 89
imp 2077 1862
all 2078
all 2079
* 1352 5
s 2081
= 624 2082
imp 2083 89
all 2084
imp 2085 89
* 1 2082
+ 2087 127
= 17 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2086 2093
imp 2094 89
imp 2095 89
imp 2080 2096
imp 2097 89
imp 2098 89
imp 1316 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
* 1 142
= 17 2108
imp 2109 89
imp 2107 2110
imp 2111 89
imp 2112 89
all 2113
s 1234
= 184 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 1862
all 2120
all 2121
s 1352
* 2123 5
s 2124
= 624 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 127
= 17 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
imp 2138 89
imp 2122 2139
imp 2140 89
imp 2141 89
imp 1316 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
= 184 1267
imp 2151 89
all 2152
imp 2153 89
v n10
* 5 2155
s 2156
+ 2157 1
= 2158 1322
imp 2159 89
all 2160
imp 2161 89
+ 1327 2156
= 142 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 932 2170
imp 2154 2171
all 2172
all 2173
* 1938 5
s 2175
= 624 2176
imp 2177 89
all 2178
imp 2179 89
* 1 2176
+ 2181 127
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2180 2187
imp 2188 89
imp 2189 89
imp 2174 2190
imp 2191 89
imp 2192 89
imp 1316 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
* 1 468
= 5 2202
imp 2203 89
imp 2201 2204
imp 2205 89
imp 2206 89
all 2207
imp 2208 89
imp 2150 2209
imp 1356 2171
all 2211
all 2212
imp 2213 1563
imp 2214 89
imp 2215 89
imp 1316 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
v n11
* 5 2225
s 2226
+ 2227 1
= 2228 1322
imp 2229 89
all 2230
imp 2231 89
+ 1327 2226
= 142 2233
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
imp 2232 2238
imp 2239 89
imp 932 2240
imp 1578 2241
all 2242
all 2243
imp 2244 1613
imp 2245 89
imp 2246 89
imp 1316 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
* 1 759
= 5 2256
imp 2257 89
imp 2255 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2224 2263
all 2264
spec 1635 127 1701
spec 2265 17 2266
spec 2210 5 2267
mp 1973 2268 1701
= 17 2202
imp 2270 89
imp 2201 2271
imp 2272 89
imp 2273 89
all 2274
= 603 2125
imp 2276 89
all 2277
imp 2278 89
+ 2130 142
= 17 2280
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
imp 2279 2285
imp 2286 89
imp 2287 89
imp 2122 2288
imp 2289 89
imp 2290 89
imp 1316 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
s 1267
= 184 2300
imp 2301 89
all 2302
imp 2303 89
imp 2304 2171
all 2305
all 2306
s 1938
* 2308 5
s 2309
= 624 2310
imp 2311 89
all 2312
imp 2313 89
* 1 2310
+ 2315 127
= 17 2316
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 2314 2321
imp 2322 89
imp 2323 89
imp 2307 2324
imp 2325 89
imp 2326 89
imp 1316 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
= 184 2155
imp 2336 89
all 2337
imp 2338 89
imp 2339 2241
all 2340
all 2341
* 2115 5
s 2343
= 624 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 127
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
imp 2357 89
imp 2342 2358
imp 2359 89
imp 2360 89
imp 1316 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 2258
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2335 2374
imp 1356 2241
all 2376
all 2377
imp 2378 1563
imp 2379 89
imp 2380 89
imp 1316 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
v n12
* 5 2390
s 2391
+ 2392 1
= 2393 1322
imp 2394 89
all 2395
imp 2396 89
+ 1327 2391
= 142 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2397 2403
imp 2404 89
imp 932 2405
imp 1578 2406
all 2407
all 2408
imp 2409 1613
imp 2410 89
imp 2411 89
imp 1316 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
* 1 1089
= 5 2421
imp 2422 89
imp 2420 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2389 2428
all 2429
spec 1635 142 1701
spec 2430 127 2431
spec 2375 5 2432
mp 2299 2433 1701
= 127 17
= 142 1
* 17 759
= 2437 1
mp 2270 1701 1701
intro 2439
intro 2440
mp 2272 1701 2441
intro 2442
dne 2443
refl 17
law 2445
subst 258 17 2202 2444 2446
= 2437 2256
= 603 2176
imp 2449 89
all 2450
imp 2451 89
+ 2181 142
= 17 2453
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
imp 2452 2458
imp 2459 89
imp 2460 89
imp 2174 2461
imp 2462 89
imp 2463 89
imp 1316 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
+ 604 1
= 2473 2344
imp 2474 89
all 2475
imp 2476 89
+ 2349 468
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 2485 89
imp 2342 2486
imp 2487 89
imp 2488 89
imp 1316 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2369 645
imp 2497 2498
= 184 2225
imp 2500 89
all 2501
imp 2502 89
imp 2503 2406
all 2504
all 2505
* 2300 5
s 2507
= 603 2508
imp 2509 89
all 2510
imp 2511 89
* 1 2508
+ 2513 142
= 17 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2512 2519
imp 2520 89
imp 2521 89
imp 2506 2522
imp 2523 89
imp 2524 89
imp 1316 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
= 624 2508
imp 2534 89
all 2535
imp 2536 89
+ 2513 127
= 17 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2537 2543
imp 2544 89
imp 2545 89
imp 2506 2546
imp 2547 89
imp 2548 89
imp 1316 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 119
imp 2533 2558
all 2559
spec 2560 5 1701
spec 2499 1 2561
= 127 1399
imp 2563 89
imp 2472 2564
mp 2472 1701 1701
intro 2566
intro 2567
mp 2565 1701 2568
intro 2569
dne 2570
mp 2472 2562 2571
mp 2201 1701 1701
intro 2573
intro 2574
mp 2272 1701 2575
intro 2576
dne 2577
mp 2201 2572 2578
refl 1399
law 2580
subst 2448 5 1 2579 2581
subst 2438 2202 17 2447 2582
mp 2563 1701 1701
intro 2584
intro 2585
mp 2565 1701 2586
intro 2587
dne 2588
subst 2436 1399 17 2583 2589
mp 2435 1701 2590
intro 2591
gen 2592
mp 2275 2434 2593
intro 2594
dne 2595
mp 37 1701 2596
intro 2597
gen 2598
mp 2114 2269 2599
intro 2600
dne 2601
intro 2602
intro 2603
gen 2604
gen 2605
intro 2606
gen 2607
mp 2003 2073 2608
gen 2609
mp 1666 1937 2610
intro 2611
imp 2114 89
= 127 2202
imp 2614 89
imp 2201 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
* 604 17
s 2621
= 7 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 5
= 127 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2626 2633
imp 2634 89
imp 2635 89
all 2636
= 468 925
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
imp 914 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
all 2647
spec 942 5 1701
spec 2648 1 2649
spec 940 127 2650
= 142 2256
imp 2652 89
imp 2369 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
spec 2656 1 1701
= 142 1309
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 1307 2664
imp 2665 89
= 759 925
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
imp 914 2671
imp 2672 89
= 759 1854
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
imp 1853 2678
imp 2679 89
imp 2673 2680
imp 2077 2681
all 2682
all 2683
= 184 2082
imp 2685 89
all 2686
imp 2687 89
+ 2087 17
= 142 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2688 2694
imp 2695 89
imp 2696 89
imp 2684 2697
imp 2698 89
imp 2699 89
imp 2666 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
spec 2199 17 1701
* 51 17
s 2707
= 247 2708
imp 2709 89
all 2710
imp 2711 89
* 1 2708
+ 2713 51
= 127 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
imp 2712 2719
imp 2720 89
* 1320 142
s 2722
= 1581 2723
imp 2724 89
all 2725
imp 2726 89
* 1 2723
+ 2728 1579
= 468 2729
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
imp 2727 2734
imp 2735 89
imp 1291 2736
imp 1578 2737
all 2738
all 2739
imp 2740 2636
imp 2741 89
imp 2742 89
imp 2721 2743
imp 2744 89
spec 2703 5 1701
mp 2721 1701 1701
= 624 2115
imp 2748 89
all 2749
imp 2750 89
= 7 971
imp 2752 89
all 2753
imp 2754 89
* 1 971
+ 2756 5
= 759 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
s 318
* 2765 468
s 2766
= 1849 2767
imp 2768 89
all 2769
imp 2770 89
* 1 2767
+ 2772 1847
= 759 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2771 2778
imp 2779 89
imp 2764 2780
imp 2751 2781
* 1320 759
s 2783
= 2158 2784
imp 2785 89
all 2786
imp 2787 89
* 1 2784
+ 2789 2156
= 1089 2790
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
imp 2788 2795
imp 2796 89
imp 1098 2797
imp 2304 2798
all 2799
spec 2800 5 1701
spec 2782 1 2801
+ 1089 1
= 2803 1938
imp 2804 89
all 2805
imp 2806 89
= 624 1234
imp 2808 89
all 2809
imp 2810 89
+ 1234 1
= 2812 5
imp 2813 89
all 2814
imp 2815 89
= 624 5
imp 2817 89
all 2818
imp 2819 89
imp 2816 2820
imp 2811 2821
= 603 17
imp 2823 89
all 2824
imp 2825 89
= 603 5
imp 2827 89
all 2828
imp 2829 89
imp 123 2830
imp 2826 2831
all 2832
spec 140 6 1701
spec 2833 759 2834
spec 2822 1352 2835
mp 1578 2836 1701
spec 117 759 1701
mp 2807 2837 2838
mp 1942 2802 2839
mp 1291 2840 1701
intro 2841
intro 2842
gen 2843
gen 2844
mp 2740 1701 2845
mp 2635 2846 1701
intro 2847
mp 2742 2747 2848
intro 2849
mp 2745 2746 2850
intro 2851
mp 2705 2706 2852
intro 2853
mp 2201 1701 2854
* 1946 17
s 2856
= 1507 2857
imp 2858 89
all 2859
imp 2860 89
* 1 2857
+ 2862 1505
= 127 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2861 2868
imp 2869 89
= 603 2857
imp 2871 89
all 2872
imp 2873 89
+ 2862 142
= 127 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
imp 2874 2880
imp 2881 89
* 2123 127
s 2883
= 2473 2884
imp 2885 89
all 2886
imp 2887 89
* 1 2884
+ 2889 468
= 142 2890
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
imp 2888 2895
imp 2896 89
= 7 2884
imp 2898 89
all 2899
imp 2900 89
+ 2889 5
= 142 2902
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
imp 2901 2907
imp 2908 89
imp 2909 2436
imp 2897 2910
* 2308 142
s 2912
= 184 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 17
= 468 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
= 7 2913
imp 2927 89
all 2928
imp 2929 89
+ 2918 5
= 468 2931
imp 2932 89
all 2933
imp 2934 89
imp 2935 89
imp 2930 2936
imp 2937 89
imp 2938 119
imp 2926 2939
all 2940
= 184 971
imp 2942 89
all 2943
imp 2944 89
+ 2756 17
= 759 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2945 2951
imp 2952 89
imp 2764 119
imp 2953 2954
all 2955
all 2956
= 1089 1041
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 1039 2962
imp 2963 89
= 1089 1162
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
imp 1161 2969
imp 2970 89
imp 2971 119
imp 2964 2972
all 2973
all 2974
all 2975
spec 1175 17 1701
spec 2976 5 2977
spec 2957 602 2978
spec 2941 127 2979
spec 2911 2202 2980
mp 2882 2981 1701
= 2473 604
imp 2983 89
all 2984
imp 2985 89
+ 1352 1
= 2987 1352
imp 2988 89
all 2989
imp 2990 89
* 1352 127
s 2992
= 7 2993
imp 2994 89
all 2995
imp 2996 89
* 1 2993
+ 2998 5
= 142 2999
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
imp 2997 3004
imp 3005 89
= 1319 2884
imp 3007 89
all 3008
imp 3009 89
+ 2889 1317
= 142 3011
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 3010 3016
imp 3017 89
imp 3006 3018
imp 2991 3019
imp 1942 2737
all 3021
spec 3022 142 1701
spec 3020 1 3023
spec 107 602 1701
mp 2986 3024 3025
mp 2635 3026 1701
mp 2870 2982 3027
mp 2614 2855 3028
intro 3029
mp 2617 2659 3030
intro 3031
mp 2658 1701 3032
intro 3033
gen 3034
mp 2637 2651 3035
intro 3036
dne 3037
intro 3038
mp 1562 1701 1701
intro 3040
intro 3041
mp 1564 1701 3042
intro 3043
dne 3044
mp 1562 3039 3045
intro 3046
mp 1359 1701 1701
intro 3048
intro 3049
mp 1564 1701 3050
intro 3051
dne 3052
mp 1359 3047 3053
intro 3054
mp 1565 1701 1701
intro 3056
intro 3057
mp 1567 1701 3058
intro 3059
dne 3060
mp 1565 3055 3061
intro 3062
mp 1316 1701 1701
intro 3064
intro 3065
mp 1567 1701 3066
intro 3067
dne 3068
mp 1316 3063 3069
intro 3070
mp 1568 3071 1701
mp 2620 1701 3072
intro 3073
gen 3074
mp 1570 1701 3075
intro 3076
dne 3077
mp 2613 1701 3078
intro 3079
gen 3080
mp 1573 1701 3081
intro 3082
dne 3083
intro 3084
gen 3085
gen 3086
gen 3087
mp 1636 2612 3088
intro 3089
= 603 2708
imp 3091 89
all 3092
imp 3093 89
+ 2713 142
= 127 3095
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
imp 3094 3100
imp 3101 89
= 7 2708
imp 3103 89
all 3104
imp 3105 89
+ 2713 5
= 127 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3106 3112
imp 3113 89
= 127 1
imp 3114 3115
imp 3102 3116
* 51 127
s 3118
= 184 3119
imp 3120 89
all 3121
imp 3122 89
* 1 3119
+ 3124 17
= 142 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
imp 3123 3130
imp 3131 89
= 7 3119
imp 3133 89
all 3134
imp 3135 89
+ 3124 5
= 142 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3136 3142
imp 3143 89
imp 3144 119
imp 3132 3145
all 3146
= 759 1041
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 1039 3152
imp 3153 89
= 759 1162
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
imp 1161 3159
imp 3160 89
imp 3161 119
imp 3154 3162
all 3163
all 3164
all 3165
spec 1175 5 1701
spec 3166 1 3167
spec 1173 0 3168
spec 3147 17 3169
spec 3117 51 3170
mp 1535 3171 1701
mp 1316 3172 1701
intro 3173
mp 1535 1701 1701
intro 3175
intro 3176
mp 1537 1701 3177
intro 3178
dne 3179
mp 1535 3174 3180
intro 3181
mp 1523 1701 1701
intro 3183
intro 3184
mp 1537 1701 3185
intro 3186
dne 3187
mp 1523 3182 3188
intro 3189
mp 1538 1701 1701
intro 3191
intro 3192
mp 1540 1701 3193
intro 3194
dne 3195
mp 1538 3190 3196
intro 3197
mp 1540 1701 3066
intro 3199
dne 3200
mp 1316 3198 3201
intro 3202
mp 1541 3203 1701
mp 1704 1701 3204
intro 3205
gen 3206
mp 1543 1701 3207
intro 3208
dne 3209
mp 265 1701 3210
intro 3211
gen 3212
mp 1546 1701 3213
intro 3214
dne 3215
intro 3216
gen 3217
gen 3218
mp 1550 3090 3219
intro 3220
imp 1434 1520
all 3222
all 3223
imp 3224 1453
imp 3225 89
imp 3226 89
imp 1316 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
* 127 142
s 3236
+ 3237 1
= 3238 1478
imp 3239 89
all 3240
imp 3241 89
+ 1483 3236
= 17 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
imp 3250 89
imp 1671 3251
imp 3252 89
imp 3253 89
imp 1316 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3235 3262
spec 1393 1 1701
spec 1392 51 3264
spec 3263 1 3265
spec 1464 1 1701
mp 1464 3266 3267
gen 3268
mp 1504 3221 3269
intro 3270
spec 56 1 1701
= 3238 1439
imp 3273 89
all 3274
imp 3275 89
+ 1444 3236
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 3224 3285
imp 3286 89
imp 3287 89
imp 1316 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 1547 3296
spec 1392 0 3264
spec 3297 51 3298
spec 1429 1 1701
mp 1429 3299 3300
subst 3235 55 1 3272 3301
gen 3302
mp 1465 3271 3303
intro 3304
= 51 1309
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 1307 3310
imp 3311 89
= 51 925
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 914 3317
imp 3318 89
* 5 142
s 3320
+ 3321 1
= 3322 1322
imp 3323 89
all 3324
imp 3325 89
+ 1327 3320
= 51 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3326 3332
imp 3333 89
imp 3319 3334
imp 1398 3335
all 3336
all 3337
imp 3312 89
imp 3338 3339
imp 3340 89
imp 3341 89
imp 3312 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
spec 1427 51 1701
* 51 51
s 3349
= 247 3350
imp 3351 89
all 3352
imp 3353 89
* 1 3350
+ 3355 51
= 51 3356
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
imp 3354 3361
imp 3362 89
* 183 51
s 3364
= 7 3365
imp 3366 89
all 3367
imp 3368 89
* 1 3365
+ 3370 5
= 51 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3369 3376
imp 3377 89
* 5 127
s 3379
+ 3380 1
* 1320 51
s 3382
= 3381 3383
imp 3384 89
all 3385
imp 3386 89
* 1 3383
+ 3388 3379
= 51 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
imp 3387 3394
imp 3395 89
imp 3378 3396
imp 1398 3397
all 3398
all 3399
imp 3363 89
imp 3400 3401
imp 3402 89
imp 3403 89
imp 3363 3404
imp 3405 89
spec 3345 51 1701
+ 246 0
= 3408 3350
spec 3352 0 1701
= 3408 1
+ 51 51
= 1 3350
= 3350 1
= 1 3412
= 3412 1
+ 51 0
s 3417
= 3418 208
add0 51
law 3420
refl 3418
law 3422
subst 3419 3417 51 3421 3423
addS 51 0
law 3425
subst 3416 3418 246 3424 3426
refl 3412
law 3428
subst 3415 3412 246 3427 3429
= 3350 208
spec 56 51 1701
refl 3350
law 3433
subst 3431 3349 51 3432 3434
subst 3414 246 3412 3430 3435
subst 3413 3350 3412 3436 3434
+ 3412 0
add0 3412
law 3439
+ 1 0
= 3408 3441
refl 3408
law 3443
subst 3442 246 3412 3430 3444
subst 3411 3438 3412 3440 3445
subst 3411 3412 3350 3437 3446
mp 3409 3410 3447
intro 3448
mp 3354 1701 3449
* 0 3350
+ 3451 51
= 51 3452
spec 3358 0 1701
= 1 3452
= 3452 1
+ 0 51
spec 3 51 1701
+ 1 51
= 3452 3459
= 3451 1
* 0 3412
spec 49 3412 1701
= 3451 48
refl 3451
law 3465
subst 3464 3350 3412 3436 3466
subst 3461 3462 0 3463 3467
refl 3452
law 3469
subst 3460 3451 0 3468 3470
subst 3456 3457 51 3458 3471
subst 3455 3452 51 3472 3470
mp 3453 3454 3473
intro 3474
mp 3360 3450 3475
intro 3476
mp 3363 1701 3477
= 184 17
imp 3479 89
all 3480
imp 3481 89
spec 196 5 1701
= 2 17
imp 3484 89
all 3485
imp 3486 89
= 624 0
imp 3488 89
all 3489
imp 3490 89
imp 112 2820
imp 3491 3492
spec 2833 0 2834
spec 3493 5 3494
mp 1398 3495 1701
spec 112 5 1701
mp 3487 3496 3497
mp 3482 3483 3498
intro 3499
dne 3500
intro 3501
intro 3502
gen 3503
gen 3504
mp 3400 1701 3505
mp 3363 3506 3477
intro 3507
mp 3403 3478 3508
intro 3509
mp 3406 3407 3510
intro 3511
mp 3347 3348 3512
intro 3513
gen 3514
mp 1430 3305 3515
intro 3516
* 142 759
s 3518
+ 3519 1
= 3520 1948
imp 3521 89
all 3522
imp 3523 89
+ 1953 3518
= 17 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
imp 3532 89
imp 1945 3533
imp 3534 89
imp 3535 89
imp 1316 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
* 468 1089
s 3545
+ 3546 1
= 3547 2125
imp 3548 89
all 3549
imp 3550 89
+ 2130 3545
= 17 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3551 3557
imp 3558 89
imp 3559 89
imp 2122 3560
imp 3561 89
imp 3562 89
imp 1316 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
= 7 968
imp 3572 89
all 3573
imp 3574 89
* 1 968
+ 3576 5
= 759 3577
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3575 3582
imp 3583 89
imp 3584 932
imp 2119 3585
all 3586
all 3587
imp 3588 89
imp 3559 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 1098 932
imp 2304 3597
all 3598
all 3599
imp 3600 89
imp 2323 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
= 1267 1236
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 1233 3614
imp 3615 89
imp 3616 932
imp 1227 3617
all 3618
all 3619
imp 3620 89
imp 1223 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
all 3629
all 3630
spec 1259 5 1701
spec 3631 1 3632
spec 1257 318 3633
spec 3609 778 3634
* 759 1234
s 3636
+ 3637 1
= 3638 2310
imp 3639 89
all 3640
imp 3641 89
+ 2315 3636
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 3650 89
imp 2307 3651
imp 3652 89
imp 3653 89
imp 1316 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
s 2155
= 184 3663
imp 3664 89
all 3665
imp 3666 89
imp 3667 2241
all 3668
all 3669
* 1089 1267
s 3671
+ 3672 1
s 2115
* 3674 5
s 3675
= 3673 3676
imp 3677 89
all 3678
imp 3679 89
* 1 3676
+ 3681 3671
= 17 3682
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
imp 3680 3687
imp 3688 89
imp 3689 89
imp 3670 3690
imp 3691 89
imp 3692 89
imp 1316 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
= 127 1309
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 1307 3706
imp 3707 89
= 468 2163
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 2162 3713
imp 3714 89
imp 2644 3715
imp 2304 3716
all 3717
all 3718
= 127 3643
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3642 3724
imp 3725 89
imp 3726 89
imp 3719 3727
imp 3728 89
imp 3729 89
imp 3708 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
spec 3699 5 1701
spec 3733 1 1701
= 247 3119
imp 3738 89
all 3739
imp 3740 89
+ 3124 51
= 142 3742
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
imp 3741 3747
imp 3748 89
= 306 1352
imp 3750 89
all 3751
imp 3752 89
= 306 1938
imp 3754 89
all 3755
imp 3756 89
* 51 142
s 3758
= 7 3759
imp 3760 89
all 3761
imp 3762 89
* 1 3759
+ 3764 5
= 468 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3763 3770
imp 3771 89
imp 3772 3114
imp 3757 3773
spec 3587 0 1701
spec 3774 51 3775
spec 316 468 1701
mp 3753 3776 3777
mp 3749 3778 1701
mp 1316 1701 3779
= 5 1089
imp 3781 89
* 1320 468
s 3783
= 1849 3784
imp 3785 89
all 3786
imp 3787 89
* 1 3784
+ 3789 1847
= 759 3790
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
imp 3788 3795
imp 3796 89
+ 1320 1
= 3798 2115
imp 3799 89
all 3800
imp 3801 89
+ 2765 1
= 3803 2300
imp 3804 89
all 3805
imp 3806 89
* 2765 759
s 3808
= 7 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 5
= 1089 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
* 2765 142
s 3823
= 7 3824
imp 3825 89
all 3826
imp 3827 89
* 1 3824
+ 3829 5
= 468 3830
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
imp 3828 3835
imp 3836 89
imp 3822 3837
imp 3807 3838
* 1 1234
imp 1243 3584
imp 3667 3841
all 3842
spec 3843 6 1701
spec 3839 3840 3844
= 3803 6
imp 3846 89
all 3847
imp 3848 89
imp 2820 3849
spec 190 6 1701
spec 3850 1089 3851
mp 2077 3852 1701
mp 3802 3845 3853
= 624 1267
imp 3855 89
all 3856
imp 3857 89
* 318 759
s 3859
= 7 3860
imp 3861 89
all 3862
imp 3863 89
* 1 3860
+ 3865 5
= 1089 3866
imp 3867 89
all 3868
imp 3869 89
imp 3870 89
imp 3864 3871
imp 3872 89
= 2158 3809
imp 3874 89
all 3875
imp 3876 89
+ 3814 2156
= 1089 3878
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
imp 3877 3883
imp 3884 89
imp 3873 3885
imp 3858 3886
* 1320 1089
s 3888
= 2228 3889
imp 3890 89
all 3891
imp 3892 89
* 1 3889
+ 3894 2226
= 1234 3895
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 3893 3900
imp 3901 89
imp 1243 3902
imp 2339 3903
all 3904
spec 3905 5 1701
spec 3887 1 3906
mp 2077 3907 1701
all 3843
s 2225
= 184 3910
imp 3911 89
all 3912
imp 3913 89
imp 3914 1277
all 3915
all 3916
= 624 2300
imp 3918 89
all 3919
imp 3920 89
imp 1169 3873
imp 3921 3922
imp 3917 3923
s 2390
= 184 3925
imp 3926 89
all 3927
imp 3928 89
* 183 1267
s 3930
= 7 3931
imp 3932 89
all 3933
imp 3934 89
* 1 3931
+ 3936 5
= 2155 3937
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
imp 3935 3942
imp 3943 89
imp 3944 1243
imp 3929 3945
all 3946
all 3947
imp 3584 1243
imp 3667 3949
imp 3948 3950
all 3951
* 183 2155
s 3953
= 7 3954
imp 3955 89
all 3956
imp 3957 89
* 1 3954
+ 3959 5
= 2225 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3958 3965
imp 3966 89
imp 3967 1276
imp 1082 3968
all 3969
all 3970
imp 1098 1276
imp 1284 3972
imp 3971 3973
all 3974
all 3975
* 183 2225
s 3977
= 7 3978
imp 3979 89
all 3980
imp 3981 89
* 1 3978
+ 3983 5
= 2390 3984
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
imp 3982 3989
imp 3990 89
= 2155 1091
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 1088 3996
imp 3997 89
imp 3991 3998
imp 1082 3999
all 4000
all 4001
= 1234 1188
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 1186 4007
imp 4008 89
imp 4009 3944
imp 1284 4010
imp 4002 4011
all 4012
all 4013
all 4014
* 183 2390
s 4016
= 7 4017
imp 4018 89
all 4019
imp 4020 89
v n13
* 1 4017
+ 4023 5
= 4022 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4021 4029
imp 4030 89
imp 4031 1098
imp 1082 4032
all 4033
all 4034
imp 1291 3967
imp 1284 4036
imp 4035 4037
all 4038
all 4039
all 4040
all 4041
v n14
= 4043 1269
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 1266 4048
imp 4049 89
imp 4050 1098
imp 1082 4051
all 4052
all 4053
= 2390 1091
imp 4055 89
all 4056
imp 4057 89
imp 4058 89
imp 1088 4059
imp 4060 89
imp 1291 4061
imp 1284 4062
imp 4054 4063
all 4064
all 4065
all 4066
all 4067
all 4068
spec 1300 468 1701
spec 4069 142 4070
spec 4042 127 4071
spec 4015 17 4072
spec 3976 1938 4073
spec 3952 5 4074
spec 3924 1 4075
mp 3909 4076 1701
mp 2119 4077 1701
mp 932 4078 1701
mp 3584 3908 4079
mp 3797 3854 4080
intro 4081
= 25 1234
imp 4083 89
all 4084
imp 4085 89
imp 646 2820
imp 136 4087
spec 225 5 1701
spec 4088 1089 4089
= 624 6
imp 4091 89
all 4092
imp 4093 89
imp 4094 136
spec 406 5 1701
spec 4095 1089 4096
mp 2119 4097 1701
mp 4086 4090 4098
mp 3782 4099 1701
mp 2077 4082 4100
mp 1861 1701 4101
intro 4102
* 17 2155
s 4104
+ 4105 1
s 6
* 4107 142
s 4108
= 4106 4109
imp 4110 89
all 4111
imp 4112 89
* 1 4109
+ 4114 4104
= 468 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4113 4120
imp 4121 89
refl 5
law 4123
subst 275 5 1089 1701 4124
s 2300
* 4126 142
s 4127
= 2158 4128
imp 4129 89
all 4130
imp 4131 89
* 1 4128
+ 4133 2156
= 468 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
imp 4132 4139
imp 4140 89
* 2115 127
s 4142
= 7 4143
imp 4144 89
all 4145
imp 4146 89
* 1 4143
+ 4148 5
= 142 4149
imp 4150 89
all 4151
imp 4152 89
imp 4153 89
imp 4147 4154
imp 4155 89
+ 1938 1
= 4157 4143
imp 4158 89
all 4159
imp 4160 89
+ 4148 1089
= 142 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4161 4167
imp 4168 89
+ 2115 1
* 2300 142
s 4171
= 4170 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 1234
= 468 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
= 7 4172
imp 4186 89
all 4187
imp 4188 89
+ 4177 5
= 468 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
= 1089 1
imp 4197 4198
imp 4185 4199
* 3663 468
s 4201
= 184 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 17
= 759 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
= 7 4202
imp 4216 89
all 4217
imp 4218 89
+ 4207 5
= 759 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 119
imp 4215 4228
all 4229
= 184 3860
imp 4231 89
all 4232
imp 4233 89
+ 3865 17
= 1089 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4234 4240
imp 4241 89
imp 3873 119
imp 4242 4243
all 4244
all 4245
= 1234 1041
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 1039 4251
imp 4252 89
= 1234 1162
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
imp 1161 4258
imp 4259 89
imp 4260 119
imp 4253 4261
all 4262
all 4263
all 4264
spec 1175 127 1701
spec 4265 17 4266
spec 4246 1089 4267
spec 4230 759 4268
spec 4200 1 4269
* 2115 468
s 4271
= 4157 4272
imp 4273 89
all 4274
imp 4275 89
* 1 4272
+ 4277 1089
= 759 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4276 4283
imp 4284 89
= 4170 2115
imp 4286 89
all 4287
imp 4288 89
+ 2300 1
= 4290 2300
imp 4291 89
all 4292
imp 4293 89
* 2300 759
s 4295
= 7 4296
imp 4297 89
all 4298
imp 4299 89
* 1 4296
+ 4301 5
= 1089 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4300 4307
imp 4308 89
imp 4309 4197
imp 4294 4310
spec 3843 1089 1701
spec 4311 759 4312
spec 107 1938 1701
mp 4289 4313 4314
mp 4285 4315 1701
mp 4169 4270 4316
= 184 1004
imp 4318 89
all 4319
imp 4320 89
* 1 1004
+ 4322 17
= 468 4323
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
imp 4321 4328
imp 4329 89
subst 4330 5 1089 1701 1701
mp 4156 4317 4331
subst 4141 759 1 4332 1701
subst 4122 1089 5 4125 4333
mp 1861 1701 4334
intro 4335
mp 3782 4103 4336
intro 4337
dne 4338
intro 4339
intro 4340
gen 4341
gen 4342
mp 2122 1701 4343
mp 3559 4344 1701
intro 4345
mp 3562 3780 4346
intro 4347
mp 3565 3737 4348
intro 4349
mp 3735 3736 4350
intro 4351
intro 4352
mp 3588 1701 1701
intro 4354
intro 4355
mp 3590 1701 4356
intro 4357
dne 4358
mp 3588 4353 4359
intro 4360
mp 3559 1701 1701
intro 4362
intro 4363
mp 3590 1701 4364
intro 4365
dne 4366
mp 3559 4361 4367
intro 4368
mp 3591 4369 1701
mp 3701 1701 4370
intro 4371
gen 4372
mp 3593 1701 4373
intro 4374
dne 4375
mp 3662 1701 4376
intro 4377
gen 4378
mp 3596 3635 4379
intro 4380
dne 4381
intro 4382
mp 1223 1701 1701
intro 4384
intro 4385
mp 1341 1701 4386
intro 4387
dne 4388
mp 1223 4383 4389
intro 4390
mp 1339 1701 1701
intro 4392
intro 4393
mp 1341 1701 4394
intro 4395
dne 4396
mp 1339 4391 4397
intro 4398
mp 1342 1701 1701
intro 4400
intro 4401
mp 1344 1701 4402
intro 4403
dne 4404
mp 1342 4399 4405
intro 4406
mp 1344 1701 3066
intro 4408
dne 4409
mp 1316 4407 4410
intro 4411
mp 1345 4412 1701
mp 3571 1701 4413
intro 4414
gen 4415
mp 1347 1701 4416
intro 4417
dne 4418
mp 3544 1701 4419
intro 4420
gen 4421
mp 1350 1701 4422
intro 4423
dne 4424
intro 4425
gen 4426
gen 4427
gen 4428
mp 1394 3517 4429
intro 4430
* 318 1089
s 4432
= 7 4433
imp 4434 89
all 4435
imp 4436 89
* 1 4433
+ 4438 5
= 1234 4439
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
imp 4437 4444
imp 4445 89
imp 4446 89
all 4447
imp 1276 89
all 4449
imp 4450 89
= 2155 925
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 914 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
all 4461
spec 942 759 1701
spec 4462 468 4463
spec 4451 5 4464
= 184 4433
imp 4466 89
all 4467
imp 4468 89
+ 4438 17
= 1234 4470
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
imp 4469 4475
imp 4476 89
* 602 1234
s 4478
= 7 4479
imp 4480 89
all 4481
imp 4482 89
* 1 4479
+ 4484 5
= 1267 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4483 4490
imp 4491 89
* 602 759
s 4493
= 184 4494
imp 4495 89
all 4496
imp 4497 89
* 1 4494
+ 4499 17
= 1089 4500
imp 4501 89
all 4502
imp 4503 89
imp 4504 89
imp 4498 4505
imp 4506 89
= 7 4494
imp 4508 89
all 4509
imp 4510 89
+ 4499 5
= 1089 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4511 4517
imp 4518 89
imp 4519 119
imp 4507 4520
* 604 1089
s 4522
= 184 4523
imp 4524 89
all 4525
imp 4526 89
* 1 4523
+ 4528 17
= 1234 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4527 4534
imp 4535 89
= 7 4523
imp 4537 89
all 4538
imp 4539 89
+ 4528 5
= 1234 4541
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
imp 4540 4546
imp 4547 89
imp 4548 119
imp 4536 4549
all 4550
* 318 1234
s 4552
= 184 4553
imp 4554 89
all 4555
imp 4556 89
* 1 4553
+ 4558 17
= 1267 4559
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
imp 4557 4564
imp 4565 89
= 7 4553
imp 4567 89
all 4568
imp 4569 89
+ 4558 5
= 1267 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4570 4576
imp 4577 89
imp 4578 119
imp 4566 4579
all 4580
all 4581
= 2155 1041
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
imp 1039 4587
imp 4588 89
= 2155 1162
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 1161 4594
imp 4595 89
imp 4596 119
imp 4589 4597
all 4598
all 4599
all 4600
spec 1175 468 1701
spec 4601 142 4602
spec 4582 17 4603
spec 4551 1 4604
spec 4521 5 4605
= 624 142
imp 4607 89
all 4608
imp 4609 89
= 603 468
imp 4611 89
all 4612
imp 4613 89
imp 4492 4519
imp 4614 4615
imp 1227 3945
all 4617
spec 4618 17 1701
spec 4616 1 4619
mp 4610 4620 1701
mp 4446 4621 1701
mp 2764 4606 4622
mp 2953 4623 1701
subst 4492 1 5 4624 1701
mp 4477 1701 4625
intro 4626
gen 4627
mp 4448 4465 4628
intro 4629
dne 4630
intro 4631
intro 4632
intro 4633
gen 4634
gen 4635
gen 4636
gen 4637
gen 4638
gen 4639
gen 4640
mp 1301 4431 4641
intro 4642
imp 963 295
imp 310 4644
all 4645
+ 468 17
+ 4647 1
= 4648 5
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 4646 4653
imp 4654 89
imp 4655 89
imp 310 4656
imp 4657 89
imp 4658 89
all 4659
+ 759 127
+ 4661 1
= 4662 5
imp 4663 89
all 4664
imp 4665 89
imp 4666 89
imp 897 4667
imp 4668 89
imp 4669 89
imp 310 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
spec 907 128 1701
spec 4675 5 4676
imp 1276 932
imp 1578 4678
all 4679
all 4680
imp 4681 89
imp 1648 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 1243 1195
imp 1227 4691
all 4692
all 4693
imp 4694 89
all 4695
+ 468 1
= 4697 5
imp 4698 89
all 4699
imp 4700 89
= 8 468
imp 4702 89
all 4703
imp 4704 89
imp 4705 295
imp 310 4706
all 4707
+ 759 1
= 4709 5
imp 4710 89
all 4711
imp 4712 89
imp 1276 1195
imp 1578 4714
all 4715
all 4716
imp 4717 89
all 4718
imp 4719 89
imp 4713 4720
imp 4708 4721
imp 310 4722
= 2803 5
imp 4724 89
all 4725
imp 4726 89
imp 3944 1195
imp 1082 4728
all 4729
all 4730
imp 4731 89
all 4732
imp 4733 89
imp 4727 4734
imp 897 4735
imp 310 4736
all 4737
= 2225 1091
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
imp 1088 4743
imp 4744 89
imp 4745 1195
imp 1082 4746
all 4747
all 4748
imp 4749 89
all 4750
imp 4751 89
imp 2816 4752
imp 897 4753
imp 310 4754
all 4755
all 4756
spec 1208 142 1701
spec 4757 127 4758
spec 4738 17 4759
spec 4723 1 4760
mp 310 4761 1701
mp 4646 4762 1701
= 4697 4647
imp 4764 89
all 4765
imp 4766 89
= 4709 4661
imp 4768 89
all 4769
imp 4770 89
imp 4666 4713
imp 4771 4772
= 2803 17
imp 4774 89
all 4775
imp 4776 89
imp 123 4727
imp 4777 4778
all 4779
+ 142 5
spec 140 142 1701
spec 4780 4781 4782
spec 4773 1 4783
= 4781 4781
spec 4765 5 1701
refl 4781
law 4787
mp 4785 4786 4788
intro 4789
mp 4767 4784 4790
mp 4652 4791 1701
mp 4701 4763 4792
= 2473 2082
imp 4794 89
all 4795
imp 4796 89
+ 2087 468
= 17 4798
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 4797 4803
imp 4804 89
imp 3944 932
imp 2077 4806
all 4807
all 4808
imp 4809 89
imp 4805 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
* 604 127
s 4819
= 603 4820
imp 4821 89
all 4822
imp 4823 89
* 1 4820
+ 4825 142
= 5 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4824 4831
imp 4832 89
= 142 3577
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 3575 4838
imp 4839 89
= 127 3577
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 3575 4845
imp 4846 89
imp 4840 4847
imp 1578 4848
all 4849
all 4850
imp 4851 89
imp 4833 4852
imp 4853 89
imp 4854 89
all 4855
imp 4705 411
imp 310 4857
all 4858
= 8 759
imp 4860 89
all 4861
imp 4862 89
imp 4863 255
imp 310 4864
all 4865
* 1352 142
s 4867
= 184 4868
imp 4869 89
all 4870
imp 4871 89
* 1 4868
+ 4873 17
= 5 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4872 4879
imp 4880 89
= 468 1091
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 1088 4886
imp 4887 89
imp 4888 1105
imp 2077 4889
all 4890
all 4891
imp 4892 89
imp 4881 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 894 4898
imp 4866 4899
imp 360 4900
imp 894 542
imp 310 4902
all 4903
= 5 2946
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 2945 4909
imp 4910 89
= 759 1236
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 1233 4916
imp 4917 89
= 127 1236
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 1233 4923
imp 4924 89
imp 4918 4925
imp 1082 4926
all 4927
all 4928
imp 4929 89
imp 4911 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 963 4935
imp 4904 4936
imp 687 4937
all 4938
spec 1121 1 1701
spec 1120 5 4940
spec 4939 127 4941
spec 4901 17 4942
mp 383 4943 1701
mp 4859 4944 1701
= 4662 17
imp 4946 89
all 4947
imp 4948 89
= 128 4661
imp 4950 89
all 4951
imp 4952 89
+ 1089 142
= 143 4954
imp 4955 89
all 4956
imp 4957 89
+ 4954 1
= 4959 5
imp 4960 89
all 4961
imp 4962 89
imp 4963 1180
imp 4958 4964
= 4697 17
imp 4966 89
all 4967
imp 4968 89
imp 123 4701
imp 4969 4970
all 4971
spec 140 17 1701
spec 4972 4647 4973
spec 4965 5 4974
+ 17 468
= 4976 4647
spec 4951 468 1701
+ 1 127
= 128 4979
spec 15 17 1701
spec 4980 468 4981
mp 4977 4978 4982
intro 4983
mp 4953 4975 4984
mp 4949 4985 1701
mp 132 4945 4986
= 2987 2176
imp 4988 89
all 4989
imp 4990 89
+ 2181 759
= 17 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
imp 4991 4997
imp 4998 89
imp 3967 932
imp 2154 5000
all 5001
all 5002
imp 5003 89
imp 4999 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
spec 5010 1 1701
imp 1276 4847
imp 1578 5014
all 5015
all 5016
imp 5017 89
imp 4833 5018
imp 5019 89
spec 4813 17 1701
mp 4833 1701 1701
= 468 3866
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 3864 5027
imp 5028 89
= 142 3866
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 3864 5034
imp 5035 89
imp 5029 5036
imp 2811 5037
= 468 1236
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 1233 5043
imp 5044 89
imp 4918 5045
imp 2154 5046
all 5047
spec 5048 5 1701
spec 5038 1 5049
mp 1578 5050 1701
* 318 1267
s 5052
= 7 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 5
= 2155 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
imp 5066 5029
imp 2811 5067
imp 3967 4918
imp 2154 5069
all 5070
spec 5071 5 1701
spec 5068 1 5072
mp 1578 5073 1701
mp 1276 5074 1701
mp 4840 5051 5075
intro 5076
intro 5077
gen 5078
gen 5079
mp 5017 5022 5080
intro 5081
mp 5020 5021 5082
intro 5083
mp 4815 5013 5084
intro 5085
intro 5086
mp 4851 1701 1701
intro 5088
intro 5089
mp 4853 1701 5090
intro 5091
dne 5092
mp 4851 5087 5093
intro 5094
intro 5022
intro 5096
mp 4853 1701 5097
intro 5098
dne 5099
mp 4833 5095 5100
intro 5101
mp 4854 5102 1701
mp 5012 1701 5103
intro 5104
gen 5105
mp 4856 4987 5106
intro 5107
dne 5108
mp 4818 1701 5109
intro 5110
gen 5111
mp 4696 4793 5112
intro 5113
dne 5114
intro 5115
mp 4652 1701 1701
intro 5117
intro 5118
mp 4654 1701 5119
intro 5120
dne 5121
mp 4652 5116 5122
intro 5123
mp 4646 1701 1701
intro 5125
intro 5126
mp 4654 1701 5127
intro 5128
dne 5129
mp 4646 5124 5130
intro 5131
mp 4655 1701 1701
intro 5133
intro 5134
mp 4657 1701 5135
intro 5136
dne 5137
mp 4655 5132 5138
intro 5139
mp 310 1701 1701
intro 5141
intro 5142
mp 4657 1701 5143
intro 5144
dne 5145
mp 310 5140 5146
intro 5147
mp 4658 5148 1701
mp 4690 1701 5149
intro 5150
gen 5151
mp 4660 4677 5152
intro 5153
dne 5154
gen 5155
gen 5156
gen 5157
gen 5158
mp 1260 4643 5159
intro 5160
imp 1243 4847
imp 691 5162
all 5163
all 5164
imp 5165 89
all 5166
imp 5167 89
imp 894 5168
all 5169
= 25 17
imp 5171 89
all 5172
imp 5173 89
spec 5169 5 1701
spec 107 5 1701
mp 5174 5175 5176
intro 5177
= 184 602
imp 5179 89
all 5180
imp 5181 89
imp 5182 5162
all 5183
all 5184
imp 5185 89
all 5186
imp 5187 89
imp 340 5188
imp 5169 5189
all 5190
imp 1398 1196
all 5192
all 5193
imp 5194 89
all 5195
imp 5196 89
imp 3487 5197
ind 5169
= 0 925
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 914 5204
imp 5205 89
imp 3584 5206
imp 1398 5207
all 5208
all 5209
spec 5195 0 1701
mp 5210 5211 3505
intro 5212
intro 5213
mp 5198 5199 5214
mp 894 1701 1701
= 184 604
imp 5217 89
all 5218
imp 5219 89
imp 1276 1105
imp 5220 5221
all 5222
all 5223
imp 5224 89
all 5225
imp 5226 89
imp 3873 89
all 5228
imp 1243 89
all 5230
imp 5231 89
= 1267 925
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
imp 914 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
all 5242
spec 942 468 1701
spec 5243 142 5244
spec 5232 5 5245
imp 3944 4925
imp 1356 5247
all 5248
all 5249
imp 5250 89
all 5251
imp 5252 89
* 602 468
s 5254
= 184 5255
imp 5256 89
all 5257
imp 5258 89
* 1 5255
+ 5260 17
= 5 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
imp 5045 4925
imp 1227 5269
all 5270
all 5271
imp 5272 89
imp 5268 5273
imp 5274 89
imp 5275 89
all 5276
= 306 468
imp 5278 89
all 5279
imp 5280 89
imp 4705 763
imp 310 5282
all 5283
* 604 759
s 5285
= 184 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 17
= 5 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
= 759 1269
imp 5300 89
all 5301
imp 5302 89
imp 5303 89
imp 1266 5304
imp 5305 89
= 127 1269
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 1266 5311
imp 5312 89
imp 5306 5313
imp 1578 5314
all 5315
all 5316
imp 5317 89
imp 5299 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 4705 5323
imp 5284 5324
imp 5281 5325
= 306 759
imp 5327 89
all 5328
imp 5329 89
= 59 1089
imp 5331 89
all 5332
imp 5333 89
imp 894 5334
imp 310 5335
all 5336
= 5 4470
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 4469 5342
imp 5343 89
= 1089 3937
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 3935 5349
imp 5350 89
= 127 3937
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
imp 3935 5356
imp 5357 89
imp 5351 5358
imp 1082 5359
all 5360
all 5361
imp 5362 89
imp 5344 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 4863 5368
imp 5337 5369
imp 5330 5370
all 5371
= 1234 1091
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 1088 5377
imp 5378 89
imp 5379 1105
imp 1082 5380
all 5381
all 5382
imp 5383 89
imp 1078 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 894 5389
imp 1071 5390
imp 360 5391
all 5392
all 5393
spec 1121 5 1701
spec 5394 127 5395
spec 5372 17 5396
spec 5326 1 5397
mp 687 5398 1701
= 8 1089
imp 5400 89
all 5401
imp 5402 89
imp 5403 763
imp 310 5404
spec 5405 1 1701
mp 310 5406 1701
= 143 759
imp 5408 89
all 5409
imp 5410 89
= 25 468
imp 5412 89
all 5413
imp 5414 89
imp 4701 123
imp 5415 5416
spec 140 1 1701
spec 139 127 5418
spec 5417 468 5419
mp 963 5420 1701
mp 5411 5421 1701
mp 4863 5407 5422
intro 5423
intro 5424
gen 5425
mp 966 5399 5426
= 2803 142
imp 5428 89
all 5429
imp 5430 89
imp 2816 123
imp 4086 5432
spec 139 759 5418
spec 5433 127 5434
* 602 1089
s 5436
= 7 5437
imp 5438 89
all 5439
imp 5440 89
* 1 5437
+ 5442 5
= 1234 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5441 5448
imp 5449 89
= 8 1234
imp 5451 89
all 5452
imp 5453 89
imp 5450 5454
= 8 1267
imp 5456 89
all 5457
imp 5458 89
imp 1276 5459
all 5460
= 8 2155
imp 5462 89
all 5463
imp 5464 89
imp 4458 5465
all 5466
all 5467
spec 1126 759 1701
spec 5468 468 5469
spec 5461 17 5470
spec 5455 1 5471
mp 3873 5472 1701
mp 5403 5435 5473
mp 5431 5474 1701
mp 963 5427 5475
imp 3967 5313
imp 1942 5477
all 5478
all 5479
imp 5480 89
all 5481
imp 5482 89
spec 5481 1 1701
= 5 468
imp 5485 89
= 624 1089
imp 5487 89
all 5488
imp 5489 89
= 759 4571
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 4570 5495
imp 5496 89
= 142 4571
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
imp 4570 5502
imp 5503 89
imp 5497 5504
imp 5490 5505
= 468 3937
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 3935 5511
imp 5512 89
imp 5351 5513
imp 2077 5514
all 5515
spec 5516 5 1701
spec 5506 1 5517
mp 1227 5518 1701
* 318 2155
s 5520
= 7 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 5
= 2225 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
imp 5534 5497
imp 5490 5535
imp 3991 5351
imp 2077 5537
all 5538
spec 5539 5 1701
spec 5536 1 5540
mp 1227 5541 1701
mp 3944 5542 1701
mp 5045 5519 5543
intro 5544
= 25 759
imp 5546 89
all 5547
imp 5548 89
spec 4088 468 4089
spec 4095 468 4096
mp 1356 5551 1701
mp 5549 5550 5552
mp 5486 5553 1701
mp 1227 5545 5554
mp 4925 1701 5555
intro 5556
* 6 1234
s 5558
= 184 5559
imp 5560 89
all 5561
imp 5562 89
* 1 5559
+ 5564 17
= 142 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5563 5570
imp 5571 89
subst 275 5 468 1701 4124
* 1352 1267
s 5574
= 7 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 5
= 2155 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
* 1938 1234
s 5589
= 7 5590
imp 5591 89
all 5592
imp 5593 89
* 1 5590
+ 5595 5
= 142 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5594 5601
imp 5602 89
= 603 5575
imp 5604 89
all 5605
imp 5606 89
+ 5580 142
= 2155 5608
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
imp 5607 5613
imp 5614 89
* 1938 2155
s 5616
= 2473 5617
imp 5618 89
all 5619
imp 5620 89
* 1 5617
+ 5622 468
= 2225 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
imp 5621 5628
imp 5629 89
= 7 5617
imp 5631 89
all 5632
imp 5633 89
+ 5622 5
= 2225 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5634 5640
imp 5641 89
imp 5642 2436
imp 5630 5643
* 2115 2225
s 5645
= 184 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 17
= 2390 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
= 7 5646
imp 5660 89
all 5661
imp 5662 89
+ 5651 5
= 2390 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5663 5669
imp 5670 89
imp 5671 119
imp 5659 5672
all 5673
* 318 2390
s 5675
= 184 5676
imp 5677 89
all 5678
imp 5679 89
* 1 5676
+ 5681 17
= 4022 5682
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 5680 5687
imp 5688 89
= 7 5676
imp 5690 89
all 5691
imp 5692 89
+ 5681 5
= 4022 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5693 5699
imp 5700 89
imp 5701 119
imp 5689 5702
all 5703
all 5704
= 4043 1041
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 1039 5710
imp 5711 89
= 4043 1162
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 1161 5717
imp 5718 89
imp 5719 119
imp 5712 5720
all 5721
all 5722
all 5723
spec 1175 1267 1701
spec 5724 1234 5725
spec 5705 468 5726
spec 5674 127 5727
spec 5644 1 5728
mp 5615 5729 1701
mp 5588 5730 1701
subst 5603 127 1 5731 1701
intro 5732
* 6 2155
s 5734
= 184 5735
imp 5736 89
all 5737
imp 5738 89
* 1 5735
+ 5740 17
= 2225 5741
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
imp 5739 5746
imp 5747 89
= 1 759
refl 468
law 5750
subst 5749 468 5 5573 5751
subst 5748 5 468 5752 1701
mp 5588 5733 5753
subst 5572 468 5 5573 5754
mp 4925 1701 5755
intro 5756
mp 5486 5557 5757
intro 5758
dne 5759
intro 5760
intro 5761
gen 5762
gen 5763
mp 5250 5484 5764
intro 5765
intro 5766
mp 5272 1701 1701
intro 5768
intro 5769
mp 5274 1701 5770
intro 5771
dne 5772
mp 5272 5767 5773
intro 5774
mp 5268 1701 1701
intro 5776
intro 5777
mp 5274 1701 5778
intro 5779
dne 5780
mp 5268 5775 5781
intro 5782
mp 5275 5783 1701
mp 5483 1701 5784
intro 5785
gen 5786
mp 5277 5476 5787
intro 5788
dne 5789
mp 5253 1701 5790
intro 5791
gen 5792
mp 5229 5246 5793
intro 5794
dne 5795
mp 5227 1701 5796
intro 5797
gen 5798
mp 5167 5216 5799
intro 5800
dne 5801
intro 5802
= 25 183
imp 5804 89
all 5805
imp 5806 89
imp 201 123
imp 5807 5808
spec 139 208 5418
spec 5809 17 5810
spec 117 1 1701
mp 117 5811 5812
mp 340 5813 1701
mp 894 5803 5814
intro 5815
intro 5816
gen 5817
mp 5191 5215 5818
mp 5170 5178 5819
intro 5820
intro 5821
intro 5822
gen 5823
gen 5824
gen 5825
gen 5826
mp 1209 5161 5827
intro 5828
+ 1049 5
= 5830 468
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
imp 1161 5835
imp 5836 89
+ 1049 17
= 5838 468
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 1039 5843
imp 5844 89
= 624 5255
imp 5846 89
all 5847
imp 5848 89
* 5255 1
+ 5850 127
= 5851 759
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
= 7 5255
imp 5859 89
all 5860
imp 5861 89
+ 5850 5
= 5863 759
imp 5864 89
all 5865
imp 5866 89
imp 5867 89
imp 5862 5868
imp 5869 89
imp 5870 645
imp 5858 5871
* 5286 1
+ 5873 17
= 5874 1089
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5290 5879
imp 5880 89
= 7 5286
imp 5882 89
all 5883
imp 5884 89
+ 5873 5
= 5886 1089
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5885 5891
imp 5892 89
imp 5893 119
imp 5881 5894
all 5895
= 1132 1234
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
imp 1131 5901
imp 5902 89
= 324 1234
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 322 5908
imp 5909 89
imp 5910 119
imp 5903 5911
all 5912
all 5913
spec 1151 142 1701
spec 5914 909 5915
spec 5896 5 5916
spec 5872 1 5917
+ 5260 5
= 759 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5862 5924
imp 5925 89
imp 5926 5870
* 1084 1
+ 5928 5
= 5929 1089
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 1088 5934
imp 5935 89
imp 1098 5936
all 5937
= 1234 925
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 914 5943
imp 5944 89
= 916 1234
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
imp 914 5950
imp 5951 89
imp 5945 5952
all 5953
all 5954
spec 1156 142 1701
spec 5955 127 5956
spec 5938 17 5957
spec 5927 5 5958
mp 1048 5959 1701
mp 5845 5918 5960
spec 5927 1 5958
mp 1169 5962 1701
mp 5837 5961 5963
intro 5964
intro 5965
gen 5966
gen 5967
gen 5968
gen 5969
gen 5970
mp 1176 5829 5971
intro 5972
mp 914 1701 1701
intro 5974
intro 5975
mp 931 1701 5976
intro 5977
dne 5978
mp 914 1701 5979
mp 929 1701 1701
intro 5981
intro 5982
mp 931 1701 5983
intro 5984
dne 5985
spec 5840 1 1701
* 1007 5
+ 5988 17
= 5989 1
= 1 468
refl 142
law 5992
subst 5991 142 925 1701 5993
= 5989 42
= 1049 1040
spec 66 910 1701
spec 5996 1 5997
refl 916
law 5999
subst 5995 915 924 5998 6000
subst 5990 925 142 5994 6001
mp 917 5987 6002
intro 6003
mp 5842 1701 6004
intro 6005
gen 6006
mp 928 5986 6007
intro 6008
dne 6009
mp 920 5980 6010
intro 6011
intro 6012
gen 6013
gen 6014
gen 6015
gen 6016
mp 1157 5973 6017
intro 6018
imp 614 89
all 6020
+ 609 17
= 610 6022
+ 1 142
= 6024 4979
= 142 127
imp 6025 6026
+ 1 468
= 6028 13
= 468 5
imp 6029 6030
all 6031
spec 46 127 1701
spec 6032 17 6033
spec 6027 609 6034
+ 2621 142
= 6036 1
= 759 1
* 604 1
+ 6039 127
+ 2621 127
= 6040 6041
imp 894 645
imp 136 6043
spec 229 5 1701
spec 6044 1 6045
= 624 604
imp 6047 89
all 6048
imp 6049 89
= 603 1352
imp 6051 89
all 6052
imp 6053 89
+ 1598 127
= 6055 759
+ 6039 142
= 6057 759
imp 6058 219
imp 6056 6059
imp 6054 6060
= 2473 1938
imp 6062 89
all 6063
imp 6064 89
+ 2081 142
= 6066 1089
* 1352 1
+ 6068 468
= 6069 1089
imp 6070 219
imp 6067 6071
imp 6065 6072
all 6073
= 2987 2115
imp 6075 89
all 6076
imp 6077 89
+ 2175 468
= 6079 1234
* 1938 1
+ 6081 17
= 6082 1234
imp 6083 219
imp 6080 6084
imp 6078 6085
all 6086
all 6087
= 603 2300
imp 6089 89
all 6090
imp 6091 89
+ 2343 127
= 6093 1267
* 2115 1
+ 6095 17
= 6096 1267
imp 6097 219
imp 6094 6098
imp 6092 6099
all 6100
all 6101
all 6102
= 610 2155
= 613 2155
imp 6105 219
imp 6104 6106
imp 608 6107
all 6108
all 6109
all 6110
all 6111
spec 622 468 1701
spec 6112 142 6113
spec 6103 17 6114
spec 6088 127 6115
spec 6074 1 6116
spec 6061 5 6117
mp 6050 6118 1701
mp 614 6119 1701
mp 611 6120 1701
mp 123 6046 6121
= 2473 1352
imp 6123 89
all 6124
imp 6125 89
= 6036 759
= 6040 759
imp 6128 894
imp 6127 6129
imp 6126 6130
= 2987 1938
imp 6132 89
all 6133
imp 6134 89
+ 2081 468
= 6136 1089
+ 6068 142
= 6138 1089
imp 6139 219
imp 6137 6140
imp 6135 6141
all 6142
= 4157 2115
imp 6144 89
all 6145
imp 6146 89
+ 2175 759
= 6148 1234
imp 6149 6084
imp 6147 6150
all 6151
all 6152
spec 6103 127 6114
spec 6153 17 6154
spec 6143 5 6155
spec 6131 1 6156
mp 608 6157 1701
mp 611 6158 1701
mp 614 6159 1701
mp 219 6122 6160
subst 275 5 1 6161 4124
subst 1710 1 5 6162 1900
refl 6022
law 6164
subst 6042 5 1 6163 6165
= 1 6055
refl 613
law 6168
subst 6167 613 468 1701 6169
subst 6038 613 6022 6166 6170
subst 6037 468 6022 6171 1701
mp 6023 6035 6172
mp 2435 1701 6173
intro 6174
gen 6175
mp 6021 1701 6176
intro 6177
dne 6178
mp 37 1701 6179
intro 6180
gen 6181
mp 1135 1701 6182
intro 6183
dne 6184
intro 6185
mp 1143 1701 1701
intro 6187
intro 6188
mp 1145 1701 6189
intro 6190
dne 6191
mp 1143 6186 6192
intro 6193
mp 322 1701 1701
intro 6195
intro 6196
mp 1145 1701 6197
intro 6198
dne 6199
mp 322 6194 6200
intro 6201
mp 1146 6202 1701
intro 6203
mp 1136 1701 1701
intro 6205
intro 6206
mp 1138 1701 6207
intro 6208
dne 6209
mp 1136 6204 6210
intro 6211
mp 1131 1701 1701
intro 6213
intro 6214
mp 1138 1701 6215
intro 6216
dne 6217
mp 1131 6212 6218
intro 6219
mp 1139 6220 1701
intro 6221
intro 6222
gen 6223
gen 6224
gen 6225
gen 6226
mp 1152 6019 6227
intro 6228
+ 5 924
= 6230 142
spec 5413 924 1701
* 5 1007
+ 17 6233
= 6234 1
= 25 42
spec 15 5 1701
spec 6236 924 6237
subst 6235 925 142 5994 6238
mp 6231 6232 6239
intro 6240
mp 5415 1701 6241
intro 6242
gen 6243
mp 928 5986 6244
intro 6245
dne 6246
intro 6247
gen 6248
gen 6249
gen 6250
gen 6251
mp 1127 6229 6252
intro 6253
* 6 468
s 6255
* 6256 1
* 5255 17
s 6258
= 6257 6259
imp 6260 89
all 6261
imp 6262 89
imp 570 6263
all 6264
imp 6265 89
all 6266
imp 219 542
imp 310 6268
all 6269
* 6 759
s 6271
* 6272 1
* 3860 17
s 6274
= 6273 6275
imp 6276 89
all 6277
imp 6278 89
imp 340 6279
all 6280
imp 6281 89
all 6282
imp 6283 89
imp 6270 6284
imp 687 6285
spec 1021 17 1701
spec 6286 5 6287
mp 360 6288 1701
mp 1071 6289 1701
+ 5260 127
= 5 6291
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 5849 6296
imp 6297 89
imp 1243 4925
imp 1227 6299
all 6300
all 6301
imp 6302 89
imp 6298 6303
imp 6304 89
imp 6305 89
all 6306
imp 6307 89
s 5988
* 1006 468
+ 6310 17
* 6309 6311
+ 468 6312
= 6313 1041
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 1039 6318
imp 6319 89
* 5286 127
s 6321
* 5285 1089
+ 6323 142
* 6322 6324
+ 1089 6325
= 6326 1091
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 1088 6331
imp 6332 89
imp 1098 6333
imp 1082 6334
all 6335
all 6336
imp 6337 89
imp 6320 6338
imp 6339 89
s 915
* 909 142
+ 6342 5
* 6341 6343
+ 142 6344
spec 6306 6345 1701
= 25 1006
imp 6347 89
all 6348
imp 6349 89
imp 136 4094
spec 190 5 1701
spec 6351 909 6352
= 143 1006
imp 6354 89
all 6355
imp 6356 89
= 25 142
imp 6358 89
all 6359
imp 6360 89
= 128 468
imp 6362 89
all 6363
imp 6364 89
imp 4701 136
imp 6365 6366
= 143 17
imp 6368 89
all 6369
imp 6370 89
imp 123 1180
imp 6371 6372
all 6373
spec 140 5 1701
spec 6374 127 6375
spec 6367 909 6376
mp 6361 6377 1701
+ 3758 1
= 6379 1006
imp 6380 89
all 6381
imp 6382 89
= 143 3758
imp 6384 89
all 6385
imp 6386 89
* 51 468
= 4697 6388
imp 6389 89
all 6390
imp 6391 89
+ 6388 1
= 6393 5
imp 6394 89
all 6395
imp 6396 89
imp 6397 4701
imp 6392 6398
= 4709 17
imp 6400 89
all 6401
imp 6402 89
imp 123 4713
imp 6403 6404
all 6405
spec 140 127 1701
spec 6406 3118 6407
spec 6399 909 6408
= 127 3118
imp 2436 4701
spec 125 127 1701
spec 6411 3118 6412
= 1 3758
spec 56 127 1701
refl 3118
law 6416
subst 6414 3118 127 6415 6417
mp 6410 6413 6418
mp 6387 6409 6419
= 143 142
imp 6421 89
all 6422
imp 6423 89
= 306 318
imp 6425 89
all 6426
imp 6427 89
= 306 602
imp 6429 89
all 6430
imp 6431 89
= 6393 609
imp 6433 89
all 6434
imp 6435 89
imp 4701 6436
imp 6432 6437
= 306 604
imp 6439 89
all 6440
imp 6441 89
+ 2707 1
= 6443 1598
imp 6444 89
all 6445
imp 6446 89
imp 123 6447
imp 6442 6448
all 6449
= 6443 163
imp 6451 89
all 6452
imp 6453 89
imp 123 6454
imp 360 6455
all 6456
all 6457
spec 172 51 1701
spec 6458 183 6459
spec 6450 127 6460
spec 6438 127 6461
spec 316 17 1701
mp 6428 6462 6463
spec 107 127 1701
mp 6424 6464 6465
mp 6383 6420 6466
mp 6357 6378 6467
mp 6350 6353 6468
mp 1039 1701 6469
* 1 6343
+ 6471 142
* 6472 910
+ 6473 5
= 6345 6474
spec 6315 6472 1701
s 1049
* 6477 6311
+ 468 6478
* 1 6311
+ 6480 468
* 6481 1007
+ 6482 17
= 6479 6483
s 5850
* 5254 759
+ 6486 5
* 6485 6487
+ 759 6488
* 1 6487
+ 6490 759
* 6491 5255
+ 6492 5
= 6489 6493
all 6494
s 5873
* 5285 17
+ 6497 5
* 6496 6498
+ 17 6499
* 1 6498
+ 6501 17
* 6502 5286
+ 6503 5
= 6500 6504
all 6505
all 6506
spec 1034 909 1701
spec 6507 142 6508
spec 6495 5 6509
spec 6484 1 6510
mp 6475 6476 6511
intro 6512
mp 6317 6470 6513
intro 6514
mp 6320 1701 6515
= 5928 6325
imp 6517 89
all 6518
imp 6519 89
* 4433 1
= 6521 5
imp 6522 89
all 6523
imp 6524 89
+ 1234 5
= 6526 4470
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 4469 6531
imp 6532 89
imp 6525 6533
imp 4477 6534
+ 6486 127
* 6259 6536
= 184 4479
imp 6538 89
all 6539
imp 6540 89
+ 4484 17
= 1267 6542
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
imp 6541 6547
imp 6548 89
* 4479 1
= 6550 5
imp 6551 89
all 6552
imp 6553 89
+ 1267 5
= 6555 6542
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6541 6560
imp 6561 89
imp 6554 6562
imp 6549 6563
all 6564
= 184 5053
imp 6566 89
all 6567
imp 6568 89
+ 5058 17
= 2155 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
* 5053 1
= 6578 5
imp 6579 89
all 6580
imp 6581 89
+ 2155 5
= 6583 6570
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
imp 6569 6588
imp 6589 89
imp 6582 6590
imp 6577 6591
all 6592
all 6593
= 2225 1041
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
imp 1039 6599
imp 6600 89
+ 2225 5
= 6602 1041
imp 6603 89
all 6604
imp 6605 89
imp 6606 89
imp 1039 6607
imp 6608 89
imp 1053 6609
imp 6601 6610
all 6611
all 6612
all 6613
spec 1067 759 1701
spec 6614 468 6615
spec 6594 5 6616
spec 6565 1 6617
spec 6535 6537 6618
mp 1098 6619 1701
= 5928 6322
imp 6621 89
all 6622
imp 6623 89
* 1352 1089
s 6625
* 6626 142
s 6627
= 6521 6628
imp 6629 89
all 6630
imp 6631 89
* 6628 5
= 6521 6633
imp 6634 89
all 6635
imp 6636 89
imp 6632 6637
= 6550 17
imp 6639 89
all 6640
imp 6641 89
= 6550 69
imp 6643 89
all 6644
imp 6645 89
imp 6642 6646
all 6647
spec 828 6256 1701
spec 6648 6259 6649
spec 6638 6536 6650
= 7 759
imp 6652 89
all 6653
imp 6654 89
* 6 1089
s 6656
* 6657 1
= 6658 6628
imp 6659 89
all 6660
imp 6661 89
imp 6655 6662
spec 6663 5 1701
mp 1082 6664 1701
mp 6624 6651 6665
mp 6520 6620 6666
intro 6667
intro 6668
gen 6669
gen 6670
mp 6337 6516 6671
intro 6672
mp 6340 6346 6673
intro 6674
mp 6308 1701 6675
intro 6676
gen 6677
mp 6267 6290 6678
intro 6679
dne 6680
intro 6681
intro 6682
intro 6683
gen 6684
gen 6685
gen 6686
gen 6687
mp 1122 6254 6688
intro 6689
mp 1039 1701 1701
intro 6691
intro 6692
mp 1047 1701 6693
intro 6694
dne 6695
mp 1039 1701 6696
mp 1045 1701 1701
intro 6698
intro 6699
mp 1047 1701 6700
intro 6701
dne 6702
+ 759 17
= 6704 6291
imp 6705 89
all 6706
imp 6707 89
= 5850 17
imp 6709 89
all 6710
+ 1089 127
+ 5291 142
= 6712 6713
imp 6714 89
all 6715
imp 6716 89
* 8 5255
+ 6718 127
= 6704 6719
spec 6715 8 1701
* 18 5286
+ 6722 142
= 4979 6723
* 5 5255
+ 6725 127
= 1 1089
refl 759
law 6728
subst 6727 759 6726 1701 6729
* 17 5286
+ 6731 142
+ 6732 1
= 6733 6723
* 5286 5
= 1 6735
refl 5850
law 6737
subst 6736 5850 17 1701 6738
subst 258 17 5850 6739 2446
+ 6732 6735
= 6741 1
* 142 468
* 1 6743
* 5 6743
+ 1399 127
+ 6745 6746
+ 5 6747
+ 2202 6748
+ 6744 6749
+ 1 6750
= 1 6723
= 6723 1
+ 6745 1399
+ 5 6754
+ 2202 6755
+ 6744 6756
+ 1 6757
+ 6758 127
* 468 759
* 5 6760
* 17 6760
+ 6762 2437
+ 17 6763
+ 1505 6764
+ 6761 6765
+ 5 6766
+ 6767 142
= 6768 1
+ 6757 127
+ 1 6770
+ 6766 142
+ 5 6772
= 6773 8
= 6772 1
+ 6756 127
+ 6744 6776
+ 6765 142
+ 6761 6778
+ 6761 1
= 6779 6780
= 6778 1
+ 6755 127
+ 2202 6783
+ 6764 142
+ 1505 6785
+ 1505 1
= 6786 6787
= 6785 1
+ 6754 127
+ 5 6790
+ 6763 142
+ 17 6792
= 6793 25
+ 6763 1
+ 2437 1
+ 6762 6796
= 6795 6797
* 759 1089
* 127 6799
+ 6800 5
+ 6801 1
+ 6800 8
= 6802 6803
all 6804
spec 23 6745 1701
spec 6805 1399 6806
spec 6798 127 6807
refl 6791
law 6809
subst 6794 6790 6747 6808 6810
+ 6764 1
+ 17 6795
= 6812 6813
+ 127 8
= 174 6815
all 6816
spec 23 5 1701
spec 6817 6754 6818
spec 6814 127 6819
subst 6789 6791 6748 6811 6820
refl 6784
law 6822
subst 6788 6783 6748 6821 6823
+ 6765 1
+ 1505 6812
= 6825 6826
* 17 1089
+ 6828 5
+ 6829 1
+ 6828 8
= 6830 6831
all 6832
spec 23 2202 1701
spec 6833 6755 6834
spec 6827 127 6835
subst 6782 6784 6749 6824 6836
refl 6777
law 6838
subst 6781 6776 6749 6837 6839
+ 6766 1
+ 6761 6825
= 6841 6842
* 17 6799
+ 6844 5
+ 6845 1
+ 6844 8
= 6846 6847
all 6848
spec 23 6744 1701
spec 6849 6756 6850
spec 6843 127 6851
subst 6775 6777 6750 6840 6852
refl 6771
law 6854
subst 6774 6770 6750 6853 6855
+ 6767 1
+ 5 6841
= 6857 6858
spec 23 1 1701
spec 22 6757 6860
spec 6859 127 6861
subst 6769 6771 6751 6856 6862
= 6723 6024
= 6722 1
+ 6743 468
+ 51 6866
* 13 6867
+ 5 17
+ 6760 759
+ 51 6870
* 6869 6871
= 6872 1
+ 6744 2202
+ 1 6874
+ 6875 6755
+ 6761 1505
+ 5 6877
+ 6878 6764
= 6879 1
+ 6874 6755
+ 1 6881
+ 6877 6764
+ 5 6883
= 6884 8
+ 6877 1
+ 6761 6787
= 6886 6887
spec 6849 2202 6850
spec 6888 6755 6889
refl 6882
law 6891
subst 6885 6881 6757 6890 6892
+ 6878 1
+ 5 6886
= 6894 6895
spec 22 6874 6860
spec 6896 6755 6897
subst 6880 6882 6758 6893 6898
* 1 6867
* 5 6867
+ 6900 6901
* 5 6871
* 17 6871
+ 6903 6904
= 6905 1
+ 6875 6901
+ 6878 6904
= 6908 6894
= 6904 1
* 5 51
* 5 6866
+ 6911 6912
* 17 51
* 17 6870
+ 6914 6915
= 6916 1
+ 5 6912
+ 17 6915
= 6919 25
+ 6760 1
* 17 6921
+ 6762 70
= 6922 6923
* 127 8
+ 163 269
= 6925 6926
all 6927
spec 74 5 1701
spec 6928 6743 6929
spec 6924 468 6930
refl 6918
law 6932
subst 6920 6912 6754 6931 6933
+ 1 6915
= 6916 6935
spec 53 5 1701
refl 6913
law 6938
subst 6936 6911 5 6937 6939
subst 6917 6918 6755 6934 6940
* 17 306
+ 6914 70
= 6942 6943
spec 6928 51 6929
spec 6944 6866 6945
subst 6910 6913 6755 6941 6946
refl 6907
law 6948
subst 6909 6901 6755 6947 6949
+ 1 6904
= 6905 6951
= 6903 1
* 1 6866
+ 52 6954
* 5 6870
+ 6911 6956
= 6957 1
+ 1 6954
+ 5 6956
= 6960 8
* 5 6921
+ 6761 59
= 6962 6963
spec 74 1 1701
spec 73 6743 6965
spec 6964 468 6966
refl 6959
law 6968
subst 6961 6954 6874 6967 6969
+ 1 6956
= 6957 6971
spec 53 1 1701
refl 6955
law 6974
subst 6972 52 1 6973 6975
subst 6958 6959 6875 6970 6976
* 5 306
+ 6911 59
= 6978 6979
spec 73 51 6965
spec 6980 6866 6981
subst 6953 6955 6875 6977 6982
refl 6902
law 6984
subst 6952 6900 6875 6983 6985
subst 6906 6907 6876 6950 6986
* 6869 1
+ 59 70
= 6988 6989
spec 80 1 1701
spec 79 5 6991
spec 6990 6867 6992
subst 6873 6902 6876 6987 6993
subst 6873 6876 6758 6899 6994
* 13 5255
* 6869 5286
= 6997 6988
= 5286 1
+ 6866 51
+ 6870 51
= 7001 1
+ 51 468
+ 6743 7003
+ 6760 306
+ 51 6921
= 7005 7006
+ 6799 8
+ 6799 1
+ 5 7009
= 7008 7010
all 7011
spec 34 6743 1701
spec 7012 51 7013
spec 7007 468 7014
+ 468 51
+ 6743 7016
+ 759 51
+ 6760 7018
= 7019 6921
+ 1 759
= 4709 7021
spec 15 468 1701
spec 7022 51 7023
refl 7017
law 7025
subst 7020 7016 7003 7024 7026
+ 6870 1
+ 6760 4709
= 7028 7029
+ 6799 5
+ 7031 1
= 7032 7008
all 7033
spec 23 6743 1701
spec 7034 468 7035
spec 7030 51 7036
subst 7002 7017 7004 7027 7037
subst 7002 7004 6867 7015 7038
s 6866
= 1 7001
+ 6866 0
s 7042
+ 6870 0
s 7044
= 7045 208
add0 6866
law 7047
refl 7043
law 7049
subst 7046 7042 6866 7048 7050
addS 6866 0
law 7052
subst 7002 7043 7040 7051 7053
refl 7000
law 7055
subst 7041 7000 7040 7054 7056
= 5286 208
= 5285 1
+ 51 142
* 7060 468
* 7003 759
= 7062 1
+ 468 6743
spec 7022 6743 7023
+ 6388 6743
* 51 759
+ 7067 6760
+ 1 6760
= 7068 7069
spec 56 468 1701
refl 7066
law 7072
subst 7070 6388 468 7071 7073
* 7003 1
+ 55 471
= 7075 7076
+ 51 5
* 7078 1
+ 55 59
= 7079 7080
all 7081
spec 80 51 1701
spec 7082 142 7083
spec 7077 468 7084
subst 7063 7066 7064 7074 7085
subst 7063 7064 6866 7065 7086
= 5285 2256
= 604 1
+ 142 51
= 4697 6028
spec 15 142 1701
spec 7091 51 7092
= 1 7016
= 7016 1
+ 142 0
s 7096
+ 468 0
s 7098
= 7099 208
add0 142
law 7101
refl 7097
law 7103
subst 7100 7096 142 7102 7104
addS 142 0
law 7106
subst 7095 7097 602 7105 7107
refl 7090
law 7109
subst 7094 7090 602 7108 7110
subst 7089 7090 7060 7093 7111
refl 5254
law 7113
subst 7088 602 7060 7112 7114
subst 7059 7061 6866 7087 7115
refl 5255
law 7117
subst 7058 5254 6866 7116 7118
subst 6999 7040 7000 7057 7119
subst 6999 7000 6867 7039 7120
refl 6996
law 7122
subst 6998 5255 6867 7121 7123
= 6722 5291
spec 6236 1 6237
refl 6718
law 7127
subst 7125 8 13 7126 7128
subst 6865 6996 6868 7124 7129
subst 6865 6868 6758 6995 7130
refl 6719
law 7132
subst 6864 6718 6758 7131 7133
subst 6753 6759 6751 6863 7134
subst 6752 6719 6751 7135 7133
+ 6748 6875
+ 2437 142
+ 6762 7138
+ 17 7139
+ 7140 6878
= 7141 1
+ 2202 6747
+ 6744 7143
+ 1 7144
+ 5 7145
+ 1505 7139
+ 6761 7147
+ 5 7148
+ 17 7149
= 7150 1
+ 5 7144
+ 1 7152
+ 17 7148
+ 5 7154
= 7155 8
= 7154 1
+ 5 7143
+ 6744 7158
+ 17 7147
+ 6761 7160
= 7161 6780
+ 17 6787
+ 1505 25
= 7163 7164
+ 5 128
= 6815 7166
all 7167
spec 34 5 1701
spec 7168 2202 7169
spec 7165 6747 7170
refl 7159
law 7172
subst 7162 7158 6749 7171 7173
+ 17 6780
+ 6761 25
= 7175 7176
spec 7168 6744 7169
spec 7177 7143 7178
subst 7157 7159 6750 7174 7179
refl 7153
law 7181
subst 7156 7152 6750 7180 7182
spec 7168 1 7169
spec 32 7144 7184
subst 7151 7153 6751 7183 7185
+ 6747 6875
+ 5 7187
+ 7139 6878
+ 17 7189
= 7190 25
= 7189 1
+ 2202 6746
+ 6744 7193
+ 1 7194
+ 6745 7195
+ 1505 7138
+ 6761 7197
+ 5 7198
+ 6762 7199
= 7200 1
+ 6745 7194
+ 1 7202
+ 6762 7198
+ 5 7204
= 7205 8
= 7204 1
+ 6745 7193
+ 6744 7208
+ 6762 7197
+ 6761 7210
= 7211 6780
+ 6762 6787
+ 6762 1
+ 1505 7214
= 7213 7215
+ 6800 1
+ 5 7217
= 6803 7218
all 7219
spec 34 6745 1701
spec 7220 2202 7221
spec 7216 6746 7222
refl 7209
law 7224
subst 7212 7208 7143 7223 7225
+ 6762 6780
+ 6761 7214
= 7227 7228
spec 7220 6744 7221
spec 7229 7193 7230
subst 7207 7209 7144 7226 7231
refl 7203
law 7233
subst 7206 7202 7144 7232 7234
+ 6762 8
+ 5 7214
= 7236 7237
spec 7220 1 7221
spec 7238 7194 7239
subst 7201 7203 7145 7235 7240
+ 6746 6875
+ 6745 7242
+ 7138 6878
+ 6762 7244
= 7245 7214
= 7244 1
+ 2202 127
+ 6744 7248
+ 1 7249
+ 1399 7250
+ 1505 142
+ 6761 7252
+ 5 7253
+ 2437 7254
= 7255 1
+ 1399 7249
+ 1 7257
+ 2437 7253
+ 5 7259
= 7260 8
= 7259 1
+ 1399 7248
+ 6744 7263
+ 2437 7252
+ 6761 7265
= 7266 6780
+ 2437 6787
+ 1505 6796
= 7268 7269
* 127 1089
+ 7271 8
+ 7271 1
+ 5 7273
= 7272 7274
all 7275
spec 34 1399 1701
spec 7276 2202 7277
spec 7270 127 7278
refl 7264
law 7280
subst 7267 7263 7193 7279 7281
+ 2437 6780
+ 6761 6796
= 7283 7284
spec 7276 6744 7277
spec 7285 7248 7286
subst 7262 7264 7194 7282 7287
refl 7258
law 7289
subst 7261 7257 7194 7288 7290
+ 2437 8
+ 5 6796
= 7292 7293
spec 7276 1 7277
spec 7294 7249 7295
subst 7256 7258 7195 7291 7296
+ 127 6875
+ 1399 7298
+ 142 6878
+ 2437 7300
= 7301 6796
= 7300 1
+ 127 6874
+ 1 7304
+ 142 6877
+ 5 7306
= 7307 8
= 7306 1
+ 127 2202
+ 6744 7310
+ 142 1505
+ 6761 7312
= 7313 6780
= 143 6024
spec 15 127 1701
spec 7315 2202 7316
refl 7311
law 7318
subst 7314 7310 7248 7317 7319
+ 142 6780
+ 6761 143
= 7321 7322
+ 468 8
+ 5 4697
= 7324 7325
all 7326
spec 34 127 1701
spec 7327 6744 7328
spec 7323 2202 7329
subst 7309 7311 7249 7320 7330
refl 7305
law 7332
subst 7308 7304 7249 7331 7333
+ 142 8
+ 5 143
= 7335 7336
spec 7327 1 7328
spec 7337 6874 7338
subst 7303 7305 7250 7334 7339
refl 7299
law 7341
subst 7302 7298 7250 7340 7342
+ 7138 1
+ 2437 143
= 7344 7345
+ 7271 5
+ 7347 1
= 7348 7272
all 7349
spec 23 1399 1701
spec 7350 127 7351
spec 7346 6875 7352
subst 7247 7299 7251 7343 7353
subst 7247 7251 7195 7297 7354
refl 7243
law 7356
subst 7246 7242 7195 7355 7357
+ 7139 1
+ 6762 7344
= 7359 7360
spec 6805 6746 6806
spec 7361 6875 7362
subst 7192 7243 7196 7358 7363
subst 7192 7196 7145 7241 7364
refl 7188
law 7366
subst 7191 7187 7145 7365 7367
+ 7140 1
+ 17 7359
= 7369 7370
spec 6817 6747 6818
spec 7371 6875 7372
subst 7142 7188 7146 7368 7373
subst 7142 7146 6751 7186 7374
+ 6748 5850
+ 7140 6735
= 7377 7369
= 6735 1
* 6867 1
* 6871 5
= 7381 1
* 6866 1
+ 55 7383
* 6870 5
+ 1302 7385
= 7386 1
+ 1 7383
+ 5 7385
= 7389 8
= 7385 1
* 6743 1
+ 7392 471
* 6760 5
* 759 5
+ 7394 7395
= 7396 1
+ 6744 471
+ 6761 7395
= 7399 6780
* 759 1
= 7401 2256
spec 66 468 1701
spec 7402 1 7403
refl 7398
law 7405
subst 7400 471 2202 7404 7406
+ 1 7395
= 7396 7408
= 7394 1
* 142 2202
* 468 1505
= 7412 1
* 2108 468
* 1399 1
* 5 471
= 7415 7416
spec 86 1 1701
spec 85 142 7418
spec 7417 468 7419
* 504 468
* 469 759
= 7422 2256
= 471 2202
spec 66 142 1701
spec 7424 1 7425
refl 7421
law 7427
subst 7423 504 2108 7426 7428
= 1 7422
* 469 1
* 468 59
= 7431 7432
* 7395 1
* 759 59
= 7434 7435
all 7436
spec 86 142 1701
spec 7437 1 7438
spec 7433 468 7439
subst 7430 7421 7411 7440 7428
subst 7413 7421 7414 7429 7441
subst 7413 7414 6744 7420 7442
* 142 471
* 468 7395
= 7445 471
refl 7444
law 7447
subst 7446 471 2202 7404 7448
* 6760 1
* 468 7401
= 7450 7451
spec 7437 468 7438
spec 7452 1 7453
subst 7410 7444 7411 7449 7454
subst 7410 7411 6744 7443 7455
refl 7393
law 7457
subst 7409 7392 6744 7456 7458
subst 7397 7398 6874 7407 7459
* 6870 1
+ 7450 7401
= 7461 7462
* 7031 1
* 6799 1
+ 7465 59
= 7464 7466
all 7467
spec 80 6743 1701
spec 7468 468 7469
spec 7463 1 7470
subst 7391 7393 6874 7460 7471
refl 7388
law 7473
subst 7390 7383 6874 7472 7474
+ 1 7385
= 7386 7476
refl 7384
law 7478
subst 7477 55 1 3272 7479
subst 7387 7388 6875 7475 7480
* 6871 1
+ 55 7461
= 7482 7483
spec 7082 6866 7083
spec 7484 1 7485
subst 7382 7384 6875 7481 7486
= 6735 64
subst 7488 5255 6867 7121 6738
subst 7379 7380 6875 7487 7489
refl 7376
law 7491
subst 7378 5850 6875 7490 7492
+ 1 6735
= 6741 7494
= 6732 1
= 6732 6024
= 6731 1
= 6731 70
refl 6725
law 7500
subst 7499 5255 6867 7121 7501
subst 7498 6901 6755 6947 7502
refl 6726
law 7504
subst 7497 6725 6755 7503 7505
subst 7496 6783 6748 6821 7506
+ 6726 5850
refl 7508
law 7509
subst 7495 6726 6748 7507 7510
subst 6742 7376 7137 7493 7511
subst 6742 7137 6751 7375 7512
subst 6742 6751 6719 7136 7513
subst 6734 5850 17 6740 7514
subst 6724 6726 759 6730 7515
mp 6720 6721 7516
intro 7517
mp 6717 1701 7518
intro 7519
gen 7520
mp 6711 1701 7521
intro 7522
dne 7523
mp 6708 1701 7524
intro 7525
gen 7526
mp 1044 6703 7527
intro 7528
dne 7529
mp 1058 6697 7530
intro 7531
intro 7532
intro 7533
gen 7534
gen 7535
gen 7536
gen 7537
gen 7538
mp 1068 6690 7539
intro 7540
* 1210 630
+ 127 7542
= 7543 1
* 1 3379
* 1 783
* 17 1473
* 1 7547
+ 17 783
+ 5 7549
+ 7548 7550
+ 7546 7551
+ 7545 7552
+ 64 7553
* 5 630
+ 7555 127
* 7556 602
+ 7557 17
= 1 7558
= 7558 1
+ 7548 7549
+ 7546 7561
+ 7545 7562
+ 64 7563
+ 7564 5
* 5 778
* 5 3236
* 127 1752
* 5 7568
+ 127 3236
+ 7569 7570
+ 7567 7571
+ 7566 7572
+ 1750 7573
+ 7574 17
= 7575 1
+ 7563 5
+ 64 7577
+ 7573 17
+ 1750 7579
+ 1750 1
= 7580 7581
= 7579 1
+ 7562 5
+ 7545 7584
+ 7572 17
+ 7566 7586
+ 7566 1
= 7587 7588
= 7586 1
+ 7561 5
+ 7546 7591
+ 7571 17
+ 7567 7593
+ 7567 1
= 7594 7595
= 7593 1
+ 7549 5
+ 7548 7598
+ 7570 17
+ 7569 7600
+ 7569 1
= 7601 7602
= 7600 1
+ 5 783
+ 17 7605
+ 127 25
+ 17 128
= 7607 7608
all 7337
spec 34 17 1701
spec 7610 5 7611
spec 7609 783 7612
+ 783 5
+ 17 7614
+ 3236 17
+ 127 7616
= 7617 128
+ 3236 1
+ 1 3236
= 7619 7620
spec 15 783 1701
spec 7621 5 7622
refl 7615
law 7624
subst 7618 7614 7605 7623 7625
+ 7570 1
+ 127 7619
= 7627 7628
+ 4781 1
= 7630 7335
all 7631
spec 23 17 1701
spec 7632 783 7633
spec 7629 5 7634
subst 7604 7615 7606 7626 7635
subst 7604 7606 7550 7613 7636
refl 7599
law 7638
subst 7603 7598 7550 7637 7639
+ 7571 1
+ 7569 7627
= 7641 7642
* 468 468
* 142 7644
* 17 7645
+ 7646 5
+ 7647 1
+ 7646 8
= 7648 7649
all 7650
spec 23 7548 1701
spec 7651 7549 7652
spec 7643 5 7653
subst 7597 7599 7551 7640 7654
refl 7592
law 7656
subst 7596 7591 7551 7655 7657
+ 7572 1
+ 7567 7641
= 7659 7660
* 17 6743
+ 7662 5
+ 7663 1
+ 7662 8
= 7664 7665
all 7666
spec 23 7546 1701
spec 7667 7561 7668
spec 7661 5 7669
subst 7590 7592 7552 7658 7670
refl 7585
law 7672
subst 7589 7584 7552 7671 7673
+ 7573 1
+ 7566 7659
= 7675 7676
* 17 1360
+ 7678 5
+ 7679 1
+ 7678 8
= 7680 7681
all 7682
spec 23 7545 1701
spec 7683 7562 7684
spec 7677 5 7685
subst 7583 7585 7553 7674 7686
refl 7578
law 7688
subst 7582 7577 7553 7687 7689
+ 7574 1
+ 1750 7675
= 7691 7692
+ 7614 1
+ 783 8
= 7694 7695
all 7696
spec 23 64 1701
spec 7697 7563 7698
spec 7693 5 7699
subst 7576 7578 7554 7690 7700
= 7558 42
= 7557 1
+ 7546 17
+ 64 7704
+ 51 127
* 7705 7706
+ 7567 127
+ 1750 7708
* 7709 7060
= 7710 1
+ 64 7545
+ 7712 7562
+ 1750 7566
+ 7714 1
+ 1750 7588
= 7715 7716
spec 7697 7545 7698
spec 7717 7562 7718
* 64 7706
* 7704 7706
+ 7720 7721
* 1750 7060
* 7708 7060
+ 7723 7724
= 7725 1
+ 7712 7721
+ 7714 7724
= 7728 7715
= 7724 1
+ 7546 7548
+ 7731 7549
+ 7567 7569
+ 7733 1
+ 7567 7602
= 7734 7735
spec 7667 7548 7668
spec 7736 7549 7737
* 7546 7706
* 17 7706
+ 7739 7740
* 7567 7060
* 127 7060
+ 7742 7743
= 7744 1
+ 7731 7740
+ 7733 7743
= 7747 7734
= 7743 1
+ 6914 783
* 127 51
+ 7751 3236
= 7752 7620
spec 53 17 1701
refl 7750
law 7755
subst 7753 6914 17 7754 7756
* 127 306
+ 7751 269
= 7758 7759
* 142 8
+ 502 504
= 7761 7762
all 7763
spec 74 17 1701
spec 7764 51 7765
spec 7760 127 7766
subst 7749 7750 7549 7757 7767
refl 7746
law 7769
subst 7748 7740 7549 7768 7770
+ 1 7743
= 7744 7772
= 7742 1
* 7546 51
* 7546 127
+ 7775 7776
* 7567 51
* 7567 142
+ 7778 7779
= 7780 1
+ 7546 7776
+ 7567 7779
= 7783 7595
= 7779 1
* 783 127
* 1 7786
* 3236 142
* 5 7788
= 7789 59
* 3236 1
* 127 504
= 7791 7792
* 502 1
* 142 59
= 7794 7795
all 7796
spec 86 17 1701
spec 7797 127 7798
spec 7793 127 7799
refl 7787
law 7801
subst 7790 7786 7547 7800 7802
* 7567 1
* 5 7791
= 7804 7805
spec 85 783 7418
spec 7806 127 7807
subst 7785 7787 7548 7803 7808
refl 7782
law 7810
subst 7784 7776 7548 7809 7811
+ 1 7779
= 7780 7813
spec 53 7546 1701
refl 7777
law 7816
subst 7814 7775 7546 7815 7817
subst 7781 7782 7731 7812 7818
* 7567 306
+ 7778 7804
= 7820 7821
* 7662 8
* 7662 5
* 7662 1
+ 7824 7825
= 7823 7826
all 7827
spec 74 7546 1701
spec 7828 51 7829
spec 7822 127 7830
subst 7774 7777 7731 7819 7831
refl 7741
law 7833
subst 7773 7739 7731 7832 7834
subst 7745 7746 7732 7771 7835
* 7708 1
+ 7804 269
= 7837 7838
* 7663 1
+ 7825 59
= 7840 7841
all 7842
spec 80 7546 1701
spec 7843 17 7844
spec 7839 7706 7845
subst 7730 7741 7732 7836 7846
subst 7730 7732 7562 7738 7847
refl 7727
law 7849
subst 7729 7721 7562 7848 7850
+ 1 7724
= 7725 7852
= 7723 1
* 64 51
* 64 127
+ 7855 7856
* 1750 51
* 1750 142
+ 7858 7859
= 7860 1
+ 64 7856
+ 1750 7859
= 7863 7581
* 1750 1
* 5 70
= 7865 7866
spec 85 5 7418
spec 7867 127 7868
refl 7862
law 7870
subst 7864 7856 7545 7869 7871
+ 1 7859
= 7860 7873
spec 53 64 1701
refl 7857
law 7876
subst 7874 7855 64 7875 7877
subst 7861 7862 7712 7872 7878
* 1750 306
+ 7858 7865
= 7880 7881
* 783 8
* 783 5
* 783 1
+ 7884 7885
= 7883 7886
all 7887
spec 74 64 1701
spec 7888 51 7889
spec 7882 127 7890
subst 7854 7857 7712 7879 7891
refl 7722
law 7893
subst 7853 7720 7712 7892 7894
subst 7726 7727 7713 7851 7895
* 7709 1
+ 7865 7837
= 7897 7898
* 7614 1
+ 7885 59
= 7900 7901
all 7902
spec 80 64 1701
spec 7903 7704 7904
spec 7899 7706 7905
subst 7711 7722 7713 7896 7906
subst 7711 7713 7564 7719 7907
* 7705 318
* 7709 602
= 7910 7897
= 602 1
+ 127 51
spec 7315 51 7316
= 1 7090
= 7090 1
+ 127 0
s 7917
= 7097 208
add0 127
law 7920
refl 7918
law 7922
subst 7919 7917 127 7921 7923
addS 127 0
law 7925
subst 7916 7918 318 7924 7926
refl 7913
law 7928
subst 7915 7913 318 7927 7929
subst 7912 7913 7706 7914 7930
refl 7909
law 7932
subst 7911 318 7706 7931 7933
* 1 602
= 7557 7935
= 7556 1
+ 64 7546
+ 7938 17
+ 1750 7567
+ 7940 1
+ 1750 7595
= 7941 7942
spec 7697 7546 7698
spec 7943 17 7944
= 7556 4979
= 7555 1
* 1 7605
* 5 25
+ 1750 59
= 7949 7950
spec 73 5 6965
spec 7951 783 7952
= 7555 59
= 630 1
= 630 42
= 504 2108
spec 66 127 1701
spec 7957 17 7958
refl 1024
law 7960
subst 7956 571 783 7959 7961
subst 7955 7614 7605 7623 7962
refl 1027
law 7964
subst 7954 1024 7605 7963 7965
subst 7947 7948 7938 7953 7966
refl 1028
law 7968
subst 7946 1027 7938 7967 7969
subst 7937 7939 7705 7945 7970
refl 1029
law 7972
subst 7936 1028 7705 7971 7973
subst 7703 7909 7707 7934 7974
subst 7703 7707 7564 7908 7975
refl 1030
law 7977
subst 7702 1029 7564 7976 7978
subst 7560 7565 7554 7701 7979
subst 7559 1030 7554 7980 7978
+ 7548 7605
+ 7546 7982
+ 7545 7983
+ 64 7984
+ 17 7985
+ 17 3236
+ 7569 7987
+ 7567 7988
+ 7566 7989
+ 1750 7990
+ 127 7991
= 7992 1
+ 17 7984
+ 64 7994
+ 127 7990
+ 1750 7996
= 7997 7581
= 7996 1
+ 17 7983
+ 7545 8000
+ 127 7989
+ 7566 8002
= 8003 7588
= 8002 1
+ 17 7982
+ 7546 8006
+ 127 7988
+ 7567 8008
= 8009 7595
= 8008 1
+ 7548 7606
+ 127 7987
+ 7569 8013
= 8014 7602
refl 8012
law 8016
subst 8015 7606 7550 7613 8017
+ 127 7602
+ 7569 128
= 8019 8020
spec 7610 7548 7611
spec 8021 7605 8022
subst 8011 8012 7551 8018 8023
refl 8007
law 8025
subst 8010 8006 7551 8024 8026
+ 127 7595
+ 7567 128
= 8028 8029
spec 7610 7546 7611
spec 8030 7982 8031
subst 8005 8007 7552 8027 8032
refl 8001
law 8034
subst 8004 8000 7552 8033 8035
+ 127 7588
+ 7566 128
= 8037 8038
spec 7610 7545 7611
spec 8039 7983 8040
subst 7999 8001 7553 8036 8041
refl 7995
law 8043
subst 7998 7994 7553 8042 8044
+ 127 7581
+ 1750 128
= 8046 8047
spec 7610 64 7611
spec 8048 7984 8049
subst 7993 7995 7554 8045 8050
= 7543 128
= 7542 1
+ 1 1625
+ 51 8054
* 8055 7605
+ 5 3320
+ 51 8057
* 8058 7987
= 8059 1
+ 7545 7731
+ 64 8061
+ 7605 8062
+ 7566 7733
+ 1750 8064
+ 7987 8065
= 8066 1
+ 7548 783
+ 7546 8068
+ 7545 8069
+ 64 8070
+ 5 8071
+ 7569 3236
+ 7567 8073
+ 7566 8074
+ 1750 8075
+ 17 8076
= 8077 1
+ 5 8070
+ 64 8079
+ 17 8075
+ 1750 8081
= 8082 7581
= 8081 1
+ 5 8069
+ 7545 8085
+ 17 8074
+ 7566 8087
= 8088 7588
= 8087 1
+ 5 8068
+ 7546 8091
+ 17 8073
+ 7567 8093
= 8094 7595
+ 17 7602
+ 7569 25
= 8096 8097
spec 7168 7548 7169
spec 8098 783 8099
refl 8092
law 8101
subst 8095 8091 7982 8100 8102
+ 17 7595
+ 7567 25
= 8104 8105
spec 7168 7546 7169
spec 8106 8068 8107
subst 8090 8092 7983 8103 8108
refl 8086
law 8110
subst 8089 8085 7983 8109 8111
+ 17 7588
+ 7566 25
= 8113 8114
spec 7168 7545 7169
spec 8115 8069 8116
subst 8084 8086 7984 8112 8117
refl 8080
law 8119
subst 8083 8079 7984 8118 8120
+ 17 7581
+ 1750 25
= 8122 8123
spec 7168 64 7169
spec 8124 8070 8125
subst 8078 8080 7985 8121 8126
+ 783 8062
+ 5 8128
+ 3236 8065
+ 17 8130
= 8131 25
= 8130 1
+ 783 8061
+ 64 8134
+ 3236 8064
+ 1750 8136
= 8137 7581
= 8136 1
+ 783 7731
+ 7545 8140
+ 3236 7733
+ 7566 8142
= 8143 7588
= 8142 1
+ 783 7548
+ 7546 8146
+ 3236 7569
+ 7567 8148
= 8149 7595
spec 7621 7548 7622
refl 8147
law 8152
subst 8150 8146 8068 8151 8153
+ 3236 7595
+ 7567 7619
= 8155 8156
+ 6743 8
+ 6743 1
+ 5 8159
= 8158 8160
all 8161
spec 34 783 1701
spec 8162 7546 8163
spec 8157 7548 8164
subst 8145 8147 8069 8154 8165
refl 8141
law 8167
subst 8144 8140 8069 8166 8168
+ 3236 7588
+ 7566 7619
= 8170 8171
spec 8162 7545 8163
spec 8172 7731 8173
subst 8139 8141 8070 8169 8174
refl 8135
law 8176
subst 8138 8134 8070 8175 8177
+ 3236 7581
+ 1750 7619
= 8179 8180
spec 8162 64 8163
spec 8181 8061 8182
subst 8133 8135 8071 8178 8183
refl 8129
law 8185
subst 8132 8128 8071 8184 8186
+ 7987 1
+ 17 7619
= 8188 8189
spec 6817 783 6818
spec 8190 8062 8191
subst 8067 8129 8072 8187 8192
subst 8067 8072 7985 8127 8193
* 51 7605
* 8054 7605
+ 8195 8196
* 51 7987
* 8057 7987
+ 8198 8199
= 8200 1
+ 7605 8196
+ 7987 8199
= 8203 8188
= 8199 1
+ 7545 7548
+ 7938 8206
+ 7566 7569
+ 7940 8208
= 8209 1
+ 7546 8206
+ 64 8211
+ 7567 8208
+ 1750 8213
= 8214 7581
+ 7567 7588
+ 7566 7595
= 8216 8217
+ 7662 1
+ 5 8219
= 7665 8220
all 8221
spec 34 7546 1701
spec 8222 7545 8223
spec 8218 7548 8224
refl 8212
law 8226
subst 8215 8211 8061 8225 8227
spec 7943 8206 7944
subst 8210 8212 8062 8228 8229
* 1625 7605
+ 7948 8231
* 5 7987
* 3320 7987
+ 8233 8234
= 8235 1
+ 7938 8231
+ 7940 8234
= 8238 7941
= 8234 1
* 1625 5
* 1625 783
+ 8241 8242
* 3320 17
* 3320 3236
+ 8244 8245
= 8246 1
+ 7545 8242
+ 7566 8245
= 8249 7588
= 8245 1
* 127 783
* 1 8252
* 142 3236
* 5 8254
= 8255 59
= 8254 1
* 571 127
* 629 142
= 8259 2108
refl 8258
law 8261
subst 8260 571 783 7959 8262
= 1 8259
* 629 1
* 142 269
= 8265 8266
all 7433
spec 86 127 1701
spec 8268 17 8269
spec 8267 127 8270
subst 8264 8258 8252 8271 8262
subst 8257 8258 7786 8263 8272
subst 8257 7786 7547 7800 8273
refl 8253
law 8275
subst 8256 8252 7547 8274 8276
* 3320 1
* 5 504
= 8278 8279
spec 85 127 7418
spec 8280 783 8281
subst 8251 8253 7548 8277 8282
refl 8248
law 8284
subst 8250 8242 7548 8283 8285
+ 1 8245
= 8246 8287
= 8244 1
* 1 163
* 5 161
= 8291 59
spec 7957 5 7958
refl 8290
law 8294
subst 8292 163 3379 8293 8295
spec 8280 5 8281
subst 8289 8290 7545 8296 8297
refl 8243
law 8299
subst 8288 8241 7545 8298 8300
subst 8247 8248 8206 8286 8301
* 3320 25
+ 8244 8278
= 8303 8304
* 773 8
* 773 5
* 773 1
+ 8307 8308
= 8306 8309
all 8310
spec 74 1625 1701
spec 8311 5 8312
spec 8305 783 8313
subst 8240 8243 8206 8302 8314
refl 8237
law 8316
subst 8239 8231 8206 8315 8317
+ 1 8234
= 8235 8319
refl 8232
law 8321
subst 8320 7948 7938 7953 8322
subst 8236 8237 8207 8318 8323
* 8057 1
+ 59 8278
= 8325 8326
spec 79 1625 6991
spec 8327 7605 8328
subst 8205 8232 8207 8324 8329
subst 8205 8207 8062 8230 8330
refl 8202
law 8332
subst 8204 8196 8062 8331 8333
+ 1 8199
= 8200 8335
= 8198 1
* 51 783
+ 1302 8338
* 51 3236
+ 2707 8340
= 8341 1
+ 5 8338
+ 17 8340
= 8344 25
spec 56 783 1701
refl 8343
law 8347
subst 8345 8338 783 8346 8348
+ 1 8340
= 8341 8350
spec 56 5 1701
refl 8339
law 8353
subst 8351 1302 5 8352 8354
subst 8342 8343 7605 8349 8355
* 51 25
+ 2707 55
= 8357 8358
* 51 8
+ 1302 55
= 8360 8361
all 8362
spec 74 51 1701
spec 8363 5 8364
spec 8359 783 8365
subst 8337 8339 7605 8356 8366
refl 8197
law 8368
subst 8336 8195 7605 8367 8369
subst 8201 8202 8063 8334 8370
* 8058 1
+ 55 8325
= 8372 8373
spec 7082 8054 7083
spec 8374 7605 8375
subst 8060 8197 8063 8371 8376
subst 8060 8063 7985 8194 8377
* 8055 1024
* 8058 630
= 8380 8372
refl 8379
law 8382
subst 8381 1024 7605 7963 8383
* 1 630
= 7542 8385
= 1210 1
+ 8054 51
+ 8057 51
= 8389 1
+ 51 1625
+ 1 8391
+ 5 306
+ 51 8
= 8393 8394
spec 34 1 1701
spec 33 51 8396
spec 8395 1625 8397
+ 1625 51
+ 1 8399
+ 3320 51
+ 5 8401
= 8402 8
+ 3320 1
+ 1 3320
= 8404 8405
spec 15 1625 1701
spec 8406 51 8407
refl 8400
law 8409
subst 8403 8399 8391 8408 8410
+ 8057 1
+ 5 8404
= 8412 8413
spec 22 1625 6860
spec 8414 51 8415
subst 8390 8400 8392 8411 8416
subst 8390 8392 8055 8398 8417
s 8054
= 1 8389
+ 8054 0
s 8421
+ 8057 0
s 8423
= 8424 208
add0 8054
law 8426
refl 8422
law 8428
subst 8425 8421 8054 8427 8429
addS 8054 0
law 8431
subst 8390 8422 8419 8430 8432
refl 8388
law 8434
subst 8420 8388 8419 8433 8435
= 1210 208
= 609 1
* 7706 1
* 7060 5
= 8440 1
+ 55 269
+ 1302 502
= 8443 1
+ 1 269
+ 5 502
= 8446 8
spec 7957 1 7958
refl 8445
law 8449
subst 8447 269 1625 8448 8450
+ 1 502
= 8443 8452
refl 8442
law 8454
subst 8453 55 1 3272 8455
subst 8444 8445 8054 8451 8456
* 7060 1
+ 55 504
= 8458 8459
spec 7082 127 7083
spec 8460 1 8461
subst 8441 8442 8054 8457 8462
= 609 64
refl 323
law 8465
subst 8464 318 7706 7931 8466
subst 8438 8439 8054 8463 8467
refl 1023
law 8469
subst 8437 323 8054 8468 8470
subst 8387 8419 8388 8436 8471
subst 8387 8388 8055 8418 8472
refl 1025
law 8474
subst 8386 1023 8055 8473 8475
subst 8053 8379 8056 8384 8476
subst 8053 8056 7985 8378 8477
refl 1026
law 8479
subst 8052 1025 7985 8478 8480
subst 7544 7986 7554 8051 8481
subst 7544 7554 1030 7981 8482
gen 8483
gen 8484
gen 8485
gen 8486
mp 1035 7541 8487
intro 8488
imp 340 6263
all 8490
imp 8491 89
all 8492
imp 8493 89
imp 219 8494
all 8495
spec 8495 1 1701
spec 107 1 1701
mp 107 8497 8498
intro 8499
imp 322 6263
all 8501
imp 8502 89
all 8503
imp 8504 89
imp 387 8505
imp 8495 8506
all 8507
= 7 0
imp 8509 89
all 8510
imp 8511 89
imp 8512 1013
all 8513
imp 8514 89
all 8515
imp 8516 89
imp 112 8517
ind 8495
* 6 127
s 8520
* 8521 1
* 910 0
s 8523
= 8522 8524
imp 8525 89
all 8526
imp 8527 89
imp 8512 8528
all 8529
spec 8515 0 1701
spec 196 1 1701
imp 112 201
imp 1398 8533
= 624 17
imp 8535 89
all 8536
imp 8537 89
imp 123 2820
imp 8538 8539
all 8540
spec 140 208 1701
spec 8541 0 8542
spec 8534 1 8543
mp 8512 8544 1701
spec 112 1 1701
mp 112 8545 8546
mp 195 8532 8547
intro 8548
dne 8549
intro 8550
gen 8551
mp 8530 8531 8552
intro 8553
intro 8554
mp 8518 8519 8555
spec 5809 5 5810
mp 117 8557 5812
mp 387 8558 1701
mp 219 1701 8559
= 7 602
imp 8561 89
all 8562
imp 8563 89
* 5286 17
s 8565
= 6273 8566
imp 8567 89
all 8568
imp 8569 89
imp 8564 8570
all 8571
imp 8572 89
all 8573
imp 8574 89
* 971 5
= 8576 6485
imp 8577 89
all 8578
imp 8579 89
imp 8580 89
all 8581
= 128 127
imp 8583 89
all 8584
imp 8585 89
* 1084 5
= 8587 6496
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 570 8594
imp 6424 8595
imp 5284 8596
imp 5281 8597
imp 4863 5334
imp 310 8599
all 8600
* 1229 5
s 6521
= 8602 8603
imp 8604 89
all 8605
imp 8606 89
imp 8607 89
all 8608
imp 8609 89
imp 387 8610
imp 5415 8611
imp 8601 8612
imp 5330 8613
all 8614
= 306 1089
imp 8616 89
all 8617
imp 8618 89
= 59 1234
imp 8620 89
all 8621
imp 8622 89
imp 963 8623
imp 310 8624
all 8625
* 1262 5
* 4553 1
s 8628
= 8627 8629
imp 8630 89
all 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 387 8636
imp 721 8637
imp 8626 8638
imp 8619 8639
all 8640
all 8641
spec 987 127 1701
spec 8642 17 8643
spec 8615 17 8644
spec 8598 5 8645
mp 687 8646 1701
mp 966 8647 1701
spec 107 17 1701
mp 8586 8648 8649
mp 1284 8650 1701
= 7 604
imp 8652 89
all 8653
imp 8654 89
* 6626 17
s 8656
= 6658 8657
imp 8658 89
all 8659
imp 8660 89
imp 8655 8661
all 8662
imp 8663 89
all 8664
imp 8665 89
= 7 1352
imp 8667 89
all 8668
imp 8669 89
* 5559 1
* 5590 17
s 8672
= 8671 8673
imp 8674 89
all 8675
imp 8676 89
imp 8670 8677
all 8678
imp 8679 89
all 8680
imp 8681 89
* 142 8657
+ 8683 17
* 6626 8684
s 8685
= 6658 8686
imp 8687 89
all 8688
imp 8689 89
imp 8655 8690
all 8691
* 17 6485
+ 8693 1
spec 8680 8694 1701
* 1262 1
= 8696 5
imp 8697 89
all 8698
imp 8699 89
s 6735
* 6322 8701
* 127 8701
+ 8703 5
* 5286 8704
s 8705
= 1 8686
* 6626 1
s 8708
* 142 8709
+ 8710 1
* 6626 8711
s 8712
* 6628 8709
= 8713 8714
* 5590 1
s 8716
* 5 8717
+ 8718 1
* 5590 8719
s 8720
* 5590 5
s 8722
* 8723 8717
= 8721 8724
all 8725
spec 998 5286 1701
spec 8726 127 8727
spec 8715 5 8728
refl 8706
law 8730
subst 8707 8706 8702 8729 8731
= 1 142
imp 8733 89
* 6628 8657
= 6658 8735
imp 8736 89
all 8737
imp 8738 89
* 5590 468
s 8740
= 8696 8741
imp 8742 89
all 8743
imp 8744 89
* 8741 5
= 8696 8746
imp 8747 89
all 8748
imp 8749 89
imp 8745 8750
= 6578 17
imp 8752 89
all 8753
imp 8754 89
= 6578 69
imp 8756 89
all 8757
imp 8758 89
imp 8755 8759
all 8760
* 208 759
s 8762
spec 828 8763 1701
spec 8761 6322 8764
spec 8751 8701 8765
= 8671 8741
imp 8767 89
all 8768
imp 8769 89
imp 6655 8770
spec 8771 1 1701
spec 225 1 1701
spec 224 142 8773
spec 406 1 1701
spec 405 142 8775
mp 8655 8776 1701
mp 4705 8774 8777
mp 8734 8778 1701
mp 638 8772 8779
mp 6662 8766 8780
mp 8739 1701 8781
intro 8782
* 5590 127
s 8784
* 8741 8785
= 8671 8786
imp 8787 89
all 8788
imp 8789 89
subst 1710 1 142 1701 1900
* 1352 1234
s 8792
* 8793 1
= 8794 5
imp 8795 89
all 8796
imp 8797 89
* 8701 6322
= 1 8735
* 6628 1
* 1 6628
= 8801 8802
spec 66 6322 1701
spec 8803 8701 8804
refl 8702
law 8806
subst 8800 8702 8799 8805 8807
* 4523 1
= 8809 8657
imp 8810 89
all 8811
imp 8812 89
= 8794 8785
imp 8814 89
all 8815
imp 8816 89
* 8785 5
= 8794 8818
imp 8819 89
all 8820
imp 8821 89
imp 8817 8822
* 1938 1267
s 8824
* 8825 1
= 8826 17
imp 8827 89
all 8828
imp 8829 89
= 8826 69
imp 8831 89
all 8832
imp 8833 89
imp 8830 8834
all 8835
spec 828 4494 1701
spec 8836 8701 8837
spec 8823 6322 8838
* 4494 17
= 8840 8701
spec 8811 17 1701
mp 8841 8842 1701
intro 8843
mp 8813 8839 8844
subst 8798 8799 8702 8808 8845
subst 8790 142 1 8791 8846
mp 8739 1701 8847
intro 8848
mp 8734 8783 8849
intro 8850
dne 8851
subst 8700 8702 8706 8732 8852
intro 8853
gen 8854
mp 8692 8695 8855
intro 8856
mp 8682 1701 8857
intro 8858
gen 8859
mp 8579 1701 8860
intro 8861
dne 8862
mp 8666 1701 8863
intro 8864
gen 8865
mp 8582 8651 8866
intro 8867
dne 8868
mp 8575 1701 8869
intro 8870
gen 8871
mp 8493 8560 8872
intro 8873
dne 8874
intro 8875
intro 8876
gen 8877
mp 8508 8556 8878
mp 8496 8500 8879
intro 8880
intro 8881
gen 8882
gen 8883
mp 1022 8489 8884
intro 8885
s 163
* 17 8887
+ 8888 5
* 127 8889
s 8890
= 8891 1
* 5 267
* 1 8893
* 1 17
+ 8895 1750
+ 8894 8896
+ 51 8897
s 571
* 8899 8887
= 1 8900
= 8900 1
+ 51 1750
+ 51 8895
* 8903 8904
+ 51 783
+ 51 3379
* 8906 8907
= 8908 1
+ 8894 1750
+ 8904 8910
* 5 7547
+ 8912 783
+ 8907 8913
= 8914 1
+ 8895 8910
+ 51 8916
+ 3379 8913
+ 51 8918
= 8919 306
+ 8912 1
+ 3379 8921
+ 3379 1
+ 8912 8923
= 8922 8924
+ 778 8
+ 778 1
+ 5 8927
= 8926 8928
all 8929
spec 34 8895 1701
spec 8930 8894 8931
spec 8925 1750 8932
refl 8917
law 8934
subst 8920 8916 8897 8933 8935
+ 8907 1
+ 51 8923
= 8937 8938
+ 7078 1
= 8940 8394
all 8941
spec 23 51 1701
spec 8942 8895 8943
spec 8939 8910 8944
subst 8915 8917 8898 8936 8945
* 51 8904
* 1750 8904
+ 8947 8948
* 51 8907
* 783 8907
+ 8950 8951
= 8952 1
+ 8904 8948
+ 8907 8951
= 8955 8937
= 8951 1
+ 1750 8894
+ 783 1
+ 1 783
= 8959 8960
spec 15 1750 1701
spec 8961 8894 8962
* 1750 8895
+ 7858 8964
* 783 51
* 783 3379
+ 8966 8967
= 8968 1
+ 1750 8964
+ 783 8967
= 8971 8959
= 8967 1
* 1 267
* 5 8974
* 5 1473
* 17 8976
= 8977 1
* 64 267
spec 7867 267 7868
* 59 267
* 69 1473
* 1 1473
= 8982 8983
= 70 8895
spec 66 5 1701
spec 8985 1 8986
refl 8981
law 8988
subst 8984 59 64 8987 8989
= 1 8982
* 163 1
* 127 59
= 8992 8993
all 8994
spec 86 5 1701
spec 8995 1 8996
spec 84 267 8997
subst 8991 8981 8975 8998 8989
subst 8978 8981 8979 8990 8999
subst 8978 8979 8894 8980 9000
* 17 8895
* 5 9002
* 127 3379
* 17 9004
= 9005 70
= 9004 1
* 8895 17
* 3379 1
* 5 269
= 9009 9010
spec 85 17 7418
spec 9011 17 9012
* 70 17
* 163 127
= 9015 1625
= 269 1625
spec 66 17 1701
spec 9017 1 9018
refl 9014
law 9020
subst 9016 70 8895 9019 9021
= 1 9015
spec 7797 1 7798
spec 8994 17 9024
subst 9023 9014 9002 9025 9021
subst 9007 9014 9008 9022 9026
subst 9007 9008 8974 9013 9027
refl 9003
law 9029
subst 9006 9002 8974 9028 9030
* 17 269
= 7885 9032
spec 8995 17 8996
spec 9033 8895 9034
subst 8973 9003 8975 9031 9035
subst 8973 8975 8894 9001 9036
refl 8970
law 9038
subst 8972 8964 8894 9037 9039
+ 1 8967
= 8968 9041
spec 53 1750 1701
refl 8965
law 9044
subst 9042 7858 1750 9043 9045
subst 8969 8970 8958 9040 9046
* 783 306
+ 8966 7885
= 9048 9049
* 3236 8
* 3236 5
+ 9052 7791
= 9051 9053
all 9054
spec 74 1750 1701
spec 9055 51 9056
spec 9050 8895 9057
subst 8957 8965 8958 9047 9058
subst 8957 8958 8910 8963 9059
refl 8954
law 9061
subst 8956 8948 8910 9060 9062
+ 1 8951
= 8952 9064
= 8950 1
* 51 8895
+ 3349 9067
* 51 3379
+ 3349 9069
= 9070 1
+ 51 9067
+ 51 9069
= 9073 306
spec 56 8895 1701
refl 9072
law 9076
subst 9074 9067 8895 9075 9077
+ 1 9069
= 9070 9079
refl 9068
law 9081
subst 9080 3349 51 3432 9082
subst 9071 9072 8904 9078 9083
* 51 306
+ 3349 55
= 9085 9086
spec 8363 51 8364
spec 9087 8895 9088
subst 9066 9068 8904 9084 9089
refl 8949
law 9091
subst 9065 8947 8904 9090 9092
subst 8953 8954 8911 9063 9093
* 8906 1
+ 55 7885
= 9095 9096
spec 7082 1750 7083
spec 9097 8904 9098
subst 8909 8949 8911 9094 9099
subst 8909 8911 8898 8946 9100
* 8903 989
* 8906 8887
= 9103 9095
= 8887 1
+ 8895 51
+ 1 3379
= 8923 9107
spec 15 8895 1701
spec 9108 51 9109
s 8895
+ 3379 51
= 1 9112
= 9112 1
+ 8895 0
s 9115
+ 3379 0
s 9117
= 9118 208
add0 8895
law 9120
refl 9116
law 9122
subst 9119 9115 8895 9121 9123
addS 8895 0
law 9125
subst 9114 9116 9111 9124 9126
refl 9106
law 9128
subst 9113 9106 9111 9127 9129
= 8887 208
refl 989
law 9132
subst 9131 70 8895 9019 9133
subst 9105 9111 9106 9130 9134
subst 9105 9106 8904 9110 9135
refl 9102
law 9137
subst 9104 989 8904 9136 9138
* 1 8887
= 8900 9140
= 8899 1
+ 1750 51
spec 8961 51 8962
s 1750
+ 783 51
= 1 9146
= 9146 1
+ 1750 0
s 9149
+ 783 0
s 9151
= 9152 208
add0 1750
law 9154
refl 9150
law 9156
subst 9153 9149 1750 9155 9157
addS 1750 0
law 9159
subst 9148 9150 9145 9158 9160
refl 9143
law 9162
subst 9147 9143 9145 9161 9163
= 8899 208
spec 9017 5 9018
refl 994
law 9167
subst 9165 69 1750 9166 9168
subst 9142 9145 9143 9164 9169
subst 9142 9143 8903 9144 9170
refl 995
law 9172
subst 9141 994 8903 9171 9173
subst 8902 9102 8905 9139 9174
subst 8902 8905 8898 9101 9175
subst 8901 995 8898 9176 9173
+ 8897 51
+ 3379 783
+ 8912 9179
+ 9180 51
= 9181 1
+ 51 8896
+ 8894 9183
+ 8912 306
+ 51 8921
= 9185 9186
* 17 7568
+ 9188 8
+ 9188 1
+ 5 9190
= 9189 9191
all 9192
spec 34 8894 1701
spec 9193 51 9194
spec 9187 8896 9195
+ 8896 51
+ 8894 9197
+ 9179 51
+ 8912 9199
= 9200 8921
= 9199 1
+ 8895 8903
+ 3379 306
= 9204 8938
spec 8930 51 8931
spec 9205 1750 9206
+ 8895 9143
+ 3379 9146
= 9209 8923
refl 9208
law 9211
subst 9210 9143 8903 9144 9212
+ 9179 1
+ 3379 8959
= 9214 9215
+ 778 5
+ 9217 1
= 9218 8926
all 9219
spec 23 8895 1701
spec 9220 1750 9221
spec 9216 51 9222
subst 9202 9208 9203 9213 9223
subst 9202 9203 9183 9207 9224
refl 9198
law 9226
subst 9201 9197 9183 9225 9227
+ 9180 1
+ 8912 9214
= 9229 9230
+ 9188 5
+ 9232 1
= 9233 9189
all 9234
spec 23 8894 1701
spec 9235 8896 9236
spec 9231 51 9237
subst 9182 9198 9184 9228 9238
subst 9182 9184 8898 9196 9239
s 8897
= 1 9181
+ 8897 0
s 9243
+ 9180 0
s 9245
= 9246 208
add0 8897
law 9248
refl 9244
law 9250
subst 9247 9243 8897 9249 9251
addS 8897 0
law 9253
subst 9182 9244 9241 9252 9254
refl 9178
law 9256
subst 9242 9178 9241 9255 9257
= 8891 208
= 8890 1
* 1 1750
+ 9261 5
+ 1 9262
* 17 9263
* 5 783
+ 9265 17
+ 5 9266
* 127 9267
= 9268 1
* 17 9262
+ 70 9270
* 127 9266
+ 163 9272
= 9273 1
+ 8895 9270
+ 3379 9272
= 9276 8923
= 9272 1
* 17 9261
+ 9279 69
* 127 9265
+ 9281 571
= 9282 1
+ 8894 69
+ 8912 571
= 9285 8921
refl 9284
law 9287
subst 9286 69 1750 9166 9288
+ 1 571
= 9282 9290
= 9281 1
* 17 1750
* 1 9293
* 5 8252
= 9295 59
= 8252 1
* 1750 17
spec 9033 17 9034
* 69 17
= 8258 1625
refl 9300
law 9302
subst 9301 69 1750 9166 9303
= 1 8258
* 127 70
= 736 9306
spec 7797 5 7798
spec 9307 17 9308
subst 9305 9300 9293 9309 9303
subst 9297 9300 9298 9304 9310
subst 9297 9298 8893 9299 9311
refl 9294
law 9313
subst 9296 9293 8893 9312 9314
* 8895 1750
spec 9011 1750 9012
* 70 1750
* 163 783
= 9319 7546
refl 9318
law 9321
subst 9320 70 8895 9019 9322
= 1 9319
spec 8994 1750 9024
subst 9324 9318 9279 9325 9322
subst 9292 9318 9316 9323 9326
subst 9292 9316 9294 9317 9327
subst 9292 9294 8894 9315 9328
refl 9280
law 9330
subst 9291 9279 8894 9329 9331
subst 9283 9284 8910 9289 9332
+ 9265 1
* 127 9334
+ 9281 269
= 9335 9336
spec 7764 9261 7765
spec 9337 5 9338
subst 9278 9280 8910 9333 9339
refl 9275
law 9341
subst 9277 9270 8910 9340 9342
+ 1 9272
= 9273 9344
refl 9271
law 9346
subst 9345 70 8895 9019 9347
subst 9274 9275 8916 9343 9348
spec 7764 1 7765
spec 6927 9262 9350
subst 9269 9271 8916 9349 9351
subst 9269 8916 8897 8933 9352
= 8890 269
= 8889 1
+ 9262 1
+ 9266 5
= 9357 1
+ 9261 13
+ 9265 8
+ 5 9334
= 9360 9361
* 17 3236
+ 9363 8
+ 9363 1
+ 5 9365
= 9364 9366
all 9367
spec 34 9261 1701
spec 9368 1 9369
spec 9362 5 9370
+ 9261 8
+ 9265 18
= 9373 9334
refl 9372
law 9375
subst 9374 8 13 7126 9376
+ 9266 1
+ 9265 25
= 9378 9379
+ 9363 5
+ 9381 1
= 9382 9364
all 9383
spec 23 9261 1701
spec 9384 5 9385
spec 9380 1 9386
subst 9358 9372 9359 9377 9387
subst 9358 9359 9263 9371 9388
= 8889 13
= 8888 1
* 5 8904
* 17 8907
= 9393 1
+ 5 9261
spec 6236 9261 6237
* 5 8895
+ 6911 9397
* 17 3379
+ 6914 9399
= 9400 1
+ 5 9397
+ 17 9399
= 9403 25
= 9399 1
* 64 17
spec 7867 17 7868
* 59 17
* 69 127
= 9409 1625
refl 9408
law 9411
subst 9410 59 64 8987 9412
= 1 9409
spec 84 17 8997
subst 9414 9408 9397 9415 9412
subst 9405 9408 9406 9413 9416
subst 9405 9406 9261 9407 9417
refl 9402
law 9419
subst 9404 9397 9261 9418 9420
+ 1 9399
= 9400 9422
refl 9398
law 9424
subst 9423 6911 5 6937 9425
subst 9401 9402 9395 9421 9426
spec 6944 8895 6945
subst 9394 9398 9395 9427 9428
subst 9394 9395 9262 9396 9429
= 8888 70
refl 990
law 9432
subst 9431 989 8904 9136 9433
subst 9391 9392 9262 9430 9434
refl 991
law 9436
subst 9390 990 9262 9435 9437
subst 9355 9356 9263 9389 9438
refl 992
law 9440
subst 9354 991 9263 9439 9441
subst 9260 9264 8897 9353 9442
refl 993
law 9444
subst 9259 992 8897 9443 9445
subst 8892 9241 9178 9258 9446
subst 8892 9178 8898 9240 9447
subst 8892 8898 995 9177 9448
gen 9449
gen 9450
gen 9451
mp 999 8886 9452
intro 9453
* 3860 5
* 4494 1
s 9456
= 9455 9457
imp 9458 89
all 9459
imp 9460 89
imp 9461 89
all 9462
imp 9463 89
= 58 468
imp 9465 89
all 9466
spec 5283 208 1701
spec 316 1 1701
mp 316 9468 9469
= 128 142
imp 9471 89
all 9472
imp 9473 89
imp 1180 201
imp 691 9475
spec 8541 17 8542
spec 9476 127 9477
+ 208 5
= 9479 17
spec 338 5 1701
+ 6 17
= 9482 1
+ 51 13
+ 183 5
= 1 9485
= 9485 1
+ 51 17
+ 9488 5
= 9489 1
+ 51 18
= 9491 306
refl 8394
law 9493
subst 9492 8 13 7126 9494
+ 9488 1
+ 51 25
= 9496 9497
spec 8942 5 8943
spec 9498 1 9499
subst 9490 8394 9484 9495 9500
= 9485 13
= 183 1
+ 5 51
spec 6236 51 6237
+ 17 51
= 1 9506
= 9506 1
+ 5 0
s 9509
+ 17 0
s 9511
= 9512 208
add0 5
law 9514
refl 9510
law 9516
subst 9513 9509 5 9515 9517
addS 5 0
law 9519
subst 9508 9510 6 9518 9520
refl 9504
law 9522
subst 9507 9504 6 9521 9523
subst 9503 9504 7078 9505 9524
refl 7
law 9526
subst 9502 6 7078 9525 9527
subst 9487 8940 9484 9501 9528
subst 9486 7 9484 9529 9527
+ 306 5
spec 8942 1 8943
spec 8941 5 9532
= 9482 42
= 6 1
spec 15 1 1701
spec 14 51 9536
= 1 9504
= 9504 1
s 3441
= 9510 208
add0 1
law 9542
refl 9540
law 9544
subst 9541 3441 1 9543 9545
addS 1 0
law 9547
subst 9539 9540 208 9546 9548
refl 3459
law 9550
subst 9538 3459 208 9549 9551
subst 9535 3459 306 9537 9552
refl 9479
law 9554
subst 9534 208 306 9553 9555
subst 9483 9531 9484 9533 9556
subst 9483 9484 7 9530 9557
subst 9483 7 17 1701 9558
mp 9480 9481 9559
intro 9560
mp 340 9478 9561
mp 9474 9562 1701
mp 570 9470 9563
* 5437 5
s 8809
= 9565 9566
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
* 3860 1
* 3859 3859
* 3859 9575
s 9576
= 9574 9577
imp 9578 89
all 9579
= 306 3859
imp 9581 89
all 9582
imp 9583 89
spec 951 967 1701
= 306 609
imp 9586 89
all 9587
imp 9588 89
imp 310 9589
imp 6432 9590
spec 882 183 1701
spec 9591 468 9592
mp 6428 9593 6463
mp 5330 9594 1701
mp 9584 9585 9595
* 604 1234
s 9597
* 9598 5
s 8794
= 9599 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
* 602 17
* 602 5436
* 9608 9609
+ 9610 5
* 5437 9611
= 9612 9566
imp 9613 89
all 9614
imp 9615 89
* 318 5
* 318 3859
* 9617 9618
+ 9619 1
spec 9605 9620 1701
* 3860 9620
* 4494 9619
s 9623
= 9622 9624
spec 9614 9619 1701
= 9612 1
* 3860 9619
+ 9628 9574
* 5437 9610
+ 9630 9565
= 9631 1
+ 9628 9577
* 5436 5436
* 5436 9634
s 9635
+ 9630 9636
= 9637 1
* 1083 9619
s 9639
+ 9628 9640
* 4432 9610
s 9642
+ 9630 9643
= 9644 1
+ 3860 1083
* 9646 9619
s 9647
+ 5437 4432
* 9649 9610
s 9650
* 1 9610
s 9652
= 9651 9653
= 1 4523
= 4523 1
+ 318 183
* 9657 759
s 9658
+ 602 318
* 9660 1089
s 9661
= 9662 1
+ 3859 1083
s 9664
= 1 9649
+ 5437 1
+ 5436 1
s 9668
= 9667 9669
spec 11 3859 1701
spec 9670 1083 9671
refl 9646
law 9673
subst 9666 9646 9665 9672 9674
= 9662 208
* 9660 1
+ 612 323
= 9677 9678
+ 604 5
* 9680 1
+ 6039 59
= 9681 9682
all 9683
spec 80 318 1701
spec 9684 183 9685
spec 9679 759 9686
refl 9659
law 9688
subst 9676 9658 9664 9687 9689
subst 9663 9665 9646 9675 9690
s 2421
= 4523 9692
+ 318 17
s 9694
= 1 9660
addS 318 17
law 9697
refl 9657
law 9699
subst 9696 9657 9695 9698 9700
= 604 208
+ 602 127
= 1 9703
refl 9694
law 9705
subst 9704 9694 142 1701 9706
refl 602
law 9708
subst 9702 142 9694 9707 9709
subst 7089 9695 9657 9701 9710
refl 4494
law 9712
subst 9693 602 9657 9711 9713
subst 9656 9659 9646 9691 9714
subst 9655 4494 9646 9715 9713
refl 9648
law 9717
subst 9654 9646 4494 9716 9718
+ 9628 9639
s 9720
+ 9630 9642
s 9722
= 9723 208
= 1 9650
* 9649 1
* 5437 1
* 4432 1
+ 9727 9728
= 9726 9729
+ 9598 5
* 9731 1
* 9598 1
+ 9733 59
= 9732 9734
all 9735
spec 80 3860 1701
spec 9736 1083 9737
spec 9730 9619 9738
refl 9647
law 9740
subst 9725 9647 9720 9739 9741
refl 9721
law 9743
subst 9724 9720 9647 9742 9744
addS 9628 9639
law 9746
subst 9645 9721 9648 9745 9747
subst 9645 9648 9624 9719 9748
+ 9630 208
= 9637 9750
= 1 9642
= 9642 1
* 183 9617
* 759 9618
* 9754 9755
* 1089 9609
* 1 9757
= 9758 9635
* 318 9608
= 1 9760
= 9760 1
* 183 5
* 318 9763
* 318 17
* 602 9765
= 9766 612
refl 9764
law 9768
subst 9767 9763 759 1701 9769
+ 9265 3379
+ 1750 9771
+ 5 9772
= 1 9766
= 9766 1
+ 5 1750
* 7706 9776
* 7060 7549
= 9778 1
+ 9776 9771
+ 7549 1
+ 17 8959
= 9781 9782
spec 6817 1750 6818
spec 9783 9771 9784
* 51 9776
* 127 9776
+ 9786 9787
* 51 7549
* 142 7549
+ 9789 9790
= 9791 1
+ 9776 9787
+ 7549 9790
= 9794 9781
= 9790 1
+ 3379 9265
+ 1 778
= 8927 9798
spec 15 3379 1701
spec 9799 9265 9800
* 127 1750
+ 163 9802
* 142 783
+ 161 9804
= 9805 1
+ 3379 9802
+ 778 9804
= 9808 8927
= 9804 1
* 5 571
* 17 629
= 9812 70
refl 9811
law 9814
subst 9813 571 783 7959 9815
* 3379 17
* 778 1
* 17 504
= 9818 9819
spec 8995 127 8996
spec 9820 17 9821
* 163 17
* 161 127
= 9824 1625
refl 9823
law 9826
subst 9825 163 3379 8293 9827
= 1 9824
* 161 1
* 142 70
= 9830 9831
spec 8268 5 8269
spec 9832 17 9833
subst 9829 9823 9802 9834 9827
subst 9810 9823 9817 9828 9835
subst 9810 9817 9811 9822 9836
subst 9810 9811 9265 9816 9837
refl 9807
law 9839
subst 9809 9802 9265 9838 9840
+ 1 9804
= 9805 9842
refl 9803
law 9844
subst 9843 163 3379 8293 9845
subst 9806 9807 9797 9841 9846
* 142 25
+ 161 504
= 9848 9849
* 468 8
+ 469 471
= 9851 9852
all 9853
spec 74 127 1701
spec 9854 5 9855
spec 9850 1750 9856
subst 9796 9803 9797 9847 9857
subst 9796 9797 9771 9801 9858
refl 9793
law 9860
subst 9795 9787 9771 9859 9861
+ 1 9790
= 9791 9863
= 9789 1
* 51 1750
+ 1302 9866
+ 2707 8338
= 9868 1
+ 5 9866
+ 17 8338
= 9871 25
spec 56 1750 1701
refl 9870
law 9874
subst 9872 9866 1750 9873 9875
+ 1 8338
= 9868 9877
refl 9867
law 9879
subst 9878 1302 5 8352 9880
subst 9869 9870 9776 9876 9881
spec 8359 1750 8365
subst 9865 9867 9776 9882 9883
refl 9788
law 9885
subst 9864 9786 9776 9884 9886
subst 9792 9793 9780 9862 9887
spec 8460 9776 8461
subst 9779 9788 9780 9888 9889
subst 9779 9780 9773 9785 9890
* 7706 9763
* 7060 9765
= 9893 8458
= 9765 1
* 9488 5
* 7706 17
= 9897 1
+ 1302 69
+ 2707 571
= 9900 1
+ 5 69
+ 17 571
= 9903 25
refl 9902
law 9905
subst 9904 69 1750 9166 9906
= 9900 9290
refl 9899
law 9909
subst 9908 1302 5 8352 9910
subst 9901 9902 9776 9907 9911
= 8439 8442
spec 7082 17 7083
spec 9913 5 9914
subst 9898 9899 9776 9912 9915
= 9765 8895
= 318 1
spec 4980 51 4981
= 1 7913
= 7913 1
= 7918 208
add0 17
law 9923
refl 9512
law 9925
subst 9922 9511 17 9924 9926
addS 17 0
law 9928
subst 9921 9512 183 9927 9929
refl 9506
law 9931
subst 9920 9506 183 9930 9932
subst 9918 9506 9488 9919 9933
refl 9763
law 9935
subst 9917 183 9488 9934 9936
subst 9895 9896 9776 9916 9937
refl 9892
law 9939
subst 9894 9763 9776 9938 9940
* 1 9765
= 9766 9942
subst 9943 318 7706 7931 9769
subst 9775 9892 9777 9941 9944
subst 9775 9777 9773 9891 9945
subst 9774 9764 9773 9946 9769
+ 5 3379
* 9488 9948
+ 17 778
* 7706 9950
= 9951 1
+ 1750 9265
+ 9948 9953
+ 783 9363
+ 9950 9955
= 9956 1
+ 3379 9953
+ 5 9958
+ 778 9955
+ 17 9960
= 9961 25
= 9960 1
+ 1750 9797
+ 778 9363
+ 783 9965
= 9966 8959
refl 9964
law 9968
subst 9967 9797 9771 9801 9969
+ 778 8959
+ 783 8927
= 9971 9972
+ 1360 8
+ 1360 1
+ 5 9975
= 9974 9976
all 9977
spec 34 3379 1701
spec 9978 1750 9979
spec 9973 9265 9980
subst 9963 9964 9772 9970 9981
refl 9959
law 9983
subst 9962 9958 9772 9982 9984
+ 9950 1
+ 17 8927
= 9986 9987
spec 6817 3379 6818
spec 9988 9953 9989
subst 9957 9959 9773 9985 9990
* 51 9948
* 17 9948
+ 9992 9993
* 51 9950
* 127 9950
+ 9995 9996
= 9997 1
+ 9948 9993
+ 9950 9996
= 10000 9986
= 9996 1
+ 69 9399
* 127 778
+ 571 10004
= 10005 1
+ 1750 9399
+ 783 10004
= 10008 8959
= 10004 1
* 1750 127
spec 9033 127 9034
* 571 142
= 10013 2108
refl 9409
law 10015
subst 10014 69 1750 9166 10016
= 1 10013
spec 9307 127 9308
subst 10018 9409 9399 10019 10016
subst 10010 9409 10011 10017 10020
subst 10010 10011 9265 10012 10021
refl 10007
law 10023
subst 10009 9399 9265 10022 10024
+ 1 10004
= 10005 10026
refl 10003
law 10028
subst 10027 69 1750 9166 10029
subst 10006 10007 9953 10025 10030
* 127 25
+ 571 269
= 10032 10033
spec 7764 5 7765
spec 10034 3379 10035
subst 10002 10003 9953 10031 10036
refl 9999
law 10038
subst 10001 9993 9953 10037 10039
+ 1 9996
= 9997 10041
= 9995 1
+ 1302 9069
* 51 778
+ 2707 10045
= 10046 1
+ 5 9069
+ 17 10045
= 10049 25
spec 56 3379 1701
refl 10048
law 10052
subst 10050 9069 3379 10051 10053
+ 1 10045
= 10046 10055
refl 10044
law 10057
subst 10056 1302 5 8352 10058
subst 10047 10048 9948 10054 10059
spec 8359 3379 8365
subst 10043 10044 9948 10060 10061
refl 9994
law 10063
subst 10042 9992 9948 10062 10064
subst 9998 9999 9954 10040 10065
spec 9913 9948 9914
subst 9952 9994 9954 10066 10067
subst 9952 9954 9773 9991 10068
* 9488 9617
* 7706 9608
= 10071 8439
= 9608 1
* 7706 5
* 7060 17
= 10075 1
+ 1302 163
+ 2707 161
= 10078 1
+ 5 163
+ 17 161
= 10081 25
refl 10080
law 10083
subst 10082 163 3379 8293 10084
+ 1 161
= 10078 10086
refl 10077
law 10088
subst 10087 1302 5 8352 10089
subst 10079 10080 9948 10085 10090
spec 8460 5 8461
subst 10076 10077 9948 10091 10092
= 9608 8895
refl 9617
law 10095
subst 10094 318 7706 7931 10096
subst 10073 10074 9948 10093 10097
refl 10070
law 10099
subst 10072 9617 9948 10098 10100
* 1 9608
= 9760 10102
refl 9754
law 10104
subst 10103 183 9488 9934 10105
subst 9762 10070 9949 10101 10106
subst 9762 9949 9773 10069 10107
subst 9762 9773 9764 9947 10108
subst 9762 9764 3859 9770 10109
subst 9761 9754 3859 10110 10105
* 5436 1
= 10112 9635
= 1 9757
= 9757 1
* 759 318
* 10116 3859
* 1089 602
* 10118 5436
* 1 5436
= 10119 10120
* 1089 1
= 10122 2421
spec 66 759 1701
spec 10123 318 10124
refl 10117
law 10126
subst 10121 10116 3859 10125 10127
= 1 10119
* 10118 1
* 1089 612
= 10130 10131
* 1234 5
* 10133 1
* 1234 59
= 10134 10135
all 10136
spec 86 759 1701
spec 10137 318 10138
spec 10132 3859 10139
subst 10129 10117 9755 10140 10127
subst 10115 10117 9575 10128 10141
refl 9755
law 10143
subst 10114 9755 9575 10142 10144
refl 9576
law 10146
subst 10113 9575 9755 10145 10147
subst 9759 3859 9754 10111 10148
* 9608 1
* 4432 10150
* 9760 10122
= 10151 10152
* 4478 59
* 1234 1
* 609 10155
= 10154 10156
all 10157
* 2621 59
* 1598 70
= 10159 10160
all 10161
all 10162
spec 958 183 1701
spec 10163 759 10164
spec 10158 9617 10165
spec 10153 9618 10166
subst 9753 9756 9576 10149 10167
refl 9639
law 10169
subst 9752 9639 9576 10168 10170
refl 9633
law 10172
subst 9751 9576 9639 10171 10173
subst 9638 9641 9624 9749 10174
+ 9630 1
= 9631 10176
refl 9629
law 10178
subst 10177 9574 9577 1701 10179
subst 9632 9633 9624 10175 10180
+ 9610 1
* 5437 10182
+ 9630 9727
= 10183 10184
* 9598 8
+ 9599 9733
= 10186 10187
all 10188
spec 74 3860 1701
spec 10189 9619 10190
spec 10185 1 10191
subst 9627 9629 9624 10181 10192
mp 9625 9626 10193
intro 10194
mp 9616 9621 10195
intro 10196
mp 9607 1701 10197
intro 10198
gen 10199
mp 9580 9596 10200
intro 10201
dne 10202
mp 9573 1701 10203
intro 10204
gen 10205
mp 9467 9564 10206
intro 10207
dne 10208
mp 9464 1701 10209
intro 10210
gen 10211
mp 386 1701 10212
intro 10213
dne 10214
intro 10215
intro 10216
intro 10217
intro 10218
gen 10219
gen 10220
gen 10221
gen 10222
mp 988 9454 10223
intro 10224
* 629 69
= 10226 1
* 127 83
* 127 69
* 142 10229
= 10230 1
* 127 7866
* 161 163
= 1 10233
spec 9832 70 9833
refl 954
law 10236
subst 10234 954 10232 10235 10237
= 10230 504
= 10229 1
* 17 163
= 1 10241
= 10241 1
= 10241 70
refl 7866
law 10245
subst 10244 70 8895 9019 10246
subst 10243 9397 9261 9418 10247
subst 10242 7866 9261 10248 10246
* 17 64
= 9802 1
* 1 69
= 9811 59
refl 10252
law 10254
subst 10253 69 1750 9166 10255
* 8895 5
spec 9011 5 9012
* 70 5
= 9823 8895
refl 10259
law 10261
subst 10260 70 8895 9019 10262
= 1 9823
spec 8994 5 9024
subst 10264 10259 10250 10265 10262
subst 10251 10259 10257 10263 10266
subst 10251 10257 10252 10258 10267
subst 10251 10252 9261 10256 10268
= 10229 269
refl 83
law 10271
subst 10270 59 64 8987 10272
subst 10240 10250 9261 10269 10273
subst 10240 9261 7866 10249 10274
refl 10228
law 10276
subst 10239 83 7866 10275 10277
subst 10231 10232 954 10238 10278
spec 8267 59 8270
subst 10227 10228 954 10279 10280
gen 10281
gen 10282
gen 10283
gen 10284
mp 959 10225 10285
intro 10286
spec 311 1 1701
mp 310 10288 1701
* 183 1
* 17 267
s 10291
= 10290 10292
imp 10293 89
all 10294
imp 10295 89
s 59
* 6 10297
= 10298 946
spec 10294 10297 1701
s 64
* 208 10301
* 1 1702
s 10303
= 10302 10304
subst 275 5 208 1701 4124
* 6 5
s 10307
* 4107 10308
= 10309 1
+ 1702 10303
+ 1702 10311
+ 1702 10312
+ 1 10313
+ 1 10314
+ 1 10315
+ 51 10316
+ 51 10317
* 208 208
* 208 10319
s 10320
* 6 6
* 6 10322
s 10323
= 1 10324
= 10324 1
+ 10317 51
+ 944 945
+ 944 10328
+ 944 10329
+ 5 10330
+ 5 10331
+ 5 10332
+ 51 10333
+ 10334 51
= 10335 1
+ 10316 51
+ 51 10337
+ 10333 51
+ 51 10339
= 10340 306
= 10339 1
+ 51 10315
+ 1 10343
spec 8395 10315 8397
+ 10315 51
+ 1 10346
+ 10332 51
+ 5 10348
= 10349 8
= 10348 1
+ 51 10314
+ 1 10352
spec 8395 10314 8397
+ 10314 51
+ 1 10355
+ 10331 51
+ 5 10357
= 10358 8
= 10357 1
+ 51 10313
+ 1 10361
spec 8395 10313 8397
+ 10313 51
+ 1 10364
+ 10330 51
+ 5 10366
= 10367 8
= 10366 1
+ 51 10312
+ 1702 10370
+ 944 306
+ 944 1
+ 51 10373
= 10372 10374
+ 267 8
+ 267 1
+ 5 10377
= 10376 10378
all 10379
spec 34 1702 1701
spec 10380 51 10381
spec 10375 10312 10382
+ 10312 51
+ 1702 10384
+ 10329 51
+ 944 10386
= 10387 10373
= 10386 1
+ 51 10311
+ 1702 10390
spec 10375 10311 10382
+ 10311 51
+ 1702 10393
+ 10328 51
+ 944 10395
= 10396 10373
= 10395 1
+ 51 10303
+ 1702 10399
spec 10375 10303 10382
+ 10303 51
+ 1702 10402
+ 945 51
+ 944 10404
= 10405 10373
+ 945 1
+ 1 945
= 10407 10408
spec 15 10303 1701
spec 10409 51 10410
refl 10403
law 10412
subst 10406 10402 10399 10411 10413
+ 10328 1
+ 944 10407
= 10415 10416
+ 267 5
+ 10418 1
= 10419 10376
all 10420
spec 23 1702 1701
spec 10421 10303 10422
spec 10417 51 10423
subst 10398 10403 10400 10414 10424
subst 10398 10400 10390 10401 10425
refl 10394
law 10427
subst 10397 10393 10390 10426 10428
+ 10329 1
+ 944 10415
= 10430 10431
spec 10421 10311 10422
spec 10432 51 10433
subst 10389 10394 10391 10429 10434
subst 10389 10391 10370 10392 10435
refl 10385
law 10437
subst 10388 10384 10370 10436 10438
+ 10330 1
+ 944 10430
= 10440 10441
spec 10421 10312 10422
spec 10442 51 10443
subst 10369 10385 10371 10439 10444
subst 10369 10371 10361 10383 10445
refl 10365
law 10447
subst 10368 10364 10361 10446 10448
+ 10331 1
+ 5 10440
= 10450 10451
spec 22 10313 6860
spec 10452 51 10453
subst 10360 10365 10362 10449 10454
subst 10360 10362 10352 10363 10455
refl 10356
law 10457
subst 10359 10355 10352 10456 10458
+ 10332 1
+ 5 10450
= 10460 10461
spec 22 10314 6860
spec 10462 51 10463
subst 10351 10356 10353 10459 10464
subst 10351 10353 10343 10354 10465
refl 10347
law 10467
subst 10350 10346 10343 10466 10468
+ 10333 1
+ 5 10460
= 10470 10471
spec 22 10315 6860
spec 10472 51 10473
subst 10342 10347 10344 10469 10474
subst 10342 10344 10317 10345 10475
refl 10338
law 10477
subst 10341 10337 10317 10476 10478
+ 10334 1
+ 51 10470
= 10480 10481
spec 8942 10316 8943
spec 10482 51 10483
subst 10336 10338 10318 10479 10484
s 10317
= 1 10335
+ 10317 0
s 10488
+ 10334 0
s 10490
= 10491 208
add0 10317
law 10493
refl 10489
law 10495
subst 10492 10488 10317 10494 10496
addS 10317 0
law 10498
subst 10336 10489 10486 10497 10499
refl 10327
law 10501
subst 10487 10327 10486 10500 10502
= 10324 208
= 10323 1
+ 1 1702
+ 1 10506
+ 51 10507
* 306 10508
+ 5 944
+ 5 10510
+ 51 10511
* 7078 10512
= 10513 1
+ 1 10312
+ 10508 10515
+ 5 10329
+ 10512 10517
= 10518 1
+ 10507 10515
+ 51 10520
+ 10511 10517
+ 51 10522
= 10523 306
= 10522 1
+ 10506 10515
+ 1 10526
+ 10510 10517
+ 5 10528
= 10529 8
= 10528 1
+ 1702 10515
+ 1 10532
+ 944 10517
+ 5 10534
= 10535 8
+ 944 8
+ 5 10373
= 10537 10538
spec 10380 1 10381
spec 10539 10312 10540
refl 10533
law 10542
subst 10536 10532 10314 10541 10543
+ 10510 1
= 10545 10538
spec 22 1702 6860
spec 10546 10515 10547
subst 10531 10533 10315 10544 10548
refl 10527
law 10550
subst 10530 10526 10315 10549 10551
+ 10511 1
+ 5 10545
= 10553 10554
spec 22 10506 6860
spec 10555 10515 10556
subst 10525 10527 10316 10552 10557
refl 10521
law 10559
subst 10524 10520 10316 10558 10560
+ 10512 1
+ 51 10553
= 10562 10563
spec 8942 10507 8943
spec 10564 10515 10565
subst 10519 10521 10317 10561 10566
* 51 10508
* 1 10508
+ 10568 10569
* 51 10512
* 5 10512
+ 10571 10572
= 10573 1
+ 10508 10569
+ 10512 10572
= 10576 10562
= 10572 1
* 1 10507
+ 52 10579
* 5 10511
+ 6911 10581
= 10582 1
+ 1 10579
+ 5 10581
= 10585 8
= 10581 1
* 1 10506
+ 1702 10588
* 5 10510
+ 944 10590
= 10591 10373
* 5 8
+ 944 59
= 10593 10594
spec 73 1 6965
spec 10595 1702 10596
refl 10589
law 10598
subst 10592 10588 10311 10597 10599
spec 10595 10506 10596
subst 10587 10589 10312 10600 10601
refl 10584
law 10603
subst 10586 10579 10312 10602 10604
+ 1 10581
= 10582 10606
refl 10580
law 10608
subst 10607 52 1 6973 10609
subst 10583 10584 10515 10605 10610
spec 6980 10507 6981
subst 10578 10580 10515 10611 10612
refl 10575
law 10614
subst 10577 10569 10515 10613 10615
+ 1 10572
= 10573 10617
= 10571 1
* 51 10507
+ 3349 10620
* 51 10511
+ 3349 10622
= 10623 1
+ 51 10620
+ 51 10622
= 10626 306
= 10622 1
* 51 10506
+ 55 10629
* 51 10510
+ 1302 10631
= 10632 1
+ 1 10629
+ 5 10631
= 10635 8
= 10631 1
* 51 1702
+ 55 10638
* 51 944
+ 1302 10640
= 10641 1
+ 1 10638
+ 5 10640
= 10644 8
spec 56 1702 1701
refl 10643
law 10647
subst 10645 10638 1702 10646 10648
+ 1 10640
= 10641 10650
refl 10639
law 10652
subst 10651 55 1 3272 10653
subst 10642 10643 10506 10649 10654
spec 8363 1 8364
spec 8362 1702 10656
subst 10637 10639 10506 10655 10657
refl 10634
law 10659
subst 10636 10629 10506 10658 10660
+ 1 10631
= 10632 10662
refl 10630
law 10664
subst 10663 55 1 3272 10665
subst 10633 10634 10507 10661 10666
spec 8362 10506 10656
subst 10628 10630 10507 10667 10668
refl 10625
law 10670
subst 10627 10620 10507 10669 10671
+ 1 10622
= 10623 10673
refl 10621
law 10675
subst 10674 3349 51 3432 10676
subst 10624 10625 10508 10672 10677
spec 9087 10507 9088
subst 10619 10621 10508 10678 10679
refl 10570
law 10681
subst 10618 10568 10508 10680 10682
subst 10574 10575 10516 10616 10683
spec 7082 1 7083
spec 7081 10508 10685
subst 10514 10570 10516 10684 10686
subst 10514 10516 10317 10567 10687
* 306 10319
* 7078 10322
= 10690 7079
= 10322 1
* 306 306
* 7078 7078
= 10694 1
+ 306 10506
spec 8941 10506 9532
* 1 306
+ 9085 10698
* 51 7078
* 5 7078
+ 10700 10701
= 10702 1
+ 306 10698
+ 7078 10701
= 10705 8940
= 10701 1
+ 52 1702
+ 6911 944
+ 1 944
= 10709 10710
refl 10708
law 10712
subst 10711 52 1 6973 10713
spec 6980 1 6981
subst 10707 10708 10506 10714 10715
refl 10704
law 10717
subst 10706 10698 10506 10716 10718
+ 1 10701
= 10702 10720
= 10700 1
+ 3349 1302
= 10723 1
+ 51 55
+ 51 1302
= 10726 306
refl 10725
law 10728
subst 10727 55 1 3272 10729
+ 1 1302
= 10723 10731
refl 9086
law 10733
subst 10732 3349 51 3432 10734
subst 10724 10725 306 10730 10735
spec 9087 1 9088
subst 10722 9086 306 10736 10737
refl 10699
law 10739
subst 10721 9085 306 10738 10740
subst 10703 10704 10696 10719 10741
spec 7081 306 10685
subst 10695 10699 10696 10742 10743
subst 10695 10696 10508 10697 10744
* 306 208
* 7078 6
= 10747 7079
refl 10746
law 10749
subst 10748 208 306 9553 10750
* 1 6
= 10322 10752
refl 10319
law 10754
subst 10753 208 306 9553 10755
subst 10692 10746 10693 10751 10756
subst 10692 10693 10508 10745 10757
refl 10689
law 10759
subst 10691 10319 10508 10758 10760
* 1 10322
= 10323 10762
refl 10320
law 10764
subst 10763 208 306 9553 10765
subst 10505 10689 10509 10761 10766
subst 10505 10509 10317 10688 10767
refl 10321
law 10769
subst 10504 10320 10317 10768 10770
subst 10326 10486 10327 10503 10771
subst 10326 10327 10318 10485 10772
subst 10325 10321 10318 10773 10770
+ 51 306
+ 51 10506
* 10775 10776
+ 51 7078
+ 51 10510
* 10778 10779
= 10780 1
+ 1 10515
+ 51 10782
+ 10776 10783
+ 5 10517
+ 51 10785
+ 10779 10786
= 10787 1
+ 10506 10783
+ 51 10789
+ 10510 10786
+ 51 10791
= 10792 306
= 10791 1
+ 1702 10783
+ 1 10795
+ 944 10786
+ 5 10797
= 10798 8
= 10797 1
+ 1702 10782
+ 51 10801
+ 944 10785
+ 51 10803
= 10804 306
= 10803 1
spec 10539 10515 10540
subst 10806 10533 10315 10544 10807
refl 10802
law 10809
subst 10805 10801 10315 10808 10810
spec 10375 10782 10382
subst 10800 10802 10343 10811 10812
refl 10796
law 10814
subst 10799 10795 10343 10813 10815
spec 10546 10783 10547
subst 10794 10796 10344 10816 10817
subst 10794 10344 10317 10345 10818
refl 10790
law 10820
subst 10793 10789 10317 10819 10821
+ 10779 1
+ 51 10545
= 10823 10824
spec 8942 10506 8943
spec 10825 10783 10826
subst 10788 10790 10318 10822 10827
* 51 10776
* 306 10776
+ 10829 10830
* 51 10779
* 7078 10779
+ 10832 10833
= 10834 1
+ 10776 10830
+ 10779 10833
= 10837 10823
= 10833 1
+ 1 10311
+ 10776 10840
+ 5 10328
+ 10779 10842
= 10843 1
+ 10506 10840
+ 51 10845
+ 10510 10842
+ 51 10847
= 10848 306
= 10847 1
+ 1702 10840
+ 1 10851
+ 944 10842
+ 5 10853
= 10854 8
spec 10539 10311 10540
refl 10852
law 10857
subst 10855 10851 10515 10856 10858
spec 10546 10840 10547
subst 10850 10852 10782 10859 10860
refl 10846
law 10862
subst 10849 10845 10782 10861 10863
spec 10825 10840 10826
subst 10844 10846 10783 10864 10865
* 1 10776
+ 10829 10867
* 5 10779
+ 10832 10869
= 10870 1
+ 10776 10867
+ 10779 10869
= 10873 10823
= 10869 1
+ 52 10588
+ 6911 10590
= 10877 1
+ 1 10588
+ 5 10590
= 10880 8
refl 10879
law 10882
subst 10881 10588 10311 10597 10883
+ 1 10590
= 10877 10885
refl 10876
law 10887
subst 10886 52 1 6973 10888
subst 10878 10879 10840 10884 10889
spec 6980 10506 6981
subst 10875 10876 10840 10890 10891
refl 10872
law 10893
subst 10874 10867 10840 10892 10894
+ 1 10869
= 10870 10896
= 10832 1
+ 3349 10629
+ 3349 10631
= 10900 1
+ 51 10629
+ 51 10631
= 10903 306
refl 10902
law 10905
subst 10904 10629 10506 10658 10906
= 10900 10662
refl 10899
law 10909
subst 10908 3349 51 3432 10910
subst 10901 10902 10776 10907 10911
spec 9087 10506 9088
subst 10898 10899 10776 10912 10913
refl 10868
law 10915
subst 10897 10829 10776 10914 10916
subst 10871 10872 10841 10895 10917
spec 7081 10776 10685
subst 10839 10868 10841 10918 10919
subst 10839 10841 10783 10866 10920
refl 10836
law 10922
subst 10838 10830 10783 10921 10923
+ 1 10833
= 10834 10925
refl 10831
law 10927
subst 10926 10829 10776 10914 10928
subst 10835 10836 10784 10924 10929
* 10778 1
+ 55 7079
= 10931 10932
spec 7082 306 7083
spec 10933 10776 10934
subst 10781 10831 10784 10930 10935
subst 10781 10784 10318 10828 10936
* 208 1
s 10938
* 10775 10939
* 10778 10308
= 10941 10931
= 10308 1
+ 10506 51
+ 10510 51
= 10945 1
+ 51 1702
+ 1 10947
spec 8395 1702 8397
+ 1702 51
+ 1 10950
+ 944 51
+ 5 10952
= 10953 8
= 10373 10710
spec 15 1702 1701
spec 10955 51 10956
refl 10951
law 10958
subst 10954 10950 10947 10957 10959
spec 10546 51 10547
subst 10946 10951 10948 10960 10961
subst 10946 10948 10776 10949 10962
s 10506
= 1 10945
+ 10506 0
s 10966
+ 10510 0
s 10968
= 10969 208
add0 10506
law 10971
refl 10967
law 10973
subst 10970 10966 10506 10972 10974
addS 10506 0
law 10976
subst 10946 10967 10964 10975 10977
refl 10944
law 10979
subst 10965 10944 10964 10978 10980
= 10308 208
= 10307 1
* 306 1
* 7078 5
= 10985 1
+ 55 1702
+ 1302 944
= 10988 10710
refl 10987
law 10990
subst 10989 55 1 3272 10991
spec 7081 1 10685
subst 10986 10987 10506 10992 10993
= 10307 64
refl 10938
law 10996
subst 10995 208 306 9553 10997
subst 10983 10984 10506 10994 10998
refl 10939
law 11000
subst 10982 10938 10506 10999 11001
subst 10943 10964 10944 10981 11002
subst 10943 10944 10776 10963 11003
refl 10940
law 11005
subst 10942 10939 10776 11004 11006
* 1 10308
= 10309 11008
s 208
= 4107 1
+ 306 51
+ 7078 51
= 11013 1
+ 51 3459
+ 51 9504
= 11016 306
refl 11015
law 11018
subst 11017 3459 306 9537 11019
spec 8941 51 9532
subst 11014 11015 10775 11020 11021
s 306
= 1 11013
+ 306 0
s 11025
+ 7078 0
s 11027
= 11028 208
add0 306
law 11030
refl 11026
law 11032
subst 11029 11025 306 11031 11033
addS 306 0
law 11035
subst 11014 11026 11023 11034 11036
refl 11012
law 11038
subst 11024 11012 11023 11037 11039
= 4107 208
refl 11010
law 11042
subst 11041 208 306 9553 11043
subst 11011 11023 11012 11040 11044
subst 11011 11012 10775 11022 11045
* 11010 10939
refl 11047
law 11048
subst 11009 11010 10775 11046 11049
subst 10310 10940 10777 11007 11050
subst 10310 10777 10318 10937 11051
subst 10310 10318 10321 10774 11052
subst 10305 208 5 10306 11053
mp 10299 10300 11054
intro 11055
mp 10296 1701 11056
intro 11057
gen 11058
mp 211 10289 11059
intro 11060
dne 11061
intro 11062
gen 11063
mp 952 10287 11064
intro 11065
imp 923 89
all 11067
= 5830 17
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 1161 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
* 208 5
spec 335 11079 1701
spec 11078 17 11080
imp 1169 89
all 11082
imp 11083 89
spec 11082 1 1701
imp 5837 1169
* 968 1
+ 11087 5
= 11088 759
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 3575 11093
imp 11094 89
imp 11095 3584
all 11096
= 916 1089
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 914 11102
imp 11103 89
= 1089 925
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
imp 914 11109
imp 11110 89
imp 11104 11111
all 11112
all 11113
spec 936 127 1701
spec 11114 17 11115
spec 11097 5 11116
spec 11086 1 11117
mp 923 11118 1701
mp 932 11085 11119
intro 11120
mp 11084 1701 11121
intro 11122
gen 11123
mp 11068 11081 11124
intro 11125
dne 11126
gen 11127
gen 11128
gen 11129
mp 943 11066 11130
intro 11131
mp 922 1701 5976
intro 11133
dne 11134
mp 914 1701 11135
mp 920 1701 1701
intro 11137
intro 11138
mp 922 1701 11139
intro 11140
dne 11141
spec 1043 1 1701
= 468 1
= 1 5989
subst 11145 916 142 1701 6000
subst 11144 916 925 6001 11146
mp 926 11143 11147
intro 11148
mp 1045 1701 11149
intro 11150
gen 11151
mp 919 11142 11152
intro 11153
dne 11154
mp 929 11136 11155
intro 11156
intro 11157
gen 11158
gen 11159
gen 11160
gen 11161
mp 937 11132 11162
intro 11163
= 8 318
imp 11165 89
all 11166
imp 11167 89
imp 11168 295
imp 310 11169
all 11170
imp 11171 898
imp 11172 89
imp 11173 89
imp 310 11174
imp 11175 89
imp 11176 89
all 11177
imp 11178 89
imp 906 11179
all 11180
imp 289 295
imp 310 11182
all 11183
imp 11184 215
imp 11185 89
imp 11186 89
imp 310 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
ind 906
= 59 183
imp 11194 89
all 11195
imp 11196 89
imp 289 11197
imp 310 11198
all 11199
imp 117 89
imp 11200 11201
imp 11202 89
imp 11203 89
imp 316 11204
imp 11205 89
spec 11190 208 1701
mp 316 1701 9469
= 306 0
imp 11209 89
all 11210
imp 11211 89
spec 196 0 1701
imp 123 310
imp 383 11214
all 11215
spec 140 51 1701
spec 11216 1 11217
spec 11215 0 11218
mp 310 11219 1701
mp 289 11220 1701
mp 11212 11213 11221
intro 11222
dne 11223
intro 11224
intro 11225
gen 11226
mp 11200 1701 11227
mp 117 11228 5812
intro 11229
mp 11203 11208 11230
intro 11231
mp 11206 11207 11232
intro 11233
mp 11192 11193 11234
= 8 602
imp 11236 89
all 11237
imp 11238 89
imp 11239 295
imp 310 11240
all 11241
imp 1180 89
imp 11242 11243
imp 11244 89
imp 11245 89
imp 310 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
* 5 183
= 306 11252
imp 11253 89
all 11254
imp 11255 89
* 17 318
= 59 11257
imp 11258 89
all 11259
imp 11260 89
imp 11168 11261
imp 310 11262
all 11263
= 128 11252
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11264 11269
imp 11270 89
imp 11271 89
imp 11256 11272
imp 11273 89
spec 11249 10752 1701
= 306 183
imp 11276 89
all 11277
imp 11278 89
spec 882 1 1701
spec 881 6 11280
mp 310 11281 1701
spec 316 5 1701
mp 11279 11282 11283
mp 11256 1701 11284
= 1 183
imp 11286 89
= 70 127
imp 11288 89
all 11289
imp 11290 89
= 70 163
imp 11292 89
all 11293
imp 11294 89
imp 11291 11295
spec 828 1 1701
spec 827 5 11297
spec 11296 183 11298
imp 963 411
imp 310 11300
spec 11301 1 1701
mp 310 11302 1701
spec 405 17 8775
spec 224 183 8773
mp 11168 11305 1701
mp 11287 11306 1701
mp 322 11304 11307
mp 894 11303 11308
mp 295 11299 11309
mp 11261 1701 11310
intro 11311
= 64 11252
spec 11259 5 1701
= 8895 11257
subst 1710 1 183 1701 1900
* 1 318
= 323 11317
spec 66 183 1701
spec 11318 5 11319
subst 11315 183 1 11316 11320
mp 11313 11314 11321
intro 11322
mp 11261 1701 11323
intro 11324
mp 11287 11312 11325
intro 11326
dne 11327
intro 11328
intro 11329
gen 11330
mp 11264 1701 11331
= 8 11252
imp 11333 89
all 11334
imp 11335 89
spec 4972 1 4973
spec 6373 10752 11337
mp 136 11338 1701
spec 889 1 1701
spec 888 6 11340
mp 11279 11341 11283
mp 11336 11339 11342
mp 11268 11332 11343
intro 11344
mp 11271 11285 11345
intro 11346
mp 11274 11275 11347
intro 11348
intro 11349
mp 136 1701 1701
intro 11351
intro 11352
mp 899 1701 11353
intro 11354
dne 11355
mp 136 11350 11356
intro 11357
mp 897 1701 1701
intro 11359
intro 11360
mp 899 1701 11361
intro 11362
dne 11363
mp 897 11358 11364
intro 11365
mp 900 1701 1701
intro 11367
intro 11368
mp 902 1701 11369
intro 11370
dne 11371
mp 900 11366 11372
intro 11373
mp 902 1701 5143
intro 11375
dne 11376
mp 310 11374 11377
intro 11378
mp 903 11379 1701
mp 11251 1701 11380
intro 11381
gen 11382
mp 905 1701 11383
intro 11384
dne 11385
intro 11386
gen 11387
mp 11181 11235 11388
gen 11389
mp 908 11164 11390
intro 11391
+ 6914 1
= 11393 69
imp 11394 89
all 11395
imp 11396 89
= 25 6914
imp 11398 89
all 11399
imp 11400 89
= 128 7751
imp 11402 89
all 11403
imp 11404 89
+ 7751 1
= 11406 5
imp 11407 89
all 11408
imp 11409 89
imp 11410 136
imp 11405 11411
spec 6374 6911 6375
spec 11412 59 11413
= 5 6911
imp 645 136
spec 125 5 1701
spec 11416 6911 11417
= 1 6914
refl 6911
law 11420
subst 11419 6911 5 6937 11421
mp 11415 11418 11422
mp 11401 11414 11423
= 11406 163
imp 11425 89
all 11426
imp 11427 89
imp 310 11428
imp 8586 11429
= 162 502
imp 11431 89
all 11432
imp 11433 89
imp 123 11434
imp 6424 11435
all 11436
= 4697 127
imp 11438 89
all 11439
imp 11440 89
* 468 17
+ 11442 1
= 11443 163
imp 11444 89
all 11445
imp 11446 89
imp 123 11447
imp 11441 11448
all 11449
all 11450
spec 172 5 1701
spec 11451 5 11452
spec 11437 51 11453
spec 11430 1 11454
mp 5174 11455 5176
mp 310 11456 1701
mp 11397 11424 11457
intro 11458
gen 11459
gen 11460
mp 890 11392 11461
intro 11462
+ 3349 1
= 11464 69
imp 11465 89
all 11466
imp 11467 89
= 306 3349
imp 11469 89
all 11470
imp 11471 89
= 11464 5
imp 11473 89
all 11474
imp 11475 89
imp 11476 310
imp 11472 11477
spec 11216 3349 11217
spec 11478 59 11479
= 51 3349
= 51 1
imp 11482 310
spec 125 51 1701
spec 11483 3349 11484
= 1 3349
refl 3349
law 11487
subst 11486 3349 51 3432 11488
mp 11481 11485 11489
mp 11472 11480 11490
= 11464 163
imp 11492 89
all 11493
imp 11494 89
imp 310 11495
imp 360 11496
= 6443 502
imp 11498 89
all 11499
imp 11500 89
imp 123 11501
imp 687 11502
all 11503
spec 6458 5 6459
spec 11504 51 11505
spec 11497 1 11506
mp 383 11507 1701
mp 310 11508 1701
mp 11468 11491 11509
intro 11510
intro 11511
gen 11512
gen 11513
mp 883 11463 11514
intro 11515
imp 274 89
imp 275 11517
imp 11518 89
mp 274 1701 1701
mp 275 11520 1701
intro 11521
intro 11522
intro 11520
intro 11524
mp 11518 1701 11525
intro 11526
dne 11527
mp 274 11523 11528
intro 11529
mp 275 1701 1701
intro 11531
intro 11532
mp 11518 1701 11533
intro 11534
dne 11535
mp 275 11530 11536
intro 11537
= 64 267
= 247 142
imp 11540 89
all 11541
imp 11542 89
imp 257 8733
imp 542 11544
all 11545
imp 11546 89
imp 11543 11547
imp 11548 89
= 59 1473
= 504 17
imp 11551 89
all 11552
imp 11553 89
= 5 127
imp 258 89
imp 11555 11556
imp 11557 89
imp 11554 11558
imp 11550 11559
imp 257 11560
imp 266 11561
imp 11549 11562
= 247 468
imp 11564 89
all 11565
imp 11566 89
imp 257 5991
imp 763 11568
all 11569
imp 11570 89
imp 11567 11571
imp 11572 89
= 59 1752
= 471 17
imp 11575 89
all 11576
imp 11577 89
= 5 142
imp 11579 8734
imp 11580 89
imp 11578 11581
imp 11574 11582
imp 257 11583
imp 266 11584
imp 11573 11585
all 11586
spec 285 17 1701
spec 11587 1 11588
spec 11563 5 11589
mp 264 11590 1701
mp 257 11591 1701
mp 266 11592 1701
= 1750 1
= 1 69
refl 59
law 11596
subst 11595 59 64 8987 11597
subst 11594 59 267 1701 11598
mp 11539 11593 11599
= 504 163
imp 11601 89
all 11602
imp 11603 89
imp 529 89
= 504 5
imp 11606 89
all 11607
imp 11608 89
imp 11605 11609
imp 11604 11610
imp 11610 11604
imp 11612 89
imp 11611 11613
imp 11614 89
imp 11549 11615
= 471 69
imp 11617 89
all 11618
imp 11619 89
imp 11578 89
= 471 5
imp 11622 89
all 11623
imp 11624 89
imp 11621 11625
imp 11620 11626
imp 11626 11620
imp 11628 89
imp 11627 11629
imp 11630 89
imp 11573 11631
all 11632
spec 867 17 1701
spec 11633 5 11634
spec 11616 1 11635
mp 264 11636 1701
mp 860 1701 1701
intro 11638
intro 11639
mp 863 11637 11640
intro 11641
dne 11642
= 267 59
spec 823 17 1701
subst 11595 59 267 1701 11597
mp 11644 11645 11646
intro 11647
mp 825 11643 11648
mp 858 11649 1701
mp 441 11600 11650
mp 11519 11538 11651
mp 278 1701 11652
intro 11653
= 70 1473
= 17 127
imp 11656 11556
imp 11657 89
imp 529 11658
imp 11655 11659
imp 257 11660
imp 1705 11661
imp 11549 11662
spec 11587 5 11588
spec 11663 1 11664
mp 264 11665 1701
mp 266 11666 1701
mp 257 11667 1701
mp 268 11668 1701
mp 273 11669 1701
mp 278 1701 11670
intro 11671
mp 858 11654 11672
intro 11673
dne 11674
intro 11675
intro 11676
intro 11677
intro 11678
gen 11679
gen 11680
gen 11681
mp 875 11516 11682
intro 11683
imp 825 441
imp 441 825
imp 11686 89
imp 11685 11687
imp 255 830
all 11689
imp 542 256
imp 295 11691
all 11692
= 59 161
imp 11694 89
all 11695
imp 11696 89
imp 11697 295
imp 295 11697
imp 11699 89
imp 11698 11700
imp 11701 89
imp 11693 11702
all 11703
spec 856 5 1701
spec 11704 1 11705
spec 854 17 11706
mp 11546 1701 1701
intro 11708
intro 11709
mp 11548 1701 11710
intro 11711
dne 11712
spec 11545 1 11713
mp 255 11714 1701
mp 257 11715 1701
subst 255 1 127 11716 1701
mp 529 1701 11717
intro 11718
dne 11719
intro 11720
intro 11721
gen 11722
mp 11690 11707 11723
mp 11685 1701 1701
intro 11725
intro 11726
mp 11688 11724 11727
intro 11728
dne 11729
mp 825 11730 1701
intro 11731
intro 11732
mp 860 1701 11733
= 504 69
imp 11735 89
all 11736
imp 11737 89
imp 11554 11738
imp 11578 11620
all 11740
spec 828 17 1701
spec 11741 1 11742
spec 11739 5 11743
mp 858 1701 1701
mp 441 11744 11745
subst 11609 64 59 11598 11746
mp 825 1701 11747
intro 11748
imp 529 11604
spec 11741 5 11742
spec 11750 1 11751
mp 273 11752 1701
mp 825 1701 11753
intro 11754
mp 858 11749 11755
intro 11756
dne 11757
intro 11758
mp 861 11734 11759
intro 11760
intro 11761
gen 11762
gen 11763
gen 11764
mp 868 11684 11765
intro 11766
imp 787 295
imp 295 787
imp 11769 89
imp 11768 11770
= 59 3236
imp 11772 89
all 11773
imp 11774 89
imp 11775 411
imp 411 11775
imp 11777 89
imp 11776 11778
imp 11779 89
imp 11693 11780
imp 11697 255
imp 255 11697
imp 11783 89
imp 11782 11784
imp 11785 89
imp 832 11786
all 11787
spec 844 5 1701
spec 11788 17 11789
spec 11781 1 11790
mp 848 11791 1701
mp 11768 1701 1701
intro 11793
intro 11794
mp 11771 11792 11795
intro 11796
dne 11797
subst 464 69 1750 9166 1701
mp 787 11798 11799
intro 11800
mp 849 1701 11801
= 1 571
refl 69
law 11804
subst 11803 69 1750 9166 11805
spec 11296 17 11298
mp 295 11807 1701
subst 464 1750 69 11806 11808
intro 11809
mp 850 11802 11810
intro 11811
intro 11812
gen 11813
gen 11814
gen 11815
mp 857 11767 11816
intro 11817
= 59 163
imp 11819 89
all 11820
imp 11821 89
imp 411 809
imp 295 11823
all 11824
imp 11825 89
imp 805 11826
imp 11827 89
imp 11828 89
imp 97 11829
imp 11830 89
= 55 127
imp 11832 89
all 11833
imp 11834 89
imp 255 809
imp 411 11836
all 11837
imp 11838 89
imp 11835 11839
imp 11840 89
imp 11841 89
imp 805 11842
imp 11843 89
= 59 629
imp 11845 89
all 11846
imp 11847 89
* 142 51
= 59 11849
imp 11850 89
all 11851
imp 11852 89
imp 11848 11853
imp 11697 11854
imp 11844 11855
= 55 142
imp 11857 89
all 11858
imp 11859 89
imp 542 809
imp 255 11861
all 11862
imp 11863 89
imp 11860 11864
imp 11865 89
imp 11866 89
imp 11835 11867
imp 11868 89
= 59 6914
imp 11870 89
all 11871
imp 11872 89
imp 782 11873
imp 787 11874
imp 11869 11875
all 11876
imp 763 255
imp 542 11878
all 11879
imp 11880 89
imp 754 11881
imp 11882 89
imp 11883 89
imp 758 11884
imp 11885 89
imp 777 787
imp 782 11887
imp 11886 11888
all 11889
all 11890
spec 794 1 1701
spec 793 5 11892
spec 11891 51 11893
spec 11877 17 11894
spec 11856 1 11895
spec 820 1 1701
spec 819 5 11897
mp 832 11898 1701
mp 11831 11896 11899
= 8895 70
spec 11820 17 1701
= 1 163
refl 70
law 11904
subst 11903 70 8895 9019 11905
mp 11901 11902 11906
intro 11907
mp 11822 11900 11908
mp 836 11909 1701
subst 464 6914 17 7754 11910
intro 11911
mp 837 1701 11912
= 70 142
imp 11914 89
all 11915
imp 11916 89
= 70 502
imp 11918 89
all 11919
imp 11920 89
imp 11917 11921
spec 827 17 11297
spec 11922 5 11923
mp 411 11924 1701
intro 11925
mp 838 11913 11926
intro 11927
intro 11928
gen 11929
gen 11930
gen 11931
mp 845 11818 11932
intro 11933
= 504 571
imp 11935 89
all 11936
imp 11937 89
* 127 64
= 11939 69
spec 11936 64 1701
* 142 1750
= 11942 1
* 269 5
* 502 17
= 11945 8895
refl 11944
law 11947
subst 11946 269 17 1701 11948
= 1 11945
spec 8268 1 8269
spec 7796 5 11951
subst 11950 11944 11939 11952 11948
subst 11943 11944 69 11949 11953
mp 11940 11941 11954
intro 11955
mp 11938 1701 11956
intro 11957
gen 11958
mp 272 1701 11959
intro 11960
dne 11961
intro 11962
gen 11963
gen 11964
gen 11965
mp 829 11934 11966
intro 11967
spec 97 5 1701
mp 805 1701 11969
spec 97 1 1701
mp 97 1701 11971
spec 797 1 1701
spec 796 51 11973
spec 11689 1 1701
mp 411 11975 1701
mp 295 11976 1701
mp 256 11974 11977
intro 11978
intro 11979
gen 11980
mp 812 11972 11981
intro 11982
mp 815 11970 11983
intro 11984
intro 11985
gen 11986
gen 11987
mp 821 11968 11988
intro 11989
spec 92 5 1701
subst 441 5 1 1701 11991
intro 11992
gen 11993
gen 11994
mp 798 11990 11995
intro 11996
imp 378 89
* 127 759
= 59 11999
imp 12000 89
all 12001
imp 12002 89
= 59 1360
imp 12004 89
all 12005
imp 12006 89
* 142 1089
= 59 12008
imp 12009 89
all 12010
imp 12011 89
= 59 3518
imp 12013 89
all 12014
imp 12015 89
imp 12016 295
imp 12012 12017
all 12018
imp 12019 89
imp 12007 12020
imp 12021 89
imp 12022 89
imp 12003 12023
imp 12024 89
imp 12025 89
all 12026
* 468 1234
= 59 12028
imp 12029 89
all 12030
imp 12031 89
imp 12032 412
all 12033
imp 12034 89
imp 295 12035
imp 12036 89
imp 12037 89
imp 12012 12038
imp 12039 89
imp 12040 89
all 12041
imp 12042 89
spec 729 3320 1701
spec 12043 3379 12044
= 70 3236
imp 12046 89
all 12047
imp 12048 89
= 269 1360
imp 12050 89
all 12051
imp 12052 89
= 269 11999
imp 12054 89
all 12055
imp 12056 89
mp 12022 1701 1701
intro 12058
intro 12059
mp 12024 1701 12060
intro 12061
dne 12062
mp 12019 1701 1701
intro 12064
intro 12065
mp 12021 12063 12066
intro 12067
dne 12068
spec 12018 17 12069
= 773 773
spec 12055 468 1701
refl 773
law 12073
mp 12071 12072 12074
intro 12075
mp 12057 12070 12076
= 778 778
spec 12051 142 1701
refl 778
law 12080
mp 12078 12079 12081
intro 12082
mp 12053 12077 12083
= 269 6743
imp 12085 89
all 12086
imp 12087 89
= 70 6743
imp 12089 89
all 12090
imp 12091 89
imp 441 11609
imp 529 12093
imp 464 11625
imp 11578 12095
all 12096
spec 734 17 1701
spec 12097 5 12098
spec 12094 3236 12099
= 269 3518
imp 12101 89
all 12102
imp 12103 89
= 269 12008
imp 12105 89
all 12106
imp 12107 89
= 59 3545
imp 12109 89
all 12110
imp 12111 89
imp 12112 411
imp 12032 12113
= 70 3518
imp 12115 89
all 12116
imp 12117 89
all 12114
imp 12119 89
imp 12118 12120
= 70 12008
imp 12122 89
all 12123
imp 12124 89
imp 12121 89
imp 12126 89
imp 12125 12127
mp 12126 1701 1701
intro 12129
intro 12130
mp 12128 1701 12131
intro 12132
dne 12133
mp 12119 1701 1701
intro 12135
intro 12136
mp 12121 12134 12137
intro 12138
dne 12139
spec 12114 17 12140
mp 12108 12141 1701
mp 12104 12142 1701
mp 273 12100 12143
= 59 6760
imp 12145 89
all 12146
imp 12147 89
* 11442 1
= 12149 469
imp 12150 89
all 12151
imp 12152 89
imp 464 12153
* 759 17
* 12155 1
= 12156 7395
imp 12157 89
all 12158
imp 12159 89
imp 464 12160
all 12161
spec 743 127 1701
spec 12162 1 12163
spec 12154 142 12164
imp 5334 763
imp 8623 12166
= 471 759
imp 12168 89
all 12169
imp 12170 89
all 12167
imp 12172 89
imp 12171 12173
= 471 1089
imp 12175 89
all 12176
imp 12177 89
imp 12174 89
imp 12179 89
imp 12178 12180
mp 12179 1701 1701
intro 12182
intro 12183
mp 12181 1701 12184
intro 12185
dne 12186
mp 12172 1701 1701
intro 12188
intro 12189
mp 12174 12187 12190
intro 12191
dne 12192
spec 12167 1 12193
= 7794 12008
imp 12195 89
all 12196
imp 12197 89
imp 682 89
= 142 0
imp 12200 89
imp 12153 464
imp 12201 12202
= 468 0
imp 12204 89
imp 12160 464
imp 12205 12206
all 12207
spec 749 127 1701
spec 12208 1 12209
spec 12203 759 12210
mp 12199 12211 1701
= 1 502
refl 269
law 12214
subst 12213 269 5 1701 12215
mp 12125 1701 1701
intro 12217
intro 12218
mp 12128 1701 12219
intro 12220
dne 12221
subst 12032 5 269 12216 12222
mp 12198 12212 12223
mp 5334 12194 12224
= 7794 3518
imp 12226 89
all 12227
imp 12228 89
spec 12203 468 12210
mp 12199 12230 1701
mp 12118 1701 1701
intro 12232
intro 12233
mp 12121 12134 12234
intro 12235
dne 12236
subst 12112 5 269 12216 12237
mp 12229 12231 12238
mp 763 12225 12239
mp 542 12165 12240
subst 12148 269 5 1701 12241
mp 12092 12144 12242
mp 12088 1701 12243
intro 12244
gen 12245
mp 440 12084 12246
intro 12247
dne 12248
mp 12049 1701 12249
intro 12250
gen 12251
mp 12027 12045 12252
intro 12253
dne 12254
mp 787 1701 12255
intro 12256
= 1 783
= 1625 0
subst 275 5 0 1701 4124
spec 49 17 1701
subst 12259 0 5 12260 12261
subst 12258 1750 0 12262 1912
spec 102 1 1701
subst 464 0 1750 12263 12264
mp 787 1701 12265
intro 12266
mp 11998 12257 12267
intro 12268
dne 12269
intro 12270
intro 12271
intro 12272
gen 12273
gen 12274
gen 12275
gen 12276
gen 12277
mp 795 11997 12278
intro 12279
spec 271 1 1701
= 142 208
imp 12282 89
all 12283
spec 213 127 1701
mp 12199 12285 1701
= 163 17
* 163 208
= 12288 235
* 161 208
* 127 208
= 12290 12291
= 161 127
imp 12292 12293
* 468 127
* 12295 208
= 12296 236
= 12295 5
imp 12297 12298
all 12299
spec 244 163 1701
spec 12300 17 12301
spec 12294 1 12302
= 9830 269
* 161 468
= 12305 1
* 629 5
* 468 142
* 12308 17
= 12309 1
spec 7424 17 7425
subst 12310 161 778 12311 1701
= 1 12309
* 6743 17
= 12314 1
* 127 3320
* 142 773
= 12317 1
* 3379 142
spec 9820 142 9821
* 163 142
= 12305 2202
refl 12321
law 12323
subst 12322 163 3379 8293 12324
= 1 12305
spec 9832 142 9833
subst 12326 12321 12316 12327 12324
subst 12318 12321 12319 12325 12328
subst 12318 12319 7567 12320 12329
* 127 502
* 142 11442
= 12332 504
spec 7424 5 7425
refl 12331
law 12335
subst 12333 502 3320 12334 12336
= 7392 7444
spec 8268 142 8269
spec 12338 5 12339
subst 12315 12331 12316 12337 12340
subst 12315 12316 7567 12330 12341
= 12309 8895
spec 7424 127 7425
refl 12307
law 12345
subst 12343 629 3236 12344 12346
subst 12310 9052 7567 12342 12347
subst 12313 12307 7567 12348 12346
subst 12306 12319 7567 12320 12325
subst 12306 7567 12307 12349 12350
subst 12306 12307 778 12312 12351
subst 12304 142 208 1701 12352
mp 12289 12303 12353
mp 12287 1701 12354
intro 12355
gen 12356
mp 12284 12286 12357
intro 12358
dne 12359
mp 461 12281 12360
intro 12361
mp 273 1701 12362
intro 12363
gen 12364
mp 739 1701 12365
intro 12366
dne 12367
intro 12368
intro 12369
gen 12370
gen 12371
gen 12372
mp 750 12280 12373
intro 12374
= 8265 161
imp 12376 89
all 12377
imp 12378 89
spec 12377 1 1701
= 12307 1
* 142 163
= 12382 504
refl 9306
law 12384
subst 12383 70 5 1701 12385
= 1 12382
= 12382 1
* 127 8895
* 142 3379
= 12390 1
* 1 571
* 5 629
= 12393 59
refl 12392
law 12395
subst 12394 571 783 7959 12396
* 1625 17
spec 8280 17 8281
* 269 17
* 502 127
= 12401 1625
refl 12400
law 12403
subst 12402 269 1625 8448 12404
= 1 12401
spec 7796 17 11951
subst 12406 12400 12389 12407 12404
subst 12391 12400 12398 12405 12408
subst 12391 12398 12392 12399 12409
subst 12391 12392 7546 12397 12410
subst 12383 70 8895 9019 12385
subst 12388 12389 7546 12411 12412
subst 12387 9306 7546 12413 12385
= 9052 1
* 17 1625
= 12316 1
* 8895 127
spec 9011 127 9012
* 70 127
= 12321 2108
refl 12420
law 12422
subst 12421 70 8895 9019 12423
= 1 12321
spec 8994 127 9024
subst 12425 12420 12416 12426 12423
subst 12417 12420 12418 12424 12427
subst 12417 12418 7546 12419 12428
= 12331 269
refl 9032
law 12431
subst 12430 269 1625 8448 12432
spec 7793 1 7799
subst 12415 9032 12416 12433 12434
subst 12415 12416 7546 12429 12435
= 12307 64
refl 736
law 12438
subst 12437 571 783 7959 12439
subst 12381 7885 7546 12436 12440
subst 12381 7546 9306 12414 12441
subst 12381 9306 163 12386 12442
mp 737 12380 12443
intro 12444
mp 12379 1701 12445
intro 12446
gen 12447
mp 463 1701 12448
intro 12449
dne 12450
intro 12451
gen 12452
gen 12453
gen 12454
mp 744 12375 12455
intro 12456
= 471 127
imp 12458 89
all 12459
imp 12460 89
= 7795 17
spec 12459 59 1701
* 468 69
= 12464 1
* 11442 5
= 12466 1
= 12466 64
refl 7794
law 12469
subst 12468 502 127 1701 12470
subst 12467 269 17 1701 12471
= 1 12466
* 468 70
= 12149 12474
spec 7437 5 7438
spec 12475 1 12476
subst 12473 7794 7795 12477 12470
subst 12465 7794 17 12472 12478
mp 12462 12463 12479
intro 12480
mp 12461 1701 12481
intro 12482
gen 12483
mp 272 1701 12484
intro 12485
dne 12486
mp 11554 1701 12487
intro 12488
gen 12489
mp 272 1701 12490
intro 12491
dne 12492
intro 12493
intro 12494
gen 12495
gen 12496
gen 12497
mp 735 12457 12498
intro 12499
imp 542 412
all 12501
imp 12502 89
imp 295 12503
imp 12504 89
imp 12505 89
imp 255 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 8586 12511
imp 6361 724
all 12513
spec 727 5 1701
spec 12514 5 12515
spec 12512 1 12516
mp 5174 12517 5176
gen 12518
gen 12519
mp 730 12500 12520
intro 12521
= 25 318
imp 12523 89
all 12524
imp 12525 89
imp 12526 724
all 12527
all 12528
imp 727 12529
all 12530
= 25 0
imp 12532 89
all 12533
imp 12534 89
imp 12535 724
all 12536
all 12537
ind 727
imp 411 296
all 12540
imp 12541 89
imp 92 12542
imp 12543 89
imp 12544 89
imp 295 12545
imp 12546 89
spec 722 1 1701
= 70 17
imp 12549 89
all 12550
imp 12551 89
imp 411 411
imp 295 12553
all 12554
imp 12555 89
imp 12552 12556
imp 12557 89
imp 12558 89
imp 464 12559
imp 12560 89
spec 290 5 1701
mp 12535 12562 1701
subst 275 5 0 12563 4124
spec 304 1 1701
subst 12561 0 5 12564 12565
mp 12547 12548 12566
intro 12567
intro 12568
gen 12569
gen 12570
mp 12538 12539 12571
imp 355 1710
= 361 17
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 340 12578
imp 12579 89
imp 360 12580
imp 12581 89
imp 12573 12582
imp 12583 89
imp 12584 89
all 12585
spec 403 1 1701
spec 402 5 12587
imp 711 89
all 12589
imp 12590 89
imp 559 89
all 12592
imp 5415 724
imp 5549 724
all 12595
spec 12596 1 1701
spec 12594 17 12597
spec 405 127 8775
= 128 602
imp 12600 89
all 12601
imp 12602 89
spec 9476 318 9477
mp 12581 1701 1701
intro 12605
intro 12606
mp 12583 1701 12607
intro 12608
dne 12609
= 0 17
imp 12611 89
= 2 127
imp 12613 89
all 12614
imp 12615 89
= 0 1
imp 12617 89
imp 12618 310
imp 112 12619
spec 225 0 1701
spec 12620 17 12621
spec 112 17 1701
mp 12616 12622 12623
refl 0
law 12625
subst 206 0 17 1701 12626
mp 355 1701 12627
intro 12628
mp 12612 12624 12629
mp 360 12610 12630
mp 340 1701 1701
intro 12632
intro 12633
mp 12579 12631 12634
intro 12635
dne 12636
mp 340 12604 12637
mp 12603 12638 1701
mp 8564 12599 12639
mp 963 12598 12640
imp 763 543
all 12642
imp 12643 89
imp 255 12644
imp 12645 89
imp 12646 89
imp 542 12647
imp 12648 89
imp 12649 89
all 12650
imp 12651 89
spec 12650 1 1701
imp 12200 11656
+ 471 127
= 12655 142
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 628 12660
imp 12661 89
imp 5281 12662
imp 12663 89
imp 12654 12664
imp 12665 89
imp 763 295
imp 255 12667
all 12668
imp 12669 89
imp 542 12670
imp 12671 89
imp 12672 89
imp 411 12673
imp 12674 89
imp 12675 12649
imp 12666 12676
imp 12204 11579
+ 7401 17
= 12679 468
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 1227 12684
imp 12685 89
imp 5330 12686
imp 12687 89
imp 12678 12688
imp 12689 89
imp 5334 295
imp 411 12691
all 12692
imp 12693 89
imp 763 12694
imp 12695 89
imp 12696 89
imp 295 12697
imp 12698 89
imp 5334 12667
all 12700
imp 12701 89
imp 542 12702
imp 12703 89
imp 12704 89
imp 763 12705
imp 12706 89
imp 12699 12707
imp 12690 12708
all 12709
= 759 0
imp 12711 274
+ 10122 17
= 12713 127
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 1578 12718
imp 12719 89
imp 8619 12720
imp 12721 89
imp 12712 12722
imp 12723 89
imp 8623 295
imp 411 12725
all 12726
imp 12727 89
imp 5334 12728
imp 12729 89
imp 12730 89
imp 295 12731
imp 12732 89
imp 8623 421
all 12734
imp 12735 89
imp 411 12736
imp 12737 89
imp 12738 89
imp 5334 12739
imp 12740 89
imp 12733 12741
imp 12724 12742
all 12743
all 12744
spec 716 127 1701
spec 12745 17 12746
spec 12710 5 12747
spec 12677 1 12748
mp 703 12749 1701
mp 559 12750 1701
mp 711 12653 12751
intro 12752
mp 12652 1701 12753
intro 12754
gen 12755
mp 12593 12641 12756
intro 12757
dne 12758
mp 12591 1701 12759
intro 12760
gen 12761
mp 12586 12588 12762
intro 12763
dne 12764
mp 724 1701 12765
intro 12766
subst 12561 0 5 12260 12565
mp 12547 12548 12768
intro 12769
mp 724 1701 12770
intro 12771
mp 11998 12767 12772
intro 12773
dne 12774
intro 12775
gen 12776
gen 12777
intro 12778
gen 12779
mp 12531 12572 12780
mp 728 12522 12781
intro 12782
imp 542 12667
all 12784
imp 12785 89
imp 542 12786
imp 12787 89
imp 12788 89
imp 255 12789
imp 12790 89
imp 12791 12649
imp 763 412
all 12793
imp 12794 89
imp 295 12795
imp 12796 89
imp 12797 89
imp 542 12798
imp 12799 89
imp 411 12667
all 12801
imp 12802 89
imp 542 12803
imp 12804 89
imp 12805 89
imp 295 12806
imp 12807 89
imp 12800 12808
all 12809
spec 432 17 1701
spec 12810 127 12811
spec 12792 1 12812
+ 142 471
= 480 12814
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
+ 142 7395
+ 468 7401
= 12822 12823
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
all 12828
imp 12829 89
imp 12675 12791
imp 12830 12831
* 1089 5
+ 468 12833
+ 127 10122
= 12834 12835
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
all 12840
imp 12841 89
imp 542 12691
all 12843
imp 12844 89
imp 763 12845
imp 12846 89
imp 12847 89
imp 255 12848
imp 12849 89
imp 12850 12699
imp 12842 12851
all 12852
+ 142 10133
+ 127 10155
= 12854 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
all 12860
imp 12861 89
imp 255 12725
all 12863
imp 12864 89
imp 5334 12865
imp 12866 89
imp 12867 89
imp 411 12868
imp 12869 89
imp 12870 12733
imp 12862 12871
all 12872
all 12873
spec 564 127 1701
spec 12874 5 12875
spec 12853 17 12876
spec 12832 1 12877
imp 12200 258
+ 471 5
= 12880 142
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
imp 638 12885
imp 12886 89
imp 5281 12887
imp 12888 89
imp 12879 12889
imp 12890 89
+ 17 7395
= 12892 12823
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
imp 12891 12899
imp 378 8733
= 388 468
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
imp 387 12906
imp 12907 89
imp 383 12908
imp 12909 89
imp 12901 12910
imp 12911 89
+ 759 269
= 452 12913
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
all 12918
imp 12919 89
imp 12912 12920
all 12921
spec 680 17 1701
spec 12922 127 12923
spec 12900 5 12924
mp 703 12925 1701
mp 12821 12878 12926
mp 559 12927 1701
mp 551 12813 12928
intro 12929
intro 12930
gen 12931
gen 12932
gen 12933
gen 12934
mp 717 12783 12935
intro 12936
imp 355 206
+ 163 1
= 12939 142
imp 12940 89
imp 570 12941
imp 12942 89
imp 12943 89
all 12944
imp 12945 89
imp 360 12946
imp 12947 89
imp 12938 12948
imp 12949 89
imp 12950 89
all 12951
= 341 468
imp 12953 89
imp 340 12954
imp 12955 89
imp 12956 89
all 12957
imp 12958 89
imp 383 12959
imp 12960 89
imp 589 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
spec 597 17 1701
spec 12966 5 12967
+ 468 504
= 503 12969
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
all 12974
imp 12975 89
spec 12974 1 1701
+ 5 70
* 17 0
+ 127 12979
= 12978 12980
spec 672 0 1701
= 452 1
+ 163 17
= 12984 1
* 127 0
+ 142 12986
= 1 12987
= 12987 1
= 12987 143
mul0 17
law 12991
refl 12980
law 12993
subst 12990 12979 0 12992 12994
subst 12989 7917 127 7921 12995
subst 12988 12980 127 12996 12994
imp 355 11555
+ 269 17
= 12999 142
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 1284 13004
imp 13005 89
imp 360 13006
imp 13007 89
imp 12998 13008
imp 13009 89
imp 682 378
= 162 468
imp 13012 89
imp 638 13013
imp 13014 89
imp 13015 89
all 13016
imp 13017 89
imp 687 13018
imp 13019 89
imp 13011 13020
imp 13021 89
imp 682 8733
+ 504 5
= 13024 468
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
imp 570 13029
imp 13030 89
imp 687 13031
imp 13032 89
imp 13023 13033
imp 13034 89
imp 13035 12940
imp 13022 13036
imp 12200 378
= 11443 759
imp 13039 89
imp 6655 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
imp 5281 13045
imp 13046 89
imp 13038 13047
imp 13048 89
imp 12200 5991
= 12880 759
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 638 13055
imp 13056 89
imp 5281 13057
imp 13058 89
imp 13050 13059
imp 13060 89
imp 13061 640
imp 13049 13062
all 13063
= 572 1089
imp 13065 89
imp 570 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
imp 360 13071
imp 13072 89
imp 566 13073
imp 13074 89
imp 355 5749
= 361 1089
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 340 13081
imp 13082 89
imp 360 13083
imp 13084 89
imp 13076 13085
imp 13086 89
= 341 759
imp 13087 13088
imp 13075 13089
all 13090
all 13091
spec 668 127 1701
spec 13092 17 13093
spec 13064 1 13094
spec 13037 5 13095
mp 12950 13096 1701
mp 13010 13097 1701
subst 12985 127 12980 12997 13098
+ 8895 5
= 1 12984
= 12984 42
refl 388
law 13103
subst 13102 70 8895 9019 13104
subst 13101 388 13100 13105 13104
+ 5 8895
spec 6236 8895 6237
= 452 25
refl 12978
law 13110
subst 13109 70 8895 9019 13111
subst 12983 13107 13100 13108 13112
subst 12983 13100 388 13106 13113
subst 12983 388 12980 13099 13114
mp 12981 12982 13115
intro 13116
mp 674 12977 13117
intro 13118
mp 12976 1701 13119
intro 13120
gen 13121
mp 12952 12968 13122
intro 13123
dne 13124
intro 13125
gen 13126
gen 13127
gen 13128
mp 681 12937 13129
intro 13130
imp 682 355
+ 629 1
= 13133 468
imp 13134 89
imp 638 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
imp 687 13140
imp 13141 89
imp 13132 13142
imp 13143 89
imp 13035 576
imp 13144 13145
imp 687 13146
imp 13061 643
imp 13049 13148
imp 5281 13149
all 13150
imp 13088 89
imp 340 13152
imp 13153 89
imp 13087 13154
imp 13075 13155
imp 360 13156
all 13157
all 13158
spec 662 127 1701
spec 13159 17 13160
spec 13151 5 13161
spec 13147 1 13162
mp 360 13163 12630
mp 583 13164 1701
mp 372 13165 1701
mp 342 1701 1701
intro 13167
intro 13168
mp 344 13166 13169
intro 13170
dne 13171
mp 342 1701 13172
intro 13173
= 1024 1
mp 356 1701 1701
intro 13176
intro 13177
mp 371 1701 13178
intro 13179
dne 13180
mp 355 13181 1701
spec 3 1 1701
= 1024 13
* 0 5
spec 49 5 1701
= 571 8895
subst 13187 17 0 1701 11805
subst 1696 13185 0 13186 13188
refl 341
law 13190
subst 13184 69 0 13189 13191
subst 13175 2 1 13183 13192
subst 13175 1 127 13182 13193
mp 342 1701 13194
intro 13195
mp 745 13174 13196
intro 13197
dne 13198
intro 13199
intro 13200
gen 13201
gen 13202
gen 13203
gen 13204
mp 669 13131 13205
intro 13206
mp 580 1701 1701
intro 13208
intro 13209
mp 582 1701 13210
intro 13211
dne 13212
mp 360 13213 1701
= 1024 142
imp 13215 89
imp 691 13216
imp 13217 89
= 692 468
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 691 13223
imp 13224 89
imp 628 13220
imp 13226 89
+ 12308 1
= 13228 759
imp 13229 89
imp 6655 13230
imp 13231 89
imp 3115 11517
+ 629 5
= 13234 468
imp 13235 89
imp 1082 13236
imp 13237 89
= 624 759
imp 13239 89
all 13240
imp 13241 89
+ 12308 17
= 13243 759
imp 13244 89
imp 13242 13245
imp 13246 89
+ 469 1
= 13248 759
imp 13249 89
imp 6655 13250
imp 13251 89
= 142 5
imp 13253 646
imp 13254 89
imp 13252 13255
imp 13247 13256
= 603 1089
imp 13258 89
all 13259
imp 13260 89
* 759 468
+ 13262 127
= 13263 1089
imp 13264 89
imp 13261 13265
imp 13266 89
= 7 1089
imp 13268 89
all 13269
imp 13270 89
+ 7395 1
= 13272 1089
imp 13273 89
imp 13271 13274
imp 13275 89
imp 3115 89
imp 6030 13277
imp 13278 89
imp 13276 13279
imp 13267 13280
all 13281
* 1089 759
+ 13283 17
= 13284 1234
imp 13285 89
imp 2811 13286
imp 13287 89
= 7 1234
imp 13289 89
all 13290
imp 13291 89
+ 12833 1
= 13293 1234
imp 13294 89
imp 13292 13295
imp 13296 89
= 759 5
imp 13298 646
imp 13299 89
imp 13297 13300
imp 13288 13301
all 13302
all 13303
* 1234 127
+ 13305 17
= 13306 1267
imp 13307 89
imp 3858 13308
imp 13309 89
= 7 1267
imp 13311 89
all 13312
imp 13313 89
+ 10133 1
= 13315 1267
imp 13316 89
imp 13314 13317
imp 13318 89
imp 13319 648
imp 13310 13320
all 13321
all 13322
all 13323
= 630 2155
imp 13325 89
imp 628 13326
imp 13327 89
= 639 2155
imp 13329 89
imp 638 13330
imp 13331 89
imp 13332 648
imp 13328 13333
all 13334
all 13335
all 13336
all 13337
spec 655 468 1701
spec 13338 142 13339
spec 13324 127 13340
spec 13304 5 13341
spec 13282 1 13342
spec 13257 17 13343
mp 13238 13344 1701
mp 13227 13345 1701
mp 13233 13346 11525
intro 13347
dne 13348
subst 13232 5 17 13349 1701
intro 13350
mp 628 1701 1701
mp 13219 13352 1701
intro 13353
mp 13227 13351 13354
mp 634 1701 13355
intro 13356
gen 13357
mp 13221 1701 13358
intro 13359
dne 13360
intro 13361
mp 13222 1701 1701
intro 13363
intro 13364
mp 13224 1701 13365
intro 13366
dne 13367
mp 13222 13362 13368
intro 13369
mp 691 1701 1701
intro 13371
intro 13372
mp 13224 1701 13373
intro 13374
dne 13375
mp 691 13370 13376
intro 13377
imp 682 11579
imp 687 13225
imp 13380 89
imp 13379 13381
mp 13380 1701 1701
intro 13383
intro 13384
mp 13382 1701 13385
intro 13386
dne 13387
mp 687 13388 1701
mp 13225 13378 13389
intro 13390
mp 573 1701 1701
intro 13392
intro 13393
mp 575 1701 13394
intro 13395
dne 13396
mp 573 13391 13397
intro 13398
mp 570 1701 1701
intro 13400
intro 13401
mp 575 1701 13402
intro 13403
dne 13404
mp 570 13399 13405
intro 13406
mp 576 13407 1701
mp 13218 1701 13408
intro 13409
gen 13410
mp 578 13214 13411
intro 13412
dne 13413
intro 13414
intro 13415
intro 13416
gen 13417
gen 13418
gen 13419
gen 13420
mp 663 13207 13421
intro 13422
= 468 208
imp 13424 89
all 13425
spec 311 142 1701
imp 2830 310
imp 6432 13428
spec 11216 183 11217
spec 13429 142 13430
imp 112 316
spec 190 0 1701
spec 13432 17 13433
mp 12616 13434 12623
mp 6428 13431 13435
intro 13352
intro 13437
mp 633 1701 13438
intro 13439
dne 13440
mp 628 13436 13441
mp 5281 13427 13442
= 142 17
imp 644 89
imp 13444 13445
imp 13446 89
= 603 6
imp 13448 89
all 13449
imp 13450 89
* 208 142
+ 13452 127
= 13453 759
imp 13454 89
imp 13451 13455
imp 13456 89
* 208 17
+ 13458 5
= 13459 759
imp 13460 89
imp 188 13461
imp 13462 89
imp 4863 11144
imp 4713 13464
spec 229 142 1701
spec 13465 17 13466
= 624 183
imp 13468 89
all 13469
imp 13470 89
+ 8520 17
= 13472 1089
+ 58 142
= 13474 1089
imp 13475 963
imp 13473 13476
imp 13471 13477
= 603 318
imp 13479 89
all 13480
imp 13481 89
+ 9763 127
= 13483 1234
+ 10290 468
= 13485 1234
imp 13486 219
imp 13484 13487
imp 13482 13488
all 13489
= 2473 602
imp 13491 89
all 13492
imp 13493 89
+ 9617 142
= 13495 1267
= 1132 1267
imp 13497 219
imp 13496 13498
imp 13494 13499
all 13500
all 13501
= 610 2225
= 613 2225
imp 13504 219
imp 13503 13505
imp 608 13506
all 13507
all 13508
all 13509
all 13510
spec 622 759 1701
spec 13511 1 13512
spec 6111 5 13513
spec 13502 127 13514
spec 13490 17 13515
spec 13478 142 13516
mp 188 13517 1701
mp 13460 13518 1701
mp 13454 13519 1701
mp 11441 13467 13520
= 2473 183
imp 13522 89
all 13523
imp 13524 89
+ 6255 142
= 13526 1089
+ 58 17
= 13528 1089
imp 13529 4863
imp 13527 13530
imp 13525 13531
= 2987 318
imp 13533 89
all 13534
imp 13535 89
+ 9763 468
= 13537 1234
+ 10290 127
= 13539 1234
imp 13540 219
imp 13538 13541
imp 13536 13542
all 13543
= 4157 602
imp 13545 89
all 13546
imp 13547 89
+ 9617 759
= 13549 1267
imp 13550 13498
imp 13548 13551
all 13552
all 13553
spec 6111 127 13513
spec 13554 5 13555
spec 13544 142 13556
spec 13532 17 13557
mp 13451 13558 1701
mp 13454 13559 1701
mp 13460 13560 1701
mp 6365 13521 13561
mp 13444 1701 13562
+ 13452 5
= 13453 13564
= 6024 42
imp 13566 13444
spec 6032 5 6033
spec 13567 13452 13568
= 13526 1
= 13472 13528
subst 5991 142 17 13562 5993
refl 13459
law 13573
subst 13571 17 142 13572 13574
= 1 13472
subst 13576 13459 759 1701 13574
subst 4198 13459 13564 13575 13577
subst 13570 759 13564 13578 1701
mp 13565 13569 13579
mp 644 13563 13580
intro 13581
intro 13582
mp 13460 1701 1701
intro 13584
intro 13585
mp 13462 1701 13586
intro 13587
dne 13588
mp 13460 13583 13589
intro 13590
mp 188 1701 1701
intro 13592
intro 13593
mp 13462 1701 13594
intro 13595
dne 13596
mp 188 13591 13597
intro 13598
+ 1625 17
= 13600 1089
imp 13601 89
imp 2820 13602
imp 13603 89
subst 13604 468 208 1701 1701
mp 13463 13599 13605
intro 13606
mp 13454 1701 1701
intro 13608
intro 13609
mp 13456 1701 13610
intro 13611
dne 13612
mp 13454 13607 13613
intro 13614
mp 13451 1701 1701
intro 13616
intro 13617
mp 13456 1701 13618
intro 13619
dne 13620
mp 13451 13615 13621
intro 13622
= 2473 5
imp 13624 89
all 13625
imp 13626 89
+ 2202 142
= 13628 1089
imp 13629 89
imp 13627 13630
imp 13631 89
subst 13632 468 208 1701 1701
mp 13457 13623 13633
mp 13447 1701 13634
intro 13635
gen 13636
mp 13426 13443 13637
intro 13638
dne 13639
intro 13640
intro 13641
gen 13642
gen 13643
gen 13644
gen 13645
gen 13646
gen 13647
mp 656 13423 13648
intro 13649
s 6036
+ 13651 1
= 13652 6036
imp 13653 89
all 13654
imp 13655 89
spec 196 610 1701
+ 6055 1
= 13658 6036
imp 13659 89
all 13660
imp 13661 89
= 13652 6055
imp 13663 89
all 13664
imp 13665 89
+ 2992 468
s 13667
+ 13668 1
* 1352 17
+ 13670 142
= 13669 13671
imp 13672 89
all 13673
imp 13674 89
+ 13671 1
= 13676 5
imp 13677 89
all 13678
imp 13679 89
= 13669 5
imp 13681 89
all 13682
imp 13683 89
imp 13680 13684
imp 13675 13685
* 1938 142
+ 13687 759
s 13688
+ 13689 1
= 13690 17
imp 13691 89
all 13692
imp 13693 89
= 13690 5
imp 13695 89
all 13696
imp 13697 89
imp 123 13698
imp 13694 13699
all 13700
s 610
spec 140 13702 1701
spec 13701 613 13703
spec 13686 610 13704
+ 2621 604
+ 13706 1
= 13707 6055
imp 13708 89
all 13709
imp 13710 89
= 13652 13706
imp 13712 89
all 13713
imp 13714 89
+ 2992 1352
= 13669 13716
imp 13717 89
all 13718
imp 13719 89
+ 13716 1
= 13721 5
imp 13722 89
all 13723
imp 13724 89
imp 13725 13684
imp 13720 13726
+ 609 602
spec 13701 13728 13703
spec 13727 613 13729
+ 2621 602
+ 13731 1
= 13732 13706
imp 13733 89
all 13734
imp 13735 89
= 13652 13731
imp 13737 89
all 13738
imp 13739 89
+ 2992 604
= 13669 13741
imp 13742 89
all 13743
imp 13744 89
+ 13741 1
= 13746 5
imp 13747 89
all 13748
imp 13749 89
imp 13750 13684
imp 13745 13751
+ 609 318
spec 13701 13753 13703
spec 13752 13728 13754
= 13702 13753
= 13651 1
imp 13757 13684
spec 125 13702 1701
spec 13758 13753 13759
= 1 13731
addS 609 127
law 13762
refl 13753
law 13764
subst 13761 13753 13702 13763 13765
mp 13756 13760 13766
mp 13740 13755 13767
+ 2621 1
= 13769 2621
imp 13770 89
all 13771
imp 13772 89
+ 2992 1
= 13774 2992
imp 13775 89
all 13776
imp 13777 89
+ 2992 5
= 13746 13779
imp 13780 89
all 13781
imp 13782 89
imp 13627 13783
imp 13778 13784
+ 13687 1
= 13786 13687
imp 13787 89
all 13788
imp 13789 89
+ 13687 17
+ 13791 1
+ 13687 5
= 13792 13793
imp 13794 89
all 13795
imp 13796 89
imp 123 13797
imp 13790 13798
all 13799
+ 4271 1
= 13801 127
imp 13802 89
all 13803
imp 13804 89
+ 4271 17
+ 13806 1
= 13807 150
imp 13808 89
all 13809
imp 13810 89
imp 123 13811
imp 13805 13812
all 13813
all 13814
spec 159 609 1701
spec 13815 609 13816
spec 13800 318 13817
spec 13785 602 13818
spec 107 609 1701
mp 13773 13819 13820
mp 608 13821 1701
mp 13736 13768 13822
mp 13715 13730 13823
+ 1598 1
= 13825 6055
imp 13826 89
all 13827
imp 13828 89
= 13707 1598
imp 13830 89
all 13831
imp 13832 89
= 13721 13670
imp 13834 89
all 13835
imp 13836 89
+ 13670 1
= 13838 5
imp 13839 89
all 13840
imp 13841 89
imp 13842 13725
imp 13837 13843
+ 13687 1938
+ 13845 1
= 13846 17
imp 13847 89
all 13848
imp 13849 89
= 13846 5
imp 13851 89
all 13852
imp 13853 89
imp 123 13854
imp 13850 13855
all 13856
spec 140 13728 1701
spec 13857 612 13858
spec 13844 613 13859
* 604 183
+ 13861 1
= 13862 1598
imp 13863 89
all 13864
imp 13865 89
= 13707 13861
imp 13867 89
all 13868
imp 13869 89
* 1352 318
= 13721 13871
imp 13872 89
all 13873
imp 13874 89
+ 13871 1
= 13876 5
imp 13877 89
all 13878
imp 13879 89
imp 13880 13725
imp 13875 13881
* 602 6
spec 13857 13883 13858
spec 13882 612 13884
= 13728 13883
= 13706 1
imp 13887 13725
spec 125 13728 1701
spec 13888 13883 13889
= 1 13861
mulS 602 5
law 13892
refl 13883
law 13894
subst 13891 13883 13728 13893 13895
mp 13886 13890 13896
mp 13870 13885 13897
= 13876 2081
imp 13899 89
all 13900
imp 13901 89
imp 2820 13902
imp 2991 13903
= 4157 1938
imp 13905 89
all 13906
imp 13907 89
* 1938 17
+ 13909 1
= 13910 2175
imp 13911 89
all 13912
imp 13913 89
imp 123 13914
imp 13908 13915
all 13916
= 4170 127
imp 13918 89
all 13919
imp 13920 89
* 2115 17
+ 13922 1
= 13923 163
imp 13924 89
all 13925
imp 13926 89
imp 123 13927
imp 13921 13928
all 13929
all 13930
spec 172 602 1701
spec 13931 602 13932
spec 13917 6 13933
spec 13904 1 13934
mp 2986 13935 3025
mp 201 13936 1701
mp 13866 13898 13937
mp 13833 13860 13938
= 613 613
spec 13827 17 1701
mp 13940 13941 6169
intro 13942
mp 13829 13939 13943
mp 13711 13824 13944
mp 13666 13705 13945
= 613 610
= 6055 1
imp 13948 13680
spec 125 613 1701
spec 13949 610 13950
= 1 6036
refl 610
law 13953
subst 13952 610 468 1701 13954
subst 13948 468 610 13955 1701
mp 13947 13951 13956
mp 13662 13946 13957
mp 13656 13657 13958
intro 13959
imp 219 89
spec 600 1 1701
spec 599 5 13962
mp 13961 13963 1701
mp 201 13960 13964
intro 13965
dne 13966
intro 13967
intro 13968
intro 13969
gen 13970
gen 13971
gen 13972
gen 13973
gen 13974
gen 13975
mp 623 13650 13976
intro 13977
spec 224 5 8773
imp 898 894
spec 221 5 1701
spec 13980 1 13981
mp 215 13982 1701
mp 219 13979 13983
spec 11416 1 11417
subst 1710 1 5 1701 1900
mp 119 13985 13986
mp 123 1701 13987
intro 13988
mp 1730 13984 13989
intro 13990
gen 13991
gen 13992
mp 601 13978 13993
intro 13994
= 341 142
imp 13996 89
imp 340 13997
imp 13998 89
imp 13999 89
all 14000
imp 14001 89
imp 14002 89
all 14003
imp 14004 89
imp 310 14005
spec 353 5 1701
spec 14006 1 14007
spec 12620 1 12621
mp 112 14009 8546
subst 206 0 1 1701 12626
mp 206 1701 14011
intro 14012
mp 12618 14010 14013
mp 310 14008 14014
imp 12952 89
imp 682 206
imp 643 89
all 14018
imp 14019 89
imp 687 14020
imp 14021 89
imp 14017 14022
imp 14023 89
imp 14024 89
all 14025
imp 14026 89
spec 14025 5 1701
imp 576 13144
imp 643 13049
all 14030
imp 13154 13075
all 14032
all 14033
spec 587 127 1701
spec 14034 17 14035
spec 14031 5 14036
spec 14029 1 14037
mp 345 14038 1701
mp 583 14028 14039
intro 14040
mp 14027 1701 14041
intro 14042
gen 14043
mp 347 1701 14044
intro 14045
dne 14046
mp 14016 1701 14047
intro 14048
gen 14049
mp 350 14015 14050
intro 14051
dne 14052
mp 596 1701 14053
intro 14054
= 0 0
imp 206 14056
* 5 0
+ 14058 1
= 14059 17
imp 14060 89
imp 387 14061
imp 14062 89
imp 14063 89
all 14064
imp 14065 89
imp 310 14066
imp 14067 89
imp 14057 14068
imp 14069 89
spec 594 0 1701
intro 12626
mp 14057 1701 14072
imp 310 12618
spec 204 0 1701
spec 14074 1 14075
mp 310 14076 1701
subst 1710 1 0 1701 1900
mp 12617 14077 14078
intro 14079
dne 14080
intro 14081
mp 14067 14073 14082
intro 14083
mp 14070 14071 14084
intro 14085
mp 596 1701 14086
intro 14087
mp 207 14055 14088
intro 14089
dne 14090
gen 14091
gen 14092
mp 598 13995 14093
intro 14094
spec 14074 17 14075
imp 201 310
imp 11279 14097
spec 11216 208 11217
spec 14098 17 14099
spec 13432 1 13433
mp 112 14101 8546
mp 316 14100 14102
mp 344 1701 12634
intro 14104
dne 14105
mp 340 14103 14106
mp 360 14096 14107
subst 258 17 0 1701 2446
mp 12611 14108 14109
intro 14110
dne 14111
intro 14112
mp 566 1701 14113
spec 577 1 1701
mp 345 14115 1701
intro 14116
intro 14117
mp 580 14114 14118
intro 14119
intro 14120
gen 14121
gen 14122
gen 14123
gen 14124
mp 588 14095 14125
intro 14126
+ 127 69
+ 0 70
= 14128 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
all 14134
imp 14135 89
spec 466 1 1701
spec 465 5 14137
+ 142 69
= 14139 14129
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
all 14144
imp 14145 89
+ 142 70
= 14128 14147
imp 14148 89
all 14149
imp 14150 89
imp 14151 89
all 14152
imp 14153 89
+ 142 163
+ 468 269
= 14155 14156
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
all 14161
imp 14162 89
+ 468 163
+ 17 269
= 14164 14165
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
= 14155 14165
imp 14173 89
all 14174
imp 14175 89
imp 14176 89
all 14177
imp 14178 89
imp 14172 14179
imp 14163 14180
+ 468 502
= 14182 514
imp 14183 89
all 14184
imp 14185 89
imp 14186 89
all 14187
imp 14188 89
= 14182 505
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
all 14194
imp 14195 89
imp 512 14196
imp 14189 14197
all 14198
spec 500 1 1701
spec 499 5 14200
spec 14199 17 14201
spec 14181 0 14202
+ 127 70
= 14139 14204
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
= 452 14156
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
all 14216
imp 14217 89
imp 14172 14218
spec 524 1 1701
spec 523 17 14220
spec 14219 5 14221
= 70 468
imp 14223 89
all 14224
imp 14225 89
+ 468 7395
+ 17 7401
= 14227 14228
imp 14229 89
all 14230
imp 14231 89
imp 14232 89
all 14233
imp 14234 89
imp 14235 14172
imp 14226 14236
= 269 759
imp 14238 89
all 14239
imp 14240 89
+ 127 12833
+ 17 10122
= 14242 14243
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
all 14248
imp 14249 89
imp 14250 512
imp 14241 14251
all 14252
spec 534 1 1701
spec 533 127 14254
spec 14253 17 14255
spec 14237 5 14256
mp 548 1701 1701
intro 14258
intro 14259
mp 550 1701 14260
intro 14261
dne 14262
mp 255 1701 1701
intro 14264
intro 14265
mp 547 14263 14266
intro 14267
dne 14268
mp 255 14257 14269
mp 479 14270 1701
mp 14211 14222 14271
mp 14154 14203 14272
spec 537 1 1701
spec 536 17 14274
mp 411 1701 1701
intro 14276
intro 14277
mp 550 1701 14278
intro 14279
dne 14280
mp 411 14275 14281
mp 14146 14273 14282
mp 14136 14138 14283
mp 295 1701 14284
mp 255 1701 14269
imp 763 411
imp 542 14287
all 14288
imp 14289 89
imp 14226 14290
imp 14291 89
imp 14292 89
imp 11917 14293
mp 14292 1701 1701
intro 14295
intro 14296
mp 14294 1701 14297
intro 14298
dne 14299
mp 14289 1701 1701
intro 14301
intro 14302
mp 14291 14300 14303
intro 14304
dne 14305
spec 14288 1 14306
+ 468 69
= 14308 14129
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
all 14313
imp 14314 89
spec 465 127 14137
= 14308 14147
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
all 14321
imp 14322 89
+ 759 163
= 14324 14156
imp 14325 89
all 14326
imp 14327 89
imp 14328 89
all 14329
imp 14330 89
= 14324 14165
imp 14332 89
all 14333
imp 14334 89
imp 14335 89
all 14336
imp 14337 89
imp 14172 14338
imp 14331 14339
+ 1089 502
= 14341 514
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
= 14341 505
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
all 14353
imp 14354 89
imp 512 14355
imp 14348 14356
all 14357
spec 499 127 14200
spec 14358 17 14359
spec 14340 0 14360
+ 468 70
= 14139 14362
imp 14363 89
all 14364
imp 14365 89
imp 14366 89
all 14367
imp 14368 89
spec 14219 127 14221
= 70 759
imp 14371 89
all 14372
imp 14373 89
= 12834 14243
imp 14375 89
all 14376
imp 14377 89
imp 14378 89
all 14379
imp 14380 89
imp 14381 14172
imp 14374 14382
= 269 1089
imp 14384 89
all 14385
imp 14386 89
+ 127 10133
+ 17 10155
= 14388 14389
imp 14390 89
all 14391
imp 14392 89
imp 14393 89
all 14394
imp 14395 89
imp 14396 512
imp 14387 14397
all 14398
spec 533 142 14254
spec 14399 17 14400
spec 14383 127 14401
mp 542 14402 1701
+ 142 7401
= 14227 14404
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
+ 759 12833
= 14412 14243
imp 14413 89
all 14414
imp 14415 89
imp 14416 89
all 14417
imp 14418 89
+ 17 12833
+ 759 10122
= 14420 14421
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
all 14426
imp 14427 89
imp 14419 14428
+ 17 10133
= 14430 12855
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
all 14435
imp 14436 89
imp 14396 14437
all 14438
spec 524 142 1701
spec 14439 127 14440
spec 14429 17 14441
mp 14411 14442 1701
mp 12830 14403 14443
mp 14369 14370 14444
mp 14323 14361 14445
mp 411 14275 1701
mp 14146 14446 14447
mp 14315 14316 14448
mp 255 14307 14449
mp 542 14450 1701
intro 14451
intro 14452
gen 14453
mp 553 14286 14454
intro 14455
mp 556 14285 14456
intro 14457
intro 14458
intro 14459
gen 14460
gen 14461
gen 14462
gen 14463
mp 565 14127 14464
intro 14465
+ 0 504
= 503 14467
imp 14468 89
all 14469
imp 14470 89
imp 14471 89
all 14472
imp 14473 89
+ 17 12986
= 14475 453
imp 14476 89
all 14477
imp 14478 89
spec 14472 0 1701
+ 5 12979
= 14481 14129
spec 14477 1 1701
= 14475 1
= 163 1
+ 0 163
= 1 14486
= 14486 1
+ 0 8895
spec 3 8895 1701
= 14486 2
refl 14129
law 14492
subst 14491 70 8895 9019 14493
subst 14488 14489 8895 14490 14494
subst 14487 14129 8895 14495 14493
subst 14485 8895 14129 14496 9019
subst 11903 70 5 1701 11905
subst 645 70 14129 14497 14498
= 14475 25
refl 14481
law 14501
subst 14500 12979 0 12992 14502
subst 14484 9509 5 9515 14503
subst 14484 5 14129 14499 14504
mp 14482 14483 14505
intro 14506
mp 14479 14480 14507
intro 14508
mp 14474 1701 14509
intro 14510
gen 14511
mp 463 1701 14512
intro 14513
dne 14514
intro 14515
gen 14516
gen 14517
mp 538 14466 14518
intro 14519
+ 127 7401
= 12822 14521
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
all 14526
imp 14527 89
+ 142 10122
= 12834 14529
imp 14530 89
all 14531
imp 14532 89
imp 14533 89
all 14534
imp 14535 89
+ 759 10133
+ 468 10155
= 14537 14538
imp 14539 89
all 14540
imp 14541 89
imp 14542 89
all 14543
imp 14544 89
* 1089 571
+ 468 14546
= 14547 14529
imp 14548 89
all 14549
imp 14550 89
spec 14543 69 1701
* 759 69
+ 142 14553
* 759 70
+ 127 14555
= 14554 14556
spec 14549 70 1701
= 14547 1
* 12155 5
+ 142 14560
* 1089 127
* 14562 17
+ 468 14563
= 14564 1
+ 468 12155
= 14566 1
= 12822 1
+ 127 12156
* 14562 5
+ 142 14570
= 14571 1
* 1 2437
+ 14573 127
* 1089 163
+ 142 14575
= 1 14576
= 14576 1
+ 127 14573
spec 7315 14573 7316
= 14576 143
= 14575 1
* 759 8895
* 1089 3379
= 14584 1
* 1 12155
* 5 14562
= 14587 59
spec 10123 17 10124
refl 14586
law 14590
subst 14588 12155 2437 14589 14591
* 2256 17
* 1317 1
* 5 10122
= 14594 14595
spec 85 759 7418
spec 14596 17 14597
* 7401 17
* 12833 127
= 14600 1625
spec 10123 1 10124
refl 14599
law 14603
subst 14601 7401 2256 14602 14604
= 1 14600
* 12833 1
* 1089 59
= 14607 14608
spec 10137 1 10138
spec 14609 17 14610
subst 14606 14599 14583 14611 14604
subst 14585 14599 14593 14605 14612
subst 14585 14593 14586 14598 14613
subst 14585 14586 14573 14592 14614
= 14575 10122
refl 14555
law 14617
subst 14616 70 8895 9019 14618
subst 14582 14583 14573 14615 14619
refl 14556
law 14621
subst 14581 14555 14573 14620 14622
subst 14578 14579 14574 14580 14623
subst 14577 14556 14574 14624 14622
= 14571 143
= 14570 1
* 2437 1
* 7271 5
= 14629 1
* 17 2256
* 127 1317
= 14632 1
* 8895 759
spec 9011 759 9012
* 70 759
* 163 1089
= 14637 2421
refl 14636
law 14639
subst 14638 70 8895 9019 14640
= 1 14637
spec 8994 759 9024
subst 14642 14636 14631 14643 14640
subst 14633 14636 14634 14641 14644
subst 14633 14634 14573 14635 14645
* 17 7401
* 127 12833
= 14648 269
refl 14647
law 14650
subst 14649 7401 2256 14602 14651
* 7271 1
* 127 10122
= 14653 14654
spec 7797 759 7798
spec 14655 1 14656
subst 14630 14647 14631 14652 14657
subst 14630 14631 14573 14646 14658
= 14570 64
refl 12156
law 14661
subst 14660 12155 2437 14589 14662
subst 14627 14628 14573 14659 14663
refl 14569
law 14665
subst 14626 12156 14573 14664 14666
subst 14572 14579 14574 14580 14667
subst 14572 14574 14556 14625 14668
+ 142 64
= 12822 14670
= 1 14562
refl 12155
law 14673
subst 14672 12155 468 1701 14674
refl 472
law 14676
subst 14671 468 12155 14675 14677
subst 14568 14569 14556 14669 14678
subst 14567 472 14556 14679 1701
+ 468 8895
= 14564 14681
refl 14561
law 14683
subst 14682 12155 468 1701 14684
subst 14565 470 14556 14680 14685
* 5 2437
+ 14687 142
= 1 14564
+ 142 14687
spec 7091 14687 7092
= 14564 4697
= 14563 1
* 2437 5
* 7271 17
= 14695 1
* 17 1505
* 127 6828
= 14698 1
* 1750 759
spec 9033 759 9034
* 69 759
* 571 1089
= 14703 2421
refl 14702
law 14705
subst 14704 69 1750 9166 14706
= 1 14703
spec 9307 759 9308
subst 14708 14702 14697 14709 14706
subst 14699 14702 14700 14707 14710
subst 14699 14700 14687 14701 14711
* 17 7395
* 1089 17
* 127 14714
= 14715 269
spec 10123 5 10124
refl 14713
law 14718
subst 14716 7395 1505 14717 14719
spec 14655 5 14656
subst 14696 14713 14697 14720 14721
subst 14696 14697 14687 14712 14722
= 14563 8895
refl 14560
law 14725
subst 14724 12155 2437 14589 14726
subst 14693 14694 14687 14723 14727
subst 14692 14560 14687 14728 14684
subst 14565 14690 14688 14691 14729
subst 14689 14561 14688 14730 14684
= 14547 4697
= 14546 1
* 759 1750
* 1089 783
= 14735 1
* 5 12155
* 17 14562
= 14738 70
refl 14737
law 14740
subst 14739 12155 2437 14589 14741
* 1505 17
* 6828 1
* 17 10122
= 14744 14745
spec 8995 759 8996
spec 14746 17 14747
* 7395 17
* 14714 127
= 14750 1625
refl 14749
law 14752
subst 14751 7395 1505 14717 14753
= 1 14750
* 14714 1
* 1089 70
= 14756 14757
spec 10137 5 10138
spec 14758 17 14759
subst 14755 14749 14734 14760 14753
subst 14736 14749 14743 14754 14761
subst 14736 14743 14737 14748 14762
subst 14736 14737 14687 14742 14763
= 14546 10122
refl 14553
law 14766
subst 14765 69 1750 9166 14767
subst 14733 14734 14687 14764 14768
refl 14554
law 14770
subst 14732 14553 14687 14769 14771
subst 14559 14690 14688 14691 14772
subst 14559 14688 14561 14731 14773
subst 14559 14561 14556 14686 14774
mp 14557 14558 14775
intro 14776
mp 14551 14552 14777
intro 14778
mp 14545 1701 14779
intro 14780
gen 14781
mp 475 1701 14782
intro 14783
dne 14784
mp 14536 1701 14785
intro 14786
gen 14787
mp 478 1701 14788
intro 14789
dne 14790
mp 14528 1701 14791
intro 14792
gen 14793
mp 528 1701 14794
intro 14795
dne 14796
intro 14797
intro 14798
gen 14799
gen 14800
gen 14801
gen 14802
mp 535 14520 14803
intro 14804
spec 12828 1 1701
= 505 503
spec 12816 5 1701
+ 142 11442
= 1 14809
refl 503
law 14811
subst 14810 503 505 1701 14812
mp 14807 14808 14813
intro 14814
mp 12818 14806 14815
intro 14816
mp 12830 1701 14817
intro 14818
gen 14819
mp 508 1701 14820
intro 14821
dne 14822
mp 12821 1701 14823
intro 14824
gen 14825
mp 511 1701 14826
intro 14827
dne 14828
intro 14829
gen 14830
gen 14831
gen 14832
mp 525 14805 14833
intro 14834
= 14227 14521
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
= 14412 14529
imp 14843 89
all 14844
imp 14845 89
imp 14846 89
all 14847
imp 14848 89
+ 1089 10133
= 14850 14538
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
all 14855
imp 14856 89
* 1267 5
+ 1234 14858
* 1267 1
+ 759 14860
= 14859 14861
imp 14862 89
all 14863
imp 14864 89
imp 14865 89
all 14866
imp 14867 89
* 1234 148
+ 1089 14869
= 14870 14538
imp 14871 89
all 14872
imp 14873 89
spec 14866 150 1701
* 1089 150
+ 759 14876
* 1089 25
+ 142 14878
= 14877 14879
spec 14872 25 1701
= 14870 1
+ 759 14562
+ 14883 12833
* 1234 142
+ 1089 14885
* 1234 17
+ 14886 14887
= 14888 1
+ 468 14714
+ 14890 12833
+ 759 13305
+ 14892 14887
= 14893 1
+ 12834 14714
+ 759 14887
+ 14896 13305
= 14897 1
+ 14529 14714
+ 468 10133
+ 14900 13305
= 14901 1
+ 6828 142
+ 2421 14903
* 1234 150
+ 468 14905
= 1 14906
= 14906 1
+ 2421 6828
+ 142 14909
* 127 1234
+ 1579 14911
+ 468 14912
= 14913 1
+ 142 6828
+ 2421 14915
+ 468 14911
+ 1579 14917
+ 1579 1
= 14918 14919
spec 7091 6828 7092
refl 14916
law 14922
subst 14920 14915 14903 14921 14923
+ 468 14919
+ 1579 4697
= 14925 14926
+ 759 8
+ 5 4709
= 14928 14929
all 14930
spec 34 142 1701
spec 14931 2421 14932
spec 14927 6828 14933
subst 14914 14916 14904 14924 14934
= 14906 4697
= 14905 1
* 1089 42
+ 5 127
* 1234 14939
= 14940 1
+ 10122 14714
+ 10133 13305
= 14943 1
+ 2421 14714
+ 1579 13305
= 14946 14919
= 10155 3840
spec 66 1089 1701
spec 14948 17 14949
refl 14945
law 14951
subst 14947 14714 6828 14950 14952
+ 1 13305
= 14943 14954
spec 14948 1 14949
refl 14942
law 14957
subst 14955 10122 2421 14956 14958
subst 14944 14945 14909 14953 14959
* 1234 8
+ 10133 10155
= 14961 14962
* 1267 8
+ 14858 14860
= 14964 14965
all 14966
spec 74 1089 1701
spec 14967 1 14968
spec 14963 17 14969
subst 14941 14942 14909 14960 14970
= 14905 10155
spec 4980 1 4981
refl 14878
law 14974
subst 14972 25 42 14973 14975
subst 14937 14938 14909 14971 14976
refl 14879
law 14978
subst 14936 14878 14909 14977 14979
subst 14908 14910 14904 14935 14980
subst 14907 14879 14904 14981 14979
+ 2421 142
+ 14983 6828
+ 1579 468
+ 14985 14911
= 14986 1
+ 14985 1
= 14988 14926
* 17 1267
+ 14990 5
+ 14991 1
+ 14990 8
= 14992 14993
all 14994
spec 23 2421 1701
spec 14995 142 14996
spec 14989 6828 14997
subst 14987 14916 14904 14924 14998
+ 14983 14714
+ 14985 13305
= 15001 14988
refl 15000
law 15003
subst 15002 14714 6828 14950 15004
= 14901 14954
= 14900 1
+ 142 2421
spec 7091 2421 7092
= 14900 4697
refl 14529
law 15011
subst 15010 10122 2421 14956 15012
subst 15007 15008 14983 15009 15013
refl 14899
law 15015
subst 15006 14529 14983 15014 15016
subst 14902 15000 14984 15005 15017
subst 14902 14984 14904 14999 15018
subst 14902 14904 14879 14982 15019
= 14897 14954
refl 14895
law 15022
subst 15021 12834 14529 1701 15023
subst 14898 14899 14879 15020 15024
+ 6828 468
+ 1317 15026
= 1 14897
+ 1317 468
+ 15029 6828
* 17 1234
+ 15031 759
+ 15032 14911
= 15033 1
+ 468 6828
+ 1317 15035
+ 759 14911
+ 15031 15037
+ 15031 1
= 15038 15039
spec 7022 6828 7023
refl 15036
law 15042
subst 15040 15035 15026 15041 15043
+ 15032 1
+ 15031 4709
= 15045 15046
* 127 1267
+ 15048 5
+ 15049 1
+ 15048 8
= 15050 15051
all 15052
spec 23 1317 1701
spec 15053 468 15054
spec 15047 6828 15055
subst 15034 15036 15027 15044 15056
+ 15029 14714
+ 15032 13305
= 15059 15045
refl 15058
law 15061
subst 15060 14714 6828 14950 15062
= 14896 1
+ 468 1317
spec 7022 1317 7023
= 14896 4709
spec 14948 5 14949
refl 12834
law 15069
subst 15067 12833 1317 15068 15070
subst 15064 15065 15029 15066 15071
subst 15021 12834 15029 15072 15023
subst 14898 15058 15030 15063 15073
subst 14898 15030 15027 15057 15074
subst 15028 14895 15027 15075 15023
+ 15026 1317
+ 14911 759
+ 15078 15031
= 15079 1
+ 6828 15029
+ 14911 15039
+ 14911 1
+ 15031 15083
= 15082 15084
* 142 1267
+ 15086 8
+ 15086 1
+ 5 15088
= 15087 15089
all 15090
spec 34 6828 1701
spec 15091 1317 15092
spec 15085 468 15093
+ 6828 15065
+ 759 15031
+ 14911 15096
= 15097 15083
refl 15095
law 15099
subst 15098 15065 15029 15066 15100
+ 15078 1
+ 14911 4709
= 15102 15103
+ 15086 5
+ 15105 1
= 15106 15087
all 15107
spec 23 6828 1701
spec 15108 468 15109
spec 15104 1317 15110
subst 15080 15095 15081 15101 15111
subst 15080 15081 15027 15094 15112
+ 15026 12833
+ 15078 14887
= 15115 15102
refl 15114
law 15117
subst 15116 12833 1317 15068 15118
+ 1 14887
= 14893 15120
= 14892 1
= 14892 4709
refl 14890
law 15124
subst 15123 14714 6828 14950 15125
subst 15122 15035 15026 15041 15126
refl 14891
law 15128
subst 15121 14890 15026 15127 15129
subst 14894 15114 15077 15119 15130
subst 14894 15077 15027 15113 15131
subst 14894 15027 14895 15076 15132
subst 14894 14895 14879 15025 15133
= 14888 15120
refl 14884
law 15136
subst 15135 14883 14890 1701 15137
subst 14889 14891 14879 15134 15138
+ 7271 759
+ 1317 15140
= 1 14888
+ 15140 1317
* 142 1234
+ 15144 1089
+ 15145 15031
= 15146 1
+ 1317 759
+ 7271 15148
+ 15144 15039
+ 15144 1
+ 15031 15151
= 15150 15152
* 468 1267
+ 15154 8
+ 15154 1
+ 5 15156
= 15155 15157
all 15158
spec 34 7271 1701
spec 15159 1317 15160
spec 15153 759 15161
+ 759 1317
+ 7271 15163
+ 1089 15031
+ 15144 15165
= 15166 15151
+ 1 1089
= 2803 15168
spec 15 759 1701
spec 15169 1317 15170
refl 15164
law 15172
subst 15167 15163 15148 15171 15173
+ 15145 1
+ 15144 2803
= 15175 15176
+ 15154 5
+ 15178 1
= 15179 15155
all 15180
spec 23 7271 1701
spec 15181 759 15182
spec 15177 1317 15183
subst 15147 15164 15149 15174 15184
subst 15147 15149 15141 15162 15185
+ 15140 12833
+ 15145 14887
= 15188 15175
refl 15187
law 15190
subst 15189 12833 1317 15068 15191
= 14886 1
+ 759 7271
spec 15169 7271 15170
= 14886 2803
spec 14948 127 14949
refl 14883
law 15198
subst 15196 14562 7271 15197 15199
subst 15193 15194 15140 15195 15200
subst 15135 14883 15140 15201 15137
subst 14889 15187 15143 15192 15202
subst 14889 15143 15141 15186 15203
subst 15142 14884 15141 15204 15137
+ 1317 7271
+ 759 15206
+ 15031 15144
+ 1089 15208
= 15209 1
+ 1317 15194
+ 1089 15144
+ 15031 15212
= 15213 15039
refl 15211
law 15215
subst 15214 15194 15140 15195 15216
+ 1089 15039
+ 15031 2803
= 15218 15219
+ 1234 8
+ 5 2812
= 15221 15222
all 15223
spec 34 759 1701
spec 15224 1317 15225
spec 15220 7271 15226
subst 15210 15211 15141 15217 15227
= 14870 2803
= 14869 1
* 1089 14939
+ 17 142
* 1234 15232
= 15233 1
+ 12833 14562
+ 14887 14885
= 15236 1
+ 1317 14562
+ 15031 14885
= 15239 15039
refl 15238
law 15241
subst 15240 14562 7271 15197 15242
+ 1 14885
= 15236 15244
refl 15235
law 15246
subst 15245 12833 1317 15068 15247
subst 15237 15238 15206 15243 15248
* 1234 25
+ 14887 10155
= 15250 15251
spec 14967 5 14968
spec 15252 127 15253
subst 15234 15235 15206 15249 15254
= 14869 10155
spec 7315 5 7316
refl 14876
law 15258
subst 15256 150 14939 15257 15259
subst 15230 15231 15206 15255 15260
refl 14877
law 15262
subst 15229 14876 15206 15261 15263
subst 14882 15207 15141 15228 15264
subst 14882 15141 14884 15205 15265
subst 14882 14884 14879 15139 15266
mp 14880 14881 15267
intro 15268
mp 14874 14875 15269
intro 15270
mp 14868 1701 15271
intro 15272
gen 15273
mp 14532 1701 15274
intro 15275
dne 15276
mp 14857 1701 15277
intro 15278
gen 15279
mp 14535 1701 15280
intro 15281
dne 15282
mp 14849 1701 15283
intro 15284
gen 15285
mp 475 1701 15286
intro 15287
dne 15288
mp 14842 1701 15289
intro 15290
gen 15291
mp 478 1701 15292
intro 15293
dne 15294
intro 15295
intro 15296
gen 15297
gen 15298
gen 15299
gen 15300
mp 501 14835 15301
intro 15302
+ 127 161
= 504 15304
imp 15305 89
all 15306
imp 15307 89
= 504 161
imp 15309 89
all 15310
imp 15311 89
= 471 4781
imp 15313 89
all 15314
imp 15315 89
= 471 142
imp 15317 89
all 15318
imp 15319 89
imp 15316 15320
imp 11625 15321
= 7401 5
imp 15323 89
all 15324
imp 15325 89
= 7401 18
imp 15327 89
all 15328
imp 15329 89
= 7401 17
imp 15331 89
all 15332
imp 15333 89
imp 15330 15334
imp 15326 15335
all 15336
spec 450 127 1701
spec 15337 17 15338
spec 15322 163 15339
= 163 163
spec 15310 5 1701
refl 163
law 15343
mp 15341 15342 15344
intro 15345
mp 15312 15340 15346
= 269 452
spec 15306 1 1701
= 502 1
= 1 15304
refl 452
law 15352
subst 15351 452 453 1701 15353
+ 0 502
= 1 15355
= 15355 1
+ 0 1625
spec 3 1625 1701
= 15355 2
refl 453
law 15361
subst 15360 269 1625 8448 15362
subst 15357 15358 1625 15359 15363
subst 15356 453 1625 15364 15362
subst 15350 1625 453 15365 8448
subst 15350 453 452 15354 15366
mp 15348 15349 15367
intro 15368
mp 15308 15347 15369
mp 529 1701 15370
intro 15371
gen 15372
mp 456 1701 15373
intro 15374
dne 15375
mp 273 1701 15376
intro 15377
gen 15378
mp 459 1701 15379
intro 15380
dne 15381
intro 15382
gen 15383
gen 15384
mp 467 15303 15385
intro 15386
= 269 6869
imp 15388 89
all 15389
imp 15390 89
= 504 18
imp 15392 89
all 15393
imp 15394 89
imp 15395 11609
imp 11554 15396
= 471 18
imp 15398 89
all 15399
imp 15400 89
imp 15401 11625
imp 11578 15402
all 15403
spec 445 17 1701
spec 15404 1 15405
spec 15397 5 15406
mp 441 15407 1701
subst 11609 8 13 7126 1701
mp 15391 15408 15409
intro 15410
intro 15411
gen 15412
gen 15413
gen 15414
mp 451 15387 15415
intro 15416
+ 127 17
= 504 15418
imp 15419 89
all 15420
+ 142 127
+ 15422 1
= 15423 142
imp 15424 89
all 15425
imp 15426 89
spec 102 142 1701
subst 15326 0 17 14109 15428
intro 15429
= 128 0
imp 15431 89
all 15432
imp 15433 89
spec 290 17 1701
+ 127 142
+ 15436 1
+ 0 142
= 15437 15438
imp 15439 89
all 15440
imp 15441 89
+ 0 5
= 7630 15443
imp 15444 89
all 15445
imp 15446 89
= 143 0
imp 15448 89
all 15449
imp 15450 89
imp 15447 15451
+ 1054 1
= 15453 18
imp 15454 89
all 15455
imp 15456 89
imp 15457 4969
all 15458
spec 181 17 1701
spec 15459 0 15460
spec 15452 127 15461
= 15423 15438
imp 15463 89
all 15464
imp 15465 89
= 15437 15422
imp 15467 89
all 15468
imp 15469 89
+ 142 468
+ 15471 1
+ 468 142
= 15472 15473
imp 15474 89
all 15475
imp 15476 89
+ 15473 1
= 15478 5
imp 15479 89
all 15480
imp 15481 89
= 15472 5
imp 15483 89
all 15484
imp 15485 89
imp 15482 15486
imp 15477 15487
+ 0 127
+ 468 759
+ 15490 1
= 15491 17
imp 15492 89
all 15493
imp 15494 89
= 15491 5
imp 15496 89
all 15497
imp 15498 89
imp 123 15499
imp 15495 15500
all 15501
+ 17 127
spec 140 15503 1701
spec 15502 15418 15504
spec 15488 15489 15505
= 15503 15418
= 15436 1
imp 15508 15486
spec 125 15503 1701
spec 15509 15418 15510
= 1 15422
spec 7315 17 7316
refl 15418
law 15514
subst 15512 15418 15503 15513 15515
mp 15507 15511 15516
mp 15470 15506 15517
= 143 15438
imp 15519 89
all 15520
imp 15521 89
= 15478 468
imp 15523 89
all 15524
imp 15525 89
imp 4701 15482
imp 15526 15527
+ 759 468
+ 15529 1
= 15530 17
imp 15531 89
all 15532
imp 15533 89
= 15530 5
imp 15535 89
all 15536
imp 15537 89
imp 123 15538
imp 15534 15539
all 15540
spec 140 15418 1701
spec 15541 127 15542
spec 15528 15489 15543
mp 15427 15544 1701
= 127 15489
spec 6411 15489 6412
= 1 15438
spec 3 127 1701
refl 15489
law 15550
subst 15548 15489 127 15549 15551
mp 15546 15547 15552
mp 15522 15545 15553
mp 15466 15518 15554
mp 15442 15462 15555
mp 15434 15435 15556
mp 355 15430 15557
intro 15558
= 13248 142
imp 15560 89
all 15561
imp 15562 89
= 15423 469
imp 15564 89
all 15565
imp 15566 89
= 15478 12155
imp 15568 89
all 15569
imp 15570 89
+ 12155 1
= 15572 5
imp 15573 89
all 15574
imp 15575 89
imp 15576 15482
imp 15571 15577
spec 15541 504 15542
spec 15578 127 15579
= 15418 504
= 15422 1
imp 15582 15482
spec 125 15418 1701
spec 15583 504 15584
= 1 469
refl 504
law 15587
subst 15586 504 15418 1701 15588
mp 15581 15585 15589
mp 15567 15580 15590
= 11443 142
imp 15592 89
all 15593
imp 15594 89
= 13248 11442
imp 15596 89
all 15597
imp 15598 89
* 759 127
= 15572 15600
imp 15601 89
all 15602
imp 15603 89
+ 15600 1
= 15605 5
imp 15606 89
all 15607
imp 15608 89
imp 15609 15576
imp 15604 15610
+ 14562 1
= 15612 17
imp 15613 89
all 15614
imp 15615 89
= 15612 5
imp 15617 89
all 15618
imp 15619 89
imp 123 15620
imp 15616 15621
all 15622
spec 140 504 1701
spec 15623 502 15624
spec 15611 127 15625
= 4697 468
imp 15627 89
all 15628
imp 15629 89
= 4709 759
imp 15631 89
all 15632
imp 15633 89
= 15572 7395
imp 15635 89
all 15636
imp 15637 89
imp 123 15638
imp 15634 15639
= 2803 1089
imp 15641 89
all 15642
imp 15643 89
+ 14714 1
= 15645 12833
imp 15646 89
all 15647
imp 15648 89
imp 123 15649
imp 15644 15650
all 15651
= 2812 127
imp 15653 89
all 15654
imp 15655 89
+ 14887 1
= 15657 163
imp 15658 89
all 15659
imp 15660 89
imp 123 15661
imp 15656 15662
all 15663
all 15664
spec 172 142 1701
spec 15665 142 15666
spec 15652 1 15667
spec 15640 5 15668
spec 107 142 1701
mp 15630 15669 15670
mp 219 15671 13983
mp 15599 15626 15672
= 502 127
= 11442 1
imp 15675 15609
spec 125 502 1701
spec 15676 127 15677
mp 15674 15678 1701
mp 15595 15673 15679
mp 15563 15591 15680
mp 15427 15559 15681
mp 12461 1701 15682
intro 15683
= 7401 142
imp 15685 89
all 15686
imp 15687 89
spec 15686 1 1701
= 12814 15422
= 7408 6024
= 7395 142
imp 15691 15692
+ 1 14714
= 15694 13
= 14714 5
imp 15695 15696
all 15697
spec 46 471 1701
spec 15698 127 15699
spec 15693 142 15700
= 14227 1
+ 11442 471
+ 15600 7395
= 15704 1
* 468 25
* 759 150
= 15707 1
= 15707 7401
refl 15706
law 15710
subst 15709 25 5 1701 15711
subst 15708 469 15422 1701 15712
= 1 15707
* 759 128
+ 15600 7401
= 15715 15716
* 1089 8
+ 12833 10122
= 15718 15719
all 15720
spec 74 468 1701
spec 15721 17 15722
spec 15717 1 15723
subst 15714 15706 15703 15724 15711
subst 15705 15706 15422 15713 15725
= 14227 7408
= 1 15600
refl 11442
law 15729
subst 15728 11442 142 1701 15730
refl 12814
law 15732
subst 15727 142 11442 15731 15733
subst 15702 15703 15422 15726 15734
mp 15690 15701 15735
mp 12458 15689 15736
intro 15737
mp 15688 1701 15738
intro 15739
gen 15740
mp 122 1701 15741
intro 15742
dne 15743
mp 12461 1701 15744
intro 15745
mp 215 15684 15746
intro 15747
dne 15748
mp 12461 1701 15749
intro 15750
gen 15751
mp 15421 1701 15752
intro 15753
dne 15754
mp 11554 1701 15755
intro 15756
gen 15757
mp 272 1701 15758
intro 15759
dne 15760
intro 15761
intro 15762
gen 15763
gen 15764
gen 15765
mp 446 15417 15766
intro 15767
mp 417 1701 1701
intro 15769
intro 15770
mp 419 1701 15771
intro 15772
dne 15773
mp 295 1701 1701
intro 15775
intro 15776
mp 416 15774 15777
intro 15778
dne 15779
mp 295 1701 15780
mp 419 1701 14278
intro 15782
dne 15783
mp 411 1701 15784
imp 255 411
imp 542 15786
all 15787
imp 15788 89
imp 11291 15789
imp 15790 89
imp 15791 89
imp 11917 15792
mp 15791 1701 1701
intro 15794
intro 15795
mp 15793 1701 15796
intro 15797
dne 15798
mp 15788 1701 1701
intro 15800
intro 15801
mp 15790 15799 15802
intro 15803
dne 15804
spec 15787 1 15805
mp 255 15806 1701
mp 411 15807 1701
intro 15808
intro 15809
gen 15810
mp 423 15785 15811
intro 15812
mp 426 15781 15813
intro 15814
intro 15815
gen 15816
gen 15817
gen 15818
mp 433 15768 15819
intro 15820
+ 9506 1
= 15822 9504
imp 15823 89
all 15824
imp 15825 89
= 7630 18
imp 15827 89
all 15828
imp 15829 89
imp 15830 6371
all 15831
spec 181 5 1701
spec 15832 1 15833
spec 179 51 15834
= 184 9504
imp 15836 89
all 15837
imp 15838 89
= 15822 183
imp 15840 89
all 15841
imp 15842 89
+ 7913 1
= 15844 318
imp 15845 89
all 15846
imp 15847 89
= 15844 5
imp 15849 89
all 15850
imp 15851 89
imp 2820 15852
imp 15848 15853
+ 7090 1
= 15855 17
imp 15856 89
all 15857
imp 15858 89
= 15855 5
imp 15860 89
all 15861
imp 15862 89
imp 123 15863
imp 15859 15864
all 15865
spec 140 9504 1701
spec 15866 6 15867
spec 15854 3459 15868
= 9504 6
imp 9508 15852
spec 125 9504 1701
spec 15871 6 15872
refl 6
law 15874
subst 11286 6 7078 9525 15875
subst 9508 7078 6 15876 9505
mp 15870 15873 15877
mp 15843 15869 15878
= 7 9504
imp 15880 89
all 15881
imp 15882 89
imp 201 2820
imp 13471 15884
spec 2833 208 2834
spec 15885 3459 15886
mp 188 15887 1701
= 208 3459
imp 9535 201
spec 125 208 1701
spec 15890 3459 15891
subst 9538 3459 306 9537 9551
subst 9535 306 3459 15893 9553
mp 15889 15892 15894
mp 15883 15888 15895
mp 15839 15879 15896
mp 15826 15835 15897
intro 15898
gen 15899
gen 15900
mp 407 15821 15901
intro 15902
imp 372 89
all 15904
imp 15905 89
imp 13035 89
all 15907
imp 15908 89
spec 15907 1 1701
imp 576 13035
imp 643 13061
all 15912
imp 13154 13087
all 15914
all 15915
spec 376 127 1701
spec 15916 17 15917
spec 15913 5 15918
spec 15911 1 15919
mp 345 15920 1701
mp 372 15910 15921
intro 15922
mp 15909 1701 15923
intro 15924
gen 15925
mp 347 1701 15926
intro 15927
dne 15928
mp 15906 1701 15929
intro 15930
gen 15931
mp 350 14015 15932
intro 15933
dne 15934
mp 402 1701 15935
intro 15936
= 5 5
imp 206 15938
+ 59 17
= 15940 17
imp 15941 89
all 15942
imp 15943 89
imp 15944 89
imp 201 15945
imp 15946 89
imp 310 15947
imp 15948 89
imp 15939 15949
imp 15950 89
spec 400 5 1701
intro 4124
mp 15939 1701 15953
mp 15948 15954 14082
intro 15955
mp 15951 15952 15956
intro 15957
mp 402 1701 15958
intro 15959
mp 207 15937 15960
intro 15961
dne 15962
gen 15963
gen 15964
mp 404 15903 15965
intro 15966
mp 356 1701 14113
mp 340 1701 14106
spec 363 5 1701
mp 344 1701 13169
intro 15971
dne 15972
mp 342 15970 15973
intro 15974
mp 365 15969 15975
intro 15976
intro 15977
mp 369 15968 15978
intro 15979
intro 15980
gen 15981
gen 15982
gen 15983
gen 15984
mp 377 15967 15985
intro 15986
imp 12946 89
all 15988
imp 15989 89
imp 12959 89
all 15991
imp 15992 89
= 7 183
imp 15994 89
all 15995
imp 15996 89
+ 10290 5
= 15998 142
imp 15999 89
all 16000
imp 16001 89
imp 16002 89
imp 15997 16003
imp 16004 89
imp 16005 89
all 16006
spec 335 1 1701
spec 334 17 16008
+ 9617 1
= 16010 468
imp 16011 89
imp 8564 16012
imp 16013 89
imp 16014 89
all 16015
imp 16016 89
imp 16017 89
all 16018
imp 16019 89
+ 609 1
= 16021 759
imp 16022 89
imp 8655 16023
imp 16024 89
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
imp 16030 89
spec 16029 1 1701
imp 1131 16000
imp 16033 89
spec 16015 5 1701
mp 15999 6213 1701
intro 16036
mp 16034 16035 16037
intro 16038
mp 16017 16032 16039
intro 16040
mp 16031 1701 16041
intro 16042
gen 16043
mp 16001 1701 16044
intro 16045
dne 16046
intro 16047
mp 16002 1701 1701
intro 16049
intro 16050
mp 16004 1701 16051
intro 16052
dne 16053
mp 16002 16048 16054
intro 16055
mp 15997 1701 1701
intro 16057
intro 16058
mp 16004 1701 16059
intro 16060
dne 16061
mp 15997 16056 16062
intro 16063
mp 16005 16064 1701
mp 16020 1701 16065
intro 16066
gen 16067
mp 16007 16009 16068
intro 16069
dne 16070
subst 15993 208 5 10306 16071
mp 15990 1701 16072
intro 16073
gen 16074
mp 211 10289 16075
intro 16076
dne 16077
intro 16078
gen 16079
gen 16080
mp 354 15987 16081
intro 16082
= 324 183
imp 16084 89
all 16085
imp 16086 89
imp 16087 89
imp 322 16088
imp 16089 89
imp 16090 89
all 16091
imp 16092 89
imp 334 16093
all 16094
= 15998 0
imp 16096 89
all 16097
imp 16098 89
imp 16099 89
imp 15997 16100
imp 16101 89
imp 16102 89
all 16103
imp 16104 89
ind 334
+ 58 0
= 16107 0
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 316 16112
imp 16113 89
spec 16103 0 1701
* 208 0
+ 16116 0
= 16117 0
spec 16109 0 1701
* 6 0
+ 16120 0
= 16121 1
mul0 208
law 16123
add0 16116
law 16125
subst 16122 16116 0 16124 16126
mp 16118 16119 16127
intro 16128
mp 16111 11208 16129
intro 16130
mp 16114 16115 16131
intro 16132
mp 16105 16106 16133
+ 612 5
= 16135 318
imp 16136 89
all 16137
imp 16138 89
imp 16139 89
imp 8564 16140
imp 16141 89
imp 16142 89
all 16143
imp 16144 89
mp 328 1701 1701
intro 16146
intro 16147
mp 330 1701 16148
intro 16149
dne 16150
+ 6039 5
= 16152 602
imp 16153 89
all 16154
imp 16155 89
imp 16156 89
imp 8655 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
= 6 318
imp 16163 89
= 3798 602
imp 16165 89
all 16166
imp 16167 89
+ 612 183
= 16169 318
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 16168 16174
imp 16175 89
spec 16160 6 1701
imp 9503 89
= 3803 5
imp 16179 89
all 16180
imp 16181 89
imp 16178 16182
imp 2820 16183
spec 225 6 1701
spec 16184 318 16185
mp 5182 16186 1701
mp 16164 16187 1701
mp 16168 1701 16188
+ 323 6
= 16190 183
spec 16171 1 1701
+ 609 183
= 16193 1
s 324
s 6022
= 16196 208
refl 16195
law 16198
subst 16197 324 17 1701 16199
addS 323 5
law 16201
subst 16194 16195 183 16200 16202
mp 16191 16192 16203
intro 16204
mp 16173 16189 16205
intro 16206
mp 16176 16177 16207
intro 16208
mp 16162 1701 16209
intro 16210
+ 612 0
= 16212 318
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 6432 16217
imp 16218 89
spec 16160 0 1701
spec 316 127 1701
mp 6432 1701 16221
* 318 208
+ 16223 0
= 16224 183
spec 16214 208 1701
+ 13883 0
= 16227 1
+ 323 318
= 13728 1
+ 64 1
+ 64 183
= 16231 16232
= 1 602
subst 11286 6 318 1701 15875
refl 318
law 16236
subst 16234 318 6 16235 16237
+ 58 6
refl 16239
law 16240
subst 16233 6 318 16238 16241
subst 16230 16190 183 16203 16242
mulS 318 1
law 16244
add0 16223
law 16246
subst 16228 16223 16229 16245 16247
subst 16228 16229 183 16243 16248
mp 16225 16226 16249
intro 16250
mp 16216 16222 16251
intro 16252
mp 16219 16220 16253
intro 16254
mp 16162 1701 16255
intro 16256
mp 16164 16211 16257
intro 16258
dne 16259
mp 16162 1701 16260
intro 16261
gen 16262
mp 327 16151 16263
intro 16264
dne 16265
intro 16266
mp 330 1701 6197
intro 16268
dne 16269
mp 322 16267 16270
mp 16145 1701 16271
intro 16272
gen 16273
mp 333 1701 16274
intro 16275
dne 16276
intro 16277
gen 16278
mp 16095 16134 16279
gen 16280
mp 336 16083 16281
intro 16282
gen 14102
mp 317 16283 16284
intro 16285
spec 213 1 1701
mp 207 16287 14080
intro 16288
gen 16289
mp 312 16286 16290
intro 16291
mp 102 1701 12264
spec 92 1 1701
mp 92 1701 16294
intro 1701
intro 16296
gen 16297
mp 298 16295 16298
intro 16299
mp 301 16293 16300
intro 16301
gen 16302
mp 305 16292 16303
intro 16304
spec 229 1 1701
spec 228 0 16306
mp 289 16307 1701
mp 112 16308 8546
intro 16309
gen 16310
mp 291 16305 16311
intro 16312
imp 11555 89
imp 11656 16314
imp 16315 89
= 64 127
= 0 127
spec 14074 127 14075
= 306 246
imp 16320 89
all 16321
imp 16322 89
imp 1709 310
imp 16323 16324
spec 11216 246 11217
spec 16325 127 16326
spec 117 51 1701
mp 16323 16327 16328
mp 11543 1701 1701
intro 16330
intro 16331
mp 11548 1701 16332
intro 16333
dne 16334
mp 11543 16329 16335
mp 687 16319 16336
refl 127
law 16338
subst 8733 127 0 1701 16339
mp 16318 16337 16340
intro 16341
mp 12199 12285 16342
= 127 142
* 142 208
= 12291 16345
* 468 208
= 16345 16347
= 142 468
imp 16348 16349
= 16347 236
imp 16351 6030
all 16352
spec 244 127 1701
spec 16353 142 16354
spec 16350 1 16355
= 504 471
= 6743 1
= 6743 504
subst 258 17 142 1701 2446
refl 3236
law 16361
subst 16359 142 17 16360 16362
subst 16358 571 1752 1701 16363
subst 16357 142 208 1701 16364
mp 16346 16356 16365
mp 16344 1701 16366
intro 16367
gen 16368
mp 12284 16343 16369
intro 16370
dne 16371
mp 11656 1701 16372
mp 11555 16373 1701
intro 16374
intro 16375
spec 11545 5 11713
spec 11915 1 1701
= 69 1
subst 16379 64 127 1701 8987
mp 408 16378 16380
intro 16381
mp 11917 16377 16382
mp 266 16383 1701
mp 11555 16376 16384
intro 16385
= 1750 142
* 1750 208
= 16388 16345
* 783 208
= 16390 16347
= 783 468
imp 16391 16392
* 3236 208
= 16394 236
= 3236 5
imp 16395 16396
all 16397
spec 244 1750 1701
spec 16398 142 16399
spec 16393 1 16400
= 7885 471
* 783 468
= 16403 1
* 11442 127
= 16405 1
= 16405 1625
refl 11945
law 16408
subst 16407 502 127 1701 16409
subst 16406 571 1752 1701 16410
= 1 16405
* 773 127
= 16413 1
* 17 12295
= 16415 70
refl 8291
law 16417
subst 16416 161 778 12311 16418
* 17 471
= 8308 16420
spec 8995 142 8996
spec 16421 17 16422
subst 16414 8291 7566 16419 16423
subst 16407 502 3320 12334 16409
subst 16406 8244 7566 16424 16425
subst 16412 11945 7566 16426 16409
spec 9033 142 9034
subst 16404 7566 11945 16427 16428
subst 16404 11945 1752 16411 16429
subst 16402 142 208 1701 16430
mp 16389 16401 16431
mp 16387 1701 16432
intro 16433
gen 16434
mp 12284 16343 16435
intro 16436
dne 16437
mp 16317 16386 16438
mp 16316 1701 16439
intro 16440
gen 16441
mp 272 1701 16442
intro 16443
dne 16444
intro 16445
intro 16446
intro 16447
intro 16448
intro 16449
gen 16450
gen 16451
gen 16452
mp 286 16313 16453
intro 16454
imp 132 89
= 236 235
= 235 12291
imp 16458 11656
imp 9474 16459
= 12291 236
imp 16461 644
imp 6371 16462
all 16463
spec 241 5 1701
spec 16464 17 16465
spec 16460 1 16466
imp 11243 963
spec 221 17 1701
spec 16468 5 16469
mp 16456 16470 1701
mp 721 16467 16471
* 127 6
= 1 16473
refl 235
law 16475
subst 16474 235 236 1701 16476
mp 16457 16472 16477
subst 275 5 17 16478 4124
mp 37 1701 16479
intro 16480
= 12291 235
imp 16482 2435
imp 147 16483
= 16345 236
imp 16485 13253
imp 4969 16486
all 16487
spec 241 17 1701
spec 16488 5 16489
spec 16484 1 16490
mp 132 16491 1701
mp 237 16492 1701
mp 37 1701 16493
intro 16494
mp 16456 16481 16495
intro 16496
dne 16497
intro 16498
gen 16499
gen 16500
gen 16501
mp 245 16455 16502
intro 16503
= 10752 0
= 142 143
= 1 7096
refl 7917
law 16508
subst 16507 7917 127 7921 16509
subst 16506 0 1 14078 16510
subst 2436 128 17 1701 16511
intro 16512
= 16231 0
= 7581 0
imp 16515 206
spec 233 64 1701
spec 16516 1 16517
+ 1750 5
= 16519 1
= 1 11252
mulS 1 5
law 16522
refl 10752
law 16524
subst 16521 10752 16231 16523 16525
subst 16520 10752 0 1701 16526
mp 16514 16518 16527
mp 206 16513 16528
intro 16529
+ 16473 10752
+ 16473 0
= 16531 16532
+ 1 11252
= 16534 3441
= 11252 0
imp 16535 16536
+ 1 11257
= 16538 13
= 11257 5
imp 16539 16540
all 16541
spec 46 10752 1701
spec 16542 0 16543
spec 16537 16473 16544
* 142 183
+ 16546 11252
= 16547 1
* 128 6
* 4781 183
= 16550 1
* 17 6
* 127 183
= 16553 1
+ 16546 0
= 1 16555
add0 16473
law 16557
refl 16532
law 16559
subst 16556 16532 16473 16558 16560
= 1 16546
refl 16473
law 16563
subst 16562 16473 16552 1701 16564
subst 16554 16473 16532 16561 16565
* 1 183
= 16550 16567
refl 16549
law 16569
subst 16568 128 17 1701 16570
subst 16551 16552 16532 16566 16571
+ 3379 127
+ 64 16573
+ 1 16574
= 1 16550
* 4979 7078
+ 5 142
* 16578 9488
= 16579 1
+ 1 64
+ 16581 16573
+ 9776 1
+ 5 7581
= 16583 16584
spec 22 64 6860
spec 16585 16573 16586
* 1 7078
* 127 7078
+ 16588 16589
* 5 9488
* 142 9488
+ 16591 16592
= 16593 1
+ 16581 16589
+ 9776 16592
= 16596 16583
= 16592 1
+ 127 3379
spec 7315 3379 7316
+ 7751 163
+ 11849 161
= 16602 1
+ 127 163
+ 142 161
= 16605 143
refl 16604
law 16607
subst 16606 163 3379 8293 16608
= 16602 10086
spec 53 127 1701
refl 16601
law 16612
subst 16610 7751 127 16611 16613
subst 16603 16604 16599 16609 16614
* 142 306
+ 11849 504
= 16616 16617
spec 9854 51 9855
spec 16618 5 16619
subst 16598 16601 16599 16615 16620
subst 16598 16599 16573 16600 16621
refl 16595
law 16623
subst 16597 16589 16573 16622 16624
+ 1 16592
= 16593 16626
= 16591 1
+ 52 64
+ 6911 1750
+ 1 1750
= 16630 16631
refl 16629
law 16633
subst 16632 52 1 6973 16634
spec 6980 5 6981
subst 16628 16629 16581 16635 16636
refl 16590
law 16638
subst 16627 16588 16581 16637 16639
subst 16594 16595 16582 16625 16640
* 16578 1
+ 59 504
= 16642 16643
spec 79 127 6991
spec 16644 7078 16645
subst 16580 16590 16582 16641 16646
subst 16580 16582 16575 16587 16647
* 4979 6
* 16578 183
= 16650 16642
refl 16649
law 16652
subst 16651 6 7078 9525 16653
spec 7315 1 7316
subst 16568 128 4979 16655 16570
subst 16551 16649 16577 16654 16656
subst 16551 16577 16575 16648 16657
subst 16576 16549 16575 16658 16570
+ 16573 16581
+ 778 142
+ 16661 9776
= 16662 1
+ 64 127
+ 1 16664
+ 3379 16665
+ 1750 142
+ 5 16667
+ 778 16668
= 16669 1
+ 3379 16664
+ 1 16671
+ 778 16667
+ 5 16673
= 16674 8
+ 778 7581
+ 1750 8927
= 16676 16677
spec 9978 64 9979
spec 16678 127 16679
refl 16672
law 16681
subst 16675 16671 16574 16680 16682
spec 9978 1 9979
spec 8929 16664 16684
subst 16670 16672 16575 16683 16685
+ 127 16581
+ 3379 16687
+ 142 9776
+ 778 16689
= 16690 8927
= 16689 1
+ 127 64
+ 1 16693
+ 142 1750
+ 5 16695
= 16696 8
spec 7315 64 7316
refl 16694
law 16699
subst 16697 16693 16664 16698 16700
spec 7337 64 7338
subst 16692 16694 16665 16701 16702
refl 16688
law 16704
subst 16691 16687 16665 16703 16705
+ 16661 1
+ 778 143
= 16707 16708
+ 1360 5
+ 16710 1
= 16711 9974
all 16712
spec 23 3379 1701
spec 16713 127 16714
spec 16709 16581 16715
subst 16663 16688 16666 16706 16716
subst 16663 16666 16575 16686 16717
+ 16573 10752
+ 16661 11252
= 16720 16707
= 11252 1
= 11252 59
subst 16723 6 7078 9525 16525
subst 16722 16588 16581 16637 16724
refl 16719
law 16726
subst 16721 10752 16581 16725 16727
= 16547 16534
= 16546 1
= 16546 504
subst 16731 6 7078 9525 16564
subst 16730 16589 16573 16622 16732
refl 16531
law 16734
subst 16729 16473 16573 16733 16735
subst 16548 16719 16660 16728 16736
subst 16548 16660 16575 16718 16737
subst 16548 16575 16549 16659 16738
subst 16548 16549 16532 16572 16739
mp 16533 16545 16740
mp 16505 16530 16741
mp 2435 1701 16742
intro 16743
gen 16744
mp 131 1701 16745
intro 16746
dne 16747
intro 16748
intro 16749
gen 16750
gen 16751
gen 16752
mp 242 16504 16753
intro 16754
+ 5 208
= 16756 0
= 208 0
imp 16757 16758
imp 232 16759
all 16760
= 3441 0
imp 16762 14056
ind 232
mp 16763 16764 14072
= 9 0
nz 8
law 16767
s 18
= 16769 1
+ 17 6
= 1 16771
addS 5 1
law 16773
refl 16756
law 16775
subst 16772 16756 9 16774 16776
subst 16770 16756 0 1701 16777
mp 16766 16768 16778
intro 16779
dne 16780
intro 16781
intro 16782
gen 16783
mp 16761 16765 16784
gen 16785
mp 234 16755 16786
intro 16787
spec 2833 1 2834
spec 8540 5 16789
spec 4088 1 4089
mp 123 16791 1701
mp 202 16792 1701
mp 201 16790 16793
mp 219 16794 1701
mp 3482 3483 16795
intro 16796
dne 16797
intro 16798
intro 16799
gen 16800
gen 16801
mp 230 16788 16802
intro 16803
mp 207 16287 1701
= 603 127
imp 16806 89
all 16807
imp 16808 89
spec 16807 1 1701
+ 602 5
= 16811 1
= 1 148
refl 150
law 16814
subst 16813 150 17 1701 16815
subst 258 17 150 16816 2446
= 16811 143
+ 51 4979
+ 127 208
+ 142 6
= 1 16821
= 16821 1
+ 127 306
+ 142 7078
= 16825 1
+ 51 128
+ 51 4781
= 16828 306
refl 16827
law 16830
subst 16829 128 4979 16655 16831
+ 142 306
+ 51 143
= 16833 16834
spec 7327 51 7328
spec 16835 1 16836
subst 16826 16827 16819 16832 16837
= 16821 143
refl 16820
law 16840
subst 16839 208 306 9553 16841
subst 16823 16824 16819 16838 16842
subst 16822 16820 16819 16843 16841
+ 7706 1
+ 7060 5
= 16846 1
+ 7060 1
= 16848 16834
spec 8942 127 8943
spec 16849 1 16850
subst 16847 16827 16819 16832 16851
= 16811 13
refl 624
law 16854
subst 16853 318 7706 7931 16855
subst 16812 16845 16819 16852 16856
subst 16812 16819 16820 16844 16857
subst 16818 208 5 10306 16858
subst 16812 150 17 16817 16859
mp 8535 16810 16860
intro 16861
mp 16809 1701 16862
intro 16863
gen 16864
mp 211 16805 16865
intro 16866
dne 16867
mp 8538 1701 16868
intro 16869
= 127 128
= 1 7917
refl 9511
law 16873
subst 16872 9511 17 9924 16874
subst 16871 0 1 14078 16875
subst 3115 25 5 1701 16876
mp 37 1701 16877
intro 16878
dne 16879
mp 8538 1701 16880
intro 16881
mp 207 16870 16882
intro 16883
dne 16884
mp 8538 1701 16885
intro 16886
gen 16887
mp 122 1701 16888
intro 16889
dne 16890
intro 16891
intro 16892
gen 16893
gen 16894
mp 226 16804 16895
intro 16896
imp 201 89
= 8 183
imp 16899 89
all 16900
imp 16901 89
imp 16898 16902
all 16903
imp 221 16904
all 16905
imp 112 89
imp 16907 289
all 16908
ind 221
mp 112 1701 8546
intro 16911
dne 16912
intro 16913
gen 16914
mp 16909 16910 16915
spec 190 1 1701
spec 189 17 16917
spec 16468 1 1701
imp 1180 13451
spec 190 17 1701
spec 16920 1 16921
mp 136 16922 1701
subst 2830 208 5 10306 16923
mp 8538 1701 16924
intro 16925
mp 898 16919 16926
mp 894 16918 16927
subst 11239 208 5 10306 16928
mp 12526 1701 16929
intro 16930
gen 16931
mp 211 16805 16932
intro 16933
dne 16934
mp 16902 1701 16935
intro 16936
spec 112 6 1701
subst 11168 0 1 14078 16938
mp 16902 1701 16939
intro 16940
mp 207 16937 16941
intro 16942
dne 16943
intro 16944
gen 16945
intro 16946
gen 16947
mp 16906 16916 16948
mp 222 16897 16949
intro 16950
imp 16758 89
= 6 208
imp 16953 89
all 16954
imp 16955 89
imp 16952 16956
imp 213 16957
all 16958
imp 14056 89
= 0 208
imp 16961 89
all 16962
imp 16963 89
imp 16960 16964
ind 213
mp 14056 1701 12626
intro 16967
dne 16968
intro 16969
mp 16965 16966 16970
= 208 208
spec 16954 1 1701
refl 208
law 16974
mp 16972 16973 16975
intro 16976
intro 16977
intro 16978
gen 16979
mp 16959 16971 16980
mp 214 16951 16981
intro 16982
mp 201 16790 1701
spec 125 1 1701
spec 124 5 16985
subst 275 5 1 1701 4124
mp 1710 16986 16987
mp 219 16984 16988
mp 3482 3483 16989
intro 16990
intro 16991
gen 16992
gen 16993
mp 205 16983 16994
intro 16995
nz 1
law 16997
= 16756 9509
+ 1 6
= 17000 3441
= 6 0
imp 17001 17002
+ 1 183
= 17004 13
= 183 5
imp 17005 17006
all 17007
spec 46 208 1701
spec 17008 0 17009
spec 17003 5 17010
= 16771 1
= 1 9511
refl 9509
law 17014
subst 17013 9509 5 9515 17015
subst 9487 5 9509 17016 1701
+ 17 7078
= 17018 1
+ 17 306
= 17020 9497
spec 7168 51 7169
spec 17021 1 17022
subst 17019 8394 9484 9495 17023
= 16771 25
subst 17025 208 306 9553 16776
subst 17012 8393 9484 17024 17026
subst 17012 9484 7 9530 17027
subst 17012 7 9509 17017 17028
mp 16999 17011 17029
mp 16758 16998 17030
mp 89 1701 17031
intro 17032
gen 17033
mp 194 1701 17034
intro 17035
dne 17036
intro 17037
gen 17038
mp 197 16996 17039
intro 17040
spec 13469 1 1701
+ 318 5
= 17043 208
= 1 150
refl 25
law 17046
subst 17045 25 5 1701 17047
subst 275 5 25 17048 4124
= 17043 1
+ 51 42
s 25
s 150
= 1 17053
= 17053 1
+ 42 51
+ 14939 51
= 17057 1
+ 1 9488
spec 8395 17 8397
+ 1 9506
+ 5 7913
= 17062 8
refl 17061
law 17064
subst 17063 9506 9488 9919 17065
+ 14939 1
= 17067 7166
spec 22 17 6860
spec 17068 51 17069
subst 17058 17061 17059 17066 17070
subst 17058 17059 17051 17060 17071
s 42
= 1 17057
+ 42 0
s 17075
+ 14939 0
s 17077
= 17078 208
add0 42
law 17080
refl 17076
law 17082
subst 17079 17075 42 17081 17083
addS 42 0
law 17085
subst 17058 17076 17073 17084 17086
refl 17056
law 17088
subst 17074 17056 17073 17087 17089
= 17053 208
refl 17052
law 17092
subst 17091 25 42 14973 17093
subst 17055 17073 17056 17090 17094
subst 17055 17056 17051 17072 17095
subst 17054 17052 17051 17096 17093
+ 7706 5
= 17098 1
+ 51 150
= 17100 306
refl 9497
law 17102
subst 17101 25 42 14973 17103
= 16845 16827
spec 8942 17 8943
spec 17105 1 17106
subst 17099 9497 17051 17104 17107
= 17043 13
refl 184
law 17110
subst 17109 183 9488 9934 17111
subst 17050 9496 17051 17108 17112
subst 17050 17051 17052 17097 17113
subst 17044 25 5 17049 17114
mp 185 17042 17115
intro 17116
mp 13471 1701 17117
intro 17118
gen 17119
mp 122 1701 17120
intro 17121
dne 17122
intro 17123
gen 17124
gen 17125
mp 191 17041 17126
intro 17127
spec 145 1 1701
+ 128 5
= 17130 18
= 7630 128
= 4781 127
imp 17132 17133
= 4648 8
= 4647 5
imp 17135 17136
all 17137
spec 40 128 1701
spec 17138 17 17139
spec 17134 5 17140
+ 4781 17
= 17142 1
+ 1 14939
+ 148 5
= 1 17145
= 17145 1
+ 15232 5
= 17148 1
+ 5 4979
spec 32 127 7184
+ 17 4781
= 17152 25
refl 7166
law 17154
subst 17153 128 4979 16655 17155
+ 15232 1
+ 17 143
= 17157 17158
spec 6817 127 6818
spec 17159 1 17160
subst 17149 7166 17150 17156 17161
subst 17149 17150 17144 17151 17162
= 17145 13
refl 174
law 17165
subst 17164 150 14939 15257 17166
subst 17147 17067 17144 17163 17167
subst 17146 174 17144 17168 17166
+ 4979 5
+ 16578 17
= 17171 1
+ 1 150
+ 5 148
= 17174 8
refl 17173
law 17176
subst 17175 150 14939 15257 17177
+ 16578 1
= 17179 7336
spec 22 127 6860
spec 17180 5 17181
subst 17172 17173 17144 17178 17182
= 17142 42
refl 17130
law 17185
subst 17184 128 4979 16655 17186
subst 17143 17170 17144 17183 17187
subst 17143 17144 174 17169 17188
subst 17143 174 18 1701 17189
mp 17131 17141 17190
mp 129 17129 17191
intro 17192
mp 147 1701 17193
intro 17194
gen 17195
mp 177 1701 17196
intro 17197
dne 17198
intro 17199
gen 17200
gen 17201
gen 17202
mp 182 17128 17203
intro 17204
+ 12295 1
= 17206 161
imp 17207 89
all 17208
imp 17209 89
* 759 142
+ 17211 1
= 17212 12295
imp 17213 89
all 17214
imp 17215 89
+ 3379 504
+ 12295 17217
= 17218 161
spec 17214 17217 1701
+ 778 64
+ 17211 17221
= 17222 1625
= 1 6704
refl 1054
law 17225
subst 17224 1054 142 1701 17226
subst 5991 142 1054 17227 5993
* 6704 5
+ 778 17229
+ 17211 17230
* 6704 1
= 17231 17232
= 1 4781
refl 128
law 17235
subst 17234 128 17 1701 17236
subst 258 17 128 17237 2446
= 17231 1
+ 3379 1360
+ 2202 17240
+ 64 17241
* 1054 128
* 6704 4781
= 1 17244
= 17244 1
+ 5 468
* 17247 4979
+ 17 759
* 17249 16578
= 17250 1
+ 64 3379
+ 2202 1360
+ 17252 17253
+ 1750 778
+ 1505 3518
+ 17255 17256
= 17257 1
+ 3379 17253
+ 64 17259
+ 778 17256
+ 1750 17261
= 17262 7581
+ 778 6787
+ 1505 8927
= 17264 17265
spec 9978 2202 9979
spec 17266 1360 17267
refl 17260
law 17269
subst 17263 17259 17241 17268 17270
+ 17255 1
= 17272 16677
spec 7697 3379 7698
spec 17273 17253 17274
subst 17258 17260 17242 17271 17275
* 5 4979
* 468 4979
+ 17277 17278
* 17 16578
* 759 16578
+ 17280 17281
= 17282 1
+ 17252 17278
+ 17255 17281
= 17285 17272
= 17281 1
+ 471 12295
+ 7395 17211
= 17289 1
+ 2202 12295
+ 1505 17211
= 17292 6787
spec 7402 127 7403
refl 17291
law 17295
subst 17293 12295 1360 17294 17296
+ 1 17211
= 17289 17298
refl 17288
law 17300
subst 17299 471 2202 7404 17301
subst 17290 17291 17253 17297 17302
* 759 8
+ 7395 7401
= 17304 17305
spec 15721 1 15722
spec 17306 127 17307
subst 17287 17288 17253 17303 17308
refl 17284
law 17310
subst 17286 17278 17253 17309 17311
+ 1 17281
= 17282 17313
= 17280 1
+ 59 3379
+ 69 778
= 17317 9798
refl 17316
law 17319
subst 17318 59 64 8987 17320
spec 6928 1 6929
spec 72 127 17322
subst 17315 17316 17252 17321 17323
refl 17279
law 17325
subst 17314 17277 17252 17324 17326
subst 17283 17284 17254 17312 17327
* 17249 1
+ 70 7401
= 17329 17330
* 150 1
+ 269 59
= 17332 17333
all 17334
spec 80 5 1701
spec 17335 468 17336
spec 17331 4979 17337
subst 17251 17279 17254 17328 17338
subst 17251 17254 17242 17276 17339
* 17247 128
* 17249 4781
= 17342 17329
refl 17341
law 17344
subst 17343 128 4979 16655 17345
* 1 4781
= 17244 17347
spec 7022 5 7023
refl 17243
law 17350
subst 17348 1054 17247 17349 17351
subst 17246 17341 17248 17346 17352
subst 17246 17248 17242 17340 17353
subst 17245 17243 17242 17354 17351
+ 2202 3379
+ 64 17356
+ 1360 17357
+ 1505 778
+ 1750 17359
+ 3518 17360
= 17361 1
+ 1360 17356
+ 64 17363
+ 3518 17359
+ 1750 17365
= 17366 7581
= 17365 1
+ 1360 3379
+ 2202 17369
+ 3518 778
+ 1505 17371
= 17372 6787
+ 3518 1
+ 1 3518
= 17374 17375
spec 15 1360 1701
spec 17376 3379 17377
refl 17370
law 17379
subst 17373 17369 17240 17378 17380
+ 3518 6787
+ 1505 17374
= 17382 17383
+ 3545 8
+ 3545 1
+ 5 17386
= 17385 17387
all 17388
spec 34 1360 1701
spec 17389 2202 17390
spec 17384 3379 17391
subst 17368 17370 17241 17381 17392
refl 17364
law 17394
subst 17367 17363 17241 17393 17395
+ 3518 7581
+ 1750 17374
= 17397 17398
spec 17389 64 17390
spec 17399 17356 17400
subst 17362 17364 17242 17396 17401
* 1054 1
+ 3379 17403
+ 1360 17404
+ 3518 17230
= 17406 17374
= 17230 1
+ 64 2202
+ 3379 17409
+ 1750 1505
+ 778 17411
= 17412 1
+ 3379 2202
+ 64 17414
+ 778 1505
+ 1750 17416
= 17417 7581
spec 9799 2202 9800
refl 17415
law 17420
subst 17418 17414 17356 17419 17421
spec 16678 2202 16679
subst 17413 17415 17357 17422 17423
= 17230 8927
= 17229 1
* 17247 1
* 17249 5
= 17428 1
+ 59 471
+ 69 7395
= 17431 1
+ 64 471
+ 1750 7395
= 17434 7581
refl 17433
law 17436
subst 17435 471 2202 7404 17437
= 17431 7408
refl 17430
law 17440
subst 17439 59 64 8987 17441
subst 17432 17433 17409 17438 17442
spec 17331 1 17337
subst 17429 17430 17409 17443 17444
= 17229 64
refl 17403
law 17447
subst 17446 1054 17247 17349 17448
subst 17426 17427 17409 17445 17449
refl 17404
law 17451
subst 17425 17403 17409 17450 17452
subst 17408 17410 17357 17424 17453
refl 17405
law 17455
subst 17407 17404 17357 17454 17456
+ 1 17230
= 17231 17458
+ 12295 17404
refl 17460
law 17461
subst 17459 12295 1360 17294 17462
subst 17239 17405 17358 17457 17463
subst 17239 17358 17242 17402 17464
subst 17239 17242 17243 17355 17465
subst 17233 128 17 17238 17466
subst 17223 1054 142 17228 17467
mp 17219 17220 17468
intro 17469
mp 17216 1701 17470
intro 17471
gen 17472
mp 131 1701 17473
intro 17474
dne 17475
mp 17210 1701 17476
intro 17477
gen 17478
mp 146 1701 17479
intro 17480
dne 17481
intro 17482
intro 17483
gen 17484
gen 17485
gen 17486
gen 17487
mp 173 17205 17488
intro 17489
+ 468 127
+ 17491 1
= 17492 148
imp 17493 89
all 17494
imp 17495 89
+ 759 142
+ 17497 1
= 17498 17491
imp 17499 89
all 17500
imp 17501 89
+ 17491 8
= 17503 148
spec 17500 8 1701
+ 17497 18
= 17506 4979
+ 6704 1
= 17506 17508
= 17506 1
+ 127 468
+ 5 17511
+ 1 17512
+ 1054 128
+ 6704 4781
= 1 17515
= 17515 1
+ 17247 4979
+ 17249 16578
= 17519 1
+ 1 17511
+ 5 17521
spec 32 17511 7184
+ 468 4979
+ 5 17524
+ 759 16578
+ 17 17526
= 17527 25
= 17526 1
+ 1 17491
+ 5 17497
= 17531 8
spec 7022 127 7023
refl 17530
law 17534
subst 17532 17491 17511 17533 17535
+ 1089 8
+ 5 2803
= 17537 17538
all 17539
spec 34 468 1701
spec 17540 1 17541
spec 14930 127 17542
subst 17529 17530 17521 17536 17543
refl 17525
law 17545
subst 17528 17524 17521 17544 17546
+ 17249 1
+ 17 4709
= 17548 17549
spec 6817 468 6818
spec 17550 4979 17551
subst 17520 17525 17522 17547 17552
subst 17520 17522 17513 17523 17553
+ 17247 128
+ 17249 4781
= 17556 17548
refl 17555
law 17558
subst 17557 128 4979 16655 17559
+ 1 4781
= 17515 17561
refl 17514
law 17563
subst 17562 1054 17247 17349 17564
subst 17517 17555 17518 17560 17565
subst 17517 17518 17513 17554 17566
subst 17516 17514 17513 17567 17564
+ 17511 13
+ 142 759
+ 17570 6869
= 17571 1
+ 1 17247
+ 127 17573
+ 5 17249
+ 142 17575
= 17576 1
+ 127 17247
+ 1 17578
+ 142 17249
+ 5 17580
= 17581 8
+ 142 25
= 17583 17158
spec 7327 5 7328
spec 17584 468 17585
refl 17579
law 17587
subst 17582 17578 17512 17586 17588
spec 7337 17247 7338
subst 17577 17579 17513 17589 17590
+ 468 13
+ 127 17592
+ 759 6869
+ 142 17594
= 17595 143
= 17594 1
+ 1 1054
+ 5 6704
= 17599 8
refl 17598
law 17601
subst 17600 1054 17247 17349 17602
spec 14930 5 17542
subst 17597 17598 17573 17603 17604
refl 17593
law 17606
subst 17596 17592 17573 17605 17607
+ 17570 1
+ 142 4709
= 17609 17610
= 15453 7324
all 17612
spec 23 127 1701
spec 17613 468 17614
spec 17611 13 17615
subst 17572 17593 17574 17608 17616
subst 17572 17574 17513 17591 17617
+ 17511 8
+ 17570 18
= 17620 17609
refl 17619
law 17622
subst 17621 8 13 7126 17623
+ 1 18
= 17506 17625
refl 17503
law 17627
subst 17626 17491 17511 17533 17628
subst 17510 17619 17569 17624 17629
subst 17510 17569 17513 17618 17630
subst 17510 17513 17514 17568 17631
subst 17509 128 17 17238 17632
subst 17507 1054 142 17228 17633
mp 17504 17505 17634
intro 17635
mp 17502 1701 17636
intro 17637
gen 17638
mp 131 1701 17639
intro 17640
dne 17641
mp 17496 1701 17642
intro 17643
gen 17644
mp 146 1701 17645
intro 17646
dne 17647
intro 17648
intro 17649
gen 17650
gen 17651
gen 17652
gen 17653
mp 160 17490 17654
intro 17655
= 7335 17
spec 11439 8 1701
+ 468 18
= 17659 1
= 17659 13
= 1 4647
subst 17662 4781 127 1701 4788
subst 8733 127 4781 17663 16339
+ 1 16578
+ 4647 5
= 1 17666
= 17666 1
+ 4976 5
= 17669 1
+ 5 6024
spec 32 142 7184
+ 17 1054
= 17673 25
spec 7091 1 7092
refl 7336
law 17676
subst 17674 143 6024 17675 17677
+ 4976 1
+ 17 4697
= 17679 17680
spec 6817 142 6818
spec 17681 1 17682
subst 17670 7336 17671 17678 17683
subst 17670 17671 17665 17672 17684
= 17666 13
spec 7091 5 7092
refl 7630
law 17688
subst 17686 4781 16578 17687 17689
subst 17668 17179 17665 17685 17690
subst 17667 7630 17665 17691 17689
+ 142 13
+ 468 6869
= 17694 1
+ 5 4647
= 17696 8
refl 17561
law 17698
subst 17697 4781 16578 17687 17699
spec 14931 1 14932
spec 7326 5 17701
subst 17695 17561 17665 17700 17702
= 17659 4697
refl 7335
law 17705
subst 17704 8 13 7126 17706
subst 17660 17693 17665 17703 17707
subst 17660 17665 7630 17692 17708
subst 17661 4781 127 17664 17709
subst 17660 128 17 17238 17710
mp 17657 17658 17711
intro 17712
mp 11441 1701 17713
intro 17714
gen 17715
mp 131 1701 17716
intro 17717
dne 17718
mp 6371 1701 17719
intro 17720
gen 17721
mp 131 1701 17722
intro 17723
dne 17724
intro 17725
intro 17726
gen 17727
gen 17728
gen 17729
mp 141 17656 17730
intro 17731
= 9509 1
spec 121 0 1701
= 9511 1
subst 17735 5 1 1701 9515
mp 17733 17734 17736
intro 17737
intro 17738
gen 17739
gen 17740
mp 126 17732 17741
intro 17742
= 3459 208
spec 115 51 1701
= 1 6
subst 17746 208 306 9553 16975
subst 9539 306 208 17747 9537
mp 17744 17745 17748
intro 17749
gen 17750
mp 118 17743 17751
intro 17752
spec 110 1 1701
mp 3 17754 13183
intro 17755
gen 17756
mp 113 17753 17757
intro 17758
= 3441 1
spec 105 0 1701
mp 17760 17761 9543
intro 17762
gen 17763
mp 108 17759 17764
intro 17765
* 1 0
= 17767 0
spec 100 0 1701
mul0 1
law 17770
mp 17768 17769 17771
intro 17772
gen 17773
mp 103 17766 17774
intro 17775
spec 95 1 1701
mp 56 17777 3272
intro 17778
gen 17779
mp 98 17776 17780
intro 17781
spec 90 51 1701
mp 53 17783 6973
intro 17784
gen 17785
mp 93 17782 17786
intro 17787
* 69 208
* 17 236
= 17789 17790
imp 84 17791
all 17792
* 59 0
* 5 17767
= 17794 17795
ind 84
* 69 0
= 17798 1
= 12979 70
= 1 14058
refl 17767
law 17802
subst 17801 17767 0 17771 17803
refl 14058
law 17805
subst 17800 0 17767 17804 17806
= 1 12979
mul0 5
law 17809
subst 17808 14058 0 17810 17806
subst 12617 14058 17795 17807 17811
mul0 59
law 17813
subst 17799 0 17795 17812 17814
mp 17796 17797 17815
* 571 6
= 17817 1
+ 82 69
* 571 5
+ 17820 571
= 17821 1
+ 83 69
+ 10229 571
= 17824 1
+ 59 5
* 17 17826
+ 69 17
* 127 17828
= 17829 269
= 1 16552
mulS 5 1
law 17832
refl 236
law 17834
subst 17831 236 17826 17833 17835
refl 17827
law 17837
subst 17830 17826 236 17836 17838
= 1 17829
* 127 341
+ 10229 269
= 17841 17842
spec 7764 59 7765
spec 17843 5 17844
subst 17840 17827 17823 17845 17838
subst 17825 17827 17790 17839 17846
= 17821 9290
refl 17819
law 17849
subst 17848 82 83 1701 17850
subst 17822 17823 17790 17847 17851
mulS 69 1
law 17853
subst 17818 17819 17790 17852 17854
intro 17855
gen 17856
mp 17793 17816 17857
gen 17858
gen 17859
mp 87 17788 17860
intro 17861
* 15418 5
= 17863 1
* 1 18
* 5 15418
= 17866 1
+ 8895 64
+ 3379 1750
= 17869 1
+ 70 64
+ 163 1750
= 17872 12939
spec 66 1 1701
spec 65 5 17874
refl 17871
law 17876
subst 17873 64 59 17875 17877
= 17869 16631
spec 65 17 17874
refl 17868
law 17881
subst 17879 8895 70 17880 17882
subst 17870 17871 77 17878 17883
* 5 128
+ 3379 59
= 17885 17886
spec 73 17 6965
spec 17887 5 17888
subst 17867 17868 77 17884 17889
* 15418 1
* 1 15418
= 17891 17892
spec 66 18 1701
spec 17893 1 17894
subst 17864 17865 77 17890 17895
gen 17896
gen 17897
gen 17898
mp 81 17862 17899
intro 17900
* 17 16756
+ 69 235
= 17902 17903
imp 72 17904
all 17905
* 5 3441
+ 59 14058
= 17907 17908
ind 72
* 17 9509
= 17911 1
+ 59 0
+ 69 0
= 17914 341
refl 17913
law 17916
subst 17915 0 14058 17811 17917
= 1 17914
add0 59
law 17920
subst 17919 17913 59 17921 17917
subst 16379 17913 17908 17918 17922
= 17911 70
refl 17907
law 17925
subst 17924 3441 1 9543 17926
subst 17912 59 17908 17923 17927
mp 17909 17910 17928
* 127 16771
= 17930 1
* 17 9
* 127 16769
= 17933 1
+ 68 17
* 127 18
+ 17936 127
= 17937 1
+ 71 17
+ 571 163
+ 17940 127
= 17941 1
+ 70 17
+ 69 17943
+ 163 127
+ 571 17945
= 17946 572
mulS 17 1
law 17948
subst 16474 235 17943 17949 16476
refl 17944
law 17951
subst 17947 17943 235 17950 17952
+ 17940 1
+ 571 12939
= 17954 17955
+ 13234 1
+ 629 8
= 17957 17958
all 17959
spec 23 69 1701
spec 17960 70 17961
spec 17956 17 17962
subst 17942 17944 17903 17953 17963
= 17937 4979
refl 17935
law 17966
subst 17965 68 71 1701 17967
subst 17938 17939 17903 17964 17968
mulS 17 8
law 17970
subst 17934 17935 17903 17969 17971
= 17930 269
refl 17902
law 17974
subst 17973 16756 9 16774 17975
subst 17931 17932 17903 17972 17976
intro 17977
gen 17978
mp 17906 17929 17979
gen 17980
gen 17981
mp 75 17901 17982
intro 17983
= 236 11079
imp 65 17985
all 17986
= 17767 48
ind 65
= 14058 1
= 1 13185
spec 49 1 1701
refl 48
law 17993
subst 17991 48 0 17992 17994
subst 17990 0 48 17995 17771
mp 17988 17989 17996
= 16552 1
= 17828 1
+ 64 5
* 6 17
= 1 18001
spec 62 1 1701
spec 61 5 18003
refl 11079
law 18005
subst 18002 11079 18000 18004 18006
= 17828 42
refl 17826
law 18009
subst 18008 59 64 1701 18010
subst 17999 18000 11079 18007 18011
subst 17998 17826 11079 18012 17833
intro 18013
gen 18014
mp 17987 17997 18015
gen 18016
mp 67 17984 18017
intro 18018
* 6 208
+ 236 208
= 18020 18021
imp 61 18022
all 18023
+ 17767 0
= 16116 18025
ind 61
= 16120 1
+ 14058 0
= 1 18029
add0 17767
law 18031
refl 18025
law 18033
subst 18030 18025 17767 18032 18034
subst 12617 17767 18025 18035 17804
subst 18028 0 18025 18036 16124
mp 18026 18027 18037
* 183 6
= 18039 1
+ 9763 183
= 18041 1
+ 60 6
+ 69 5
+ 18044 183
= 18045 1
+ 60 5
s 18047
+ 18044 17
s 18049
= 18050 1
+ 17826 1
s 18052
+ 17828 5
s 18054
= 18055 1
+ 17826 208
+ 17828 6
= 18058 17000
refl 18057
law 18060
subst 18059 17826 236 17836 18061
= 1 18058
addS 17826 1
law 18064
subst 18063 18057 18053 18065 18061
subst 18056 18057 18021 18062 18066
= 18050 208
+ 18044 1
+ 341 5
= 18069 18070
+ 1024 1
+ 572 5
= 18072 18073
all 18074
spec 29 59 1701
spec 18075 1 18076
spec 18071 5 18077
refl 18048
law 18079
subst 18068 18047 18052 18078 18080
subst 18051 18053 18021 18067 18081
addS 60 5
law 18083
subst 18046 18048 18021 18082 18084
= 18041 17004
subst 18086 58 60 1701 16241
subst 18042 18043 18021 18085 18087
mulS 6 1
law 18089
subst 18040 16239 18021 18088 18090
intro 18091
gen 18092
mp 18024 18038 18093
gen 18094
mp 63 18019 18095
intro 18096
* 51 208
= 18098 208
imp 56 18099
all 18100
* 51 0
= 18102 0
ind 56
mul0 51
law 18105
mp 18103 18104 18106
* 51 6
= 18108 1
+ 55 51
+ 1302 51
= 18111 1
+ 55 0
s 18113
+ 1302 0
s 18115
= 18116 1
s 55
= 1303 208
refl 18118
law 18120
subst 18119 55 1 1701 18121
= 18116 208
add0 55
law 18124
refl 18114
law 18126
subst 18123 18113 55 18125 18127
subst 18117 18118 208 18122 18128
addS 55 0
law 18130
subst 18112 18114 208 18129 18131
mulS 51 1
law 18133
subst 18109 18110 208 18132 18134
intro 18135
gen 18136
mp 18101 18107 18137
mp 57 18097 18138
intro 18139
= 6911 1
+ 17767 1
+ 14058 5
= 18143 1
= 18143 13
refl 18142
law 18146
subst 18145 17767 0 17771 18147
subst 18144 2 1 13183 18148
mulS 1 0
law 18150
subst 18141 18142 1 18149 18151
gen 18152
mp 54 18140 18153
intro 18154
* 0 208
= 18156 0
imp 49 18157
all 18158
* 0 0
= 18160 0
ind 49
mul0 0
law 18163
mp 18161 18162 18164
* 0 6
= 18166 1
+ 48 0
+ 13185 0
= 18169 1
add0 48
law 18171
subst 18170 48 0 1701 18172
mulS 0 1
law 18174
subst 18167 18168 0 18173 18175
intro 18176
gen 18177
mp 18159 18165 18178
mp 50 18155 18179
intro 18180
= 128 25
imp 18182 2435
= 143 8
imp 18184 13253
all 18185
spec 40 17 1701
spec 18186 5 18187
spec 18183 1 18188
= 150 1
= 14939 1
spec 14 5 9536
subst 18191 13 8 18192 1701
subst 18190 42 8 18193 14973
mp 36 18189 18194
intro 18195
gen 18196
gen 18197
gen 18198
mp 47 18181 18199
intro 18200
+ 17 208
= 18202 16756
imp 18203 37
imp 38 18204
all 18205
= 9509 3441
imp 18207 119
ind 38
subst 17735 3441 1 9543 1701
subst 645 9509 1 18210 17016
intro 18211
mp 18208 18209 18212
= 17052 9
inj 25 8
law 18215
+ 127 6
= 18217 1
subst 18218 16756 9 16774 1701
= 1 18217
addS 17 1
law 18221
refl 18202
law 18223
subst 18220 18202 17052 18222 18224
subst 17055 18202 9 18219 18225
mp 18214 18216 18226
mp 36 1701 18227
intro 18228
intro 18229
gen 18230
mp 18206 18213 18231
gen 18232
gen 18233
mp 41 18201 18234
intro 18235
+ 127 18
= 18237 1
+ 15418 5
= 18239 1
+ 6869 1
+ 15503 1
= 18242 7608
spec 6817 17 6818
spec 18243 1 18244
= 18239 13
spec 4980 5 4981
refl 19
law 18248
subst 18246 18 6869 18247 18249
subst 18240 18241 31 18245 18250
= 1 18239
+ 15418 1
= 18253 7607
spec 7632 5 7633
spec 18254 1 18255
subst 18252 19 20 18256 18249
subst 18238 19 31 18251 18257
gen 18258
gen 18259
gen 18260
mp 35 18236 18261
intro 18262
+ 17 13
+ 150 17
= 1 18265
spec 7632 1 7633
spec 6816 5 18267
refl 26
law 18269
subst 18266 26 18264 18268 18270
= 18237 128
refl 20
law 18273
subst 18272 8 13 7126 18274
subst 18238 18264 26 18271 18275
subst 18240 20 26 18276 18256
gen 18277
gen 18278
gen 18279
mp 30 18263 18280
intro 18281
+ 18 208
+ 17 16756
= 18283 18284
imp 21 18285
all 18286
+ 8 0
+ 5 3441
= 18288 18289
ind 21
+ 18 0
= 18292 1
= 18 25
= 1 9509
refl 3441
law 18296
subst 18295 3441 1 9543 18297
refl 8
law 18299
subst 18294 1 3441 18298 18300
add0 8
law 18302
subst 18293 8 18289 18301 18303
mp 18290 18291 18304
+ 15418 6
= 18306 1
s 19
s 18239
= 18309 1
s 20
s 18237
= 18312 1
+ 17 9
+ 127 16769
= 18315 128
refl 18314
law 18317
subst 18316 9 16756 16777 18318
= 1 18315
addS 17 8
law 18321
subst 18320 18314 18311 18322 18318
subst 18313 18314 18284 18319 18323
= 18309 208
refl 18308
law 18326
subst 18325 19 20 1701 18327
subst 18310 18311 18284 18324 18328
addS 18 1
law 18330
subst 18307 18308 18284 18329 18331
intro 18332
gen 18333
mp 18287 18305 18334
gen 18335
gen 18336
mp 24 18282 18337
intro 18338
= 16756 9479
imp 14 18340
all 18341
= 3441 2
ind 14
= 1 15443
refl 2
law 18346
subst 18345 2 1 13183 18347
subst 17733 1 2 18348 9543
mp 18343 18344 18349
s 13
= 1 9482
spec 11 1 1701
spec 10 5 18353
subst 18352 9479 18351 18354 9555
= 16769 208
refl 9
law 18357
subst 18356 8 13 1701 18358
subst 16770 18351 9479 18355 18359
subst 17012 9 9479 18360 16774
intro 18361
gen 18362
mp 18342 18350 18363
gen 18364
mp 16 18339 18365
intro 18366
+ 6 208
s 16756
= 18368 18369
imp 10 18370
all 18371
+ 208 0
= 18373 9540
ind 10
+ 6 0
= 18376 1
subst 16953 1 3441 18298 16975
add0 208
law 18379
subst 18377 208 9540 18378 18380
mp 18374 18375 18381
+ 183 6
= 18383 1
s 7
s 9485
= 18386 1
s 9
s 16769
= 18389 208
refl 18388
law 18391
subst 18390 9 16756 16777 18392
= 18386 208
refl 18385
law 18395
subst 18394 7 9 1701 18396
subst 18387 18388 18369 18393 18397
addS 6 1
law 18399
subst 18384 18385 18369 18398 18400
intro 18401
gen 18402
mp 18372 18382 18403
gen 18404
mp 12 18367 18405
intro 18406
+ 0 208
= 18408 208
imp 3 18409
all 18410
+ 0 0
= 18412 0
ind 3
add0 0
law 18415
mp 18413 18414 18416
+ 0 6
= 18418 1
s 2
s 15443
= 18421 208
refl 18420
law 18423
subst 18422 2 1 1701 18424
addS 0 1
law 18426
subst 18419 18420 208 18425 18427
intro 18428
gen 18429
mp 18411 18417 18430
mp 4 18407 18431"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 13
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 4
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 13 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 4 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 6 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (((n1 = (Nat.succ 0)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 * n1) = n3))) → (((n0 = n2) → ((n1 = n2) → False)) → False)) → (((((n0 = n2) → ((n1 = n2) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n0 * n1) = n3)))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → (((n0 = (Nat.succ 0)) → False) → (((n1 = (Nat.succ 0)) → False) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n3)))))))) → ((n0 * n1) = n3))) → ((n0 = n2) ∧ (n1 = n2))) ∧ (((n0 = n2) ∧ (n1 = n2)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n5))) + n3)))))))) → ((n0 * n1) = n3))))))))))) :=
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
