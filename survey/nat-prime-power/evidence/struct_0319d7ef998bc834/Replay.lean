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
= 4 11
imp 27 7
all 28
imp 29 7
= 12 5
imp 31 7
all 32
imp 33 7
= 3 11
imp 19 35
imp 34 36
all 37
imp 38 7
imp 30 39
imp 40 7
* 1 11
s 42
= 4 43
imp 44 7
all 45
imp 46 7
* 3 43
+ 48 1
= 5 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 47 54
imp 55 7
s 5
+ 57 3
v n8
= 58 59
imp 60 7
all 61
imp 62 7
s 11
+ 64 3
* 57 13
s 66
= 65 67
imp 68 7
all 69
imp 70 7
v n4
* 3 67
+ 73 11
= 72 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 71 79
imp 80 7
v n6
* 11 82
s 83
+ 84 3
s 57
* 86 13
s 87
= 85 88
imp 89 7
all 90
imp 91 7
* 3 88
+ 93 83
= 72 94
imp 95 7
all 96
imp 97 7
imp 98 7
imp 92 99
imp 100 7
imp 81 101
imp 63 102
all 103
all 104
s 13
+ 106 3
s 82
* 108 11
s 109
= 107 110
imp 111 7
all 112
imp 113 7
* 3 110
+ 115 13
= 5 116
imp 117 7
all 118
imp 119 7
imp 120 7
imp 114 121
imp 122 7
imp 123 7
imp 105 124
imp 125 7
imp 126 7
imp 56 127
imp 128 7
imp 129 7
all 130
imp 131 7
imp 132 7
all 133
imp 134 7
* 13 3
= 136 11
imp 137 7
all 138
imp 139 7
imp 135 140
all 141
= 11 3
imp 142 143
imp 41 144
imp 26 145
all 146
all 147
all 148"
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
= 247 17
imp 248 89
all 249
imp 250 89
= 59 127
imp 252 89
all 253
imp 254 89
= 1 51
imp 256 89
= 1 17
imp 257 258
imp 255 259
all 260
imp 261 89
imp 251 262
imp 263 89
= 247 5
imp 265 89
all 266
imp 267 89
= 59 17
imp 269 89
all 270
imp 271 89
= 1 5
imp 257 273
imp 272 274
all 275
imp 276 89
imp 268 277
imp 278 89
= 70 5
imp 280 89
all 281
imp 282 89
imp 283 119
imp 119 283
imp 285 89
imp 284 286
imp 287 89
imp 279 288
imp 264 289
all 290
all 291
* 51 5
s 293
= 247 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 51
= 17 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
= 184 0
imp 308 89
all 309
imp 310 89
* 183 127
s 312
= 7 313
imp 314 89
all 315
imp 316 89
* 1 313
+ 318 5
= 142 319
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
v n5
* 5 327
s 328
+ 329 1
s 183
* 331 127
s 332
= 330 333
imp 334 89
all 335
imp 336 89
* 1 333
+ 338 328
= 142 339
imp 340 89
all 341
imp 342 89
imp 343 89
imp 337 344
imp 345 89
imp 326 346
imp 311 347
all 348
all 349
imp 307 89
imp 350 351
imp 352 89
imp 353 89
imp 307 354
imp 355 89
imp 356 89
all 357
imp 358 89
imp 359 89
all 360
imp 361 89
all 362
+ 51 1
= 364 6
imp 365 89
all 366
imp 367 89
all 368
= 364 17
imp 370 89
all 371
imp 372 89
= 364 5
imp 374 89
all 375
imp 376 89
= 364 69
imp 378 89
all 379
imp 380 89
imp 377 381
imp 373 382
all 383
all 384
* 127 1
= 386 17
imp 387 89
all 388
imp 389 89
= 386 69
imp 391 89
all 392
imp 393 89
imp 390 394
all 395
all 396
all 397
imp 188 123
all 399
all 400
= 25 69
imp 402 89
all 403
imp 404 89
imp 377 405
all 406
all 407
= 8 127
imp 409 89
all 410
imp 411 89
imp 412 272
imp 377 413
all 414
imp 136 89
imp 415 416
imp 417 89
imp 418 89
imp 377 419
imp 420 89
imp 421 89
all 422
imp 423 89
all 424
all 425
s 127
= 7 427
imp 428 89
all 429
imp 430 89
* 427 1
+ 432 5
= 433 17
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
* 313 1
+ 446 5
= 447 142
imp 448 89
all 449
imp 450 89
imp 451 89
imp 317 452
imp 453 89
imp 454 326
all 455
all 456
all 457
all 458
imp 326 89
all 460
imp 461 89
all 462
all 463
all 464
imp 377 212
all 466
* 5 5
* 5 468
s 469
= 58 470
imp 471 89
all 472
imp 473 89
imp 377 474
all 475
* 127 17
* 477 59
* 163 70
= 478 479
all 480
all 481
all 482
all 483
= 364 142
imp 485 89
all 486
imp 487 89
= 8 142
imp 489 89
all 490
imp 491 89
= 59 327
imp 493 89
all 494
imp 495 89
imp 492 496
imp 377 497
all 498
= 25 127
imp 500 89
all 501
imp 502 89
= 7 17
imp 504 89
all 505
imp 506 89
* 183 327
s 508
* 509 5
* 427 327
s 511
* 512 1
s 513
= 510 514
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 507 521
imp 503 522
imp 499 523
imp 488 524
all 525
all 526
all 527
all 528
s 70
* 5 530
+ 531 1
* 17 532
s 533
s 69
* 535 530
= 534 536
all 537
all 538
all 539
imp 219 255
imp 377 541
all 542
= 7 127
imp 544 89
all 545
imp 546 89
* 6 142
s 548
* 549 1
* 427 142
s 551
* 552 17
s 553
= 550 554
imp 555 89
all 556
imp 557 89
imp 547 558
all 559
imp 560 89
all 561
imp 562 89
imp 543 563
imp 373 564
all 565
all 566
s 432
+ 477 5
* 568 569
+ 17 570
* 1 569
+ 572 17
* 573 427
+ 574 5
= 571 575
all 576
all 577
all 578
all 579
= 184 552
imp 581 89
all 582
imp 583 89
* 1 552
+ 585 17
= 327 586
imp 587 89
all 588
imp 589 89
imp 590 89
imp 584 591
imp 592 89
* 552 1
= 594 5
imp 595 89
all 596
imp 597 89
+ 327 5
= 599 586
imp 600 89
all 601
imp 602 89
imp 603 89
imp 584 604
imp 605 89
imp 598 606
imp 593 607
all 608
all 609
all 610
all 611
all 612
= 364 127
imp 614 89
all 615
imp 616 89
= 59 142
imp 618 89
all 619
imp 620 89
imp 412 621
imp 377 622
all 623
= 5 586
imp 625 89
all 626
imp 627 89
imp 628 89
imp 584 629
imp 630 89
= 184 327
imp 632 89
all 633
imp 634 89
v n6
* 183 636
s 637
= 7 638
imp 639 89
all 640
imp 641 89
v n7
* 1 638
+ 644 5
= 643 645
imp 646 89
all 647
imp 648 89
imp 649 89
imp 642 650
imp 651 89
= 127 645
imp 653 89
all 654
imp 655 89
imp 656 89
imp 642 657
imp 658 89
imp 652 659
imp 635 660
all 661
all 662
imp 663 89
imp 631 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 412 669
imp 624 670
imp 617 671
all 672
all 673
all 674
all 675
imp 326 492
all 677
all 678
all 679
all 680
imp 215 507
all 682
all 683
s 142
+ 685 1
s 327
= 686 687
imp 688 89
all 689
imp 690 89
* 685 5
+ 692 127
= 693 327
* 685 1
+ 695 17
= 696 327
imp 697 219
imp 694 698
imp 691 699
all 700
all 701
all 702
all 703
all 704
all 705
= 184 427
imp 707 89
all 708
imp 709 89
+ 432 17
= 711 142
imp 712 89
all 713
imp 714 89
imp 715 89
imp 710 716
imp 717 89
= 433 142
imp 719 89
all 720
imp 721 89
imp 722 89
imp 431 723
imp 724 89
imp 725 119
imp 718 726
all 727
all 728
all 729
all 730
imp 326 454
all 732
all 733
all 734
all 735
= 7 552
imp 737 89
all 738
imp 739 89
+ 585 5
= 327 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 740 746
imp 747 89
imp 748 119
imp 593 749
all 750
all 751
all 752
all 753
all 754
= 143 5
imp 756 89
all 757
imp 758 89
* 183 142
s 760
= 7 761
imp 762 89
all 763
imp 764 89
* 1 761
+ 766 5
= 127 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 765 772
imp 773 89
imp 652 774
imp 635 775
all 776
all 777
imp 778 89
all 779
imp 780 89
imp 759 781
imp 415 782
imp 377 783
all 784
all 785
all 786
all 787
+ 427 1
s 692
= 789 790
imp 791 89
all 792
imp 793 89
* 1 790
+ 795 127
= 17 796
imp 797 89
all 798
imp 799 89
imp 800 89
imp 794 801
imp 802 89
= 184 636
imp 804 89
all 805
imp 806 89
* 183 643
s 808
= 7 809
imp 810 89
all 811
imp 812 89
v n8
* 1 809
+ 815 5
= 814 816
imp 817 89
all 818
imp 819 89
imp 820 89
imp 813 821
imp 822 89
imp 823 326
imp 807 824
all 825
all 826
imp 827 89
imp 803 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
all 836
all 837
all 838
all 839
* 183 814
s 841
= 7 842
imp 843 89
all 844
imp 845 89
v n9
* 1 842
+ 848 5
= 847 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 846 854
imp 855 89
imp 856 652
imp 635 857
all 858
all 859
= 184 127
imp 861 89
all 862
imp 863 89
= 327 767
imp 865 89
all 866
imp 867 89
imp 868 89
imp 765 869
imp 870 89
imp 871 652
imp 864 872
imp 860 873
all 874
all 875
all 876
all 877
all 878
all 879
all 880
* 5 643
s 882
+ 883 1
= 884 333
imp 885 89
all 886
imp 887 89
+ 338 882
= 142 889
imp 890 89
all 891
imp 892 89
imp 893 89
imp 888 894
imp 895 89
imp 326 896
imp 807 897
all 898
all 899
imp 803 89
imp 900 901
imp 902 89
imp 903 89
imp 307 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
s 636
= 184 913
imp 914 89
all 915
imp 916 89
imp 917 897
all 918
all 919
* 127 327
s 921
+ 922 1
s 685
* 924 5
s 925
= 923 926
imp 927 89
all 928
imp 929 89
* 1 926
+ 931 921
= 17 932
imp 933 89
all 934
imp 935 89
imp 936 89
imp 930 937
imp 938 89
imp 939 89
imp 920 940
imp 941 89
imp 942 89
imp 307 943
imp 944 89
imp 945 89
all 946
imp 947 89
imp 948 89
all 949
imp 950 89
imp 912 951
all 952
all 953
all 954
imp 912 89
all 956
imp 957 89
all 958
all 959
imp 207 123
imp 283 961
all 962
all 963
= 48 5
imp 965 89
all 966
imp 967 89
imp 968 206
all 969
imp 272 119
imp 283 971
all 972
all 973
= 59 51
imp 975 89
all 976
imp 977 89
imp 978 256
all 979
imp 978 89
imp 279 981
all 982
* 5 636
s 984
+ 985 1
= 986 333
imp 987 89
all 988
imp 989 89
+ 338 984
= 142 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 326 998
imp 311 999
all 1000
all 1001
= 789 294
imp 1003 89
all 1004
imp 1005 89
+ 299 127
= 17 1007
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 1006 1012
imp 1013 89
imp 1014 89
imp 1002 1015
imp 1016 89
imp 1017 89
imp 307 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
imp 1023 89
all 1024
imp 1025 89
imp 1026 256
all 1027
all 1028
= 789 926
imp 1030 89
all 1031
imp 1032 89
+ 931 127
= 17 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 1041 89
imp 920 1042
imp 1043 89
imp 1044 89
imp 307 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
= 184 643
imp 1054 89
all 1055
imp 1056 89
* 5 814
s 1058
+ 1059 1
= 1060 333
imp 1061 89
all 1062
imp 1063 89
+ 338 1058
= 142 1065
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 1064 1070
imp 1071 89
imp 326 1072
imp 1057 1073
all 1074
all 1075
* 687 5
s 1077
= 789 1078
imp 1079 89
all 1080
imp 1081 89
* 1 1078
+ 1083 127
= 17 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1082 1089
imp 1090 89
imp 1091 89
imp 1076 1092
imp 1093 89
imp 1094 89
imp 307 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
* 1 127
= 5 1104
imp 1105 89
imp 1103 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1053 1111
all 1112
all 1113
all 1114
imp 231 89
all 1116
imp 1117 89
imp 1118 206
all 1119
imp 272 272
imp 102 1121
all 1122
imp 1123 89
imp 92 1124
imp 1125 89
imp 1126 89
imp 102 1127
imp 1128 89
all 1129
+ 69 1
= 1131 127
imp 1132 89
imp 547 1133
imp 1134 89
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 377 1141
all 1142
all 1143
= 17 0
= 1 127
imp 1145 1146
+ 386 5
= 1148 142
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 547 1153
imp 1154 89
imp 617 1155
imp 1156 89
imp 1147 1157
imp 1158 89
imp 1135 1159
all 1160
all 1161
all 1162
all 1163
= 5 0
imp 1165 258
+ 70 5
= 1167 127
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 507 1172
imp 1173 89
imp 373 1174
imp 1175 89
imp 1166 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
all 1181
all 1182
imp 255 272
imp 621 1184
all 1185
imp 1186 89
imp 272 1187
imp 1188 89
imp 1189 89
imp 255 1190
imp 1191 89
imp 621 272
imp 255 1193
all 1194
imp 1195 89
imp 255 1196
imp 1197 89
imp 1198 89
imp 272 1199
imp 1200 89
imp 1192 1201
all 1202
all 1203
all 1204
= 386 18
imp 1206 89
all 1207
imp 1208 89
= 386 5
imp 1210 89
all 1211
imp 1212 89
imp 1209 1213
imp 390 1214
all 1215
all 1216
all 1217
imp 1209 390
imp 1213 1219
all 1220
all 1221
all 1222
+ 17 163
+ 0 386
= 1224 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 283
all 1233
all 1234
* 327 5
+ 142 1236
* 327 1
+ 127 1238
= 1237 1239
imp 1240 89
all 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
+ 127 1236
+ 17 1238
= 1247 1248
imp 1249 89
all 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
= 1237 1248
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
all 1260
imp 1261 89
imp 1255 1262
imp 1246 1263
all 1264
all 1265
all 1266
all 1267
* 142 5
+ 127 1269
* 142 1
+ 17 1271
= 1270 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
+ 17 1269
+ 127 1271
= 1280 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1279 1288
all 1289
all 1290
all 1291
= 1271 127
imp 1293 89
all 1294
imp 1295 89
imp 1279 1255
imp 1296 1297
all 1298
all 1299
all 1300
all 1301
imp 283 1232
all 1303
all 1304
imp 496 272
imp 621 1306
all 1307
imp 1308 89
imp 621 1309
imp 1310 89
imp 1311 89
imp 255 1312
imp 1313 89
imp 255 1306
all 1315
imp 1316 89
imp 621 1317
imp 1318 89
imp 1319 89
imp 272 1320
imp 1321 89
imp 1314 1322
imp 1246 1323
all 1324
all 1325
all 1326
all 1327
imp 1145 1165
= 7 142
imp 1330 89
all 1331
imp 1332 89
+ 477 1
= 1334 142
imp 1335 89
imp 1333 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 617 1341
imp 1342 89
imp 1329 1343
imp 1344 89
imp 1135 1345
all 1346
all 1347
all 1348
all 1349
imp 1165 206
imp 373 1138
imp 1352 89
imp 1351 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
all 1358
all 1359
= 789 327
imp 1361 89
all 1362
imp 1363 89
* 142 127
+ 1365 17
= 1366 327
imp 1367 89
imp 1364 1368
imp 1369 89
= 7 327
imp 1371 89
all 1372
imp 1373 89
+ 1269 1
= 1375 327
imp 1376 89
imp 1374 1377
imp 1378 89
= 127 5
= 17 1
imp 1381 89
imp 1380 1382
imp 1383 89
imp 1379 1384
imp 1370 1385
all 1386
all 1387
all 1388
all 1389
all 1390
all 1391
imp 1159 1135
imp 1345 1393
imp 617 1394
all 1395
all 1396
all 1397
all 1398
imp 1159 1132
imp 1345 1400
all 1401
all 1402
all 1403
all 1404
+ 142 386
= 1224 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1178 1413
all 1414
all 1415
all 1416
= 127 0
= 5 17
imp 1418 1419
= 184 142
imp 1421 89
all 1422
imp 1423 89
+ 1271 17
= 1425 127
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1424 1430
imp 1431 89
imp 488 1432
imp 1433 89
imp 1420 1434
imp 1435 89
imp 496 1193
all 1437
imp 1438 89
imp 255 1439
imp 1440 89
imp 1441 89
imp 621 1442
imp 1443 89
imp 1322 1444
imp 1436 1445
all 1446
all 1447
all 1448
all 1449
imp 1192 89
all 1451
imp 1452 89
imp 503 1453
all 1454
all 1455
all 1456
all 1453
all 1458
imp 283 1213
imp 390 1460
all 1461
all 1462
all 1463
* 477 1
= 1465 163
imp 1466 89
all 1467
imp 1468 89
imp 283 1469
all 1470
all 1471
all 1472
imp 1145 89
imp 1469 283
imp 1474 1475
all 1476
all 1477
all 1478
= 386 327
imp 1480 89
all 1481
imp 1482 89
= 386 142
imp 1484 89
all 1485
imp 1486 89
= 59 636
imp 1488 89
all 1489
imp 1490 89
imp 496 621
imp 1491 1492
all 1493
imp 1494 89
imp 1487 1495
imp 1496 89
imp 1497 89
imp 1483 1498
imp 1499 89
* 17 327
= 59 1501
imp 1502 89
all 1503
imp 1504 89
* 17 142
= 59 1506
imp 1507 89
all 1508
imp 1509 89
* 17 127
= 59 1511
imp 1512 89
all 1513
imp 1514 89
imp 1510 1515
imp 1505 1516
imp 1500 1517
all 1518
all 1519
all 1520
all 1521
all 1522
all 285
all 1524
imp 272 256
imp 255 1526
all 1527
= 55 17
imp 1529 89
all 1530
imp 1531 89
imp 272 978
imp 255 1533
all 1534
imp 1535 89
imp 97 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1528 1541
all 1542
all 1543
imp 255 256
imp 272 1545
all 1546
= 59 477
imp 1548 89
all 1549
imp 1550 89
imp 1551 255
imp 255 1551
imp 1553 89
imp 1552 1554
imp 1555 89
imp 1547 1556
all 1557
all 1558
all 1559
imp 621 256
imp 272 1561
all 1562
imp 1551 272
imp 272 1551
imp 1565 89
imp 1564 1566
imp 1567 89
imp 1563 1568
all 1569
all 1570
all 1571
= 247 127
imp 1573 89
all 1574
imp 1575 89
imp 257 1146
imp 621 1577
all 1578
imp 1579 89
imp 1576 1580
imp 1581 89
imp 390 89
imp 1583 1213
imp 394 1584
imp 1584 394
imp 1586 89
imp 1585 1587
imp 1588 89
imp 1582 1589
all 1590
all 1591
all 1592
= 1271 5
imp 1594 89
all 1595
imp 1596 89
imp 1597 1296
imp 912 1598
all 1599
all 1600
imp 264 1601
all 1602
all 1603
imp 912 1597
all 1605
imp 1606 390
imp 1582 1607
all 1608
all 1609
all 1610
imp 1213 1381
imp 1381 1213
imp 1613 89
imp 1612 1614
imp 1615 89
imp 279 1616
imp 1582 1617
hyp
spec 291 5 1619
spec 1618 1 1620
mp 264 1621 1619
mp 279 1622 1619
mp 284 1619 1619
intro 1624
intro 1625
mp 287 1623 1626
intro 1627
dne 1628
= 184 814
imp 1630 89
all 1631
imp 1632 89
imp 1633 999
all 1634
all 1635
* 913 5
s 1637
= 789 1638
imp 1639 89
all 1640
imp 1641 89
* 1 1638
+ 1643 127
= 17 1644
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
imp 1642 1649
imp 1650 89
imp 1651 89
imp 1636 1652
imp 1653 89
imp 1654 89
imp 307 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
all 1661
imp 1662 89
imp 1663 1213
all 1664
= 247 142
imp 1666 89
all 1667
imp 1668 89
= 1 142
imp 257 1670
imp 496 1671
all 1672
imp 1673 89
imp 1669 1674
imp 1675 89
= 1238 5
imp 1677 89
all 1678
imp 1679 89
imp 912 1680
all 1681
= 1271 17
imp 1683 89
all 1684
imp 1685 89
imp 1682 1686
imp 1676 1687
all 1688
spec 1610 5 1619
spec 1689 1 1690
spec 1608 17 1691
mp 264 1692 1619
mp 1665 1693 1619
mp 283 1629 1694
intro 1695
intro 1696
intro 1697
gen 1698
gen 1699
gen 1700
intro 1701
imp 807 1073
all 1703
all 1704
imp 1705 901
imp 1706 89
imp 1707 89
imp 307 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
spec 959 5 1619
spec 1719 1 1720
= 1238 142
imp 1722 89
all 1723
imp 1724 89
imp 1680 1725
imp 1103 1726
* 5 847
s 1728
+ 1729 1
= 1730 333
imp 1731 89
all 1732
imp 1733 89
+ 338 1728
= 142 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1734 1740
imp 1741 89
imp 326 1742
imp 807 1743
all 1744
all 1745
imp 1746 901
imp 1747 89
imp 1748 89
imp 307 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
* 636 1
= 1758 5
imp 1759 89
all 1760
imp 1761 89
= 1758 327
imp 1763 89
all 1764
imp 1765 89
imp 1762 1766
imp 1757 1767
all 1768
= 247 327
imp 1770 89
all 1771
imp 1772 89
= 1 327
imp 257 1774
imp 1491 1775
all 1776
imp 1777 89
imp 1773 1778
imp 1779 89
* 643 1
= 1781 5
imp 1782 89
all 1783
imp 1784 89
= 1781 127
imp 1786 89
all 1787
imp 1788 89
imp 1785 1789
imp 912 1790
all 1791
all 1792
imp 1780 1793
spec 1603 127 1619
spec 1794 17 1795
mp 1676 1796 1619
spec 1769 5 1797
spec 1727 1 1798
mp 912 1799 1619
imp 1103 1680
spec 1801 1 1619
mp 912 1802 1619
mp 1597 1800 1803
mp 1296 1619 1804
intro 1805
gen 1806
mp 957 1721 1807
intro 1808
dne 1809
intro 1810
intro 1811
gen 1812
gen 1813
gen 1814
mp 1611 1702 1815
intro 1816
imp 1053 1598
all 1818
imp 1600 1819
all 1820
imp 1213 390
imp 1026 1822
all 1823
ind 1600
= 386 51
imp 1826 89
all 1827
imp 1828 89
spec 982 17 1619
mp 1582 1830 1619
imp 311 897
all 1832
all 1833
imp 1834 1015
imp 1835 89
imp 1836 89
imp 307 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1845 256
spec 1028 5 1619
spec 1846 1 1847
mp 1026 1848 1619
subst 1597 1 51 1849 1619
mp 1829 1831 1850
intro 1851
dne 1852
intro 1853
intro 1854
gen 1855
mp 1824 1825 1856
s 643
= 184 1858
imp 1859 89
all 1860
imp 1861 89
imp 1862 1073
all 1863
all 1864
s 687
* 1866 5
s 1867
= 789 1868
imp 1869 89
all 1870
imp 1871 89
* 1 1868
+ 1873 127
= 17 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1872 1879
imp 1880 89
imp 1881 89
imp 1865 1882
imp 1883 89
imp 1884 89
imp 307 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1633 1743
all 1894
all 1895
imp 1896 1652
imp 1897 89
imp 1898 89
imp 307 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
* 1 142
= 5 1908
imp 1909 89
imp 1907 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1893 1915
imp 917 1743
all 1917
all 1918
imp 1919 1042
imp 1920 89
imp 1921 89
imp 307 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
v n10
* 5 1931
s 1932
+ 1933 1
= 1934 333
imp 1935 89
all 1936
imp 1937 89
+ 338 1932
= 142 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
imp 1938 1944
imp 1945 89
imp 326 1946
imp 1057 1947
all 1948
all 1949
imp 1950 1092
imp 1951 89
imp 1952 89
imp 307 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
* 1 327
= 5 1962
imp 1963 89
imp 1961 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1930 1969
all 1970
spec 1114 17 1619
spec 1971 5 1972
spec 1916 1 1973
mp 1053 1974 1619
imp 1680 89
* 5 142
= 1238 1977
imp 1978 89
all 1979
imp 1980 89
imp 1976 1725
imp 1981 1982
imp 1982 1981
imp 1984 89
imp 1983 1985
= 247 636
imp 1987 89
all 1988
imp 1989 89
= 59 643
imp 1991 89
all 1992
imp 1993 89
= 1 636
imp 257 1995
imp 1994 1996
all 1997
imp 1998 89
imp 1990 1999
imp 2000 89
= 1758 69
imp 2002 89
all 2003
imp 2004 89
= 1758 17
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
imp 2010 1762
imp 2005 2011
imp 2011 2005
imp 2013 89
imp 2012 2014
imp 2015 89
imp 2001 2016
= 247 643
imp 2018 89
all 2019
imp 2020 89
= 59 814
imp 2022 89
all 2023
imp 2024 89
= 1 643
imp 257 2026
imp 2025 2027
all 2028
imp 2029 89
imp 2021 2030
imp 2031 89
= 1781 69
imp 2033 89
all 2034
imp 2035 89
= 1781 17
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
imp 2041 1785
imp 2036 2042
imp 2042 2036
imp 2044 89
imp 2043 2045
imp 2046 89
imp 2032 2047
all 2048
spec 1592 142 1619
spec 2049 1 2050
spec 2017 127 2051
mp 1780 2052 1619
mp 1983 1619 1619
intro 2054
intro 2055
mp 1986 2053 2056
intro 2057
dne 2058
subst 1762 5 1104 1619 1619
mp 1981 2059 2060
mp 1976 2061 1619
mp 1725 1619 2062
intro 2063
imp 1907 1767
spec 2065 1 1619
mp 1103 2066 1619
mp 1680 2067 1619
mp 1725 1619 2068
intro 2069
mp 1976 2064 2070
intro 2071
dne 2072
intro 2073
mp 1105 1619 1619
intro 2075
intro 2076
mp 1107 1619 2077
intro 2078
dne 2079
mp 1105 2074 2080
intro 2081
mp 1103 1619 1619
intro 2083
intro 2084
mp 1107 1619 2085
intro 2086
dne 2087
mp 1103 2082 2088
intro 2089
mp 1108 2090 1619
mp 1725 1619 2091
intro 2092
gen 2093
mp 1110 1975 2094
intro 2095
dne 2096
intro 2097
intro 2098
gen 2099
intro 2100
gen 2101
mp 1821 1857 2102
intro 2103
gen 2104
gen 2105
mp 1604 1817 2106
intro 2107
imp 394 1213
imp 1213 394
imp 2110 89
imp 2109 2111
imp 621 1545
all 2113
imp 496 256
imp 272 2115
all 2116
= 59 161
imp 2118 89
all 2119
imp 2120 89
imp 2121 272
imp 272 2121
imp 2123 89
imp 2122 2124
imp 2125 89
imp 2117 2126
all 2127
spec 1571 5 1619
spec 2128 1 2129
spec 1569 17 2130
mp 1673 1619 1619
intro 2132
intro 2133
mp 1675 1619 2134
intro 2135
dne 2136
spec 1672 1 2137
mp 621 2138 1619
mp 257 2139 1619
subst 621 1 127 2140 1619
mp 1296 1619 2141
intro 2142
dne 2143
intro 2144
intro 2145
gen 2146
mp 2114 2131 2147
mp 2109 1619 1619
intro 2149
intro 2150
mp 2112 2148 2151
intro 2152
dne 2153
mp 394 2154 1619
intro 2155
intro 2156
mp 1585 1619 2157
= 1 69
* 1 17
= 70 2160
spec 66 5 1619
spec 2161 1 2162
refl 59
law 2164
subst 2159 59 64 2163 2165
= 1271 69
imp 2167 89
all 2168
imp 2169 89
imp 1686 2170
= 1238 17
imp 2172 89
all 2173
imp 2174 89
= 1238 69
imp 2176 89
all 2177
imp 2178 89
imp 2175 2179
all 2180
spec 397 17 1619
spec 2181 1 2182
spec 2171 5 2183
mp 1583 1619 1619
mp 1213 2184 2185
subst 1597 64 59 2166 2186
mp 394 1619 2187
intro 2188
= 1271 163
imp 2190 89
all 2191
imp 2192 89
imp 1296 2193
spec 2181 5 2182
spec 2194 1 2195
mp 390 2196 1619
mp 394 1619 2197
intro 2198
mp 1583 2189 2199
intro 2200
dne 2201
intro 2202
mp 1586 2158 2203
intro 2204
intro 2205
gen 2206
gen 2207
gen 2208
mp 1593 2108 2209
intro 2210
imp 1515 272
imp 272 1515
imp 2213 89
imp 2212 2214
* 127 142
= 59 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 255
imp 255 2220
imp 2222 89
imp 2221 2223
imp 2224 89
imp 2117 2225
imp 2121 621
imp 621 2121
imp 2228 89
imp 2227 2229
imp 2230 89
imp 1547 2231
all 2232
spec 1559 5 1619
spec 2233 17 2234
spec 2226 1 2235
mp 1563 2236 1619
mp 2212 1619 1619
intro 2238
intro 2239
mp 2215 2237 2240
intro 2241
dne 2242
* 5 17
= 386 1104
spec 66 17 1619
spec 2245 5 2246
subst 283 69 2244 2247 1619
mp 1515 2243 2248
intro 2249
mp 1564 1619 2250
= 1 477
refl 69
law 2253
subst 2252 69 2244 2247 2254
= 70 127
imp 2256 89
all 2257
imp 2258 89
= 70 163
imp 2260 89
all 2261
imp 2262 89
imp 2259 2263
spec 397 1 1619
spec 396 5 2265
spec 2264 17 2266
mp 272 2267 1619
subst 283 2244 69 2255 2268
intro 2269
mp 1565 2251 2270
intro 2271
intro 2272
gen 2273
gen 2274
gen 2275
mp 1572 2211 2276
intro 2277
* 17 51
spec 53 17 1619
= 59 163
imp 2281 89
all 2282
imp 2283 89
imp 255 978
imp 272 2285
all 2286
imp 2287 89
imp 1532 2288
imp 2289 89
imp 2290 89
imp 97 2291
imp 2292 89
= 55 127
imp 2294 89
all 2295
imp 2296 89
imp 621 978
imp 255 2298
all 2299
imp 2300 89
imp 2297 2301
imp 2302 89
imp 2303 89
imp 1532 2304
imp 2305 89
= 59 1365
imp 2307 89
all 2308
imp 2309 89
* 142 51
= 59 2311
imp 2312 89
all 2313
imp 2314 89
imp 2310 2315
imp 2121 2316
imp 2306 2317
= 55 142
imp 2319 89
all 2320
imp 2321 89
imp 496 978
imp 621 2323
all 2324
imp 2325 89
imp 2322 2326
imp 2327 89
imp 2328 89
imp 2297 2329
imp 2330 89
= 59 2279
imp 2332 89
all 2333
imp 2334 89
imp 1510 2335
imp 1515 2336
imp 2331 2337
all 2338
imp 1491 621
imp 496 2340
all 2341
imp 2342 89
imp 1483 2343
imp 2344 89
imp 2345 89
imp 1487 2346
imp 2347 89
imp 1505 1515
imp 1510 2349
imp 2348 2350
all 2351
all 2352
spec 1522 1 1619
spec 1521 5 2354
spec 2353 51 2355
spec 2339 17 2356
spec 2318 1 2357
spec 1543 1 1619
spec 1542 5 2359
mp 1547 2360 1619
mp 2293 2358 2361
= 2160 70
spec 2282 17 1619
= 1 163
spec 2245 1 2246
refl 70
law 2367
subst 2365 70 2160 2366 2368
mp 2363 2364 2369
intro 2370
mp 2284 2362 2371
mp 1551 2372 1619
subst 283 2279 17 2280 2373
intro 2374
mp 1552 1619 2375
= 70 142
imp 2377 89
all 2378
imp 2379 89
= 70 1269
imp 2381 89
all 2382
imp 2383 89
imp 2380 2384
spec 396 17 2265
spec 2385 5 2386
mp 255 2387 1619
intro 2388
mp 1553 2376 2389
intro 2390
intro 2391
gen 2392
gen 2393
gen 2394
mp 1560 2278 2395
intro 2396
spec 97 5 1619
mp 1532 1619 2398
spec 97 1 1619
mp 97 1619 2400
spec 1524 1 1619
spec 285 51 2402
spec 2113 1 1619
mp 255 2404 1619
mp 272 2405 1619
mp 256 2403 2406
intro 2407
intro 2408
gen 2409
mp 1535 2401 2410
intro 2411
mp 1538 2399 2412
intro 2413
intro 2414
gen 2415
gen 2416
mp 1544 2397 2417
intro 2418
spec 92 5 1619
subst 1213 5 1 1619 2420
intro 2421
gen 2422
gen 2423
mp 1525 2419 2424
intro 2425
imp 1165 89
* 127 636
= 59 2428
imp 2429 89
all 2430
imp 2431 89
= 59 921
imp 2433 89
all 2434
imp 2435 89
* 142 643
= 59 2437
imp 2438 89
all 2439
imp 2440 89
* 142 636
= 59 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 272
imp 2441 2447
all 2448
imp 2449 89
imp 2436 2450
imp 2451 89
imp 2452 89
imp 2432 2453
imp 2454 89
imp 2455 89
all 2456
* 327 814
= 59 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 1184
all 2463
imp 2464 89
imp 272 2465
imp 2466 89
imp 2467 89
imp 2441 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
* 5 127
spec 1458 1977 1619
spec 2473 2474 2475
= 70 2216
imp 2477 89
all 2478
imp 2479 89
= 386 921
imp 2481 89
all 2482
imp 2483 89
= 386 2428
imp 2485 89
all 2486
imp 2487 89
mp 2452 1619 1619
intro 2489
intro 2490
mp 2454 1619 2491
intro 2492
dne 2493
mp 2449 1619 1619
intro 2495
intro 2496
mp 2451 2494 2497
intro 2498
dne 2499
spec 2448 17 2500
= 1501 1501
spec 2486 327 1619
refl 1501
law 2504
mp 2502 2503 2505
intro 2506
mp 2488 2501 2507
= 1506 1506
spec 2482 142 1619
refl 1506
law 2511
mp 2509 2510 2512
intro 2513
mp 2484 2508 2514
* 142 327
= 386 2516
imp 2517 89
all 2518
imp 2519 89
= 70 2516
imp 2521 89
all 2522
imp 2523 89
imp 1213 1597
imp 1296 2525
imp 283 1680
imp 2175 2527
all 2528
spec 1463 17 1619
spec 2529 5 2530
spec 2526 2216 2531
= 386 2442
imp 2533 89
all 2534
imp 2535 89
= 386 2437
imp 2537 89
all 2538
imp 2539 89
* 327 643
= 59 2541
imp 2542 89
all 2543
imp 2544 89
imp 2545 255
imp 2462 2546
= 70 2442
imp 2548 89
all 2549
imp 2550 89
all 2547
imp 2552 89
imp 2551 2553
= 70 2437
imp 2555 89
all 2556
imp 2557 89
imp 2554 89
imp 2559 89
imp 2558 2560
mp 2559 1619 1619
intro 2562
intro 2563
mp 2561 1619 2564
intro 2565
dne 2566
mp 2552 1619 1619
intro 2568
intro 2569
mp 2554 2567 2570
intro 2571
dne 2572
spec 2547 17 2573
mp 2540 2574 1619
mp 2536 2575 1619
mp 390 2532 2576
* 327 636
= 59 2578
imp 2579 89
all 2580
imp 2581 89
* 327 17
* 2583 1
= 2584 1236
imp 2585 89
all 2586
imp 2587 89
imp 283 2588
* 636 17
* 2590 1
* 636 5
= 2591 2592
imp 2593 89
all 2594
imp 2595 89
imp 283 2596
all 2597
spec 1472 127 1619
spec 2598 1 2599
spec 2589 142 2600
imp 1994 1491
imp 2025 2602
= 1238 636
imp 2604 89
all 2605
imp 2606 89
all 2603
imp 2608 89
imp 2607 2609
= 1238 643
imp 2611 89
all 2612
imp 2613 89
imp 2610 89
imp 2615 89
imp 2614 2616
mp 2615 1619 1619
intro 2618
intro 2619
mp 2617 1619 2620
intro 2621
dne 2622
mp 2608 1619 1619
intro 2624
intro 2625
mp 2610 2623 2626
intro 2627
dne 2628
spec 2603 1 2629
* 1269 1
= 2631 2437
imp 2632 89
all 2633
imp 2634 89
imp 1418 89
= 142 0
imp 2637 89
imp 2588 283
imp 2638 2639
= 327 0
imp 2641 89
imp 2596 283
imp 2642 2643
all 2644
spec 1478 127 1619
spec 2645 1 2646
spec 2640 636 2647
mp 2636 2648 1619
= 1 1269
refl 386
law 2651
subst 2650 386 5 1619 2652
mp 2558 1619 1619
intro 2654
intro 2655
mp 2561 1619 2656
intro 2657
dne 2658
subst 2462 5 386 2653 2659
mp 2635 2649 2660
mp 1994 2630 2661
= 2631 2442
imp 2663 89
all 2664
imp 2665 89
spec 2640 327 2647
mp 2636 2667 1619
mp 2551 1619 1619
intro 2669
intro 2670
mp 2554 2567 2671
intro 2672
dne 2673
subst 2545 5 386 2653 2674
mp 2666 2668 2675
mp 1491 2662 2676
mp 496 2601 2677
subst 2582 386 5 1619 2678
mp 2524 2577 2679
mp 2520 1619 2680
intro 2681
gen 2682
mp 1212 2515 2683
intro 2684
dne 2685
mp 2480 1619 2686
intro 2687
gen 2688
mp 2457 2476 2689
intro 2690
dne 2691
mp 1515 1619 2692
intro 2693
= 1 1511
= 1104 0
refl 5
law 2697
subst 258 5 0 1619 2698
spec 49 17 1619
subst 2696 0 5 2699 2700
refl 2244
law 2702
subst 2695 2244 0 2701 2703
spec 102 1 1619
subst 283 0 2244 2704 2705
mp 1515 1619 2706
intro 2707
mp 2427 2694 2708
intro 2709
dne 2710
intro 2711
intro 2712
intro 2713
gen 2714
gen 2715
gen 2716
gen 2717
gen 2718
mp 1523 2426 2719
intro 2720
spec 388 1 1619
= 142 208
imp 2723 89
all 2724
spec 213 127 1619
mp 2636 2726 1619
= 163 17
* 163 208
= 2729 235
* 161 208
* 127 208
= 2731 2732
= 161 127
imp 2733 2734
* 327 127
* 2736 208
= 2737 236
= 2736 5
imp 2738 2739
all 2740
spec 244 163 1619
spec 2741 17 2742
spec 2735 1 2743
* 161 1
= 2745 386
* 161 327
= 2747 1
* 1365 5
* 327 142
* 2750 17
= 2751 1
= 1238 1962
spec 66 142 1619
spec 2753 17 2754
subst 2752 161 1506 2755 1619
* 5 2216
= 1 2751
* 2216 5
* 2516 17
= 2760 1
* 127 1977
* 142 1501
= 2763 1
* 2474 142
* 1506 1
* 17 1271
= 2766 2767
* 163 1
* 127 59
= 2769 2770
all 2771
spec 86 5 1619
spec 2772 127 2773
spec 2768 142 2774
* 163 142
= 2747 1962
= 1271 1908
spec 66 127 1619
spec 2778 5 2779
refl 2776
law 2781
subst 2777 163 2474 2780 2782
= 1 2747
* 142 70
= 2745 2785
* 1236 1
* 327 59
= 2787 2788
all 2789
spec 86 127 1619
spec 2790 5 2791
spec 2786 142 2792
subst 2784 2776 2762 2793 2782
subst 2764 2776 2765 2783 2794
subst 2764 2765 2757 2775 2795
* 127 1269
* 142 2583
= 2798 1271
spec 2753 5 2754
refl 2797
law 2801
subst 2799 1269 1977 2800 2802
* 2516 1
* 142 1238
= 2804 2805
spec 2790 142 2791
spec 2806 5 2807
subst 2761 2797 2762 2803 2808
subst 2761 2762 2757 2796 2809
= 2751 2160
spec 2753 127 2754
refl 2749
law 2813
subst 2811 1365 2216 2812 2814
subst 2752 2759 2757 2810 2815
subst 2758 2749 2757 2816 2814
subst 2748 2765 2757 2775 2783
subst 2748 2757 2749 2817 2818
subst 2748 2749 1506 2756 2819
subst 2746 142 208 1619 2820
mp 2730 2744 2821
mp 2728 1619 2822
intro 2823
gen 2824
mp 2725 2727 2825
intro 2826
dne 2827
mp 280 2722 2828
intro 2829
mp 390 1619 2830
intro 2831
gen 2832
mp 1468 1619 2833
intro 2834
dne 2835
intro 2836
intro 2837
gen 2838
gen 2839
gen 2840
mp 1479 2721 2841
intro 2842
* 1365 1
= 2844 161
imp 2845 89
all 2846
imp 2847 89
spec 2846 1 1619
= 2749 1
* 127 70
* 142 163
= 2852 1271
refl 2851
law 2854
subst 2853 70 5 1619 2855
* 1 1511
= 1 2852
= 2852 1
* 127 2160
* 142 2474
= 2861 1
* 1 477
* 5 1365
= 2864 59
spec 2778 17 2779
refl 2863
law 2867
subst 2865 477 1511 2866 2868
* 1104 17
* 1977 1
* 5 1271
= 2871 2872
spec 86 1 1619
spec 85 127 2874
spec 2873 17 2875
* 386 17
* 1269 127
= 2878 1104
spec 2778 1 2779
refl 2877
law 2881
subst 2879 386 1104 2880 2882
= 1 2878
* 142 59
= 2631 2885
spec 2790 1 2791
spec 2886 17 2887
subst 2884 2877 2860 2888 2882
subst 2862 2877 2870 2883 2889
subst 2862 2870 2863 2876 2890
subst 2862 2863 2857 2869 2891
subst 2853 70 2160 2366 2855
subst 2859 2860 2857 2892 2893
subst 2858 2851 2857 2894 2855
* 1511 1
= 2759 1
* 17 1104
= 2762 1
* 2160 127
* 2474 1
* 5 386
= 2901 2902
spec 85 17 2874
spec 2903 127 2904
* 70 127
= 2776 1908
refl 2906
law 2908
subst 2907 70 2160 2366 2909
= 1 2776
all 2886
spec 86 17 1619
spec 2912 1 2913
spec 2771 127 2914
subst 2911 2906 2898 2915 2909
subst 2899 2906 2900 2910 2916
subst 2899 2900 2857 2905 2917
* 17 386
= 2797 386
refl 2919
law 2921
subst 2920 386 1104 2880 2922
* 2216 1
* 127 1271
= 2924 2925
spec 2912 127 2913
spec 2926 1 2927
subst 2897 2919 2898 2923 2928
subst 2897 2898 2857 2918 2929
= 2749 64
refl 1465
law 2932
subst 2931 477 1511 2866 2933
subst 2850 2896 2857 2930 2934
subst 2850 2857 2851 2895 2935
subst 2850 2851 163 2856 2936
mp 1466 2849 2937
intro 2938
mp 2848 1619 2939
intro 2940
gen 2941
mp 282 1619 2942
intro 2943
dne 2944
intro 2945
gen 2946
gen 2947
gen 2948
mp 1473 2843 2949
intro 2950
= 1238 127
imp 2952 89
all 2953
imp 2954 89
= 2885 17
spec 2953 59 1619
* 327 69
= 2958 1
* 2583 5
= 2960 1
= 2960 64
refl 2631
law 2963
subst 2962 1269 127 1619 2964
subst 2961 386 17 1619 2965
= 1 2960
* 327 70
= 2584 2968
* 2592 1
* 636 59
= 2970 2971
all 2972
spec 86 142 1619
spec 2973 5 2974
spec 2969 1 2975
subst 2967 2631 2885 2976 2964
subst 2959 2631 17 2966 2977
mp 2956 2957 2978
intro 2979
mp 2955 1619 2980
intro 2981
gen 2982
mp 389 1619 2983
intro 2984
dne 2985
mp 1686 1619 2986
intro 2987
gen 2988
mp 389 1619 2989
intro 2990
dne 2991
intro 2992
intro 2993
gen 2994
gen 2995
gen 2996
mp 1464 2951 2997
intro 2998
= 25 17
imp 3000 89
all 3001
imp 3002 89
= 128 127
imp 3004 89
all 3005
imp 3006 89
imp 496 1184
all 3008
imp 3009 89
imp 272 3010
imp 3011 89
imp 3012 89
imp 621 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3007 3018
= 25 142
imp 3020 89
all 3021
imp 3022 89
imp 3023 1453
all 3024
spec 1456 5 1619
spec 3025 5 3026
spec 3019 1 3027
spec 107 5 1619
mp 3003 3028 3029
gen 3030
gen 3031
mp 1459 2999 3032
intro 3033
= 25 427
imp 3035 89
all 3036
imp 3037 89
imp 3038 1453
all 3039
all 3040
imp 1456 3041
all 3042
= 25 0
imp 3044 89
all 3045
imp 3046 89
imp 3047 1453
all 3048
all 3049
ind 1456
imp 255 1121
all 3052
imp 3053 89
imp 92 3054
imp 3055 89
imp 3056 89
imp 272 3057
imp 3058 89
spec 1451 1 1619
= 70 17
imp 3061 89
all 3062
imp 3063 89
imp 255 255
imp 272 3065
all 3066
imp 3067 89
imp 3064 3068
imp 3069 89
imp 3070 89
imp 283 3071
imp 3072 89
spec 1119 5 1619
mp 3047 3074 1619
subst 258 5 0 3075 2698
spec 1129 1 1619
subst 3073 0 5 3076 3077
mp 3059 3060 3078
intro 3079
intro 3080
gen 3081
gen 3082
mp 3050 3051 3083
imp 1145 273
= 1148 17
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 547 3090
imp 3091 89
imp 617 3092
imp 3093 89
imp 3085 3094
imp 3095 89
imp 3096 89
all 3097
spec 1182 1 1619
spec 1181 5 3099
imp 1444 89
all 3101
imp 3102 89
imp 1322 89
all 3104
= 25 327
imp 3106 89
all 3107
imp 3108 89
imp 3109 1453
= 25 636
imp 3111 89
all 3112
imp 3113 89
imp 3114 1453
all 3115
spec 3116 1 1619
spec 3110 17 3117
= 7 685
imp 3119 89
all 3120
imp 3121 89
spec 400 1 1619
spec 399 127 3123
= 128 685
imp 3125 89
all 3126
imp 3127 89
imp 759 201
imp 1424 3129
= 789 17
imp 3131 89
all 3132
imp 3133 89
= 789 5
imp 3135 89
all 3136
imp 3137 89
imp 123 3138
imp 3134 3139
all 3140
spec 140 208 1619
spec 3141 17 3142
spec 3130 427 3143
mp 3093 1619 1619
intro 3145
intro 3146
mp 3095 1619 3147
intro 3148
dne 3149
= 0 17
imp 3151 89
= 2 127
imp 3153 89
all 3154
imp 3155 89
= 0 1
imp 3157 89
imp 3158 377
imp 112 3159
spec 225 0 1619
spec 3160 17 3161
spec 112 17 1619
mp 3156 3162 3163
refl 0
law 3165
subst 206 0 17 1619 3166
mp 1145 1619 3167
intro 3168
mp 3152 3164 3169
mp 617 3150 3170
mp 547 1619 1619
intro 3172
intro 3173
mp 3091 3171 3174
intro 3175
dne 3176
mp 547 3144 3177
mp 3128 3178 1619
mp 3122 3124 3179
mp 492 3118 3180
imp 1491 1306
all 3182
imp 3183 89
imp 621 3184
imp 3185 89
imp 3186 89
imp 496 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
spec 3190 1 1619
= 17 127
imp 2637 3194
= 364 327
imp 3196 89
all 3197
imp 3198 89
+ 1238 127
= 3200 142
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 1364 3205
imp 3206 89
imp 3199 3207
imp 3208 89
imp 3195 3209
imp 3210 89
imp 1491 272
imp 621 3212
all 3213
imp 3214 89
imp 496 3215
imp 3216 89
imp 3217 89
imp 255 3218
imp 3219 89
imp 3220 3189
imp 3211 3221
= 5 142
imp 2641 3223
= 364 636
imp 3225 89
all 3226
imp 3227 89
+ 1758 17
= 3229 327
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 807 3234
imp 3235 89
imp 3228 3236
imp 3237 89
imp 3224 3238
imp 3239 89
imp 1994 272
imp 255 3241
all 3242
imp 3243 89
imp 1491 3244
imp 3245 89
imp 3246 89
imp 272 3247
imp 3248 89
imp 1994 3212
all 3250
imp 3251 89
imp 496 3252
imp 3253 89
imp 3254 89
imp 1491 3255
imp 3256 89
imp 3249 3257
imp 3240 3258
all 3259
= 636 0
imp 3261 1419
= 364 643
imp 3263 89
all 3264
imp 3265 89
+ 1781 17
= 3267 127
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
imp 1057 3272
imp 3273 89
imp 3266 3274
imp 3275 89
imp 3262 3276
imp 3277 89
imp 2025 272
imp 255 3279
all 3280
imp 3281 89
imp 1994 3282
imp 3283 89
imp 3284 89
imp 272 3285
imp 3286 89
imp 2025 1193
all 3288
imp 3289 89
imp 255 3290
imp 3291 89
imp 3292 89
imp 1994 3293
imp 3294 89
imp 3287 3295
imp 3278 3296
all 3297
all 3298
spec 1449 127 1619
spec 3299 17 3300
spec 3260 5 3301
spec 3222 1 3302
mp 1436 3303 1619
mp 1322 3304 1619
mp 1444 3193 3305
intro 3306
mp 3192 1619 3307
intro 3308
gen 3309
mp 3105 3181 3310
intro 3311
dne 3312
mp 3103 1619 3313
intro 3314
gen 3315
mp 3098 3100 3316
intro 3317
dne 3318
mp 1453 1619 3319
intro 3320
subst 3073 0 5 2699 3077
mp 3059 3060 3322
intro 3323
mp 1453 1619 3324
intro 3325
mp 2427 3321 3326
intro 3327
dne 3328
intro 3329
gen 3330
gen 3331
intro 3332
gen 3333
mp 3043 3084 3334
mp 1457 3034 3335
intro 3336
imp 496 3212
all 3338
imp 3339 89
imp 496 3340
imp 3341 89
imp 3342 89
imp 621 3343
imp 3344 89
imp 3345 3189
imp 1491 1184
all 3347
imp 3348 89
imp 272 3349
imp 3350 89
imp 3351 89
imp 496 3352
imp 3353 89
imp 255 3212
all 3355
imp 3356 89
imp 496 3357
imp 3358 89
imp 3359 89
imp 272 3360
imp 3361 89
imp 3354 3362
all 3363
spec 1204 17 1619
spec 3364 127 3365
spec 3346 1 3366
+ 142 1238
= 1247 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
+ 142 2592
+ 327 1758
= 3376 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3220 3345
imp 3384 3385
* 643 5
+ 327 3387
+ 127 1781
= 3388 3389
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 496 3241
all 3397
imp 3398 89
imp 1491 3399
imp 3400 89
imp 3401 89
imp 621 3402
imp 3403 89
imp 3404 3249
imp 3396 3405
all 3406
* 814 5
+ 142 3408
* 814 1
+ 127 3410
= 3409 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 621 3279
all 3419
imp 3420 89
imp 1994 3421
imp 3422 89
imp 3423 89
imp 255 3424
imp 3425 89
imp 3426 3287
imp 3418 3427
all 3428
all 3429
spec 1327 127 1619
spec 3430 5 3431
spec 3407 17 3432
spec 3386 1 3433
imp 2637 1146
+ 1238 5
= 3436 142
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 1374 3441
imp 3442 89
imp 3199 3443
imp 3444 89
imp 3435 3445
imp 3446 89
+ 17 2592
= 3448 3377
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3447 3455
imp 1165 1670
= 1167 327
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 507 3462
imp 3463 89
imp 373 3464
imp 3465 89
imp 3457 3466
imp 3467 89
+ 636 386
= 1224 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3468 3476
all 3477
spec 1416 17 1619
spec 3478 127 3479
spec 3456 5 3480
mp 1436 3481 1619
mp 3375 3434 3482
mp 1322 3483 1619
mp 1314 3367 3484
intro 3485
intro 3486
gen 3487
gen 3488
gen 3489
gen 3490
mp 1450 3337 3491
intro 3492
imp 1145 206
+ 163 1
= 3495 142
imp 3496 89
imp 1333 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 617 3502
imp 3503 89
imp 3494 3504
imp 3505 89
imp 3506 89
all 3507
= 1131 327
imp 3509 89
imp 547 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 373 3515
imp 3516 89
imp 1351 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
spec 1359 17 1619
spec 3522 5 3523
+ 327 1271
= 1270 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
spec 3530 1 1619
+ 5 70
* 17 0
+ 127 3535
= 3534 3536
spec 1408 0 1619
= 1224 1
+ 163 17
= 3540 1
* 127 0
+ 142 3542
= 1 3543
= 3543 1
+ 127 0
add0 127
law 3547
= 3543 143
mul0 17
law 3550
refl 3536
law 3552
subst 3549 3535 0 3551 3553
subst 3545 3546 127 3548 3554
subst 3544 3536 127 3555 3553
= 5 127
imp 1145 3557
+ 386 17
= 3559 142
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 864 3564
imp 3565 89
imp 617 3566
imp 3567 89
imp 3558 3568
imp 3569 89
imp 1418 1165
= 162 327
imp 3572 89
imp 1374 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 488 3578
imp 3579 89
imp 3571 3580
imp 3581 89
imp 1418 1670
+ 1271 5
= 3584 327
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 1333 3589
imp 3590 89
imp 488 3591
imp 3592 89
imp 3583 3593
imp 3594 89
imp 3595 3496
imp 3582 3596
imp 2637 1165
= 7 636
imp 3599 89
all 3600
imp 3601 89
+ 2583 1
= 3603 636
imp 3604 89
imp 3602 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3199 3610
imp 3611 89
imp 3598 3612
imp 3613 89
imp 2637 1774
= 3436 636
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
imp 1374 3620
imp 3621 89
imp 3199 3622
imp 3623 89
imp 3615 3624
imp 3625 89
imp 3626 1376
imp 3614 3627
all 3628
= 1334 643
imp 3630 89
imp 1333 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 617 3636
imp 3637 89
imp 1329 3638
imp 3639 89
imp 1145 1995
= 1148 643
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 547 3646
imp 3647 89
imp 617 3648
imp 3649 89
imp 3641 3650
imp 3651 89
= 1131 636
imp 3652 3653
imp 3640 3654
all 3655
all 3656
spec 1404 127 1619
spec 3657 17 3658
spec 3629 1 3659
spec 3597 5 3660
mp 3506 3661 1619
mp 3570 3662 1619
subst 3541 127 3536 3556 3663
+ 2160 5
= 1 3540
= 3540 42
refl 1167
law 3668
subst 3667 70 2160 2366 3669
subst 3666 1167 3665 3670 3669
+ 5 2160
= 25 42
spec 15 5 1619
spec 3673 2160 3674
= 1224 25
refl 3534
law 3677
subst 3676 70 2160 2366 3678
subst 3539 3672 3665 3675 3679
subst 3539 3665 1167 3671 3680
subst 3539 1167 3536 3664 3681
mp 3537 3538 3682
intro 3683
mp 1410 3533 3684
intro 3685
mp 3532 1619 3686
intro 3687
gen 3688
mp 3508 3524 3689
intro 3690
dne 3691
intro 3692
gen 3693
gen 3694
gen 3695
mp 1417 3493 3696
intro 3697
imp 1418 1145
+ 1365 1
= 3700 327
imp 3701 89
imp 1374 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 488 3707
imp 3708 89
imp 3699 3709
imp 3710 89
imp 3595 1338
imp 3711 3712
imp 488 3713
imp 3626 1379
imp 3614 3715
imp 3199 3716
all 3717
imp 3653 89
imp 547 3719
imp 3720 89
imp 3652 3721
imp 3640 3722
imp 617 3723
all 3724
all 3725
spec 1398 127 1619
spec 3726 17 3727
spec 3718 5 3728
spec 3714 1 3729
mp 617 3730 3170
mp 1345 3731 1619
mp 1159 3732 1619
mp 1132 1619 1619
intro 3734
intro 3735
mp 1134 3733 3736
intro 3737
dne 3738
mp 1132 1619 3739
intro 3740
= 569 1
mp 1147 1619 1619
intro 3743
intro 3744
mp 1158 1619 3745
intro 3746
dne 3747
mp 1145 3748 1619
spec 3 1 1619
= 569 13
= 477 1
* 0 5
spec 49 5 1619
= 477 2160
subst 3755 17 0 1619 2254
subst 3752 3753 0 3754 3756
refl 1131
law 3758
subst 3751 69 0 3757 3759
subst 3742 2 1 3750 3760
subst 3742 1 127 3749 3761
mp 1132 1619 3762
intro 3763
mp 1474 3741 3764
intro 3765
dne 3766
intro 3767
intro 3768
gen 3769
gen 3770
gen 3771
gen 3772
mp 1405 3698 3773
intro 3774
mp 1342 1619 1619
intro 3776
intro 3777
mp 1344 1619 3778
intro 3779
dne 3780
mp 617 3781 1619
= 569 142
imp 3783 89
imp 1424 3784
imp 3785 89
= 1425 327
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
imp 1424 3791
imp 3792 89
imp 1364 3788
imp 3794 89
+ 2750 1
= 3796 636
imp 3797 89
imp 3602 3798
imp 3799 89
= 127 1
imp 1419 89
imp 3801 3802
+ 1365 5
= 3804 327
imp 3805 89
imp 635 3806
imp 3807 89
= 789 636
imp 3809 89
all 3810
imp 3811 89
+ 2750 17
= 3813 636
imp 3814 89
imp 3812 3815
imp 3816 89
+ 1236 1
= 3818 636
imp 3819 89
imp 3602 3820
imp 3821 89
= 142 5
imp 3823 1382
imp 3824 89
imp 3822 3825
imp 3817 3826
= 686 643
imp 3828 89
all 3829
imp 3830 89
* 636 327
+ 3832 127
= 3833 643
imp 3834 89
imp 3831 3835
imp 3836 89
= 7 643
imp 3838 89
all 3839
imp 3840 89
+ 2592 1
= 3842 643
imp 3843 89
imp 3841 3844
imp 3845 89
= 327 5
imp 3801 89
imp 3847 3848
imp 3849 89
imp 3846 3850
imp 3837 3851
all 3852
= 789 814
imp 3854 89
all 3855
imp 3856 89
* 643 636
+ 3858 17
= 3859 814
imp 3860 89
imp 3857 3861
imp 3862 89
= 7 814
imp 3864 89
all 3865
imp 3866 89
+ 3387 1
= 3868 814
imp 3869 89
imp 3867 3870
imp 3871 89
= 636 5
imp 3873 1382
imp 3874 89
imp 3872 3875
imp 3863 3876
all 3877
all 3878
= 789 847
imp 3880 89
all 3881
imp 3882 89
* 814 127
+ 3884 17
= 3885 847
imp 3886 89
imp 3883 3887
imp 3888 89
= 7 847
imp 3890 89
all 3891
imp 3892 89
+ 3408 1
= 3894 847
imp 3895 89
imp 3893 3896
imp 3897 89
imp 3898 1384
imp 3889 3899
all 3900
all 3901
all 3902
= 1366 1931
imp 3904 89
imp 1364 3905
imp 3906 89
= 1375 1931
imp 3908 89
imp 1374 3909
imp 3910 89
imp 3911 1384
imp 3907 3912
all 3913
all 3914
all 3915
all 3916
spec 1391 327 1619
spec 3917 142 3918
spec 3903 127 3919
spec 3879 5 3920
spec 3853 1 3921
spec 3827 17 3922
mp 3808 3923 1619
mp 3795 3924 1619
mp 1419 1619 1619
intro 3926
intro 3927
mp 3803 3925 3928
intro 3929
dne 3930
subst 3800 5 17 3931 1619
intro 3932
mp 1364 1619 1619
mp 3787 3934 1619
intro 3935
mp 3795 3933 3936
mp 1370 1619 3937
intro 3938
gen 3939
mp 3789 1619 3940
intro 3941
dne 3942
intro 3943
mp 3790 1619 1619
intro 3945
intro 3946
mp 3792 1619 3947
intro 3948
dne 3949
mp 3790 3944 3950
intro 3951
mp 1424 1619 1619
intro 3953
intro 3954
mp 3792 1619 3955
intro 3956
dne 3957
mp 1424 3952 3958
intro 3959
imp 1418 3223
imp 488 3793
imp 3962 89
imp 3961 3963
mp 3962 1619 1619
intro 3965
intro 3966
mp 3964 1619 3967
intro 3968
dne 3969
mp 488 3970 1619
mp 3793 3960 3971
intro 3972
mp 1335 1619 1619
intro 3974
intro 3975
mp 1337 1619 3976
intro 3977
dne 3978
mp 1335 3973 3979
intro 3980
mp 1333 1619 1619
intro 3982
intro 3983
mp 1337 1619 3984
intro 3985
dne 3986
mp 1333 3981 3987
intro 3988
mp 1338 3989 1619
mp 3786 1619 3990
intro 3991
gen 3992
mp 1340 3782 3993
intro 3994
dne 3995
intro 3996
intro 3997
intro 3998
gen 3999
gen 4000
gen 4001
gen 4002
mp 1399 3775 4003
intro 4004
= 327 208
imp 4006 89
all 4007
spec 466 142 1619
= 364 427
imp 4010 89
all 4011
imp 4012 89
= 364 685
imp 4014 89
all 4015
imp 4016 89
= 686 5
imp 4018 89
all 4019
imp 4020 89
imp 4021 377
imp 4017 4022
imp 123 377
imp 373 4024
all 4025
spec 140 51 1619
spec 4026 183 4027
spec 4023 142 4028
imp 112 368
spec 190 0 1619
spec 4030 17 4031
mp 3156 4032 3163
mp 4013 4029 4033
intro 3934
intro 4035
mp 1369 1619 4036
intro 4037
dne 4038
mp 1364 4034 4039
mp 3199 4009 4040
= 142 17
imp 1380 89
imp 4042 4043
imp 4044 89
= 686 6
imp 4046 89
all 4047
imp 4048 89
* 208 142
+ 4050 127
= 4051 636
imp 4052 89
imp 4049 4053
imp 4054 89
* 208 17
+ 4056 5
= 4057 636
imp 4058 89
imp 188 4059
imp 4060 89
= 128 327
imp 4062 89
all 4063
imp 4064 89
+ 327 1
= 4066 127
imp 4067 89
all 4068
imp 4069 89
+ 636 1
= 4071 5
imp 4072 89
all 4073
imp 4074 89
= 8 636
imp 4076 89
all 4077
imp 4078 89
= 327 1
imp 4079 4080
imp 4075 4081
spec 229 142 1619
spec 4082 17 4083
= 789 183
imp 4085 89
all 4086
imp 4087 89
* 6 127
+ 4089 17
= 4090 643
+ 58 142
= 4092 643
imp 4093 492
imp 4091 4094
imp 4088 4095
= 686 427
imp 4097 89
all 4098
imp 4099 89
* 183 5
+ 4101 127
= 4102 814
* 183 1
+ 4104 327
= 4105 814
imp 4106 219
imp 4103 4107
imp 4100 4108
all 4109
+ 687 1
= 4111 685
imp 4112 89
all 4113
imp 4114 89
* 427 5
+ 4116 142
= 4117 847
= 711 847
imp 4119 219
imp 4118 4120
imp 4115 4121
all 4122
all 4123
= 693 1931
= 696 1931
imp 4126 219
imp 4125 4127
imp 691 4128
all 4129
all 4130
all 4131
v n11
= 693 4133
= 696 4133
imp 4135 219
imp 4134 4136
imp 691 4137
all 4138
all 4139
all 4140
all 4141
spec 705 636 1619
spec 4142 1 4143
spec 4132 5 4144
spec 4124 127 4145
spec 4110 17 4146
spec 4096 142 4147
mp 188 4148 1619
mp 4058 4149 1619
mp 4052 4150 1619
mp 4070 4084 4151
= 4111 183
imp 4153 89
all 4154
imp 4155 89
* 6 327
+ 4157 142
= 4158 643
+ 58 17
= 4160 643
imp 4161 4079
imp 4159 4162
imp 4156 4163
+ 913 1
= 4165 427
imp 4166 89
all 4167
imp 4168 89
+ 4101 327
= 4170 814
+ 4104 127
= 4172 814
imp 4173 219
imp 4171 4174
imp 4169 4175
all 4176
+ 1858 1
= 4178 685
imp 4179 89
all 4180
imp 4181 89
+ 4116 636
= 4183 847
imp 4184 4120
imp 4182 4185
all 4186
all 4187
spec 4132 127 4144
spec 4188 5 4189
spec 4177 142 4190
spec 4164 17 4191
mp 4049 4192 1619
mp 4052 4193 1619
mp 4058 4194 1619
mp 4065 4152 4195
mp 4042 1619 4196
+ 4050 5
= 4051 4198
+ 1 142
= 4200 42
imp 4201 4042
+ 1 327
= 4203 13
imp 4204 3847
all 4205
spec 46 127 1619
spec 4206 5 4207
spec 4202 4050 4208
= 4158 1
= 643 1
= 4090 4160
refl 142
law 4213
subst 1774 142 17 4196 4214
refl 4057
law 4216
subst 4212 17 142 4215 4217
= 1 4090
subst 4219 4057 636 1619 4217
subst 4211 4057 4198 4218 4220
subst 4210 636 4198 4221 1619
mp 4199 4209 4222
mp 1380 4197 4223
intro 4224
intro 4225
mp 4058 1619 1619
intro 4227
intro 4228
mp 4060 1619 4229
intro 4230
dne 4231
mp 4058 4226 4232
intro 4233
mp 188 1619 1619
intro 4235
intro 4236
mp 4060 1619 4237
intro 4238
dne 4239
mp 188 4234 4240
intro 4241
+ 1104 17
= 4243 643
imp 4244 89
imp 3138 4245
imp 4246 89
subst 4247 327 208 1619 1619
mp 4061 4242 4248
intro 4249
mp 4052 1619 1619
intro 4251
intro 4252
mp 4054 1619 4253
intro 4254
dne 4255
mp 4052 4250 4256
intro 4257
mp 4049 1619 1619
intro 4259
intro 4260
mp 4054 1619 4261
intro 4262
dne 4263
mp 4049 4258 4264
intro 4265
= 4111 5
imp 4267 89
all 4268
imp 4269 89
+ 1962 142
= 4271 643
imp 4272 89
imp 4270 4273
imp 4274 89
subst 4275 327 208 1619 1619
mp 4055 4266 4276
mp 4045 1619 4277
intro 4278
gen 4279
mp 4008 4041 4280
intro 4281
dne 4282
intro 4283
intro 4284
gen 4285
gen 4286
gen 4287
gen 4288
gen 4289
gen 4290
mp 1392 4005 4291
intro 4292
= 1131 142
imp 4294 89
imp 547 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 377 4303
spec 1143 5 1619
spec 4304 1 4305
spec 3160 1 3161
spec 112 1 1619
mp 112 4307 4308
subst 206 0 1 1619 3166
mp 206 1619 4310
intro 4311
mp 3158 4309 4312
mp 377 4306 4313
imp 3508 89
imp 1418 206
imp 1379 89
all 4317
imp 4318 89
imp 488 4319
imp 4320 89
imp 4316 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
spec 4324 5 1619
imp 1338 3711
imp 1379 3614
all 4329
imp 3721 3640
all 4331
all 4332
spec 1349 127 1619
spec 4333 17 4334
spec 4330 5 4335
spec 4328 1 4336
mp 1135 4337 1619
mp 1345 4327 4338
intro 4339
mp 4326 1619 4340
intro 4341
gen 4342
mp 1137 1619 4343
intro 4344
dne 4345
mp 4315 1619 4346
intro 4347
gen 4348
mp 1140 4314 4349
intro 4350
dne 4351
mp 1358 1619 4352
intro 4353
= 0 0
imp 206 4355
* 5 0
+ 4357 1
= 4358 17
imp 4359 89
imp 507 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 377 4365
imp 4366 89
imp 4356 4367
imp 4368 89
spec 1356 0 1619
intro 3166
mp 4356 1619 4371
imp 377 3158
spec 204 0 1619
spec 4373 1 4374
mp 377 4375 1619
refl 1
law 4377
subst 273 1 0 1619 4378
mp 3157 4376 4379
intro 4380
dne 4381
intro 4382
mp 4366 4372 4383
intro 4384
mp 4369 4370 4385
intro 4386
mp 1358 1619 4387
intro 4388
mp 207 4354 4389
intro 4390
dne 4391
gen 4392
gen 4393
mp 1360 4293 4394
intro 4395
spec 4373 17 4374
= 364 183
imp 4398 89
all 4399
imp 4400 89
imp 201 377
imp 4401 4402
spec 4026 208 4027
spec 4403 17 4404
spec 4030 1 4031
mp 112 4406 4308
mp 368 4405 4407
mp 1134 1619 3174
intro 4409
dne 4410
mp 547 4408 4411
mp 617 4397 4412
refl 17
law 4414
subst 1146 17 0 1619 4415
mp 3151 4413 4416
intro 4417
dne 4418
intro 4419
mp 1329 1619 4420
spec 1339 1 1619
mp 1135 4422 1619
intro 4423
intro 4424
mp 1342 4421 4425
intro 4426
intro 4427
gen 4428
gen 4429
gen 4430
gen 4431
mp 1350 4396 4432
intro 4433
+ 127 69
+ 0 70
= 4435 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
spec 1234 1 1619
spec 1233 5 4444
+ 142 69
= 4446 4436
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
+ 142 70
= 4435 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
+ 142 163
+ 327 386
= 4462 4463
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
+ 327 163
+ 17 386
= 4471 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
= 4462 4472
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4479 4486
imp 4470 4487
+ 327 1269
= 4489 1281
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
= 4489 1272
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 1279 4503
imp 4496 4504
all 4505
spec 1267 1 1619
spec 1266 5 4507
spec 4506 17 4508
spec 4488 0 4509
+ 127 70
= 4446 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
= 1224 4463
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4479 4525
spec 1291 1 1619
spec 1290 17 4527
spec 4526 5 4528
= 70 327
imp 4530 89
all 4531
imp 4532 89
+ 327 2592
+ 17 1758
= 4534 4535
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 4479
imp 4533 4543
= 386 636
imp 4545 89
all 4546
imp 4547 89
+ 127 3387
+ 17 1781
= 4549 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 1279
imp 4548 4558
all 4559
spec 1301 1 1619
spec 1300 127 4561
spec 4560 17 4562
spec 4544 5 4563
mp 1311 1619 1619
intro 4565
intro 4566
mp 1313 1619 4567
intro 4568
dne 4569
mp 621 1619 1619
intro 4571
intro 4572
mp 1310 4570 4573
intro 4574
dne 4575
mp 621 4564 4576
mp 1246 4577 1619
mp 4518 4529 4578
mp 4461 4510 4579
spec 1304 1 1619
spec 1303 17 4581
mp 255 1619 1619
intro 4583
intro 4584
mp 1313 1619 4585
intro 4586
dne 4587
mp 255 4582 4588
mp 4453 4580 4589
mp 4443 4445 4590
mp 272 1619 4591
mp 621 1619 4576
imp 1491 255
imp 496 4594
all 4595
imp 4596 89
imp 4533 4597
imp 4598 89
imp 4599 89
imp 2380 4600
mp 4599 1619 1619
intro 4602
intro 4603
mp 4601 1619 4604
intro 4605
dne 4606
mp 4596 1619 1619
intro 4608
intro 4609
mp 4598 4607 4610
intro 4611
dne 4612
spec 4595 1 4613
+ 327 69
= 4615 4436
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
spec 1233 127 4444
= 4615 4454
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
+ 636 163
= 4631 4463
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
= 4631 4472
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
all 4643
imp 4644 89
imp 4479 4645
imp 4638 4646
+ 643 1269
= 4648 1281
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
= 4648 1272
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 1279 4662
imp 4655 4663
all 4664
spec 1266 127 4507
spec 4665 17 4666
spec 4647 0 4667
+ 327 70
= 4446 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
spec 4526 127 4528
= 70 636
imp 4678 89
all 4679
imp 4680 89
= 3388 4550
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 4479
imp 4681 4689
= 386 643
imp 4691 89
all 4692
imp 4693 89
+ 127 3408
+ 17 3410
= 4695 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 1279
imp 4694 4704
all 4705
spec 1300 142 4561
spec 4706 17 4707
spec 4690 127 4708
mp 496 4709 1619
+ 142 1758
= 4534 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
+ 636 3387
= 4719 4550
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
+ 17 3387
+ 636 1781
= 4727 4728
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4726 4735
+ 17 3408
= 4737 3411
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4703 4744
all 4745
spec 1291 142 1619
spec 4746 127 4747
spec 4736 17 4748
mp 4718 4749 1619
mp 3384 4710 4750
mp 4676 4677 4751
mp 4630 4668 4752
mp 255 4582 1619
mp 4453 4753 4754
mp 4622 4623 4755
mp 621 4614 4756
mp 496 4757 1619
intro 4758
intro 4759
gen 4760
mp 1316 4593 4761
intro 4762
mp 1319 4592 4763
intro 4764
intro 4765
intro 4766
gen 4767
gen 4768
gen 4769
gen 4770
mp 1328 4434 4771
intro 4772
+ 0 1271
= 1270 4774
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
+ 17 3542
= 4782 1225
imp 4783 89
all 4784
imp 4785 89
spec 4779 0 1619
+ 5 3535
= 4788 4436
spec 4784 1 1619
= 4782 1
= 163 1
+ 0 163
= 1 4793
= 4793 1
+ 0 2160
spec 3 2160 1619
= 4793 2
refl 4436
law 4799
subst 4798 70 2160 2366 4800
subst 4795 4796 2160 4797 4801
subst 4794 4436 2160 4802 4800
subst 4792 2160 4436 4803 2366
subst 2365 70 5 1619 2368
subst 1381 70 4436 4804 4805
+ 5 0
add0 5
law 4808
= 4782 25
refl 4788
law 4811
subst 4810 3535 0 3551 4812
subst 4791 4807 5 4809 4813
subst 4791 5 4436 4806 4814
mp 4789 4790 4815
intro 4816
mp 4786 4787 4817
intro 4818
mp 4781 1619 4819
intro 4820
gen 4821
mp 282 1619 4822
intro 4823
dne 4824
intro 4825
gen 4826
gen 4827
mp 1305 4773 4828
intro 4829
+ 127 1758
= 3376 4831
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
+ 142 1781
= 3388 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
+ 636 3408
+ 327 3410
= 4847 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
* 643 477
+ 327 4856
= 4857 4839
imp 4858 89
all 4859
imp 4860 89
spec 4853 69 1619
* 636 69
+ 142 4863
* 636 70
+ 127 4865
= 4864 4866
spec 4859 70 1619
= 4857 1
* 2590 5
+ 142 4870
* 643 127
* 4872 17
+ 327 4873
= 4874 1
+ 327 2590
= 4876 1
= 3376 1
+ 127 2591
* 4872 5
+ 142 4880
= 4881 1
* 17 636
* 1 4883
+ 4884 127
* 643 163
+ 142 4886
= 1 4887
= 4887 1
+ 127 4884
= 143 4200
spec 15 127 1619
spec 4891 4884 4892
= 4887 143
= 4886 1
* 636 2160
* 643 2474
= 4897 1
* 1 2590
* 5 4872
= 4900 59
* 1 643
= 1781 4902
spec 66 636 1619
spec 4903 17 4904
refl 4899
law 4906
subst 4901 2590 4883 4905 4907
* 1 636
* 4909 17
* 882 1
* 5 1781
= 4911 4912
spec 85 636 2874
spec 4913 17 4914
* 1758 17
* 3387 127
= 4917 1104
spec 4903 1 4904
refl 4916
law 4920
subst 4918 1758 4909 4919 4921
= 1 4917
* 3387 1
* 643 59
= 4924 4925
* 3408 1
* 814 59
= 4927 4928
all 4929
spec 86 636 1619
spec 4930 1 4931
spec 4926 17 4932
subst 4923 4916 4896 4933 4921
subst 4898 4916 4910 4922 4934
subst 4898 4910 4899 4915 4935
subst 4898 4899 4884 4908 4936
= 4886 1781
refl 4865
law 4939
subst 4938 70 2160 2366 4940
subst 4895 4896 4884 4937 4941
refl 4866
law 4943
subst 4894 4865 4884 4942 4944
subst 4889 4890 4885 4893 4945
subst 4888 4866 4885 4946 4944
= 4881 143
= 4880 1
* 4883 1
* 127 643
* 4951 5
= 4952 1
* 17 4909
* 127 882
= 4955 1
* 2160 636
spec 2903 636 2904
* 70 636
* 163 643
= 4960 4902
refl 4959
law 4962
subst 4961 70 2160 2366 4963
= 1 4960
spec 2771 636 2914
subst 4965 4959 4954 4966 4963
subst 4956 4959 4957 4964 4967
subst 4956 4957 4884 4958 4968
* 17 1758
* 127 3387
= 4971 386
refl 4970
law 4973
subst 4972 1758 4909 4919 4974
* 4951 1
* 127 1781
= 4976 4977
spec 2912 636 2913
spec 4978 1 4979
subst 4953 4970 4954 4975 4980
subst 4953 4954 4884 4969 4981
= 4880 64
refl 2591
law 4984
subst 4983 2590 4883 4905 4985
subst 4949 4950 4884 4982 4986
refl 4879
law 4988
subst 4948 2591 4884 4987 4989
subst 4882 4890 4885 4893 4990
subst 4882 4885 4866 4947 4991
+ 142 64
= 3376 4993
= 1 4872
refl 2590
law 4996
subst 4995 2590 327 1619 4997
refl 1239
law 4999
subst 4994 327 2590 4998 5000
subst 4878 4879 4866 4992 5001
subst 4877 1239 4866 5002 1619
+ 327 2160
= 4874 5004
refl 4871
law 5006
subst 5005 2590 327 1619 5007
subst 4875 1237 4866 5003 5008
* 5 4883
+ 5010 142
= 1 4874
+ 142 5010
= 4066 4203
spec 15 142 1619
spec 5014 5010 5015
= 4874 4066
= 4873 1
* 4883 5
* 4951 17
= 5020 1
* 17 984
* 17 643
* 127 5023
= 5024 1
* 2244 636
= 2896 2919
spec 2772 17 2773
spec 5027 636 5028
* 69 636
* 477 643
= 5031 4902
refl 5030
law 5033
subst 5032 69 2244 2247 5034
= 1 5031
= 1465 2851
spec 2912 5 2913
spec 5037 636 5038
subst 5036 5030 5022 5039 5034
subst 5025 5030 5026 5035 5040
subst 5025 5026 5010 5029 5041
* 17 2592
* 643 17
* 127 5044
= 5045 386
spec 4903 5 4904
refl 5043
law 5048
subst 5046 2592 984 5047 5049
spec 4978 5 4979
subst 5021 5043 5022 5050 5051
subst 5021 5022 5010 5042 5052
= 4873 2160
refl 4870
law 5055
subst 5054 2590 4883 4905 5056
subst 5018 5019 5010 5053 5057
subst 5017 4870 5010 5058 5007
subst 4875 5013 5011 5016 5059
subst 5012 4871 5011 5060 5007
= 4857 4066
= 4856 1
* 636 2244
* 643 1511
= 5065 1
* 5 2590
* 17 4872
= 5068 70
refl 5067
law 5070
subst 5069 2590 4883 4905 5071
* 984 17
* 5023 1
* 17 1781
= 5074 5075
spec 2772 636 2773
spec 5076 17 5077
* 2592 17
* 5044 127
= 5080 1104
refl 5079
law 5082
subst 5081 2592 984 5047 5083
= 1 5080
* 5044 1
* 643 70
= 5086 5087
spec 4930 5 4931
spec 5088 17 5089
subst 5085 5079 5064 5090 5083
subst 5066 5079 5073 5084 5091
subst 5066 5073 5067 5078 5092
subst 5066 5067 5010 5072 5093
= 4856 1781
refl 4863
law 5096
subst 5095 69 2244 2247 5097
subst 5063 5064 5010 5094 5098
refl 4864
law 5100
subst 5062 4863 5010 5099 5101
subst 4869 5013 5011 5016 5102
subst 4869 5011 4871 5061 5103
subst 4869 4871 4866 5009 5104
mp 4867 4868 5105
intro 5106
mp 4861 4862 5107
intro 5108
mp 4855 1619 5109
intro 5110
gen 5111
mp 1242 1619 5112
intro 5113
dne 5114
mp 4846 1619 5115
intro 5116
gen 5117
mp 1245 1619 5118
intro 5119
dne 5120
mp 4838 1619 5121
intro 5122
gen 5123
mp 1295 1619 5124
intro 5125
dne 5126
intro 5127
intro 5128
gen 5129
gen 5130
gen 5131
gen 5132
mp 1302 4830 5133
intro 5134
spec 3382 1 1619
= 1272 1270
spec 3370 5 1619
+ 142 2583
= 1 5139
refl 1270
law 5141
subst 5140 1270 1272 1619 5142
mp 5137 5138 5143
intro 5144
mp 3372 5136 5145
intro 5146
mp 3384 1619 5147
intro 5148
gen 5149
mp 1275 1619 5150
intro 5151
dne 5152
mp 3375 1619 5153
intro 5154
gen 5155
mp 1278 1619 5156
intro 5157
dne 5158
intro 5159
gen 5160
gen 5161
gen 5162
mp 1292 5135 5163
intro 5164
= 4534 4831
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
= 4719 4839
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
+ 643 3408
= 5180 4848
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
* 847 5
+ 814 5188
* 847 1
+ 636 5190
= 5189 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
* 814 148
+ 643 5199
= 5200 4848
imp 5201 89
all 5202
imp 5203 89
spec 5196 150 1619
* 643 150
+ 636 5206
* 643 25
+ 142 5208
= 5207 5209
spec 5202 25 1619
= 5200 1
+ 636 4872
+ 5213 3387
* 814 142
+ 643 5215
* 814 17
+ 5216 5217
= 5218 1
+ 327 5044
+ 5220 3387
+ 636 3884
+ 5222 5217
= 5223 1
+ 3388 5044
+ 636 5217
+ 5226 3884
= 5227 1
+ 4839 5044
+ 327 3408
+ 5230 3884
= 5231 1
+ 5023 142
+ 4902 5233
* 814 150
+ 327 5235
= 1 5236
= 5236 1
+ 4902 5023
+ 142 5239
* 127 814
+ 1058 5241
+ 327 5242
= 5243 1
+ 142 5023
+ 4902 5245
+ 327 5241
+ 1058 5247
+ 1058 1
= 5248 5249
spec 5014 5023 5015
refl 5246
law 5252
subst 5250 5245 5233 5251 5253
+ 327 5249
+ 1058 4066
= 5255 5256
+ 636 8
+ 5 4071
= 5258 5259
all 5260
spec 34 142 1619
spec 5261 4902 5262
spec 5257 5023 5263
subst 5244 5246 5234 5254 5264
= 5236 4066
= 5235 1
* 643 42
+ 5 127
* 814 5269
= 5270 1
+ 1781 5044
+ 3408 3884
= 5273 1
+ 4902 5044
+ 1058 3884
= 5276 5249
* 1 814
= 3410 5278
spec 66 643 1619
spec 5279 17 5280
refl 5275
law 5282
subst 5277 5044 5023 5281 5283
+ 1 3884
= 5273 5285
spec 5279 1 5280
refl 5272
law 5288
subst 5286 1781 4902 5287 5289
subst 5274 5275 5239 5284 5290
* 814 8
+ 3408 3410
= 5292 5293
* 847 8
+ 5188 5190
= 5295 5296
all 5297
spec 74 643 1619
spec 5298 1 5299
spec 5294 17 5300
subst 5271 5272 5239 5291 5301
= 5235 3410
+ 1 127
= 128 5304
spec 15 17 1619
spec 5305 1 5306
refl 5208
law 5308
subst 5303 25 42 5307 5309
subst 5267 5268 5239 5302 5310
refl 5209
law 5312
subst 5266 5208 5239 5311 5313
subst 5238 5240 5234 5265 5314
subst 5237 5209 5234 5315 5313
+ 4902 142
+ 5317 5023
+ 1058 327
+ 5319 5241
= 5320 1
+ 5319 1
= 5322 5256
* 17 847
+ 5324 5
+ 5325 1
+ 5324 8
= 5326 5327
all 5328
spec 23 4902 1619
spec 5329 142 5330
spec 5323 5023 5331
subst 5321 5246 5234 5254 5332
+ 5317 5044
+ 5319 3884
= 5335 5322
refl 5334
law 5337
subst 5336 5044 5023 5281 5338
= 5231 5285
= 5230 1
+ 142 4902
spec 5014 4902 5015
= 5230 4066
refl 4839
law 5345
subst 5344 1781 4902 5287 5346
subst 5341 5342 5317 5343 5347
refl 5229
law 5349
subst 5340 4839 5317 5348 5350
subst 5232 5334 5318 5339 5351
subst 5232 5318 5234 5333 5352
subst 5232 5234 5209 5316 5353
= 5227 5285
refl 5225
law 5356
subst 5355 3388 4839 1619 5357
subst 5228 5229 5209 5354 5358
+ 5023 327
+ 882 5360
= 1 5227
+ 882 327
+ 5363 5023
* 17 814
+ 5365 636
+ 5366 5241
= 5367 1
+ 327 5023
+ 882 5369
+ 636 5241
+ 5365 5371
+ 5365 1
= 5372 5373
+ 1 636
= 4071 5375
spec 15 327 1619
spec 5376 5023 5377
refl 5370
law 5379
subst 5374 5369 5360 5378 5380
+ 5366 1
+ 5365 4071
= 5382 5383
* 127 847
+ 5385 5
+ 5386 1
+ 5385 8
= 5387 5388
all 5389
spec 23 882 1619
spec 5390 327 5391
spec 5384 5023 5392
subst 5368 5370 5361 5381 5393
+ 5363 5044
+ 5366 3884
= 5396 5382
refl 5395
law 5398
subst 5397 5044 5023 5281 5399
= 5226 1
+ 327 882
spec 5376 882 5377
= 5226 4071
spec 5279 5 5280
refl 3388
law 5406
subst 5404 3387 882 5405 5407
subst 5401 5402 5363 5403 5408
subst 5355 3388 5363 5409 5357
subst 5228 5395 5364 5400 5410
subst 5228 5364 5361 5394 5411
subst 5362 5225 5361 5412 5357
+ 5360 882
+ 5241 636
+ 5415 5365
= 5416 1
+ 5023 5363
+ 5241 5373
+ 5241 1
+ 5365 5420
= 5419 5421
* 142 847
+ 5423 8
+ 5423 1
+ 5 5425
= 5424 5426
all 5427
spec 34 5023 1619
spec 5428 882 5429
spec 5422 327 5430
+ 5023 5402
+ 636 5365
+ 5241 5433
= 5434 5420
refl 5432
law 5436
subst 5435 5402 5363 5403 5437
+ 5415 1
+ 5241 4071
= 5439 5440
+ 5423 5
+ 5442 1
= 5443 5424
all 5444
spec 23 5023 1619
spec 5445 327 5446
spec 5441 882 5447
subst 5417 5432 5418 5438 5448
subst 5417 5418 5361 5431 5449
+ 5360 3387
+ 5415 5217
= 5452 5439
refl 5451
law 5454
subst 5453 3387 882 5405 5455
+ 1 5217
= 5223 5457
= 5222 1
= 5222 4071
refl 5220
law 5461
subst 5460 5044 5023 5281 5462
subst 5459 5369 5360 5378 5463
refl 5221
law 5465
subst 5458 5220 5360 5464 5466
subst 5224 5451 5414 5456 5467
subst 5224 5414 5361 5450 5468
subst 5224 5361 5225 5413 5469
subst 5224 5225 5209 5359 5470
= 5218 5457
refl 5214
law 5473
subst 5472 5213 5220 1619 5474
subst 5219 5221 5209 5471 5475
+ 4951 636
+ 882 5477
= 1 5218
+ 5477 882
* 142 814
+ 5481 643
+ 5482 5365
= 5483 1
+ 882 636
+ 4951 5485
+ 5481 5373
+ 5481 1
+ 5365 5488
= 5487 5489
* 327 847
+ 5491 8
+ 5491 1
+ 5 5493
= 5492 5494
all 5495
spec 34 4951 1619
spec 5496 882 5497
spec 5490 636 5498
+ 636 882
+ 4951 5500
+ 643 5365
+ 5481 5502
= 5503 5488
+ 643 1
+ 1 643
= 5505 5506
spec 15 636 1619
spec 5507 882 5508
refl 5501
law 5510
subst 5504 5500 5485 5509 5511
+ 5482 1
+ 5481 5505
= 5513 5514
+ 5491 5
+ 5516 1
= 5517 5492
all 5518
spec 23 4951 1619
spec 5519 636 5520
spec 5515 882 5521
subst 5484 5501 5486 5512 5522
subst 5484 5486 5478 5499 5523
+ 5477 3387
+ 5482 5217
= 5526 5513
refl 5525
law 5528
subst 5527 3387 882 5405 5529
= 5216 1
+ 636 4951
spec 5507 4951 5508
= 5216 5505
spec 5279 127 5280
refl 5213
law 5536
subst 5534 4872 4951 5535 5537
subst 5531 5532 5477 5533 5538
subst 5472 5213 5477 5539 5474
subst 5219 5525 5480 5530 5540
subst 5219 5480 5478 5524 5541
subst 5479 5214 5478 5542 5474
+ 882 4951
+ 636 5544
+ 5365 5481
+ 643 5546
= 5547 1
+ 882 5532
+ 643 5481
+ 5365 5550
= 5551 5373
refl 5549
law 5553
subst 5552 5532 5477 5533 5554
+ 643 5373
+ 5365 5505
= 5556 5557
+ 814 8
+ 814 1
+ 5 5560
= 5559 5561
all 5562
spec 34 636 1619
spec 5563 882 5564
spec 5558 4951 5565
subst 5548 5549 5478 5555 5566
= 5200 5505
= 5199 1
* 643 5269
+ 17 142
* 814 5571
= 5572 1
+ 3387 4872
+ 5217 5215
= 5575 1
+ 882 4872
+ 5365 5215
= 5578 5373
refl 5577
law 5580
subst 5579 4872 4951 5535 5581
+ 1 5215
= 5575 5583
refl 5574
law 5585
subst 5584 3387 882 5405 5586
subst 5576 5577 5544 5582 5587
* 814 25
+ 5217 3410
= 5589 5590
spec 5298 5 5299
spec 5591 127 5592
subst 5573 5574 5544 5588 5593
= 5199 3410
spec 4891 5 4892
refl 5206
law 5597
subst 5595 150 5269 5596 5598
subst 5569 5570 5544 5594 5599
refl 5207
law 5601
subst 5568 5206 5544 5600 5602
subst 5212 5545 5478 5567 5603
subst 5212 5478 5214 5543 5604
subst 5212 5214 5209 5476 5605
mp 5210 5211 5606
intro 5607
mp 5204 5205 5608
intro 5609
mp 5198 1619 5610
intro 5611
gen 5612
mp 4842 1619 5613
intro 5614
dne 5615
mp 5187 1619 5616
intro 5617
gen 5618
mp 4845 1619 5619
intro 5620
dne 5621
mp 5179 1619 5622
intro 5623
gen 5624
mp 1242 1619 5625
intro 5626
dne 5627
mp 5172 1619 5628
intro 5629
gen 5630
mp 1245 1619 5631
intro 5632
dne 5633
intro 5634
intro 5635
gen 5636
gen 5637
gen 5638
gen 5639
mp 1268 5165 5640
intro 5641
+ 127 161
= 1271 5643
imp 5644 89
all 5645
imp 5646 89
= 1271 161
imp 5648 89
all 5649
imp 5650 89
+ 142 5
= 1238 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 1725
imp 1680 5657
= 1758 18
imp 5659 89
all 5660
imp 5661 89
imp 5662 2009
imp 1762 5663
all 5664
spec 1222 127 1619
spec 5665 17 5666
spec 5658 163 5667
= 163 163
spec 5649 5 1619
refl 163
law 5671
mp 5669 5670 5672
intro 5673
mp 5651 5668 5674
= 386 1224
spec 5645 1 1619
= 1269 1
= 1 5643
refl 1224
law 5680
subst 5679 1224 1225 1619 5681
+ 0 1269
= 1 5683
= 5683 1
+ 0 1104
spec 3 1104 1619
= 5683 2
refl 1225
law 5689
subst 5688 386 1104 2880 5690
subst 5685 5686 1104 5687 5691
subst 5684 1225 1104 5692 5690
subst 5678 1104 1225 5693 2880
subst 5678 1225 1224 5682 5694
mp 5676 5677 5695
intro 5696
mp 5647 5675 5697
mp 1296 1619 5698
intro 5699
gen 5700
mp 1228 1619 5701
intro 5702
dne 5703
mp 390 1619 5704
intro 5705
gen 5706
mp 1231 1619 5707
intro 5708
dne 5709
intro 5710
gen 5711
gen 5712
mp 1235 5642 5713
intro 5714
+ 5 17
= 386 5716
imp 5717 89
all 5718
imp 5719 89
= 1271 18
imp 5721 89
all 5722
imp 5723 89
imp 5724 1597
imp 1686 5725
= 1238 18
imp 5727 89
all 5728
imp 5729 89
imp 5730 1680
imp 2175 5731
all 5732
spec 1217 17 1619
spec 5733 1 5734
spec 5726 5 5735
mp 1213 5736 1619
spec 3673 1 3674
subst 1597 8 13 5738 1619
mp 5720 5737 5739
intro 5740
intro 5741
gen 5742
gen 5743
gen 5744
mp 1223 5715 5745
intro 5746
+ 127 17
= 1271 5748
imp 5749 89
all 5750
+ 142 127
+ 5752 1
= 5753 142
imp 5754 89
all 5755
imp 5756 89
spec 102 142 1619
subst 1762 0 17 4416 5758
intro 5759
= 128 0
imp 5761 89
all 5762
imp 5763 89
spec 1119 17 1619
+ 127 142
+ 5766 1
+ 0 142
= 5767 5768
imp 5769 89
all 5770
imp 5771 89
+ 5652 1
+ 0 5
= 5773 5774
imp 5775 89
all 5776
imp 5777 89
= 143 0
imp 5779 89
all 5780
imp 5781 89
imp 5778 5782
+ 599 1
= 5784 18
imp 5785 89
all 5786
imp 5787 89
= 4066 17
imp 5789 89
all 5790
imp 5791 89
imp 5788 5792
all 5793
spec 181 17 1619
spec 5794 0 5795
spec 5783 127 5796
= 5753 5768
imp 5798 89
all 5799
imp 5800 89
= 5767 5752
imp 5802 89
all 5803
imp 5804 89
+ 142 327
+ 5806 1
+ 327 142
= 5807 5808
imp 5809 89
all 5810
imp 5811 89
+ 5808 1
= 5813 5
imp 5814 89
all 5815
imp 5816 89
= 5807 5
imp 5818 89
all 5819
imp 5820 89
imp 5817 5821
imp 5812 5822
+ 0 127
+ 327 636
+ 5825 1
= 5826 17
imp 5827 89
all 5828
imp 5829 89
= 5826 5
imp 5831 89
all 5832
imp 5833 89
imp 123 5834
imp 5830 5835
all 5836
+ 17 127
spec 140 5838 1619
spec 5837 5748 5839
spec 5823 5824 5840
= 5838 5748
= 5766 1
imp 5843 5821
spec 125 5838 1619
spec 5844 5748 5845
= 1 5752
spec 4891 17 4892
refl 5748
law 5849
subst 5847 5748 5838 5848 5850
mp 5842 5846 5851
mp 5805 5841 5852
= 143 5768
imp 5854 89
all 5855
imp 5856 89
= 5813 327
imp 5858 89
all 5859
imp 5860 89
= 4066 5
imp 5862 89
all 5863
imp 5864 89
imp 5865 5817
imp 5861 5866
+ 636 327
+ 5868 1
= 5869 17
imp 5870 89
all 5871
imp 5872 89
= 5869 5
imp 5874 89
all 5875
imp 5876 89
imp 123 5877
imp 5873 5878
all 5879
spec 140 5748 1619
spec 5880 127 5881
spec 5867 5824 5882
mp 5757 5883 1619
= 127 5824
= 142 1
imp 5886 5865
spec 125 127 1619
spec 5887 5824 5888
= 1 5768
spec 3 127 1619
refl 5824
law 5892
subst 5890 5824 127 5891 5893
mp 5885 5889 5894
mp 5857 5884 5895
mp 5801 5853 5896
mp 5772 5797 5897
mp 5764 5765 5898
mp 1145 5760 5899
intro 5900
= 3818 142
imp 5902 89
all 5903
imp 5904 89
= 5753 1236
imp 5906 89
all 5907
imp 5908 89
= 5813 2590
imp 5910 89
all 5911
imp 5912 89
+ 2590 1
= 5914 5
imp 5915 89
all 5916
imp 5917 89
imp 5918 5817
imp 5913 5919
spec 5880 1271 5881
spec 5920 127 5921
= 5748 1271
= 5752 1
imp 5924 5817
spec 125 5748 1619
spec 5925 1271 5926
= 1 1236
refl 1271
law 5929
subst 5928 1271 5748 1619 5930
mp 5923 5927 5931
mp 5909 5922 5932
= 3603 142
imp 5934 89
all 5935
imp 5936 89
= 3818 2583
imp 5938 89
all 5939
imp 5940 89
* 636 127
= 5914 5942
imp 5943 89
all 5944
imp 5945 89
+ 5942 1
= 5947 5
imp 5948 89
all 5949
imp 5950 89
imp 5951 5918
imp 5946 5952
+ 4872 1
= 5954 17
imp 5955 89
all 5956
imp 5957 89
= 5954 5
imp 5959 89
all 5960
imp 5961 89
imp 123 5962
imp 5958 5963
all 5964
spec 140 1271 1619
spec 5965 1269 5966
spec 5953 127 5967
= 4066 327
imp 5969 89
all 5970
imp 5971 89
= 4071 636
imp 5973 89
all 5974
imp 5975 89
= 5914 2592
imp 5977 89
all 5978
imp 5979 89
imp 123 5980
imp 5976 5981
= 5505 643
imp 5983 89
all 5984
imp 5985 89
+ 5044 1
= 5987 3387
imp 5988 89
all 5989
imp 5990 89
imp 123 5991
imp 5986 5992
all 5993
= 5560 127
imp 5995 89
all 5996
imp 5997 89
+ 5217 1
= 5999 163
imp 6000 89
all 6001
imp 6002 89
imp 123 6003
imp 5998 6004
all 6005
all 6006
spec 172 142 1619
spec 6007 142 6008
spec 5994 1 6009
spec 5982 5 6010
spec 107 142 1619
mp 5972 6011 6012
imp 416 412
spec 221 5 1619
spec 6014 1 6015
mp 215 6016 1619
mp 219 6013 6017
mp 5941 5968 6018
= 1269 127
= 2583 1
imp 6021 5951
spec 125 1269 1619
spec 6022 127 6023
mp 6020 6024 1619
mp 5937 6019 6025
mp 5905 5933 6026
mp 5757 5901 6027
mp 2955 1619 6028
intro 6029
= 1758 142
imp 6031 89
all 6032
imp 6033 89
spec 6032 1 1619
= 3368 5752
+ 1 2592
= 6037 4200
= 2592 142
imp 6038 6039
+ 1 5044
= 6041 13
= 5044 5
imp 6042 6043
all 6044
spec 46 1238 1619
spec 6045 127 6046
spec 6040 142 6047
= 4534 1
+ 2583 1238
+ 5942 2592
= 6051 1
* 327 25
* 636 150
= 6054 1
= 6054 1758
refl 6053
law 6057
subst 6056 25 5 1619 6058
subst 6055 1236 5752 1619 6059
= 1 6054
* 636 128
+ 5942 1758
= 6062 6063
* 643 8
+ 3387 1781
= 6065 6066
all 6067
spec 74 327 1619
spec 6068 17 6069
spec 6064 1 6070
subst 6061 6053 6050 6071 6058
subst 6052 6053 5752 6060 6072
= 4534 6037
= 1 5942
refl 2583
law 6076
subst 6075 2583 142 1619 6077
refl 3368
law 6079
subst 6074 142 2583 6078 6080
subst 6049 6050 5752 6073 6081
mp 6036 6048 6082
mp 2952 6035 6083
intro 6084
mp 6034 1619 6085
intro 6086
gen 6087
mp 122 1619 6088
intro 6089
dne 6090
mp 2955 1619 6091
intro 6092
mp 215 6030 6093
intro 6094
dne 6095
mp 2955 1619 6096
intro 6097
gen 6098
mp 5751 1619 6099
intro 6100
dne 6101
mp 1686 1619 6102
intro 6103
gen 6104
mp 389 1619 6105
intro 6106
dne 6107
intro 6108
intro 6109
gen 6110
gen 6111
gen 6112
mp 1218 5747 6113
intro 6114
mp 1189 1619 1619
intro 6116
intro 6117
mp 1191 1619 6118
intro 6119
dne 6120
mp 272 1619 1619
intro 6122
intro 6123
mp 1188 6121 6124
intro 6125
dne 6126
mp 272 1619 6127
mp 1191 1619 4585
intro 6129
dne 6130
mp 255 1619 6131
imp 621 255
imp 496 6133
all 6134
imp 6135 89
imp 2259 6136
imp 6137 89
imp 6138 89
imp 2380 6139
mp 6138 1619 1619
intro 6141
intro 6142
mp 6140 1619 6143
intro 6144
dne 6145
mp 6135 1619 1619
intro 6147
intro 6148
mp 6137 6146 6149
intro 6150
dne 6151
spec 6134 1 6152
mp 621 6153 1619
mp 255 6154 1619
intro 6155
intro 6156
gen 6157
mp 1195 6132 6158
intro 6159
mp 1198 6128 6160
intro 6161
intro 6162
gen 6163
gen 6164
gen 6165
mp 1205 6115 6166
intro 6167
imp 1159 89
all 6169
imp 6170 89
imp 3595 89
all 6172
imp 6173 89
spec 6172 1 1619
imp 1338 3595
imp 1379 3626
all 6177
imp 3721 3652
all 6179
all 6180
spec 1163 127 1619
spec 6181 17 6182
spec 6178 5 6183
spec 6176 1 6184
mp 1135 6185 1619
mp 1159 6175 6186
intro 6187
mp 6174 1619 6188
intro 6189
gen 6190
mp 1137 1619 6191
intro 6192
dne 6193
mp 6171 1619 6194
intro 6195
gen 6196
mp 1140 4314 6197
intro 6198
dne 6199
mp 1181 1619 6200
intro 6201
= 5 5
imp 206 6203
+ 59 17
= 6205 17
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 201 6210
imp 6211 89
imp 377 6212
imp 6213 89
imp 6204 6214
imp 6215 89
spec 1179 5 1619
intro 2698
mp 6204 1619 6218
mp 6213 6219 4383
intro 6220
mp 6216 6217 6221
intro 6222
mp 1181 1619 6223
intro 6224
mp 207 6202 6225
intro 6226
dne 6227
gen 6228
gen 6229
mp 1183 6168 6230
intro 6231
mp 1147 1619 4420
mp 547 1619 4411
spec 1150 5 1619
mp 1134 1619 3736
intro 6236
dne 6237
mp 1132 6235 6238
intro 6239
mp 1152 6234 6240
intro 6241
intro 6242
mp 1156 6233 6243
intro 6244
intro 6245
gen 6246
gen 6247
gen 6248
gen 6249
mp 1164 6232 6250
intro 6251
spec 466 1 1619
mp 377 6253 1619
imp 3502 89
all 6255
imp 6256 89
imp 3515 89
all 6258
imp 6259 89
subst 258 5 208 1619 2698
= 7 183
imp 6262 89
all 6263
imp 6264 89
+ 4104 5
= 6266 142
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6265 6271
imp 6272 89
imp 6273 89
all 6274
spec 444 1 1619
spec 443 17 6276
+ 4116 1
= 6278 327
imp 6279 89
imp 3122 6280
imp 6281 89
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
all 6286
imp 6287 89
= 7 687
imp 6289 89
all 6290
imp 6291 89
+ 692 1
= 6293 636
imp 6294 89
imp 6292 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
spec 6301 1 1619
imp 710 6268
imp 6305 89
spec 6283 5 1619
mp 710 1619 1619
mp 6267 6308 1619
intro 6309
mp 6306 6307 6310
intro 6311
mp 6285 6304 6312
intro 6313
mp 6303 1619 6314
intro 6315
gen 6316
mp 6269 1619 6317
intro 6318
dne 6319
intro 6320
mp 6270 1619 1619
intro 6322
intro 6323
mp 6272 1619 6324
intro 6325
dne 6326
mp 6270 6321 6327
intro 6328
mp 6265 1619 1619
intro 6330
intro 6331
mp 6272 1619 6332
intro 6333
dne 6334
mp 6265 6329 6335
intro 6336
mp 6273 6337 1619
mp 6288 1619 6338
intro 6339
gen 6340
mp 6275 6277 6341
intro 6342
dne 6343
subst 6260 208 5 6261 6344
mp 6257 1619 6345
intro 6346
gen 6347
mp 211 6254 6348
intro 6349
dne 6350
intro 6351
gen 6352
gen 6353
mp 1144 6252 6354
intro 6355
mp 102 1619 2705
spec 92 1 1619
mp 92 1619 6358
intro 1619
intro 6360
gen 6361
mp 1123 6359 6362
intro 6363
mp 1126 6357 6364
intro 6365
gen 6366
mp 1130 6356 6367
intro 6368
spec 229 1 1619
spec 228 0 6370
mp 1118 6371 1619
mp 112 6372 4308
intro 6373
gen 6374
mp 1120 6369 6375
intro 6376
= 17 1908
imp 6378 89
imp 1907 6379
imp 6380 89
imp 6381 89
all 6382
imp 6383 89
= 184 847
imp 6385 89
all 6386
imp 6387 89
imp 6388 1947
all 6389
all 6390
* 1858 5
s 6392
= 789 6393
imp 6394 89
all 6395
imp 6396 89
* 1 6393
+ 6398 127
= 17 6399
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 6397 6404
imp 6405 89
imp 6406 89
imp 6391 6407
imp 6408 89
imp 6409 89
imp 307 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
= 127 1962
imp 6419 89
imp 6418 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
* 687 17
s 6426
= 7 6427
imp 6428 89
all 6429
imp 6430 89
* 1 6427
+ 6432 5
= 127 6433
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
imp 6431 6438
imp 6439 89
imp 6440 89
all 6441
= 327 319
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
imp 317 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
all 6452
spec 464 5 1619
spec 6453 1 6454
spec 462 127 6455
= 184 1931
imp 6457 89
all 6458
imp 6459 89
* 5 4133
s 6461
+ 6462 1
= 6463 333
imp 6464 89
all 6465
imp 6466 89
+ 338 6461
= 142 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 326 6475
imp 6460 6476
all 6477
all 6478
s 814
* 6480 5
s 6481
= 789 6482
imp 6483 89
all 6484
imp 6485 89
* 1 6482
+ 6487 127
= 17 6488
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 6486 6493
imp 6494 89
imp 6495 89
imp 6479 6496
imp 6497 89
imp 6498 89
imp 307 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
= 142 4909
imp 6508 89
imp 6507 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
spec 6512 1 1619
= 142 300
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 298 6520
imp 6521 89
= 636 319
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 317 6527
imp 6528 89
= 636 1735
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 1734 6534
imp 6535 89
imp 6529 6536
imp 1633 6537
all 6538
all 6539
= 184 1638
imp 6541 89
all 6542
imp 6543 89
+ 1643 17
= 142 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6544 6550
imp 6551 89
imp 6552 89
imp 6540 6553
imp 6554 89
imp 6555 89
imp 6522 6556
imp 6557 89
imp 6558 89
all 6559
imp 6560 89
spec 6416 17 1619
* 51 17
s 6563
= 247 6564
imp 6565 89
all 6566
imp 6567 89
* 1 6564
+ 6569 51
= 127 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6568 6575
imp 6576 89
* 331 142
s 6578
= 1060 6579
imp 6580 89
all 6581
imp 6582 89
* 1 6579
+ 6584 1058
= 327 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6583 6590
imp 6591 89
imp 871 6592
imp 1057 6593
all 6594
all 6595
imp 6596 6441
imp 6597 89
imp 6598 89
imp 6577 6599
imp 6600 89
spec 6559 5 1619
mp 6577 1619 1619
= 789 6480
imp 6604 89
all 6605
imp 6606 89
= 7 512
imp 6608 89
all 6609
imp 6610 89
* 1 512
+ 6612 5
= 636 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
s 427
* 6621 327
s 6622
= 1730 6623
imp 6624 89
all 6625
imp 6626 89
* 1 6623
+ 6628 1728
= 636 6629
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 6627 6634
imp 6635 89
imp 6620 6636
imp 6607 6637
s 847
= 184 6639
imp 6640 89
all 6641
imp 6642 89
* 331 636
s 6644
= 1934 6645
imp 6646 89
all 6647
imp 6648 89
* 1 6645
+ 6650 1932
= 643 6651
imp 6652 89
all 6653
imp 6654 89
imp 6655 89
imp 6649 6656
imp 6657 89
imp 652 6658
imp 6643 6659
all 6660
spec 6661 5 1619
spec 6638 1 6662
= 5505 1858
imp 6664 89
all 6665
imp 6666 89
= 5560 5
imp 6668 89
all 6669
imp 6670 89
imp 6671 3138
imp 3857 6672
= 686 17
imp 6674 89
all 6675
imp 6676 89
imp 123 4021
imp 6677 6678
all 6679
spec 140 6 1619
spec 6680 636 6681
spec 6673 913 6682
mp 1057 6683 1619
spec 117 636 1619
mp 6667 6684 6685
mp 1862 6663 6686
mp 871 6687 1619
intro 6688
intro 6689
gen 6690
gen 6691
mp 6596 1619 6692
mp 6440 6693 1619
intro 6694
mp 6598 6603 6695
intro 6696
mp 6601 6602 6697
intro 6698
mp 6561 6562 6699
intro 6700
mp 6418 1619 6701
* 1866 17
s 6703
= 986 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 984
= 127 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
= 686 6704
imp 6718 89
all 6719
imp 6720 89
+ 6709 142
= 127 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6721 6727
imp 6728 89
s 913
* 6730 127
s 6731
= 4111 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 327
= 142 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
= 7 6732
imp 6746 89
all 6747
imp 6748 89
+ 6737 5
= 142 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 6757 5886
imp 6745 6758
s 1858
* 6760 142
s 6761
= 184 6762
imp 6763 89
all 6764
imp 6765 89
* 1 6762
+ 6767 17
= 327 6768
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 6766 6773
imp 6774 89
= 7 6762
imp 6776 89
all 6777
imp 6778 89
+ 6767 5
= 327 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6779 6785
imp 6786 89
imp 6787 119
imp 6775 6788
all 6789
= 184 512
imp 6791 89
all 6792
imp 6793 89
+ 6612 17
= 636 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6794 6800
imp 6801 89
imp 6620 119
imp 6802 6803
all 6804
all 6805
= 643 586
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 584 6811
imp 6812 89
= 643 741
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 740 6818
imp 6819 89
imp 6820 119
imp 6813 6821
all 6822
all 6823
all 6824
spec 754 17 1619
spec 6825 5 6826
spec 6806 685 6827
spec 6790 127 6828
spec 6759 1962 6829
mp 6729 6830 1619
= 4111 687
imp 6832 89
all 6833
imp 6834 89
= 4165 913
imp 6836 89
all 6837
imp 6838 89
* 913 127
s 6840
= 7 6841
imp 6842 89
all 6843
imp 6844 89
* 1 6841
+ 6846 5
= 142 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6845 6852
imp 6853 89
= 884 6732
imp 6855 89
all 6856
imp 6857 89
+ 6737 882
= 142 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6858 6864
imp 6865 89
imp 6854 6866
imp 6839 6867
imp 1862 6593
all 6869
spec 6870 142 1619
spec 6868 1 6871
spec 107 685 1619
mp 6835 6872 6873
mp 6440 6874 1619
mp 6717 6831 6875
mp 6419 6702 6876
intro 6877
mp 6422 6515 6878
intro 6879
mp 6514 1619 6880
intro 6881
gen 6882
mp 6442 6456 6883
intro 6884
dne 6885
intro 6886
mp 1041 1619 1619
intro 6888
intro 6889
mp 1043 1619 6890
intro 6891
dne 6892
mp 1041 6887 6893
intro 6894
mp 920 1619 1619
intro 6896
intro 6897
mp 1043 1619 6898
intro 6899
dne 6900
mp 920 6895 6901
intro 6902
mp 1044 1619 1619
intro 6904
intro 6905
mp 1046 1619 6906
intro 6907
dne 6908
mp 1044 6903 6909
intro 6910
mp 307 1619 1619
intro 6912
intro 6913
mp 1046 1619 6914
intro 6915
dne 6916
mp 307 6911 6917
intro 6918
mp 1047 6919 1619
mp 6425 1619 6920
intro 6921
gen 6922
mp 1049 1619 6923
intro 6924
dne 6925
mp 6384 1619 6926
intro 6927
gen 6928
mp 1052 1619 6929
intro 6930
dne 6931
intro 6932
gen 6933
gen 6934
gen 6935
mp 1115 6377 6936
intro 6937
= 5 51
= 17 51
= 686 6564
imp 6941 89
all 6942
imp 6943 89
+ 6569 142
= 127 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
imp 6944 6950
imp 6951 89
= 7 6564
imp 6953 89
all 6954
imp 6955 89
+ 6569 5
= 127 6957
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 6956 6962
imp 6963 89
imp 6964 3801
imp 6952 6965
* 51 127
s 6967
= 184 6968
imp 6969 89
all 6970
imp 6971 89
* 1 6968
+ 6973 17
= 142 6974
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
imp 6972 6979
imp 6980 89
= 7 6968
imp 6982 89
all 6983
imp 6984 89
+ 6973 5
= 142 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6985 6991
imp 6992 89
imp 6993 119
imp 6981 6994
all 6995
= 636 586
imp 6997 89
all 6998
imp 6999 89
imp 7000 89
imp 584 7001
imp 7002 89
= 636 741
imp 7004 89
all 7005
imp 7006 89
imp 7007 89
imp 740 7008
imp 7009 89
imp 7010 119
imp 7003 7011
all 7012
all 7013
all 7014
spec 754 5 1619
spec 7015 1 7016
spec 752 0 7017
spec 6996 17 7018
spec 6966 51 7019
mp 1014 7020 1619
mp 307 7021 1619
intro 7022
mp 1014 1619 1619
intro 7024
intro 7025
mp 1016 1619 7026
intro 7027
dne 7028
mp 1014 7023 7029
intro 7030
mp 1002 1619 1619
intro 7032
intro 7033
mp 1016 1619 7034
intro 7035
dne 7036
mp 1002 7031 7037
intro 7038
mp 1017 1619 1619
intro 7040
intro 7041
mp 1019 1619 7042
intro 7043
dne 7044
mp 1017 7039 7045
intro 7046
mp 1019 1619 6914
intro 7048
dne 7049
mp 307 7047 7050
intro 7051
mp 1020 7052 1619
mp 6940 1619 7053
intro 7054
gen 7055
mp 1022 1619 7056
intro 7057
dne 7058
mp 6939 1619 7059
intro 7060
gen 7061
mp 1025 1619 7062
intro 7063
dne 7064
intro 7065
gen 7066
gen 7067
mp 1029 6938 7068
intro 7069
= 51 1
imp 7071 89
imp 268 7072
spec 204 51 1619
spec 7073 1 7074
mp 268 1619 1619
intro 7076
intro 7077
mp 278 1619 7078
intro 7079
dne 7080
mp 268 7075 7081
subst 273 1 51 1619 4378
mp 7071 7082 7083
intro 7084
spec 979 1 1619
mp 978 7086 1619
mp 256 7085 7087
intro 7088
intro 7089
gen 7090
mp 983 7070 7091
intro 7092
spec 973 1 1619
spec 972 51 7094
mp 978 7095 1619
mp 97 7096 2400
intro 7097
gen 7098
mp 980 7093 7099
intro 7100
imp 412 1381
imp 136 7102
spec 229 5 1619
spec 7103 1 7104
imp 207 136
imp 1213 7106
spec 963 5 1619
spec 7107 1 7108
mp 283 7109 1619
mp 207 7110 1619
mp 123 7105 7111
spec 963 1 1619
spec 962 5 7113
mp 272 7114 1619
mp 2427 7115 1619
mp 219 7112 7116
mp 119 1619 7117
intro 7118
subst 119 0 5 2699 1619
intro 7120
= 48 17
imp 7122 89
all 7123
imp 7124 89
spec 969 5 1619
subst 255 1 0 1619 1619
mp 7125 7126 7127
mp 1165 7121 7128
subst 273 1 5 7129 4378
mp 119 1619 7130
intro 7131
mp 207 7119 7132
intro 7133
dne 7134
mp 119 1619 7135
intro 7136
subst 1381 0 1 4379 1619
intro 7138
spec 969 1 1619
subst 272 5 0 1619 1619
mp 968 7140 7141
mp 206 7139 7142
mp 119 1619 7143
intro 7144
mp 2427 7137 7145
intro 7146
dne 7147
intro 7148
intro 7149
gen 7150
gen 7151
mp 974 7101 7152
intro 7153
spec 49 1 1619
= 1 3753
refl 48
law 7157
subst 7156 48 5 1619 7158
subst 1381 48 0 7155 7159
mp 1165 1619 7160
intro 7161
gen 7162
mp 967 1619 7163
intro 7164
dne 7165
intro 7166
gen 7167
mp 970 7154 7168
intro 7169
= 3495 17
imp 7171 89
all 7172
imp 7173 89
= 128 163
imp 7175 89
all 7176
imp 7177 89
= 143 161
imp 7179 89
all 7180
imp 7181 89
= 162 5
imp 7183 89
all 7184
imp 7185 89
imp 7186 759
imp 7182 7187
imp 123 5865
imp 5792 7189
all 7190
spec 140 17 1619
spec 7191 70 7192
spec 7188 5 7193
= 143 1269
imp 7195 89
all 7196
imp 7197 89
imp 377 7198
spec 407 17 1619
spec 7199 1 7200
mp 377 7201 4313
mp 7178 7194 7202
imp 4792 7186
spec 125 70 1619
spec 7204 5 7205
mp 280 7206 1619
mp 7174 7203 7207
intro 7208
= 163 386
subst 7210 1 0 1619 2368
subst 4792 3535 0 3551 7211
subst 1381 70 0 7212 4805
mp 1165 1619 7213
intro 7214
mp 207 7209 7215
mp 132 1619 7216
intro 7217
gen 7218
mp 282 1619 7219
intro 7220
dne 7221
intro 7222
intro 7223
gen 7224
gen 7225
mp 964 7170 7226
intro 7227
imp 1053 89
all 7229
imp 7230 89
imp 958 7231
all 7232
imp 1026 89
all 7234
imp 7235 89
ind 958
spec 7234 51 1619
spec 362 1 1619
mp 362 7238 7239
intro 7240
mp 7236 7237 7241
imp 1893 89
all 7243
imp 7244 89
spec 7243 2160 1619
s 2428
+ 7247 1
= 7248 1868
imp 7249 89
all 7250
imp 7251 89
+ 1873 2428
= 17 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7252 7258
imp 7259 89
imp 7260 89
imp 1865 7261
imp 7262 89
imp 7263 89
imp 307 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 1103 7272
s 4951
+ 7274 1
= 7275 926
imp 7276 89
all 7277
imp 7278 89
+ 931 4951
= 17 7280
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
imp 7279 7285
imp 7286 89
imp 7287 89
imp 1919 7288
imp 7289 89
imp 7290 89
imp 307 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
imp 7296 89
all 7297
imp 7298 89
imp 1757 7299
all 7300
spec 954 17 1619
spec 7301 5 7302
spec 7273 1 7303
mp 912 7304 1619
mp 951 7246 7305
intro 7306
mp 7245 1619 7307
intro 7308
gen 7309
mp 957 1619 7310
intro 7311
dne 7312
intro 7313
gen 7314
mp 7233 7242 7315
gen 7316
mp 960 7228 7317
intro 7318
s 2442
+ 7320 1
= 7321 1868
imp 7322 89
all 7323
imp 7324 89
+ 1873 2442
= 17 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7325 7331
imp 7332 89
imp 7333 89
imp 1865 7334
imp 7335 89
imp 7336 89
imp 307 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
= 184 6480
imp 7346 89
all 7347
imp 7348 89
imp 7349 1743
all 7350
all 7351
s 2541
+ 7353 1
* 6730 5
s 7355
= 7354 7356
imp 7357 89
all 7358
imp 7359 89
* 1 7356
+ 7361 2541
= 17 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 89
imp 7360 7367
imp 7368 89
imp 7369 89
imp 7352 7370
imp 7371 89
imp 7372 89
imp 307 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
= 7 509
imp 7382 89
all 7383
imp 7384 89
* 1 509
+ 7386 5
= 636 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7385 7392
imp 7393 89
imp 7394 326
imp 7349 7395
all 7396
all 7397
imp 7398 89
imp 7369 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
* 6760 5
s 7407
= 789 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 127
= 17 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
imp 652 326
imp 6643 7422
all 7423
all 7424
imp 7425 89
imp 7421 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
= 847 816
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 813 7439
imp 7440 89
imp 7441 326
imp 807 7442
all 7443
all 7444
imp 7445 89
imp 803 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
all 7454
all 7455
spec 839 5 1619
spec 7456 1 7457
spec 837 427 7458
spec 7434 1506 7459
imp 6643 1947
all 7461
all 7462
* 636 814
s 7464
+ 7465 1
= 7466 7408
imp 7467 89
all 7468
imp 7469 89
+ 7413 7464
= 17 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7470 7476
imp 7477 89
imp 7478 89
imp 7463 7479
imp 7480 89
imp 7481 89
imp 307 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
s 1931
= 184 7491
imp 7492 89
all 7493
imp 7494 89
imp 7495 6476
all 7496
all 7497
* 643 847
s 7499
+ 7500 1
s 6480
* 7502 5
s 7503
= 7501 7504
imp 7505 89
all 7506
imp 7507 89
* 1 7504
+ 7509 7499
= 17 7510
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
imp 7508 7515
imp 7516 89
imp 7517 89
imp 7498 7518
imp 7519 89
imp 7520 89
imp 307 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
= 127 300
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 298 7534
imp 7535 89
= 327 1939
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 1938 7541
imp 7542 89
imp 6449 7543
imp 6643 7544
all 7545
all 7546
= 127 7471
imp 7548 89
all 7549
imp 7550 89
imp 7551 89
imp 7470 7552
imp 7553 89
imp 7554 89
imp 7547 7555
imp 7556 89
imp 7557 89
imp 7536 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
spec 7527 5 1619
spec 7561 1 1619
= 247 6968
imp 7566 89
all 7567
imp 7568 89
+ 6973 51
= 142 7570
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
imp 7569 7575
imp 7576 89
= 364 913
imp 7578 89
all 7579
imp 7580 89
= 364 1858
imp 7582 89
all 7583
imp 7584 89
* 51 142
s 7586
= 7 7587
imp 7588 89
all 7589
imp 7590 89
* 1 7587
+ 7592 5
= 327 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7591 7598
imp 7599 89
imp 7600 6964
imp 7585 7601
spec 7397 0 1619
spec 7602 51 7603
spec 368 327 1619
mp 7581 7604 7605
mp 7577 7606 1619
mp 307 1619 7607
= 5 643
imp 7609 89
* 331 327
s 7611
= 1730 7612
imp 7613 89
all 7614
imp 7615 89
* 1 7612
+ 7617 1728
= 636 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
+ 331 1
= 7626 6480
imp 7627 89
all 7628
imp 7629 89
+ 6621 1
= 7631 6639
imp 7632 89
all 7633
imp 7634 89
* 6621 636
s 7636
= 7 7637
imp 7638 89
all 7639
imp 7640 89
* 1 7637
+ 7642 5
= 643 7643
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 7641 7648
imp 7649 89
* 6621 142
s 7651
= 7 7652
imp 7653 89
all 7654
imp 7655 89
* 1 7652
+ 7657 5
= 327 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7656 7663
imp 7664 89
imp 7650 7665
imp 7635 7666
imp 823 7394
imp 7495 7668
all 7669
spec 7670 6 1619
spec 7667 5278 7671
= 7631 6
imp 7673 89
all 7674
imp 7675 89
imp 3138 7676
spec 190 6 1619
spec 7677 643 7678
mp 1633 7679 1619
mp 7630 7672 7680
* 427 636
s 7682
= 7 7683
imp 7684 89
all 7685
imp 7686 89
* 1 7683
+ 7688 5
= 643 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7687 7694
imp 7695 89
= 1934 7637
imp 7697 89
all 7698
imp 7699 89
+ 7642 1932
= 643 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7700 7706
imp 7707 89
imp 7696 7708
imp 3883 7709
* 331 643
s 7711
= 6463 7712
imp 7713 89
all 7714
imp 7715 89
* 1 7712
+ 7717 6461
= 814 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7716 7723
imp 7724 89
imp 823 7725
imp 6460 7726
all 7727
spec 7728 5 1619
spec 7710 1 7729
mp 1633 7730 1619
all 7670
s 4133
= 184 7733
imp 7734 89
all 7735
imp 7736 89
imp 7737 857
all 7738
all 7739
= 789 6639
imp 7741 89
all 7742
imp 7743 89
imp 748 7696
imp 7744 7745
imp 7740 7746
v n12
s 7748
= 184 7749
imp 7750 89
all 7751
imp 7752 89
* 183 847
s 7754
= 7 7755
imp 7756 89
all 7757
imp 7758 89
* 1 7755
+ 7760 5
= 1931 7761
imp 7762 89
all 7763
imp 7764 89
imp 7765 89
imp 7759 7766
imp 7767 89
imp 7768 823
imp 7753 7769
all 7770
all 7771
imp 7394 823
imp 7495 7773
imp 7772 7774
all 7775
* 183 1931
s 7777
= 7 7778
imp 7779 89
all 7780
imp 7781 89
* 1 7778
+ 7783 5
= 4133 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7782 7789
imp 7790 89
imp 7791 856
imp 635 7792
all 7793
all 7794
imp 652 856
imp 864 7796
imp 7795 7797
all 7798
all 7799
* 183 4133
s 7801
= 7 7802
imp 7803 89
all 7804
imp 7805 89
* 1 7802
+ 7807 5
= 7748 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7806 7813
imp 7814 89
= 1931 645
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 642 7820
imp 7821 89
imp 7815 7822
imp 635 7823
all 7824
all 7825
= 814 767
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 765 7831
imp 7832 89
imp 7833 7768
imp 864 7834
imp 7826 7835
all 7836
all 7837
all 7838
* 183 7748
s 7840
= 7 7841
imp 7842 89
all 7843
imp 7844 89
v n13
* 1 7841
+ 7847 5
= 7846 7848
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 7845 7853
imp 7854 89
imp 7855 652
imp 635 7856
all 7857
all 7858
imp 871 7791
imp 864 7860
imp 7859 7861
all 7862
all 7863
all 7864
all 7865
v n14
= 7867 849
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 846 7872
imp 7873 89
imp 7874 652
imp 635 7875
all 7876
all 7877
= 7748 645
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 642 7883
imp 7884 89
imp 871 7885
imp 864 7886
imp 7878 7887
all 7888
all 7889
all 7890
all 7891
all 7892
spec 880 327 1619
spec 7893 142 7894
spec 7866 127 7895
spec 7839 17 7896
spec 7800 1858 7897
spec 7776 5 7898
spec 7747 1 7899
mp 7732 7900 1619
mp 7349 7901 1619
mp 326 7902 1619
mp 7394 7731 7903
mp 7625 7681 7904
intro 7905
= 25 814
imp 7907 89
all 7908
imp 7909 89
imp 1382 3138
imp 136 7911
spec 225 5 1619
spec 7912 643 7913
= 789 6
imp 7915 89
all 7916
imp 7917 89
imp 7918 136
spec 400 5 1619
spec 7919 643 7920
mp 7349 7921 1619
mp 7910 7914 7922
mp 7610 7923 1619
mp 1633 7906 7924
mp 1742 1619 7925
intro 7926
* 17 1931
s 7928
+ 7929 1
s 6
* 7931 142
s 7932
= 7930 7933
imp 7934 89
all 7935
imp 7936 89
* 1 7933
+ 7938 7928
= 327 7939
imp 7940 89
all 7941
imp 7942 89
imp 7943 89
imp 7937 7944
imp 7945 89
subst 258 5 643 1619 2698
s 6639
* 7948 142
s 7949
= 1934 7950
imp 7951 89
all 7952
imp 7953 89
* 1 7950
+ 7955 1932
= 327 7956
imp 7957 89
all 7958
imp 7959 89
imp 7960 89
imp 7954 7961
imp 7962 89
* 6480 127
s 7964
= 7 7965
imp 7966 89
all 7967
imp 7968 89
* 1 7965
+ 7970 5
= 142 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7969 7976
imp 7977 89
= 4178 7965
imp 7979 89
all 7980
imp 7981 89
+ 7970 643
= 142 7983
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 7982 7988
imp 7989 89
+ 6480 1
* 6639 142
s 7992
= 7991 7993
imp 7994 89
all 7995
imp 7996 89
* 1 7993
+ 7998 814
= 327 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7997 8004
imp 8005 89
= 7 7993
imp 8007 89
all 8008
imp 8009 89
+ 7998 5
= 327 8011
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
imp 8010 8016
imp 8017 89
imp 8018 4211
imp 8006 8019
* 7491 327
s 8021
= 184 8022
imp 8023 89
all 8024
imp 8025 89
* 1 8022
+ 8027 17
= 636 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8026 8033
imp 8034 89
= 7 8022
imp 8036 89
all 8037
imp 8038 89
+ 8027 5
= 636 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8039 8045
imp 8046 89
imp 8047 119
imp 8035 8048
all 8049
= 184 7683
imp 8051 89
all 8052
imp 8053 89
+ 7688 17
= 643 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8054 8060
imp 8061 89
imp 7696 119
imp 8062 8063
all 8064
all 8065
= 814 586
imp 8067 89
all 8068
imp 8069 89
imp 8070 89
imp 584 8071
imp 8072 89
= 814 741
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 740 8078
imp 8079 89
imp 8080 119
imp 8073 8081
all 8082
all 8083
all 8084
spec 754 127 1619
spec 8085 17 8086
spec 8066 643 8087
spec 8050 636 8088
spec 8020 1 8089
* 6480 327
s 8091
= 4178 8092
imp 8093 89
all 8094
imp 8095 89
* 1 8092
+ 8097 643
= 636 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8096 8103
imp 8104 89
= 7991 6480
imp 8106 89
all 8107
imp 8108 89
+ 6639 1
= 8110 6639
imp 8111 89
all 8112
imp 8113 89
* 6639 636
s 8115
= 7 8116
imp 8117 89
all 8118
imp 8119 89
* 1 8116
+ 8121 5
= 643 8122
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 8120 8127
imp 8128 89
imp 8129 8018
imp 8114 8130
spec 7670 643 1619
spec 8131 636 8132
spec 107 1858 1619
mp 8109 8133 8134
mp 8105 8135 1619
mp 7990 8090 8136
= 184 549
imp 8138 89
all 8139
imp 8140 89
* 1 549
+ 8142 17
= 327 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8141 8148
imp 8149 89
subst 8150 5 643 1619 1619
mp 7978 8137 8151
subst 7963 636 1 8152 1619
subst 7946 643 5 7947 8153
mp 1742 1619 8154
intro 8155
mp 7610 7927 8156
intro 8157
dne 8158
intro 8159
intro 8160
gen 8161
gen 8162
mp 7352 1619 8163
mp 7369 8164 1619
intro 8165
mp 7372 7608 8166
intro 8167
mp 7375 7565 8168
intro 8169
mp 7563 7564 8170
intro 8171
intro 8172
mp 7398 1619 1619
intro 8174
intro 8175
mp 7400 1619 8176
intro 8177
dne 8178
mp 7398 8173 8179
intro 8180
mp 7369 1619 1619
intro 8182
intro 8183
mp 7400 1619 8184
intro 8185
dne 8186
mp 7369 8181 8187
intro 8188
mp 7401 8189 1619
mp 7529 1619 8190
intro 8191
gen 8192
mp 7403 1619 8193
intro 8194
dne 8195
mp 7490 1619 8196
intro 8197
gen 8198
mp 7406 7460 8199
intro 8200
dne 8201
intro 8202
mp 803 1619 1619
intro 8204
intro 8205
mp 902 1619 8206
intro 8207
dne 8208
mp 803 8203 8209
intro 8210
mp 900 1619 1619
intro 8212
intro 8213
mp 902 1619 8214
intro 8215
dne 8216
mp 900 8211 8217
intro 8218
mp 903 1619 1619
intro 8220
intro 8221
mp 905 1619 8222
intro 8223
dne 8224
mp 903 8219 8225
intro 8226
mp 905 1619 6914
intro 8228
dne 8229
mp 307 8227 8230
intro 8231
mp 906 8232 1619
mp 7381 1619 8233
intro 8234
gen 8235
mp 908 1619 8236
intro 8237
dne 8238
mp 7345 1619 8239
intro 8240
gen 8241
mp 911 1619 8242
intro 8243
dne 8244
intro 8245
gen 8246
gen 8247
gen 8248
mp 955 7319 8249
intro 8250
* 427 643
s 8252
= 7 8253
imp 8254 89
all 8255
imp 8256 89
* 1 8253
+ 8258 5
= 814 8259
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 8257 8264
imp 8265 89
imp 8266 89
all 8267
imp 856 89
all 8269
imp 8270 89
= 1931 319
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
imp 317 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
all 8281
spec 464 636 1619
spec 8282 327 8283
spec 8271 5 8284
= 184 8253
imp 8286 89
all 8287
imp 8288 89
+ 8258 17
= 814 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
* 685 814
s 8298
= 7 8299
imp 8300 89
all 8301
imp 8302 89
* 1 8299
+ 8304 5
= 847 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
* 685 636
s 8313
= 184 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 17
= 643 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
= 7 8314
imp 8328 89
all 8329
imp 8330 89
+ 8319 5
= 643 8332
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
imp 8331 8337
imp 8338 89
imp 8339 119
imp 8327 8340
* 687 643
s 8342
= 184 8343
imp 8344 89
all 8345
imp 8346 89
* 1 8343
+ 8348 17
= 814 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8347 8354
imp 8355 89
= 7 8343
imp 8357 89
all 8358
imp 8359 89
+ 8348 5
= 814 8361
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 8360 8366
imp 8367 89
imp 8368 119
imp 8356 8369
all 8370
* 427 814
s 8372
= 184 8373
imp 8374 89
all 8375
imp 8376 89
* 1 8373
+ 8378 17
= 847 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8377 8384
imp 8385 89
= 7 8373
imp 8387 89
all 8388
imp 8389 89
+ 8378 5
= 847 8391
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 8390 8396
imp 8397 89
imp 8398 119
imp 8386 8399
all 8400
all 8401
= 1931 586
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 584 8407
imp 8408 89
= 1931 741
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 740 8414
imp 8415 89
imp 8416 119
imp 8409 8417
all 8418
all 8419
all 8420
spec 754 327 1619
spec 8421 142 8422
spec 8402 17 8423
spec 8371 1 8424
spec 8341 5 8425
= 789 142
imp 8427 89
all 8428
imp 8429 89
= 686 327
imp 8431 89
all 8432
imp 8433 89
imp 8312 8339
imp 8434 8435
imp 807 7769
all 8437
spec 8438 17 1619
spec 8436 1 8439
mp 8430 8440 1619
mp 8266 8441 1619
mp 6620 8426 8442
mp 6802 8443 1619
subst 8312 1 5 8444 1619
mp 8297 1619 8445
intro 8446
gen 8447
mp 8268 8285 8448
intro 8449
dne 8450
intro 8451
intro 8452
intro 8453
gen 8454
gen 8455
gen 8456
gen 8457
gen 8458
gen 8459
gen 8460
mp 881 8251 8461
intro 8462
imp 492 272
imp 377 8464
all 8465
+ 327 17
+ 8467 1
= 8468 5
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8466 8473
imp 8474 89
imp 8475 89
imp 377 8476
imp 8477 89
imp 8478 89
all 8479
+ 636 127
+ 8481 1
= 8482 5
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 415 8487
imp 8488 89
imp 8489 89
imp 377 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
spec 425 128 1619
spec 8495 5 8496
= 686 1078
imp 8498 89
all 8499
imp 8500 89
+ 1083 142
= 17 8502
imp 8503 89
all 8504
imp 8505 89
imp 8506 89
imp 8501 8507
imp 8508 89
imp 856 326
imp 1057 8510
all 8511
all 8512
imp 8513 89
imp 8509 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 823 774
imp 807 8523
all 8524
all 8525
imp 8526 89
all 8527
= 8 327
imp 8529 89
all 8530
imp 8531 89
imp 8532 272
imp 377 8533
all 8534
imp 856 774
imp 1057 8536
all 8537
all 8538
imp 8539 89
all 8540
imp 8541 89
imp 4075 8542
imp 8535 8543
imp 377 8544
= 5505 5
imp 8546 89
all 8547
imp 8548 89
imp 7768 774
imp 635 8550
all 8551
all 8552
imp 8553 89
all 8554
imp 8555 89
imp 8549 8556
imp 415 8557
imp 377 8558
all 8559
= 4133 645
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 642 8565
imp 8566 89
imp 8567 774
imp 635 8568
all 8569
all 8570
imp 8571 89
all 8572
imp 8573 89
imp 6671 8574
imp 415 8575
imp 377 8576
all 8577
all 8578
spec 787 142 1619
spec 8579 127 8580
spec 8560 17 8581
spec 8545 1 8582
mp 377 8583 1619
mp 8466 8584 1619
= 4066 8467
imp 8586 89
all 8587
imp 8588 89
= 4071 8481
imp 8590 89
all 8591
imp 8592 89
imp 8486 4075
imp 8593 8594
= 5505 17
imp 8596 89
all 8597
imp 8598 89
imp 123 8549
imp 8599 8600
all 8601
spec 140 142 1619
spec 8602 5652 8603
spec 8595 1 8604
= 5652 5652
spec 8587 5 1619
refl 5652
law 8608
mp 8606 8607 8609
intro 8610
mp 8589 8605 8611
mp 8472 8612 1619
mp 5865 8585 8613
= 4111 1638
imp 8615 89
all 8616
imp 8617 89
+ 1643 327
= 17 8619
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
imp 8618 8624
imp 8625 89
imp 7768 326
imp 1633 8627
all 8628
all 8629
imp 8630 89
imp 8626 8631
imp 8632 89
imp 8633 89
all 8634
imp 8635 89
imp 8636 89
all 8637
imp 8638 89
* 687 127
s 8640
= 686 8641
imp 8642 89
all 8643
imp 8644 89
* 1 8641
+ 8646 142
= 5 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8645 8652
imp 8653 89
= 142 7387
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 7385 8659
imp 8660 89
= 127 7387
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 7385 8666
imp 8667 89
imp 8661 8668
imp 1057 8669
all 8670
all 8671
imp 8672 89
imp 8654 8673
imp 8674 89
imp 8675 89
all 8676
imp 8532 255
imp 377 8678
all 8679
imp 4079 621
imp 377 8681
all 8682
* 913 142
s 8684
= 184 8685
imp 8686 89
all 8687
imp 8688 89
* 1 8685
+ 8690 17
= 5 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8689 8696
imp 8697 89
= 327 645
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 642 8703
imp 8704 89
imp 8705 659
imp 1633 8706
all 8707
all 8708
imp 8709 89
imp 8698 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 412 8715
imp 8683 8716
imp 617 8717
imp 412 496
imp 377 8719
all 8720
= 5 6795
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 6794 8726
imp 8727 89
= 636 816
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 813 8733
imp 8734 89
= 127 816
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 813 8740
imp 8741 89
imp 8735 8742
imp 635 8743
all 8744
all 8745
imp 8746 89
imp 8728 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 492 8752
imp 8721 8753
imp 488 8754
all 8755
spec 675 1 1619
spec 674 5 8757
spec 8756 127 8758
spec 8718 17 8759
mp 373 8760 1619
mp 8680 8761 1619
= 8482 17
imp 8763 89
all 8764
imp 8765 89
= 128 8481
imp 8767 89
all 8768
imp 8769 89
+ 643 142
= 143 8771
imp 8772 89
all 8773
imp 8774 89
+ 8771 1
= 8776 5
imp 8777 89
all 8778
imp 8779 89
imp 8780 759
imp 8775 8781
spec 7191 8467 7192
spec 8782 5 8783
+ 17 327
= 8785 8467
spec 8768 327 1619
spec 5305 327 5306
mp 8786 8787 8788
intro 8789
mp 8770 8784 8790
mp 8766 8791 1619
mp 132 8762 8792
= 4165 6393
imp 8794 89
all 8795
imp 8796 89
+ 6398 636
= 17 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8797 8803
imp 8804 89
imp 7791 326
imp 6388 8806
all 8807
all 8808
imp 8809 89
imp 8805 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
spec 8816 1 1619
imp 856 8668
imp 1057 8820
all 8821
all 8822
imp 8823 89
imp 8654 8824
imp 8825 89
spec 8634 17 1619
mp 8654 1619 1619
= 327 7689
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 7687 8833
imp 8834 89
= 142 7689
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 7687 8840
imp 8841 89
imp 8835 8842
imp 3857 8843
= 327 816
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 813 8849
imp 8850 89
imp 8735 8851
imp 6388 8852
all 8853
spec 8854 5 1619
spec 8844 1 8855
mp 1057 8856 1619
* 427 847
s 8858
= 7 8859
imp 8860 89
all 8861
imp 8862 89
* 1 8859
+ 8864 5
= 1931 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 8863 8870
imp 8871 89
imp 8872 8835
imp 3857 8873
imp 7791 8735
imp 6388 8875
all 8876
spec 8877 5 1619
spec 8874 1 8878
mp 1057 8879 1619
mp 856 8880 1619
mp 8661 8857 8881
intro 8882
intro 8883
gen 8884
gen 8885
mp 8823 8828 8886
intro 8887
mp 8826 8827 8888
intro 8889
mp 8636 8819 8890
intro 8891
intro 8892
mp 8672 1619 1619
intro 8894
intro 8895
mp 8674 1619 8896
intro 8897
dne 8898
mp 8672 8893 8899
intro 8900
intro 8828
intro 8902
mp 8674 1619 8903
intro 8904
dne 8905
mp 8654 8901 8906
intro 8907
mp 8675 8908 1619
mp 8818 1619 8909
intro 8910
gen 8911
mp 8677 8793 8912
intro 8913
dne 8914
mp 8639 1619 8915
intro 8916
gen 8917
mp 8528 8614 8918
intro 8919
dne 8920
intro 8921
mp 8472 1619 1619
intro 8923
intro 8924
mp 8474 1619 8925
intro 8926
dne 8927
mp 8472 8922 8928
intro 8929
mp 8466 1619 1619
intro 8931
intro 8932
mp 8474 1619 8933
intro 8934
dne 8935
mp 8466 8930 8936
intro 8937
mp 8475 1619 1619
intro 8939
intro 8940
mp 8477 1619 8941
intro 8942
dne 8943
mp 8475 8938 8944
intro 8945
mp 377 1619 1619
intro 8947
intro 8948
mp 8477 1619 8949
intro 8950
dne 8951
mp 377 8946 8952
intro 8953
mp 8478 8954 1619
mp 8522 1619 8955
intro 8956
gen 8957
mp 8480 8497 8958
intro 8959
dne 8960
gen 8961
gen 8962
gen 8963
gen 8964
mp 840 8463 8965
intro 8966
imp 823 8668
imp 1424 8968
all 8969
all 8970
imp 8971 89
all 8972
imp 8973 89
imp 412 8974
all 8975
spec 8975 5 1619
mp 3003 8977 3029
intro 8978
= 184 685
imp 8980 89
all 8981
imp 8982 89
imp 8983 8968
all 8984
all 8985
imp 8986 89
all 8987
imp 8988 89
imp 547 8989
imp 8975 8990
all 8991
= 2 17
imp 8993 89
all 8994
imp 8995 89
imp 311 775
all 8997
all 8998
imp 8999 89
all 9000
imp 9001 89
imp 8996 9002
ind 8975
= 0 319
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
imp 317 9009
imp 9010 89
imp 7394 9011
imp 311 9012
all 9013
all 9014
spec 9000 0 1619
= 184 17
imp 9017 89
all 9018
imp 9019 89
spec 196 5 1619
= 789 0
imp 9022 89
all 9023
imp 9024 89
imp 112 3138
imp 9025 9026
spec 6680 0 6681
spec 9027 5 9028
mp 311 9029 1619
spec 112 5 1619
mp 8996 9030 9031
mp 9020 9021 9032
intro 9033
dne 9034
intro 9035
intro 9036
gen 9037
gen 9038
mp 9015 9016 9039
intro 9040
intro 9041
mp 9003 9004 9042
mp 412 1619 1619
= 184 687
imp 9045 89
all 9046
imp 9047 89
imp 856 659
imp 9048 9049
all 9050
all 9051
imp 9052 89
all 9053
imp 9054 89
imp 7696 89
all 9056
imp 823 89
all 9058
imp 9059 89
= 847 319
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 317 9065
imp 9066 89
imp 9067 89
all 9068
imp 9069 89
all 9070
spec 464 327 1619
spec 9071 142 9072
spec 9060 5 9073
imp 7768 8742
imp 917 9075
all 9076
all 9077
imp 9078 89
all 9079
imp 9080 89
* 685 327
s 9082
= 184 9083
imp 9084 89
all 9085
imp 9086 89
* 1 9083
+ 9088 17
= 5 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 9087 9094
imp 9095 89
imp 8851 8742
imp 807 9097
all 9098
all 9099
imp 9100 89
imp 9096 9101
imp 9102 89
imp 9103 89
all 9104
imp 8532 1491
imp 377 9106
all 9107
* 687 636
s 9109
= 184 9110
imp 9111 89
all 9112
imp 9113 89
* 1 9110
+ 9115 17
= 5 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9114 9121
imp 9122 89
= 636 849
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 846 9128
imp 9129 89
= 127 849
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
imp 846 9135
imp 9136 89
imp 9130 9137
imp 1057 9138
all 9139
all 9140
imp 9141 89
imp 9123 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 8532 9147
imp 9108 9148
imp 3199 9149
imp 412 1994
imp 377 9151
all 9152
= 5 8290
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
imp 8289 9158
imp 9159 89
= 643 7761
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 7759 9165
imp 9166 89
= 127 7761
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
imp 7759 9172
imp 9173 89
imp 9167 9174
imp 635 9175
all 9176
all 9177
imp 9178 89
imp 9160 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 4079 9184
imp 9153 9185
imp 3228 9186
all 9187
= 814 645
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 642 9193
imp 9194 89
imp 9195 659
imp 635 9196
all 9197
all 9198
imp 9199 89
imp 631 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 412 9205
imp 624 9206
imp 617 9207
all 9208
all 9209
spec 675 5 1619
spec 9210 127 9211
spec 9188 17 9212
spec 9150 1 9213
mp 488 9214 1619
= 8 643
imp 9216 89
all 9217
imp 9218 89
imp 9219 1491
imp 377 9220
spec 9221 1 1619
mp 377 9222 1619
= 143 636
imp 9224 89
all 9225
imp 9226 89
imp 5865 123
imp 3109 9228
spec 140 1 1619
spec 139 127 9230
spec 9229 327 9231
mp 492 9232 1619
mp 9227 9233 1619
mp 4079 9223 9234
intro 9235
intro 9236
gen 9237
mp 499 9215 9238
= 5505 142
imp 9240 89
all 9241
imp 9242 89
imp 6671 123
imp 7910 9244
spec 139 636 9230
spec 9245 127 9246
* 685 643
s 9248
= 7 9249
imp 9250 89
all 9251
imp 9252 89
* 1 9249
+ 9254 5
= 814 9255
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 9253 9260
imp 9261 89
= 8 814
imp 9263 89
all 9264
imp 9265 89
imp 9262 9266
= 8 847
imp 9268 89
all 9269
imp 9270 89
imp 856 9271
all 9272
= 8 1931
imp 9274 89
all 9275
imp 9276 89
imp 8278 9277
all 9278
all 9279
spec 680 636 1619
spec 9280 327 9281
spec 9273 17 9282
spec 9267 1 9283
mp 7696 9284 1619
mp 9219 9247 9285
mp 9243 9286 1619
mp 492 9239 9287
imp 7791 9137
imp 1862 9289
all 9290
all 9291
imp 9292 89
all 9293
imp 9294 89
spec 9293 1 1619
= 5 327
imp 9297 89
= 789 643
imp 9299 89
all 9300
imp 9301 89
= 636 8391
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 8390 9307
imp 9308 89
= 142 8391
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
imp 8390 9314
imp 9315 89
imp 9309 9316
imp 9302 9317
= 327 7761
imp 9319 89
all 9320
imp 9321 89
imp 9322 89
imp 7759 9323
imp 9324 89
imp 9167 9325
imp 1633 9326
all 9327
spec 9328 5 1619
spec 9318 1 9329
mp 807 9330 1619
* 427 1931
s 9332
= 7 9333
imp 9334 89
all 9335
imp 9336 89
* 1 9333
+ 9338 5
= 4133 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9337 9344
imp 9345 89
imp 9346 9309
imp 9302 9347
imp 7815 9167
imp 1633 9349
all 9350
spec 9351 5 1619
spec 9348 1 9352
mp 807 9353 1619
mp 7768 9354 1619
mp 8851 9331 9355
intro 9356
spec 7912 327 7913
spec 7919 327 7920
mp 917 9359 1619
mp 3114 9358 9360
mp 9298 9361 1619
mp 807 9357 9362
mp 8742 1619 9363
intro 9364
* 6 814
s 9366
= 184 9367
imp 9368 89
all 9369
imp 9370 89
* 1 9367
+ 9372 17
= 142 9373
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 9371 9378
imp 9379 89
subst 258 5 327 1619 2698
* 913 847
s 9382
= 7 9383
imp 9384 89
all 9385
imp 9386 89
* 1 9383
+ 9388 5
= 1931 9389
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
imp 9387 9394
imp 9395 89
* 1858 814
s 9397
= 7 9398
imp 9399 89
all 9400
imp 9401 89
* 1 9398
+ 9403 5
= 142 9404
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 9402 9409
imp 9410 89
= 686 9383
imp 9412 89
all 9413
imp 9414 89
+ 9388 142
= 1931 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9415 9421
imp 9422 89
* 1858 1931
s 9424
= 4111 9425
imp 9426 89
all 9427
imp 9428 89
* 1 9425
+ 9430 327
= 4133 9431
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 9429 9436
imp 9437 89
= 7 9425
imp 9439 89
all 9440
imp 9441 89
+ 9430 5
= 4133 9443
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 9442 9448
imp 9449 89
imp 9450 5886
imp 9438 9451
* 6480 4133
s 9453
= 184 9454
imp 9455 89
all 9456
imp 9457 89
* 1 9454
+ 9459 17
= 7748 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9458 9465
imp 9466 89
= 7 9454
imp 9468 89
all 9469
imp 9470 89
+ 9459 5
= 7748 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9471 9477
imp 9478 89
imp 9479 119
imp 9467 9480
all 9481
* 427 7748
s 9483
= 184 9484
imp 9485 89
all 9486
imp 9487 89
* 1 9484
+ 9489 17
= 7846 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9488 9495
imp 9496 89
= 7 9484
imp 9498 89
all 9499
imp 9500 89
+ 9489 5
= 7846 9502
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9501 9507
imp 9508 89
imp 9509 119
imp 9497 9510
all 9511
all 9512
= 7867 586
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
imp 584 9518
imp 9519 89
= 7867 741
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 740 9525
imp 9526 89
imp 9527 119
imp 9520 9528
all 9529
all 9530
all 9531
spec 754 847 1619
spec 9532 814 9533
spec 9513 327 9534
spec 9482 127 9535
spec 9452 1 9536
mp 9423 9537 1619
mp 9396 9538 1619
subst 9411 127 1 9539 1619
intro 9540
* 6 1931
s 9542
= 184 9543
imp 9544 89
all 9545
imp 9546 89
* 1 9543
+ 9548 17
= 4133 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9547 9554
imp 9555 89
refl 327
law 9557
subst 1995 327 5 9381 9558
subst 9556 5 327 9559 1619
mp 9396 9541 9560
subst 9380 327 5 9381 9561
mp 8742 1619 9562
intro 9563
mp 9298 9365 9564
intro 9565
dne 9566
intro 9567
intro 9568
gen 9569
gen 9570
mp 9078 9296 9571
intro 9572
intro 9573
mp 9100 1619 1619
intro 9575
intro 9576
mp 9102 1619 9577
intro 9578
dne 9579
mp 9100 9574 9580
intro 9581
mp 9096 1619 1619
intro 9583
intro 9584
mp 9102 1619 9585
intro 9586
dne 9587
mp 9096 9582 9588
intro 9589
mp 9103 9590 1619
mp 9295 1619 9591
intro 9592
gen 9593
mp 9105 9288 9594
intro 9595
dne 9596
mp 9081 1619 9597
intro 9598
gen 9599
mp 9057 9074 9600
intro 9601
dne 9602
mp 9055 1619 9603
intro 9604
gen 9605
mp 8973 9044 9606
intro 9607
dne 9608
intro 9609
= 25 183
imp 9611 89
all 9612
imp 9613 89
imp 201 123
imp 9614 9615
spec 139 208 9230
spec 9616 17 9617
spec 117 1 1619
mp 117 9618 9619
mp 547 9620 1619
mp 412 9610 9621
intro 9622
intro 9623
gen 9624
mp 8992 9043 9625
mp 8976 8979 9626
intro 9627
intro 9628
intro 9629
gen 9630
gen 9631
gen 9632
gen 9633
mp 788 8967 9634
intro 9635
+ 594 5
= 9637 327
imp 9638 89
all 9639
imp 9640 89
imp 9641 89
imp 740 9642
imp 9643 89
+ 594 17
= 9645 327
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 584 9650
imp 9651 89
= 789 9083
imp 9653 89
all 9654
imp 9655 89
* 9083 1
+ 9657 127
= 9658 636
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 9656 9663
imp 9664 89
= 7 9083
imp 9666 89
all 9667
imp 9668 89
+ 9657 5
= 9670 636
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9669 9675
imp 9676 89
imp 9677 1381
imp 9665 9678
* 9110 1
+ 9680 17
= 9681 643
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9114 9686
imp 9687 89
= 7 9110
imp 9689 89
all 9690
imp 9691 89
+ 9680 5
= 9693 643
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9692 9698
imp 9699 89
imp 9700 119
imp 9688 9701
all 9702
= 711 814
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 710 9708
imp 9709 89
= 433 814
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 431 9715
imp 9716 89
imp 9717 119
imp 9710 9718
all 9719
all 9720
spec 730 142 1619
spec 9721 312 9722
spec 9703 5 9723
spec 9679 1 9724
+ 9088 5
= 636 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9669 9731
imp 9732 89
imp 9733 9677
* 638 1
+ 9735 5
= 9736 643
imp 9737 89
all 9738
imp 9739 89
imp 9740 89
imp 642 9741
imp 9742 89
imp 652 9743
all 9744
= 814 319
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 317 9750
imp 9751 89
= 447 814
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 317 9757
imp 9758 89
imp 9752 9759
all 9760
all 9761
spec 735 142 1619
spec 9762 127 9763
spec 9745 17 9764
spec 9734 5 9765
mp 593 9766 1619
mp 9652 9725 9767
spec 9734 1 9765
mp 748 9769 1619
mp 9644 9768 9770
intro 9771
intro 9772
gen 9773
gen 9774
gen 9775
gen 9776
gen 9777
mp 755 9636 9778
intro 9779
mp 317 1619 1619
intro 9781
intro 9782
mp 325 1619 9783
intro 9784
dne 9785
mp 317 1619 9786
mp 323 1619 1619
intro 9788
intro 9789
mp 325 1619 9790
intro 9791
dne 9792
spec 9647 1 1619
* 552 5
+ 9795 17
= 9796 1
subst 1774 142 319 1619 4214
= 9796 42
= 594 585
spec 66 313 1619
spec 9800 1 9801
refl 447
law 9803
subst 9799 446 318 9802 9804
subst 9797 319 142 9798 9805
mp 448 9794 9806
intro 9807
mp 9649 1619 9808
intro 9809
gen 9810
mp 322 9793 9811
intro 9812
dne 9813
mp 451 9787 9814
intro 9815
intro 9816
gen 9817
gen 9818
gen 9819
gen 9820
mp 736 9780 9821
intro 9822
imp 697 89
all 9824
= 127 17
+ 692 17
= 693 9827
= 4200 5304
= 142 127
imp 9829 9830
spec 4206 17 4207
spec 9831 692 9832
+ 6426 142
= 9834 1
= 636 1
* 687 1
+ 9837 127
+ 6426 127
= 9838 9839
= 789 687
imp 9841 89
all 9842
imp 9843 89
= 686 913
imp 9845 89
all 9846
imp 9847 89
+ 1077 127
= 9849 636
+ 9837 142
= 9851 636
imp 9852 219
imp 9850 9853
imp 9848 9854
= 4111 1858
imp 9856 89
all 9857
imp 9858 89
+ 1637 142
= 9860 643
* 913 1
+ 9862 327
= 9863 643
imp 9864 219
imp 9861 9865
imp 9859 9866
all 9867
= 4165 6480
imp 9869 89
all 9870
imp 9871 89
+ 6392 327
= 9873 814
* 1858 1
+ 9875 17
= 9876 814
imp 9877 219
imp 9874 9878
imp 9872 9879
all 9880
all 9881
= 686 6639
imp 9883 89
all 9884
imp 9885 89
+ 6481 127
= 9887 847
* 6480 1
+ 9889 17
= 9890 847
imp 9891 219
imp 9888 9892
imp 9886 9893
all 9894
all 9895
all 9896
all 4132
spec 705 327 1619
spec 9898 142 9899
spec 9897 17 9900
spec 9882 127 9901
spec 9868 1 9902
spec 9855 5 9903
mp 9844 9904 1619
mp 697 9905 1619
mp 694 9906 1619
mp 123 7105 9907
= 4111 913
imp 9909 89
all 9910
imp 9911 89
= 9834 636
= 9838 636
imp 9914 412
imp 9913 9915
imp 9912 9916
= 4165 1858
imp 9918 89
all 9919
imp 9920 89
+ 1637 327
= 9922 643
+ 9862 142
= 9924 643
imp 9925 219
imp 9923 9926
imp 9921 9927
all 9928
= 4178 6480
imp 9930 89
all 9931
imp 9932 89
+ 6392 636
= 9934 814
imp 9935 9878
imp 9933 9936
all 9937
all 9938
spec 9897 127 9900
spec 9939 17 9940
spec 9929 5 9941
spec 9917 1 9942
mp 691 9943 1619
mp 694 9944 1619
mp 697 9945 1619
mp 219 9908 9946
subst 258 5 1 9947 2698
subst 273 1 5 9948 4378
refl 9827
law 9950
subst 9840 5 1 9949 9951
= 1 9849
refl 696
law 9954
subst 9953 696 327 1619 9955
subst 9836 696 9827 9952 9956
subst 9835 327 9827 9957 1619
mp 9828 9833 9958
mp 9826 1619 9959
intro 9960
gen 9961
mp 9825 1619 9962
intro 9963
dne 9964
mp 37 1619 9965
intro 9966
gen 9967
mp 714 1619 9968
intro 9969
dne 9970
intro 9971
mp 722 1619 1619
intro 9973
intro 9974
mp 724 1619 9975
intro 9976
dne 9977
mp 722 9972 9978
intro 9979
mp 431 1619 1619
intro 9981
intro 9982
mp 724 1619 9983
intro 9984
dne 9985
mp 431 9980 9986
intro 9987
mp 725 9988 1619
intro 9989
mp 715 1619 1619
intro 9991
intro 9992
mp 717 1619 9993
intro 9994
dne 9995
mp 715 9990 9996
intro 9997
intro 6308
intro 9999
mp 717 1619 10000
intro 10001
dne 10002
mp 710 9998 10003
intro 10004
mp 718 10005 1619
intro 10006
intro 10007
gen 10008
gen 10009
gen 10010
gen 10011
mp 731 9823 10012
intro 10013
s 9834
+ 10015 1
= 10016 9834
imp 10017 89
all 10018
imp 10019 89
spec 196 693 1619
+ 9849 1
= 10022 9834
imp 10023 89
all 10024
imp 10025 89
= 10016 9849
imp 10027 89
all 10028
imp 10029 89
+ 6840 327
s 10031
+ 10032 1
* 913 17
+ 10034 142
= 10033 10035
imp 10036 89
all 10037
imp 10038 89
+ 10035 1
= 10040 5
imp 10041 89
all 10042
imp 10043 89
= 10033 5
imp 10045 89
all 10046
imp 10047 89
imp 10044 10048
imp 10039 10049
* 1858 142
+ 10051 636
s 10052
+ 10053 1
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
s 693
spec 140 10066 1619
spec 10065 696 10067
spec 10050 693 10068
+ 6426 687
+ 10070 1
= 10071 9849
imp 10072 89
all 10073
imp 10074 89
= 10016 10070
imp 10076 89
all 10077
imp 10078 89
+ 6840 913
= 10033 10080
imp 10081 89
all 10082
imp 10083 89
+ 10080 1
= 10085 5
imp 10086 89
all 10087
imp 10088 89
imp 10089 10048
imp 10084 10090
+ 692 685
spec 10065 10092 10067
spec 10091 696 10093
+ 6426 685
+ 10095 1
= 10096 10070
imp 10097 89
all 10098
imp 10099 89
= 10016 10095
imp 10101 89
all 10102
imp 10103 89
+ 6840 687
= 10033 10105
imp 10106 89
all 10107
imp 10108 89
+ 10105 1
= 10110 5
imp 10111 89
all 10112
imp 10113 89
imp 10114 10048
imp 10109 10115
+ 692 427
spec 10065 10117 10067
spec 10116 10092 10118
= 10066 10117
= 10015 1
imp 10121 10048
spec 125 10066 1619
spec 10122 10117 10123
= 1 10095
addS 692 127
law 10126
refl 10117
law 10128
subst 10125 10117 10066 10127 10129
mp 10120 10124 10130
mp 10104 10119 10131
+ 6426 1
= 10133 6426
imp 10134 89
all 10135
imp 10136 89
+ 6840 1
= 10138 6840
imp 10139 89
all 10140
imp 10141 89
+ 6840 5
= 10110 10143
imp 10144 89
all 10145
imp 10146 89
imp 4270 10147
imp 10142 10148
+ 10051 1
= 10150 10051
imp 10151 89
all 10152
imp 10153 89
+ 10051 17
+ 10155 1
+ 10051 5
= 10156 10157
imp 10158 89
all 10159
imp 10160 89
imp 123 10161
imp 10154 10162
all 10163
+ 8091 1
= 10165 127
imp 10166 89
all 10167
imp 10168 89
+ 8091 17
+ 10170 1
= 10171 150
imp 10172 89
all 10173
imp 10174 89
imp 123 10175
imp 10169 10176
all 10177
all 10178
spec 159 692 1619
spec 10179 692 10180
spec 10164 427 10181
spec 10149 685 10182
spec 107 692 1619
mp 10137 10183 10184
mp 691 10185 1619
mp 10100 10132 10186
mp 10079 10094 10187
+ 1077 1
= 10189 9849
imp 10190 89
all 10191
imp 10192 89
= 10071 1077
imp 10194 89
all 10195
imp 10196 89
= 10085 10034
imp 10198 89
all 10199
imp 10200 89
+ 10034 1
= 10202 5
imp 10203 89
all 10204
imp 10205 89
imp 10206 10089
imp 10201 10207
+ 10051 1858
+ 10209 1
= 10210 17
imp 10211 89
all 10212
imp 10213 89
= 10210 5
imp 10215 89
all 10216
imp 10217 89
imp 123 10218
imp 10214 10219
all 10220
spec 140 10092 1619
spec 10221 695 10222
spec 10208 696 10223
* 687 183
+ 10225 1
= 10226 1077
imp 10227 89
all 10228
imp 10229 89
= 10071 10225
imp 10231 89
all 10232
imp 10233 89
* 913 427
= 10085 10235
imp 10236 89
all 10237
imp 10238 89
+ 10235 1
= 10240 5
imp 10241 89
all 10242
imp 10243 89
imp 10244 10089
imp 10239 10245
* 685 6
spec 10221 10247 10222
spec 10246 695 10248
= 10092 10247
= 10070 1
imp 10251 10089
spec 125 10092 1619
spec 10252 10247 10253
= 1 10225
mulS 685 5
law 10256
refl 10247
law 10258
subst 10255 10247 10092 10257 10259
mp 10250 10254 10260
mp 10234 10249 10261
= 10240 1637
imp 10263 89
all 10264
imp 10265 89
imp 3138 10266
imp 6839 10267
= 4178 1858
imp 10269 89
all 10270
imp 10271 89
* 1858 17
+ 10273 1
= 10274 6392
imp 10275 89
all 10276
imp 10277 89
imp 123 10278
imp 10272 10279
all 10280
= 7991 127
imp 10282 89
all 10283
imp 10284 89
* 6480 17
+ 10286 1
= 10287 163
imp 10288 89
all 10289
imp 10290 89
imp 123 10291
imp 10285 10292
all 10293
all 10294
spec 172 685 1619
spec 10295 685 10296
spec 10281 6 10297
spec 10268 1 10298
mp 6835 10299 6873
mp 201 10300 1619
mp 10230 10262 10301
mp 10197 10224 10302
= 696 696
spec 10191 17 1619
mp 10304 10305 9955
intro 10306
mp 10193 10303 10307
mp 10075 10188 10308
mp 10030 10069 10309
= 696 693
= 9849 1
imp 10312 10044
spec 125 696 1619
spec 10313 693 10314
= 1 9834
refl 693
law 10317
subst 10316 693 327 1619 10318
subst 10312 327 693 10319 1619
mp 10311 10315 10320
mp 10026 10310 10321
mp 10020 10021 10322
intro 10323
imp 219 89
spec 683 1 1619
spec 682 5 10326
mp 10325 10327 1619
mp 201 10324 10328
intro 10329
dne 10330
intro 10331
intro 10332
intro 10333
gen 10334
gen 10335
gen 10336
gen 10337
gen 10338
gen 10339
mp 706 10014 10340
intro 10341
imp 273 89
spec 225 1 1619
spec 224 5 10344
mp 219 10345 6017
imp 1381 136
spec 125 5 1619
spec 10347 1 10348
subst 273 1 5 1619 4378
mp 119 10349 10350
mp 123 1619 10351
intro 10352
mp 10343 10346 10353
intro 10354
gen 10355
gen 10356
mp 684 10342 10357
intro 10358
+ 5 318
= 10360 142
spec 3107 318 1619
* 5 552
+ 17 10363
= 10364 1
spec 3673 318 3674
subst 10365 319 142 9798 10366
mp 10361 10362 10367
intro 10368
mp 3109 1619 10369
intro 10370
gen 10371
mp 322 9793 10372
intro 10373
dne 10374
intro 10375
gen 10376
gen 10377
gen 10378
gen 10379
mp 681 10359 10380
intro 10381
s 4157
* 10383 1
* 9083 17
s 10385
= 10384 10386
imp 10387 89
all 10388
imp 10389 89
imp 1333 10390
all 10391
imp 10392 89
all 10393
imp 219 496
imp 377 10395
all 10396
* 6 636
s 10398
* 10399 1
* 7683 17
s 10401
= 10400 10402
imp 10403 89
all 10404
imp 10405 89
imp 547 10406
all 10407
imp 10408 89
all 10409
imp 10410 89
imp 10397 10411
imp 488 10412
spec 566 17 1619
spec 10413 5 10414
mp 617 10415 1619
mp 624 10416 1619
+ 9088 127
= 5 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 9656 10423
imp 10424 89
imp 823 8742
imp 807 10426
all 10427
all 10428
imp 10429 89
imp 10425 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
s 9795
* 551 327
+ 10437 17
* 10436 10438
+ 327 10439
= 10440 586
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 584 10445
imp 10446 89
* 9110 127
s 10448
* 9109 643
+ 10450 142
* 10449 10451
+ 643 10452
= 10453 645
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 642 10458
imp 10459 89
imp 652 10460
imp 635 10461
all 10462
all 10463
imp 10464 89
imp 10447 10465
imp 10466 89
s 446
* 312 142
+ 10469 5
* 10468 10470
+ 142 10471
spec 10433 10472 1619
= 25 551
imp 10474 89
all 10475
imp 10476 89
imp 136 7918
spec 190 5 1619
spec 10478 312 10479
= 143 551
imp 10481 89
all 10482
imp 10483 89
imp 5865 136
imp 4065 10485
= 143 17
imp 10487 89
all 10488
imp 10489 89
imp 123 759
imp 10490 10491
all 10492
spec 140 5 1619
spec 10493 127 10494
spec 10486 312 10495
mp 3023 10496 1619
+ 7586 1
= 10498 551
imp 10499 89
all 10500
imp 10501 89
= 143 7586
imp 10503 89
all 10504
imp 10505 89
* 51 327
= 4066 10507
imp 10508 89
all 10509
imp 10510 89
+ 10507 1
= 10512 5
imp 10513 89
all 10514
imp 10515 89
imp 10516 5865
imp 10511 10517
= 4071 17
imp 10519 89
all 10520
imp 10521 89
imp 123 4075
imp 10522 10523
all 10524
spec 140 127 1619
spec 10525 6967 10526
spec 10518 312 10527
= 127 6967
spec 5887 6967 5888
= 1 7586
spec 56 127 1619
refl 6967
law 10533
subst 10531 6967 127 10532 10534
mp 10529 10530 10535
mp 10506 10528 10536
= 143 142
imp 10538 89
all 10539
imp 10540 89
= 10512 692
imp 10542 89
all 10543
imp 10544 89
imp 5865 10545
imp 4017 10546
= 364 687
imp 10548 89
all 10549
imp 10550 89
+ 6563 1
= 10552 1077
imp 10553 89
all 10554
imp 10555 89
imp 123 10556
imp 10551 10557
all 10558
= 10552 163
imp 10560 89
all 10561
imp 10562 89
imp 123 10563
imp 617 10564
all 10565
all 10566
spec 172 51 1619
spec 10567 183 10568
spec 10559 127 10569
spec 10547 127 10570
spec 368 17 1619
mp 4013 10571 10572
spec 107 127 1619
mp 10541 10573 10574
mp 10502 10537 10575
mp 10484 10497 10576
mp 10477 10480 10577
mp 584 1619 10578
* 1 10470
+ 10580 142
* 10581 313
+ 10582 5
= 10472 10583
spec 10442 10581 1619
s 594
* 10586 10438
+ 327 10587
* 1 10438
+ 10589 327
* 10590 552
+ 10591 17
= 10588 10592
s 9657
* 9082 636
+ 10595 5
* 10594 10596
+ 636 10597
* 1 10596
+ 10599 636
* 10600 9083
+ 10601 5
= 10598 10602
all 10603
s 9680
* 9109 17
+ 10606 5
* 10605 10607
+ 17 10608
* 1 10607
+ 10610 17
* 10611 9110
+ 10612 5
= 10609 10613
all 10614
all 10615
spec 579 312 1619
spec 10616 142 10617
spec 10604 5 10618
spec 10593 1 10619
mp 10584 10585 10620
intro 10621
mp 10444 10579 10622
intro 10623
mp 10447 1619 10624
= 9735 10452
imp 10626 89
all 10627
imp 10628 89
* 8253 1
= 10630 5
imp 10631 89
all 10632
imp 10633 89
+ 814 5
= 10635 8290
imp 10636 89
all 10637
imp 10638 89
imp 10639 89
imp 8289 10640
imp 10641 89
imp 10634 10642
imp 8297 10643
+ 10595 127
* 10386 10645
= 184 8299
imp 10647 89
all 10648
imp 10649 89
+ 8304 17
= 847 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10650 10656
imp 10657 89
* 8299 1
= 10659 5
imp 10660 89
all 10661
imp 10662 89
+ 847 5
= 10664 10651
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 10650 10669
imp 10670 89
imp 10663 10671
imp 10658 10672
all 10673
= 184 8859
imp 10675 89
all 10676
imp 10677 89
+ 8864 17
= 1931 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
imp 10678 10684
imp 10685 89
* 8859 1
= 10687 5
imp 10688 89
all 10689
imp 10690 89
+ 1931 5
= 10692 10679
imp 10693 89
all 10694
imp 10695 89
imp 10696 89
imp 10678 10697
imp 10698 89
imp 10691 10699
imp 10686 10700
all 10701
all 10702
= 4133 586
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 584 10708
imp 10709 89
+ 4133 5
= 10711 586
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 584 10716
imp 10717 89
imp 598 10718
imp 10710 10719
all 10720
all 10721
all 10722
spec 612 636 1619
spec 10723 327 10724
spec 10703 5 10725
spec 10674 1 10726
spec 10644 10646 10727
mp 652 10728 1619
= 9735 10449
imp 10730 89
all 10731
imp 10732 89
* 913 643
s 10734
* 10735 142
s 10736
= 10630 10737
imp 10738 89
all 10739
imp 10740 89
* 10737 5
= 10630 10742
imp 10743 89
all 10744
imp 10745 89
imp 10741 10746
= 10659 17
imp 10748 89
all 10749
imp 10750 89
= 10659 69
imp 10752 89
all 10753
imp 10754 89
imp 10751 10755
all 10756
spec 397 10383 1619
spec 10757 10386 10758
spec 10747 10645 10759
* 6 643
s 10761
* 10762 1
= 10763 10737
imp 10764 89
all 10765
imp 10766 89
imp 3602 10767
spec 10768 5 1619
mp 635 10769 1619
mp 10733 10760 10770
mp 10629 10729 10771
intro 10772
intro 10773
gen 10774
gen 10775
mp 10464 10625 10776
intro 10777
mp 10467 10473 10778
intro 10779
mp 10435 1619 10780
intro 10781
gen 10782
mp 10394 10417 10783
intro 10784
dne 10785
intro 10786
intro 10787
intro 10788
gen 10789
gen 10790
gen 10791
gen 10792
mp 676 10382 10793
intro 10794
mp 584 1619 1619
intro 10796
intro 10797
mp 592 1619 10798
intro 10799
dne 10800
mp 584 1619 10801
mp 590 1619 1619
intro 10803
intro 10804
mp 592 1619 10805
intro 10806
dne 10807
+ 636 17
= 10809 10418
imp 10810 89
all 10811
imp 10812 89
= 9657 17
imp 10814 89
all 10815
+ 643 127
+ 9115 142
= 10817 10818
imp 10819 89
all 10820
imp 10821 89
* 8 9083
+ 10823 127
= 10809 10824
spec 10820 8 1619
* 18 9110
+ 10827 142
= 5304 10828
* 5 9083
+ 10830 127
refl 636
law 10832
subst 2026 636 10831 1619 10833
* 17 9110
+ 10835 142
+ 10836 1
= 10837 10828
* 9110 5
= 1 10839
refl 9657
law 10841
subst 10840 9657 17 1619 10842
subst 1146 17 9657 10843 4415
+ 10836 10839
= 10845 1
* 1 2516
* 5 2516
+ 328 127
+ 10848 10849
+ 5 10850
+ 1962 10851
+ 10847 10852
+ 1 10853
= 1 10828
= 10828 1
+ 10848 328
+ 5 10857
+ 1962 10858
+ 10847 10859
+ 1 10860
+ 10861 127
* 5 2578
* 17 2578
+ 10864 4883
+ 17 10865
+ 984 10866
+ 10863 10867
+ 5 10868
+ 10869 142
= 10870 1
+ 10860 127
+ 1 10872
+ 10868 142
+ 5 10874
= 10875 8
= 10874 1
+ 10859 127
+ 10847 10878
+ 10867 142
+ 10863 10880
+ 10863 1
= 10881 10882
= 10880 1
+ 10858 127
+ 1962 10885
+ 10866 142
+ 984 10887
+ 984 1
= 10888 10889
= 10887 1
+ 10857 127
+ 5 10892
+ 10865 142
+ 17 10894
= 10895 25
+ 10865 1
+ 4883 1
+ 10864 10898
= 10897 10899
* 636 643
* 127 10901
+ 10902 5
+ 10903 1
+ 10902 8
= 10904 10905
all 10906
spec 23 10848 1619
spec 10907 328 10908
spec 10900 127 10909
refl 10893
law 10911
subst 10896 10892 10850 10910 10912
+ 10866 1
+ 17 10897
= 10914 10915
+ 127 8
= 174 10917
all 10918
spec 23 5 1619
spec 10919 10857 10920
spec 10916 127 10921
subst 10891 10893 10851 10913 10922
refl 10886
law 10924
subst 10890 10885 10851 10923 10925
+ 10867 1
+ 984 10914
= 10927 10928
+ 5023 5
+ 10930 1
+ 5023 8
= 10931 10932
all 10933
spec 23 1962 1619
spec 10934 10858 10935
spec 10929 127 10936
subst 10884 10886 10852 10926 10937
refl 10879
law 10939
subst 10883 10878 10852 10938 10940
+ 10868 1
+ 10863 10927
= 10942 10943
* 17 10901
+ 10945 5
+ 10946 1
+ 10945 8
= 10947 10948
all 10949
spec 23 10847 1619
spec 10950 10859 10951
spec 10944 127 10952
subst 10877 10879 10853 10941 10953
refl 10873
law 10955
subst 10876 10872 10853 10954 10956
+ 10869 1
+ 5 10942
= 10958 10959
spec 23 1 1619
spec 22 10860 10961
spec 10960 127 10962
subst 10871 10873 10854 10957 10963
= 10828 4200
= 10827 1
+ 2516 327
+ 51 10967
* 13 10968
+ 2578 636
+ 51 10970
* 5716 10971
= 10972 1
+ 10847 1962
+ 1 10974
+ 10975 10858
+ 10863 984
+ 5 10977
+ 10978 10866
= 10979 1
+ 10974 10858
+ 1 10981
+ 10977 10866
+ 5 10983
= 10984 8
+ 10977 1
+ 10863 10889
= 10986 10987
spec 10950 1962 10951
spec 10988 10858 10989
refl 10982
law 10991
subst 10985 10981 10860 10990 10992
+ 10978 1
+ 5 10986
= 10994 10995
spec 22 10974 10961
spec 10996 10858 10997
subst 10980 10982 10861 10993 10998
* 1 10968
* 5 10968
+ 11000 11001
* 5 10971
* 17 10971
+ 11003 11004
= 11005 1
+ 10975 11001
+ 10978 11004
= 11008 10994
= 11004 1
* 5 51
* 5 10967
+ 11011 11012
* 17 10970
+ 2279 11014
= 11015 1
+ 5 11012
+ 17 11014
= 11018 25
+ 2578 1
* 17 11020
+ 10864 70
= 11021 11022
* 127 8
+ 163 386
= 11024 11025
all 11026
spec 74 5 1619
spec 11027 2516 11028
spec 11023 327 11029
refl 11017
law 11031
subst 11019 11012 10857 11030 11032
+ 1 11014
= 11015 11034
spec 53 5 1619
refl 11013
law 11037
subst 11035 11011 5 11036 11038
subst 11016 11017 10858 11033 11039
* 17 364
+ 2279 70
= 11041 11042
spec 11027 51 11028
spec 11043 10967 11044
subst 11010 11013 10858 11040 11045
refl 11007
law 11047
subst 11009 11001 10858 11046 11048
+ 1 11004
= 11005 11050
= 11003 1
* 1 10967
+ 52 11053
* 5 10970
+ 11011 11055
= 11056 1
+ 1 11053
+ 5 11055
= 11059 8
* 5 11020
+ 10863 59
= 11061 11062
spec 74 1 1619
spec 73 2516 11064
spec 11063 327 11065
refl 11058
law 11067
subst 11060 11053 10974 11066 11068
+ 1 11055
= 11056 11070
spec 53 1 1619
refl 11054
law 11073
subst 11071 52 1 11072 11074
subst 11057 11058 10975 11069 11075
* 5 364
+ 11011 59
= 11077 11078
spec 73 51 11064
spec 11079 10967 11080
subst 11052 11054 10975 11076 11081
refl 11002
law 11083
subst 11051 11000 10975 11082 11084
subst 11006 11007 10976 11049 11085
* 5716 1
+ 59 70
= 11087 11088
spec 80 1 1619
spec 79 5 11090
spec 11089 10968 11091
subst 10973 11002 10976 11086 11092
subst 10973 10976 10861 10999 11093
* 13 9083
* 5716 9110
= 11096 11087
= 9110 1
+ 10967 51
+ 10970 51
= 11100 1
+ 51 327
+ 2516 11102
+ 2578 364
+ 51 11020
= 11104 11105
+ 10901 8
+ 10901 1
+ 5 11108
= 11107 11109
all 11110
spec 34 2516 1619
spec 11111 51 11112
spec 11106 327 11113
+ 327 51
+ 2516 11115
+ 636 51
+ 2578 11117
= 11118 11020
spec 5376 51 5377
refl 11116
law 11121
subst 11119 11115 11102 11120 11122
+ 10970 1
+ 2578 4071
= 11124 11125
+ 10901 5
+ 11127 1
= 11128 11107
all 11129
spec 23 2516 1619
spec 11130 327 11131
spec 11126 51 11132
subst 11101 11116 11103 11123 11133
subst 11101 11103 10968 11114 11134
s 10967
= 1 11100
+ 10967 0
s 11138
+ 10970 0
s 11140
= 11141 208
add0 10967
law 11143
refl 11139
law 11145
subst 11142 11138 10967 11144 11146
addS 10967 0
law 11148
subst 11101 11139 11136 11147 11149
refl 11099
law 11151
subst 11137 11099 11136 11150 11152
= 9110 208
= 9109 1
+ 51 142
* 11156 327
* 11102 636
= 11158 1
+ 327 2516
spec 5376 2516 5377
+ 10507 2516
* 51 636
+ 11163 2578
+ 1 2578
= 11164 11165
spec 56 327 1619
refl 11162
law 11168
subst 11166 10507 327 11167 11169
* 11102 1
+ 55 1238
= 11171 11172
+ 51 5
* 11174 1
+ 55 59
= 11175 11176
all 11177
spec 80 51 1619
spec 11178 142 11179
spec 11173 327 11180
subst 11159 11162 11160 11170 11181
subst 11159 11160 10967 11161 11182
= 9109 4909
= 687 1
+ 142 51
spec 5014 51 5015
= 1 11115
= 11115 1
+ 142 0
s 11190
+ 327 0
s 11192
= 11193 208
add0 142
law 11195
refl 11191
law 11197
subst 11194 11190 142 11196 11198
addS 142 0
law 11200
subst 11189 11191 685 11199 11201
refl 11186
law 11203
subst 11188 11186 685 11202 11204
subst 11185 11186 11156 11187 11205
refl 9082
law 11207
subst 11184 685 11156 11206 11208
subst 11155 11157 10967 11183 11209
refl 9083
law 11211
subst 11154 9082 10967 11210 11212
subst 11098 11136 11099 11153 11213
subst 11098 11099 10968 11135 11214
refl 11095
law 11216
subst 11097 9083 10968 11215 11217
= 10827 9115
refl 10823
law 11220
subst 11219 8 13 5738 11221
subst 10966 11095 10969 11218 11222
subst 10966 10969 10861 11094 11223
refl 10824
law 11225
subst 10965 10823 10861 11224 11226
subst 10856 10862 10854 10964 11227
subst 10855 10824 10854 11228 11226
+ 10851 10975
+ 4883 142
+ 10864 11231
+ 17 11232
+ 11233 10978
= 11234 1
+ 1962 10850
+ 10847 11236
+ 1 11237
+ 5 11238
+ 984 11232
+ 10863 11240
+ 5 11241
+ 17 11242
= 11243 1
+ 5 11237
+ 1 11245
+ 17 11241
+ 5 11247
= 11248 8
= 11247 1
+ 5 11236
+ 10847 11251
+ 17 11240
+ 10863 11253
= 11254 10882
+ 17 10889
+ 984 25
= 11256 11257
+ 5 128
= 10917 11259
all 11260
spec 34 5 1619
spec 11261 1962 11262
spec 11258 10850 11263
refl 11252
law 11265
subst 11255 11251 10852 11264 11266
+ 17 10882
+ 10863 25
= 11268 11269
spec 11261 10847 11262
spec 11270 11236 11271
subst 11250 11252 10853 11267 11272
refl 11246
law 11274
subst 11249 11245 10853 11273 11275
spec 11261 1 11262
spec 32 11237 11277
subst 11244 11246 10854 11276 11278
+ 10850 10975
+ 5 11280
+ 11232 10978
+ 17 11282
= 11283 25
= 11282 1
+ 1962 10849
+ 10847 11286
+ 1 11287
+ 10848 11288
+ 984 11231
+ 10863 11290
+ 5 11291
+ 10864 11292
= 11293 1
+ 10848 11287
+ 1 11295
+ 10864 11291
+ 5 11297
= 11298 8
= 11297 1
+ 10848 11286
+ 10847 11301
+ 10864 11290
+ 10863 11303
= 11304 10882
+ 10864 10889
+ 10864 1
+ 984 11307
= 11306 11308
+ 10902 1
+ 5 11310
= 10905 11311
all 11312
spec 34 10848 1619
spec 11313 1962 11314
spec 11309 10849 11315
refl 11302
law 11317
subst 11305 11301 11236 11316 11318
+ 10864 10882
+ 10863 11307
= 11320 11321
spec 11313 10847 11314
spec 11322 11286 11323
subst 11300 11302 11237 11319 11324
refl 11296
law 11326
subst 11299 11295 11237 11325 11327
+ 10864 8
+ 5 11307
= 11329 11330
spec 11313 1 11314
spec 11331 11287 11332
subst 11294 11296 11238 11328 11333
+ 10849 10975
+ 10848 11335
+ 11231 10978
+ 10864 11337
= 11338 11307
= 11337 1
+ 1962 127
+ 10847 11341
+ 1 11342
+ 328 11343
+ 984 142
+ 10863 11345
+ 5 11346
+ 4883 11347
= 11348 1
+ 328 11342
+ 1 11350
+ 4883 11346
+ 5 11352
= 11353 8
= 11352 1
+ 328 11341
+ 10847 11356
+ 4883 11345
+ 10863 11358
= 11359 10882
+ 4883 10889
+ 984 10898
= 11361 11362
+ 4951 8
+ 4951 1
+ 5 11365
= 11364 11366
all 11367
spec 34 328 1619
spec 11368 1962 11369
spec 11363 127 11370
refl 11357
law 11372
subst 11360 11356 11286 11371 11373
+ 4883 10882
+ 10863 10898
= 11375 11376
spec 11368 10847 11369
spec 11377 11341 11378
subst 11355 11357 11287 11374 11379
refl 11351
law 11381
subst 11354 11350 11287 11380 11382
+ 4883 8
+ 5 10898
= 11384 11385
spec 11368 1 11369
spec 11386 11342 11387
subst 11349 11351 11288 11383 11388
+ 127 10975
+ 328 11390
+ 142 10978
+ 4883 11392
= 11393 10898
= 11392 1
+ 127 10974
+ 1 11396
+ 142 10977
+ 5 11398
= 11399 8
= 11398 1
+ 127 1962
+ 10847 11402
+ 142 984
+ 10863 11404
= 11405 10882
spec 4891 1962 4892
refl 11403
law 11408
subst 11406 11402 11341 11407 11409
+ 142 10882
+ 10863 143
= 11411 11412
+ 327 8
+ 5 4066
= 11414 11415
all 11416
spec 34 127 1619
spec 11417 10847 11418
spec 11413 1962 11419
subst 11401 11403 11342 11410 11420
refl 11397
law 11422
subst 11400 11396 11342 11421 11423
+ 142 8
+ 5 143
= 11425 11426
spec 11417 1 11418
spec 11427 10974 11428
subst 11395 11397 11343 11424 11429
refl 11391
law 11431
subst 11394 11390 11343 11430 11432
+ 11231 1
+ 4883 143
= 11434 11435
+ 4951 5
+ 11437 1
= 11438 11364
all 11439
spec 23 328 1619
spec 11440 127 11441
spec 11436 10975 11442
subst 11340 11391 11344 11433 11443
subst 11340 11344 11288 11389 11444
refl 11336
law 11446
subst 11339 11335 11288 11445 11447
+ 11232 1
+ 10864 11434
= 11449 11450
spec 10907 10849 10908
spec 11451 10975 11452
subst 11285 11336 11289 11448 11453
subst 11285 11289 11238 11334 11454
refl 11281
law 11456
subst 11284 11280 11238 11455 11457
+ 11233 1
+ 17 11449
= 11459 11460
spec 10919 10850 10920
spec 11461 10975 11462
subst 11235 11281 11239 11458 11463
subst 11235 11239 10854 11279 11464
+ 10851 9657
+ 11233 10839
= 11467 11459
= 10839 1
* 10968 1
* 10971 5
= 11471 1
* 10967 1
+ 55 11473
* 10970 5
+ 293 11475
= 11476 1
+ 1 11473
+ 5 11475
= 11479 8
= 11475 1
+ 2804 1238
* 2578 5
+ 11483 2592
= 11484 1
+ 10847 1238
+ 10863 2592
= 11487 10882
= 1758 4909
spec 66 327 1619
spec 11489 1 11490
refl 11486
law 11492
subst 11488 1238 1962 11491 11493
= 11484 6037
= 11483 1
* 142 1962
* 327 984
= 11498 1
* 1908 327
* 328 1
* 5 1238
= 11501 11502
spec 85 142 2874
spec 11503 327 11504
* 1271 327
* 1236 636
= 11507 4909
spec 2753 1 2754
refl 11506
law 11510
subst 11508 1271 1908 11509 11511
= 1 11507
spec 2973 1 2974
spec 2789 327 11514
subst 11513 11506 11497 11515 11511
subst 11499 11506 11500 11512 11516
subst 11499 11500 10847 11505 11517
* 327 2592
= 11519 1238
refl 2805
law 11521
subst 11520 1238 1962 11491 11522
* 2578 1
* 327 1758
= 11524 11525
spec 2973 327 2974
spec 11526 1 11527
subst 11496 2805 11497 11523 11528
subst 11496 11497 10847 11518 11529
refl 11482
law 11531
subst 11495 2804 10847 11530 11532
subst 11485 11486 10974 11494 11533
* 10970 1
+ 11524 1758
= 11535 11536
* 11127 1
* 10901 1
+ 11539 59
= 11538 11540
all 11541
spec 80 2516 1619
spec 11542 327 11543
spec 11537 1 11544
subst 11481 11482 10974 11534 11545
refl 11478
law 11547
subst 11480 11473 10974 11546 11548
+ 1 11475
= 11476 11550
spec 56 1 1619
refl 11474
law 11553
subst 11551 55 1 11552 11554
subst 11477 11478 10975 11549 11555
* 10971 1
+ 55 11535
= 11557 11558
spec 11178 10967 11179
spec 11559 1 11560
subst 11472 11474 10975 11556 11561
= 10839 64
subst 11563 9083 10968 11215 10842
subst 11469 11470 10975 11562 11564
refl 11466
law 11566
subst 11468 9657 10975 11565 11567
+ 1 10839
= 10845 11569
= 10836 1
= 10836 4200
= 10835 1
= 10835 70
refl 10830
law 11575
subst 11574 9083 10968 11215 11576
subst 11573 11001 10858 11046 11577
refl 10831
law 11579
subst 11572 10830 10858 11578 11580
subst 11571 10885 10851 10923 11581
+ 10831 9657
refl 11583
law 11584
subst 11570 10831 10851 11582 11585
subst 10846 11466 11230 11568 11586
subst 10846 11230 10854 11465 11587
subst 10846 10854 10824 11229 11588
subst 10838 9657 17 10844 11589
subst 10829 10831 636 10834 11590
mp 10825 10826 11591
intro 11592
mp 10822 1619 11593
intro 11594
gen 11595
mp 10816 1619 11596
intro 11597
dne 11598
mp 10813 1619 11599
intro 11600
gen 11601
mp 589 10808 11602
intro 11603
dne 11604
mp 603 10802 11605
intro 11606
intro 11607
intro 11608
gen 11609
gen 11610
gen 11611
gen 11612
gen 11613
mp 613 10795 11614
intro 11615
* 790 1366
+ 127 11617
= 11618 1
* 1 2474
* 127 127
* 17 11621
* 1 11622
+ 17 1511
+ 5 11624
+ 11623 11625
+ 2857 11626
+ 11620 11627
+ 64 11628
* 5 1366
+ 11630 127
* 11631 685
+ 11632 17
= 1 11633
= 11633 1
+ 11623 11624
+ 2857 11636
+ 11620 11637
+ 64 11638
+ 11639 5
* 5 1506
* 142 142
* 127 11642
* 5 11643
+ 127 2216
+ 11644 11645
+ 2757 11646
+ 11641 11647
+ 2244 11648
+ 11649 17
= 11650 1
+ 11638 5
+ 64 11652
+ 11648 17
+ 2244 11654
+ 2244 1
= 11655 11656
= 11654 1
+ 11637 5
+ 11620 11659
+ 11647 17
+ 11641 11661
+ 11641 1
= 11662 11663
= 11661 1
+ 11636 5
+ 2857 11666
+ 11646 17
+ 2757 11668
+ 2757 1
= 11669 11670
= 11668 1
+ 11624 5
+ 11623 11673
+ 11645 17
+ 11644 11675
+ 11644 1
= 11676 11677
= 11675 1
+ 5 1511
+ 17 11680
+ 127 25
+ 17 128
= 11682 11683
all 11427
spec 34 17 1619
spec 11685 5 11686
spec 11684 1511 11687
+ 1511 5
+ 17 11689
+ 2216 17
+ 127 11691
= 11692 128
+ 2216 1
+ 1 2216
= 11694 11695
spec 15 1511 1619
spec 11696 5 11697
refl 11690
law 11699
subst 11693 11689 11680 11698 11700
+ 11645 1
+ 127 11694
= 11702 11703
= 5773 11425
all 11705
spec 23 17 1619
spec 11706 1511 11707
spec 11704 5 11708
subst 11679 11690 11681 11701 11709
subst 11679 11681 11625 11688 11710
refl 11674
law 11712
subst 11678 11673 11625 11711 11713
+ 11646 1
+ 11644 11702
= 11715 11716
* 327 327
* 142 11718
* 17 11719
+ 11720 5
+ 11721 1
+ 11720 8
= 11722 11723
all 11724
spec 23 11623 1619
spec 11725 11624 11726
spec 11717 5 11727
subst 11672 11674 11626 11714 11728
refl 11667
law 11730
subst 11671 11666 11626 11729 11731
+ 11647 1
+ 2757 11715
= 11733 11734
* 17 2516
+ 11736 5
+ 11737 1
+ 11736 8
= 11738 11739
all 11740
spec 23 2857 1619
spec 11741 11636 11742
spec 11735 5 11743
subst 11665 11667 11627 11732 11744
refl 11660
law 11746
subst 11664 11659 11627 11745 11747
+ 11648 1
+ 11641 11733
= 11749 11750
* 17 921
+ 11752 5
+ 11753 1
+ 11752 8
= 11754 11755
all 11756
spec 23 11620 1619
spec 11757 11637 11758
spec 11751 5 11759
subst 11658 11660 11628 11748 11760
refl 11653
law 11762
subst 11657 11652 11628 11761 11763
+ 11649 1
+ 2244 11749
= 11765 11766
+ 11689 1
+ 1511 8
= 11768 11769
all 11770
spec 23 64 1619
spec 11771 11638 11772
spec 11767 5 11773
subst 11651 11653 11629 11764 11774
= 11633 42
= 11632 1
+ 2857 17
+ 64 11778
+ 51 127
* 11779 11780
+ 2757 127
+ 2244 11782
* 11783 11156
= 11784 1
+ 64 11620
+ 11786 11637
+ 2244 11641
+ 11788 1
+ 2244 11663
= 11789 11790
spec 11771 11620 11772
spec 11791 11637 11792
* 64 11780
* 11778 11780
+ 11794 11795
* 2244 11156
* 11782 11156
+ 11797 11798
= 11799 1
+ 11786 11795
+ 11788 11798
= 11802 11789
= 11798 1
+ 2857 11623
+ 11805 11624
+ 2757 11644
+ 11807 1
+ 2757 11677
= 11808 11809
spec 11741 11623 11742
spec 11810 11624 11811
* 2857 11780
* 17 11780
+ 11813 11814
* 2757 11156
* 127 11156
+ 11816 11817
= 11818 1
+ 11805 11814
+ 11807 11817
= 11821 11808
= 11817 1
+ 2279 1511
* 127 51
+ 11825 2216
= 11826 11695
refl 11824
law 11828
subst 11827 2279 17 2280 11829
* 127 364
+ 11825 386
= 11831 11832
* 142 8
+ 1269 1271
= 11834 11835
all 11836
spec 74 17 1619
spec 11837 51 11838
spec 11833 127 11839
subst 11823 11824 11624 11830 11840
refl 11820
law 11842
subst 11822 11814 11624 11841 11843
+ 1 11817
= 11818 11845
= 11816 1
* 2857 51
* 2857 127
+ 11848 11849
* 2757 51
* 2757 142
+ 11851 11852
= 11853 1
+ 2857 11849
+ 2757 11852
= 11856 11670
= 11852 1
* 1511 127
* 1 11859
* 2216 142
* 5 11861
= 11862 59
spec 2926 127 2927
refl 11860
law 11865
subst 11863 11859 11622 11864 11866
* 2757 1
* 5 2924
= 11868 11869
spec 85 1511 2874
spec 11870 127 11871
subst 11858 11860 11623 11867 11872
refl 11855
law 11874
subst 11857 11849 11623 11873 11875
+ 1 11852
= 11853 11877
spec 53 2857 1619
refl 11850
law 11880
subst 11878 11848 2857 11879 11881
subst 11854 11855 11805 11876 11882
* 2757 364
+ 11851 11868
= 11884 11885
* 11736 8
* 11736 5
* 11736 1
+ 11888 11889
= 11887 11890
all 11891
spec 74 2857 1619
spec 11892 51 11893
spec 11886 127 11894
subst 11847 11850 11805 11883 11895
refl 11815
law 11897
subst 11846 11813 11805 11896 11898
subst 11819 11820 11806 11844 11899
* 11782 1
+ 11868 386
= 11901 11902
* 11737 1
+ 11889 59
= 11904 11905
all 11906
spec 80 2857 1619
spec 11907 17 11908
spec 11903 11780 11909
subst 11804 11815 11806 11900 11910
subst 11804 11806 11637 11812 11911
refl 11801
law 11913
subst 11803 11795 11637 11912 11914
+ 1 11798
= 11799 11916
= 11797 1
* 64 51
* 64 127
+ 11919 11920
* 2244 51
* 2244 142
+ 11922 11923
= 11924 1
+ 64 11920
+ 2244 11923
= 11927 11656
* 2244 1
* 5 70
= 11929 11930
spec 85 5 2874
spec 11931 127 11932
refl 11926
law 11934
subst 11928 11920 11620 11933 11935
+ 1 11923
= 11924 11937
spec 53 64 1619
refl 11921
law 11940
subst 11938 11919 64 11939 11941
subst 11925 11926 11786 11936 11942
* 2244 364
+ 11922 11929
= 11944 11945
* 1511 8
* 1511 5
+ 11948 2896
= 11947 11949
all 11950
spec 74 64 1619
spec 11951 51 11952
spec 11946 127 11953
subst 11918 11921 11786 11943 11954
refl 11796
law 11956
subst 11917 11794 11786 11955 11957
subst 11800 11801 11787 11915 11958
* 11783 1
+ 11929 11901
= 11960 11961
* 11689 1
+ 2896 59
= 11963 11964
all 11965
spec 80 64 1619
spec 11966 11778 11967
spec 11962 11780 11968
subst 11785 11796 11787 11959 11969
subst 11785 11787 11639 11793 11970
* 11779 427
* 11783 685
= 11973 11960
= 685 1
+ 127 51
spec 4891 51 4892
= 1 11186
= 11186 1
s 3546
= 11191 208
refl 11980
law 11982
subst 11981 3546 127 3548 11983
addS 127 0
law 11985
subst 11979 11980 427 11984 11986
refl 11976
law 11988
subst 11978 11976 427 11987 11989
subst 11975 11976 11780 11977 11990
refl 11972
law 11992
subst 11974 427 11780 11991 11993
* 1 685
= 11632 11995
= 11631 1
+ 64 2857
+ 11998 17
+ 2244 2757
+ 12000 1
+ 2244 11670
= 12001 12002
spec 11771 2857 11772
spec 12003 17 12004
= 11631 5304
= 11630 1
* 1 11680
* 5 25
+ 2244 59
= 12009 12010
spec 73 5 11064
spec 12011 1511 12012
= 11630 59
= 1366 1
= 1366 42
refl 569
law 12017
subst 12016 477 1511 2866 12018
subst 12015 11689 11680 11698 12019
refl 572
law 12021
subst 12014 569 11680 12020 12022
subst 12007 12008 11998 12013 12023
refl 573
law 12025
subst 12006 572 11998 12024 12026
subst 11997 11999 11779 12005 12027
refl 574
law 12029
subst 11996 573 11779 12028 12030
subst 11777 11972 11781 11994 12031
subst 11777 11781 11639 11971 12032
refl 575
law 12034
subst 11776 574 11639 12033 12035
subst 11635 11640 11629 11775 12036
subst 11634 575 11629 12037 12035
+ 11623 11680
+ 2857 12039
+ 11620 12040
+ 64 12041
+ 17 12042
+ 17 2216
+ 11644 12044
+ 2757 12045
+ 11641 12046
+ 2244 12047
+ 127 12048
= 12049 1
+ 17 12041
+ 64 12051
+ 127 12047
+ 2244 12053
= 12054 11656
= 12053 1
+ 17 12040
+ 11620 12057
+ 127 12046
+ 11641 12059
= 12060 11663
= 12059 1
+ 17 12039
+ 2857 12063
+ 127 12045
+ 2757 12065
= 12066 11670
= 12065 1
+ 11623 11681
+ 127 12044
+ 11644 12070
= 12071 11677
refl 12069
law 12073
subst 12072 11681 11625 11688 12074
+ 127 11677
+ 11644 128
= 12076 12077
spec 11685 11623 11686
spec 12078 11680 12079
subst 12068 12069 11626 12075 12080
refl 12064
law 12082
subst 12067 12063 11626 12081 12083
+ 127 11670
+ 2757 128
= 12085 12086
spec 11685 2857 11686
spec 12087 12039 12088
subst 12062 12064 11627 12084 12089
refl 12058
law 12091
subst 12061 12057 11627 12090 12092
+ 127 11663
+ 11641 128
= 12094 12095
spec 11685 11620 11686
spec 12096 12040 12097
subst 12056 12058 11628 12093 12098
refl 12052
law 12100
subst 12055 12051 11628 12099 12101
+ 127 11656
+ 2244 128
= 12103 12104
spec 11685 64 11686
spec 12105 12041 12106
subst 12050 12052 11629 12102 12107
= 11618 128
= 11617 1
+ 1 1104
+ 51 12111
* 12112 11680
+ 5 1977
+ 51 12114
* 12115 12044
= 12116 1
+ 11620 11805
+ 64 12118
+ 11680 12119
+ 11641 11807
+ 2244 12121
+ 12044 12122
= 12123 1
+ 11623 1511
+ 2857 12125
+ 11620 12126
+ 64 12127
+ 5 12128
+ 11644 2216
+ 2757 12130
+ 11641 12131
+ 2244 12132
+ 17 12133
= 12134 1
+ 5 12127
+ 64 12136
+ 17 12132
+ 2244 12138
= 12139 11656
= 12138 1
+ 5 12126
+ 11620 12142
+ 17 12131
+ 11641 12144
= 12145 11663
= 12144 1
+ 5 12125
+ 2857 12148
+ 17 12130
+ 2757 12150
= 12151 11670
+ 17 11677
+ 11644 25
= 12153 12154
spec 11261 11623 11262
spec 12155 1511 12156
refl 12149
law 12158
subst 12152 12148 12039 12157 12159
+ 17 11670
+ 2757 25
= 12161 12162
spec 11261 2857 11262
spec 12163 12125 12164
subst 12147 12149 12040 12160 12165
refl 12143
law 12167
subst 12146 12142 12040 12166 12168
+ 17 11663
+ 11641 25
= 12170 12171
spec 11261 11620 11262
spec 12172 12126 12173
subst 12141 12143 12041 12169 12174
refl 12137
law 12176
subst 12140 12136 12041 12175 12177
+ 17 11656
+ 2244 25
= 12179 12180
spec 11261 64 11262
spec 12181 12127 12182
subst 12135 12137 12042 12178 12183
+ 1511 12119
+ 5 12185
+ 2216 12122
+ 17 12187
= 12188 25
= 12187 1
+ 1511 12118
+ 64 12191
+ 2216 12121
+ 2244 12193
= 12194 11656
= 12193 1
+ 1511 11805
+ 11620 12197
+ 2216 11807
+ 11641 12199
= 12200 11663
= 12199 1
+ 1511 11623
+ 2857 12203
+ 2216 11644
+ 2757 12205
= 12206 11670
spec 11696 11623 11697
refl 12204
law 12209
subst 12207 12203 12125 12208 12210
+ 2216 11670
+ 2757 11694
= 12212 12213
+ 2516 8
+ 2516 1
+ 5 12216
= 12215 12217
all 12218
spec 34 1511 1619
spec 12219 2857 12220
spec 12214 11623 12221
subst 12202 12204 12126 12211 12222
refl 12198
law 12224
subst 12201 12197 12126 12223 12225
+ 2216 11663
+ 11641 11694
= 12227 12228
spec 12219 11620 12220
spec 12229 11805 12230
subst 12196 12198 12127 12226 12231
refl 12192
law 12233
subst 12195 12191 12127 12232 12234
+ 2216 11656
+ 2244 11694
= 12236 12237
spec 12219 64 12220
spec 12238 12118 12239
subst 12190 12192 12128 12235 12240
refl 12186
law 12242
subst 12189 12185 12128 12241 12243
+ 12044 1
+ 17 11694
= 12245 12246
spec 10919 1511 10920
spec 12247 12119 12248
subst 12124 12186 12129 12244 12249
subst 12124 12129 12042 12184 12250
* 51 11680
* 12111 11680
+ 12252 12253
* 51 12044
* 12114 12044
+ 12255 12256
= 12257 1
+ 11680 12253
+ 12044 12256
= 12260 12245
= 12256 1
+ 11620 11623
+ 11998 12263
+ 11641 11644
+ 12000 12265
= 12266 1
+ 2857 12263
+ 64 12268
+ 2757 12265
+ 2244 12270
= 12271 11656
+ 2757 11663
+ 11641 11670
= 12273 12274
+ 11736 1
+ 5 12276
= 11739 12277
all 12278
spec 34 2857 1619
spec 12279 11620 12280
spec 12275 11623 12281
refl 12269
law 12283
subst 12272 12268 12118 12282 12284
spec 12003 12263 12004
subst 12267 12269 12119 12285 12286
* 1104 11680
+ 12008 12288
* 5 12044
* 1977 12044
+ 12290 12291
= 12292 1
+ 11998 12288
+ 12000 12291
= 12295 12001
= 12291 1
* 1104 5
* 1104 1511
+ 12298 12299
* 1977 17
* 1977 2216
+ 12301 12302
= 12303 1
+ 11620 12299
+ 11641 12302
= 12306 11663
= 12302 1
* 127 1511
* 1 12309
* 142 2216
* 5 12311
= 12312 59
= 12311 1
* 477 127
* 1365 142
= 12316 1908
refl 12315
law 12318
subst 12317 477 1511 2866 12319
= 1 12316
* 142 386
= 2844 12322
spec 2790 17 2791
spec 12323 127 12324
subst 12321 12315 12309 12325 12319
subst 12314 12315 11859 12320 12326
subst 12314 11859 11622 11864 12327
refl 12310
law 12329
subst 12313 12309 11622 12328 12330
spec 2873 1511 2875
subst 12308 12310 11623 12331 12332
refl 12305
law 12334
subst 12307 12299 11623 12333 12335
+ 1 12302
= 12303 12337
= 12301 1
* 1 163
* 5 161
= 12341 59
refl 12340
law 12343
subst 12342 163 2474 2780 12344
spec 2873 5 2875
subst 12339 12340 11620 12345 12346
refl 12300
law 12348
subst 12338 12298 11620 12347 12349
subst 12304 12305 12263 12336 12350
* 1977 25
+ 12301 2871
= 12352 12353
* 1501 8
* 1501 5
* 1501 1
+ 12356 12357
= 12355 12358
all 12359
spec 74 1104 1619
spec 12360 5 12361
spec 12354 1511 12362
subst 12297 12300 12263 12351 12363
refl 12294
law 12365
subst 12296 12288 12263 12364 12366
+ 1 12291
= 12292 12368
refl 12289
law 12370
subst 12369 12008 11998 12013 12371
subst 12293 12294 12264 12367 12372
* 12114 1
+ 59 2871
= 12374 12375
spec 79 1104 11090
spec 12376 11680 12377
subst 12262 12289 12264 12373 12378
subst 12262 12264 12119 12287 12379
refl 12259
law 12381
subst 12261 12253 12119 12380 12382
+ 1 12256
= 12257 12384
= 12255 1
* 51 1511
+ 293 12387
* 51 2216
+ 6563 12389
= 12390 1
+ 5 12387
+ 17 12389
= 12393 25
spec 56 1511 1619
refl 12392
law 12396
subst 12394 12387 1511 12395 12397
+ 1 12389
= 12390 12399
spec 56 5 1619
refl 12388
law 12402
subst 12400 293 5 12401 12403
subst 12391 12392 11680 12398 12404
* 51 25
+ 6563 55
= 12406 12407
* 51 8
+ 293 55
= 12409 12410
all 12411
spec 74 51 1619
spec 12412 5 12413
spec 12408 1511 12414
subst 12386 12388 11680 12405 12415
refl 12254
law 12417
subst 12385 12252 11680 12416 12418
subst 12258 12259 12120 12383 12419
* 12115 1
+ 55 12374
= 12421 12422
spec 11178 12111 11179
spec 12423 11680 12424
subst 12117 12254 12120 12420 12425
subst 12117 12120 12042 12251 12426
* 12112 569
* 12115 1366
= 12429 12421
refl 12428
law 12431
subst 12430 569 11680 12020 12432
* 1 1366
= 11617 12434
= 790 1
+ 12111 51
+ 12114 51
= 12438 1
+ 51 1104
+ 1 12440
+ 5 364
+ 51 8
= 12442 12443
spec 34 1 1619
spec 33 51 12445
spec 12444 1104 12446
+ 1104 51
+ 1 12448
+ 1977 51
+ 5 12450
= 12451 8
+ 1977 1
+ 1 1977
= 12453 12454
spec 15 1104 1619
spec 12455 51 12456
refl 12449
law 12458
subst 12452 12448 12440 12457 12459
+ 12114 1
+ 5 12453
= 12461 12462
spec 22 1104 10961
spec 12463 51 12464
subst 12439 12449 12441 12460 12465
subst 12439 12441 12112 12447 12466
s 12111
= 1 12438
+ 12111 0
s 12470
+ 12114 0
s 12472
= 12473 208
add0 12111
law 12475
refl 12471
law 12477
subst 12474 12470 12111 12476 12478
addS 12111 0
law 12480
subst 12439 12471 12468 12479 12481
refl 12437
law 12483
subst 12469 12437 12468 12482 12484
= 790 208
= 692 1
* 11780 1
* 11156 5
= 12489 1
+ 55 386
+ 293 1269
= 12492 1
+ 1 386
+ 5 1269
= 12495 8
refl 12494
law 12497
subst 12496 386 1104 2880 12498
+ 1 1269
= 12492 12500
refl 12491
law 12502
subst 12501 55 1 11552 12503
subst 12493 12494 12111 12499 12504
* 11156 1
+ 55 1271
= 12506 12507
spec 11178 127 11179
spec 12508 1 12509
subst 12490 12491 12111 12505 12510
= 692 64
refl 432
law 12513
subst 12512 427 11780 11991 12514
subst 12487 12488 12111 12511 12515
refl 568
law 12517
subst 12486 432 12111 12516 12518
subst 12436 12468 12437 12485 12519
subst 12436 12437 12112 12467 12520
refl 570
law 12522
subst 12435 568 12112 12521 12523
subst 12110 12428 12113 12433 12524
subst 12110 12113 12042 12427 12525
refl 571
law 12527
subst 12109 570 12042 12526 12528
subst 11619 12043 11629 12108 12529
subst 11619 11629 575 12038 12530
gen 12531
gen 12532
gen 12533
gen 12534
mp 580 11616 12535
intro 12536
imp 547 10390
all 12538
imp 12539 89
all 12540
imp 12541 89
imp 219 12542
all 12543
spec 12543 1 1619
spec 107 1 1619
mp 107 12545 12546
intro 12547
imp 431 10390
all 12549
imp 12550 89
all 12551
imp 12552 89
imp 507 12553
imp 12543 12554
all 12555
= 7 0
imp 12557 89
all 12558
imp 12559 89
imp 12560 558
all 12561
imp 12562 89
all 12563
imp 12564 89
imp 112 12565
ind 12543
s 4089
* 12568 1
* 313 0
s 12570
= 12569 12571
imp 12572 89
all 12573
imp 12574 89
imp 12560 12575
all 12576
spec 12563 0 1619
spec 196 1 1619
imp 112 201
imp 311 12580
spec 3141 0 3142
spec 12581 1 12582
mp 12560 12583 1619
mp 112 12584 4308
mp 195 12579 12585
intro 12586
dne 12587
intro 12588
gen 12589
mp 12577 12578 12590
intro 12591
intro 12592
mp 12566 12567 12593
spec 9616 5 9617
mp 117 12595 9619
mp 507 12596 1619
mp 219 1619 12597
* 9110 17
s 12599
= 10400 12600
imp 12601 89
all 12602
imp 12603 89
imp 3122 12604
all 12605
imp 12606 89
all 12607
imp 12608 89
* 512 5
= 12610 10594
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
* 638 5
= 12617 10605
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
all 12622
imp 12623 89
imp 1333 12624
imp 10541 12625
imp 9108 12626
imp 3199 12627
imp 4079 1994
imp 377 12629
all 12630
* 809 5
s 10630
= 12632 12633
imp 12634 89
all 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 507 12640
imp 3109 12641
imp 12631 12642
imp 3228 12643
all 12644
imp 492 2025
imp 377 12646
all 12647
* 842 5
* 8373 1
s 12650
= 12649 12651
imp 12652 89
all 12653
imp 12654 89
imp 12655 89
all 12656
imp 12657 89
imp 507 12658
imp 503 12659
imp 12648 12660
imp 3266 12661
all 12662
all 12663
spec 528 127 1619
spec 12664 17 12665
spec 12645 17 12666
spec 12628 5 12667
mp 488 12668 1619
mp 499 12669 1619
spec 107 17 1619
mp 3007 12670 12671
mp 864 12672 1619
* 10735 17
s 12674
= 10763 12675
imp 12676 89
all 12677
imp 12678 89
imp 6292 12679
all 12680
imp 12681 89
all 12682
imp 12683 89
= 7 913
imp 12685 89
all 12686
imp 12687 89
* 9367 1
* 9398 17
s 12690
= 12689 12691
imp 12692 89
all 12693
imp 12694 89
imp 12688 12695
all 12696
imp 12697 89
all 12698
imp 12699 89
* 142 12675
+ 12701 17
* 10735 12702
s 12703
= 10763 12704
imp 12705 89
all 12706
imp 12707 89
imp 6292 12708
all 12709
* 17 10594
+ 12711 1
spec 12698 12712 1619
* 842 1
= 12714 5
imp 12715 89
all 12716
imp 12717 89
s 10839
* 10449 12719
* 127 12719
+ 12721 5
* 9110 12722
s 12723
= 1 12704
* 10735 1
s 12726
* 142 12727
+ 12728 1
* 10735 12729
s 12730
* 10737 12727
= 12731 12732
* 9398 1
s 12734
* 5 12735
+ 12736 1
* 9398 12737
s 12738
* 9398 5
s 12740
* 12741 12735
= 12739 12742
all 12743
spec 539 9110 1619
spec 12744 127 12745
spec 12733 5 12746
refl 12724
law 12748
subst 12725 12724 12720 12747 12749
imp 1670 89
* 10737 12675
= 10763 12752
imp 12753 89
all 12754
imp 12755 89
* 9398 327
s 12757
= 12714 12758
imp 12759 89
all 12760
imp 12761 89
* 12758 5
= 12714 12763
imp 12764 89
all 12765
imp 12766 89
imp 12762 12767
= 10687 17
imp 12769 89
all 12770
imp 12771 89
= 10687 69
imp 12773 89
all 12774
imp 12775 89
imp 12772 12776
all 12777
* 208 636
s 12779
spec 397 12780 1619
spec 12778 10449 12781
spec 12768 12719 12782
= 12689 12758
imp 12784 89
all 12785
imp 12786 89
imp 3602 12787
spec 12788 1 1619
spec 224 142 10344
spec 399 142 3123
mp 6292 12791 1619
mp 8532 12790 12792
mp 12751 12793 1619
mp 1374 12789 12794
mp 10767 12783 12795
mp 12756 1619 12796
intro 12797
* 9398 127
s 12799
* 12758 12800
= 12689 12801
imp 12802 89
all 12803
imp 12804 89
subst 273 1 142 1619 4378
* 913 814
s 12807
* 12808 1
= 12809 5
imp 12810 89
all 12811
imp 12812 89
* 12719 10449
= 1 12752
* 10737 1
* 1 10737
= 12816 12817
spec 66 10449 1619
spec 12818 12719 12819
refl 12720
law 12821
subst 12815 12720 12814 12820 12822
* 8343 1
= 12824 12675
imp 12825 89
all 12826
imp 12827 89
= 12809 12800
imp 12829 89
all 12830
imp 12831 89
* 12800 5
= 12809 12833
imp 12834 89
all 12835
imp 12836 89
imp 12832 12837
* 1858 847
s 12839
* 12840 1
= 12841 17
imp 12842 89
all 12843
imp 12844 89
= 12841 69
imp 12846 89
all 12847
imp 12848 89
imp 12845 12849
all 12850
spec 397 8314 1619
spec 12851 12719 12852
spec 12838 10449 12853
* 8314 17
= 12855 12719
spec 12826 17 1619
mp 12856 12857 1619
intro 12858
mp 12828 12854 12859
subst 12813 12814 12720 12823 12860
subst 12805 142 1 12806 12861
mp 12756 1619 12862
intro 12863
mp 12751 12798 12864
intro 12865
dne 12866
subst 12718 12720 12724 12750 12867
intro 12868
gen 12869
mp 12710 12713 12870
intro 12871
mp 12700 1619 12872
intro 12873
gen 12874
mp 12613 1619 12875
intro 12876
dne 12877
mp 12684 1619 12878
intro 12879
gen 12880
mp 12616 12673 12881
intro 12882
dne 12883
mp 12609 1619 12884
intro 12885
gen 12886
mp 12541 12598 12887
intro 12888
dne 12889
intro 12890
intro 12891
gen 12892
mp 12556 12594 12893
mp 12544 12548 12894
intro 12895
intro 12896
gen 12897
gen 12898
mp 567 12537 12899
intro 12900
s 163
* 17 12902
+ 12903 5
* 127 12904
s 12905
= 12906 1
* 17 17
* 5 12908
* 1 12909
+ 2160 2244
+ 12910 12911
+ 51 12912
s 477
* 12914 12902
= 1 12915
= 12915 1
+ 51 2244
+ 51 2160
* 12918 12919
+ 51 1511
+ 51 2474
* 12921 12922
= 12923 1
+ 12910 2244
+ 12919 12925
* 5 11622
+ 12927 1511
+ 12922 12928
= 12929 1
+ 2160 12925
+ 51 12931
+ 2474 12928
+ 51 12933
= 12934 364
+ 12927 1
+ 2474 12936
+ 2474 1
+ 12927 12938
= 12937 12939
+ 1506 8
+ 1506 1
+ 5 12942
= 12941 12943
all 12944
spec 34 2160 1619
spec 12945 12910 12946
spec 12940 2244 12947
refl 12932
law 12949
subst 12935 12931 12912 12948 12950
+ 12922 1
+ 51 12938
= 12952 12953
+ 11174 1
= 12955 12443
all 12956
spec 23 51 1619
spec 12957 2160 12958
spec 12954 12925 12959
subst 12930 12932 12913 12951 12960
* 51 12919
* 2244 12919
+ 12962 12963
* 51 12922
* 1511 12922
+ 12965 12966
= 12967 1
+ 12919 12963
+ 12922 12966
= 12970 12952
= 12966 1
+ 2244 12910
+ 1511 1
+ 1 1511
= 12974 12975
spec 15 2244 1619
spec 12976 12910 12977
* 2244 2160
+ 11922 12979
* 1511 51
* 1511 2474
+ 12981 12982
= 12983 1
+ 2244 12979
+ 1511 12982
= 12986 12974
= 12982 1
* 1 12908
* 5 12989
* 5 11621
* 17 12991
= 12992 1
* 64 12908
spec 11931 12908 11932
* 59 12908
* 69 11621
* 1 11621
= 12997 12998
refl 12996
law 13000
subst 12999 59 64 2163 13001
= 1 12997
spec 2772 1 2773
spec 84 12908 13004
subst 13003 12996 12990 13005 13001
subst 12993 12996 12994 13002 13006
subst 12993 12994 12910 12995 13007
* 17 2160
* 5 13009
* 127 2474
* 17 13011
= 13012 70
= 13011 1
* 2160 17
spec 2903 17 2904
* 70 17
* 163 127
= 13018 1104
refl 13017
law 13020
subst 13019 70 2160 2366 13021
= 1 13018
spec 2771 17 2914
subst 13023 13017 13009 13024 13021
subst 13014 13017 13015 13022 13025
subst 13014 13015 12989 13016 13026
refl 13010
law 13028
subst 13013 13009 12989 13027 13029
spec 5027 2160 5028
subst 12988 13010 12990 13030 13031
subst 12988 12990 12910 13008 13032
refl 12985
law 13034
subst 12987 12979 12910 13033 13035
+ 1 12982
= 12983 13037
spec 53 2244 1619
refl 12980
law 13040
subst 13038 11922 2244 13039 13041
subst 12984 12985 12973 13036 13042
* 1511 364
+ 12981 2896
= 13044 13045
* 2216 8
+ 2759 2924
= 13047 13048
all 13049
spec 74 2244 1619
spec 13050 51 13051
spec 13046 2160 13052
subst 12972 12980 12973 13043 13053
subst 12972 12973 12925 12978 13054
refl 12969
law 13056
subst 12971 12963 12925 13055 13057
+ 1 12966
= 12967 13059
= 12965 1
* 51 51
* 51 2160
+ 13062 13063
* 51 2474
+ 13062 13065
= 13066 1
+ 51 13063
+ 51 13065
= 13069 364
spec 56 2160 1619
refl 13068
law 13072
subst 13070 13063 2160 13071 13073
+ 1 13065
= 13066 13075
spec 56 51 1619
refl 13064
law 13078
subst 13076 13062 51 13077 13079
subst 13067 13068 12919 13074 13080
* 51 364
+ 13062 55
= 13082 13083
spec 12412 51 12413
spec 13084 2160 13085
subst 13061 13064 12919 13081 13086
refl 12964
law 13088
subst 13060 12962 12919 13087 13089
subst 12968 12969 12926 13058 13090
* 12921 1
+ 55 2896
= 13092 13093
spec 11178 2244 11179
spec 13094 12919 13095
subst 12924 12964 12926 13091 13096
subst 12924 12926 12913 12961 13097
* 12918 530
* 12921 12902
= 13100 13092
= 12902 1
+ 2160 51
+ 1 2474
= 12938 13104
spec 15 2160 1619
spec 13105 51 13106
s 2160
+ 2474 51
= 1 13109
= 13109 1
+ 2160 0
s 13112
+ 2474 0
s 13114
= 13115 208
add0 2160
law 13117
refl 13113
law 13119
subst 13116 13112 2160 13118 13120
addS 2160 0
law 13122
subst 13111 13113 13108 13121 13123
refl 13103
law 13125
subst 13110 13103 13108 13124 13126
= 12902 208
refl 530
law 13129
subst 13128 70 2160 2366 13130
subst 13102 13108 13103 13127 13131
subst 13102 13103 12919 13107 13132
refl 13099
law 13134
subst 13101 530 12919 13133 13135
* 1 12902
= 12915 13137
= 12914 1
+ 2244 51
spec 12976 51 12977
s 2244
+ 1511 51
= 1 13143
= 13143 1
+ 2244 0
s 13146
+ 1511 0
s 13148
= 13149 208
add0 2244
law 13151
refl 13147
law 13153
subst 13150 13146 2244 13152 13154
addS 2244 0
law 13156
subst 13145 13147 13142 13155 13157
refl 13140
law 13159
subst 13144 13140 13142 13158 13160
= 12914 208
refl 535
law 13163
subst 13162 69 2244 2247 13164
subst 13139 13142 13140 13161 13165
subst 13139 13140 12918 13141 13166
refl 536
law 13168
subst 13138 535 12918 13167 13169
subst 12917 13099 12920 13136 13170
subst 12917 12920 12913 13098 13171
subst 12916 536 12913 13172 13169
+ 12912 51
+ 2474 1511
+ 12927 13175
+ 13176 51
= 13177 1
+ 51 12911
+ 12910 13179
+ 12927 364
+ 51 12936
= 13181 13182
* 17 11643
+ 13184 8
+ 13184 1
+ 5 13186
= 13185 13187
all 13188
spec 34 12910 1619
spec 13189 51 13190
spec 13183 12911 13191
+ 12911 51
+ 12910 13193
+ 13175 51
+ 12927 13195
= 13196 12936
= 13195 1
+ 2160 12918
+ 2474 364
= 13200 12953
spec 12945 51 12946
spec 13201 2244 13202
+ 2160 13140
+ 2474 13143
= 13205 12938
refl 13204
law 13207
subst 13206 13140 12918 13141 13208
+ 13175 1
+ 2474 12974
= 13210 13211
+ 1506 5
+ 13213 1
= 13214 12941
all 13215
spec 23 2160 1619
spec 13216 2244 13217
spec 13212 51 13218
subst 13198 13204 13199 13209 13219
subst 13198 13199 13179 13203 13220
refl 13194
law 13222
subst 13197 13193 13179 13221 13223
+ 13176 1
+ 12927 13210
= 13225 13226
+ 13184 5
+ 13228 1
= 13229 13185
all 13230
spec 23 12910 1619
spec 13231 12911 13232
spec 13227 51 13233
subst 13178 13194 13180 13224 13234
subst 13178 13180 12913 13192 13235
s 12912
= 1 13177
+ 12912 0
s 13239
+ 13176 0
s 13241
= 13242 208
add0 12912
law 13244
refl 13240
law 13246
subst 13243 13239 12912 13245 13247
addS 12912 0
law 13249
subst 13178 13240 13237 13248 13250
refl 13174
law 13252
subst 13238 13174 13237 13251 13253
= 12906 208
= 12905 1
* 1 2244
+ 13257 5
+ 1 13258
* 17 13259
* 5 1511
+ 13261 17
+ 5 13262
* 127 13263
= 13264 1
* 17 13258
+ 70 13266
* 127 13262
+ 163 13268
= 13269 1
+ 2160 13266
+ 2474 13268
= 13272 12938
= 13268 1
* 17 13257
+ 13275 69
* 127 13261
+ 13277 477
= 13278 1
+ 12910 69
+ 12927 477
= 13281 12936
refl 13280
law 13283
subst 13282 69 2244 2247 13284
+ 1 477
= 13278 13286
= 13277 1
* 17 2244
* 1 13289
* 5 12309
= 13291 59
= 12309 1
* 2244 17
spec 5027 17 5028
* 69 17
= 12315 1104
refl 13296
law 13298
subst 13297 69 2244 2247 13299
= 1 12315
spec 5037 17 5038
subst 13301 13296 13289 13302 13299
subst 13293 13296 13294 13300 13303
subst 13293 13294 12909 13295 13304
refl 13290
law 13306
subst 13292 13289 12909 13305 13307
* 2160 2244
spec 2903 2244 2904
* 70 2244
* 163 1511
= 13312 2857
refl 13311
law 13314
subst 13313 70 2160 2366 13315
= 1 13312
spec 2771 2244 2914
subst 13317 13311 13275 13318 13315
subst 13288 13311 13309 13316 13319
subst 13288 13309 13290 13310 13320
subst 13288 13290 12910 13308 13321
refl 13276
law 13323
subst 13287 13275 12910 13322 13324
subst 13279 13280 12925 13285 13325
+ 13261 1
* 127 13327
+ 13277 386
= 13328 13329
spec 11837 13257 11838
spec 13330 5 13331
subst 13274 13276 12925 13326 13332
refl 13271
law 13334
subst 13273 13266 12925 13333 13335
+ 1 13268
= 13269 13337
refl 13267
law 13339
subst 13338 70 2160 2366 13340
subst 13270 13271 12931 13336 13341
spec 11837 1 11838
spec 11026 13258 13343
subst 13265 13267 12931 13342 13344
subst 13265 12931 12912 12948 13345
= 12905 386
= 12904 1
+ 13258 1
+ 13262 5
= 13350 1
+ 13257 13
+ 13261 8
+ 5 13327
= 13353 13354
* 17 2216
+ 13356 8
+ 13356 1
+ 5 13358
= 13357 13359
all 13360
spec 34 13257 1619
spec 13361 1 13362
spec 13355 5 13363
+ 13257 8
+ 13261 18
= 13366 13327
refl 13365
law 13368
subst 13367 8 13 5738 13369
+ 13262 1
+ 13261 25
= 13371 13372
+ 13356 5
+ 13374 1
= 13375 13357
all 13376
spec 23 13257 1619
spec 13377 5 13378
spec 13373 1 13379
subst 13351 13365 13352 13370 13380
subst 13351 13352 13259 13364 13381
= 12904 13
= 12903 1
* 5 12919
* 17 12922
= 13386 1
+ 5 13257
spec 3673 13257 3674
* 5 2160
+ 11011 13390
* 17 2474
+ 2279 13392
= 13393 1
+ 5 13390
+ 17 13392
= 13396 25
= 13392 1
* 64 17
spec 11931 17 11932
* 59 17
* 69 127
= 13402 1104
refl 13401
law 13404
subst 13403 59 64 2163 13405
= 1 13402
spec 84 17 13004
subst 13407 13401 13390 13408 13405
subst 13398 13401 13399 13406 13409
subst 13398 13399 13257 13400 13410
refl 13395
law 13412
subst 13397 13390 13257 13411 13413
+ 1 13392
= 13393 13415
refl 13391
law 13417
subst 13416 11011 5 11036 13418
subst 13394 13395 13388 13414 13419
spec 11043 2160 11044
subst 13387 13391 13388 13420 13421
subst 13387 13388 13258 13389 13422
= 12903 70
refl 531
law 13425
subst 13424 530 12919 13133 13426
subst 13384 13385 13258 13423 13427
refl 532
law 13429
subst 13383 531 13258 13428 13430
subst 13348 13349 13259 13382 13431
refl 533
law 13433
subst 13347 532 13259 13432 13434
subst 13256 13260 12912 13346 13435
refl 534
law 13437
subst 13255 533 12912 13436 13438
subst 12907 13237 13174 13254 13439
subst 12907 13174 12913 13236 13440
subst 12907 12913 536 13173 13441
gen 13442
gen 13443
gen 13444
mp 540 12901 13445
intro 13446
* 7683 5
* 8314 1
s 13449
= 13448 13450
imp 13451 89
all 13452
imp 13453 89
imp 13454 89
all 13455
imp 13456 89
= 58 327
imp 13458 89
all 13459
spec 9107 208 1619
spec 368 1 1619
mp 368 13461 13462
= 128 142
imp 13464 89
all 13465
imp 13466 89
spec 3130 127 3143
+ 208 5
= 13469 17
spec 545 5 1619
+ 6 17
= 13472 1
+ 51 13
+ 183 5
= 1 13475
= 13475 1
+ 51 17
+ 13478 5
= 13479 1
+ 51 18
= 13481 364
refl 12443
law 13483
subst 13482 8 13 5738 13484
+ 13478 1
+ 51 25
= 13486 13487
spec 12957 5 12958
spec 13488 1 13489
subst 13480 12443 13474 13485 13490
= 13475 13
= 183 1
+ 5 51
spec 3673 51 3674
+ 17 51
= 1 13496
= 13496 1
s 4807
+ 17 0
s 13500
= 13501 208
refl 13499
law 13503
subst 13502 4807 5 4809 13504
addS 5 0
law 13506
subst 13498 13499 6 13505 13507
refl 13494
law 13509
subst 13497 13494 6 13508 13510
subst 13493 13494 11174 13495 13511
refl 7
law 13513
subst 13492 6 11174 13512 13514
subst 13477 12955 13474 13491 13515
subst 13476 7 13474 13516 13514
+ 364 5
spec 12957 1 12958
spec 12956 5 13519
= 13472 42
= 6 1
+ 1 51
spec 15 1 1619
spec 14 51 13524
= 1 13494
= 13494 1
+ 1 0
s 13528
= 13499 208
add0 1
law 13531
refl 13529
law 13533
subst 13530 13528 1 13532 13534
addS 1 0
law 13536
subst 13527 13529 208 13535 13537
refl 13523
law 13539
subst 13526 13523 208 13538 13540
subst 13522 13523 364 13525 13541
refl 13469
law 13543
subst 13521 208 364 13542 13544
subst 13473 13518 13474 13520 13545
subst 13473 13474 7 13517 13546
subst 13473 7 17 1619 13547
mp 13470 13471 13548
intro 13549
mp 547 13468 13550
mp 13467 13551 1619
mp 1333 13463 13552
* 9249 5
s 12824
= 13554 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
all 13560
imp 13561 89
* 7683 1
* 7682 7682
* 7682 13564
s 13565
= 13563 13566
imp 13567 89
all 13568
= 364 7682
imp 13570 89
all 13571
imp 13572 89
spec 475 508 1619
= 364 692
imp 13575 89
all 13576
imp 13577 89
imp 377 13578
imp 4017 13579
spec 384 183 1619
spec 13580 327 13581
mp 4013 13582 10572
mp 3228 13583 1619
mp 13573 13574 13584
* 687 814
s 13586
* 13587 5
s 12809
= 13588 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
all 13594
imp 13595 89
* 685 17
* 685 9248
* 13597 13598
+ 13599 5
* 9249 13600
= 13601 13555
imp 13602 89
all 13603
imp 13604 89
* 427 7682
* 4116 13606
+ 13607 1
spec 13594 13608 1619
* 7683 13608
* 8314 13607
s 13611
= 13610 13612
spec 13603 13607 1619
= 13601 1
* 7683 13607
+ 13616 13563
* 9249 13599
+ 13618 13554
= 13619 1
+ 13616 13566
* 9248 9248
* 9248 13622
s 13623
+ 13618 13624
= 13625 1
* 637 13607
s 13627
+ 13616 13628
* 8252 13599
s 13630
+ 13618 13631
= 13632 1
+ 7683 637
* 13634 13607
s 13635
+ 9249 8252
* 13637 13599
s 13638
* 1 13599
s 13640
= 13639 13641
= 1 8343
= 8343 1
+ 427 183
* 13645 636
s 13646
+ 685 427
* 13648 643
s 13649
= 13650 1
+ 7682 637
s 13652
= 1 13637
+ 9249 1
+ 9248 1
s 13656
= 13655 13657
spec 11 7682 1619
spec 13658 637 13659
refl 13634
law 13661
subst 13654 13634 13653 13660 13662
= 13650 208
* 13648 1
+ 695 432
= 13665 13666
+ 687 5
* 13668 1
+ 9837 59
= 13669 13670
all 13671
spec 80 427 1619
spec 13672 183 13673
spec 13667 636 13674
refl 13647
law 13676
subst 13664 13646 13652 13675 13677
subst 13651 13653 13634 13663 13678
s 4902
= 8343 13680
+ 427 17
s 13682
= 1 13648
addS 427 17
law 13685
refl 13645
law 13687
subst 13684 13645 13683 13686 13688
= 687 208
+ 685 127
= 1 13691
refl 13682
law 13693
subst 13692 13682 142 1619 13694
refl 685
law 13696
subst 13690 142 13682 13695 13697
subst 11185 13683 13645 13689 13698
refl 8314
law 13700
subst 13681 685 13645 13699 13701
subst 13644 13647 13634 13679 13702
subst 13643 8314 13634 13703 13701
refl 13636
law 13705
subst 13642 13634 8314 13704 13706
+ 13616 13627
s 13708
+ 13618 13630
s 13710
= 13711 208
= 1 13638
* 13637 1
* 9249 1
* 8252 1
+ 13715 13716
= 13714 13717
+ 13587 5
* 13719 1
* 13587 1
+ 13721 59
= 13720 13722
all 13723
spec 80 7683 1619
spec 13724 637 13725
spec 13718 13607 13726
refl 13635
law 13728
subst 13713 13635 13708 13727 13729
refl 13709
law 13731
subst 13712 13708 13635 13730 13732
addS 13616 13627
law 13734
subst 13633 13709 13636 13733 13735
subst 13633 13636 13612 13707 13736
+ 13618 208
= 13625 13738
= 1 13630
= 13630 1
* 183 4116
* 636 13606
* 13742 13743
* 643 13598
* 1 13745
= 13746 13623
* 427 13597
= 1 13748
= 13748 1
* 427 4101
* 427 17
* 685 13752
= 13753 695
refl 13751
law 13755
subst 13754 4101 636 1619 13756
+ 13261 2474
+ 2244 13758
+ 5 13759
= 1 13753
= 13753 1
+ 5 2244
* 11780 13763
* 11156 11624
= 13765 1
+ 13763 13758
+ 11624 1
+ 17 12974
= 13768 13769
spec 10919 2244 10920
spec 13770 13758 13771
* 51 13763
* 127 13763
+ 13773 13774
* 51 11624
* 142 11624
+ 13776 13777
= 13778 1
+ 13763 13774
+ 11624 13777
= 13781 13768
= 13777 1
+ 2474 13261
+ 1 1506
= 12942 13785
spec 15 2474 1619
spec 13786 13261 13787
* 127 2244
+ 163 13789
* 142 1511
+ 161 13791
= 13792 1
+ 2474 13789
+ 1506 13791
= 13795 12942
= 13791 1
* 5 477
* 17 1365
= 13799 70
refl 13798
law 13801
subst 13800 477 1511 2866 13802
* 2474 17
spec 2768 17 2774
* 163 17
* 161 127
= 13807 1104
refl 13806
law 13809
subst 13808 163 2474 2780 13810
= 1 13807
spec 2786 17 2792
subst 13812 13806 13789 13813 13810
subst 13797 13806 13804 13811 13814
subst 13797 13804 13798 13805 13815
subst 13797 13798 13261 13803 13816
refl 13794
law 13818
subst 13796 13789 13261 13817 13819
+ 1 13791
= 13792 13821
refl 13790
law 13823
subst 13822 163 2474 2780 13824
subst 13793 13794 13784 13820 13825
* 142 25
+ 161 1271
= 13827 13828
* 327 8
+ 1236 1238
= 13830 13831
all 13832
spec 74 127 1619
spec 13833 5 13834
spec 13829 2244 13835
subst 13783 13790 13784 13826 13836
subst 13783 13784 13758 13788 13837
refl 13780
law 13839
subst 13782 13774 13758 13838 13840
+ 1 13777
= 13778 13842
= 13776 1
* 51 2244
+ 293 13845
+ 6563 12387
= 13847 1
+ 5 13845
+ 17 12387
= 13850 25
spec 56 2244 1619
refl 13849
law 13853
subst 13851 13845 2244 13852 13854
+ 1 12387
= 13847 13856
refl 13846
law 13858
subst 13857 293 5 12401 13859
subst 13848 13849 13763 13855 13860
spec 12408 2244 12414
subst 13844 13846 13763 13861 13862
refl 13775
law 13864
subst 13843 13773 13763 13863 13865
subst 13779 13780 13767 13841 13866
spec 12508 13763 12509
subst 13766 13775 13767 13867 13868
subst 13766 13767 13760 13772 13869
* 11780 4101
* 11156 13752
= 13872 12506
= 13752 1
* 13478 5
* 11780 17
= 13876 1
+ 293 69
+ 6563 477
= 13879 1
+ 5 69
+ 17 477
= 13882 25
refl 13881
law 13884
subst 13883 69 2244 2247 13885
= 13879 13286
refl 13878
law 13888
subst 13887 293 5 12401 13889
subst 13880 13881 13763 13886 13890
= 12488 12491
spec 11178 17 11179
spec 13892 5 13893
subst 13877 13878 13763 13891 13894
= 13752 2160
= 427 1
spec 5305 51 5306
= 1 11976
= 11976 1
= 11980 208
add0 17
law 13902
refl 13501
law 13904
subst 13901 13500 17 13903 13905
addS 17 0
law 13907
subst 13900 13501 183 13906 13908
refl 13496
law 13910
subst 13899 13496 183 13909 13911
subst 13897 13496 13478 13898 13912
refl 4101
law 13914
subst 13896 183 13478 13913 13915
subst 13874 13875 13763 13895 13916
refl 13871
law 13918
subst 13873 4101 13763 13917 13919
* 1 13752
= 13753 13921
subst 13922 427 11780 11991 13756
subst 13762 13871 13764 13920 13923
subst 13762 13764 13760 13870 13924
subst 13761 13751 13760 13925 13756
+ 5 2474
* 13478 13927
+ 17 1506
* 11780 13929
= 13930 1
+ 2244 13261
+ 13927 13932
+ 1511 13356
+ 13929 13934
= 13935 1
+ 2474 13932
+ 5 13937
+ 1506 13934
+ 17 13939
= 13940 25
= 13939 1
+ 2244 13784
+ 1506 13356
+ 1511 13944
= 13945 12974
refl 13943
law 13947
subst 13946 13784 13758 13788 13948
+ 1506 12974
+ 1511 12942
= 13950 13951
+ 921 8
+ 921 1
+ 5 13954
= 13953 13955
all 13956
spec 34 2474 1619
spec 13957 2244 13958
spec 13952 13261 13959
subst 13942 13943 13759 13949 13960
refl 13938
law 13962
subst 13941 13937 13759 13961 13963
+ 13929 1
+ 17 12942
= 13965 13966
spec 10919 2474 10920
spec 13967 13932 13968
subst 13936 13938 13760 13964 13969
* 51 13927
* 17 13927
+ 13971 13972
* 51 13929
* 127 13929
+ 13974 13975
= 13976 1
+ 13927 13972
+ 13929 13975
= 13979 13965
= 13975 1
+ 69 13392
* 127 1506
+ 477 13983
= 13984 1
+ 2244 13392
+ 1511 13983
= 13987 12974
= 13983 1
* 2244 127
spec 5027 127 5028
* 477 142
= 13992 1908
refl 13402
law 13994
subst 13993 69 2244 2247 13995
= 1 13992
spec 5037 127 5038
subst 13997 13402 13392 13998 13995
subst 13989 13402 13990 13996 13999
subst 13989 13990 13261 13991 14000
refl 13986
law 14002
subst 13988 13392 13261 14001 14003
+ 1 13983
= 13984 14005
refl 13982
law 14007
subst 14006 69 2244 2247 14008
subst 13985 13986 13932 14004 14009
* 127 25
+ 477 386
= 14011 14012
spec 11837 5 11838
spec 14013 2474 14014
subst 13981 13982 13932 14010 14015
refl 13978
law 14017
subst 13980 13972 13932 14016 14018
+ 1 13975
= 13976 14020
= 13974 1
+ 293 13065
* 51 1506
+ 6563 14024
= 14025 1
+ 5 13065
+ 17 14024
= 14028 25
spec 56 2474 1619
refl 14027
law 14031
subst 14029 13065 2474 14030 14032
+ 1 14024
= 14025 14034
refl 14023
law 14036
subst 14035 293 5 12401 14037
subst 14026 14027 13927 14033 14038
spec 12408 2474 12414
subst 14022 14023 13927 14039 14040
refl 13973
law 14042
subst 14021 13971 13927 14041 14043
subst 13977 13978 13933 14019 14044
spec 13892 13927 13893
subst 13931 13973 13933 14045 14046
subst 13931 13933 13760 13970 14047
* 13478 4116
* 11780 13597
= 14050 12488
= 13597 1
* 11780 5
* 11156 17
= 14054 1
+ 293 163
+ 6563 161
= 14057 1
+ 5 163
+ 17 161
= 14060 25
refl 14059
law 14062
subst 14061 163 2474 2780 14063
+ 1 161
= 14057 14065
refl 14056
law 14067
subst 14066 293 5 12401 14068
subst 14058 14059 13927 14064 14069
spec 12508 5 12509
subst 14055 14056 13927 14070 14071
= 13597 2160
refl 4116
law 14074
subst 14073 427 11780 11991 14075
subst 14052 14053 13927 14072 14076
refl 14049
law 14078
subst 14051 4116 13927 14077 14079
* 1 13597
= 13748 14081
refl 13742
law 14083
subst 14082 183 13478 13913 14084
subst 13750 14049 13928 14080 14085
subst 13750 13928 13760 14048 14086
subst 13750 13760 13751 13926 14087
subst 13750 13751 7682 13757 14088
subst 13749 13742 7682 14089 14084
* 9248 1
= 14091 13623
= 1 13745
= 13745 1
* 636 427
* 14095 7682
* 643 685
* 14097 9248
* 1 9248
= 14098 14099
spec 4903 427 4904
refl 14096
law 14102
subst 14100 14095 7682 14101 14103
= 1 14098
* 14097 1
* 643 695
= 14106 14107
spec 4930 427 4931
spec 14108 7682 14109
subst 14105 14096 13743 14110 14103
subst 14094 14096 13564 14104 14111
refl 13743
law 14113
subst 14093 13743 13564 14112 14114
refl 13565
law 14116
subst 14092 13564 13743 14115 14117
subst 13747 7682 13742 14090 14118
* 13597 1
* 8252 14120
* 13748 1781
= 14121 14122
* 8298 59
* 692 3410
= 14124 14125
all 14126
* 6426 59
* 1077 70
= 14128 14129
all 14130
all 14131
spec 483 183 1619
spec 14132 636 14133
spec 14127 4116 14134
spec 14123 13606 14135
subst 13741 13744 13565 14119 14136
refl 13627
law 14138
subst 13740 13627 13565 14137 14139
refl 13621
law 14141
subst 13739 13565 13627 14140 14142
subst 13626 13629 13612 13737 14143
+ 13618 1
= 13619 14145
refl 13617
law 14147
subst 14146 13563 13566 1619 14148
subst 13620 13621 13612 14144 14149
+ 13599 1
* 9249 14151
+ 13618 13715
= 14152 14153
* 13587 8
+ 13588 13721
= 14155 14156
all 14157
spec 74 7683 1619
spec 14158 13607 14159
spec 14154 1 14160
subst 13615 13617 13612 14150 14161
mp 13613 13614 14162
intro 14163
mp 13605 13609 14164
intro 14165
mp 13596 1619 14166
intro 14167
gen 14168
mp 13569 13585 14169
intro 14170
dne 14171
mp 13562 1619 14172
intro 14173
gen 14174
mp 13460 13553 14175
intro 14176
dne 14177
mp 13457 1619 14178
intro 14179
gen 14180
mp 506 1619 14181
intro 14182
dne 14183
intro 14184
intro 14185
intro 14186
intro 14187
gen 14188
gen 14189
gen 14190
gen 14191
mp 529 13447 14192
intro 14193
* 1365 69
= 14195 1
* 127 83
* 127 69
* 142 14198
= 14199 1
* 127 11930
* 161 163
= 1 14202
spec 2786 70 2792
refl 479
law 14205
subst 14203 479 14201 14204 14206
= 14199 1271
= 14198 1
* 17 163
= 1 14210
= 14210 1
= 14210 70
refl 11930
law 14214
subst 14213 70 2160 2366 14215
subst 14212 13390 13257 13411 14216
subst 14211 11930 13257 14217 14215
* 17 64
= 13789 1
* 1 69
= 13798 59
refl 14221
law 14223
subst 14222 69 2244 2247 14224
* 2160 5
spec 2903 5 2904
* 70 5
= 13806 2160
refl 14228
law 14230
subst 14229 70 2160 2366 14231
= 1 13806
spec 2771 5 2914
subst 14233 14228 14219 14234 14231
subst 14220 14228 14226 14232 14235
subst 14220 14226 14221 14227 14236
subst 14220 14221 13257 14225 14237
= 14198 386
refl 83
law 14240
subst 14239 59 64 2163 14241
subst 14209 14219 13257 14238 14242
subst 14209 13257 11930 14218 14243
refl 14197
law 14245
subst 14208 83 11930 14244 14246
subst 14200 14201 479 14207 14247
spec 12323 59 12324
subst 14196 14197 479 14248 14249
gen 14250
gen 14251
gen 14252
gen 14253
mp 484 14194 14254
intro 14255
* 17 12908
s 14257
= 4104 14258
imp 14259 89
all 14260
imp 14261 89
s 59
* 6 14263
= 14264 470
spec 14260 14263 1619
s 64
* 208 14267
* 1 1
* 1 14269
s 14270
= 14268 14271
* 6 5
s 14273
* 7931 14274
= 14275 1
+ 14269 14270
+ 14269 14277
+ 14269 14278
+ 1 14279
+ 1 14280
+ 1 14281
+ 51 14282
+ 51 14283
* 208 208
* 208 14285
s 14286
* 6 6
* 6 14288
s 14289
= 1 14290
= 14290 1
+ 14283 51
+ 468 469
+ 468 14294
+ 468 14295
+ 5 14296
+ 5 14297
+ 5 14298
+ 51 14299
+ 14300 51
= 14301 1
+ 14282 51
+ 51 14303
+ 14299 51
+ 51 14305
= 14306 364
= 14305 1
+ 51 14281
+ 1 14309
spec 12444 14281 12446
+ 14281 51
+ 1 14312
+ 14298 51
+ 5 14314
= 14315 8
= 14314 1
+ 51 14280
+ 1 14318
spec 12444 14280 12446
+ 14280 51
+ 1 14321
+ 14297 51
+ 5 14323
= 14324 8
= 14323 1
+ 51 14279
+ 1 14327
spec 12444 14279 12446
+ 14279 51
+ 1 14330
+ 14296 51
+ 5 14332
= 14333 8
= 14332 1
+ 51 14278
+ 14269 14336
+ 468 364
+ 468 1
+ 51 14339
= 14338 14340
+ 12908 8
+ 12908 1
+ 5 14343
= 14342 14344
all 14345
spec 34 14269 1619
spec 14346 51 14347
spec 14341 14278 14348
+ 14278 51
+ 14269 14350
+ 14295 51
+ 468 14352
= 14353 14339
= 14352 1
+ 51 14277
+ 14269 14356
spec 14341 14277 14348
+ 14277 51
+ 14269 14359
+ 14294 51
+ 468 14361
= 14362 14339
= 14361 1
+ 51 14270
+ 14269 14365
spec 14341 14270 14348
+ 14270 51
+ 14269 14368
+ 469 51
+ 468 14370
= 14371 14339
+ 469 1
+ 1 469
= 14373 14374
spec 15 14270 1619
spec 14375 51 14376
refl 14369
law 14378
subst 14372 14368 14365 14377 14379
+ 14294 1
+ 468 14373
= 14381 14382
+ 12908 5
+ 14384 1
= 14385 14342
all 14386
spec 23 14269 1619
spec 14387 14270 14388
spec 14383 51 14389
subst 14364 14369 14366 14380 14390
subst 14364 14366 14356 14367 14391
refl 14360
law 14393
subst 14363 14359 14356 14392 14394
+ 14295 1
+ 468 14381
= 14396 14397
spec 14387 14277 14388
spec 14398 51 14399
subst 14355 14360 14357 14395 14400
subst 14355 14357 14336 14358 14401
refl 14351
law 14403
subst 14354 14350 14336 14402 14404
+ 14296 1
+ 468 14396
= 14406 14407
spec 14387 14278 14388
spec 14408 51 14409
subst 14335 14351 14337 14405 14410
subst 14335 14337 14327 14349 14411
refl 14331
law 14413
subst 14334 14330 14327 14412 14414
+ 14297 1
+ 5 14406
= 14416 14417
spec 22 14279 10961
spec 14418 51 14419
subst 14326 14331 14328 14415 14420
subst 14326 14328 14318 14329 14421
refl 14322
law 14423
subst 14325 14321 14318 14422 14424
+ 14298 1
+ 5 14416
= 14426 14427
spec 22 14280 10961
spec 14428 51 14429
subst 14317 14322 14319 14425 14430
subst 14317 14319 14309 14320 14431
refl 14313
law 14433
subst 14316 14312 14309 14432 14434
+ 14299 1
+ 5 14426
= 14436 14437
spec 22 14281 10961
spec 14438 51 14439
subst 14308 14313 14310 14435 14440
subst 14308 14310 14283 14311 14441
refl 14304
law 14443
subst 14307 14303 14283 14442 14444
+ 14300 1
+ 51 14436
= 14446 14447
spec 12957 14282 12958
spec 14448 51 14449
subst 14302 14304 14284 14445 14450
s 14283
= 1 14301
+ 14283 0
s 14454
+ 14300 0
s 14456
= 14457 208
add0 14283
law 14459
refl 14455
law 14461
subst 14458 14454 14283 14460 14462
addS 14283 0
law 14464
subst 14302 14455 14452 14463 14465
refl 14293
law 14467
subst 14453 14293 14452 14466 14468
= 14290 208
= 14289 1
+ 1 14269
+ 1 14472
+ 51 14473
* 364 14474
+ 5 468
+ 5 14476
+ 51 14477
* 11174 14478
= 14479 1
+ 1 14278
+ 14474 14481
+ 5 14295
+ 14478 14483
= 14484 1
+ 14473 14481
+ 51 14486
+ 14477 14483
+ 51 14488
= 14489 364
= 14488 1
+ 14472 14481
+ 1 14492
+ 14476 14483
+ 5 14494
= 14495 8
= 14494 1
+ 14269 14481
+ 1 14498
+ 468 14483
+ 5 14500
= 14501 8
+ 468 8
+ 5 14339
= 14503 14504
spec 14346 1 14347
spec 14505 14278 14506
refl 14499
law 14508
subst 14502 14498 14280 14507 14509
+ 14476 1
= 14511 14504
spec 22 14269 10961
spec 14512 14481 14513
subst 14497 14499 14281 14510 14514
refl 14493
law 14516
subst 14496 14492 14281 14515 14517
+ 14477 1
+ 5 14511
= 14519 14520
spec 22 14472 10961
spec 14521 14481 14522
subst 14491 14493 14282 14518 14523
refl 14487
law 14525
subst 14490 14486 14282 14524 14526
+ 14478 1
+ 51 14519
= 14528 14529
spec 12957 14473 12958
spec 14530 14481 14531
subst 14485 14487 14283 14527 14532
* 51 14474
* 1 14474
+ 14534 14535
* 51 14478
* 5 14478
+ 14537 14538
= 14539 1
+ 14474 14535
+ 14478 14538
= 14542 14528
= 14538 1
* 1 14473
+ 52 14545
* 5 14477
+ 11011 14547
= 14548 1
+ 1 14545
+ 5 14547
= 14551 8
= 14547 1
* 1 14472
+ 14269 14554
* 5 14476
+ 468 14556
= 14557 14339
* 5 8
+ 468 59
= 14559 14560
spec 73 1 11064
spec 14561 14269 14562
refl 14555
law 14564
subst 14558 14554 14277 14563 14565
spec 14561 14472 14562
subst 14553 14555 14278 14566 14567
refl 14550
law 14569
subst 14552 14545 14278 14568 14570
+ 1 14547
= 14548 14572
refl 14546
law 14574
subst 14573 52 1 11072 14575
subst 14549 14550 14481 14571 14576
spec 11079 14473 11080
subst 14544 14546 14481 14577 14578
refl 14541
law 14580
subst 14543 14535 14481 14579 14581
+ 1 14538
= 14539 14583
= 14537 1
* 51 14473
+ 13062 14586
* 51 14477
+ 13062 14588
= 14589 1
+ 51 14586
+ 51 14588
= 14592 364
= 14588 1
* 51 14472
+ 55 14595
* 51 14476
+ 293 14597
= 14598 1
+ 1 14595
+ 5 14597
= 14601 8
= 14597 1
* 51 14269
+ 55 14604
* 51 468
+ 293 14606
= 14607 1
+ 1 14604
+ 5 14606
= 14610 8
spec 56 14269 1619
refl 14609
law 14613
subst 14611 14604 14269 14612 14614
+ 1 14606
= 14607 14616
refl 14605
law 14618
subst 14617 55 1 11552 14619
subst 14608 14609 14472 14615 14620
spec 12412 1 12413
spec 12411 14269 14622
subst 14603 14605 14472 14621 14623
refl 14600
law 14625
subst 14602 14595 14472 14624 14626
+ 1 14597
= 14598 14628
refl 14596
law 14630
subst 14629 55 1 11552 14631
subst 14599 14600 14473 14627 14632
spec 12411 14472 14622
subst 14594 14596 14473 14633 14634
refl 14591
law 14636
subst 14593 14586 14473 14635 14637
+ 1 14588
= 14589 14639
refl 14587
law 14641
subst 14640 13062 51 13077 14642
subst 14590 14591 14474 14638 14643
spec 13084 14473 13085
subst 14585 14587 14474 14644 14645
refl 14536
law 14647
subst 14584 14534 14474 14646 14648
subst 14540 14541 14482 14582 14649
spec 11178 1 11179
spec 11177 14474 14651
subst 14480 14536 14482 14650 14652
subst 14480 14482 14283 14533 14653
* 364 14285
* 11174 14288
= 14656 11175
= 14288 1
* 364 364
* 11174 11174
= 14660 1
+ 364 14472
spec 12956 14472 13519
* 1 364
+ 13082 14664
* 51 11174
* 5 11174
+ 14666 14667
= 14668 1
+ 364 14664
+ 11174 14667
= 14671 12955
= 14667 1
+ 52 14269
+ 11011 468
+ 1 468
= 14675 14676
refl 14674
law 14678
subst 14677 52 1 11072 14679
spec 11079 1 11080
subst 14673 14674 14472 14680 14681
refl 14670
law 14683
subst 14672 14664 14472 14682 14684
+ 1 14667
= 14668 14686
= 14666 1
+ 13062 293
= 14689 1
+ 51 55
+ 51 293
= 14692 364
refl 14691
law 14694
subst 14693 55 1 11552 14695
+ 1 293
= 14689 14697
refl 13083
law 14699
subst 14698 13062 51 13077 14700
subst 14690 14691 364 14696 14701
spec 13084 1 13085
subst 14688 13083 364 14702 14703
refl 14665
law 14705
subst 14687 13082 364 14704 14706
subst 14669 14670 14662 14685 14707
spec 11177 364 14651
subst 14661 14665 14662 14708 14709
subst 14661 14662 14474 14663 14710
* 364 208
* 11174 6
= 14713 11175
refl 14712
law 14715
subst 14714 208 364 13542 14716
* 1 6
= 14288 14718
refl 14285
law 14720
subst 14719 208 364 13542 14721
subst 14658 14712 14659 14717 14722
subst 14658 14659 14474 14711 14723
refl 14655
law 14725
subst 14657 14285 14474 14724 14726
* 1 14288
= 14289 14728
refl 14286
law 14730
subst 14729 208 364 13542 14731
subst 14471 14655 14475 14727 14732
subst 14471 14475 14283 14654 14733
refl 14287
law 14735
subst 14470 14286 14283 14734 14736
subst 14292 14452 14293 14469 14737
subst 14292 14293 14284 14451 14738
subst 14291 14287 14284 14739 14736
+ 51 364
+ 51 14472
* 14741 14742
+ 51 11174
+ 51 14476
* 14744 14745
= 14746 1
+ 1 14481
+ 51 14748
+ 14742 14749
+ 5 14483
+ 51 14751
+ 14745 14752
= 14753 1
+ 14472 14749
+ 51 14755
+ 14476 14752
+ 51 14757
= 14758 364
= 14757 1
+ 14269 14749
+ 1 14761
+ 468 14752
+ 5 14763
= 14764 8
= 14763 1
+ 14269 14748
+ 51 14767
+ 468 14751
+ 51 14769
= 14770 364
= 14769 1
spec 14505 14481 14506
subst 14772 14499 14281 14510 14773
refl 14768
law 14775
subst 14771 14767 14281 14774 14776
spec 14341 14748 14348
subst 14766 14768 14309 14777 14778
refl 14762
law 14780
subst 14765 14761 14309 14779 14781
spec 14512 14749 14513
subst 14760 14762 14310 14782 14783
subst 14760 14310 14283 14311 14784
refl 14756
law 14786
subst 14759 14755 14283 14785 14787
+ 14745 1
+ 51 14511
= 14789 14790
spec 12957 14472 12958
spec 14791 14749 14792
subst 14754 14756 14284 14788 14793
* 51 14742
* 364 14742
+ 14795 14796
* 51 14745
* 11174 14745
+ 14798 14799
= 14800 1
+ 14742 14796
+ 14745 14799
= 14803 14789
= 14799 1
+ 1 14277
+ 14742 14806
+ 5 14294
+ 14745 14808
= 14809 1
+ 14472 14806
+ 51 14811
+ 14476 14808
+ 51 14813
= 14814 364
= 14813 1
+ 14269 14806
+ 1 14817
+ 468 14808
+ 5 14819
= 14820 8
spec 14505 14277 14506
refl 14818
law 14823
subst 14821 14817 14481 14822 14824
spec 14512 14806 14513
subst 14816 14818 14748 14825 14826
refl 14812
law 14828
subst 14815 14811 14748 14827 14829
spec 14791 14806 14792
subst 14810 14812 14749 14830 14831
* 1 14742
+ 14795 14833
* 5 14745
+ 14798 14835
= 14836 1
+ 14742 14833
+ 14745 14835
= 14839 14789
= 14835 1
+ 52 14554
+ 11011 14556
= 14843 1
+ 1 14554
+ 5 14556
= 14846 8
refl 14845
law 14848
subst 14847 14554 14277 14563 14849
+ 1 14556
= 14843 14851
refl 14842
law 14853
subst 14852 52 1 11072 14854
subst 14844 14845 14806 14850 14855
spec 11079 14472 11080
subst 14841 14842 14806 14856 14857
refl 14838
law 14859
subst 14840 14833 14806 14858 14860
+ 1 14835
= 14836 14862
= 14798 1
+ 13062 14595
+ 13062 14597
= 14866 1
+ 51 14595
+ 51 14597
= 14869 364
refl 14868
law 14871
subst 14870 14595 14472 14624 14872
= 14866 14628
refl 14865
law 14875
subst 14874 13062 51 13077 14876
subst 14867 14868 14742 14873 14877
spec 13084 14472 13085
subst 14864 14865 14742 14878 14879
refl 14834
law 14881
subst 14863 14795 14742 14880 14882
subst 14837 14838 14807 14861 14883
spec 11177 14742 14651
subst 14805 14834 14807 14884 14885
subst 14805 14807 14749 14832 14886
refl 14802
law 14888
subst 14804 14796 14749 14887 14889
+ 1 14799
= 14800 14891
refl 14797
law 14893
subst 14892 14795 14742 14880 14894
subst 14801 14802 14750 14890 14895
* 14744 1
+ 55 11175
= 14897 14898
spec 11178 364 11179
spec 14899 14742 14900
subst 14747 14797 14750 14896 14901
subst 14747 14750 14284 14794 14902
* 208 1
s 14904
* 14741 14905
* 14744 14274
= 14907 14897
= 14274 1
+ 14472 51
+ 14476 51
= 14911 1
+ 51 14269
+ 1 14913
spec 12444 14269 12446
+ 14269 51
+ 1 14916
+ 468 51
+ 5 14918
= 14919 8
= 14339 14676
spec 15 14269 1619
spec 14921 51 14922
refl 14917
law 14924
subst 14920 14916 14913 14923 14925
spec 14512 51 14513
subst 14912 14917 14914 14926 14927
subst 14912 14914 14742 14915 14928
s 14472
= 1 14911
+ 14472 0
s 14932
+ 14476 0
s 14934
= 14935 208
add0 14472
law 14937
refl 14933
law 14939
subst 14936 14932 14472 14938 14940
addS 14472 0
law 14942
subst 14912 14933 14930 14941 14943
refl 14910
law 14945
subst 14931 14910 14930 14944 14946
= 14274 208
= 14273 1
* 364 1
* 11174 5
= 14951 1
+ 55 14269
+ 293 468
= 14954 14676
refl 14953
law 14956
subst 14955 55 1 11552 14957
spec 11177 1 14651
subst 14952 14953 14472 14958 14959
= 14273 64
refl 14904
law 14962
subst 14961 208 364 13542 14963
subst 14949 14950 14472 14960 14964
refl 14905
law 14966
subst 14948 14904 14472 14965 14967
subst 14909 14930 14910 14947 14968
subst 14909 14910 14742 14929 14969
refl 14906
law 14971
subst 14908 14905 14742 14970 14972
* 1 14274
= 14275 14974
s 208
= 7931 1
+ 364 51
+ 11174 51
= 14979 1
+ 51 13523
+ 51 13494
= 14982 364
refl 14981
law 14984
subst 14983 13523 364 13525 14985
spec 12956 51 13519
subst 14980 14981 14741 14986 14987
s 364
= 1 14979
+ 364 0
s 14991
+ 11174 0
s 14993
= 14994 208
add0 364
law 14996
refl 14992
law 14998
subst 14995 14991 364 14997 14999
addS 364 0
law 15001
subst 14980 14992 14989 15000 15002
refl 14978
law 15004
subst 14990 14978 14989 15003 15005
= 7931 208
refl 14976
law 15008
subst 15007 208 364 13542 15009
subst 14977 14989 14978 15006 15010
subst 14977 14978 14741 14988 15011
* 14976 14905
refl 15013
law 15014
subst 14975 14976 14741 15012 15015
subst 14276 14906 14743 14973 15016
subst 14276 14743 14284 14903 15017
subst 14276 14284 14287 14740 15018
subst 14272 208 5 6261 15019
mp 14265 14266 15020
intro 15021
mp 14262 1619 15022
intro 15023
gen 15024
mp 211 6254 15025
intro 15026
dne 15027
intro 15028
gen 15029
mp 476 14256 15030
intro 15031
spec 213 1 1619
mp 207 15033 4381
intro 15034
gen 15035
mp 467 15032 15036
intro 15037
imp 454 89
all 15039
= 9637 17
imp 15041 89
all 15042
imp 15043 89
imp 15044 89
imp 740 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
* 208 5
spec 444 15051 1619
spec 15050 17 15052
imp 748 89
all 15054
imp 15055 89
spec 15054 1 1619
imp 9644 748
* 509 1
+ 15059 5
= 15060 636
imp 15061 89
all 15062
imp 15063 89
imp 15064 89
imp 7385 15065
imp 15066 89
imp 15067 7394
all 15068
= 447 643
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 317 15074
imp 15075 89
= 643 319
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 317 15081
imp 15082 89
imp 15076 15083
all 15084
all 15085
spec 458 127 1619
spec 15086 17 15087
spec 15069 5 15088
spec 15058 1 15089
mp 454 15090 1619
mp 326 15057 15091
intro 15092
mp 15056 1619 15093
intro 15094
gen 15095
mp 15040 15053 15096
intro 15097
dne 15098
gen 15099
gen 15100
gen 15101
mp 465 15038 15102
intro 15103
mp 453 1619 9783
intro 15105
dne 15106
mp 317 1619 15107
mp 451 1619 1619
intro 15109
intro 15110
mp 453 1619 15111
intro 15112
dne 15113
spec 588 1 1619
= 1 9796
subst 15116 447 142 1619 9804
subst 4080 447 319 9805 15117
mp 320 15115 15118
intro 15119
mp 590 1619 15120
intro 15121
gen 15122
mp 450 15114 15123
intro 15124
dne 15125
mp 323 15108 15126
intro 15127
intro 15128
gen 15129
gen 15130
gen 15131
gen 15132
mp 459 15104 15133
intro 15134
= 433 183
imp 15136 89
all 15137
imp 15138 89
imp 15139 89
imp 431 15140
imp 15141 89
imp 15142 89
all 15143
imp 15144 89
imp 443 15145
all 15146
= 6266 0
imp 15148 89
all 15149
imp 15150 89
imp 15151 89
imp 6265 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
ind 443
+ 58 0
= 15159 0
imp 15160 89
all 15161
imp 15162 89
imp 15163 89
imp 368 15164
imp 15165 89
spec 15155 0 1619
mp 368 1619 13462
* 208 0
+ 15169 0
= 15170 0
spec 15161 0 1619
* 6 0
+ 15173 0
= 15174 1
mul0 208
law 15176
add0 15169
law 15178
subst 15175 15169 0 15177 15179
mp 15171 15172 15180
intro 15181
mp 15163 15168 15182
intro 15183
mp 15166 15167 15184
intro 15185
mp 15157 15158 15186
+ 695 5
= 15188 427
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
imp 3122 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
mp 437 1619 1619
intro 15199
intro 15200
mp 439 1619 15201
intro 15202
dne 15203
+ 9837 5
= 15205 685
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 6292 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
= 6 427
imp 15216 89
= 7626 685
imp 15218 89
all 15219
imp 15220 89
+ 695 183
= 15222 427
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 15221 15227
imp 15228 89
spec 15213 6 1619
imp 13493 89
= 7631 5
imp 15232 89
all 15233
imp 15234 89
imp 15231 15235
imp 3138 15236
spec 225 6 1619
spec 15237 427 15238
mp 8983 15239 1619
mp 15217 15240 1619
mp 15221 1619 15241
+ 432 6
= 15243 183
spec 15224 1 1619
+ 692 183
= 15246 1
s 433
s 9827
= 15249 208
refl 15248
law 15251
subst 15250 433 17 1619 15252
addS 432 5
law 15254
subst 15247 15248 183 15253 15255
mp 15244 15245 15256
intro 15257
mp 15226 15242 15258
intro 15259
mp 15229 15230 15260
intro 15261
mp 15215 1619 15262
intro 15263
+ 695 0
= 15265 427
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 4017 15270
imp 15271 89
spec 15213 0 1619
spec 368 127 1619
mp 4017 1619 15274
* 427 208
+ 15276 0
= 15277 183
spec 15267 208 1619
+ 10247 0
= 15280 1
+ 432 427
= 10092 1
+ 64 1
+ 64 183
= 15284 15285
= 1 685
= 1 183
refl 6
law 15289
subst 15288 6 427 1619 15290
refl 427
law 15292
subst 15287 427 6 15291 15293
+ 58 6
refl 15295
law 15296
subst 15286 6 427 15294 15297
subst 15283 15243 183 15256 15298
mulS 427 1
law 15300
add0 15276
law 15302
subst 15281 15276 15282 15301 15303
subst 15281 15282 183 15299 15304
mp 15278 15279 15305
intro 15306
mp 15269 15275 15307
intro 15308
mp 15272 15273 15309
intro 15310
mp 15215 1619 15311
intro 15312
mp 15217 15264 15313
intro 15314
dne 15315
mp 15215 1619 15316
intro 15317
gen 15318
mp 436 15204 15319
intro 15320
dne 15321
intro 15322
mp 439 1619 9983
intro 15324
dne 15325
mp 431 15323 15326
mp 15198 1619 15327
intro 15328
gen 15329
mp 442 1619 15330
intro 15331
dne 15332
intro 15333
gen 15334
mp 15147 15187 15335
gen 15336
mp 445 15135 15337
intro 15338
= 8 427
imp 15340 89
all 15341
imp 15342 89
imp 15343 272
imp 377 15344
all 15345
imp 15346 416
imp 15347 89
imp 15348 89
imp 377 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
imp 424 15354
all 15355
imp 1118 272
imp 377 15357
all 15358
imp 15359 215
imp 15360 89
imp 15361 89
imp 377 15362
imp 15363 89
imp 15364 89
all 15365
imp 15366 89
ind 424
= 59 183
imp 15369 89
all 15370
imp 15371 89
imp 1118 15372
imp 377 15373
all 15374
imp 117 89
imp 15375 15376
imp 15377 89
imp 15378 89
imp 368 15379
imp 15380 89
spec 15365 208 1619
= 364 0
imp 15383 89
all 15384
imp 15385 89
spec 196 0 1619
spec 4026 1 4027
spec 4025 0 15388
mp 377 15389 1619
mp 1118 15390 1619
mp 15386 15387 15391
intro 15392
dne 15393
intro 15394
intro 15395
gen 15396
mp 15375 1619 15397
mp 117 15398 9619
intro 15399
mp 15378 15168 15400
intro 15401
mp 15381 15382 15402
intro 15403
mp 15367 15368 15404
= 8 685
imp 15406 89
all 15407
imp 15408 89
imp 15409 272
imp 377 15410
all 15411
imp 759 89
imp 15412 15413
imp 15414 89
imp 15415 89
imp 377 15416
imp 15417 89
imp 15418 89
all 15419
imp 15420 89
* 5 183
= 364 15422
imp 15423 89
all 15424
imp 15425 89
* 17 427
= 59 15427
imp 15428 89
all 15429
imp 15430 89
imp 15343 15431
imp 377 15432
all 15433
= 128 15422
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 15434 15439
imp 15440 89
imp 15441 89
imp 15426 15442
imp 15443 89
spec 15419 14718 1619
spec 384 1 1619
spec 383 6 15446
mp 377 15447 1619
spec 368 5 1619
mp 4401 15448 15449
mp 15426 1619 15450
imp 15288 89
spec 2264 183 2266
imp 492 255
imp 377 15454
spec 15455 1 1619
mp 377 15456 1619
spec 399 17 3123
spec 224 183 10344
mp 15343 15459 1619
mp 15452 15460 1619
mp 431 15458 15461
mp 412 15457 15462
mp 272 15453 15463
mp 15431 1619 15464
intro 15465
= 64 15422
spec 15429 5 1619
= 2160 15427
subst 273 1 183 1619 4378
* 1 427
= 432 15471
spec 66 183 1619
spec 15472 5 15473
subst 15469 183 1 15470 15474
mp 15467 15468 15475
intro 15476
mp 15431 1619 15477
intro 15478
mp 15452 15466 15479
intro 15480
dne 15481
intro 15482
intro 15483
gen 15484
mp 15434 1619 15485
= 8 15422
imp 15487 89
all 15488
imp 15489 89
spec 7191 1 7192
spec 10492 14718 15491
mp 136 15492 1619
spec 407 1 1619
spec 406 6 15494
mp 4401 15495 15449
mp 15490 15493 15496
mp 15438 15486 15497
intro 15498
mp 15441 15451 15499
intro 15500
mp 15444 15445 15501
intro 15502
intro 15503
mp 136 1619 1619
intro 15505
intro 15506
mp 417 1619 15507
intro 15508
dne 15509
mp 136 15504 15510
intro 15511
mp 415 1619 1619
intro 15513
intro 15514
mp 417 1619 15515
intro 15516
dne 15517
mp 415 15512 15518
intro 15519
mp 418 1619 1619
intro 15521
intro 15522
mp 420 1619 15523
intro 15524
dne 15525
mp 418 15520 15526
intro 15527
mp 420 1619 8949
intro 15529
dne 15530
mp 377 15528 15531
intro 15532
mp 421 15533 1619
mp 15421 1619 15534
intro 15535
gen 15536
mp 423 1619 15537
intro 15538
dne 15539
intro 15540
gen 15541
mp 15356 15405 15542
gen 15543
mp 426 15339 15544
intro 15545
+ 2279 1
= 15547 69
imp 15548 89
all 15549
imp 15550 89
= 25 2279
imp 15552 89
all 15553
imp 15554 89
= 128 11825
imp 15556 89
all 15557
imp 15558 89
+ 11825 1
= 15560 5
imp 15561 89
all 15562
imp 15563 89
imp 15564 136
imp 15559 15565
spec 10493 11011 10494
spec 15566 59 15567
= 5 11011
spec 10347 11011 10348
= 1 2279
refl 11011
law 15572
subst 15571 11011 5 11036 15573
mp 15569 15570 15574
mp 15555 15568 15575
= 15560 163
imp 15577 89
all 15578
imp 15579 89
imp 377 15580
imp 3007 15581
= 162 1269
imp 15583 89
all 15584
imp 15585 89
imp 123 15586
imp 10541 15587
all 15588
= 3603 163
imp 15590 89
all 15591
imp 15592 89
imp 123 15593
imp 4070 15594
all 15595
all 15596
spec 172 5 1619
spec 15597 5 15598
spec 15589 51 15599
spec 15582 1 15600
mp 3003 15601 3029
mp 377 15602 1619
mp 15551 15576 15603
intro 15604
gen 15605
gen 15606
mp 408 15546 15607
intro 15608
+ 13496 1
= 15610 13494
imp 15611 89
all 15612
imp 15613 89
= 5773 18
imp 15615 89
all 15616
imp 15617 89
imp 15618 10490
all 15619
spec 181 5 1619
spec 15620 1 15621
spec 179 51 15622
= 184 13494
imp 15624 89
all 15625
imp 15626 89
= 15610 183
imp 15628 89
all 15629
imp 15630 89
+ 11976 1
= 15632 427
imp 15633 89
all 15634
imp 15635 89
= 15632 5
imp 15637 89
all 15638
imp 15639 89
imp 3138 15640
imp 15636 15641
+ 11186 1
= 15643 17
imp 15644 89
all 15645
imp 15646 89
= 15643 5
imp 15648 89
all 15649
imp 15650 89
imp 123 15651
imp 15647 15652
all 15653
spec 140 13494 1619
spec 15654 6 15655
spec 15642 13523 15656
= 13494 6
imp 13498 15640
spec 125 13494 1619
spec 15659 6 15660
subst 15288 6 11174 13512 15290
subst 13498 11174 6 15662 13495
mp 15658 15661 15663
mp 15631 15657 15664
= 7 13494
imp 15666 89
all 15667
imp 15668 89
imp 201 3138
imp 4088 15670
spec 6680 208 6681
spec 15671 13523 15672
mp 188 15673 1619
= 208 13523
imp 13522 201
spec 125 208 1619
spec 15676 13523 15677
subst 13526 13523 364 13525 13540
subst 13522 364 13523 15679 13542
mp 15675 15678 15680
mp 15669 15674 15681
mp 15627 15665 15682
mp 15614 15623 15683
intro 15684
gen 15685
gen 15686
mp 401 15609 15687
intro 15688
= 1271 477
imp 15690 89
all 15691
imp 15692 89
* 127 64
= 15694 69
spec 15691 64 1619
* 142 2244
= 15697 1
* 386 5
* 1269 17
= 15700 2160
refl 15699
law 15702
subst 15701 386 17 1619 15703
= 1 15700
spec 2886 5 2887
subst 15705 15699 15694 15706 15703
subst 15698 15699 69 15704 15707
mp 15695 15696 15708
intro 15709
mp 15693 1619 15710
intro 15711
gen 15712
mp 389 1619 15713
intro 15714
dne 15715
intro 15716
gen 15717
gen 15718
gen 15719
mp 398 15689 15720
intro 15721
+ 13062 1
= 15723 69
imp 15724 89
all 15725
imp 15726 89
= 364 13062
imp 15728 89
all 15729
imp 15730 89
= 15723 5
imp 15732 89
all 15733
imp 15734 89
imp 15735 377
imp 15731 15736
spec 4026 13062 4027
spec 15737 59 15738
= 51 13062
imp 7071 377
spec 125 51 1619
spec 15741 13062 15742
= 1 13062
refl 13062
law 15745
subst 15744 13062 51 13077 15746
mp 15740 15743 15747
mp 15731 15739 15748
= 15723 163
imp 15750 89
all 15751
imp 15752 89
imp 377 15753
imp 617 15754
= 10552 1269
imp 15756 89
all 15757
imp 15758 89
imp 123 15759
imp 488 15760
all 15761
spec 10567 5 10568
spec 15762 51 15763
spec 15755 1 15764
mp 373 15765 1619
mp 377 15766 1619
mp 15727 15749 15767
intro 15768
intro 15769
gen 15770
gen 15771
mp 385 15722 15772
intro 15773
gen 4407
mp 369 15774 15775
intro 15776
= 51 300
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 298 15782
imp 15783 89
= 51 319
imp 15785 89
all 15786
imp 15787 89
imp 15788 89
imp 317 15789
imp 15790 89
s 1977
+ 15792 1
= 15793 333
imp 15794 89
all 15795
imp 15796 89
+ 338 1977
= 51 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15797 15803
imp 15804 89
imp 15791 15805
imp 311 15806
all 15807
all 15808
imp 15784 89
imp 15809 15810
imp 15811 89
imp 15812 89
imp 15784 15813
imp 15814 89
imp 15815 89
all 15816
imp 15817 89
spec 360 51 1619
s 13062
= 247 15820
imp 15821 89
all 15822
imp 15823 89
* 1 15820
+ 15825 51
= 51 15826
imp 15827 89
all 15828
imp 15829 89
imp 15830 89
imp 15824 15831
imp 15832 89
* 183 51
s 15834
= 7 15835
imp 15836 89
all 15837
imp 15838 89
* 1 15835
+ 15840 5
= 51 15841
imp 15842 89
all 15843
imp 15844 89
imp 15845 89
imp 15839 15846
imp 15847 89
s 2474
+ 15849 1
* 331 51
s 15851
= 15850 15852
imp 15853 89
all 15854
imp 15855 89
* 1 15852
+ 15857 2474
= 51 15858
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
imp 15856 15863
imp 15864 89
imp 15848 15865
imp 311 15866
all 15867
all 15868
imp 15833 89
imp 15869 15870
imp 15871 89
imp 15872 89
imp 15833 15873
imp 15874 89
spec 15816 51 1619
+ 246 0
= 15877 15820
spec 15822 0 1619
= 15877 1
+ 51 51
= 1 15820
= 15820 1
= 1 15881
= 15881 1
+ 51 0
s 15886
= 15887 208
add0 51
law 15889
refl 15887
law 15891
subst 15888 15886 51 15890 15892
addS 51 0
law 15894
subst 15885 15887 246 15893 15895
refl 15881
law 15897
subst 15884 15881 246 15896 15898
= 15820 208
refl 15820
law 15901
subst 15900 13062 51 13077 15902
subst 15883 246 15881 15899 15903
subst 15882 15820 15881 15904 15902
+ 15881 0
add0 15881
law 15907
= 15877 13528
refl 15877
law 15910
subst 15909 246 15881 15899 15911
subst 15880 15906 15881 15908 15912
subst 15880 15881 15820 15905 15913
mp 15878 15879 15914
intro 15915
mp 15824 1619 15916
* 0 15820
+ 15918 51
= 51 15919
spec 15828 0 1619
= 1 15919
= 15919 1
+ 0 51
spec 3 51 1619
= 15919 13523
= 15918 1
* 0 15881
spec 49 15881 1619
= 15918 48
refl 15918
law 15931
subst 15930 15820 15881 15904 15932
subst 15927 15928 0 15929 15933
refl 15919
law 15935
subst 15926 15918 0 15934 15936
subst 15923 15924 51 15925 15937
subst 15922 15919 51 15938 15936
mp 15920 15921 15939
intro 15940
mp 15830 15917 15941
intro 15942
mp 15833 1619 15943
mp 15869 1619 9039
mp 15833 15945 15943
intro 15946
mp 15872 15944 15947
intro 15948
mp 15875 15876 15949
intro 15950
mp 15818 15819 15951
intro 15952
gen 15953
mp 363 15777 15954
intro 15955
imp 6939 89
mp 276 1619 1619
intro 15958
intro 15959
mp 278 1619 15960
intro 15961
dne 15962
spec 275 5 15963
mp 283 15964 1619
= 51 5
spec 7073 5 7074
mp 251 1619 1619
intro 15968
intro 15969
mp 263 1619 15970
intro 15971
dne 15972
mp 251 15967 15973
subst 258 5 51 1619 2698
mp 15966 15974 15975
intro 15976
mp 15957 15965 15977
intro 15978
mp 284 1619 15979
mp 285 15980 2422
intro 15981
intro 15982
intro 15983
gen 15984
gen 15985
mp 292 15956 15986
intro 15987
imp 132 89
= 236 235
= 235 2732
imp 15991 3194
imp 13467 15992
= 2732 236
imp 15994 1380
imp 10490 15995
all 15996
spec 241 5 1619
spec 15997 17 15998
spec 15993 1 15999
imp 15413 492
spec 221 17 1619
spec 16001 5 16002
mp 15989 16003 1619
mp 503 16000 16004
* 127 6
= 1 16006
refl 235
law 16008
subst 16007 235 236 1619 16009
mp 15990 16005 16010
subst 258 5 17 16011 2698
mp 37 1619 16012
intro 16013
= 2732 235
imp 16015 9826
imp 147 16016
* 142 208
= 16018 236
imp 16019 3823
imp 5792 16020
all 16021
spec 241 17 1619
spec 16022 5 16023
spec 16017 1 16024
mp 132 16025 1619
mp 237 16026 1619
mp 37 1619 16027
intro 16028
mp 15989 16014 16029
intro 16030
dne 16031
intro 16032
gen 16033
gen 16034
gen 16035
mp 245 15988 16036
intro 16037
= 14718 0
= 142 143
= 1 11190
refl 3546
law 16042
subst 16041 3546 127 3548 16043
subst 16040 0 1 4379 16044
subst 5886 128 17 1619 16045
intro 16046
= 15284 0
= 11656 0
imp 16049 206
spec 233 64 1619
spec 16050 1 16051
+ 2244 5
= 16053 1
= 1 15422
mulS 1 5
law 16056
refl 14718
law 16058
subst 16055 14718 15284 16057 16059
subst 16054 14718 0 1619 16060
mp 16048 16052 16061
mp 206 16047 16062
intro 16063
+ 16006 14718
+ 16006 0
= 16065 16066
+ 1 15422
= 16068 13528
= 15422 0
imp 16069 16070
+ 1 15427
= 16072 13
= 15427 5
imp 16073 16074
all 16075
spec 46 14718 1619
spec 16076 0 16077
spec 16071 16006 16078
* 142 183
+ 16080 15422
= 16081 1
* 128 6
* 5652 183
= 16084 1
* 17 6
* 127 183
= 16087 1
+ 16080 0
= 1 16089
add0 16006
law 16091
refl 16066
law 16093
subst 16090 16066 16006 16092 16094
= 1 16080
refl 16006
law 16097
subst 16096 16006 16086 1619 16098
subst 16088 16006 16066 16095 16099
* 1 183
= 16084 16101
refl 16083
law 16103
subst 16102 128 17 1619 16104
subst 16085 16086 16066 16100 16105
+ 2474 127
+ 64 16107
+ 1 16108
= 1 16084
* 5304 11174
+ 5 142
* 16112 13478
= 16113 1
+ 1 64
+ 16115 16107
+ 13763 1
+ 5 11656
= 16117 16118
spec 22 64 10961
spec 16119 16107 16120
* 1 11174
* 127 11174
+ 16122 16123
* 5 13478
* 142 13478
+ 16125 16126
= 16127 1
+ 16115 16123
+ 13763 16126
= 16130 16117
= 16126 1
+ 127 2474
spec 4891 2474 4892
+ 11825 163
+ 2311 161
= 16136 1
+ 127 163
+ 142 161
= 16139 143
refl 16138
law 16141
subst 16140 163 2474 2780 16142
= 16136 14065
spec 53 127 1619
refl 16135
law 16146
subst 16144 11825 127 16145 16147
subst 16137 16138 16133 16143 16148
* 142 364
+ 2311 1271
= 16150 16151
spec 13833 51 13834
spec 16152 5 16153
subst 16132 16135 16133 16149 16154
subst 16132 16133 16107 16134 16155
refl 16129
law 16157
subst 16131 16123 16107 16156 16158
+ 1 16126
= 16127 16160
= 16125 1
+ 52 64
+ 11011 2244
+ 1 2244
= 16164 16165
refl 16163
law 16167
subst 16166 52 1 11072 16168
spec 11079 5 11080
subst 16162 16163 16115 16169 16170
refl 16124
law 16172
subst 16161 16122 16115 16171 16173
subst 16128 16129 16116 16159 16174
* 16112 1
+ 59 1271
= 16176 16177
spec 79 127 11090
spec 16178 11174 16179
subst 16114 16124 16116 16175 16180
subst 16114 16116 16109 16121 16181
* 5304 6
* 16112 183
= 16184 16176
refl 16183
law 16186
subst 16185 6 11174 13512 16187
spec 4891 1 4892
subst 16102 128 5304 16189 16104
subst 16085 16183 16111 16188 16190
subst 16085 16111 16109 16182 16191
subst 16110 16083 16109 16192 16104
+ 16107 16115
+ 1506 142
+ 16195 13763
= 16196 1
+ 64 127
+ 1 16198
+ 2474 16199
+ 2244 142
+ 5 16201
+ 1506 16202
= 16203 1
+ 2474 16198
+ 1 16205
+ 1506 16201
+ 5 16207
= 16208 8
+ 1506 11656
+ 2244 12942
= 16210 16211
spec 13957 64 13958
spec 16212 127 16213
refl 16206
law 16215
subst 16209 16205 16108 16214 16216
spec 13957 1 13958
spec 12944 16198 16218
subst 16204 16206 16109 16217 16219
+ 127 16115
+ 2474 16221
+ 142 13763
+ 1506 16223
= 16224 12942
= 16223 1
+ 127 64
+ 1 16227
+ 142 2244
+ 5 16229
= 16230 8
spec 4891 64 4892
refl 16228
law 16233
subst 16231 16227 16198 16232 16234
spec 11427 64 11428
subst 16226 16228 16199 16235 16236
refl 16222
law 16238
subst 16225 16221 16199 16237 16239
+ 16195 1
+ 1506 143
= 16241 16242
+ 921 5
+ 16244 1
= 16245 13953
all 16246
spec 23 2474 1619
spec 16247 127 16248
spec 16243 16115 16249
subst 16197 16222 16200 16240 16250
subst 16197 16200 16109 16220 16251
+ 16107 14718
+ 16195 15422
= 16254 16241
= 15422 1
= 15422 59
subst 16257 6 11174 13512 16059
subst 16256 16122 16115 16171 16258
refl 16253
law 16260
subst 16255 14718 16115 16259 16261
= 16081 16068
= 16080 1
= 16080 1271
subst 16265 6 11174 13512 16098
subst 16264 16123 16107 16156 16266
refl 16065
law 16268
subst 16263 16006 16107 16267 16269
subst 16082 16253 16194 16262 16270
subst 16082 16194 16109 16252 16271
subst 16082 16109 16083 16193 16272
subst 16082 16083 16066 16106 16273
mp 16067 16079 16274
mp 16039 16064 16275
mp 9826 1619 16276
intro 16277
gen 16278
mp 131 1619 16279
intro 16280
dne 16281
intro 16282
intro 16283
gen 16284
gen 16285
gen 16286
mp 242 16038 16287
intro 16288
+ 5 208
= 16290 0
= 208 0
imp 16291 16292
imp 232 16293
all 16294
= 13528 0
imp 16296 4355
ind 232
mp 16297 16298 4371
= 9 0
nz 8
law 16301
s 18
= 16303 1
+ 17 6
= 1 16305
addS 5 1
law 16307
refl 16290
law 16309
subst 16306 16290 9 16308 16310
subst 16304 16290 0 1619 16311
mp 16300 16302 16312
intro 16313
dne 16314
intro 16315
intro 16316
gen 16317
mp 16295 16299 16318
gen 16319
mp 234 16289 16320
intro 16321
spec 6680 1 6681
spec 3140 5 16323
spec 7912 1 7913
mp 123 16325 1619
mp 202 16326 1619
mp 201 16324 16327
mp 219 16328 1619
mp 9020 9021 16329
intro 16330
dne 16331
intro 16332
intro 16333
gen 16334
gen 16335
mp 230 16322 16336
intro 16337
mp 207 15033 1619
= 686 127
imp 16340 89
all 16341
imp 16342 89
spec 16341 1 1619
+ 685 5
= 16345 1
= 1 148
refl 150
law 16348
subst 16347 150 17 1619 16349
subst 1146 17 150 16350 4415
= 16345 143
+ 51 5304
+ 127 208
+ 142 6
= 1 16355
= 16355 1
+ 127 364
+ 142 11174
= 16359 1
+ 51 128
+ 51 5652
= 16362 364
refl 16361
law 16364
subst 16363 128 5304 16189 16365
+ 142 364
+ 51 143
= 16367 16368
spec 11417 51 11418
spec 16369 1 16370
subst 16360 16361 16353 16366 16371
= 16355 143
refl 16354
law 16374
subst 16373 208 364 13542 16375
subst 16357 16358 16353 16372 16376
subst 16356 16354 16353 16377 16375
+ 11780 1
+ 11156 5
= 16380 1
+ 11156 1
= 16382 16368
spec 12957 127 12958
spec 16383 1 16384
subst 16381 16361 16353 16366 16385
= 16345 13
refl 789
law 16388
subst 16387 427 11780 11991 16389
subst 16346 16379 16353 16386 16390
subst 16346 16353 16354 16378 16391
subst 16352 208 5 6261 16392
subst 16346 150 17 16351 16393
mp 3131 16344 16394
intro 16395
mp 16343 1619 16396
intro 16397
gen 16398
mp 211 16339 16399
intro 16400
dne 16401
mp 3134 1619 16402
intro 16403
= 127 128
= 1 3546
refl 13500
law 16407
subst 16406 13500 17 13903 16408
subst 16405 0 1 4379 16409
subst 3801 25 5 1619 16410
mp 37 1619 16411
intro 16412
dne 16413
mp 3134 1619 16414
intro 16415
mp 207 16404 16416
intro 16417
dne 16418
mp 3134 1619 16419
intro 16420
gen 16421
mp 122 1619 16422
intro 16423
dne 16424
intro 16425
intro 16426
gen 16427
gen 16428
mp 226 16338 16429
intro 16430
imp 201 89
= 8 183
imp 16433 89
all 16434
imp 16435 89
imp 16432 16436
all 16437
imp 221 16438
all 16439
imp 112 89
imp 16441 1118
all 16442
ind 221
mp 112 1619 4308
intro 16445
dne 16446
intro 16447
gen 16448
mp 16443 16444 16449
spec 190 1 1619
spec 189 17 16451
spec 16001 1 1619
imp 759 4049
spec 190 17 1619
spec 16454 1 16455
mp 136 16456 1619
subst 4021 208 5 6261 16457
mp 3134 1619 16458
intro 16459
mp 416 16453 16460
mp 412 16452 16461
subst 15409 208 5 6261 16462
mp 3038 1619 16463
intro 16464
gen 16465
mp 211 16339 16466
intro 16467
dne 16468
mp 16436 1619 16469
intro 16470
spec 112 6 1619
subst 15343 0 1 4379 16472
mp 16436 1619 16473
intro 16474
mp 207 16471 16475
intro 16476
dne 16477
intro 16478
gen 16479
intro 16480
gen 16481
mp 16440 16450 16482
mp 222 16431 16483
intro 16484
imp 16292 89
= 6 208
imp 16487 89
all 16488
imp 16489 89
imp 16486 16490
imp 213 16491
all 16492
imp 4355 89
= 0 208
imp 16495 89
all 16496
imp 16497 89
imp 16494 16498
ind 213
mp 4355 1619 3166
intro 16501
dne 16502
intro 16503
mp 16499 16500 16504
= 208 208
spec 16488 1 1619
refl 208
law 16508
mp 16506 16507 16509
intro 16510
intro 16511
intro 16512
gen 16513
mp 16493 16505 16514
mp 214 16485 16515
intro 16516
mp 201 16324 1619
spec 125 1 1619
spec 124 5 16519
subst 258 5 1 1619 2698
mp 273 16520 16521
mp 219 16518 16522
mp 9020 9021 16523
intro 16524
intro 16525
gen 16526
gen 16527
mp 205 16517 16528
intro 16529
nz 1
law 16531
= 16290 4807
+ 1 6
= 16534 13528
= 6 0
imp 16535 16536
+ 1 183
= 16538 13
= 183 5
imp 16539 16540
all 16541
spec 46 208 1619
spec 16542 0 16543
spec 16537 5 16544
= 16305 1
= 1 13500
refl 4807
law 16548
subst 16547 4807 5 4809 16549
subst 13477 5 4807 16550 1619
+ 17 11174
= 16552 1
+ 17 364
= 16554 13487
spec 11261 51 11262
spec 16555 1 16556
subst 16553 12443 13474 13485 16557
= 16305 25
subst 16559 208 364 13542 16310
subst 16546 12442 13474 16558 16560
subst 16546 13474 7 13517 16561
subst 16546 7 4807 16551 16562
mp 16533 16545 16563
mp 16292 16532 16564
mp 89 1619 16565
intro 16566
gen 16567
mp 194 1619 16568
intro 16569
dne 16570
intro 16571
gen 16572
mp 197 16530 16573
intro 16574
spec 4086 1 1619
+ 427 5
= 16577 208
= 1 150
refl 25
law 16580
subst 16579 25 5 1619 16581
subst 258 5 25 16582 2698
= 16577 1
+ 51 42
s 25
s 150
= 1 16587
= 16587 1
+ 42 51
+ 5269 51
= 16591 1
+ 1 13478
spec 12444 17 12446
+ 1 13496
+ 5 11976
= 16596 8
refl 16595
law 16598
subst 16597 13496 13478 13898 16599
+ 5269 1
= 16601 11259
spec 22 17 10961
spec 16602 51 16603
subst 16592 16595 16593 16600 16604
subst 16592 16593 16585 16594 16605
s 42
= 1 16591
+ 42 0
s 16609
+ 5269 0
s 16611
= 16612 208
add0 42
law 16614
refl 16610
law 16616
subst 16613 16609 42 16615 16617
addS 42 0
law 16619
subst 16592 16610 16607 16618 16620
refl 16590
law 16622
subst 16608 16590 16607 16621 16623
= 16587 208
refl 16586
law 16626
subst 16625 25 42 5307 16627
subst 16589 16607 16590 16624 16628
subst 16589 16590 16585 16606 16629
subst 16588 16586 16585 16630 16627
+ 11780 5
= 16632 1
+ 51 150
= 16634 364
refl 13487
law 16636
subst 16635 25 42 5307 16637
= 16379 16361
spec 12957 17 12958
spec 16639 1 16640
subst 16633 13487 16585 16638 16641
= 16577 13
refl 184
law 16644
subst 16643 183 13478 13913 16645
subst 16584 13486 16585 16642 16646
subst 16584 16585 16586 16631 16647
subst 16578 25 5 16583 16648
mp 185 16576 16649
intro 16650
mp 4088 1619 16651
intro 16652
gen 16653
mp 122 1619 16654
intro 16655
dne 16656
intro 16657
gen 16658
gen 16659
mp 191 16575 16660
intro 16661
spec 145 1 1619
+ 128 5
= 16664 18
= 5773 128
= 5652 127
imp 16666 16667
= 8468 8
= 8467 5
imp 16669 16670
all 16671
spec 40 128 1619
spec 16672 17 16673
spec 16668 5 16674
+ 5652 17
= 16676 1
+ 1 5269
+ 148 5
= 1 16679
= 16679 1
+ 5571 5
= 16682 1
+ 5 5304
spec 32 127 11277
+ 17 5652
= 16686 25
refl 11259
law 16688
subst 16687 128 5304 16189 16689
+ 5571 1
+ 17 143
= 16691 16692
spec 10919 127 10920
spec 16693 1 16694
subst 16683 11259 16684 16690 16695
subst 16683 16684 16678 16685 16696
= 16679 13
refl 174
law 16699
subst 16698 150 5269 5596 16700
subst 16681 16601 16678 16697 16701
subst 16680 174 16678 16702 16700
+ 5304 5
+ 16112 17
= 16705 1
+ 1 150
+ 5 148
= 16708 8
refl 16707
law 16710
subst 16709 150 5269 5596 16711
+ 16112 1
= 16713 11426
spec 22 127 10961
spec 16714 5 16715
subst 16706 16707 16678 16712 16716
= 16676 42
refl 16664
law 16719
subst 16718 128 5304 16189 16720
subst 16677 16704 16678 16717 16721
subst 16677 16678 174 16703 16722
subst 16677 174 18 1619 16723
mp 16665 16675 16724
mp 129 16663 16725
intro 16726
mp 147 1619 16727
intro 16728
gen 16729
mp 177 1619 16730
intro 16731
dne 16732
intro 16733
gen 16734
gen 16735
gen 16736
mp 182 16662 16737
intro 16738
+ 2736 1
= 16740 161
imp 16741 89
all 16742
imp 16743 89
* 636 142
+ 16745 1
= 16746 2736
imp 16747 89
all 16748
imp 16749 89
+ 2474 1271
+ 2736 16751
= 16752 161
spec 16748 16751 1619
+ 1506 64
+ 16745 16755
= 16756 1104
= 1 10809
refl 599
law 16759
subst 16758 599 142 1619 16760
subst 1774 142 599 16761 4214
* 10809 5
+ 1506 16763
+ 16745 16764
* 10809 1
= 16765 16766
= 1 5652
refl 128
law 16769
subst 16768 128 17 1619 16770
subst 1146 17 128 16771 4415
= 16765 1
+ 2474 921
+ 1962 16774
+ 64 16775
* 599 128
* 10809 5652
= 1 16778
= 16778 1
+ 5 327
* 16781 5304
+ 17 636
* 16783 16112
= 16784 1
+ 64 2474
+ 1962 921
+ 16786 16787
+ 2244 1506
+ 984 2442
+ 16789 16790
= 16791 1
+ 2474 16787
+ 64 16793
+ 1506 16790
+ 2244 16795
= 16796 11656
+ 1506 10889
+ 984 12942
= 16798 16799
spec 13957 1962 13958
spec 16800 921 16801
refl 16794
law 16803
subst 16797 16793 16775 16802 16804
+ 16789 1
= 16806 16211
spec 11771 2474 11772
spec 16807 16787 16808
subst 16792 16794 16776 16805 16809
* 5 5304
* 327 5304
+ 16811 16812
* 17 16112
* 636 16112
+ 16814 16815
= 16816 1
+ 16786 16812
+ 16789 16815
= 16819 16806
= 16815 1
+ 1238 2736
+ 2592 16745
= 16823 1
+ 1962 2736
+ 984 16745
= 16826 10889
spec 11489 127 11490
refl 16825
law 16829
subst 16827 2736 921 16828 16830
+ 1 16745
= 16823 16832
refl 16822
law 16834
subst 16833 1238 1962 11491 16835
subst 16824 16825 16787 16831 16836
* 636 8
+ 2592 1758
= 16838 16839
spec 6068 1 6069
spec 16840 127 16841
subst 16821 16822 16787 16837 16842
refl 16818
law 16844
subst 16820 16812 16787 16843 16845
+ 1 16815
= 16816 16847
= 16814 1
+ 59 2474
+ 69 1506
= 16851 13785
refl 16850
law 16853
subst 16852 59 64 2163 16854
spec 11027 1 11028
spec 72 127 16856
subst 16849 16850 16786 16855 16857
refl 16813
law 16859
subst 16848 16811 16786 16858 16860
subst 16817 16818 16788 16846 16861
* 16783 1
+ 70 1758
= 16863 16864
* 150 1
+ 386 59
= 16866 16867
all 16868
spec 80 5 1619
spec 16869 327 16870
spec 16865 5304 16871
subst 16785 16813 16788 16862 16872
subst 16785 16788 16776 16810 16873
* 16781 128
* 16783 5652
= 16876 16863
refl 16875
law 16878
subst 16877 128 5304 16189 16879
* 1 5652
= 16778 16881
spec 5376 5 5377
refl 16777
law 16884
subst 16882 599 16781 16883 16885
subst 16780 16875 16782 16880 16886
subst 16780 16782 16776 16874 16887
subst 16779 16777 16776 16888 16885
+ 1962 2474
+ 64 16890
+ 921 16891
+ 984 1506
+ 2244 16893
+ 2442 16894
= 16895 1
+ 921 16890
+ 64 16897
+ 2442 16893
+ 2244 16899
= 16900 11656
= 16899 1
+ 921 2474
+ 1962 16903
+ 2442 1506
+ 984 16905
= 16906 10889
+ 2442 1
+ 1 2442
= 16908 16909
spec 15 921 1619
spec 16910 2474 16911
refl 16904
law 16913
subst 16907 16903 16774 16912 16914
+ 2442 10889
+ 984 16908
= 16916 16917
+ 2541 8
+ 2541 1
+ 5 16920
= 16919 16921
all 16922
spec 34 921 1619
spec 16923 1962 16924
spec 16918 2474 16925
subst 16902 16904 16775 16915 16926
refl 16898
law 16928
subst 16901 16897 16775 16927 16929
+ 2442 11656
+ 2244 16908
= 16931 16932
spec 16923 64 16924
spec 16933 16890 16934
subst 16896 16898 16776 16930 16935
* 599 1
+ 2474 16937
+ 921 16938
+ 2442 16764
= 16940 16908
= 16764 1
+ 64 1962
+ 2474 16943
+ 2244 984
+ 1506 16945
= 16946 1
+ 2474 1962
+ 64 16948
+ 1506 984
+ 2244 16950
= 16951 11656
spec 13786 1962 13787
refl 16949
law 16954
subst 16952 16948 16890 16953 16955
spec 16212 1962 16213
subst 16947 16949 16891 16956 16957
= 16764 12942
= 16763 1
* 16781 1
* 16783 5
= 16962 1
+ 59 1238
+ 69 2592
= 16965 1
+ 64 1238
+ 2244 2592
= 16968 11656
refl 16967
law 16970
subst 16969 1238 1962 11491 16971
= 16965 6037
refl 16964
law 16974
subst 16973 59 64 2163 16975
subst 16966 16967 16943 16972 16976
spec 16865 1 16871
subst 16963 16964 16943 16977 16978
= 16763 64
refl 16937
law 16981
subst 16980 599 16781 16883 16982
subst 16960 16961 16943 16979 16983
refl 16938
law 16985
subst 16959 16937 16943 16984 16986
subst 16942 16944 16891 16958 16987
refl 16939
law 16989
subst 16941 16938 16891 16988 16990
+ 1 16764
= 16765 16992
+ 2736 16938
refl 16994
law 16995
subst 16993 2736 921 16828 16996
subst 16773 16939 16892 16991 16997
subst 16773 16892 16776 16936 16998
subst 16773 16776 16777 16889 16999
subst 16767 128 17 16772 17000
subst 16757 599 142 16762 17001
mp 16753 16754 17002
intro 17003
mp 16750 1619 17004
intro 17005
gen 17006
mp 131 1619 17007
intro 17008
dne 17009
mp 16744 1619 17010
intro 17011
gen 17012
mp 146 1619 17013
intro 17014
dne 17015
intro 17016
intro 17017
gen 17018
gen 17019
gen 17020
gen 17021
mp 173 16739 17022
intro 17023
+ 327 127
+ 17025 1
= 17026 148
imp 17027 89
all 17028
imp 17029 89
+ 636 142
+ 17031 1
= 17032 17025
imp 17033 89
all 17034
imp 17035 89
+ 17025 8
= 17037 148
spec 17034 8 1619
+ 17031 18
= 17040 5304
+ 10809 1
= 17040 17042
= 17040 1
+ 127 327
+ 5 17045
+ 1 17046
+ 599 128
+ 10809 5652
= 1 17049
= 17049 1
+ 16781 5304
+ 16783 16112
= 17053 1
+ 1 17045
+ 5 17055
spec 32 17045 11277
+ 327 5304
+ 5 17058
+ 636 16112
+ 17 17060
= 17061 25
= 17060 1
+ 1 17025
+ 5 17031
= 17065 8
spec 5376 127 5377
refl 17064
law 17068
subst 17066 17025 17045 17067 17069
+ 643 8
+ 5 5505
= 17071 17072
all 17073
spec 34 327 1619
spec 17074 1 17075
spec 5260 127 17076
subst 17063 17064 17055 17070 17077
refl 17059
law 17079
subst 17062 17058 17055 17078 17080
+ 16783 1
+ 17 4071
= 17082 17083
spec 10919 327 10920
spec 17084 5304 17085
subst 17054 17059 17056 17081 17086
subst 17054 17056 17047 17057 17087
+ 16781 128
+ 16783 5652
= 17090 17082
refl 17089
law 17092
subst 17091 128 5304 16189 17093
+ 1 5652
= 17049 17095
refl 17048
law 17097
subst 17096 599 16781 16883 17098
subst 17051 17089 17052 17094 17099
subst 17051 17052 17047 17088 17100
subst 17050 17048 17047 17101 17098
+ 17045 13
+ 142 636
+ 17104 5716
= 17105 1
+ 1 16781
+ 127 17107
+ 5 16783
+ 142 17109
= 17110 1
+ 127 16781
+ 1 17112
+ 142 16783
+ 5 17114
= 17115 8
+ 142 25
= 17117 16692
spec 11417 5 11418
spec 17118 327 17119
refl 17113
law 17121
subst 17116 17112 17046 17120 17122
spec 11427 16781 11428
subst 17111 17113 17047 17123 17124
+ 327 13
+ 127 17126
+ 636 5716
+ 142 17128
= 17129 143
= 17128 1
+ 1 599
+ 5 10809
= 17133 8
refl 17132
law 17135
subst 17134 599 16781 16883 17136
spec 5260 5 17076
subst 17131 17132 17107 17137 17138
refl 17127
law 17140
subst 17130 17126 17107 17139 17141
+ 17104 1
+ 142 4071
= 17143 17144
= 5784 11414
all 17146
spec 23 127 1619
spec 17147 327 17148
spec 17145 13 17149
subst 17106 17127 17108 17142 17150
subst 17106 17108 17047 17125 17151
+ 17045 8
+ 17104 18
= 17154 17143
refl 17153
law 17156
subst 17155 8 13 5738 17157
+ 1 18
= 17040 17159
refl 17037
law 17161
subst 17160 17025 17045 17067 17162
subst 17044 17153 17103 17158 17163
subst 17044 17103 17047 17152 17164
subst 17044 17047 17048 17102 17165
subst 17043 128 17 16772 17166
subst 17041 599 142 16762 17167
mp 17038 17039 17168
intro 17169
mp 17036 1619 17170
intro 17171
gen 17172
mp 131 1619 17173
intro 17174
dne 17175
mp 17030 1619 17176
intro 17177
gen 17178
mp 146 1619 17179
intro 17180
dne 17181
intro 17182
intro 17183
gen 17184
gen 17185
gen 17186
gen 17187
mp 160 17024 17188
intro 17189
= 11425 17
spec 4068 8 1619
+ 327 18
= 17193 1
= 17193 13
= 1 8467
subst 17196 5652 127 1619 8609
refl 127
law 17198
subst 1670 127 5652 17197 17199
+ 1 16112
+ 8467 5
= 1 17202
= 17202 1
+ 8785 5
= 17205 1
+ 5 4200
spec 32 142 11277
+ 17 599
= 17209 25
spec 5014 1 5015
refl 11426
law 17212
subst 17210 143 4200 17211 17213
+ 8785 1
+ 17 4066
= 17215 17216
spec 10919 142 10920
spec 17217 1 17218
subst 17206 11426 17207 17214 17219
subst 17206 17207 17201 17208 17220
= 17202 13
spec 5014 5 5015
refl 5773
law 17224
subst 17222 5652 16112 17223 17225
subst 17204 16713 17201 17221 17226
subst 17203 5773 17201 17227 17225
+ 142 13
+ 327 5716
= 17230 1
+ 5 8467
= 17232 8
refl 17095
law 17234
subst 17233 5652 16112 17223 17235
spec 5261 1 5262
spec 11416 5 17237
subst 17231 17095 17201 17236 17238
= 17193 4066
refl 11425
law 17241
subst 17240 8 13 5738 17242
subst 17194 17229 17201 17239 17243
subst 17194 17201 5773 17228 17244
subst 17195 5652 127 17200 17245
subst 17194 128 17 16772 17246
mp 17191 17192 17247
intro 17248
mp 4070 1619 17249
intro 17250
gen 17251
mp 131 1619 17252
intro 17253
dne 17254
mp 10490 1619 17255
intro 17256
gen 17257
mp 131 1619 17258
intro 17259
dne 17260
intro 17261
intro 17262
gen 17263
gen 17264
gen 17265
mp 141 17190 17266
intro 17267
= 4807 1
spec 121 0 1619
= 13500 1
subst 17271 5 1 1619 4809
mp 17269 17270 17272
intro 17273
intro 17274
gen 17275
gen 17276
mp 126 17268 17277
intro 17278
= 13523 208
spec 115 51 1619
= 1 6
subst 17282 208 364 13542 16509
subst 13527 364 208 17283 13525
mp 17280 17281 17284
intro 17285
gen 17286
mp 118 17279 17287
intro 17288
spec 110 1 1619
mp 3 17290 3750
intro 17291
gen 17292
mp 113 17289 17293
intro 17294
= 13528 1
spec 105 0 1619
mp 17296 17297 13532
intro 17298
gen 17299
mp 108 17295 17300
intro 17301
* 1 0
= 17303 0
spec 100 0 1619
mul0 1
law 17306
mp 17304 17305 17307
intro 17308
gen 17309
mp 103 17302 17310
intro 17311
spec 95 1 1619
mp 56 17313 11552
intro 17314
gen 17315
mp 98 17312 17316
intro 17317
spec 90 51 1619
mp 53 17319 11072
intro 17320
gen 17321
mp 93 17318 17322
intro 17323
* 69 208
* 17 236
= 17325 17326
imp 84 17327
all 17328
* 59 0
* 5 17303
= 17330 17331
ind 84
* 69 0
= 17334 1
= 3535 70
= 1 4357
refl 17303
law 17338
subst 17337 17303 0 17307 17339
refl 4357
law 17341
subst 17336 0 17303 17340 17342
= 1 3535
mul0 5
law 17345
subst 17344 4357 0 17346 17342
subst 3157 4357 17331 17343 17347
mul0 59
law 17349
subst 17335 0 17331 17348 17350
mp 17332 17333 17351
* 477 6
= 17353 1
+ 82 69
* 477 5
+ 17356 477
= 17357 1
+ 83 69
+ 14198 477
= 17360 1
+ 59 5
* 17 17362
+ 69 17
* 127 17364
= 17365 386
= 1 16086
mulS 5 1
law 17368
refl 236
law 17370
subst 17367 236 17362 17369 17371
refl 17363
law 17373
subst 17366 17362 236 17372 17374
= 1 17365
* 127 1131
+ 14198 386
= 17377 17378
spec 11837 59 11838
spec 17379 5 17380
subst 17376 17363 17359 17381 17374
subst 17361 17363 17326 17375 17382
= 17357 13286
refl 17355
law 17385
subst 17384 82 83 1619 17386
subst 17358 17359 17326 17383 17387
mulS 69 1
law 17389
subst 17354 17355 17326 17388 17390
intro 17391
gen 17392
mp 17329 17352 17393
gen 17394
gen 17395
mp 87 17324 17396
intro 17397
* 5748 5
= 17399 1
* 1 18
* 5 5748
= 17402 1
+ 2160 64
+ 2474 2244
= 17405 1
+ 70 64
+ 163 2244
= 17408 3495
spec 66 1 1619
spec 65 5 17410
refl 17407
law 17412
subst 17409 64 59 17411 17413
= 17405 16165
spec 65 17 17410
refl 17404
law 17417
subst 17415 2160 70 17416 17418
subst 17406 17407 77 17414 17419
* 5 128
+ 2474 59
= 17421 17422
spec 73 17 11064
spec 17423 5 17424
subst 17403 17404 77 17420 17425
* 5748 1
* 1 5748
= 17427 17428
spec 66 18 1619
spec 17429 1 17430
subst 17400 17401 77 17426 17431
gen 17432
gen 17433
gen 17434
mp 81 17398 17435
intro 17436
* 17 16290
+ 69 235
= 17438 17439
imp 72 17440
all 17441
* 5 13528
+ 59 4357
= 17443 17444
ind 72
* 17 4807
= 17447 1
= 69 1
+ 59 0
+ 69 0
= 17451 1131
refl 17450
law 17453
subst 17452 0 4357 17347 17454
= 1 17451
add0 59
law 17457
subst 17456 17450 59 17458 17454
subst 17449 17450 17444 17455 17459
= 17447 70
refl 17443
law 17462
subst 17461 13528 1 13532 17463
subst 17448 59 17444 17460 17464
mp 17445 17446 17465
* 127 16305
= 17467 1
* 17 9
* 127 16303
= 17470 1
+ 68 17
* 127 18
+ 17473 127
= 17474 1
+ 71 17
+ 477 163
+ 17477 127
= 17478 1
+ 70 17
+ 69 17480
+ 163 127
+ 477 17482
= 17483 1334
mulS 17 1
law 17485
subst 16007 235 17480 17486 16009
refl 17481
law 17488
subst 17484 17480 235 17487 17489
+ 17477 1
+ 477 3495
= 17491 17492
+ 3804 1
+ 1365 8
= 17494 17495
all 17496
spec 23 69 1619
spec 17497 70 17498
spec 17493 17 17499
subst 17479 17481 17439 17490 17500
= 17474 5304
refl 17472
law 17503
subst 17502 68 71 1619 17504
subst 17475 17476 17439 17501 17505
mulS 17 8
law 17507
subst 17471 17472 17439 17506 17508
= 17467 386
refl 17438
law 17511
subst 17510 16290 9 16308 17512
subst 17468 17469 17439 17509 17513
intro 17514
gen 17515
mp 17442 17466 17516
gen 17517
gen 17518
mp 75 17437 17519
intro 17520
= 236 15051
imp 65 17522
all 17523
= 17303 48
ind 65
= 4357 1
subst 7156 48 0 7155 7158
subst 17527 0 48 17528 17307
mp 17525 17526 17529
= 16086 1
= 17364 1
+ 64 5
* 6 17
= 1 17534
spec 62 1 1619
spec 61 5 17536
refl 15051
law 17538
subst 17535 15051 17533 17537 17539
= 17364 42
refl 17362
law 17542
subst 17541 59 64 1619 17543
subst 17532 17533 15051 17540 17544
subst 17531 17362 15051 17545 17369
intro 17546
gen 17547
mp 17524 17530 17548
gen 17549
mp 67 17521 17550
intro 17551
* 6 208
+ 236 208
= 17553 17554
imp 61 17555
all 17556
+ 17303 0
= 15169 17558
ind 61
= 15173 1
+ 4357 0
= 1 17562
add0 17303
law 17564
refl 17558
law 17566
subst 17563 17558 17303 17565 17567
subst 3157 17303 17558 17568 17340
subst 17561 0 17558 17569 15177
mp 17559 17560 17570
* 183 6
= 17572 1
+ 4101 183
= 17574 1
+ 60 6
+ 69 5
+ 17577 183
= 17578 1
+ 60 5
s 17580
+ 17577 17
s 17582
= 17583 1
+ 17362 1
s 17585
+ 17364 5
s 17587
= 17588 1
+ 17362 208
+ 17364 6
= 17591 16534
refl 17590
law 17593
subst 17592 17362 236 17372 17594
= 1 17591
addS 17362 1
law 17597
subst 17596 17590 17586 17598 17594
subst 17589 17590 17554 17595 17599
= 17583 208
+ 17577 1
+ 1131 5
= 17602 17603
+ 569 1
+ 1334 5
= 17605 17606
all 17607
spec 29 59 1619
spec 17608 1 17609
spec 17604 5 17610
refl 17581
law 17612
subst 17601 17580 17585 17611 17613
subst 17584 17586 17554 17600 17614
addS 60 5
law 17616
subst 17579 17581 17554 17615 17617
= 17574 16538
subst 17619 58 60 1619 15297
subst 17575 17576 17554 17618 17620
mulS 6 1
law 17622
subst 17573 15295 17554 17621 17623
intro 17624
gen 17625
mp 17557 17571 17626
gen 17627
mp 63 17552 17628
intro 17629
* 51 208
= 17631 208
imp 56 17632
all 17633
* 51 0
= 17635 0
ind 56
mul0 51
law 17638
mp 17636 17637 17639
* 51 6
= 17641 1
+ 55 51
+ 293 51
= 17644 1
+ 55 0
s 17646
+ 293 0
s 17648
= 17649 1
s 55
= 294 208
refl 17651
law 17653
subst 17652 55 1 1619 17654
= 17649 208
add0 55
law 17657
refl 17647
law 17659
subst 17656 17646 55 17658 17660
subst 17650 17651 208 17655 17661
addS 55 0
law 17663
subst 17645 17647 208 17662 17664
mulS 51 1
law 17666
subst 17642 17643 208 17665 17667
intro 17668
gen 17669
mp 17634 17640 17670
mp 57 17630 17671
intro 17672
= 11011 1
+ 17303 1
+ 4357 5
= 17676 1
= 17676 13
refl 17675
law 17679
subst 17678 17303 0 17307 17680
subst 17677 2 1 3750 17681
mulS 1 0
law 17683
subst 17674 17675 1 17682 17684
gen 17685
mp 54 17673 17686
intro 17687
* 0 208
= 17689 0
imp 49 17690
all 17691
* 0 0
= 17693 0
ind 49
mul0 0
law 17696
mp 17694 17695 17697
* 0 6
= 17699 1
+ 48 0
+ 3753 0
= 17702 1
add0 48
law 17704
subst 17703 48 0 1619 17705
mulS 0 1
law 17707
subst 17700 17701 0 17706 17708
intro 17709
gen 17710
mp 17692 17698 17711
mp 50 17688 17712
intro 17713
= 128 25
imp 17715 9826
= 143 8
imp 17717 3823
all 17718
spec 40 17 1619
spec 17719 5 17720
spec 17716 1 17721
= 150 1
= 5269 1
spec 14 5 13524
subst 17724 13 8 17725 1619
subst 17723 42 8 17726 5307
mp 36 17722 17727
intro 17728
gen 17729
gen 17730
gen 17731
mp 47 17714 17732
intro 17733
+ 17 208
= 17735 16290
imp 17736 37
imp 38 17737
all 17738
= 4807 13528
imp 17740 119
ind 38
subst 17271 13528 1 13532 1619
subst 1381 4807 1 17743 16550
intro 17744
mp 17741 17742 17745
= 16586 9
inj 25 8
law 17748
+ 127 6
= 17750 1
subst 17751 16290 9 16308 1619
= 1 17750
addS 17 1
law 17754
refl 17735
law 17756
subst 17753 17735 16586 17755 17757
subst 16589 17735 9 17752 17758
mp 17747 17749 17759
mp 36 1619 17760
intro 17761
intro 17762
gen 17763
mp 17739 17746 17764
gen 17765
gen 17766
mp 41 17734 17767
intro 17768
+ 127 18
= 17770 1
+ 5748 5
= 17772 1
+ 5716 1
+ 5838 1
= 17775 11683
spec 10919 17 10920
spec 17776 1 17777
= 17772 13
spec 5305 5 5306
refl 19
law 17781
subst 17779 18 5716 17780 17782
subst 17773 17774 31 17778 17783
= 1 17772
+ 5748 1
= 17786 11682
spec 11706 5 11707
spec 17787 1 17788
subst 17785 19 20 17789 17782
subst 17771 19 31 17784 17790
gen 17791
gen 17792
gen 17793
mp 35 17769 17794
intro 17795
+ 17 13
+ 150 17
= 1 17798
spec 11706 1 11707
spec 10918 5 17800
refl 26
law 17802
subst 17799 26 17797 17801 17803
= 17770 128
refl 20
law 17806
subst 17805 8 13 5738 17807
subst 17771 17797 26 17804 17808
subst 17773 20 26 17809 17789
gen 17810
gen 17811
gen 17812
mp 30 17796 17813
intro 17814
+ 18 208
+ 17 16290
= 17816 17817
imp 21 17818
all 17819
+ 8 0
+ 5 13528
= 17821 17822
ind 21
+ 18 0
= 17825 1
= 18 25
= 1 4807
refl 13528
law 17829
subst 17828 13528 1 13532 17830
refl 8
law 17832
subst 17827 1 13528 17831 17833
add0 8
law 17835
subst 17826 8 17822 17834 17836
mp 17823 17824 17837
+ 5748 6
= 17839 1
s 19
s 17772
= 17842 1
s 20
s 17770
= 17845 1
+ 17 9
+ 127 16303
= 17848 128
refl 17847
law 17850
subst 17849 9 16290 16311 17851
= 1 17848
addS 17 8
law 17854
subst 17853 17847 17844 17855 17851
subst 17846 17847 17817 17852 17856
= 17842 208
refl 17841
law 17859
subst 17858 19 20 1619 17860
subst 17843 17844 17817 17857 17861
addS 18 1
law 17863
subst 17840 17841 17817 17862 17864
intro 17865
gen 17866
mp 17820 17838 17867
gen 17868
gen 17869
mp 24 17815 17870
intro 17871
= 16290 13469
imp 14 17873
all 17874
= 13528 2
ind 14
= 1 5774
refl 2
law 17879
subst 17878 2 1 3750 17880
subst 17269 1 2 17881 13532
mp 17876 17877 17882
s 13
= 1 13472
spec 11 1 1619
spec 10 5 17886
subst 17885 13469 17884 17887 13544
= 16303 208
refl 9
law 17890
subst 17889 8 13 1619 17891
subst 16304 17884 13469 17888 17892
subst 16546 9 13469 17893 16308
intro 17894
gen 17895
mp 17875 17883 17896
gen 17897
mp 16 17872 17898
intro 17899
+ 6 208
s 16290
= 17901 17902
imp 10 17903
all 17904
+ 208 0
= 17906 13529
ind 10
+ 6 0
= 17909 1
subst 16487 1 13528 17831 16509
add0 208
law 17912
subst 17910 208 13529 17911 17913
mp 17907 17908 17914
+ 183 6
= 17916 1
s 7
s 13475
= 17919 1
s 9
s 16303
= 17922 208
refl 17921
law 17924
subst 17923 9 16290 16311 17925
= 17919 208
refl 17918
law 17928
subst 17927 7 9 1619 17929
subst 17920 17921 17902 17926 17930
addS 6 1
law 17932
subst 17917 17918 17902 17931 17933
intro 17934
gen 17935
mp 17905 17915 17936
gen 17937
mp 12 17900 17938
intro 17939
+ 0 208
= 17941 208
imp 3 17942
all 17943
+ 0 0
= 17945 0
ind 3
add0 0
law 17948
mp 17946 17947 17949
+ 0 6
= 17951 1
s 2
s 5774
= 17954 208
refl 17953
law 17956
subst 17955 2 1 1619 17957
addS 0 1
law 17959
subst 17952 17953 208 17958 17960
intro 17961
gen 17962
mp 17944 17950 17963
mp 4 17940 17964"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 1 result6
    (link Peanis.Theory.pa target part6.rest 5 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 6 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1)))) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False))) → (n1 = n2))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n1))))) → (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n2)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n2))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n1 * n4) = n3)))) → (n1 = n2))))))) :=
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
