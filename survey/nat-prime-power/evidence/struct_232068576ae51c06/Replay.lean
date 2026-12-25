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
v n4
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n5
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
v n3
= 4 27
imp 28 7
all 29
imp 30 7
= 12 5
imp 32 7
all 33
imp 34 7
= 3 27
imp 19 36
imp 35 37
all 38
imp 39 7
imp 31 40
imp 41 7
= 11 0
imp 43 7
= 3 0
imp 45 7
* 1 11
s 47
= 4 48
imp 49 7
all 50
imp 51 7
v n2
* 3 48
+ 54 1
= 53 55
imp 56 7
all 57
imp 58 7
imp 59 7
imp 52 60
imp 61 7
s 53
+ 63 3
v n8
= 64 65
imp 66 7
all 67
imp 68 7
s 11
+ 70 3
* 63 27
s 72
= 71 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 11
= 5 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
v n10
* 11 87
s 88
+ 89 3
s 63
* 91 27
s 92
= 90 93
imp 94 7
all 95
imp 96 7
* 3 93
+ 98 88
= 5 99
imp 100 7
all 101
imp 102 7
imp 103 7
imp 97 104
imp 105 7
imp 86 106
imp 69 107
all 108
all 109
s 5
+ 111 3
v n6
s 113
* 114 11
s 115
= 112 116
imp 117 7
all 118
imp 119 7
* 3 116
+ 121 5
= 53 122
imp 123 7
all 124
imp 125 7
imp 126 7
imp 120 127
imp 128 7
imp 129 7
imp 110 130
imp 131 7
imp 132 7
imp 62 133
imp 134 7
imp 135 7
all 136
imp 137 7
imp 138 7
all 139
imp 140 7
v n7
= 64 142
imp 143 7
all 144
imp 145 7
v n9
* 11 147
s 148
+ 149 3
= 150 93
imp 151 7
all 152
imp 153 7
+ 98 148
= 5 155
imp 156 7
all 157
imp 158 7
imp 159 7
imp 154 160
imp 161 7
imp 86 162
imp 146 163
all 164
all 165
s 27
+ 167 3
s 13
* 169 11
s 170
= 168 171
imp 172 7
all 173
imp 174 7
* 3 171
+ 176 27
= 53 177
imp 178 7
all 179
imp 180 7
imp 181 7
imp 175 182
imp 183 7
imp 184 7
imp 166 185
imp 186 7
imp 187 7
imp 62 188
imp 189 7
imp 190 7
all 191
imp 192 7
imp 193 7
all 194
imp 195 7
= 11 3
imp 196 197
imp 141 198
all 199
all 200
= 27 53
imp 197 7
imp 202 203
imp 204 7
imp 201 205
imp 46 206
imp 44 207
imp 42 208
imp 26 209
all 210
all 211
all 212
all 213"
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
* 5 599
s 924
+ 925 1
= 926 288
imp 927 89
all 928
imp 929 89
+ 293 924
= 142 931
imp 932 89
all 933
imp 934 89
imp 935 89
imp 930 936
imp 937 89
imp 281 938
imp 266 939
all 940
all 941
= 752 249
imp 943 89
all 944
imp 945 89
+ 254 127
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 946 952
imp 953 89
imp 954 89
imp 942 955
imp 956 89
imp 957 89
imp 262 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
= 1 51
imp 966 967
all 968
all 969
= 752 889
imp 971 89
all 972
imp 973 89
+ 894 127
= 17 975
imp 976 89
all 977
imp 978 89
imp 979 89
imp 974 980
imp 981 89
imp 982 89
imp 883 983
imp 984 89
imp 985 89
imp 262 986
imp 987 89
imp 988 89
all 989
imp 990 89
imp 991 89
all 992
imp 993 89
= 184 606
imp 995 89
all 996
imp 997 89
* 5 777
s 999
+ 1000 1
= 1001 288
imp 1002 89
all 1003
imp 1004 89
+ 293 999
= 142 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1012 89
imp 281 1013
imp 998 1014
all 1015
all 1016
* 650 5
s 1018
= 752 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 127
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
imp 1032 89
imp 1017 1033
imp 1034 89
imp 1035 89
imp 262 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
* 1 127
= 5 1045
imp 1046 89
imp 1044 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 994 1052
all 1053
all 1054
all 1055
= 649 1019
imp 1057 89
all 1058
imp 1059 89
+ 1024 142
= 17 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 1068 89
imp 1017 1069
imp 1070 89
imp 1071 89
imp 262 1072
imp 1073 89
imp 1074 89
all 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1044 119
imp 1080 1081
all 1082
all 1083
all 1084
all 1085
* 5 810
s 1087
+ 1088 1
= 1089 288
imp 1090 89
all 1091
imp 1092 89
+ 293 1087
= 142 1094
imp 1095 89
all 1096
imp 1097 89
imp 1098 89
imp 1093 1099
imp 1100 89
imp 281 1101
imp 770 1102
all 1103
all 1104
imp 1105 864
imp 1106 89
imp 1107 89
imp 262 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
+ 777 599
= 184 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 1102
all 1122
all 1123
* 282 127
s 1125
+ 1126 1
+ 599 142
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1125
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1124 1145
imp 1146 89
imp 1147 89
imp 262 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1116 1156
all 1157
all 1158
imp 875 1159
all 1160
all 1161
all 1162
= 184 777
imp 1164 89
all 1165
imp 1166 89
imp 1167 1102
all 1168
all 1169
* 876 5
s 1171
= 649 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 142
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1170 1186
imp 1187 89
imp 1188 89
imp 262 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 998 1102
all 1198
all 1199
imp 1200 1033
imp 1201 89
imp 1202 89
imp 262 1203
imp 1204 89
imp 1205 89
all 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
= 70 5
imp 1212 89
all 1213
imp 1214 89
imp 1211 1215
imp 1197 1216
imp 147 1217
all 1218
all 1219
all 1220
all 1221
all 1222
= 184 51
imp 1224 89
all 1225
imp 1226 89
imp 1227 302
all 1228
all 1229
* 246 5
s 1231
= 752 1232
imp 1233 89
all 1234
imp 1235 89
* 1 1232
+ 1237 127
= 17 1238
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
imp 1236 1243
imp 1244 89
imp 1245 89
imp 1230 1246
imp 1247 89
imp 1248 89
imp 262 1249
imp 1250 89
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
all 1255
imp 1256 89
all 1257
= 247 17
imp 1259 89
all 1260
imp 1261 89
imp 967 89
= 1 17
imp 1263 1264
imp 503 1265
all 1266
imp 1267 89
imp 1262 1268
imp 1269 89
= 247 5
imp 1271 89
all 1272
imp 1273 89
= 1 5
imp 1263 1275
imp 371 1276
all 1277
imp 1278 89
imp 1274 1279
imp 1280 89
imp 1215 119
imp 119 1215
imp 1283 89
imp 1282 1284
imp 1285 89
imp 1281 1286
imp 1270 1287
all 1288
all 1289
imp 207 123
imp 1215 1291
all 1292
all 1293
= 48 5
imp 1295 89
all 1296
imp 1297 89
imp 1298 206
all 1299
imp 371 119
imp 1215 1301
all 1302
all 1303
= 59 51
imp 1305 89
all 1306
imp 1307 89
imp 1308 967
all 1309
imp 1308 89
imp 1281 1311
all 1312
imp 231 89
all 1314
imp 1315 89
imp 1316 206
all 1317
imp 371 371
imp 102 1319
all 1320
imp 1321 89
imp 92 1322
imp 1323 89
imp 1324 89
imp 102 1325
imp 1326 89
all 1327
+ 69 1
= 1329 127
imp 1330 89
imp 510 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
imp 332 1339
all 1340
all 1341
= 17 0
= 1 127
imp 1343 1344
+ 341 5
= 1346 142
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 510 1351
imp 1352 89
imp 580 1353
imp 1354 89
imp 1345 1355
imp 1356 89
imp 1333 1357
all 1358
all 1359
all 1360
all 1361
= 5 0
imp 1363 1264
+ 70 5
= 1365 127
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
imp 466 1370
imp 1371 89
imp 328 1372
imp 1373 89
imp 1364 1374
imp 1375 89
imp 1376 89
all 1377
imp 1378 89
all 1379
all 1380
imp 503 371
imp 584 1382
all 1383
imp 1384 89
imp 371 1385
imp 1386 89
imp 1387 89
imp 503 1388
imp 1389 89
imp 584 371
imp 503 1391
all 1392
imp 1393 89
imp 503 1394
imp 1395 89
imp 1396 89
imp 371 1397
imp 1398 89
imp 1390 1399
all 1400
all 1401
all 1402
= 341 18
imp 1404 89
all 1405
imp 1406 89
= 341 5
imp 1408 89
all 1409
imp 1410 89
imp 1407 1411
imp 345 1412
all 1413
all 1414
all 1415
imp 1407 345
imp 1411 1417
all 1418
all 1419
all 1420
+ 17 163
+ 0 341
= 1422 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
all 1428
imp 1429 89
imp 1430 1215
all 1431
all 1432
* 282 5
+ 142 1434
* 282 1
+ 127 1436
= 1435 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
+ 127 1434
+ 17 1436
= 1445 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
= 1435 1446
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
all 1458
imp 1459 89
imp 1453 1460
imp 1444 1461
all 1462
all 1463
all 1464
all 1465
* 142 5
+ 127 1467
* 142 1
+ 17 1469
= 1468 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
+ 17 1467
+ 127 1469
= 1478 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1477 1486
all 1487
all 1488
all 1489
= 1469 127
imp 1491 89
all 1492
imp 1493 89
imp 1477 1453
imp 1494 1495
all 1496
all 1497
all 1498
all 1499
imp 1215 1430
all 1501
all 1502
imp 455 371
imp 584 1504
all 1505
imp 1506 89
imp 584 1507
imp 1508 89
imp 1509 89
imp 503 1510
imp 1511 89
imp 503 1504
all 1513
imp 1514 89
imp 584 1515
imp 1516 89
imp 1517 89
imp 371 1518
imp 1519 89
imp 1512 1520
imp 1444 1521
all 1522
all 1523
all 1524
all 1525
imp 1343 1363
= 7 142
imp 1528 89
all 1529
imp 1530 89
+ 436 1
= 1532 142
imp 1533 89
imp 1531 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 580 1539
imp 1540 89
imp 1527 1541
imp 1542 89
imp 1333 1543
all 1544
all 1545
all 1546
all 1547
imp 1363 206
imp 328 1336
imp 1550 89
imp 1549 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
all 1556
all 1557
= 752 282
imp 1559 89
all 1560
imp 1561 89
* 142 127
+ 1563 17
= 1564 282
imp 1565 89
imp 1562 1566
imp 1567 89
= 7 282
imp 1569 89
all 1570
imp 1571 89
+ 1467 1
= 1573 282
imp 1574 89
imp 1572 1575
imp 1576 89
= 127 5
= 17 1
imp 1579 89
imp 1578 1580
imp 1581 89
imp 1577 1582
imp 1568 1583
all 1584
all 1585
all 1586
all 1587
all 1588
all 1589
imp 1357 1333
imp 1543 1591
imp 580 1592
all 1593
all 1594
all 1595
all 1596
imp 1357 1330
imp 1543 1598
all 1599
all 1600
all 1601
all 1602
+ 142 341
= 1422 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1376 1611
all 1612
all 1613
all 1614
= 127 0
= 5 17
imp 1616 1617
= 184 142
imp 1619 89
all 1620
imp 1621 89
+ 1469 17
= 1623 127
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1622 1628
imp 1629 89
imp 447 1630
imp 1631 89
imp 1618 1632
imp 1633 89
imp 455 1391
all 1635
imp 1636 89
imp 503 1637
imp 1638 89
imp 1639 89
imp 584 1640
imp 1641 89
imp 1520 1642
imp 1634 1643
all 1644
all 1645
all 1646
all 1647
imp 1390 89
all 1649
imp 1650 89
imp 462 1651
all 1652
all 1653
all 1654
all 1651
all 1656
imp 1215 1411
imp 345 1658
all 1659
all 1660
all 1661
* 436 1
= 1663 163
imp 1664 89
all 1665
imp 1666 89
imp 1215 1667
all 1668
all 1669
all 1670
imp 1343 89
imp 1667 1215
imp 1672 1673
all 1674
all 1675
all 1676
= 341 282
imp 1678 89
all 1679
imp 1680 89
= 341 142
imp 1682 89
all 1683
imp 1684 89
= 59 599
imp 1686 89
all 1687
imp 1688 89
imp 455 584
imp 1689 1690
all 1691
imp 1692 89
imp 1685 1693
imp 1694 89
imp 1695 89
imp 1681 1696
imp 1697 89
* 17 282
= 59 1699
imp 1700 89
all 1701
imp 1702 89
* 17 142
= 59 1704
imp 1705 89
all 1706
imp 1707 89
* 17 127
= 59 1709
imp 1710 89
all 1711
imp 1712 89
imp 1708 1713
imp 1703 1714
imp 1698 1715
all 1716
all 1717
all 1718
all 1719
all 1720
all 1283
all 1722
imp 371 967
imp 503 1724
all 1725
= 55 17
imp 1727 89
all 1728
imp 1729 89
imp 371 1308
imp 503 1731
all 1732
imp 1733 89
imp 97 1734
imp 1735 89
imp 1736 89
imp 1730 1737
imp 1738 89
imp 1726 1739
all 1740
all 1741
imp 503 967
imp 371 1743
all 1744
= 59 436
imp 1746 89
all 1747
imp 1748 89
imp 1749 503
imp 503 1749
imp 1751 89
imp 1750 1752
imp 1753 89
imp 1745 1754
all 1755
all 1756
all 1757
imp 584 967
imp 371 1759
all 1760
imp 1749 371
imp 371 1749
imp 1763 89
imp 1762 1764
imp 1765 89
imp 1761 1766
all 1767
all 1768
all 1769
= 247 127
imp 1771 89
all 1772
imp 1773 89
imp 1263 1344
imp 584 1775
all 1776
imp 1777 89
imp 1774 1778
imp 1779 89
imp 345 89
imp 1781 1411
imp 349 1782
imp 1782 349
imp 1784 89
imp 1783 1785
imp 1786 89
imp 1780 1787
all 1788
all 1789
all 1790
= 1469 5
imp 1792 89
all 1793
imp 1794 89
imp 1795 1494
imp 875 1796
all 1797
all 1798
imp 1270 1799
all 1800
all 1801
imp 201 89
imp 1803 219
all 1804
all 1805
= 649 127
imp 1807 89
all 1808
imp 1809 89
s 161
+ 1811 1
= 1812 163
imp 1813 89
all 1814
imp 1815 89
imp 123 1816
imp 328 1817
imp 1810 1818
all 1819
all 1820
all 1821
all 1822
imp 875 332
all 1824
all 1825
imp 332 1826
all 1827
= 319 282
imp 1829 89
all 1830
imp 1831 89
imp 1211 123
imp 1197 1833
imp 147 1834
imp 1832 1835
all 1836
all 1837
all 1838
all 1839
all 1840
= 247 282
imp 1842 89
all 1843
imp 1844 89
imp 1211 201
imp 1197 1846
imp 1810 1847
imp 1845 1848
all 1849
all 1850
all 1851
all 1852
all 1853
= 127 17
imp 119 1855
imp 1211 1856
imp 1197 1857
imp 1845 1858
all 1859
all 1860
all 1861
all 1862
all 1863
imp 1211 89
all 1865
v n10
* 5 1867
s 1868
+ 1869 1
= 1870 288
imp 1871 89
all 1872
imp 1873 89
+ 293 1868
= 142 1875
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
imp 1874 1880
imp 1881 89
imp 281 1882
imp 770 1883
all 1884
all 1885
imp 1886 864
imp 1887 89
imp 1888 89
imp 262 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
hyp
spec 922 127 1901
spec 1900 5 1902
= 142 127
imp 37 89
imp 1904 1905
imp 1906 89
= 282 142
imp 1855 89
imp 1908 1909
imp 1910 89
mp 1908 1901 1901
imp 998 1883
all 1913
all 1914
imp 1915 1033
imp 1916 89
imp 1917 89
imp 262 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1167 1883
all 1927
all 1928
imp 1929 1186
imp 1930 89
imp 1931 89
imp 262 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
= 247 599
imp 1941 89
all 1942
imp 1943 89
= 247 606
imp 1945 89
all 1946
imp 1947 89
= 184 810
imp 1949 89
all 1950
imp 1951 89
v n11
* 5 1953
s 1954
+ 1955 1
= 1956 288
imp 1957 89
all 1958
imp 1959 89
+ 293 1954
= 142 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 281 1968
imp 1952 1969
all 1970
all 1971
+ 650 1
s 606
* 1974 5
s 1975
= 1973 1976
imp 1977 89
all 1978
imp 1979 89
* 1 1976
+ 1981 282
= 17 1982
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
imp 1980 1987
imp 1988 89
imp 1989 89
imp 1972 1990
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
imp 1167 1969
all 2002
all 2003
= 752 1172
imp 2005 89
all 2006
imp 2007 89
+ 1177 127
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2008 2014
imp 2015 89
imp 2016 89
imp 2004 2017
imp 2018 89
imp 2019 89
imp 262 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 1579 1904
imp 2028 2029
imp 2001 2030
imp 1948 2031
= 247 777
imp 2033 89
all 2034
imp 2035 89
= 184 1867
imp 2037 89
all 2038
imp 2039 89
v n12
* 5 2041
s 2042
+ 2043 1
= 2044 288
imp 2045 89
all 2046
imp 2047 89
+ 293 2042
= 142 2049
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
imp 2048 2054
imp 2055 89
imp 281 2056
imp 2040 2057
all 2058
all 2059
s 777
* 2061 5
s 2062
= 649 2063
imp 2064 89
all 2065
imp 2066 89
* 1 2063
+ 2068 142
= 17 2069
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2067 2074
imp 2075 89
imp 2076 89
imp 2060 2077
imp 2078 89
imp 2079 89
imp 262 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 1952 2057
all 2089
all 2090
= 752 1976
imp 2092 89
all 2093
imp 2094 89
+ 1981 127
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 2091 2104
imp 2105 89
imp 2106 89
imp 262 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 119 1908
imp 2115 2116
imp 2088 2117
imp 2036 2118
all 2119
= 247 810
imp 2121 89
all 2122
imp 2123 89
= 184 1953
imp 2125 89
all 2126
imp 2127 89
v n13
* 5 2129
s 2130
+ 2131 1
= 2132 288
imp 2133 89
all 2134
imp 2135 89
+ 293 2130
= 142 2137
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
imp 2136 2142
imp 2143 89
imp 281 2144
imp 2128 2145
all 2146
all 2147
s 810
* 2149 5
s 2150
= 649 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 142
= 17 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 89
imp 2148 2165
imp 2166 89
imp 2167 89
imp 262 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 998 2145
all 2177
all 2178
imp 2179 1033
imp 2180 89
imp 2181 89
imp 262 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
= 599 17
imp 119 2191
imp 2190 2192
imp 2176 2193
imp 2124 2194
all 2195
all 2196
= 247 1867
imp 2198 89
all 2199
imp 2200 89
v n14
* 5 2202
s 2203
+ 2204 1
= 2205 288
imp 2206 89
all 2207
imp 2208 89
+ 293 2203
= 142 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2209 2215
imp 2216 89
imp 281 2217
imp 1167 2218
all 2219
all 2220
imp 2221 1186
imp 2222 89
imp 2223 89
imp 262 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 998 2218
all 2233
all 2234
imp 2235 1033
imp 2236 89
imp 2237 89
imp 262 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 1856
imp 2232 2247
imp 2201 2248
all 2249
all 2250
all 2251
spec 1863 282 1901
spec 2252 127 2253
spec 2197 17 2254
spec 2120 5 2255
spec 2032 1 2256
= 59 606
imp 2258 89
all 2259
imp 2260 89
= 1 599
imp 1263 2262
imp 2261 2263
all 2264
imp 2265 89
imp 1944 2266
mp 1944 1901 1901
intro 2268
intro 2269
mp 2267 1901 2270
intro 2271
dne 2272
mp 1944 2257 2273
mp 1940 2274 1901
imp 1167 302
all 2276
all 2277
imp 2278 1186
imp 2279 89
imp 2280 89
imp 262 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
refl 282
law 2290
subst 2262 282 142 1901 2291
subst 2289 142 282 2292 1901
mp 1926 2275 2293
imp 1929 2017
imp 2295 89
imp 2296 89
imp 262 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 1579
imp 2001 2306
imp 1972 2104
imp 2308 89
imp 2309 89
imp 262 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 119
imp 2088 2319
all 2320
spec 2321 5 1901
spec 2307 1 2322
mp 1940 2323 1901
mp 1211 2324 1901
mp 119 2294 2325
mp 1855 1912 2326
intro 2327
intro 2328
* 599 1
= 2330 5
imp 2331 89
all 2332
imp 2333 89
= 2330 282
imp 2335 89
all 2336
imp 2337 89
imp 2338 1908
imp 1908 2338
imp 2340 89
imp 2339 2341
= 1 282
imp 1263 2343
imp 1689 2344
all 2345
imp 2346 89
imp 1845 2347
imp 2348 89
imp 2267 89
= 59 777
imp 2351 89
all 2352
imp 2353 89
= 1 606
imp 1263 2355
imp 2354 2356
all 2357
imp 2358 89
imp 1948 2359
imp 2360 89
* 606 1
= 2362 5
imp 2363 89
all 2364
imp 2365 89
= 599 1
imp 2366 2367
imp 2367 2366
imp 2369 89
imp 2368 2370
imp 2371 89
imp 1281 2372
imp 2361 2373
spec 1289 282 1901
spec 2374 142 2375
mp 2350 2376 1901
mp 2349 2377 1901
mp 2339 1901 1901
intro 2379
intro 2380
mp 2342 2378 2381
intro 2382
dne 2383
= 2362 599
imp 2385 89
all 2386
imp 2387 89
imp 2366 2388
imp 2305 2389
imp 770 1969
all 2391
all 2392
imp 2393 864
imp 2394 89
imp 2395 89
imp 262 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
* 777 1
= 2405 5
imp 2406 89
all 2407
imp 2408 89
= 2405 606
imp 2410 89
all 2411
imp 2412 89
imp 2409 2413
imp 2404 2414
all 2415
* 810 1
= 2417 5
imp 2418 89
all 2419
imp 2420 89
= 2417 127
imp 2422 89
all 2423
imp 2424 89
imp 2421 2425
imp 875 2426
all 2427
all 2428
imp 2361 2429
spec 1801 282 1901
spec 2430 142 2431
mp 2350 2432 1901
spec 2416 17 2433
spec 2390 1 2434
mp 1211 2435 1901
mp 2334 2436 1901
mp 2338 2384 2437
intro 2438
imp 1227 1883
all 2440
all 2441
+ 2061 1
= 2443 1232
imp 2444 89
all 2445
imp 2446 89
+ 1237 777
= 17 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2447 2453
imp 2454 89
imp 2455 89
imp 2442 2456
imp 2457 89
imp 2458 89
imp 262 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 1227 1969
all 2468
all 2469
+ 2149 1
= 2471 1232
imp 2472 89
all 2473
imp 2474 89
+ 1237 810
= 17 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2483 89
imp 2470 2484
imp 2485 89
imp 2486 89
imp 262 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2318 2366
imp 2495 2496
imp 1832 2497
= 319 599
imp 2499 89
all 2500
imp 2501 89
imp 1227 2057
all 2503
all 2504
= 649 1232
imp 2506 89
all 2507
imp 2508 89
+ 1237 142
= 17 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
imp 2509 2515
imp 2516 89
imp 2517 89
imp 2505 2518
imp 2519 89
imp 2520 89
imp 262 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
= 752 2063
imp 2530 89
all 2531
imp 2532 89
+ 2068 127
= 17 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2533 2539
imp 2540 89
imp 2541 89
imp 2060 2542
imp 2543 89
imp 2544 89
imp 262 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 1215
imp 2529 2554
imp 2502 2555
all 2556
imp 1227 2145
all 2558
all 2559
imp 2560 2518
imp 2561 89
imp 2562 89
imp 262 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
all 2569
imp 2570 89
imp 2190 1215
imp 2571 2572
imp 580 2573
all 2574
all 2575
imp 2246 1215
imp 2232 2577
imp 147 2578
all 2579
all 2580
all 2581
spec 1222 282 1901
spec 2582 51 2583
spec 2576 127 2584
spec 2557 282 2585
spec 2498 5 2586
= 0 127
imp 2588 89
= 2 142
imp 2590 89
all 2591
imp 2592 89
= 0 1
imp 2594 89
imp 2595 332
imp 112 2596
spec 225 0 1901
spec 2597 127 2598
spec 112 127 1901
mp 2593 2599 2600
refl 0
law 2602
subst 206 0 127 1901 2603
mp 1616 1901 2604
intro 2605
mp 2589 2601 2606
mp 447 2587 2607
spec 1257 282 1901
mp 2467 2608 2609
mp 1940 2610 1901
subst 2366 5 1 2325 2611
mp 2334 2439 2612
mp 1908 2329 2613
mp 1911 1901 2614
intro 2615
gen 2616
mp 1866 1903 2617
intro 2618
dne 2619
mp 1907 1901 2620
intro 2621
gen 2622
mp 1866 1903 2623
intro 2624
dne 2625
intro 2626
intro 2627
intro 2628
intro 2629
intro 2630
gen 2631
gen 2632
gen 2633
gen 2634
intro 2635
= 128 142
imp 2637 89
all 2638
imp 2639 89
+ 282 1
= 2641 5
imp 2642 89
all 2643
imp 2644 89
= 8 282
imp 2646 89
all 2647
imp 2648 89
= 142 1
imp 2649 2650
imp 2645 2651
spec 229 127 1901
spec 2652 17 2653
= 752 142
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
= 649 5
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2664 451
spec 1805 17 1901
spec 2665 127 2666
spec 196 1 1901
imp 136 201
imp 827 2669
= 752 17
imp 2671 89
all 2672
imp 2673 89
= 752 5
imp 2675 89
all 2676
imp 2677 89
imp 123 2678
imp 2674 2679
all 2680
spec 140 208 1901
spec 2681 5 2682
spec 2670 1 2683
= 649 282
imp 2685 89
all 2686
imp 2687 89
imp 1952 1883
all 2689
all 2690
imp 2691 2104
imp 2692 89
imp 2693 89
imp 262 2694
imp 2695 89
imp 2696 89
all 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 201
imp 1940 2703
imp 2688 2704
imp 1944 2705
= 1973 599
imp 2707 89
all 2708
imp 2709 89
= 649 1976
imp 2711 89
all 2712
imp 2713 89
+ 1981 142
= 17 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 2722 89
imp 1972 2723
imp 2724 89
imp 2725 89
imp 262 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2040 1969
all 2735
all 2736
imp 2737 2542
imp 2738 89
imp 2739 89
imp 262 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2748 201
imp 2734 2749
imp 2710 2750
imp 1948 2751
all 2752
+ 876 1
= 2754 127
imp 2755 89
all 2756
imp 2757 89
imp 998 2057
all 2759
all 2760
imp 2761 1033
imp 2762 89
imp 2763 89
imp 262 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
imp 2772 201
imp 2088 2773
imp 2758 2774
imp 2036 2775
all 2776
all 2777
imp 1167 2145
all 2779
all 2780
imp 2781 1186
imp 2782 89
imp 2783 89
imp 262 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2190 201
imp 2792 2793
imp 1810 2794
imp 2124 2795
all 2796
all 2797
all 2798
spec 1853 142 1901
spec 2799 17 2800
spec 2778 127 2801
spec 2753 1 2802
spec 2706 5 2803
mp 1845 2804 1901
mp 2658 2805 1901
mp 1211 2806 1901
mp 1197 2807 1901
mp 466 2684 2808
imp 1579 136
spec 125 5 1901
spec 2810 1 2811
mp 119 2812 1901
mp 123 2809 2813
mp 195 2668 2814
intro 2815
mp 2659 2667 2816
mp 147 2654 2817
imp 1810 89
= 1973 5
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2824 2649
spec 1805 127 1901
spec 2825 17 2826
= 184 17
imp 2828 89
all 2829
imp 2830 89
spec 196 5 1901
= 649 17
imp 2833 89
all 2834
imp 2835 89
imp 123 2663
imp 2836 2837
all 2838
spec 140 6 1901
spec 2839 1 2840
spec 2680 5 2841
= 1973 142
imp 2843 89
all 2844
imp 2845 89
imp 2691 1990
imp 2847 89
imp 2848 89
imp 262 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2305 2678
imp 2857 2858
imp 2846 2859
imp 1944 2860
= 2754 282
imp 2862 89
all 2863
imp 2864 89
imp 2737 2077
imp 2866 89
imp 2867 89
imp 262 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2318 201
imp 2876 2877
imp 2865 2878
imp 1948 2879
all 2880
+ 1974 1
= 2882 127
imp 2883 89
all 2884
imp 2885 89
imp 2128 2057
all 2887
all 2888
imp 2889 2165
imp 2890 89
imp 2891 89
imp 262 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 2773
imp 2886 2901
imp 2036 2902
all 2903
all 2904
spec 2799 127 2800
spec 2905 17 2906
spec 2881 5 2907
spec 2861 1 2908
mp 1845 2909 1901
mp 1810 2910 1901
mp 1197 2911 1901
mp 1211 2912 1901
mp 201 2842 2913
spec 125 1 1901
spec 124 5 2915
refl 5
law 2917
subst 1264 5 1 1901 2918
mp 1275 2916 2919
mp 219 2914 2920
mp 2831 2832 2921
intro 2922
mp 2819 2827 2923
mp 2640 2818 2924
intro 2925
intro 2926
intro 2927
intro 2928
gen 2929
gen 2930
gen 2931
gen 2932
gen 2933
mp 1864 2636 2934
intro 2935
+ 1699 1
= 2937 5
imp 2938 89
all 2939
imp 2940 89
= 184 1699
imp 2942 89
all 2943
imp 2944 89
* 127 599
= 752 2946
imp 2947 89
all 2948
imp 2949 89
+ 2946 1
= 2951 5
imp 2952 89
all 2953
imp 2954 89
imp 2955 2678
imp 2950 2956
* 5 142
spec 2839 2958 2840
spec 2957 1 2959
* 51 17
s 2961
+ 2962 1
= 2963 1699
imp 2964 89
all 2965
imp 2966 89
= 184 2962
imp 2968 89
all 2969
imp 2970 89
* 51 127
s 2972
= 752 2973
imp 2974 89
all 2975
imp 2976 89
+ 2973 1
= 2978 5
imp 2979 89
all 2980
imp 2981 89
imp 2982 2678
imp 2977 2983
spec 2839 249 2840
spec 2984 2958 2985
= 6 249
= 183 1
imp 2988 2678
spec 125 6 1901
spec 2989 249 2990
+ 51 5
= 1 2962
= 2962 1
+ 5 51
= 25 42
spec 15 5 1901
spec 2996 51 2997
+ 17 51
= 1 2999
= 2999 1
+ 5 0
s 3002
+ 17 0
s 3004
= 3005 208
add0 5
law 3007
refl 3003
law 3009
subst 3006 3002 5 3008 3010
addS 5 0
law 3012
subst 3001 3003 6 3011 3013
refl 2995
law 3015
subst 3000 2995 6 3014 3016
= 2962 208
spec 56 5 1901
refl 249
law 3020
subst 3018 248 5 3019 3021
subst 2994 6 2995 3017 3022
subst 2994 2995 2992 2998 3023
subst 2993 249 2992 3024 3021
subst 2988 2995 2992 2998 3017
subst 2988 2992 249 3025 3026
mp 2987 2991 3027
mp 2971 2986 3028
* 282 17
+ 3030 1
= 3031 1699
imp 3032 89
all 3033
imp 3034 89
= 2963 3030
imp 3036 89
all 3037
imp 3038 89
* 599 127
= 2978 3040
imp 3041 89
all 3042
imp 3043 89
+ 3040 1
= 3045 5
imp 3046 89
all 3047
imp 3048 89
imp 3049 2982
imp 3044 3050
* 51 142
s 3052
+ 3053 1
= 3054 17
imp 3055 89
all 3056
imp 3057 89
= 3054 5
imp 3059 89
all 3060
imp 3061 89
imp 123 3062
imp 3058 3063
all 3064
spec 140 249 1901
spec 3065 1467 3066
spec 3051 2958 3067
= 25 17
imp 3069 89
all 3070
imp 3071 89
* 599 5
= 2978 3073
imp 3074 89
all 3075
imp 3076 89
imp 136 3077
imp 580 3078
imp 1944 3079
* 606 5
= 2963 3081
imp 3082 89
all 3083
imp 3084 89
imp 123 3085
imp 328 3086
imp 1948 3087
all 3088
= 2963 163
imp 3090 89
all 3091
imp 3092 89
imp 123 3093
imp 328 3094
imp 1774 3095
all 3096
all 3097
spec 1822 51 1901
spec 3098 142 3099
spec 3089 5 3100
spec 3080 5 3101
mp 1845 3102 1901
imp 2702 332
imp 2404 332
all 3105
spec 1827 142 1901
= 319 246
imp 3108 89
all 3109
imp 3110 89
imp 1274 332
imp 3111 3112
imp 123 332
imp 328 3114
all 3115
spec 140 51 1901
spec 3116 246 3117
spec 3113 142 3118
spec 117 51 1901
mp 3111 3119 3120
mp 1845 3121 1901
mp 1832 3107 3122
spec 3106 127 3123
spec 3104 5 3124
mp 1197 3125 1901
mp 328 3103 3126
spec 107 5 1901
mp 3072 3127 3128
mp 3039 3068 3129
= 1467 2958
= 3030 1
imp 3132 3049
spec 125 1467 1901
spec 3133 2958 3134
* 1 282
= 1436 3136
spec 66 142 1901
spec 3137 5 3138
mp 3131 3135 3139
mp 3035 3130 3140
mp 2967 3029 3141
mp 2945 2960 3142
= 184 2061
imp 3144 89
all 3145
imp 3146 89
imp 3147 1102
all 3148
all 3149
* 142 606
s 3151
+ 3152 1
s 876
* 3154 5
s 3155
= 3153 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 3151
= 17 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
imp 3169 89
imp 3150 3170
imp 3171 89
imp 3172 89
imp 262 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
= 184 2149
imp 3182 89
all 3183
imp 3184 89
imp 3185 1883
all 3186
all 3187
* 282 777
s 3189
+ 3190 1
s 1974
* 3192 5
s 3193
= 3191 3194
imp 3195 89
all 3196
imp 3197 89
* 1 3194
+ 3199 3189
= 17 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3198 3205
imp 3206 89
imp 3207 89
imp 3188 3208
imp 3209 89
imp 3210 89
imp 262 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 2305 2955
imp 3219 3220
imp 2846 3221
imp 2502 3222
= 319 606
imp 3224 89
all 3225
imp 3226 89
s 1867
= 184 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 1969
all 3233
all 3234
s 2061
* 3236 5
s 3237
= 649 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 142
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
imp 3251 89
imp 3235 3252
imp 3253 89
imp 3254 89
imp 262 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 2318 123
imp 3263 3264
imp 2865 3265
imp 3227 3266
all 3267
= 319 777
imp 3269 89
all 3270
imp 3271 89
s 1953
= 184 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 2057
all 3278
all 3279
s 2149
* 3281 5
s 3282
= 649 3283
imp 3284 89
all 3285
imp 3286 89
* 1 3283
+ 3288 142
= 17 3289
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
imp 3287 3294
imp 3295 89
imp 3296 89
imp 3280 3297
imp 3298 89
imp 3299 89
imp 262 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 2772 123
imp 3308 3309
imp 2886 3310
imp 3272 3311
all 3312
all 3313
= 319 810
imp 3315 89
all 3316
imp 3317 89
imp 2190 123
imp 2792 3319
imp 147 3320
imp 3318 3321
all 3322
all 3323
all 3324
spec 1840 142 1901
spec 3325 386 3326
spec 3314 17 3327
spec 3268 2958 3328
spec 3223 1 3329
mp 1832 3330 3122
mp 1810 3331 1901
* 127 777
s 3333
+ 3334 1
= 3335 3194
imp 3336 89
all 3337
imp 3338 89
+ 3199 3333
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3339 3345
imp 3346 89
imp 3347 89
imp 3188 3348
imp 3349 89
imp 3350 89
imp 262 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 2702 3359
imp 880 1969
all 3361
all 3362
* 127 810
s 3364
+ 3365 1
= 3366 889
imp 3367 89
all 3368
imp 3369 89
+ 894 3364
= 17 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
imp 3378 89
imp 3363 3379
imp 3380 89
imp 3381 89
imp 262 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 2404 3390
all 3391
spec 917 142 1901
spec 3392 127 3393
spec 3360 5 3394
mp 1197 3395 1901
mp 3181 3332 3396
mp 1211 3397 1901
mp 2941 3143 3398
intro 3399
intro 3400
intro 3401
intro 3402
gen 3403
gen 3404
gen 3405
gen 3406
gen 3407
mp 1854 2936 3408
intro 3409
imp 207 136
imp 1411 3411
spec 1293 5 1901
spec 3412 1 3413
= 2641 142
imp 3415 89
all 3416
imp 3417 89
imp 2305 1411
imp 2857 3419
imp 3418 3420
+ 599 1
= 3422 282
imp 3423 89
all 3424
imp 3425 89
imp 2318 1215
imp 2876 3427
imp 3426 3428
all 3429
+ 606 1
= 3431 127
imp 3432 89
all 3433
imp 3434 89
imp 2772 1215
imp 2900 3436
imp 3435 3437
all 3438
all 3439
imp 2792 2572
imp 147 3441
all 3442
all 3443
all 3444
spec 1222 142 1901
spec 3445 127 3446
spec 3440 17 3447
spec 3430 5 3448
spec 3421 1 3449
mp 147 3450 1901
mp 1197 3451 1901
mp 1211 3452 1901
mp 1215 3414 3453
imp 332 2595
spec 204 0 1901
spec 3455 1 3456
imp 2305 332
mp 1832 3107 1901
spec 3106 17 3459
spec 3458 1 3460
mp 1211 3461 1901
mp 332 3457 3462
refl 1
law 3464
subst 1275 1 0 1901 3465
mp 2594 3463 3466
intro 3467
mp 207 3454 3468
intro 3469
intro 3470
intro 3471
intro 3472
gen 3473
gen 3474
gen 3475
gen 3476
gen 3477
mp 1841 3410 3478
intro 3479
imp 994 332
all 3481
imp 1825 3482
all 3483
imp 966 332
all 3485
ind 1825
imp 266 860
all 3488
all 3489
imp 3490 955
imp 3491 89
imp 3492 89
imp 262 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 967
spec 969 5 1901
spec 3502 1 3503
mp 966 3504 1901
subst 1275 1 51 3505 3465
spec 107 51 1901
subst 332 51 1 3506 3507
intro 3508
gen 3509
mp 3486 3487 3510
= 184 1974
imp 3512 89
all 3513
imp 3514 89
imp 3515 1014
all 3516
all 3517
s 650
* 3519 5
s 3520
= 752 3521
imp 3522 89
all 3523
imp 3524 89
* 1 3521
+ 3526 127
= 17 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3525 3532
imp 3533 89
imp 3534 89
imp 3518 3535
imp 3536 89
imp 3537 89
imp 262 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 1170 2017
imp 3547 89
imp 3548 89
imp 262 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
* 1 142
= 5 3558
imp 3559 89
imp 3557 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3546 3565
imp 880 1102
all 3567
all 3568
imp 3569 983
imp 3570 89
imp 3571 89
imp 262 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
= 5 3136
imp 3581 89
imp 1926 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3580 3587
all 3588
spec 1055 17 1901
spec 3589 5 3590
spec 3566 1 3591
mp 994 3592 1901
mp 1046 1901 1901
intro 3594
intro 3595
mp 1048 1901 3596
intro 3597
dne 3598
subst 1264 5 1045 3599 2918
spec 339 1 1901
spec 338 127 3601
imp 3557 332
spec 3603 1 1901
mp 1044 1901 1901
intro 3605
intro 3606
mp 1048 1901 3607
intro 3608
dne 3609
mp 1044 3604 3610
mp 332 3602 3611
mp 447 3612 1901
subst 332 1045 5 3600 3613
mp 328 1901 3614
intro 3615
gen 3616
mp 1051 3593 3617
intro 3618
dne 3619
intro 3620
gen 3621
intro 3622
gen 3623
mp 3484 3511 3624
intro 3625
gen 3626
mp 1828 3480 3627
intro 3628
* 648 17
+ 3630 1
= 3631 163
imp 3632 89
all 3633
imp 3634 89
= 1812 3630
imp 3636 89
all 3637
imp 3638 89
* 650 127
= 1127 3640
imp 3641 89
all 3642
imp 3643 89
+ 3640 1
= 3645 5
imp 3646 89
all 3647
imp 3648 89
= 1127 5
imp 3650 89
all 3651
imp 3652 89
imp 3649 3653
imp 3644 3654
* 599 142
s 3656
+ 3657 1
= 3658 17
imp 3659 89
all 3660
imp 3661 89
= 3658 5
imp 3663 89
all 3664
imp 3665 89
imp 123 3666
imp 3662 3667
all 3668
* 386 5
s 163
spec 140 3671 1901
spec 3669 3670 3672
spec 3655 70 3673
+ 161 51
+ 3675 1
= 3676 3630
imp 3677 89
all 3678
imp 3679 89
= 1812 3675
imp 3681 89
all 3682
imp 3683 89
+ 1125 51
= 1127 3685
imp 3686 89
all 3687
imp 3688 89
+ 3685 1
= 3690 5
imp 3691 89
all 3692
imp 3693 89
imp 3694 3653
imp 3689 3695
+ 163 51
spec 3669 3697 3672
spec 3696 3670 3698
= 3671 3697
= 1811 1
imp 3701 3653
spec 125 3671 1901
spec 3702 3697 3703
* 5 127
+ 51 3705
= 1 3675
= 3675 1
+ 3705 51
+ 1704 1
+ 1 1704
= 3710 3711
spec 15 3705 1901
spec 3712 51 3713
+ 1 51
= 3675 3715
= 1469 3558
spec 66 127 1901
spec 3717 5 3718
refl 3697
law 3720
subst 3716 163 3705 3719 3721
subst 3708 3709 3706 3714 3722
subst 3707 3697 3706 3723 3721
s 3705
+ 1704 51
= 1 3726
= 3726 1
+ 3705 0
s 3729
+ 1704 0
s 3731
= 3732 208
add0 3705
law 3734
refl 3730
law 3736
subst 3733 3729 3705 3735 3737
addS 3705 0
law 3739
subst 3728 3730 3725 3738 3740
refl 3709
law 3742
subst 3727 3709 3725 3741 3743
= 1811 208
refl 3671
law 3746
subst 3745 163 3705 3719 3747
subst 3701 3725 3709 3744 3748
subst 3701 3709 3706 3714 3749
subst 3701 3706 3697 3724 3750
mp 3700 3704 3751
mp 3684 3699 3752
+ 161 17
+ 3754 1
= 3755 3630
imp 3756 89
all 3757
imp 3758 89
= 3676 3754
imp 3760 89
all 3761
imp 3762 89
+ 1125 127
= 3690 3764
imp 3765 89
all 3766
imp 3767 89
+ 3764 1
= 3769 5
imp 3770 89
all 3771
imp 3772 89
imp 3773 3694
imp 3768 3774
+ 3656 51
+ 3776 1
= 3777 17
imp 3778 89
all 3779
imp 3780 89
= 3777 5
imp 3782 89
all 3783
imp 3784 89
imp 123 3785
imp 3781 3786
all 3787
+ 163 5
spec 140 3697 1901
spec 3788 3789 3790
spec 3775 3670 3791
= 162 161
imp 3793 89
all 3794
imp 3795 89
+ 1125 1
= 3797 1125
imp 3798 89
all 3799
imp 3800 89
+ 1125 5
= 3690 3802
imp 3803 89
all 3804
imp 3805 89
imp 332 3806
imp 3801 3807
+ 3656 1
= 3809 3656
imp 3810 89
all 3811
imp 3812 89
+ 3656 17
+ 3814 1
+ 3656 5
= 3815 3816
imp 3817 89
all 3818
imp 3819 89
imp 123 3820
imp 3813 3821
all 3822
* 606 282
+ 3824 1
= 3825 127
imp 3826 89
all 3827
imp 3828 89
+ 3824 17
+ 3830 1
= 3831 150
imp 3832 89
all 3833
imp 3834 89
imp 123 3835
imp 3829 3836
all 3837
all 3838
spec 159 163 1901
spec 3839 163 3840
spec 3823 51 3841
spec 3808 5 3842
spec 107 163 1901
mp 3796 3843 3844
mp 328 3845 1901
mp 3763 3792 3846
= 3789 3670
= 3754 1
imp 3849 3773
spec 125 3789 1901
spec 3850 3670 3851
+ 5 3705
= 1 3630
= 3630 1
+ 51 127
* 3856 5
+ 51 142
* 3858 17
= 3859 1
+ 248 163
+ 2961 161
= 3862 1
+ 5 163
+ 17 161
= 3865 25
refl 3864
law 3867
subst 3866 163 3705 3719 3868
+ 1 161
= 3862 3870
refl 3861
law 3872
subst 3871 248 5 3019 3873
subst 3863 3864 3853 3869 3874
* 3858 1
+ 55 1469
= 3876 3877
* 2992 1
+ 55 59
= 3879 3880
all 3881
spec 80 51 1901
spec 3882 127 3883
spec 3878 5 3884
subst 3860 3861 3853 3875 3885
* 1 17
= 3630 3887
= 648 1
+ 127 51
+ 1 142
= 143 3891
spec 15 127 1901
spec 3892 51 3893
+ 142 51
= 1 3895
= 3895 1
+ 127 0
s 3898
+ 142 0
s 3900
= 3901 208
add0 127
law 3903
refl 3899
law 3905
subst 3902 3898 127 3904 3906
addS 127 0
law 3908
subst 3897 3899 386 3907 3909
refl 3890
law 3911
subst 3896 3890 386 3910 3912
subst 3889 3890 3856 3894 3913
refl 3670
law 3915
subst 3888 386 3856 3914 3916
subst 3855 3857 3853 3886 3917
subst 3854 3670 3853 3918 3916
+ 3705 5
spec 3712 5 3713
= 3754 42
refl 3789
law 3923
subst 3922 163 3705 3719 3924
subst 3849 3920 3853 3921 3925
subst 3849 3853 3670 3919 3926
mp 3848 3852 3927
mp 3759 3847 3928
mp 3680 3753 3929
mp 3639 3674 3930
= 3645 1467
imp 3932 89
all 3933
imp 3934 89
imp 136 3935
imp 2846 3936
* 876 17
+ 3938 1
= 3939 1434
imp 3940 89
all 3941
imp 3942 89
imp 123 3943
imp 2865 3944
all 3945
* 1974 17
+ 3947 1
= 3948 163
imp 3949 89
all 3950
imp 3951 89
imp 123 3952
imp 2886 3953
all 3954
all 3955
spec 172 386 1901
spec 3956 17 3957
spec 3946 5 3958
spec 3937 1 3959
mp 1810 3960 1901
mp 123 3961 1901
mp 3635 3931 3962
intro 3963
intro 3964
intro 3965
gen 3966
gen 3967
gen 3968
gen 3969
mp 1823 3629 3970
intro 3971
imp 219 89
spec 646 1 1901
spec 645 5 3974
mp 3973 3975 1901
mp 201 1901 3976
intro 3977
dne 3978
intro 3979
gen 3980
gen 3981
mp 1806 3972 3982
intro 3983
imp 994 1796
all 3985
imp 1798 3986
all 3987
imp 1411 345
imp 966 3989
all 3990
ind 1798
= 341 51
imp 3993 89
all 3994
imp 3995 89
spec 1312 17 1901
mp 1780 3997 1901
subst 1795 1 51 3505 1901
mp 3996 3998 3999
intro 4000
dne 4001
intro 4002
intro 4003
gen 4004
mp 3991 3992 4005
= 1436 142
imp 4007 89
all 4008
imp 4009 89
= 1436 5
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
= 1436 2958
imp 4016 89
all 4017
imp 4018 89
imp 4015 4010
imp 4019 4020
imp 4020 4019
imp 4022 89
imp 4021 4023
= 2330 69
imp 4025 89
all 4026
imp 4027 89
= 2330 17
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4033 2334
imp 4028 4034
imp 4034 4028
imp 4036 89
imp 4035 4037
imp 4038 89
imp 2350 4039
= 2362 69
imp 4041 89
all 4042
imp 4043 89
= 2362 17
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4049 2366
imp 4044 4050
imp 4050 4044
imp 4052 89
imp 4051 4053
imp 4054 89
imp 2361 4055
all 4056
spec 1790 142 1901
spec 4057 1 4058
spec 4040 127 4059
mp 2349 4060 1901
mp 4021 1901 1901
intro 4062
intro 4063
mp 4024 4061 4064
intro 4065
dne 4066
subst 2334 5 1045 1901 1901
mp 4019 4067 4068
mp 4015 4069 1901
mp 4010 1901 4070
intro 4071
imp 2334 2338
imp 3557 4073
spec 4074 1 1901
mp 1044 4075 1901
mp 4014 4076 1901
mp 4010 1901 4077
intro 4078
mp 4015 4072 4079
intro 4080
dne 4081
intro 4082
mp 1046 4083 3599
intro 4084
mp 1044 4085 3610
intro 4086
mp 1049 4087 1901
mp 4010 1901 4088
intro 4089
gen 4090
mp 1051 3593 4091
intro 4092
dne 4093
intro 4094
intro 4095
gen 4096
intro 4097
gen 4098
mp 3988 4006 4099
intro 4100
gen 4101
gen 4102
mp 1802 3984 4103
intro 4104
imp 349 1411
imp 1411 349
imp 4107 89
imp 4106 4108
imp 584 1743
all 4110
imp 455 967
imp 371 4112
all 4113
= 59 161
imp 4115 89
all 4116
imp 4117 89
imp 4118 371
imp 371 4118
imp 4120 89
imp 4119 4121
imp 4122 89
imp 4114 4123
all 4124
spec 1769 5 1901
spec 4125 1 4126
spec 1767 17 4127
= 1 142
imp 1263 4129
imp 455 4130
= 247 142
imp 4132 89
all 4133
imp 4134 89
all 4131
imp 4136 89
imp 4135 4137
mp 4136 1901 1901
intro 4139
intro 4140
mp 4138 1901 4141
intro 4142
dne 4143
spec 4131 1 4144
mp 584 4145 1901
mp 1263 4146 1901
subst 584 1 127 4147 1901
mp 1494 1901 4148
intro 4149
dne 4150
intro 4151
intro 4152
gen 4153
mp 4111 4128 4154
mp 4106 1901 1901
intro 4156
intro 4157
mp 4109 4155 4158
intro 4159
dne 4160
mp 349 4161 1901
intro 4162
intro 4163
mp 1783 1901 4164
= 1 69
= 70 3887
spec 66 5 1901
spec 4167 1 4168
refl 59
law 4170
subst 4166 59 64 4169 4171
= 1469 17
imp 4173 89
all 4174
imp 4175 89
= 1469 69
imp 4177 89
all 4178
imp 4179 89
imp 4176 4180
= 1436 17
imp 4182 89
all 4183
imp 4184 89
= 1436 69
imp 4186 89
all 4187
imp 4188 89
imp 4185 4189
all 4190
spec 352 17 1901
spec 4191 1 4192
spec 4181 5 4193
mp 1781 1901 1901
mp 1411 4194 4195
subst 1795 64 59 4172 4196
mp 349 1901 4197
intro 4198
= 1469 163
imp 4200 89
all 4201
imp 4202 89
imp 1494 4203
spec 4191 5 4192
spec 4204 1 4205
mp 345 4206 1901
mp 349 1901 4207
intro 4208
mp 1781 4199 4209
intro 4210
dne 4211
intro 4212
mp 1784 4165 4213
intro 4214
intro 4215
gen 4216
gen 4217
gen 4218
mp 1791 4105 4219
intro 4220
imp 1713 371
imp 371 1713
imp 4223 89
imp 4222 4224
* 127 142
= 59 4226
imp 4227 89
all 4228
imp 4229 89
imp 4230 503
imp 503 4230
imp 4232 89
imp 4231 4233
imp 4234 89
imp 4114 4235
imp 4118 584
imp 584 4118
imp 4238 89
imp 4237 4239
imp 4240 89
imp 1745 4241
all 4242
spec 1757 5 1901
spec 4243 17 4244
spec 4236 1 4245
mp 1761 4246 1901
mp 4222 1901 1901
intro 4248
intro 4249
mp 4225 4247 4250
intro 4251
dne 4252
* 5 17
= 341 1045
spec 66 17 1901
spec 4255 5 4256
subst 1215 69 4254 4257 1901
mp 1713 4253 4258
intro 4259
mp 1762 1901 4260
= 1 436
refl 69
law 4263
subst 4262 69 4254 4257 4264
= 70 127
imp 4266 89
all 4267
imp 4268 89
= 70 163
imp 4270 89
all 4271
imp 4272 89
imp 4269 4273
spec 352 1 1901
spec 351 5 4275
spec 4274 17 4276
mp 371 4277 1901
subst 1215 4254 69 4265 4278
intro 4279
mp 1763 4261 4280
intro 4281
intro 4282
gen 4283
gen 4284
gen 4285
mp 1770 4221 4286
intro 4287
* 17 51
spec 53 17 1901
= 59 163
imp 4291 89
all 4292
imp 4293 89
imp 503 1308
imp 371 4295
all 4296
imp 4297 89
imp 1730 4298
imp 4299 89
imp 4300 89
imp 97 4301
imp 4302 89
= 55 127
imp 4304 89
all 4305
imp 4306 89
imp 584 1308
imp 503 4308
all 4309
imp 4310 89
imp 4307 4311
imp 4312 89
imp 4313 89
imp 1730 4314
imp 4315 89
= 59 1563
imp 4317 89
all 4318
imp 4319 89
* 142 51
= 59 4321
imp 4322 89
all 4323
imp 4324 89
imp 4320 4325
imp 4118 4326
imp 4316 4327
= 55 142
imp 4329 89
all 4330
imp 4331 89
imp 455 1308
imp 584 4333
all 4334
imp 4335 89
imp 4332 4336
imp 4337 89
imp 4338 89
imp 4307 4339
imp 4340 89
= 59 4289
imp 4342 89
all 4343
imp 4344 89
imp 1708 4345
imp 1713 4346
imp 4341 4347
all 4348
imp 1689 584
imp 455 4350
all 4351
imp 4352 89
imp 1681 4353
imp 4354 89
imp 4355 89
imp 1685 4356
imp 4357 89
imp 1703 1713
imp 1708 4359
imp 4358 4360
all 4361
all 4362
spec 1720 1 1901
spec 1719 5 4364
spec 4363 51 4365
spec 4349 17 4366
spec 4328 1 4367
spec 1741 1 1901
spec 1740 5 4369
mp 1745 4370 1901
mp 4303 4368 4371
= 3887 70
spec 4292 17 1901
= 1 163
spec 4255 1 4256
refl 70
law 4377
subst 4375 70 3887 4376 4378
mp 4373 4374 4379
intro 4380
mp 4294 4372 4381
mp 1749 4382 1901
subst 1215 4289 17 4290 4383
intro 4384
mp 1750 1901 4385
= 70 142
imp 4387 89
all 4388
imp 4389 89
= 70 1467
imp 4391 89
all 4392
imp 4393 89
imp 4390 4394
spec 351 17 4275
spec 4395 5 4396
mp 503 4397 1901
intro 4398
mp 1751 4386 4399
intro 4400
intro 4401
gen 4402
gen 4403
gen 4404
mp 1758 4288 4405
intro 4406
spec 97 5 1901
mp 1730 1901 4408
spec 97 1 1901
mp 97 1901 4410
spec 1722 1 1901
spec 1283 51 4412
spec 4110 1 1901
mp 503 4414 1901
mp 371 4415 1901
mp 967 4413 4416
intro 4417
intro 4418
gen 4419
mp 1733 4411 4420
intro 4421
mp 1736 4409 4422
intro 4423
intro 4424
gen 4425
gen 4426
mp 1742 4407 4427
intro 4428
spec 92 5 1901
subst 1411 5 1 1901 4430
intro 4431
gen 4432
gen 4433
mp 1723 4429 4434
intro 4435
imp 1363 89
= 59 2946
imp 4438 89
all 4439
imp 4440 89
= 59 884
imp 4442 89
all 4443
imp 4444 89
= 59 3151
imp 4446 89
all 4447
imp 4448 89
* 142 599
= 59 4450
imp 4451 89
all 4452
imp 4453 89
imp 4454 371
imp 4449 4455
all 4456
imp 4457 89
imp 4445 4458
imp 4459 89
imp 4460 89
imp 4441 4461
imp 4462 89
imp 4463 89
all 4464
= 59 3189
imp 4466 89
all 4467
imp 4468 89
imp 4469 1382
all 4470
imp 4471 89
imp 371 4472
imp 4473 89
imp 4474 89
imp 4449 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
spec 1656 2958 1901
spec 4480 3705 4481
= 70 4226
imp 4483 89
all 4484
imp 4485 89
= 341 884
imp 4487 89
all 4488
imp 4489 89
= 341 2946
imp 4491 89
all 4492
imp 4493 89
mp 4460 1901 1901
intro 4495
intro 4496
mp 4462 1901 4497
intro 4498
dne 4499
mp 4457 1901 1901
intro 4501
intro 4502
mp 4459 4500 4503
intro 4504
dne 4505
spec 4456 17 4506
= 1699 1699
spec 4492 282 1901
refl 1699
law 4510
mp 4508 4509 4511
intro 4512
mp 4494 4507 4513
= 1704 1704
spec 4488 142 1901
refl 1704
law 4517
mp 4515 4516 4518
intro 4519
mp 4490 4514 4520
* 142 282
= 341 4522
imp 4523 89
all 4524
imp 4525 89
= 70 4522
imp 4527 89
all 4528
imp 4529 89
imp 1411 1795
imp 1494 4531
imp 1215 4014
imp 4185 4533
all 4534
spec 1661 17 1901
spec 4535 5 4536
spec 4532 4226 4537
= 341 4450
imp 4539 89
all 4540
imp 4541 89
= 341 3151
imp 4543 89
all 4544
imp 4545 89
* 282 606
= 59 4547
imp 4548 89
all 4549
imp 4550 89
imp 4551 503
imp 4469 4552
= 70 4450
imp 4554 89
all 4555
imp 4556 89
all 4553
imp 4558 89
imp 4557 4559
= 70 3151
imp 4561 89
all 4562
imp 4563 89
imp 4560 89
imp 4565 89
imp 4564 4566
mp 4565 1901 1901
intro 4568
intro 4569
mp 4567 1901 4570
intro 4571
dne 4572
mp 4558 1901 1901
intro 4574
intro 4575
mp 4560 4573 4576
intro 4577
dne 4578
spec 4553 17 4579
mp 4546 4580 1901
mp 4542 4581 1901
mp 345 4538 4582
* 282 599
= 59 4584
imp 4585 89
all 4586
imp 4587 89
* 3030 1
= 4589 1434
imp 4590 89
all 4591
imp 4592 89
imp 1215 4593
* 599 17
* 4595 1
= 4596 3073
imp 4597 89
all 4598
imp 4599 89
imp 1215 4600
all 4601
spec 1670 127 1901
spec 4602 1 4603
spec 4594 142 4604
imp 2261 1689
imp 2354 4606
= 1436 599
imp 4608 89
all 4609
imp 4610 89
all 4607
imp 4612 89
imp 4611 4613
= 1436 606
imp 4615 89
all 4616
imp 4617 89
imp 4614 89
imp 4619 89
imp 4618 4620
mp 4619 1901 1901
intro 4622
intro 4623
mp 4621 1901 4624
intro 4625
dne 4626
mp 4612 1901 1901
intro 4628
intro 4629
mp 4614 4627 4630
intro 4631
dne 4632
spec 4607 1 4633
* 1467 1
= 4635 3151
imp 4636 89
all 4637
imp 4638 89
imp 1616 89
= 142 0
imp 4641 89
imp 4593 1215
imp 4642 4643
= 282 0
imp 4645 89
imp 4600 1215
imp 4646 4647
all 4648
spec 1676 127 1901
spec 4649 1 4650
spec 4644 599 4651
mp 4640 4652 1901
= 1 1467
refl 341
law 4655
subst 4654 341 5 1901 4656
mp 4564 1901 1901
intro 4658
intro 4659
mp 4567 1901 4660
intro 4661
dne 4662
subst 4469 5 341 4657 4663
mp 4639 4653 4664
mp 2261 4634 4665
= 4635 4450
imp 4667 89
all 4668
imp 4669 89
spec 4644 282 4651
mp 4640 4671 1901
mp 4557 1901 1901
intro 4673
intro 4674
mp 4560 4573 4675
intro 4676
dne 4677
subst 4551 5 341 4657 4678
mp 4670 4672 4679
mp 1689 4666 4680
mp 455 4605 4681
subst 4588 341 5 1901 4682
mp 4530 4583 4683
mp 4526 1901 4684
intro 4685
gen 4686
mp 1410 4521 4687
intro 4688
dne 4689
mp 4486 1901 4690
intro 4691
gen 4692
mp 4465 4482 4693
intro 4694
dne 4695
mp 1713 1901 4696
intro 4697
= 1 1709
= 1045 0
subst 1264 5 0 1901 2918
spec 49 17 1901
subst 4700 0 5 4701 4702
refl 4254
law 4704
subst 4699 4254 0 4703 4705
spec 102 1 1901
subst 1215 0 4254 4706 4707
mp 1713 1901 4708
intro 4709
mp 4437 4698 4710
intro 4711
dne 4712
intro 4713
intro 4714
intro 4715
gen 4716
gen 4717
gen 4718
gen 4719
gen 4720
mp 1721 4436 4721
intro 4722
spec 343 1 1901
= 142 208
imp 4725 89
all 4726
spec 213 127 1901
mp 4640 4728 1901
= 163 17
* 163 208
= 4731 235
* 161 208
* 127 208
= 4733 4734
= 161 127
imp 4735 4736
* 1125 208
= 4738 236
= 1125 5
imp 4739 4740
all 4741
spec 244 163 1901
spec 4742 17 4743
spec 4737 1 4744
* 161 1
= 4746 341
* 161 282
= 4748 1
* 1563 5
* 282 142
* 4751 17
= 4752 1
spec 3137 17 3138
subst 4753 161 1704 4754 1901
* 5 4226
= 1 4752
* 4226 5
* 4522 17
= 4759 1
* 127 2958
* 142 1699
= 4762 1
* 3705 142
* 1704 1
* 17 1469
= 4765 4766
* 163 1
* 127 59
= 4768 4769
all 4770
spec 86 5 1901
spec 4771 127 4772
spec 4767 142 4773
* 163 142
= 4748 3136
refl 4775
law 4777
subst 4776 163 3705 3719 4778
= 1 4748
* 142 70
= 4746 4781
* 1434 1
* 282 59
= 4783 4784
all 4785
spec 86 127 1901
spec 4786 5 4787
spec 4782 142 4788
subst 4780 4775 4761 4789 4778
subst 4763 4775 4764 4779 4790
subst 4763 4764 4756 4774 4791
* 127 1467
* 142 3030
= 4794 1469
refl 4793
law 4796
subst 4795 1467 2958 3139 4797
* 4522 1
* 142 1436
= 4799 4800
spec 4786 142 4787
spec 4801 5 4802
subst 4760 4793 4761 4798 4803
subst 4760 4761 4756 4792 4804
= 4752 3887
spec 3137 127 3138
refl 4750
law 4808
subst 4806 1563 4226 4807 4809
subst 4753 4758 4756 4805 4810
subst 4757 4750 4756 4811 4809
subst 4749 4764 4756 4774 4779
subst 4749 4756 4750 4812 4813
subst 4749 4750 1704 4755 4814
subst 4747 142 208 1901 4815
mp 4732 4745 4816
mp 4730 1901 4817
intro 4818
gen 4819
mp 4727 4729 4820
intro 4821
dne 4822
mp 1212 4724 4823
intro 4824
mp 345 1901 4825
intro 4826
gen 4827
mp 1666 1901 4828
intro 4829
dne 4830
intro 4831
intro 4832
gen 4833
gen 4834
gen 4835
mp 1677 4723 4836
intro 4837
* 1563 1
= 4839 161
imp 4840 89
all 4841
imp 4842 89
spec 4841 1 1901
= 4750 1
* 127 70
* 142 163
= 4847 1469
refl 4846
law 4849
subst 4848 70 5 1901 4850
* 1 1709
= 1 4847
= 4847 1
* 127 3887
* 142 3705
= 4856 1
* 1 436
* 5 1563
= 4859 59
spec 3717 17 3718
refl 4858
law 4862
subst 4860 436 1709 4861 4863
* 1045 17
* 2958 1
* 5 1469
= 4866 4867
spec 86 1 1901
spec 85 127 4869
spec 4868 17 4870
* 341 17
* 1467 127
= 4873 1045
spec 3717 1 3718
refl 4872
law 4876
subst 4874 341 1045 4875 4877
= 1 4873
* 142 59
= 4635 4880
spec 4786 1 4787
spec 4881 17 4882
subst 4879 4872 4855 4883 4877
subst 4857 4872 4865 4878 4884
subst 4857 4865 4858 4871 4885
subst 4857 4858 4852 4864 4886
subst 4848 70 3887 4376 4850
subst 4854 4855 4852 4887 4888
subst 4853 4846 4852 4889 4850
* 1709 1
= 4758 1
* 17 1045
= 4761 1
* 3887 127
* 3705 1
* 5 341
= 4896 4897
spec 85 17 4869
spec 4898 127 4899
* 70 127
= 4775 3558
refl 4901
law 4903
subst 4902 70 3887 4376 4904
= 1 4775
all 4881
spec 86 17 1901
spec 4907 1 4908
spec 4770 127 4909
subst 4906 4901 4893 4910 4904
subst 4894 4901 4895 4905 4911
subst 4894 4895 4852 4900 4912
* 17 341
= 4793 341
refl 4914
law 4916
subst 4915 341 1045 4875 4917
* 4226 1
* 127 1469
= 4919 4920
spec 4907 127 4908
spec 4921 1 4922
subst 4892 4914 4893 4918 4923
subst 4892 4893 4852 4913 4924
= 4750 64
refl 1663
law 4927
subst 4926 436 1709 4861 4928
subst 4845 4891 4852 4925 4929
subst 4845 4852 4846 4890 4930
subst 4845 4846 163 4851 4931
mp 1664 4844 4932
intro 4933
mp 4843 1901 4934
intro 4935
gen 4936
mp 1214 1901 4937
intro 4938
dne 4939
intro 4940
gen 4941
gen 4942
gen 4943
mp 1671 4838 4944
intro 4945
= 1436 127
imp 4947 89
all 4948
imp 4949 89
= 4880 17
spec 4948 59 1901
* 282 69
= 4953 1
* 3030 5
= 4955 1
= 4955 64
refl 4635
law 4958
subst 4957 1467 127 1901 4959
subst 4956 341 17 1901 4960
= 1 4955
* 282 70
= 4589 4963
* 3073 1
* 599 59
= 4965 4966
all 4967
spec 86 142 1901
spec 4968 5 4969
spec 4964 1 4970
subst 4962 4635 4880 4971 4959
subst 4954 4635 17 4961 4972
mp 4951 4952 4973
intro 4974
mp 4950 1901 4975
intro 4976
gen 4977
mp 344 1901 4978
intro 4979
dne 4980
mp 4176 1901 4981
intro 4982
gen 4983
mp 344 1901 4984
intro 4985
dne 4986
intro 4987
intro 4988
gen 4989
gen 4990
gen 4991
mp 1662 4946 4992
intro 4993
= 128 127
imp 4995 89
all 4996
imp 4997 89
imp 455 1382
all 4999
imp 5000 89
imp 371 5001
imp 5002 89
imp 5003 89
imp 584 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 4998 5009
= 25 142
imp 5011 89
all 5012
imp 5013 89
imp 5014 1651
all 5015
spec 1654 5 1901
spec 5016 5 5017
spec 5010 1 5018
mp 3072 5019 3128
gen 5020
gen 5021
mp 1657 4994 5022
intro 5023
= 25 386
imp 5025 89
all 5026
imp 5027 89
imp 5028 1651
all 5029
all 5030
imp 1654 5031
all 5032
= 25 0
imp 5034 89
all 5035
imp 5036 89
imp 5037 1651
all 5038
all 5039
ind 1654
imp 503 1319
all 5042
imp 5043 89
imp 92 5044
imp 5045 89
imp 5046 89
imp 371 5047
imp 5048 89
spec 1649 1 1901
= 70 17
imp 5051 89
all 5052
imp 5053 89
imp 503 503
imp 371 5055
all 5056
imp 5057 89
imp 5054 5058
imp 5059 89
imp 5060 89
imp 1215 5061
imp 5062 89
spec 1317 5 1901
mp 5037 5064 1901
subst 1264 5 0 5065 2918
spec 1327 1 1901
subst 5063 0 5 5066 5067
mp 5049 5050 5068
intro 5069
intro 5070
gen 5071
gen 5072
mp 5040 5041 5073
imp 1343 1275
= 1346 17
imp 5076 89
all 5077
imp 5078 89
imp 5079 89
imp 510 5080
imp 5081 89
imp 580 5082
imp 5083 89
imp 5075 5084
imp 5085 89
imp 5086 89
all 5087
spec 1380 1 1901
spec 1379 5 5089
imp 1642 89
all 5091
imp 5092 89
imp 1520 89
all 5094
= 25 282
imp 5096 89
all 5097
imp 5098 89
imp 5099 1651
= 25 599
imp 5101 89
all 5102
imp 5103 89
imp 5104 1651
all 5105
spec 5106 1 1901
spec 5100 17 5107
= 7 648
imp 5109 89
all 5110
imp 5111 89
spec 355 1 1901
spec 354 127 5113
= 128 648
imp 5115 89
all 5116
imp 5117 89
imp 722 201
imp 1622 5119
spec 2681 17 2682
spec 5120 386 5121
mp 5083 1901 1901
intro 5123
intro 5124
mp 5085 1901 5125
intro 5126
dne 5127
= 0 17
imp 5129 89
= 2 127
imp 5131 89
all 5132
imp 5133 89
spec 2597 17 2598
spec 112 17 1901
mp 5134 5135 5136
subst 206 0 17 1901 2603
mp 1343 1901 5138
intro 5139
mp 5130 5137 5140
mp 580 5128 5141
mp 510 1901 1901
intro 5143
intro 5144
mp 5081 5142 5145
intro 5146
dne 5147
mp 510 5122 5148
mp 5118 5149 1901
mp 5112 5114 5150
mp 451 5108 5151
imp 1689 1504
all 5153
imp 5154 89
imp 584 5155
imp 5156 89
imp 5157 89
imp 455 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
spec 5161 1 1901
= 17 127
imp 4641 5165
+ 1436 127
= 5167 142
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 1562 5172
imp 5173 89
imp 1832 5174
imp 5175 89
imp 5166 5176
imp 5177 89
imp 1689 371
imp 584 5179
all 5180
imp 5181 89
imp 455 5182
imp 5183 89
imp 5184 89
imp 503 5185
imp 5186 89
imp 5187 5160
imp 5178 5188
= 5 142
imp 4645 5190
+ 2330 17
= 5192 282
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 770 5197
imp 5198 89
imp 2502 5199
imp 5200 89
imp 5191 5201
imp 5202 89
imp 2261 371
imp 503 5204
all 5205
imp 5206 89
imp 1689 5207
imp 5208 89
imp 5209 89
imp 371 5210
imp 5211 89
imp 2261 5179
all 5213
imp 5214 89
imp 455 5215
imp 5216 89
imp 5217 89
imp 1689 5218
imp 5219 89
imp 5212 5220
imp 5203 5221
all 5222
= 599 0
imp 5224 1617
+ 2362 17
= 5226 127
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
imp 998 5231
imp 5232 89
imp 3227 5233
imp 5234 89
imp 5225 5235
imp 5236 89
imp 2354 371
imp 503 5238
all 5239
imp 5240 89
imp 2261 5241
imp 5242 89
imp 5243 89
imp 371 5244
imp 5245 89
imp 2354 1391
all 5247
imp 5248 89
imp 503 5249
imp 5250 89
imp 5251 89
imp 2261 5252
imp 5253 89
imp 5246 5254
imp 5237 5255
all 5256
all 5257
spec 1647 127 1901
spec 5258 17 5259
spec 5223 5 5260
spec 5189 1 5261
mp 1634 5262 1901
mp 1520 5263 1901
mp 1642 5164 5264
intro 5265
mp 5163 1901 5266
intro 5267
gen 5268
mp 5095 5152 5269
intro 5270
dne 5271
mp 5093 1901 5272
intro 5273
gen 5274
mp 5088 5090 5275
intro 5276
dne 5277
mp 1651 1901 5278
intro 5279
subst 5063 0 5 4701 5067
mp 5049 5050 5281
intro 5282
mp 1651 1901 5283
intro 5284
mp 4437 5280 5285
intro 5286
dne 5287
intro 5288
gen 5289
gen 5290
intro 5291
gen 5292
mp 5033 5074 5293
mp 1655 5024 5294
intro 5295
imp 455 5179
all 5297
imp 5298 89
imp 455 5299
imp 5300 89
imp 5301 89
imp 584 5302
imp 5303 89
imp 5304 5160
imp 1689 1382
all 5306
imp 5307 89
imp 371 5308
imp 5309 89
imp 5310 89
imp 455 5311
imp 5312 89
imp 503 5179
all 5314
imp 5315 89
imp 455 5316
imp 5317 89
imp 5318 89
imp 371 5319
imp 5320 89
imp 5313 5321
all 5322
spec 1402 17 1901
spec 5323 127 5324
spec 5305 1 5325
+ 142 1436
= 1445 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
+ 142 3073
+ 282 2330
= 5335 5336
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5187 5304
imp 5343 5344
+ 282 3081
+ 127 2362
= 5346 5347
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 455 5204
all 5355
imp 5356 89
imp 1689 5357
imp 5358 89
imp 5359 89
imp 584 5360
imp 5361 89
imp 5362 5212
imp 5354 5363
all 5364
* 777 5
+ 142 5366
+ 127 2405
= 5367 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 584 5238
all 5376
imp 5377 89
imp 2261 5378
imp 5379 89
imp 5380 89
imp 503 5381
imp 5382 89
imp 5383 5246
imp 5375 5384
all 5385
all 5386
spec 1525 127 1901
spec 5387 5 5388
spec 5365 17 5389
spec 5345 1 5390
imp 4641 1344
+ 1436 5
= 5393 142
imp 5394 89
all 5395
imp 5396 89
imp 5397 89
imp 1572 5398
imp 5399 89
imp 1832 5400
imp 5401 89
imp 5392 5402
imp 5403 89
+ 17 3073
= 5405 5336
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5404 5412
imp 1363 4129
= 1365 282
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 466 5419
imp 5420 89
imp 328 5421
imp 5422 89
imp 5414 5423
imp 5424 89
+ 599 341
= 1422 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
all 5431
imp 5432 89
imp 5425 5433
all 5434
spec 1614 17 1901
spec 5435 127 5436
spec 5413 5 5437
mp 1634 5438 1901
mp 5334 5391 5439
mp 1520 5440 1901
mp 1512 5326 5441
intro 5442
intro 5443
gen 5444
gen 5445
gen 5446
gen 5447
mp 1648 5296 5448
intro 5449
imp 1343 206
+ 163 1
= 5452 142
imp 5453 89
imp 1531 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 580 5459
imp 5460 89
imp 5451 5461
imp 5462 89
imp 5463 89
all 5464
= 1329 282
imp 5466 89
imp 510 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 328 5472
imp 5473 89
imp 1549 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
spec 1557 17 1901
spec 5479 5 5480
+ 282 1469
= 1468 5482
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
spec 5487 1 1901
+ 5 70
* 17 0
+ 127 5492
= 5491 5493
spec 1606 0 1901
= 1422 1
+ 163 17
= 5497 1
* 127 0
+ 142 5499
= 1 5500
= 5500 1
= 5500 143
mul0 17
law 5504
refl 5493
law 5506
subst 5503 5492 0 5505 5507
subst 5502 3898 127 3904 5508
subst 5501 5493 127 5509 5507
= 5 127
imp 1343 5511
+ 341 17
= 5513 142
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 827 5518
imp 5519 89
imp 580 5520
imp 5521 89
imp 5512 5522
imp 5523 89
imp 1616 1363
= 162 282
imp 5526 89
imp 1572 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 447 5532
imp 5533 89
imp 5525 5534
imp 5535 89
imp 1616 4129
+ 1469 5
= 5538 282
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
imp 1531 5543
imp 5544 89
imp 447 5545
imp 5546 89
imp 5537 5547
imp 5548 89
imp 5549 5453
imp 5536 5550
imp 4641 1363
= 7 599
imp 5553 89
all 5554
imp 5555 89
= 3031 599
imp 5557 89
imp 5556 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 1832 5563
imp 5564 89
imp 5552 5565
imp 5566 89
imp 4641 2343
= 5393 599
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 1572 5573
imp 5574 89
imp 1832 5575
imp 5576 89
imp 5568 5577
imp 5578 89
imp 5579 1574
imp 5567 5580
all 5581
= 1532 606
imp 5583 89
imp 1531 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 580 5589
imp 5590 89
imp 1527 5591
imp 5592 89
imp 1343 2262
= 1346 606
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 510 5599
imp 5600 89
imp 580 5601
imp 5602 89
imp 5594 5603
imp 5604 89
= 1329 599
imp 5605 5606
imp 5593 5607
all 5608
all 5609
spec 1602 127 1901
spec 5610 17 5611
spec 5582 1 5612
spec 5551 5 5613
mp 5463 5614 1901
mp 5524 5615 1901
subst 5498 127 5493 5510 5616
+ 3887 5
= 1 5497
= 5497 42
refl 1365
law 5621
subst 5620 70 3887 4376 5622
subst 5619 1365 5618 5623 5622
+ 5 3887
spec 2996 3887 2997
= 1422 25
refl 5491
law 5628
subst 5627 70 3887 4376 5629
subst 5496 5625 5618 5626 5630
subst 5496 5618 1365 5624 5631
subst 5496 1365 5493 5617 5632
mp 5494 5495 5633
intro 5634
mp 1608 5490 5635
intro 5636
mp 5489 1901 5637
intro 5638
gen 5639
mp 5465 5481 5640
intro 5641
dne 5642
intro 5643
gen 5644
gen 5645
gen 5646
mp 1615 5450 5647
intro 5648
imp 1616 1343
+ 1563 1
= 5651 282
imp 5652 89
imp 1572 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 447 5658
imp 5659 89
imp 5650 5660
imp 5661 89
imp 5549 1536
imp 5662 5663
imp 447 5664
imp 5579 1577
imp 5567 5666
imp 1832 5667
all 5668
imp 5606 89
imp 510 5670
imp 5671 89
imp 5605 5672
imp 5593 5673
imp 580 5674
all 5675
all 5676
spec 1596 127 1901
spec 5677 17 5678
spec 5669 5 5679
spec 5665 1 5680
mp 580 5681 5141
mp 1543 5682 1901
mp 1357 5683 1901
mp 1330 1901 1901
intro 5685
intro 5686
mp 1332 5684 5687
intro 5688
dne 5689
mp 1330 1901 5690
intro 5691
= 532 1
mp 1345 1901 1901
intro 5694
intro 5695
mp 1356 1901 5696
intro 5697
dne 5698
mp 1343 5699 1901
spec 3 1 1901
= 532 13
= 436 1
* 0 5
spec 49 5 1901
= 436 3887
subst 5706 17 0 1901 4264
subst 5703 5704 0 5705 5707
refl 1329
law 5709
subst 5702 69 0 5708 5710
subst 5693 2 1 5701 5711
subst 5693 1 127 5700 5712
mp 1330 1901 5713
intro 5714
mp 1672 5692 5715
intro 5716
dne 5717
intro 5718
intro 5719
gen 5720
gen 5721
gen 5722
gen 5723
mp 1603 5649 5724
intro 5725
mp 1540 1901 1901
intro 5727
intro 5728
mp 1542 1901 5729
intro 5730
dne 5731
mp 580 5732 1901
= 532 142
imp 5734 89
imp 1622 5735
imp 5736 89
= 1623 282
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 1622 5742
imp 5743 89
imp 1562 5739
imp 5745 89
+ 4751 1
= 5747 599
imp 5748 89
imp 5556 5749
imp 5750 89
= 127 1
imp 1617 89
imp 5752 5753
+ 1563 5
= 5755 282
imp 5756 89
imp 598 5757
imp 5758 89
= 752 599
imp 5760 89
all 5761
imp 5762 89
+ 4751 17
= 5764 599
imp 5765 89
imp 5763 5766
imp 5767 89
+ 1434 1
= 5769 599
imp 5770 89
imp 5556 5771
imp 5772 89
= 142 5
imp 5774 1580
imp 5775 89
imp 5773 5776
imp 5768 5777
= 649 606
imp 5779 89
all 5780
imp 5781 89
* 599 282
+ 5783 127
= 5784 606
imp 5785 89
imp 5782 5786
imp 5787 89
= 7 606
imp 5789 89
all 5790
imp 5791 89
+ 3073 1
= 5793 606
imp 5794 89
imp 5792 5795
imp 5796 89
= 282 5
imp 5752 89
imp 5798 5799
imp 5800 89
imp 5797 5801
imp 5788 5802
all 5803
= 752 777
imp 5805 89
all 5806
imp 5807 89
* 606 599
+ 5809 17
= 5810 777
imp 5811 89
imp 5808 5812
imp 5813 89
= 7 777
imp 5815 89
all 5816
imp 5817 89
+ 3081 1
= 5819 777
imp 5820 89
imp 5818 5821
imp 5822 89
= 599 5
imp 5824 1580
imp 5825 89
imp 5823 5826
imp 5814 5827
all 5828
all 5829
= 752 810
imp 5831 89
all 5832
imp 5833 89
* 777 127
+ 5835 17
= 5836 810
imp 5837 89
imp 5834 5838
imp 5839 89
= 7 810
imp 5841 89
all 5842
imp 5843 89
+ 5366 1
= 5845 810
imp 5846 89
imp 5844 5847
imp 5848 89
imp 5849 1582
imp 5840 5850
all 5851
all 5852
all 5853
= 1564 1867
imp 5855 89
imp 1562 5856
imp 5857 89
= 1573 1867
imp 5859 89
imp 1572 5860
imp 5861 89
imp 5862 1582
imp 5858 5863
all 5864
all 5865
all 5866
all 5867
spec 1589 282 1901
spec 5868 142 5869
spec 5854 127 5870
spec 5830 5 5871
spec 5804 1 5872
spec 5778 17 5873
mp 5759 5874 1901
mp 5746 5875 1901
mp 1617 1901 1901
intro 5877
intro 5878
mp 5754 5876 5879
intro 5880
dne 5881
subst 5751 5 17 5882 1901
intro 5883
mp 1562 1901 1901
mp 5738 5885 1901
intro 5886
mp 5746 5884 5887
mp 1568 1901 5888
intro 5889
gen 5890
mp 5740 1901 5891
intro 5892
dne 5893
intro 5894
mp 5741 1901 1901
intro 5896
intro 5897
mp 5743 1901 5898
intro 5899
dne 5900
mp 5741 5895 5901
intro 5902
mp 1622 1901 1901
intro 5904
intro 5905
mp 5743 1901 5906
intro 5907
dne 5908
mp 1622 5903 5909
intro 5910
imp 1616 5190
imp 447 5744
imp 5913 89
imp 5912 5914
mp 5913 1901 1901
intro 5916
intro 5917
mp 5915 1901 5918
intro 5919
dne 5920
mp 447 5921 1901
mp 5744 5911 5922
intro 5923
mp 1533 1901 1901
intro 5925
intro 5926
mp 1535 1901 5927
intro 5928
dne 5929
mp 1533 5924 5930
intro 5931
mp 1531 1901 1901
intro 5933
intro 5934
mp 1535 1901 5935
intro 5936
dne 5937
mp 1531 5932 5938
intro 5939
mp 1536 5940 1901
mp 5737 1901 5941
intro 5942
gen 5943
mp 1538 5733 5944
intro 5945
dne 5946
intro 5947
intro 5948
intro 5949
gen 5950
gen 5951
gen 5952
gen 5953
mp 1597 5726 5954
intro 5955
= 282 208
imp 5957 89
all 5958
spec 425 142 1901
= 319 386
imp 5961 89
all 5962
imp 5963 89
= 319 648
imp 5965 89
all 5966
imp 5967 89
imp 2663 332
imp 5968 5969
spec 3116 183 3117
spec 5970 142 5971
imp 112 323
spec 190 0 1901
spec 5973 17 5974
mp 5134 5975 5136
mp 5964 5972 5976
intro 5885
intro 5978
mp 1567 1901 5979
intro 5980
dne 5981
mp 1562 5977 5982
mp 1832 5960 5983
= 142 17
imp 1578 89
imp 5985 5986
imp 5987 89
= 649 6
imp 5989 89
all 5990
imp 5991 89
* 208 142
+ 5993 127
= 5994 599
imp 5995 89
imp 5992 5996
imp 5997 89
* 208 17
+ 5999 5
= 6000 599
imp 6001 89
imp 188 6002
imp 6003 89
= 128 282
imp 6005 89
all 6006
imp 6007 89
= 2641 127
imp 6009 89
all 6010
imp 6011 89
= 3422 5
imp 6013 89
all 6014
imp 6015 89
= 8 599
imp 6017 89
all 6018
imp 6019 89
= 282 1
imp 6020 6021
imp 6016 6022
spec 229 142 1901
spec 6023 17 6024
= 752 183
imp 6026 89
all 6027
imp 6028 89
* 6 127
+ 6030 17
= 6031 606
+ 58 142
= 6033 606
imp 6034 451
imp 6032 6035
imp 6029 6036
= 649 386
imp 6038 89
all 6039
imp 6040 89
* 183 5
+ 6042 127
= 6043 777
* 183 1
+ 6045 282
= 6046 777
imp 6047 219
imp 6044 6048
imp 6041 6049
all 6050
= 1973 648
imp 6052 89
all 6053
imp 6054 89
+ 3670 142
= 6056 810
= 674 810
imp 6058 219
imp 6057 6059
imp 6055 6060
all 6061
all 6062
= 656 1867
= 659 1867
imp 6065 219
imp 6064 6066
imp 654 6067
all 6068
all 6069
all 6070
= 656 1953
= 659 1953
imp 6073 219
imp 6072 6074
imp 654 6075
all 6076
all 6077
all 6078
all 6079
spec 668 599 1901
spec 6080 1 6081
spec 6071 5 6082
spec 6063 127 6083
spec 6051 17 6084
spec 6037 142 6085
mp 188 6086 1901
mp 6001 6087 1901
mp 5995 6088 1901
mp 6012 6025 6089
= 1973 183
imp 6091 89
all 6092
imp 6093 89
* 6 282
+ 6095 142
= 6096 606
+ 58 17
= 6098 606
imp 6099 6020
imp 6097 6100
imp 6094 6101
= 2754 386
imp 6103 89
all 6104
imp 6105 89
+ 6042 282
= 6107 777
+ 6045 127
= 6109 777
imp 6110 219
imp 6108 6111
imp 6106 6112
all 6113
= 2882 648
imp 6115 89
all 6116
imp 6117 89
+ 3670 599
= 6119 810
imp 6120 6059
imp 6118 6121
all 6122
all 6123
spec 6071 127 6082
spec 6124 5 6125
spec 6114 142 6126
spec 6102 17 6127
mp 5992 6128 1901
mp 5995 6129 1901
mp 6001 6130 1901
mp 6008 6090 6131
mp 5985 1901 6132
+ 5993 5
= 5994 6134
= 3891 42
imp 6136 5985
+ 1 282
= 6138 13
imp 6139 5798
all 6140
spec 46 127 1901
spec 6141 5 6142
spec 6137 5993 6143
= 6096 1
= 606 1
= 6031 6098
refl 142
law 6148
subst 2343 142 17 6132 6149
refl 6000
law 6151
subst 6147 17 142 6150 6152
= 1 6031
subst 6154 6000 599 1901 6152
subst 6146 6000 6134 6153 6155
subst 6145 599 6134 6156 1901
mp 6135 6144 6157
mp 1578 6133 6158
intro 6159
intro 6160
mp 6001 1901 1901
intro 6162
intro 6163
mp 6003 1901 6164
intro 6165
dne 6166
mp 6001 6161 6167
intro 6168
mp 188 1901 1901
intro 6170
intro 6171
mp 6003 1901 6172
intro 6173
dne 6174
mp 188 6169 6175
intro 6176
+ 1045 17
= 6178 606
imp 6179 89
imp 2678 6180
imp 6181 89
subst 6182 282 208 1901 1901
mp 6004 6177 6183
intro 6184
mp 5995 1901 1901
intro 6186
intro 6187
mp 5997 1901 6188
intro 6189
dne 6190
mp 5995 6185 6191
intro 6192
mp 5992 1901 1901
intro 6194
intro 6195
mp 5997 1901 6196
intro 6197
dne 6198
mp 5992 6193 6199
intro 6200
+ 3136 142
= 6202 606
imp 6203 89
imp 2823 6204
imp 6205 89
subst 6206 282 208 1901 1901
mp 5998 6201 6207
mp 5988 1901 6208
intro 6209
gen 6210
mp 5959 5984 6211
intro 6212
dne 6213
intro 6214
intro 6215
gen 6216
gen 6217
gen 6218
gen 6219
gen 6220
gen 6221
mp 1590 5956 6222
intro 6223
= 1329 142
imp 6225 89
imp 510 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 332 6234
spec 1341 5 1901
spec 6235 1 6236
spec 2597 1 2598
spec 112 1 1901
mp 112 6238 6239
subst 206 0 1 1901 2603
mp 206 1901 6241
intro 6242
mp 2595 6240 6243
mp 332 6237 6244
imp 5465 89
imp 1616 206
imp 1577 89
all 6248
imp 6249 89
imp 447 6250
imp 6251 89
imp 6247 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
spec 6255 5 1901
imp 1536 5662
imp 1577 5567
all 6260
imp 5672 5593
all 6262
all 6263
spec 1547 127 1901
spec 6264 17 6265
spec 6261 5 6266
spec 6259 1 6267
mp 1333 6268 1901
mp 1543 6258 6269
intro 6270
mp 6257 1901 6271
intro 6272
gen 6273
mp 1335 1901 6274
intro 6275
dne 6276
mp 6246 1901 6277
intro 6278
gen 6279
mp 1338 6245 6280
intro 6281
dne 6282
mp 1556 1901 6283
intro 6284
= 0 0
imp 206 6286
* 5 0
+ 6288 1
= 6289 17
imp 6290 89
imp 466 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 332 6296
imp 6297 89
imp 6287 6298
imp 6299 89
spec 1554 0 1901
intro 2603
mp 6287 1901 6302
mp 332 3457 1901
mp 2594 6304 3466
intro 6305
dne 6306
intro 6307
mp 6297 6303 6308
intro 6309
mp 6300 6301 6310
intro 6311
mp 1556 1901 6312
intro 6313
mp 207 6285 6314
intro 6315
dne 6316
gen 6317
gen 6318
mp 1558 6224 6319
intro 6320
spec 3455 17 3456
= 319 183
imp 6323 89
all 6324
imp 6325 89
imp 201 332
imp 6326 6327
spec 3116 208 3117
spec 6328 17 6329
spec 5973 1 5974
mp 112 6331 6239
mp 323 6330 6332
mp 1332 1901 5145
intro 6334
dne 6335
mp 510 6333 6336
mp 580 6322 6337
refl 17
law 6339
subst 1344 17 0 1901 6340
mp 5129 6338 6341
intro 6342
dne 6343
intro 6344
mp 1527 1901 6345
spec 1537 1 1901
mp 1333 6347 1901
intro 6348
intro 6349
mp 1540 6346 6350
intro 6351
intro 6352
gen 6353
gen 6354
gen 6355
gen 6356
mp 1548 6321 6357
intro 6358
+ 127 69
+ 0 70
= 6360 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
spec 1432 1 1901
spec 1431 5 6369
+ 142 69
= 6371 6361
imp 6372 89
all 6373
imp 6374 89
imp 6375 89
all 6376
imp 6377 89
+ 142 70
= 6360 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
+ 142 163
+ 282 341
= 6387 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
+ 282 163
+ 17 341
= 6396 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
= 6387 6397
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6404 6411
imp 6395 6412
+ 282 1467
= 6414 1479
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
= 6414 1470
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 1477 6428
imp 6421 6429
all 6430
spec 1465 1 1901
spec 1464 5 6432
spec 6431 17 6433
spec 6413 0 6434
+ 127 70
= 6371 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
= 1422 6388
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6404 6450
spec 1489 1 1901
spec 1488 17 6452
spec 6451 5 6453
= 70 282
imp 6455 89
all 6456
imp 6457 89
+ 282 3073
+ 17 2330
= 6459 6460
imp 6461 89
all 6462
imp 6463 89
imp 6464 89
all 6465
imp 6466 89
imp 6467 6404
imp 6458 6468
= 341 599
imp 6470 89
all 6471
imp 6472 89
+ 127 3081
+ 17 2362
= 6474 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 1477
imp 6473 6483
all 6484
spec 1499 1 1901
spec 1498 127 6486
spec 6485 17 6487
spec 6469 5 6488
mp 1509 1901 1901
intro 6490
intro 6491
mp 1511 1901 6492
intro 6493
dne 6494
mp 584 1901 1901
intro 6496
intro 6497
mp 1508 6495 6498
intro 6499
dne 6500
mp 584 6489 6501
mp 1444 6502 1901
mp 6443 6454 6503
mp 6386 6435 6504
spec 1502 1 1901
spec 1501 17 6506
mp 503 1901 1901
intro 6508
intro 6509
mp 1511 1901 6510
intro 6511
dne 6512
mp 503 6507 6513
mp 6378 6505 6514
mp 6368 6370 6515
mp 371 1901 6516
mp 584 1901 6501
imp 1689 503
imp 455 6519
all 6520
imp 6521 89
imp 6458 6522
imp 6523 89
imp 6524 89
imp 4390 6525
mp 6524 1901 1901
intro 6527
intro 6528
mp 6526 1901 6529
intro 6530
dne 6531
mp 6521 1901 1901
intro 6533
intro 6534
mp 6523 6532 6535
intro 6536
dne 6537
spec 6520 1 6538
+ 282 69
= 6540 6361
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
spec 1431 127 6369
= 6540 6379
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
+ 599 163
= 6556 6388
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
= 6556 6397
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
all 6568
imp 6569 89
imp 6404 6570
imp 6563 6571
+ 606 1467
= 6573 1479
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
= 6573 1470
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 1477 6587
imp 6580 6588
all 6589
spec 1464 127 6432
spec 6590 17 6591
spec 6572 0 6592
+ 282 70
= 6371 6594
imp 6595 89
all 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
spec 6451 127 6453
= 70 599
imp 6603 89
all 6604
imp 6605 89
= 5346 6475
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 6613 6404
imp 6606 6614
= 341 606
imp 6616 89
all 6617
imp 6618 89
+ 127 5366
+ 17 2405
= 6620 6621
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 6628 1477
imp 6619 6629
all 6630
spec 1498 142 6486
spec 6631 17 6632
spec 6615 127 6633
mp 455 6634 1901
+ 142 2330
= 6459 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
+ 599 3081
= 6644 6475
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
+ 17 3081
+ 599 2362
= 6652 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6651 6660
+ 17 5366
= 6662 5368
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6628 6669
all 6670
spec 1489 142 1901
spec 6671 127 6672
spec 6661 17 6673
mp 6643 6674 1901
mp 5343 6635 6675
mp 6601 6602 6676
mp 6555 6593 6677
mp 503 6507 1901
mp 6378 6678 6679
mp 6547 6548 6680
mp 584 6539 6681
mp 455 6682 1901
intro 6683
intro 6684
gen 6685
mp 1514 6518 6686
intro 6687
mp 1517 6517 6688
intro 6689
intro 6690
intro 6691
gen 6692
gen 6693
gen 6694
gen 6695
mp 1526 6359 6696
intro 6697
+ 0 1469
= 1468 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
+ 17 5499
= 6707 1423
imp 6708 89
all 6709
imp 6710 89
spec 6704 0 1901
+ 5 5492
= 6713 6361
spec 6709 1 1901
= 6707 1
= 163 1
+ 0 163
= 1 6718
= 6718 1
+ 0 3887
spec 3 3887 1901
= 6718 2
refl 6361
law 6724
subst 6723 70 3887 4376 6725
subst 6720 6721 3887 6722 6726
subst 6719 6361 3887 6727 6725
subst 6717 3887 6361 6728 4376
subst 4375 70 5 1901 4378
subst 1579 70 6361 6729 6730
= 6707 25
refl 6713
law 6733
subst 6732 5492 0 5505 6734
subst 6716 3002 5 3008 6735
subst 6716 5 6361 6731 6736
mp 6714 6715 6737
intro 6738
mp 6711 6712 6739
intro 6740
mp 6706 1901 6741
intro 6742
gen 6743
mp 1214 1901 6744
intro 6745
dne 6746
intro 6747
gen 6748
gen 6749
mp 1503 6698 6750
intro 6751
+ 127 2330
= 5335 6753
imp 6754 89
all 6755
imp 6756 89
imp 6757 89
all 6758
imp 6759 89
+ 142 2362
= 5346 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
+ 599 5366
+ 282 2405
= 6769 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
* 606 436
+ 282 6778
= 6779 6761
imp 6780 89
all 6781
imp 6782 89
spec 6775 69 1901
* 599 69
+ 142 6785
* 599 70
+ 127 6787
= 6786 6788
spec 6781 70 1901
= 6779 1
* 4595 5
+ 142 6792
* 606 127
* 6794 17
+ 282 6795
= 6796 1
+ 282 4595
= 6798 1
= 5335 1
+ 127 4596
* 6794 5
+ 142 6802
= 6803 1
* 17 599
* 1 6805
+ 6806 127
* 606 163
+ 142 6808
= 1 6809
= 6809 1
+ 127 6806
spec 3892 6806 3893
= 6809 143
= 6808 1
* 599 3887
* 606 3705
= 6817 1
* 1 4595
* 5 6794
= 6820 59
* 1 606
= 2362 6822
spec 66 599 1901
spec 6823 17 6824
refl 6819
law 6826
subst 6821 4595 6805 6825 6827
* 1 599
* 6829 17
* 845 1
* 5 2362
= 6831 6832
spec 85 599 4869
spec 6833 17 6834
* 2330 17
* 3081 127
= 6837 1045
spec 6823 1 6824
refl 6836
law 6840
subst 6838 2330 6829 6839 6841
= 1 6837
* 3081 1
* 606 59
= 6844 6845
* 5366 1
* 777 59
= 6847 6848
all 6849
spec 86 599 1901
spec 6850 1 6851
spec 6846 17 6852
subst 6843 6836 6816 6853 6841
subst 6818 6836 6830 6842 6854
subst 6818 6830 6819 6835 6855
subst 6818 6819 6806 6828 6856
= 6808 2362
refl 6787
law 6859
subst 6858 70 3887 4376 6860
subst 6815 6816 6806 6857 6861
refl 6788
law 6863
subst 6814 6787 6806 6862 6864
subst 6811 6812 6807 6813 6865
subst 6810 6788 6807 6866 6864
= 6803 143
= 6802 1
* 6805 1
* 127 606
* 6871 5
= 6872 1
* 17 6829
* 127 845
= 6875 1
* 3887 599
spec 4898 599 4899
* 70 599
* 163 606
= 6880 6822
refl 6879
law 6882
subst 6881 70 3887 4376 6883
= 1 6880
spec 4770 599 4909
subst 6885 6879 6874 6886 6883
subst 6876 6879 6877 6884 6887
subst 6876 6877 6806 6878 6888
* 17 2330
* 127 3081
= 6891 341
refl 6890
law 6893
subst 6892 2330 6829 6839 6894
* 6871 1
* 127 2362
= 6896 6897
spec 4907 599 4908
spec 6898 1 6899
subst 6873 6890 6874 6895 6900
subst 6873 6874 6806 6889 6901
= 6802 64
refl 4596
law 6904
subst 6903 4595 6805 6825 6905
subst 6869 6870 6806 6902 6906
refl 6801
law 6908
subst 6868 4596 6806 6907 6909
subst 6804 6812 6807 6813 6910
subst 6804 6807 6788 6867 6911
+ 142 64
= 5335 6913
= 1 6794
refl 4595
law 6916
subst 6915 4595 282 1901 6917
refl 1437
law 6919
subst 6914 282 4595 6918 6920
subst 6800 6801 6788 6912 6921
subst 6799 1437 6788 6922 1901
+ 282 3887
= 6796 6924
refl 6793
law 6926
subst 6925 4595 282 1901 6927
subst 6797 1435 6788 6923 6928
* 5 6805
+ 6930 142
= 1 6796
+ 142 6930
= 2641 6138
spec 15 142 1901
spec 6934 6930 6935
= 6796 2641
= 6795 1
* 6805 5
* 6871 17
= 6940 1
* 17 924
* 17 606
* 127 6943
= 6944 1
* 4254 599
= 4891 4914
spec 4771 17 4772
spec 6947 599 6948
* 69 599
* 436 606
= 6951 6822
refl 6950
law 6953
subst 6952 69 4254 4257 6954
= 1 6951
= 1663 4846
spec 4907 5 4908
spec 6957 599 6958
subst 6956 6950 6942 6959 6954
subst 6945 6950 6946 6955 6960
subst 6945 6946 6930 6949 6961
* 17 3073
* 606 17
* 127 6964
= 6965 341
spec 6823 5 6824
refl 6963
law 6968
subst 6966 3073 924 6967 6969
spec 6898 5 6899
subst 6941 6963 6942 6970 6971
subst 6941 6942 6930 6962 6972
= 6795 3887
refl 6792
law 6975
subst 6974 4595 6805 6825 6976
subst 6938 6939 6930 6973 6977
subst 6937 6792 6930 6978 6927
subst 6797 6933 6931 6936 6979
subst 6932 6793 6931 6980 6927
= 6779 2641
= 6778 1
* 599 4254
* 606 1709
= 6985 1
* 5 4595
* 17 6794
= 6988 70
refl 6987
law 6990
subst 6989 4595 6805 6825 6991
* 924 17
* 6943 1
* 17 2362
= 6994 6995
spec 4771 599 4772
spec 6996 17 6997
* 3073 17
* 6964 127
= 7000 1045
refl 6999
law 7002
subst 7001 3073 924 6967 7003
= 1 7000
* 6964 1
* 606 70
= 7006 7007
spec 6850 5 6851
spec 7008 17 7009
subst 7005 6999 6984 7010 7003
subst 6986 6999 6993 7004 7011
subst 6986 6993 6987 6998 7012
subst 6986 6987 6930 6992 7013
= 6778 2362
refl 6785
law 7016
subst 7015 69 4254 4257 7017
subst 6983 6984 6930 7014 7018
refl 6786
law 7020
subst 6982 6785 6930 7019 7021
subst 6791 6933 6931 6936 7022
subst 6791 6931 6793 6981 7023
subst 6791 6793 6788 6929 7024
mp 6789 6790 7025
intro 7026
mp 6783 6784 7027
intro 7028
mp 6777 1901 7029
intro 7030
gen 7031
mp 1440 1901 7032
intro 7033
dne 7034
mp 6768 1901 7035
intro 7036
gen 7037
mp 1443 1901 7038
intro 7039
dne 7040
mp 6760 1901 7041
intro 7042
gen 7043
mp 1493 1901 7044
intro 7045
dne 7046
intro 7047
intro 7048
gen 7049
gen 7050
gen 7051
gen 7052
mp 1500 6752 7053
intro 7054
spec 5341 1 1901
= 1470 1468
spec 5329 5 1901
+ 142 3030
= 1 7059
refl 1468
law 7061
subst 7060 1468 1470 1901 7062
mp 7057 7058 7063
intro 7064
mp 5331 7056 7065
intro 7066
mp 5343 1901 7067
intro 7068
gen 7069
mp 1473 1901 7070
intro 7071
dne 7072
mp 5334 1901 7073
intro 7074
gen 7075
mp 1476 1901 7076
intro 7077
dne 7078
intro 7079
gen 7080
gen 7081
gen 7082
mp 1490 7055 7083
intro 7084
= 6459 6753
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
= 6644 6761
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
+ 606 5366
= 7100 6770
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
* 810 5
+ 777 7108
+ 599 2417
= 7109 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
* 777 148
+ 606 7118
= 7119 6770
imp 7120 89
all 7121
imp 7122 89
spec 7115 150 1901
* 606 150
+ 599 7125
* 606 25
+ 142 7127
= 7126 7128
spec 7121 25 1901
= 7119 1
+ 599 6794
+ 7132 3081
* 777 142
+ 606 7134
* 777 17
+ 7135 7136
= 7137 1
+ 282 6964
+ 7139 3081
+ 599 5835
+ 7141 7136
= 7142 1
+ 5346 6964
+ 599 7136
+ 7145 5835
= 7146 1
+ 6761 6964
+ 282 5366
+ 7149 5835
= 7150 1
+ 6943 142
+ 6822 7152
* 777 150
+ 282 7154
= 1 7155
= 7155 1
+ 6822 6943
+ 142 7158
+ 999 3333
+ 282 7160
= 7161 1
+ 142 6943
+ 6822 7163
+ 282 3333
+ 999 7165
+ 999 1
= 7166 7167
spec 6934 6943 6935
refl 7164
law 7170
subst 7168 7163 7152 7169 7171
+ 282 7167
+ 999 2641
= 7173 7174
+ 599 8
+ 5 3422
= 7176 7177
all 7178
spec 34 142 1901
spec 7179 6822 7180
spec 7175 6943 7181
subst 7162 7164 7153 7172 7182
= 7155 2641
= 7154 1
* 606 42
+ 5 127
* 777 7187
= 7188 1
+ 2362 6964
+ 5366 5835
= 7191 1
+ 6822 6964
+ 999 5835
= 7194 7167
* 1 777
= 2405 7196
spec 66 606 1901
spec 7197 17 7198
refl 7193
law 7200
subst 7195 6964 6943 7199 7201
+ 1 5835
= 7191 7203
spec 7197 1 7198
refl 7190
law 7206
subst 7204 2362 6822 7205 7207
subst 7192 7193 7158 7202 7208
* 777 8
+ 5366 2405
= 7210 7211
* 810 8
+ 7108 2417
= 7213 7214
all 7215
spec 74 606 1901
spec 7216 1 7217
spec 7212 17 7218
subst 7189 7190 7158 7209 7219
= 7154 2405
+ 1 127
= 128 7222
spec 15 17 1901
spec 7223 1 7224
refl 7127
law 7226
subst 7221 25 42 7225 7227
subst 7185 7186 7158 7220 7228
refl 7128
law 7230
subst 7184 7127 7158 7229 7231
subst 7157 7159 7153 7183 7232
subst 7156 7128 7153 7233 7231
+ 6822 142
+ 7235 6943
+ 999 282
+ 7237 3333
= 7238 1
+ 7237 1
= 7240 7174
* 17 810
+ 7242 5
+ 7243 1
+ 7242 8
= 7244 7245
all 7246
spec 23 6822 1901
spec 7247 142 7248
spec 7241 6943 7249
subst 7239 7164 7153 7172 7250
+ 7235 6964
+ 7237 5835
= 7253 7240
refl 7252
law 7255
subst 7254 6964 6943 7199 7256
= 7150 7203
= 7149 1
+ 142 6822
spec 6934 6822 6935
= 7149 2641
refl 6761
law 7263
subst 7262 2362 6822 7205 7264
subst 7259 7260 7235 7261 7265
refl 7148
law 7267
subst 7258 6761 7235 7266 7268
subst 7151 7252 7236 7257 7269
subst 7151 7236 7153 7251 7270
subst 7151 7153 7128 7234 7271
= 7146 7203
refl 7144
law 7274
subst 7273 5346 6761 1901 7275
subst 7147 7148 7128 7272 7276
+ 6943 282
+ 845 7278
= 1 7146
+ 845 282
+ 7281 6943
* 17 777
+ 7283 599
+ 7284 3333
= 7285 1
+ 282 6943
+ 845 7287
+ 599 3333
+ 7283 7289
+ 7283 1
= 7290 7291
+ 1 599
= 3422 7293
spec 15 282 1901
spec 7294 6943 7295
refl 7288
law 7297
subst 7292 7287 7278 7296 7298
+ 7284 1
+ 7283 3422
= 7300 7301
+ 3364 5
+ 7303 1
+ 3364 8
= 7304 7305
all 7306
spec 23 845 1901
spec 7307 282 7308
spec 7302 6943 7309
subst 7286 7288 7279 7299 7310
+ 7281 6964
+ 7284 5835
= 7313 7300
refl 7312
law 7315
subst 7314 6964 6943 7199 7316
= 7145 1
+ 282 845
spec 7294 845 7295
= 7145 3422
spec 7197 5 7198
refl 5346
law 7323
subst 7321 3081 845 7322 7324
subst 7318 7319 7281 7320 7325
subst 7273 5346 7281 7326 7275
subst 7147 7312 7282 7317 7327
subst 7147 7282 7279 7311 7328
subst 7280 7144 7279 7329 7275
+ 7278 845
+ 3333 599
+ 7332 7283
= 7333 1
+ 6943 7281
+ 3333 7291
+ 3333 1
+ 7283 7337
= 7336 7338
* 142 810
+ 7340 8
+ 7340 1
+ 5 7342
= 7341 7343
all 7344
spec 34 6943 1901
spec 7345 845 7346
spec 7339 282 7347
+ 6943 7319
+ 599 7283
+ 3333 7350
= 7351 7337
refl 7349
law 7353
subst 7352 7319 7281 7320 7354
+ 7332 1
+ 3333 3422
= 7356 7357
+ 7340 5
+ 7359 1
= 7360 7341
all 7361
spec 23 6943 1901
spec 7362 282 7363
spec 7358 845 7364
subst 7334 7349 7335 7355 7365
subst 7334 7335 7279 7348 7366
+ 7278 3081
+ 7332 7136
= 7369 7356
refl 7368
law 7371
subst 7370 3081 845 7322 7372
+ 1 7136
= 7142 7374
= 7141 1
= 7141 3422
refl 7139
law 7378
subst 7377 6964 6943 7199 7379
subst 7376 7287 7278 7296 7380
refl 7140
law 7382
subst 7375 7139 7278 7381 7383
subst 7143 7368 7331 7373 7384
subst 7143 7331 7279 7367 7385
subst 7143 7279 7144 7330 7386
subst 7143 7144 7128 7277 7387
= 7137 7374
refl 7133
law 7390
subst 7389 7132 7139 1901 7391
subst 7138 7140 7128 7388 7392
+ 6871 599
+ 845 7394
= 1 7137
+ 7394 845
* 142 777
+ 7398 606
+ 7399 7283
= 7400 1
+ 845 599
+ 6871 7402
+ 7398 7291
+ 7398 1
+ 7283 7405
= 7404 7406
* 282 810
+ 7408 8
+ 7408 1
+ 5 7410
= 7409 7411
all 7412
spec 34 6871 1901
spec 7413 845 7414
spec 7407 599 7415
+ 599 845
+ 6871 7417
+ 606 7283
+ 7398 7419
= 7420 7405
+ 1 606
= 3431 7422
spec 15 599 1901
spec 7423 845 7424
refl 7418
law 7426
subst 7421 7417 7402 7425 7427
+ 7399 1
+ 7398 3431
= 7429 7430
+ 7408 5
+ 7432 1
= 7433 7409
all 7434
spec 23 6871 1901
spec 7435 599 7436
spec 7431 845 7437
subst 7401 7418 7403 7428 7438
subst 7401 7403 7395 7416 7439
+ 7394 3081
+ 7399 7136
= 7442 7429
refl 7441
law 7444
subst 7443 3081 845 7322 7445
= 7135 1
+ 599 6871
spec 7423 6871 7424
= 7135 3431
spec 7197 127 7198
refl 7132
law 7452
subst 7450 6794 6871 7451 7453
subst 7447 7448 7394 7449 7454
subst 7389 7132 7394 7455 7391
subst 7138 7441 7397 7446 7456
subst 7138 7397 7395 7440 7457
subst 7396 7133 7395 7458 7391
+ 845 6871
+ 599 7460
+ 7283 7398
+ 606 7462
= 7463 1
+ 845 7448
+ 606 7398
+ 7283 7466
= 7467 7291
refl 7465
law 7469
subst 7468 7448 7394 7449 7470
+ 606 7291
+ 7283 3431
= 7472 7473
+ 777 8
+ 777 1
+ 5 7476
= 7475 7477
all 7478
spec 34 599 1901
spec 7479 845 7480
spec 7474 6871 7481
subst 7464 7465 7395 7471 7482
= 7119 3431
= 7118 1
* 606 7187
+ 17 142
* 777 7487
= 7488 1
+ 3081 6794
+ 7136 7134
= 7491 1
+ 845 6794
+ 7283 7134
= 7494 7291
refl 7493
law 7496
subst 7495 6794 6871 7451 7497
+ 1 7134
= 7491 7499
refl 7490
law 7501
subst 7500 3081 845 7322 7502
subst 7492 7493 7460 7498 7503
* 777 25
+ 7136 2405
= 7505 7506
spec 7216 5 7217
spec 7507 127 7508
subst 7489 7490 7460 7504 7509
= 7118 2405
spec 3892 5 3893
refl 7125
law 7513
subst 7511 150 7187 7512 7514
subst 7485 7486 7460 7510 7515
refl 7126
law 7517
subst 7484 7125 7460 7516 7518
subst 7131 7461 7395 7483 7519
subst 7131 7395 7133 7459 7520
subst 7131 7133 7128 7393 7521
mp 7129 7130 7522
intro 7523
mp 7123 7124 7524
intro 7525
mp 7117 1901 7526
intro 7527
gen 7528
mp 6764 1901 7529
intro 7530
dne 7531
mp 7107 1901 7532
intro 7533
gen 7534
mp 6767 1901 7535
intro 7536
dne 7537
mp 7099 1901 7538
intro 7539
gen 7540
mp 1440 1901 7541
intro 7542
dne 7543
mp 7092 1901 7544
intro 7545
gen 7546
mp 1443 1901 7547
intro 7548
dne 7549
intro 7550
intro 7551
gen 7552
gen 7553
gen 7554
gen 7555
mp 1466 7085 7556
intro 7557
+ 127 161
= 1469 7559
imp 7560 89
all 7561
imp 7562 89
= 1469 161
imp 7564 89
all 7565
imp 7566 89
+ 142 5
= 1436 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 4010
imp 4014 7573
= 2330 18
imp 7575 89
all 7576
imp 7577 89
imp 7578 4032
imp 2334 7579
all 7580
spec 1420 127 1901
spec 7581 17 7582
spec 7574 163 7583
= 163 163
spec 7565 5 1901
refl 163
law 7587
mp 7585 7586 7588
intro 7589
mp 7567 7584 7590
= 341 1422
spec 7561 1 1901
= 1467 1
= 1 7559
refl 1422
law 7596
subst 7595 1422 1423 1901 7597
+ 0 1467
= 1 7599
= 7599 1
+ 0 1045
spec 3 1045 1901
= 7599 2
refl 1423
law 7605
subst 7604 341 1045 4875 7606
subst 7601 7602 1045 7603 7607
subst 7600 1423 1045 7608 7606
subst 7594 1045 1423 7609 4875
subst 7594 1423 1422 7598 7610
mp 7592 7593 7611
intro 7612
mp 7563 7591 7613
mp 1494 1901 7614
intro 7615
gen 7616
mp 1426 1901 7617
intro 7618
dne 7619
mp 345 1901 7620
intro 7621
gen 7622
mp 1429 1901 7623
intro 7624
dne 7625
intro 7626
gen 7627
gen 7628
mp 1433 7558 7629
intro 7630
+ 5 17
= 341 7632
imp 7633 89
all 7634
imp 7635 89
= 1469 18
imp 7637 89
all 7638
imp 7639 89
imp 7640 1795
imp 4176 7641
= 1436 18
imp 7643 89
all 7644
imp 7645 89
imp 7646 4014
imp 4185 7647
all 7648
spec 1415 17 1901
spec 7649 1 7650
spec 7642 5 7651
mp 1411 7652 1901
spec 2996 1 2997
subst 1795 8 13 7654 1901
mp 7636 7653 7655
intro 7656
intro 7657
gen 7658
gen 7659
gen 7660
mp 1421 7631 7661
intro 7662
+ 127 17
= 1469 7664
imp 7665 89
all 7666
+ 142 127
+ 7668 1
= 7669 142
imp 7670 89
all 7671
imp 7672 89
spec 102 142 1901
subst 2334 0 17 6341 7674
intro 7675
= 128 0
imp 7677 89
all 7678
imp 7679 89
spec 1317 17 1901
+ 127 142
+ 7682 1
+ 0 142
= 7683 7684
imp 7685 89
all 7686
imp 7687 89
+ 7568 1
+ 0 5
= 7689 7690
imp 7691 89
all 7692
imp 7693 89
= 143 0
imp 7695 89
all 7696
imp 7697 89
imp 7694 7698
+ 562 1
= 7700 18
imp 7701 89
all 7702
imp 7703 89
= 2641 17
imp 7705 89
all 7706
imp 7707 89
imp 7704 7708
all 7709
spec 181 17 1901
spec 7710 0 7711
spec 7699 127 7712
= 7669 7684
imp 7714 89
all 7715
imp 7716 89
= 7683 7668
imp 7718 89
all 7719
imp 7720 89
+ 142 282
+ 7722 1
+ 282 142
= 7723 7724
imp 7725 89
all 7726
imp 7727 89
+ 7724 1
= 7729 5
imp 7730 89
all 7731
imp 7732 89
= 7723 5
imp 7734 89
all 7735
imp 7736 89
imp 7733 7737
imp 7728 7738
+ 0 127
+ 282 599
+ 7741 1
= 7742 17
imp 7743 89
all 7744
imp 7745 89
= 7742 5
imp 7747 89
all 7748
imp 7749 89
imp 123 7750
imp 7746 7751
all 7752
+ 17 127
spec 140 7754 1901
spec 7753 7664 7755
spec 7739 7740 7756
= 7754 7664
= 7682 1
imp 7759 7737
spec 125 7754 1901
spec 7760 7664 7761
= 1 7668
spec 3892 17 3893
refl 7664
law 7765
subst 7763 7664 7754 7764 7766
mp 7758 7762 7767
mp 7721 7757 7768
= 143 7684
imp 7770 89
all 7771
imp 7772 89
= 7729 282
imp 7774 89
all 7775
imp 7776 89
imp 2645 7733
imp 7777 7778
+ 599 282
+ 7780 1
= 7781 17
imp 7782 89
all 7783
imp 7784 89
= 7781 5
imp 7786 89
all 7787
imp 7788 89
imp 123 7789
imp 7785 7790
all 7791
spec 140 7664 1901
spec 7792 127 7793
spec 7779 7740 7794
mp 7673 7795 1901
= 127 7740
imp 2650 2645
spec 125 127 1901
spec 7798 7740 7799
= 1 7684
spec 3 127 1901
refl 7740
law 7803
subst 7801 7740 127 7802 7804
mp 7797 7800 7805
mp 7773 7796 7806
mp 7717 7769 7807
mp 7688 7713 7808
mp 7680 7681 7809
mp 1343 7676 7810
intro 7811
= 5769 142
imp 7813 89
all 7814
imp 7815 89
= 7669 1434
imp 7817 89
all 7818
imp 7819 89
= 7729 4595
imp 7821 89
all 7822
imp 7823 89
+ 4595 1
= 7825 5
imp 7826 89
all 7827
imp 7828 89
imp 7829 7733
imp 7824 7830
spec 7792 1469 7793
spec 7831 127 7832
= 7664 1469
= 7668 1
imp 7835 7733
spec 125 7664 1901
spec 7836 1469 7837
= 1 1434
refl 1469
law 7840
subst 7839 1469 7664 1901 7841
mp 7834 7838 7842
mp 7820 7833 7843
= 3031 142
imp 7845 89
all 7846
imp 7847 89
= 5769 3030
imp 7849 89
all 7850
imp 7851 89
= 7825 3040
imp 7853 89
all 7854
imp 7855 89
imp 3049 7829
imp 7856 7857
+ 6794 1
= 7859 17
imp 7860 89
all 7861
imp 7862 89
= 7859 5
imp 7864 89
all 7865
imp 7866 89
imp 123 7867
imp 7863 7868
all 7869
spec 140 1469 1901
spec 7870 1467 7871
spec 7858 127 7872
= 2641 282
imp 7874 89
all 7875
imp 7876 89
= 3422 599
imp 7878 89
all 7879
imp 7880 89
= 7825 3073
imp 7882 89
all 7883
imp 7884 89
imp 123 7885
imp 7881 7886
= 3431 606
imp 7888 89
all 7889
imp 7890 89
+ 6964 1
= 7892 3081
imp 7893 89
all 7894
imp 7895 89
imp 123 7896
imp 7891 7897
all 7898
= 7476 127
imp 7900 89
all 7901
imp 7902 89
+ 7136 1
= 7904 163
imp 7905 89
all 7906
imp 7907 89
imp 123 7908
imp 7903 7909
all 7910
all 7911
spec 172 142 1901
spec 7912 142 7913
spec 7899 1 7914
spec 7887 5 7915
spec 107 142 1901
mp 7877 7916 7917
imp 375 367
spec 221 5 1901
spec 7919 1 7920
mp 215 7921 1901
mp 219 7918 7922
mp 7852 7873 7923
= 1467 127
spec 3133 127 3134
mp 7925 7926 1901
mp 7848 7924 7927
mp 7816 7844 7928
mp 7673 7812 7929
mp 4950 1901 7930
intro 7931
= 2330 142
imp 7933 89
all 7934
imp 7935 89
spec 7934 1 1901
= 5327 7668
+ 1 3073
= 7939 3891
= 3073 142
imp 7940 7941
+ 1 6964
= 7943 13
= 6964 5
imp 7944 7945
all 7946
spec 46 1436 1901
spec 7947 127 7948
spec 7942 142 7949
= 6459 1
+ 3030 1436
+ 3040 3073
= 7953 1
* 282 25
* 599 150
= 7956 1
= 7956 2330
refl 7955
law 7959
subst 7958 25 5 1901 7960
subst 7957 1434 7668 1901 7961
= 1 7956
* 599 128
+ 3040 2330
= 7964 7965
* 606 8
+ 3081 2362
= 7967 7968
all 7969
spec 74 282 1901
spec 7970 17 7971
spec 7966 1 7972
subst 7963 7955 7952 7973 7960
subst 7954 7955 7668 7962 7974
= 6459 7939
= 1 3040
refl 3030
law 7978
subst 7977 3030 142 1901 7979
refl 5327
law 7981
subst 7976 142 3030 7980 7982
subst 7951 7952 7668 7975 7983
mp 7938 7950 7984
mp 4947 7937 7985
intro 7986
mp 7936 1901 7987
intro 7988
gen 7989
mp 122 1901 7990
intro 7991
dne 7992
mp 4950 1901 7993
intro 7994
mp 215 7932 7995
intro 7996
dne 7997
mp 4950 1901 7998
intro 7999
gen 8000
mp 7667 1901 8001
intro 8002
dne 8003
mp 4176 1901 8004
intro 8005
gen 8006
mp 344 1901 8007
intro 8008
dne 8009
intro 8010
intro 8011
gen 8012
gen 8013
gen 8014
mp 1416 7663 8015
intro 8016
mp 1387 1901 1901
intro 8018
intro 8019
mp 1389 1901 8020
intro 8021
dne 8022
mp 371 1901 1901
intro 8024
intro 8025
mp 1386 8023 8026
intro 8027
dne 8028
mp 371 1901 8029
mp 1389 1901 6510
intro 8031
dne 8032
mp 503 1901 8033
imp 584 503
imp 455 8035
all 8036
imp 8037 89
imp 4269 8038
imp 8039 89
imp 8040 89
imp 4390 8041
mp 8040 1901 1901
intro 8043
intro 8044
mp 8042 1901 8045
intro 8046
dne 8047
mp 8037 1901 1901
intro 8049
intro 8050
mp 8039 8048 8051
intro 8052
dne 8053
spec 8036 1 8054
mp 584 8055 1901
mp 503 8056 1901
intro 8057
intro 8058
gen 8059
mp 1393 8034 8060
intro 8061
mp 1396 8030 8062
intro 8063
intro 8064
gen 8065
gen 8066
gen 8067
mp 1403 8017 8068
intro 8069
imp 1357 89
all 8071
imp 8072 89
imp 5549 89
all 8074
imp 8075 89
spec 8074 1 1901
imp 1536 5549
imp 1577 5579
all 8079
imp 5672 5605
all 8081
all 8082
spec 1361 127 1901
spec 8083 17 8084
spec 8080 5 8085
spec 8078 1 8086
mp 1333 8087 1901
mp 1357 8077 8088
intro 8089
mp 8076 1901 8090
intro 8091
gen 8092
mp 1335 1901 8093
intro 8094
dne 8095
mp 8073 1901 8096
intro 8097
gen 8098
mp 1338 6245 8099
intro 8100
dne 8101
mp 1379 1901 8102
intro 8103
= 5 5
imp 206 8105
+ 59 17
= 8107 17
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 201 8112
imp 8113 89
imp 332 8114
imp 8115 89
imp 8106 8116
imp 8117 89
spec 1377 5 1901
intro 2918
mp 8106 1901 8120
mp 8115 8121 6308
intro 8122
mp 8118 8119 8123
intro 8124
mp 1379 1901 8125
intro 8126
mp 207 8104 8127
intro 8128
dne 8129
gen 8130
gen 8131
mp 1381 8070 8132
intro 8133
mp 1345 1901 6345
mp 510 1901 6336
spec 1348 5 1901
mp 1332 1901 5687
intro 8138
dne 8139
mp 1330 8137 8140
intro 8141
mp 1350 8136 8142
intro 8143
intro 8144
mp 1354 8135 8145
intro 8146
intro 8147
gen 8148
gen 8149
gen 8150
gen 8151
mp 1362 8134 8152
intro 8153
spec 425 1 1901
mp 332 8155 1901
imp 5459 89
all 8157
imp 8158 89
imp 5472 89
all 8160
imp 8161 89
subst 1264 5 208 1901 2918
= 7 183
imp 8164 89
all 8165
imp 8166 89
+ 6045 5
= 8168 142
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
imp 8175 89
all 8176
spec 403 1 1901
spec 402 17 8178
+ 3670 1
= 8180 282
imp 8181 89
imp 5112 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
= 7 650
imp 8191 89
all 8192
imp 8193 89
+ 655 1
= 8195 599
imp 8196 89
imp 8194 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
spec 8203 1 1901
imp 673 8170
imp 8207 89
spec 8185 5 1901
mp 673 1901 1901
mp 8169 8210 1901
intro 8211
mp 8208 8209 8212
intro 8213
mp 8187 8206 8214
intro 8215
mp 8205 1901 8216
intro 8217
gen 8218
mp 8171 1901 8219
intro 8220
dne 8221
intro 8222
mp 8172 1901 1901
intro 8224
intro 8225
mp 8174 1901 8226
intro 8227
dne 8228
mp 8172 8223 8229
intro 8230
mp 8167 1901 1901
intro 8232
intro 8233
mp 8174 1901 8234
intro 8235
dne 8236
mp 8167 8231 8237
intro 8238
mp 8175 8239 1901
mp 8190 1901 8240
intro 8241
gen 8242
mp 8177 8179 8243
intro 8244
dne 8245
subst 8162 208 5 8163 8246
mp 8159 1901 8247
intro 8248
gen 8249
mp 211 8156 8250
intro 8251
dne 8252
intro 8253
gen 8254
gen 8255
mp 1342 8154 8256
intro 8257
mp 102 1901 4707
spec 92 1 1901
mp 92 1901 8260
intro 1901
intro 8262
gen 8263
mp 1321 8261 8264
intro 8265
mp 1324 8259 8266
intro 8267
gen 8268
mp 1328 8258 8269
intro 8270
spec 229 1 1901
spec 228 0 8272
mp 1316 8273 1901
mp 112 8274 6239
intro 8275
gen 8276
mp 1318 8271 8277
intro 8278
= 51 1
imp 8280 89
imp 1274 8281
spec 204 51 1901
spec 8282 1 8283
mp 1274 1901 1901
intro 8285
intro 8286
mp 1280 1901 8287
intro 8288
dne 8289
mp 1274 8284 8290
subst 1275 1 51 1901 3465
mp 8280 8291 8292
intro 8293
spec 1309 1 1901
mp 1308 8295 1901
mp 967 8294 8296
intro 8297
intro 8298
gen 8299
mp 1313 8279 8300
intro 8301
spec 1303 1 1901
spec 1302 51 8303
mp 1308 8304 1901
mp 97 8305 4410
intro 8306
gen 8307
mp 1310 8302 8308
intro 8309
imp 367 1579
imp 136 8311
spec 229 5 1901
spec 8312 1 8313
mp 1215 3414 1901
mp 207 8315 1901
mp 123 8314 8316
spec 1293 1 1901
spec 1292 5 8318
mp 371 8319 1901
mp 4437 8320 1901
mp 219 8317 8321
mp 119 1901 8322
intro 8323
subst 119 0 5 4701 1901
intro 8325
= 48 17
imp 8327 89
all 8328
imp 8329 89
spec 1299 5 1901
subst 503 1 0 1901 1901
mp 8330 8331 8332
mp 1363 8326 8333
subst 1275 1 5 8334 3465
mp 119 1901 8335
intro 8336
mp 207 8324 8337
intro 8338
dne 8339
mp 119 1901 8340
intro 8341
subst 1579 0 1 3466 1901
intro 8343
spec 1299 1 1901
subst 371 5 0 1901 1901
mp 1298 8345 8346
mp 206 8344 8347
mp 119 1901 8348
intro 8349
mp 4437 8342 8350
intro 8351
dne 8352
intro 8353
intro 8354
gen 8355
gen 8356
mp 1304 8310 8357
intro 8358
spec 49 1 1901
= 1 5704
refl 48
law 8362
subst 8361 48 5 1901 8363
subst 1579 48 0 8360 8364
mp 1363 1901 8365
intro 8366
gen 8367
mp 1297 1901 8368
intro 8369
dne 8370
intro 8371
gen 8372
mp 1300 8359 8373
intro 8374
= 5452 17
imp 8376 89
all 8377
imp 8378 89
= 128 163
imp 8380 89
all 8381
imp 8382 89
= 143 161
imp 8384 89
all 8385
imp 8386 89
= 162 5
imp 8388 89
all 8389
imp 8390 89
imp 8391 722
imp 8387 8392
imp 123 2645
imp 7708 8394
all 8395
spec 140 17 1901
spec 8396 70 8397
spec 8393 5 8398
= 143 1467
imp 8400 89
all 8401
imp 8402 89
imp 332 8403
spec 362 17 1901
spec 8404 1 8405
mp 332 8406 6244
mp 8383 8399 8407
imp 6717 8391
spec 125 70 1901
spec 8409 5 8410
mp 1212 8411 1901
mp 8379 8408 8412
intro 8413
= 163 341
subst 8415 1 0 1901 4378
subst 6717 5492 0 5505 8416
subst 1579 70 0 8417 6730
mp 1363 1901 8418
intro 8419
mp 207 8414 8420
mp 132 1901 8421
intro 8422
gen 8423
mp 1214 1901 8424
intro 8425
dne 8426
intro 8427
intro 8428
gen 8429
gen 8430
mp 1294 8375 8431
intro 8432
= 5 51
imp 8434 89
mp 1278 1901 1901
intro 8436
intro 8437
mp 1280 1901 8438
intro 8439
dne 8440
spec 1277 5 8441
mp 1215 8442 1901
= 51 5
spec 8282 5 8283
mp 1262 1901 1901
intro 8446
intro 8447
mp 1269 1901 8448
intro 8449
dne 8450
mp 1262 8445 8451
subst 1264 5 51 1901 2918
mp 8444 8452 8453
intro 8454
mp 8435 8443 8455
intro 8456
mp 1282 1901 8457
mp 1283 8458 4432
intro 8459
intro 8460
intro 8461
gen 8462
gen 8463
mp 1290 8433 8464
intro 8465
imp 1227 939
all 8467
all 8468
imp 8469 1246
imp 8470 89
imp 8471 89
imp 262 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
imp 8477 89
all 8478
imp 8479 89
spec 56 1 1901
s 4226
+ 8482 1
= 8483 1232
imp 8484 89
all 8485
imp 8486 89
+ 1237 4226
= 17 8488
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 8487 8493
imp 8494 89
imp 8495 89
imp 8469 8496
imp 8497 89
imp 8498 89
imp 262 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 966 8507
spec 917 1 1901
spec 916 0 8509
spec 8508 51 8510
spec 317 1 1901
mp 317 8511 8512
subst 8480 55 1 8481 8513
gen 8514
mp 1258 8466 8515
intro 8516
imp 2404 89
all 8518
imp 770 2057
all 8520
all 8521
imp 8522 864
imp 8523 89
imp 8524 89
imp 262 8525
imp 8526 89
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
all 8534
imp 8535 89
spec 922 282 1901
spec 8536 1 8537
s 3040
+ 8539 1
= 8540 1976
imp 8541 89
all 8542
imp 8543 89
+ 1981 3040
= 17 8545
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 8544 8550
imp 8551 89
imp 8552 89
imp 1972 8553
imp 8554 89
imp 8555 89
imp 262 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
all 8562
imp 8563 89
* 606 142
s 8565
+ 8566 1
= 8567 2063
imp 8568 89
all 8569
imp 8570 89
+ 2068 8565
= 17 8572
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
imp 8571 8577
imp 8578 89
imp 8579 89
imp 2060 8580
imp 8581 89
imp 8582 89
imp 262 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 2553 7594
imp 8591 8592
= 752 2151
imp 8594 89
all 8595
imp 8596 89
+ 2156 127
= 17 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8597 8603
imp 8604 89
imp 8605 89
imp 2148 8606
imp 8607 89
imp 8608 89
imp 262 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 8614 89
all 8615
imp 8616 89
imp 8617 119
imp 2176 8618
all 8619
imp 2235 1069
imp 8621 89
imp 8622 89
imp 262 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 2246 119
imp 8631 8632
all 8633
all 8634
spec 1085 599 1901
spec 8635 142 8636
spec 8620 341 8637
spec 8593 17 8638
imp 598 2057
all 8640
all 8641
s 3670
= 8567 8643
imp 8644 89
all 8645
imp 8646 89
* 1 8643
+ 8648 8565
= 17 8649
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 8647 8654
imp 8655 89
imp 8656 89
imp 8642 8657
imp 8658 89
imp 8659 89
imp 262 8660
imp 8661 89
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
+ 1953 606
= 184 8669
imp 8670 89
all 8671
imp 8672 89
imp 8673 2057
all 8674
all 8675
s 6794
+ 8677 1
+ 810 282
s 8679
* 8680 5
s 8681
= 8678 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 6794
= 17 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8686 8693
imp 8694 89
imp 8695 89
imp 8676 8696
imp 8697 89
imp 8698 89
imp 262 8699
imp 8700 89
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
all 8705
imp 8706 89
imp 2772 8707
imp 770 2145
all 8709
all 8710
imp 8711 864
imp 8712 89
imp 8713 89
imp 262 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
+ 2041 599
= 184 8723
imp 8724 89
all 8725
imp 8726 89
imp 8727 2145
all 8728
all 8729
s 5835
+ 8731 1
+ 1867 142
s 8733
* 8734 5
s 8735
= 8732 8736
imp 8737 89
all 8738
imp 8739 89
* 1 8736
+ 8741 5835
= 17 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8740 8747
imp 8748 89
imp 8749 89
imp 8730 8750
imp 8751 89
imp 8752 89
imp 262 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8722 8761
all 8762
= 2754 2063
imp 8764 89
all 8765
imp 8766 89
+ 2068 599
= 17 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8767 8773
imp 8774 89
imp 8775 89
imp 2737 8776
imp 8777 89
imp 8778 89
imp 262 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 2889 8606
imp 8788 89
imp 8789 89
imp 262 8790
imp 8791 89
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 770 2218
all 8799
all 8800
imp 8801 864
imp 8802 89
imp 8803 89
imp 262 8804
imp 8805 89
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
all 8810
imp 8811 89
+ 2129 599
= 184 8813
imp 8814 89
all 8815
imp 8816 89
imp 8817 2218
all 8818
all 8819
+ 1953 142
s 8821
* 8822 5
s 8823
= 1127 8824
imp 8825 89
all 8826
imp 8827 89
* 1 8824
+ 8829 1125
= 17 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 8828 8835
imp 8836 89
imp 8837 89
imp 8820 8838
imp 8839 89
imp 8840 89
imp 262 8841
imp 8842 89
imp 8843 89
all 8844
imp 8845 89
imp 8846 89
all 8847
imp 8848 89
imp 8812 8849
all 8850
all 8851
imp 8798 8852
v n15
* 5 8854
s 8855
+ 8856 1
= 8857 288
imp 8858 89
all 8859
imp 8860 89
+ 293 8855
= 142 8862
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 8861 8867
imp 8868 89
imp 281 8869
imp 770 8870
all 8871
all 8872
imp 8873 864
imp 8874 89
imp 8875 89
imp 262 8876
imp 8877 89
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
all 8882
imp 8883 89
imp 1121 8870
all 8885
all 8886
imp 8887 1145
imp 8888 89
imp 8889 89
imp 262 8890
imp 8891 89
imp 8892 89
all 8893
imp 8894 89
imp 8895 89
all 8896
imp 8897 89
imp 8884 8898
all 8899
all 8900
imp 8722 8901
all 8902
spec 1162 599 1901
spec 8903 282 8904
spec 8853 127 8905
mp 8787 8906 1901
spec 8763 5 8907
spec 8708 1 8908
mp 2404 8909 1901
subst 8668 562 142 1901 8910
mp 8564 8639 8911
mp 2001 8912 1901
= 341 341
= 1469 1467
imp 8915 89
spec 8916 1 1901
mp 8914 8917 4656
intro 8918
subst 4014 341 17 8913 8919
mp 1494 1901 8920
intro 8921
gen 8922
mp 8519 8538 8923
intro 8924
dne 8925
mp 345 1901 8926
intro 8927
gen 8928
mp 146 1901 8929
intro 8930
dne 8931
intro 8932
intro 8933
intro 8934
gen 8935
gen 8936
gen 8937
gen 8938
gen 8939
mp 1223 8517 8940
intro 8941
+ 777 876
= 184 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 1102
all 8948
all 8949
+ 599 648
s 8951
* 8952 5
s 8953
= 1127 8954
imp 8955 89
all 8956
imp 8957 89
* 1 8954
+ 8959 1125
= 17 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8958 8965
imp 8966 89
imp 8967 89
imp 8950 8968
imp 8969 89
imp 8970 89
imp 262 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 3580 8979
all 8980
imp 1158 8981
all 8982
imp 266 1014
all 8984
all 8985
imp 8986 955
imp 8987 89
imp 8988 89
imp 262 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
+ 606 0
= 184 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 1014
all 9003
all 9004
s 1563
+ 9006 1
+ 282 0
s 9008
* 9009 5
s 9010
= 9007 9011
imp 9012 89
all 9013
imp 9014 89
* 1 9011
+ 9016 1563
= 17 9017
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
imp 9015 9022
imp 9023 89
imp 9024 89
imp 9005 9025
imp 9026 89
imp 9027 89
imp 262 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 8997 9036
all 9037
ind 1158
+ 777 0
= 184 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 1102
all 9045
all 9046
+ 599 0
s 9048
* 9049 5
s 9050
= 752 9051
imp 9052 89
all 9053
imp 9054 89
* 1 9051
+ 9056 127
= 17 9057
imp 9058 89
all 9059
imp 9060 89
imp 9061 89
imp 9055 9062
imp 9063 89
imp 9064 89
imp 9047 9065
imp 9066 89
imp 9067 89
imp 262 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 266 1102
all 9077
all 9078
imp 9079 955
imp 9080 89
imp 9081 89
imp 262 9082
imp 9083 89
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 9090 967
spec 969 127 1901
spec 9091 1 9092
mp 8997 9093 1901
subst 1275 1 51 9094 3465
spec 53 5 1901
subst 5051 51 1 9095 9096
subst 4166 59 5 9097 4171
imp 598 1102
all 9099
all 9100
= 1973 8643
imp 9102 89
all 9103
imp 9104 89
+ 8648 282
= 17 9106
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
imp 9105 9111
imp 9112 89
imp 9113 89
imp 9101 9114
imp 9115 89
imp 9116 89
imp 262 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9122 89
all 9123
imp 9124 89
= 1 3898
add0 17
law 9127
refl 3004
law 9129
subst 9126 3004 17 9128 9130
subst 9125 17 3004 9131 1901
subst 9076 5 59 9098 9132
intro 9133
gen 9134
mp 9038 9039 9135
imp 3515 1883
all 9137
all 9138
imp 9139 3535
imp 9140 89
imp 9141 89
imp 262 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
= 5 6829
imp 9151 89
imp 2028 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9150 9157
imp 3363 983
imp 9159 89
imp 9160 89
imp 262 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
= 5 6822
imp 9170 89
imp 2772 9171
imp 9172 89
imp 9173 89
all 9174
imp 9175 89
imp 9169 9176
all 9177
spec 1055 142 1901
spec 9178 5 9179
spec 9158 1 9180
mp 3580 9181 1901
+ 810 1974
= 184 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 1883
all 9188
all 9189
+ 606 650
s 9191
* 9192 5
s 9193
= 3658 9194
imp 9195 89
all 9196
imp 9197 89
* 1 9194
+ 9199 3656
= 17 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9198 9205
imp 9206 89
imp 9207 89
imp 9190 9208
imp 9209 89
imp 9210 89
imp 262 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
+ 1867 2061
= 184 9220
imp 9221 89
all 9222
imp 9223 89
imp 9224 1969
all 9225
all 9226
s 8943
* 9228 5
s 9229
= 752 9230
imp 9231 89
all 9232
imp 9233 89
* 1 9230
+ 9235 127
= 17 9236
imp 9237 89
all 9238
imp 9239 89
imp 9240 89
imp 9234 9241
imp 9242 89
imp 9243 89
imp 9227 9244
imp 9245 89
imp 9246 89
imp 262 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
* 341 282
* 1467 599
= 9257 1
* 127 3136
* 142 924
= 9260 1469
subst 1264 5 3136 1901 2918
refl 9259
law 9263
subst 9261 3136 5 9262 9264
* 1 884
= 1 9260
= 9260 1
* 1045 282
spec 4868 282 4870
= 9257 6829
refl 9256
law 9272
subst 9271 341 1045 4875 9273
= 1 9257
spec 4881 282 4882
subst 9275 9256 9259 9276 9273
subst 9268 9256 9269 9274 9277
subst 9268 9269 9266 9270 9278
subst 9267 9259 9266 9279 9264
subst 9258 9269 9266 9270 9274
subst 9258 9266 9259 9280 9281
subst 9258 9259 163 9265 9282
imp 598 1969
all 9284
all 9285
* 8565 810
s 9287
+ 9288 1
= 9289 8643
imp 9290 89
all 9291
imp 9292 89
+ 8648 9287
= 17 9294
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 9293 9299
imp 9300 89
imp 9301 89
imp 9286 9302
imp 9303 89
imp 9304 89
imp 262 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
s 148
+ 142 183
+ 282 127
s 9316
= 9317 1
+ 51 7487
+ 282 386
= 1 9320
= 9320 1
+ 51 17
+ 142 9323
+ 282 3856
= 9325 1
+ 51 148
+ 51 9316
= 9328 319
spec 6934 17 6935
refl 9327
law 9331
subst 9329 148 7487 9330 9332
+ 282 319
+ 51 2641
= 9334 9335
spec 7179 51 7180
spec 9336 17 9337
subst 9326 9327 9319 9333 9338
= 9320 2641
= 386 1
spec 7223 51 7224
= 1 3890
= 3890 1
= 3899 208
refl 3005
law 9346
subst 9345 3004 17 9128 9347
addS 17 0
law 9349
subst 9344 3005 183 9348 9350
refl 2999
law 9352
subst 9343 2999 183 9351 9353
subst 9341 2999 9323 9342 9354
refl 9315
law 9356
subst 9340 183 9323 9355 9357
subst 9322 9324 9319 9339 9358
subst 9321 9315 9319 9359 9357
+ 7487 51
+ 127 282
+ 9362 51
= 9363 1
+ 17 3858
+ 127 319
+ 51 128
= 9366 9367
+ 142 8
+ 5 143
= 9369 9370
all 9371
spec 34 17 1901
spec 9372 51 9373
spec 9368 142 9374
+ 17 3895
+ 282 51
+ 127 9377
= 9378 128
spec 6934 51 6935
refl 9376
law 9381
subst 9379 3895 3858 9380 9382
+ 9362 1
+ 127 2641
= 9384 9385
= 7689 9369
all 9387
spec 23 17 1901
spec 9388 142 9389
spec 9386 51 9390
subst 9364 9376 9365 9383 9391
subst 9364 9365 9319 9375 9392
s 7487
= 1 9363
+ 7487 0
s 9396
+ 9362 0
s 9398
= 9399 208
add0 7487
law 9401
refl 9397
law 9403
subst 9400 9396 7487 9402 9404
addS 7487 0
law 9406
subst 9364 9397 9394 9405 9407
refl 9361
law 9409
subst 9395 9361 9394 9408 9410
= 9317 208
refl 9314
law 9413
subst 9412 148 7487 9330 9414
subst 9318 9394 9361 9411 9415
subst 9318 9361 9319 9393 9416
subst 9318 9319 9315 9360 9417
+ 810 606
= 184 9419
imp 9420 89
all 9421
imp 9422 89
imp 9423 1883
all 9424
all 9425
+ 606 282
s 9427
* 9428 5
s 9429
= 8540 9430
imp 9431 89
all 9432
imp 9433 89
* 1 9430
+ 9435 3040
= 17 9436
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9434 9441
imp 9442 89
imp 9443 89
imp 9426 9444
imp 9445 89
imp 9446 89
imp 262 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
all 9453
imp 9454 89
+ 1867 777
= 184 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 1969
all 9461
all 9462
s 1117
* 9464 5
s 9465
= 752 9466
imp 9467 89
all 9468
imp 9469 89
* 1 9466
+ 9471 127
= 17 9472
imp 9473 89
all 9474
imp 9475 89
imp 9476 89
imp 9470 9477
imp 9478 89
imp 9479 89
imp 9463 9480
imp 9481 89
imp 9482 89
imp 262 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
all 9489
imp 9490 89
s 9456
= 184 9492
imp 9493 89
all 9494
imp 9495 89
imp 9496 1969
all 9497
all 9498
s 9464
* 9500 5
s 9501
= 3366 9502
imp 9503 89
all 9504
imp 9505 89
* 1 9502
+ 9507 3364
= 17 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9506 9513
imp 9514 89
imp 9515 89
imp 9499 9516
imp 9517 89
imp 9518 89
imp 262 9519
imp 9520 89
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
all 9525
imp 9526 89
imp 9491 9527
imp 880 2057
all 9529
all 9530
* 127 1867
s 9532
+ 9533 1
= 9534 889
imp 9535 89
all 9536
imp 9537 89
+ 894 9532
= 17 9539
imp 9540 89
all 9541
imp 9542 89
imp 9543 89
imp 9538 9544
imp 9545 89
imp 9546 89
imp 9531 9547
imp 9548 89
imp 9549 89
imp 262 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 8533 9558
all 9559
spec 917 282 1901
spec 9560 148 9561
spec 9528 341 9562
= 8678 9466
imp 9564 89
all 9565
imp 9566 89
+ 9471 6794
= 17 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 9567 9573
imp 9574 89
imp 9575 89
imp 9463 9576
imp 9577 89
imp 9578 89
imp 262 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 2028 9587
spec 9588 1 1901
mp 1926 9589 1901
mp 9455 9563 9590
subst 9313 9314 9315 9418 9591
subst 9255 9256 163 9283 9592
intro 9593
mp 3581 1901 1901
intro 9595
intro 9596
mp 3583 1901 9597
intro 9598
dne 9599
mp 3581 9594 9600
intro 9601
mp 1926 1901 1901
intro 9603
intro 9604
mp 3583 1901 9605
intro 9606
dne 9607
mp 1926 9602 9608
intro 9609
mp 3584 9610 1901
mp 9219 1901 9611
intro 9612
gen 9613
mp 3586 9182 9614
intro 9615
dne 9616
intro 9617
gen 9618
intro 9619
gen 9620
mp 8983 9136 9621
intro 9622
gen 9623
gen 9624
gen 9625
mp 1163 8942 9626
intro 9627
= 649 3521
imp 9629 89
all 9630
imp 9631 89
+ 3526 142
= 17 9633
imp 9634 89
all 9635
imp 9636 89
imp 9637 89
imp 9632 9638
imp 9639 89
imp 9640 89
imp 3518 9641
imp 9642 89
imp 9643 89
imp 262 9644
imp 9645 89
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
all 9650
imp 9651 89
imp 3546 119
imp 9652 9653
all 9654
all 9655
imp 1084 9656
all 9657
= 649 249
imp 9659 89
all 9660
imp 9661 89
+ 254 142
= 17 9663
imp 9664 89
all 9665
imp 9666 89
imp 9667 89
imp 9662 9668
imp 9669 89
imp 9670 89
imp 3490 9671
imp 9672 89
imp 9673 89
imp 262 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
all 9680
imp 9681 89
imp 3501 119
imp 9682 9683
all 9684
all 9685
ind 1084
imp 8997 967
spec 969 17 1901
spec 9688 1 9689
mp 3501 9690 1901
subst 1275 1 51 9691 3465
spec 9688 5 9689
mp 9682 9693 1901
subst 1579 51 1 9692 9694
intro 9695
intro 9696
gen 9697
gen 9698
mp 9686 9687 9699
= 17 3558
imp 9701 89
imp 3557 9702
imp 9703 89
imp 9704 89
all 9705
= 752 3156
imp 9707 89
all 9708
imp 9709 89
+ 3161 127
= 17 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 89
imp 9710 9716
imp 9717 89
imp 9718 89
imp 3150 9719
imp 9720 89
imp 9721 89
imp 262 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 2702 3582
imp 9731 89
imp 9732 89
all 9733
imp 9734 89
imp 9730 9735
imp 880 1883
all 9737
all 9738
imp 9739 983
imp 9740 89
imp 9741 89
imp 262 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 998 1969
all 9751
all 9752
imp 9753 1033
imp 9754 89
imp 9755 89
imp 262 9756
imp 9757 89
imp 9758 89
all 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 9152
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9750 9769
all 9770
spec 1055 127 1901
spec 9771 17 9772
spec 9736 5 9773
mp 9652 9774 1901
= 17 3136
imp 9776 89
imp 2702 9777
imp 9778 89
imp 9779 89
all 9780
= 649 3156
imp 9782 89
all 9783
imp 9784 89
+ 3161 142
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 89
imp 3150 9794
imp 9795 89
imp 9796 89
imp 262 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
= 752 3194
imp 9806 89
all 9807
imp 9808 89
+ 3199 127
= 17 9810
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
imp 9809 9815
imp 9816 89
imp 9817 89
imp 3188 9818
imp 9819 89
imp 9820 89
imp 262 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 2748 9152
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9829 9834
spec 9178 127 9179
spec 9835 5 9836
mp 9805 9837 1901
= 6805 1
mp 9776 1901 1901
intro 9840
intro 9841
mp 9778 1901 9842
intro 9843
dne 9844
subst 1344 17 3136 9845 6340
= 6805 6829
imp 2691 2723
imp 9848 89
imp 9849 89
imp 262 9850
imp 9851 89
imp 9852 89
all 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
= 1973 2063
imp 9859 89
all 9860
imp 9861 89
+ 2068 282
= 17 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9862 9868
imp 9869 89
imp 9870 89
imp 2737 9871
imp 9872 89
imp 9873 89
imp 262 9874
imp 9875 89
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 2748 1579
imp 9882 9883
imp 8798 119
imp 2900 9885
all 9886
spec 9887 5 1901
spec 9884 1 9888
= 127 283
imp 9890 89
imp 9858 9891
mp 9858 1901 1901
intro 9893
intro 9894
mp 9892 1901 9895
intro 9896
dne 9897
mp 9858 9889 9898
mp 2702 1901 1901
intro 9900
intro 9901
mp 9778 1901 9902
intro 9903
dne 9904
mp 2702 9899 9905
refl 283
law 9907
subst 9847 5 1 9906 9908
subst 9839 3136 17 9846 9909
mp 9890 1901 1901
intro 9911
intro 9912
mp 9892 1901 9913
intro 9914
dne 9915
subst 2650 283 17 9910 9916
mp 1855 1901 9917
intro 9918
gen 9919
mp 9781 9838 9920
intro 9921
dne 9922
mp 37 1901 9923
intro 9924
gen 9925
mp 9706 9775 9926
intro 9927
dne 9928
intro 9929
intro 9930
gen 9931
gen 9932
intro 9933
gen 9934
mp 9658 9700 9935
gen 9936
mp 1086 9628 9937
intro 9938
imp 9706 89
= 127 3136
imp 9941 89
imp 2702 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
* 650 17
s 9948
= 7 9949
imp 9950 89
all 9951
imp 9952 89
* 1 9949
+ 9954 5
= 127 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9953 9960
imp 9961 89
imp 9962 89
all 9963
= 282 274
imp 9965 89
all 9966
imp 9967 89
imp 9968 89
imp 272 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
all 9974
spec 423 5 1901
spec 9975 1 9976
spec 421 127 9977
= 142 6829
imp 9979 89
imp 2748 9980
imp 9981 89
imp 9982 89
all 9983
imp 9984 89
spec 9983 1 1901
= 142 255
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 253 9991
imp 9992 89
= 599 274
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 272 9998
imp 9999 89
= 599 1094
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
imp 1093 10005
imp 10006 89
imp 10000 10007
imp 1167 10008
all 10009
all 10010
= 184 1172
imp 10012 89
all 10013
imp 10014 89
+ 1177 17
= 142 10016
imp 10017 89
all 10018
imp 10019 89
imp 10020 89
imp 10015 10021
imp 10022 89
imp 10023 89
imp 10011 10024
imp 10025 89
imp 10026 89
imp 9993 10027
imp 10028 89
imp 10029 89
all 10030
imp 10031 89
spec 2700 17 1901
= 247 2962
imp 10034 89
all 10035
imp 10036 89
* 1 2962
+ 10038 51
= 127 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10037 10044
imp 10045 89
* 286 142
s 10047
= 1001 10048
imp 10049 89
all 10050
imp 10051 89
* 1 10048
+ 10053 999
= 282 10054
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 10052 10059
imp 10060 89
imp 834 10061
imp 998 10062
all 10063
all 10064
imp 10065 9963
imp 10066 89
imp 10067 89
imp 10046 10068
imp 10069 89
spec 10030 5 1901
mp 10046 1901 1901
= 752 2061
imp 10073 89
all 10074
imp 10075 89
= 7 471
imp 10077 89
all 10078
imp 10079 89
* 1 471
+ 10081 5
= 599 10082
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
imp 10080 10087
imp 10088 89
s 386
* 10090 282
s 10091
= 1089 10092
imp 10093 89
all 10094
imp 10095 89
* 1 10092
+ 10097 1087
= 599 10098
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
imp 10096 10103
imp 10104 89
imp 10089 10105
imp 10076 10106
* 286 599
s 10108
= 1870 10109
imp 10110 89
all 10111
imp 10112 89
* 1 10109
+ 10114 1868
= 606 10115
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
imp 10113 10120
imp 10121 89
imp 615 10122
imp 3185 10123
all 10124
spec 10125 5 1901
spec 10107 1 10126
= 3431 1974
imp 10128 89
all 10129
imp 10130 89
= 7476 5
imp 10132 89
all 10133
imp 10134 89
imp 10135 2678
imp 5808 10136
spec 2839 599 2840
spec 10137 876 10138
mp 998 10139 1901
spec 117 599 1901
mp 10131 10140 10141
mp 3515 10127 10142
mp 834 10143 1901
intro 10144
intro 10145
gen 10146
gen 10147
mp 10065 1901 10148
mp 9962 10149 1901
intro 10150
mp 10067 10072 10151
intro 10152
mp 10070 10071 10153
intro 10154
mp 10032 10033 10155
intro 10156
mp 2702 1901 10157
* 3519 17
s 10159
= 926 10160
imp 10161 89
all 10162
imp 10163 89
* 1 10160
+ 10165 924
= 127 10166
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 10164 10171
imp 10172 89
= 649 10160
imp 10174 89
all 10175
imp 10176 89
+ 10165 142
= 127 10178
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
imp 10177 10183
imp 10184 89
* 3154 127
s 10186
= 1973 10187
imp 10188 89
all 10189
imp 10190 89
* 1 10187
+ 10192 282
= 142 10193
imp 10194 89
all 10195
imp 10196 89
imp 10197 89
imp 10191 10198
imp 10199 89
= 7 10187
imp 10201 89
all 10202
imp 10203 89
+ 10192 5
= 142 10205
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
imp 10204 10210
imp 10211 89
imp 10212 2650
imp 10200 10213
* 3192 142
s 10215
= 184 10216
imp 10217 89
all 10218
imp 10219 89
* 1 10216
+ 10221 17
= 282 10222
imp 10223 89
all 10224
imp 10225 89
imp 10226 89
imp 10220 10227
imp 10228 89
= 7 10216
imp 10230 89
all 10231
imp 10232 89
+ 10221 5
= 282 10234
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 10233 10239
imp 10240 89
imp 10241 119
imp 10229 10242
all 10243
= 184 471
imp 10245 89
all 10246
imp 10247 89
+ 10081 17
= 599 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10248 10254
imp 10255 89
imp 10089 119
imp 10256 10257
all 10258
all 10259
= 606 549
imp 10261 89
all 10262
imp 10263 89
imp 10264 89
imp 547 10265
imp 10266 89
= 606 704
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 703 10272
imp 10273 89
imp 10274 119
imp 10267 10275
all 10276
all 10277
all 10278
spec 717 17 1901
spec 10279 5 10280
spec 10260 648 10281
spec 10244 127 10282
spec 10214 3136 10283
mp 10185 10284 1901
= 1973 650
imp 10286 89
all 10287
imp 10288 89
= 2754 876
imp 10290 89
all 10291
imp 10292 89
* 876 127
s 10294
= 7 10295
imp 10296 89
all 10297
imp 10298 89
* 1 10295
+ 10300 5
= 142 10301
imp 10302 89
all 10303
imp 10304 89
imp 10305 89
imp 10299 10306
imp 10307 89
= 847 10187
imp 10309 89
all 10310
imp 10311 89
+ 10192 845
= 142 10313
imp 10314 89
all 10315
imp 10316 89
imp 10317 89
imp 10312 10318
imp 10319 89
imp 10308 10320
imp 10293 10321
imp 3515 10062
all 10323
spec 10324 142 1901
spec 10322 1 10325
spec 107 648 1901
mp 10289 10326 10327
mp 9962 10328 1901
mp 10173 10285 10329
mp 9941 10158 10330
intro 10331
mp 9944 9986 10332
intro 10333
mp 9985 1901 10334
intro 10335
gen 10336
mp 9964 9978 10337
intro 10338
dne 10339
intro 10340
mp 982 1901 1901
intro 10342
intro 10343
mp 984 1901 10344
intro 10345
dne 10346
mp 982 10341 10347
intro 10348
mp 883 1901 1901
intro 10350
intro 10351
mp 984 1901 10352
intro 10353
dne 10354
mp 883 10349 10355
intro 10356
mp 985 1901 1901
intro 10358
intro 10359
mp 987 1901 10360
intro 10361
dne 10362
mp 985 10357 10363
intro 10364
mp 262 1901 1901
intro 10366
intro 10367
mp 987 1901 10368
intro 10369
dne 10370
mp 262 10365 10371
intro 10372
mp 988 10373 1901
mp 9947 1901 10374
intro 10375
gen 10376
mp 990 1901 10377
intro 10378
dne 10379
mp 9940 1901 10380
intro 10381
gen 10382
mp 993 1901 10383
intro 10384
dne 10385
intro 10386
gen 10387
gen 10388
gen 10389
mp 1056 9939 10390
intro 10391
= 17 51
= 649 2962
imp 10394 89
all 10395
imp 10396 89
+ 10038 142
= 127 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10397 10403
imp 10404 89
= 7 2962
imp 10406 89
all 10407
imp 10408 89
+ 10038 5
= 127 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 10409 10415
imp 10416 89
imp 10417 5752
imp 10405 10418
= 184 2973
imp 10420 89
all 10421
imp 10422 89
* 1 2973
+ 10424 17
= 142 10425
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
imp 10423 10430
imp 10431 89
= 7 2973
imp 10433 89
all 10434
imp 10435 89
+ 10424 5
= 142 10437
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 10436 10442
imp 10443 89
imp 10444 119
imp 10432 10445
all 10446
= 599 549
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 547 10452
imp 10453 89
= 599 704
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
imp 703 10459
imp 10460 89
imp 10461 119
imp 10454 10462
all 10463
all 10464
all 10465
spec 717 5 1901
spec 10466 1 10467
spec 715 0 10468
spec 10447 17 10469
spec 10419 51 10470
mp 954 10471 1901
mp 262 10472 1901
intro 10473
mp 954 1901 1901
intro 10475
intro 10476
mp 956 1901 10477
intro 10478
dne 10479
mp 954 10474 10480
intro 10481
mp 942 1901 1901
intro 10483
intro 10484
mp 956 1901 10485
intro 10486
dne 10487
mp 942 10482 10488
intro 10489
mp 957 1901 1901
intro 10491
intro 10492
mp 959 1901 10493
intro 10494
dne 10495
mp 957 10490 10496
intro 10497
mp 959 1901 10368
intro 10499
dne 10500
mp 262 10498 10501
intro 10502
mp 960 10503 1901
mp 10393 1901 10504
intro 10505
gen 10506
mp 962 1901 10507
intro 10508
dne 10509
mp 8434 1901 10510
intro 10511
gen 10512
mp 965 1901 10513
intro 10514
dne 10515
intro 10516
gen 10517
gen 10518
mp 970 10392 10519
intro 10520
imp 994 89
all 10522
imp 10523 89
imp 921 10524
all 10525
imp 966 89
all 10527
imp 10528 89
ind 921
spec 10527 51 1901
mp 317 10531 8512
intro 10532
mp 10529 10530 10533
imp 3546 89
all 10535
imp 10536 89
spec 10535 3887 1901
s 2946
+ 10539 1
= 10540 3521
imp 10541 89
all 10542
imp 10543 89
+ 3526 2946
= 17 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10544 10550
imp 10551 89
imp 10552 89
imp 3518 10553
imp 10554 89
imp 10555 89
imp 262 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 1044 10564
s 6871
+ 10566 1
= 10567 889
imp 10568 89
all 10569
imp 10570 89
+ 894 6871
= 17 10572
imp 10573 89
all 10574
imp 10575 89
imp 10576 89
imp 10571 10577
imp 10578 89
imp 10579 89
imp 3569 10580
imp 10581 89
imp 10582 89
imp 262 10583
imp 10584 89
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 1116 10591
all 10592
spec 917 17 1901
spec 10593 5 10594
spec 10565 1 10595
mp 875 10596 1901
mp 914 10538 10597
intro 10598
mp 10537 1901 10599
intro 10600
gen 10601
mp 920 1901 10602
intro 10603
dne 10604
intro 10605
gen 10606
mp 10526 10534 10607
gen 10608
mp 923 10521 10609
intro 10610
s 4450
+ 10612 1
= 10613 3521
imp 10614 89
all 10615
imp 10616 89
+ 3526 4450
= 17 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10617 10623
imp 10624 89
imp 10625 89
imp 3518 10626
imp 10627 89
imp 10628 89
imp 262 10629
imp 10630 89
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
s 4547
+ 10638 1
= 10639 3156
imp 10640 89
all 10641
imp 10642 89
+ 3161 4547
= 17 10644
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 10643 10649
imp 10650 89
imp 10651 89
imp 3150 10652
imp 10653 89
imp 10654 89
imp 262 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
= 7 468
imp 10664 89
all 10665
imp 10666 89
* 1 468
+ 10668 5
= 599 10669
imp 10670 89
all 10671
imp 10672 89
imp 10673 89
imp 10667 10674
imp 10675 89
imp 10676 281
imp 3147 10677
all 10678
all 10679
imp 10680 89
imp 10651 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
all 10687
imp 615 281
imp 3185 10689
all 10690
all 10691
imp 10692 89
imp 9817 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
= 810 779
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 776 10706
imp 10707 89
imp 10708 281
imp 770 10709
all 10710
all 10711
imp 10712 89
imp 766 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
all 10719
imp 10720 89
all 10721
all 10722
spec 802 5 1901
spec 10723 1 10724
spec 800 386 10725
spec 10701 1704 10726
* 599 777
s 10728
+ 10729 1
= 10730 3194
imp 10731 89
all 10732
imp 10733 89
+ 3199 10728
= 17 10735
imp 10736 89
all 10737
imp 10738 89
imp 10739 89
imp 10734 10740
imp 10741 89
imp 10742 89
imp 3188 10743
imp 10744 89
imp 10745 89
imp 262 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
* 606 810
s 10755
+ 10756 1
= 10757 3238
imp 10758 89
all 10759
imp 10760 89
+ 3243 10755
= 17 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10761 10767
imp 10768 89
imp 10769 89
imp 3235 10770
imp 10771 89
imp 10772 89
imp 262 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
= 127 255
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 253 10786
imp 10787 89
= 282 1875
imp 10789 89
all 10790
imp 10791 89
imp 10792 89
imp 1874 10793
imp 10794 89
imp 9971 10795
imp 3185 10796
all 10797
all 10798
= 127 10735
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
imp 10734 10804
imp 10805 89
imp 10806 89
imp 10799 10807
imp 10808 89
imp 10809 89
imp 10788 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
spec 10779 5 1901
spec 10813 1 1901
= 247 2973
imp 10818 89
all 10819
imp 10820 89
+ 10424 51
= 142 10822
imp 10823 89
all 10824
imp 10825 89
imp 10826 89
imp 10821 10827
imp 10828 89
= 319 876
imp 10830 89
all 10831
imp 10832 89
= 319 1974
imp 10834 89
all 10835
imp 10836 89
= 7 3053
imp 10838 89
all 10839
imp 10840 89
* 1 3053
+ 10842 5
= 282 10843
imp 10844 89
all 10845
imp 10846 89
imp 10847 89
imp 10841 10848
imp 10849 89
imp 10850 10417
imp 10837 10851
spec 10679 0 1901
spec 10852 51 10853
spec 323 282 1901
mp 10833 10854 10855
mp 10829 10856 1901
mp 262 1901 10857
= 5 606
imp 10859 89
* 286 282
s 10861
= 1089 10862
imp 10863 89
all 10864
imp 10865 89
* 1 10862
+ 10867 1087
= 599 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 10866 10873
imp 10874 89
+ 286 1
= 10876 2061
imp 10877 89
all 10878
imp 10879 89
+ 10090 1
= 10881 2149
imp 10882 89
all 10883
imp 10884 89
* 10090 599
s 10886
= 7 10887
imp 10888 89
all 10889
imp 10890 89
* 1 10887
+ 10892 5
= 606 10893
imp 10894 89
all 10895
imp 10896 89
imp 10897 89
imp 10891 10898
imp 10899 89
* 10090 142
s 10901
= 7 10902
imp 10903 89
all 10904
imp 10905 89
* 1 10902
+ 10907 5
= 282 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10906 10913
imp 10914 89
imp 10900 10915
imp 10885 10916
imp 786 10676
imp 3232 10918
all 10919
spec 10920 6 1901
spec 10917 7196 10921
= 10881 6
imp 10923 89
all 10924
imp 10925 89
imp 2678 10926
spec 190 6 1901
spec 10927 606 10928
mp 1167 10929 1901
mp 10880 10922 10930
* 386 599
s 10932
= 7 10933
imp 10934 89
all 10935
imp 10936 89
* 1 10933
+ 10938 5
= 606 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10937 10944
imp 10945 89
= 1870 10887
imp 10947 89
all 10948
imp 10949 89
+ 10892 1868
= 606 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10950 10956
imp 10957 89
imp 10946 10958
imp 5834 10959
* 286 606
s 10961
= 1956 10962
imp 10963 89
all 10964
imp 10965 89
* 1 10962
+ 10967 1954
= 777 10968
imp 10969 89
all 10970
imp 10971 89
imp 10972 89
imp 10966 10973
imp 10974 89
imp 786 10975
imp 2040 10976
all 10977
spec 10978 5 1901
spec 10960 1 10979
mp 1167 10980 1901
all 10920
imp 3277 820
all 10983
all 10984
= 752 2149
imp 10986 89
all 10987
imp 10988 89
imp 711 10946
imp 10989 10990
imp 10985 10991
s 2041
= 184 10993
imp 10994 89
all 10995
imp 10996 89
* 183 810
s 10998
= 7 10999
imp 11000 89
all 11001
imp 11002 89
* 1 10999
+ 11004 5
= 1867 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11003 11010
imp 11011 89
imp 11012 786
imp 10997 11013
all 11014
all 11015
imp 10676 786
imp 3232 11017
imp 11016 11018
all 11019
* 183 1867
s 11021
= 7 11022
imp 11023 89
all 11024
imp 11025 89
* 1 11022
+ 11027 5
= 1953 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11026 11033
imp 11034 89
imp 11035 819
imp 598 11036
all 11037
all 11038
imp 615 819
imp 827 11040
imp 11039 11041
all 11042
all 11043
* 183 1953
s 11045
= 7 11046
imp 11047 89
all 11048
imp 11049 89
* 1 11046
+ 11051 5
= 2041 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11050 11057
imp 11058 89
= 1867 608
imp 11060 89
all 11061
imp 11062 89
imp 11063 89
imp 605 11064
imp 11065 89
imp 11059 11066
imp 598 11067
all 11068
all 11069
= 777 730
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 728 11075
imp 11076 89
imp 11077 11012
imp 827 11078
imp 11070 11079
all 11080
all 11081
all 11082
* 183 2041
s 11084
= 7 11085
imp 11086 89
all 11087
imp 11088 89
* 1 11085
+ 11090 5
= 2129 11091
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 11089 11096
imp 11097 89
imp 11098 615
imp 598 11099
all 11100
all 11101
imp 834 11035
imp 827 11103
imp 11102 11104
all 11105
all 11106
all 11107
all 11108
= 2202 812
imp 11110 89
all 11111
imp 11112 89
imp 11113 89
imp 809 11114
imp 11115 89
imp 11116 615
imp 598 11117
all 11118
all 11119
= 2041 608
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 605 11125
imp 11126 89
imp 834 11127
imp 827 11128
imp 11120 11129
all 11130
all 11131
all 11132
all 11133
all 11134
spec 843 282 1901
spec 11135 142 11136
spec 11109 127 11137
spec 11083 17 11138
spec 11044 1974 11139
spec 11020 5 11140
spec 10992 1 11141
mp 10982 11142 1901
mp 3147 11143 1901
mp 281 11144 1901
mp 10676 10981 11145
mp 10875 10931 11146
intro 11147
= 25 777
imp 11149 89
all 11150
imp 11151 89
imp 1580 2678
imp 136 11153
spec 225 5 1901
spec 11154 606 11155
= 752 6
imp 11157 89
all 11158
imp 11159 89
imp 11160 136
spec 355 5 1901
spec 11161 606 11162
mp 3147 11163 1901
mp 11152 11156 11164
mp 10860 11165 1901
mp 1167 11148 11166
mp 1101 1901 11167
intro 11168
* 17 1867
s 11170
+ 11171 1
s 6
* 11173 142
s 11174
= 11172 11175
imp 11176 89
all 11177
imp 11178 89
* 1 11175
+ 11180 11170
= 282 11181
imp 11182 89
all 11183
imp 11184 89
imp 11185 89
imp 11179 11186
imp 11187 89
subst 1264 5 606 1901 2918
* 3281 142
s 11190
= 1870 11191
imp 11192 89
all 11193
imp 11194 89
* 1 11191
+ 11196 1868
= 282 11197
imp 11198 89
all 11199
imp 11200 89
imp 11201 89
imp 11195 11202
imp 11203 89
* 2061 127
s 11205
= 7 11206
imp 11207 89
all 11208
imp 11209 89
* 1 11206
+ 11211 5
= 142 11212
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 11210 11217
imp 11218 89
= 2882 11206
imp 11220 89
all 11221
imp 11222 89
+ 11211 606
= 142 11224
imp 11225 89
all 11226
imp 11227 89
imp 11228 89
imp 11223 11229
imp 11230 89
* 2149 142
s 11232
= 2443 11233
imp 11234 89
all 11235
imp 11236 89
* 1 11233
+ 11238 777
= 282 11239
imp 11240 89
all 11241
imp 11242 89
imp 11243 89
imp 11237 11244
imp 11245 89
= 7 11233
imp 11247 89
all 11248
imp 11249 89
+ 11238 5
= 282 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
imp 11250 11256
imp 11257 89
imp 11258 6146
imp 11246 11259
* 3228 282
s 11261
= 184 11262
imp 11263 89
all 11264
imp 11265 89
* 1 11262
+ 11267 17
= 599 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11266 11273
imp 11274 89
= 7 11262
imp 11276 89
all 11277
imp 11278 89
+ 11267 5
= 599 11280
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 11279 11285
imp 11286 89
imp 11287 119
imp 11275 11288
all 11289
= 184 10933
imp 11291 89
all 11292
imp 11293 89
+ 10938 17
= 606 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11294 11300
imp 11301 89
imp 10946 119
imp 11302 11303
all 11304
all 11305
= 777 549
imp 11307 89
all 11308
imp 11309 89
imp 11310 89
imp 547 11311
imp 11312 89
= 777 704
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 703 11318
imp 11319 89
imp 11320 119
imp 11313 11321
all 11322
all 11323
all 11324
spec 717 127 1901
spec 11325 17 11326
spec 11306 606 11327
spec 11290 599 11328
spec 11260 1 11329
* 2061 282
s 11331
= 2882 11332
imp 11333 89
all 11334
imp 11335 89
* 1 11332
+ 11337 606
= 599 11338
imp 11339 89
all 11340
imp 11341 89
imp 11342 89
imp 11336 11343
imp 11344 89
= 2443 2061
imp 11346 89
all 11347
imp 11348 89
= 2471 2149
imp 11350 89
all 11351
imp 11352 89
* 2149 599
s 11354
= 7 11355
imp 11356 89
all 11357
imp 11358 89
* 1 11355
+ 11360 5
= 606 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11359 11366
imp 11367 89
imp 11368 11258
imp 11353 11369
spec 10920 606 1901
spec 11370 599 11371
spec 107 1974 1901
mp 11349 11372 11373
mp 11345 11374 1901
mp 11231 11330 11375
= 184 512
imp 11377 89
all 11378
imp 11379 89
* 1 512
+ 11381 17
= 282 11382
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 11380 11387
imp 11388 89
subst 11389 5 606 1901 1901
mp 11219 11376 11390
subst 11204 599 1 11391 1901
subst 11188 606 5 11189 11392
mp 1101 1901 11393
intro 11394
mp 10860 11169 11395
intro 11396
dne 11397
intro 11398
intro 11399
gen 11400
gen 11401
mp 3150 1901 11402
mp 10651 11403 1901
intro 11404
mp 10654 10858 11405
intro 11406
mp 10657 10817 11407
intro 11408
mp 10815 10816 11409
intro 11410
intro 11411
mp 10680 1901 1901
intro 11413
intro 11414
mp 10682 1901 11415
intro 11416
dne 11417
mp 10680 11412 11418
intro 11419
mp 10651 1901 1901
intro 11421
intro 11422
mp 10682 1901 11423
intro 11424
dne 11425
mp 10651 11420 11426
intro 11427
mp 10683 11428 1901
mp 10781 1901 11429
intro 11430
gen 11431
mp 10685 1901 11432
intro 11433
dne 11434
mp 10754 1901 11435
intro 11436
gen 11437
mp 10688 10727 11438
intro 11439
dne 11440
intro 11441
mp 766 1901 1901
intro 11443
intro 11444
mp 865 1901 11445
intro 11446
dne 11447
mp 766 11442 11448
intro 11449
mp 863 1901 1901
intro 11451
intro 11452
mp 865 1901 11453
intro 11454
dne 11455
mp 863 11450 11456
intro 11457
mp 866 1901 1901
intro 11459
intro 11460
mp 868 1901 11461
intro 11462
dne 11463
mp 866 11458 11464
intro 11465
mp 868 1901 10368
intro 11467
dne 11468
mp 262 11466 11469
intro 11470
mp 869 11471 1901
mp 10663 1901 11472
intro 11473
gen 11474
mp 871 1901 11475
intro 11476
dne 11477
mp 10637 1901 11478
intro 11479
gen 11480
mp 874 1901 11481
intro 11482
dne 11483
intro 11484
gen 11485
gen 11486
gen 11487
mp 918 10611 11488
intro 11489
* 386 606
s 11491
= 7 11492
imp 11493 89
all 11494
imp 11495 89
* 1 11492
+ 11497 5
= 777 11498
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
imp 11496 11503
imp 11504 89
imp 11505 89
all 11506
imp 819 89
all 11508
imp 11509 89
= 1867 274
imp 11511 89
all 11512
imp 11513 89
imp 11514 89
imp 272 11515
imp 11516 89
imp 11517 89
all 11518
imp 11519 89
all 11520
spec 423 599 1901
spec 11521 282 11522
spec 11510 5 11523
= 184 11492
imp 11525 89
all 11526
imp 11527 89
+ 11497 17
= 777 11529
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
imp 11528 11534
imp 11535 89
* 648 777
s 11537
= 7 11538
imp 11539 89
all 11540
imp 11541 89
* 1 11538
+ 11543 5
= 810 11544
imp 11545 89
all 11546
imp 11547 89
imp 11548 89
imp 11542 11549
imp 11550 89
* 648 599
s 11552
= 184 11553
imp 11554 89
all 11555
imp 11556 89
* 1 11553
+ 11558 17
= 606 11559
imp 11560 89
all 11561
imp 11562 89
imp 11563 89
imp 11557 11564
imp 11565 89
= 7 11553
imp 11567 89
all 11568
imp 11569 89
+ 11558 5
= 606 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
imp 11570 11576
imp 11577 89
imp 11578 119
imp 11566 11579
* 650 606
s 11581
= 184 11582
imp 11583 89
all 11584
imp 11585 89
* 1 11582
+ 11587 17
= 777 11588
imp 11589 89
all 11590
imp 11591 89
imp 11592 89
imp 11586 11593
imp 11594 89
= 7 11582
imp 11596 89
all 11597
imp 11598 89
+ 11587 5
= 777 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 11599 11605
imp 11606 89
imp 11607 119
imp 11595 11608
all 11609
* 386 777
s 11611
= 184 11612
imp 11613 89
all 11614
imp 11615 89
* 1 11612
+ 11617 17
= 810 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11616 11623
imp 11624 89
= 7 11612
imp 11626 89
all 11627
imp 11628 89
+ 11617 5
= 810 11630
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 11629 11635
imp 11636 89
imp 11637 119
imp 11625 11638
all 11639
all 11640
= 1867 549
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 547 11646
imp 11647 89
= 1867 704
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 703 11653
imp 11654 89
imp 11655 119
imp 11648 11656
all 11657
all 11658
all 11659
spec 717 282 1901
spec 11660 142 11661
spec 11641 17 11662
spec 11610 1 11663
spec 11580 5 11664
imp 11551 11578
imp 2688 11666
imp 770 11013
all 11668
spec 11669 17 1901
spec 11667 1 11670
mp 2658 11671 1901
mp 11505 11672 1901
mp 10089 11665 11673
mp 10256 11674 1901
subst 11551 1 5 11675 1901
mp 11536 1901 11676
intro 11677
gen 11678
mp 11507 11524 11679
intro 11680
dne 11681
intro 11682
intro 11683
intro 11684
gen 11685
gen 11686
gen 11687
gen 11688
gen 11689
gen 11690
gen 11691
mp 844 11490 11692
intro 11693
imp 451 371
imp 332 11695
all 11696
+ 282 17
+ 11698 1
= 11699 5
imp 11700 89
all 11701
imp 11702 89
imp 11703 89
imp 11697 11704
imp 11705 89
imp 11706 89
imp 332 11707
imp 11708 89
imp 11709 89
all 11710
+ 599 127
+ 11712 1
= 11713 5
imp 11714 89
all 11715
imp 11716 89
imp 11717 89
imp 374 11718
imp 11719 89
imp 11720 89
imp 332 11721
imp 11722 89
imp 11723 89
all 11724
imp 11725 89
spec 384 128 1901
spec 11726 5 11727
imp 819 281
imp 998 11729
all 11730
all 11731
imp 11732 89
imp 1068 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 786 737
imp 770 11742
all 11743
all 11744
imp 11745 89
all 11746
imp 2649 371
imp 332 11748
all 11749
imp 819 737
imp 998 11751
all 11752
all 11753
imp 11754 89
all 11755
imp 11756 89
imp 6016 11757
imp 11750 11758
imp 332 11759
= 3431 5
imp 11761 89
all 11762
imp 11763 89
imp 11012 737
imp 598 11765
all 11766
all 11767
imp 11768 89
all 11769
imp 11770 89
imp 11764 11771
imp 374 11772
imp 332 11773
all 11774
= 1953 608
imp 11776 89
all 11777
imp 11778 89
imp 11779 89
imp 605 11780
imp 11781 89
imp 11782 737
imp 598 11783
all 11784
all 11785
imp 11786 89
all 11787
imp 11788 89
imp 10135 11789
imp 374 11790
imp 332 11791
all 11792
all 11793
spec 750 142 1901
spec 11794 127 11795
spec 11775 17 11796
spec 11760 1 11797
mp 332 11798 1901
mp 11697 11799 1901
= 2641 11698
imp 11801 89
all 11802
imp 11803 89
= 3422 11712
imp 11805 89
all 11806
imp 11807 89
imp 11717 6016
imp 11808 11809
= 3431 17
imp 11811 89
all 11812
imp 11813 89
imp 123 11764
imp 11814 11815
all 11816
spec 140 142 1901
spec 11817 7568 11818
spec 11810 1 11819
= 7568 7568
spec 11802 5 1901
refl 7568
law 11823
mp 11821 11822 11824
intro 11825
mp 11804 11820 11826
mp 11703 11827 1901
mp 2645 11800 11828
= 1973 1172
imp 11830 89
all 11831
imp 11832 89
+ 1177 282
= 17 11834
imp 11835 89
all 11836
imp 11837 89
imp 11838 89
imp 11833 11839
imp 11840 89
imp 11012 281
imp 1167 11842
all 11843
all 11844
imp 11845 89
imp 11841 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
s 3640
= 649 11855
imp 11856 89
all 11857
imp 11858 89
* 1 11855
+ 11860 142
= 5 11861
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
imp 11859 11866
imp 11867 89
= 142 10669
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 10667 11873
imp 11874 89
= 127 10669
imp 11876 89
all 11877
imp 11878 89
imp 11879 89
imp 10667 11880
imp 11881 89
imp 11875 11882
imp 998 11883
all 11884
all 11885
imp 11886 89
imp 11868 11887
imp 11888 89
imp 11889 89
all 11890
imp 2649 503
imp 332 11892
all 11893
imp 6020 584
imp 332 11895
all 11896
* 876 142
s 11898
= 184 11899
imp 11900 89
all 11901
imp 11902 89
* 1 11899
+ 11904 17
= 5 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11903 11910
imp 11911 89
= 282 608
imp 11913 89
all 11914
imp 11915 89
imp 11916 89
imp 605 11917
imp 11918 89
imp 11919 622
imp 1167 11920
all 11921
all 11922
imp 11923 89
imp 11912 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 367 11929
imp 11897 11930
imp 580 11931
imp 367 455
imp 332 11933
all 11934
= 5 10249
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
imp 10248 11940
imp 11941 89
= 599 779
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 776 11947
imp 11948 89
= 127 779
imp 11950 89
all 11951
imp 11952 89
imp 11953 89
imp 776 11954
imp 11955 89
imp 11949 11956
imp 598 11957
all 11958
all 11959
imp 11960 89
imp 11942 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 451 11966
imp 11935 11967
imp 447 11968
all 11969
spec 638 1 1901
spec 637 5 11971
spec 11970 127 11972
spec 11932 17 11973
mp 328 11974 1901
mp 11894 11975 1901
= 11713 17
imp 11977 89
all 11978
imp 11979 89
= 128 11712
imp 11981 89
all 11982
imp 11983 89
+ 606 142
= 143 11985
imp 11986 89
all 11987
imp 11988 89
+ 11985 1
= 11990 5
imp 11991 89
all 11992
imp 11993 89
imp 11994 722
imp 11989 11995
spec 8396 11698 8397
spec 11996 5 11997
+ 17 282
= 11999 11698
spec 11982 282 1901
spec 7223 282 7224
mp 12000 12001 12002
intro 12003
mp 11984 11998 12004
mp 11980 12005 1901
mp 132 11976 12006
= 2754 1976
imp 12008 89
all 12009
imp 12010 89
+ 1981 599
= 17 12012
imp 12013 89
all 12014
imp 12015 89
imp 12016 89
imp 12011 12017
imp 12018 89
imp 11035 281
imp 1952 12020
all 12021
all 12022
imp 12023 89
imp 12019 12024
imp 12025 89
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
all 12030
imp 12031 89
spec 12030 1 1901
imp 819 11882
imp 998 12034
all 12035
all 12036
imp 12037 89
imp 11868 12038
imp 12039 89
spec 11849 17 1901
mp 11868 1901 1901
= 282 10939
imp 12043 89
all 12044
imp 12045 89
imp 12046 89
imp 10937 12047
imp 12048 89
= 142 10939
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 10937 12054
imp 12055 89
imp 12049 12056
imp 5808 12057
= 282 779
imp 12059 89
all 12060
imp 12061 89
imp 12062 89
imp 776 12063
imp 12064 89
imp 11949 12065
imp 1952 12066
all 12067
spec 12068 5 1901
spec 12058 1 12069
mp 998 12070 1901
* 386 810
s 12072
= 7 12073
imp 12074 89
all 12075
imp 12076 89
* 1 12073
+ 12078 5
= 1867 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
imp 12077 12084
imp 12085 89
imp 12086 12049
imp 5808 12087
imp 11035 11949
imp 1952 12089
all 12090
spec 12091 5 1901
spec 12088 1 12092
mp 998 12093 1901
mp 819 12094 1901
mp 11875 12071 12095
intro 12096
intro 12097
gen 12098
gen 12099
mp 12037 12042 12100
intro 12101
mp 12040 12041 12102
intro 12103
mp 11851 12033 12104
intro 12105
intro 12106
mp 11886 1901 1901
intro 12108
intro 12109
mp 11888 1901 12110
intro 12111
dne 12112
mp 11886 12107 12113
intro 12114
intro 12042
intro 12116
mp 11888 1901 12117
intro 12118
dne 12119
mp 11868 12115 12120
intro 12121
mp 11889 12122 1901
mp 12032 1901 12123
intro 12124
gen 12125
mp 11891 12007 12126
intro 12127
dne 12128
mp 11854 1901 12129
intro 12130
gen 12131
mp 11747 11829 12132
intro 12133
dne 12134
intro 12135
mp 11703 1901 1901
intro 12137
intro 12138
mp 11705 1901 12139
intro 12140
dne 12141
mp 11703 12136 12142
intro 12143
mp 11697 1901 1901
intro 12145
intro 12146
mp 11705 1901 12147
intro 12148
dne 12149
mp 11697 12144 12150
intro 12151
mp 11706 1901 1901
intro 12153
intro 12154
mp 11708 1901 12155
intro 12156
dne 12157
mp 11706 12152 12158
intro 12159
mp 332 1901 1901
intro 12161
intro 12162
mp 11708 1901 12163
intro 12164
dne 12165
mp 332 12160 12166
intro 12167
mp 11709 12168 1901
mp 11741 1901 12169
intro 12170
gen 12171
mp 11711 11728 12172
intro 12173
dne 12174
gen 12175
gen 12176
gen 12177
gen 12178
mp 803 11694 12179
intro 12180
imp 786 11882
imp 1622 12182
all 12183
all 12184
imp 12185 89
all 12186
imp 12187 89
imp 367 12188
all 12189
spec 12189 5 1901
mp 3072 12191 3128
intro 12192
= 184 648
imp 12194 89
all 12195
imp 12196 89
imp 12197 12182
all 12198
all 12199
imp 12200 89
all 12201
imp 12202 89
imp 510 12203
imp 12189 12204
all 12205
= 2 17
imp 12207 89
all 12208
imp 12209 89
imp 266 738
all 12211
all 12212
imp 12213 89
all 12214
imp 12215 89
imp 12210 12216
ind 12189
= 0 274
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 272 12223
imp 12224 89
imp 10676 12225
imp 266 12226
all 12227
all 12228
spec 12214 0 1901
= 752 0
imp 12231 89
all 12232
imp 12233 89
imp 112 2678
imp 12234 12235
spec 2839 0 2840
spec 12236 5 12237
mp 266 12238 1901
spec 112 5 1901
mp 12210 12239 12240
mp 2831 2832 12241
intro 12242
dne 12243
intro 12244
intro 12245
gen 12246
gen 12247
mp 12229 12230 12248
intro 12249
intro 12250
mp 12217 12218 12251
mp 367 1901 1901
= 184 650
imp 12254 89
all 12255
imp 12256 89
imp 819 622
imp 12257 12258
all 12259
all 12260
imp 12261 89
all 12262
imp 12263 89
imp 10946 89
all 12265
imp 786 89
all 12267
imp 12268 89
= 810 274
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 272 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
all 12279
spec 423 282 1901
spec 12280 142 12281
spec 12269 5 12282
imp 11012 11956
imp 880 12284
all 12285
all 12286
imp 12287 89
all 12288
imp 12289 89
* 648 282
s 12291
= 184 12292
imp 12293 89
all 12294
imp 12295 89
* 1 12292
+ 12297 17
= 5 12298
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 12296 12303
imp 12304 89
imp 12065 11956
imp 770 12306
all 12307
all 12308
imp 12309 89
imp 12305 12310
imp 12311 89
imp 12312 89
all 12313
imp 2649 1689
imp 332 12315
all 12316
* 650 599
s 12318
= 184 12319
imp 12320 89
all 12321
imp 12322 89
* 1 12319
+ 12324 17
= 5 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12323 12330
imp 12331 89
= 599 812
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 809 12337
imp 12338 89
= 127 812
imp 12340 89
all 12341
imp 12342 89
imp 12343 89
imp 809 12344
imp 12345 89
imp 12339 12346
imp 998 12347
all 12348
all 12349
imp 12350 89
imp 12332 12351
imp 12352 89
imp 12353 89
all 12354
imp 12355 89
imp 2649 12356
imp 12317 12357
imp 1832 12358
imp 367 2261
imp 332 12360
all 12361
= 5 11529
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 11528 12367
imp 12368 89
= 606 11005
imp 12370 89
all 12371
imp 12372 89
imp 12373 89
imp 11003 12374
imp 12375 89
= 127 11005
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 11003 12381
imp 12382 89
imp 12376 12383
imp 598 12384
all 12385
all 12386
imp 12387 89
imp 12369 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 6020 12393
imp 12362 12394
imp 2502 12395
all 12396
= 777 608
imp 12398 89
all 12399
imp 12400 89
imp 12401 89
imp 605 12402
imp 12403 89
imp 12404 622
imp 598 12405
all 12406
all 12407
imp 12408 89
imp 594 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 367 12414
imp 587 12415
imp 580 12416
all 12417
all 12418
spec 638 5 1901
spec 12419 127 12420
spec 12397 17 12421
spec 12359 1 12422
mp 447 12423 1901
= 8 606
imp 12425 89
all 12426
imp 12427 89
imp 12428 1689
imp 332 12429
spec 12430 1 1901
mp 332 12431 1901
= 143 599
imp 12433 89
all 12434
imp 12435 89
imp 2645 123
imp 5099 12437
spec 140 1 1901
spec 139 127 12439
spec 12438 282 12440
mp 451 12441 1901
mp 12436 12442 1901
mp 6020 12432 12443
intro 12444
intro 12445
gen 12446
mp 458 12424 12447
= 3431 142
imp 12449 89
all 12450
imp 12451 89
imp 10135 123
imp 11152 12453
spec 139 599 12439
spec 12454 127 12455
* 648 606
s 12457
= 7 12458
imp 12459 89
all 12460
imp 12461 89
* 1 12458
+ 12463 5
= 777 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 12462 12469
imp 12470 89
= 8 777
imp 12472 89
all 12473
imp 12474 89
imp 12471 12475
= 8 810
imp 12477 89
all 12478
imp 12479 89
imp 819 12480
all 12481
= 8 1867
imp 12483 89
all 12484
imp 12485 89
imp 11517 12486
all 12487
all 12488
spec 643 599 1901
spec 12489 282 12490
spec 12482 17 12491
spec 12476 1 12492
mp 10946 12493 1901
mp 12428 12456 12494
mp 12452 12495 1901
mp 451 12448 12496
imp 11035 12346
imp 3515 12498
all 12499
all 12500
imp 12501 89
all 12502
imp 12503 89
spec 12502 1 1901
= 5 282
imp 12506 89
= 752 606
imp 12508 89
all 12509
imp 12510 89
= 599 11630
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 11629 12516
imp 12517 89
= 142 11630
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 11629 12523
imp 12524 89
imp 12518 12525
imp 12511 12526
= 282 11005
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 11003 12532
imp 12533 89
imp 12376 12534
imp 1167 12535
all 12536
spec 12537 5 1901
spec 12527 1 12538
mp 770 12539 1901
* 386 1867
s 12541
= 7 12542
imp 12543 89
all 12544
imp 12545 89
* 1 12542
+ 12547 5
= 1953 12548
imp 12549 89
all 12550
imp 12551 89
imp 12552 89
imp 12546 12553
imp 12554 89
imp 12555 12518
imp 12511 12556
imp 11059 12376
imp 1167 12558
all 12559
spec 12560 5 1901
spec 12557 1 12561
mp 770 12562 1901
mp 11012 12563 1901
mp 12065 12540 12564
intro 12565
spec 11154 282 11155
spec 11161 282 11162
mp 880 12568 1901
mp 5104 12567 12569
mp 12507 12570 1901
mp 770 12566 12571
mp 11956 1901 12572
intro 12573
* 6 777
s 12575
= 184 12576
imp 12577 89
all 12578
imp 12579 89
* 1 12576
+ 12581 17
= 142 12582
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 12580 12587
imp 12588 89
subst 1264 5 282 1901 2918
* 876 810
s 12591
= 7 12592
imp 12593 89
all 12594
imp 12595 89
* 1 12592
+ 12597 5
= 1867 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12596 12603
imp 12604 89
* 1974 777
s 12606
= 7 12607
imp 12608 89
all 12609
imp 12610 89
* 1 12607
+ 12612 5
= 142 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12611 12618
imp 12619 89
= 649 12592
imp 12621 89
all 12622
imp 12623 89
+ 12597 142
= 1867 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12624 12630
imp 12631 89
* 1974 1867
s 12633
= 1973 12634
imp 12635 89
all 12636
imp 12637 89
* 1 12634
+ 12639 282
= 1953 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12638 12645
imp 12646 89
= 7 12634
imp 12648 89
all 12649
imp 12650 89
+ 12639 5
= 1953 12652
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
imp 12651 12657
imp 12658 89
imp 12659 2650
imp 12647 12660
* 2061 1953
s 12662
= 184 12663
imp 12664 89
all 12665
imp 12666 89
* 1 12663
+ 12668 17
= 2041 12669
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 12667 12674
imp 12675 89
= 7 12663
imp 12677 89
all 12678
imp 12679 89
+ 12668 5
= 2041 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 12680 12686
imp 12687 89
imp 12688 119
imp 12676 12689
all 12690
* 386 2041
s 12692
= 184 12693
imp 12694 89
all 12695
imp 12696 89
* 1 12693
+ 12698 17
= 2129 12699
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 12697 12704
imp 12705 89
= 7 12693
imp 12707 89
all 12708
imp 12709 89
+ 12698 5
= 2129 12711
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
imp 12710 12716
imp 12717 89
imp 12718 119
imp 12706 12719
all 12720
all 12721
= 2202 549
imp 12723 89
all 12724
imp 12725 89
imp 12726 89
imp 547 12727
imp 12728 89
= 2202 704
imp 12730 89
all 12731
imp 12732 89
imp 12733 89
imp 703 12734
imp 12735 89
imp 12736 119
imp 12729 12737
all 12738
all 12739
all 12740
spec 717 810 1901
spec 12741 777 12742
spec 12722 282 12743
spec 12691 127 12744
spec 12661 1 12745
mp 12632 12746 1901
mp 12605 12747 1901
subst 12620 127 1 12748 1901
intro 12749
* 6 1867
s 12751
= 184 12752
imp 12753 89
all 12754
imp 12755 89
* 1 12752
+ 12757 17
= 1953 12758
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12756 12763
imp 12764 89
subst 2262 282 5 12590 2291
subst 12765 5 282 12766 1901
mp 12605 12750 12767
subst 12589 282 5 12590 12768
mp 11956 1901 12769
intro 12770
mp 12507 12574 12771
intro 12772
dne 12773
intro 12774
intro 12775
gen 12776
gen 12777
mp 12287 12505 12778
intro 12779
intro 12780
mp 12309 1901 1901
intro 12782
intro 12783
mp 12311 1901 12784
intro 12785
dne 12786
mp 12309 12781 12787
intro 12788
mp 12305 1901 1901
intro 12790
intro 12791
mp 12311 1901 12792
intro 12793
dne 12794
mp 12305 12789 12795
intro 12796
mp 12312 12797 1901
mp 12504 1901 12798
intro 12799
gen 12800
mp 12314 12497 12801
intro 12802
dne 12803
mp 12290 1901 12804
intro 12805
gen 12806
mp 12266 12283 12807
intro 12808
dne 12809
mp 12264 1901 12810
intro 12811
gen 12812
mp 12187 12253 12813
intro 12814
dne 12815
intro 12816
= 25 183
imp 12818 89
all 12819
imp 12820 89
imp 201 123
imp 12821 12822
spec 139 208 12439
spec 12823 17 12824
spec 117 1 1901
mp 117 12825 12826
mp 510 12827 1901
mp 367 12817 12828
intro 12829
intro 12830
gen 12831
mp 12206 12252 12832
mp 12190 12193 12833
intro 12834
intro 12835
intro 12836
gen 12837
gen 12838
gen 12839
gen 12840
mp 751 12181 12841
intro 12842
+ 557 5
= 12844 282
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 703 12849
imp 12850 89
+ 557 17
= 12852 282
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 547 12857
imp 12858 89
= 752 12292
imp 12860 89
all 12861
imp 12862 89
* 12292 1
+ 12864 127
= 12865 599
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 12863 12870
imp 12871 89
= 7 12292
imp 12873 89
all 12874
imp 12875 89
+ 12864 5
= 12877 599
imp 12878 89
all 12879
imp 12880 89
imp 12881 89
imp 12876 12882
imp 12883 89
imp 12884 1579
imp 12872 12885
* 12319 1
+ 12887 17
= 12888 606
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12323 12893
imp 12894 89
= 7 12319
imp 12896 89
all 12897
imp 12898 89
+ 12887 5
= 12900 606
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 12899 12905
imp 12906 89
imp 12907 119
imp 12895 12908
all 12909
= 674 777
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 673 12915
imp 12916 89
= 392 777
imp 12918 89
all 12919
imp 12920 89
imp 12921 89
imp 390 12922
imp 12923 89
imp 12924 119
imp 12917 12925
all 12926
all 12927
spec 693 142 1901
spec 12928 267 12929
spec 12910 5 12930
spec 12886 1 12931
+ 12297 5
= 599 12933
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
imp 12876 12938
imp 12939 89
imp 12940 12884
* 601 1
+ 12942 5
= 12943 606
imp 12944 89
all 12945
imp 12946 89
imp 12947 89
imp 605 12948
imp 12949 89
imp 615 12950
all 12951
= 777 274
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 272 12957
imp 12958 89
= 406 777
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 272 12964
imp 12965 89
imp 12959 12966
all 12967
all 12968
spec 698 142 1901
spec 12969 127 12970
spec 12952 17 12971
spec 12941 5 12972
mp 556 12973 1901
mp 12859 12932 12974
spec 12941 1 12972
mp 711 12976 1901
mp 12851 12975 12977
intro 12978
intro 12979
gen 12980
gen 12981
gen 12982
gen 12983
gen 12984
mp 718 12843 12985
intro 12986
mp 272 1901 1901
intro 12988
intro 12989
mp 280 1901 12990
intro 12991
dne 12992
mp 272 1901 12993
mp 278 1901 1901
intro 12995
intro 12996
mp 280 1901 12997
intro 12998
dne 12999
spec 12854 1 1901
* 515 5
+ 13002 17
= 13003 1
subst 2343 142 274 1901 6149
= 13003 42
= 557 548
spec 66 268 1901
spec 13007 1 13008
refl 406
law 13010
subst 13006 405 273 13009 13011
subst 13004 274 142 13005 13012
mp 407 13001 13013
intro 13014
mp 12856 1901 13015
intro 13016
gen 13017
mp 277 13000 13018
intro 13019
dne 13020
mp 410 12994 13021
intro 13022
intro 13023
gen 13024
gen 13025
gen 13026
gen 13027
mp 699 12987 13028
intro 13029
imp 660 89
all 13031
+ 655 17
= 656 13033
= 3891 7222
imp 13035 1904
spec 6141 17 6142
spec 13036 655 13037
+ 9948 142
= 13039 1
* 650 1
+ 13041 127
+ 9948 127
= 13042 13043
= 752 650
imp 13045 89
all 13046
imp 13047 89
= 649 876
imp 13049 89
all 13050
imp 13051 89
+ 1018 127
= 13053 599
+ 13041 142
= 13055 599
imp 13056 219
imp 13054 13057
imp 13052 13058
= 1973 1974
imp 13060 89
all 13061
imp 13062 89
+ 1171 142
= 13064 606
* 876 1
+ 13066 282
= 13067 606
imp 13068 219
imp 13065 13069
imp 13063 13070
all 13071
= 2754 2061
imp 13073 89
all 13074
imp 13075 89
+ 1975 282
= 13077 777
* 1974 1
+ 13079 17
= 13080 777
imp 13081 219
imp 13078 13082
imp 13076 13083
all 13084
all 13085
= 649 2149
imp 13087 89
all 13088
imp 13089 89
+ 2062 127
= 13091 810
* 2061 1
+ 13093 17
= 13094 810
imp 13095 219
imp 13092 13096
imp 13090 13097
all 13098
all 13099
all 13100
all 6071
spec 668 282 1901
spec 13102 142 13103
spec 13101 17 13104
spec 13086 127 13105
spec 13072 1 13106
spec 13059 5 13107
mp 13048 13108 1901
mp 660 13109 1901
mp 657 13110 1901
mp 123 8314 13111
= 1973 876
imp 13113 89
all 13114
imp 13115 89
= 13039 599
= 13042 599
imp 13118 367
imp 13117 13119
imp 13116 13120
= 2754 1974
imp 13122 89
all 13123
imp 13124 89
+ 1171 282
= 13126 606
+ 13066 142
= 13128 606
imp 13129 219
imp 13127 13130
imp 13125 13131
all 13132
= 2882 2061
imp 13134 89
all 13135
imp 13136 89
+ 1975 599
= 13138 777
imp 13139 13082
imp 13137 13140
all 13141
all 13142
spec 13101 127 13104
spec 13143 17 13144
spec 13133 5 13145
spec 13121 1 13146
mp 654 13147 1901
mp 657 13148 1901
mp 660 13149 1901
mp 219 13112 13150
subst 1264 5 1 13151 2918
subst 1275 1 5 13152 3465
refl 13033
law 13154
subst 13044 5 1 13153 13155
= 1 13053
refl 659
law 13158
subst 13157 659 282 1901 13159
subst 2367 659 13033 13156 13160
subst 13040 282 13033 13161 1901
mp 13034 13038 13162
mp 1855 1901 13163
intro 13164
gen 13165
mp 13032 1901 13166
intro 13167
dne 13168
mp 37 1901 13169
intro 13170
gen 13171
mp 677 1901 13172
intro 13173
dne 13174
intro 13175
mp 685 1901 1901
intro 13177
intro 13178
mp 687 1901 13179
intro 13180
dne 13181
mp 685 13176 13182
intro 13183
mp 390 1901 1901
intro 13185
intro 13186
mp 687 1901 13187
intro 13188
dne 13189
mp 390 13184 13190
intro 13191
mp 688 13192 1901
intro 13193
mp 678 1901 1901
intro 13195
intro 13196
mp 680 1901 13197
intro 13198
dne 13199
mp 678 13194 13200
intro 13201
intro 8210
intro 13203
mp 680 1901 13204
intro 13205
dne 13206
mp 673 13202 13207
intro 13208
mp 681 13209 1901
intro 13210
intro 13211
gen 13212
gen 13213
gen 13214
gen 13215
mp 694 13030 13216
intro 13217
s 13039
+ 13219 1
= 13220 13039
imp 13221 89
all 13222
imp 13223 89
spec 196 656 1901
+ 13053 1
= 13226 13039
imp 13227 89
all 13228
imp 13229 89
= 13220 13053
imp 13231 89
all 13232
imp 13233 89
+ 10294 282
s 13235
+ 13236 1
+ 3938 142
= 13237 13238
imp 13239 89
all 13240
imp 13241 89
+ 13238 1
= 13243 5
imp 13244 89
all 13245
imp 13246 89
= 13237 5
imp 13248 89
all 13249
imp 13250 89
imp 13247 13251
imp 13242 13252
* 1974 142
+ 13254 599
s 13255
+ 13256 1
= 13257 17
imp 13258 89
all 13259
imp 13260 89
= 13257 5
imp 13262 89
all 13263
imp 13264 89
imp 123 13265
imp 13261 13266
all 13267
s 656
spec 140 13269 1901
spec 13268 659 13270
spec 13253 656 13271
+ 9948 650
+ 13273 1
= 13274 13053
imp 13275 89
all 13276
imp 13277 89
= 13220 13273
imp 13279 89
all 13280
imp 13281 89
+ 10294 876
= 13237 13283
imp 13284 89
all 13285
imp 13286 89
+ 13283 1
= 13288 5
imp 13289 89
all 13290
imp 13291 89
imp 13292 13251
imp 13287 13293
+ 655 648
spec 13268 13295 13270
spec 13294 659 13296
+ 9948 648
+ 13298 1
= 13299 13273
imp 13300 89
all 13301
imp 13302 89
= 13220 13298
imp 13304 89
all 13305
imp 13306 89
+ 10294 650
= 13237 13308
imp 13309 89
all 13310
imp 13311 89
+ 13308 1
= 13313 5
imp 13314 89
all 13315
imp 13316 89
imp 13317 13251
imp 13312 13318
+ 655 386
spec 13268 13320 13270
spec 13319 13295 13321
= 13269 13320
= 13219 1
imp 13324 13251
spec 125 13269 1901
spec 13325 13320 13326
= 1 13298
addS 655 127
law 13329
refl 13320
law 13331
subst 13328 13320 13269 13330 13332
mp 13323 13327 13333
mp 13307 13322 13334
+ 9948 1
= 13336 9948
imp 13337 89
all 13338
imp 13339 89
+ 10294 1
= 13341 10294
imp 13342 89
all 13343
imp 13344 89
+ 10294 5
= 13313 13346
imp 13347 89
all 13348
imp 13349 89
imp 2823 13350
imp 13345 13351
+ 13254 1
= 13353 13254
imp 13354 89
all 13355
imp 13356 89
+ 13254 17
+ 13358 1
+ 13254 5
= 13359 13360
imp 13361 89
all 13362
imp 13363 89
imp 123 13364
imp 13357 13365
all 13366
+ 11331 1
= 13368 127
imp 13369 89
all 13370
imp 13371 89
+ 11331 17
+ 13373 1
= 13374 150
imp 13375 89
all 13376
imp 13377 89
imp 123 13378
imp 13372 13379
all 13380
all 13381
spec 159 655 1901
spec 13382 655 13383
spec 13367 386 13384
spec 13352 648 13385
spec 107 655 1901
mp 13340 13386 13387
mp 654 13388 1901
mp 13303 13335 13389
mp 13282 13297 13390
+ 1018 1
= 13392 13053
imp 13393 89
all 13394
imp 13395 89
= 13274 1018
imp 13397 89
all 13398
imp 13399 89
= 13288 3938
imp 13401 89
all 13402
imp 13403 89
= 3939 5
imp 13405 89
all 13406
imp 13407 89
imp 13408 13292
imp 13404 13409
+ 13254 1974
+ 13411 1
= 13412 17
imp 13413 89
all 13414
imp 13415 89
= 13412 5
imp 13417 89
all 13418
imp 13419 89
imp 123 13420
imp 13416 13421
all 13422
spec 140 13295 1901
spec 13423 658 13424
spec 13410 659 13425
* 650 183
+ 13427 1
= 13428 1018
imp 13429 89
all 13430
imp 13431 89
= 13274 13427
imp 13433 89
all 13434
imp 13435 89
* 876 386
= 13288 13437
imp 13438 89
all 13439
imp 13440 89
+ 13437 1
= 13442 5
imp 13443 89
all 13444
imp 13445 89
imp 13446 13292
imp 13441 13447
* 648 6
spec 13423 13449 13424
spec 13448 658 13450
= 13295 13449
= 13273 1
imp 13453 13292
spec 125 13295 1901
spec 13454 13449 13455
= 1 13427
mulS 648 5
law 13458
refl 13449
law 13460
subst 13457 13449 13295 13459 13461
mp 13452 13456 13462
mp 13436 13451 13463
= 13442 1171
imp 13465 89
all 13466
imp 13467 89
imp 2678 13468
imp 10293 13469
= 2882 1974
imp 13471 89
all 13472
imp 13473 89
= 3948 1975
imp 13475 89
all 13476
imp 13477 89
imp 123 13478
imp 13474 13479
all 13480
= 2443 127
imp 13482 89
all 13483
imp 13484 89
* 2061 17
+ 13486 1
= 13487 163
imp 13488 89
all 13489
imp 13490 89
imp 123 13491
imp 13485 13492
all 13493
all 13494
spec 172 648 1901
spec 13495 648 13496
spec 13481 6 13497
spec 13470 1 13498
mp 10289 13499 10327
mp 201 13500 1901
mp 13432 13464 13501
mp 13400 13426 13502
= 659 659
spec 13394 17 1901
mp 13504 13505 13159
intro 13506
mp 13396 13503 13507
mp 13278 13391 13508
mp 13234 13272 13509
= 659 656
= 13053 1
imp 13512 13247
spec 125 659 1901
spec 13513 656 13514
= 1 13039
refl 656
law 13517
subst 13516 656 282 1901 13518
subst 13512 282 656 13519 1901
mp 13511 13515 13520
mp 13230 13510 13521
mp 13224 13225 13522
intro 13523
mp 201 13524 3976
intro 13525
dne 13526
intro 13527
intro 13528
intro 13529
gen 13530
gen 13531
gen 13532
gen 13533
gen 13534
gen 13535
mp 669 13218 13536
intro 13537
imp 1275 89
spec 225 1 1901
spec 224 5 13540
mp 219 13541 7922
subst 1275 1 5 1901 3465
mp 119 2812 13543
mp 123 1901 13544
intro 13545
mp 13539 13542 13546
intro 13547
gen 13548
gen 13549
mp 647 13538 13550
intro 13551
+ 5 273
= 13553 142
spec 5097 273 1901
* 5 515
+ 17 13556
= 13557 1
spec 2996 273 2997
subst 13558 274 142 13005 13559
mp 13554 13555 13560
intro 13561
mp 5099 1901 13562
intro 13563
gen 13564
mp 277 13000 13565
intro 13566
dne 13567
intro 13568
gen 13569
gen 13570
gen 13571
gen 13572
mp 644 13552 13573
intro 13574
s 6095
* 13576 1
* 12292 17
s 13578
= 13577 13579
imp 13580 89
all 13581
imp 13582 89
imp 1531 13583
all 13584
imp 13585 89
all 13586
imp 219 455
imp 332 13588
all 13589
* 6 599
s 13591
* 13592 1
* 10933 17
s 13594
= 13593 13595
imp 13596 89
all 13597
imp 13598 89
imp 510 13599
all 13600
imp 13601 89
all 13602
imp 13603 89
imp 13590 13604
imp 447 13605
spec 529 17 1901
spec 13606 5 13607
mp 580 13608 1901
mp 587 13609 1901
+ 12297 127
= 5 13611
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 12863 13616
imp 13617 89
imp 786 11956
imp 770 13619
all 13620
all 13621
imp 13622 89
imp 13618 13623
imp 13624 89
imp 13625 89
all 13626
imp 13627 89
s 13002
* 514 282
+ 13630 17
* 13629 13631
+ 282 13632
= 13633 549
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
imp 547 13638
imp 13639 89
* 12319 127
s 13641
* 12318 606
+ 13643 142
* 13642 13644
+ 606 13645
= 13646 608
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 605 13651
imp 13652 89
imp 615 13653
imp 598 13654
all 13655
all 13656
imp 13657 89
imp 13640 13658
imp 13659 89
s 405
* 267 142
+ 13662 5
* 13661 13663
+ 142 13664
spec 13626 13665 1901
= 25 514
imp 13667 89
all 13668
imp 13669 89
imp 136 11160
spec 190 5 1901
spec 13671 267 13672
= 143 514
imp 13674 89
all 13675
imp 13676 89
imp 2645 136
imp 6008 13678
= 143 17
imp 13680 89
all 13681
imp 13682 89
imp 123 722
imp 13683 13684
all 13685
spec 140 5 1901
spec 13686 127 13687
spec 13679 267 13688
mp 5014 13689 1901
+ 3052 1
= 13691 514
imp 13692 89
all 13693
imp 13694 89
= 143 3052
imp 13696 89
all 13697
imp 13698 89
* 51 282
= 2641 13700
imp 13701 89
all 13702
imp 13703 89
+ 13700 1
= 13705 5
imp 13706 89
all 13707
imp 13708 89
imp 13709 2645
imp 13704 13710
= 3422 17
imp 13712 89
all 13713
imp 13714 89
imp 123 6016
imp 13715 13716
all 13717
spec 140 127 1901
spec 13718 2972 13719
spec 13711 267 13720
= 127 2972
spec 7798 2972 7799
= 1 3052
spec 56 127 1901
refl 2972
law 13726
subst 13724 2972 127 13725 13727
mp 13722 13723 13728
mp 13699 13721 13729
= 143 142
imp 13731 89
all 13732
imp 13733 89
= 13705 655
imp 13735 89
all 13736
imp 13737 89
imp 2645 13738
imp 5968 13739
= 319 650
imp 13741 89
all 13742
imp 13743 89
+ 2961 1
= 13745 1018
imp 13746 89
all 13747
imp 13748 89
imp 123 13749
imp 13744 13750
all 13751
= 13745 163
imp 13753 89
all 13754
imp 13755 89
imp 123 13756
imp 580 13757
all 13758
all 13759
spec 172 51 1901
spec 13760 183 13761
spec 13752 127 13762
spec 13740 127 13763
spec 323 17 1901
mp 5964 13764 13765
spec 107 127 1901
mp 13734 13766 13767
mp 13695 13730 13768
mp 13677 13690 13769
mp 13670 13673 13770
mp 547 1901 13771
* 1 13663
+ 13773 142
* 13774 268
+ 13775 5
= 13665 13776
spec 13635 13774 1901
s 557
* 13779 13631
+ 282 13780
* 1 13631
+ 13782 282
* 13783 515
+ 13784 17
= 13781 13785
s 12864
* 12291 599
+ 13788 5
* 13787 13789
+ 599 13790
* 1 13789
+ 13792 599
* 13793 12292
+ 13794 5
= 13791 13795
all 13796
s 12887
* 12318 17
+ 13799 5
* 13798 13800
+ 17 13801
* 1 13800
+ 13803 17
* 13804 12319
+ 13805 5
= 13802 13806
all 13807
all 13808
spec 542 267 1901
spec 13809 142 13810
spec 13797 5 13811
spec 13786 1 13812
mp 13777 13778 13813
intro 13814
mp 13637 13772 13815
intro 13816
mp 13640 1901 13817
= 12942 13645
imp 13819 89
all 13820
imp 13821 89
* 11492 1
= 13823 5
imp 13824 89
all 13825
imp 13826 89
+ 777 5
= 13828 11529
imp 13829 89
all 13830
imp 13831 89
imp 13832 89
imp 11528 13833
imp 13834 89
imp 13827 13835
imp 11536 13836
+ 13788 127
* 13579 13838
= 184 11538
imp 13840 89
all 13841
imp 13842 89
+ 11543 17
= 810 13844
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 13843 13849
imp 13850 89
* 11538 1
= 13852 5
imp 13853 89
all 13854
imp 13855 89
+ 810 5
= 13857 13844
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 13843 13862
imp 13863 89
imp 13856 13864
imp 13851 13865
all 13866
= 184 12073
imp 13868 89
all 13869
imp 13870 89
+ 12078 17
= 1867 13872
imp 13873 89
all 13874
imp 13875 89
imp 13876 89
imp 13871 13877
imp 13878 89
* 12073 1
= 13880 5
imp 13881 89
all 13882
imp 13883 89
+ 1867 5
= 13885 13872
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13871 13890
imp 13891 89
imp 13884 13892
imp 13879 13893
all 13894
all 13895
= 1953 549
imp 13897 89
all 13898
imp 13899 89
imp 13900 89
imp 547 13901
imp 13902 89
+ 1953 5
= 13904 549
imp 13905 89
all 13906
imp 13907 89
imp 13908 89
imp 547 13909
imp 13910 89
imp 561 13911
imp 13903 13912
all 13913
all 13914
all 13915
spec 575 599 1901
spec 13916 282 13917
spec 13896 5 13918
spec 13867 1 13919
spec 13837 13839 13920
mp 615 13921 1901
= 12942 13642
imp 13923 89
all 13924
imp 13925 89
* 876 606
s 13927
* 13928 142
s 13929
= 13823 13930
imp 13931 89
all 13932
imp 13933 89
* 13930 5
= 13823 13935
imp 13936 89
all 13937
imp 13938 89
imp 13934 13939
= 13852 17
imp 13941 89
all 13942
imp 13943 89
= 13852 69
imp 13945 89
all 13946
imp 13947 89
imp 13944 13948
all 13949
spec 352 13576 1901
spec 13950 13579 13951
spec 13940 13838 13952
* 6 606
s 13954
* 13955 1
= 13956 13930
imp 13957 89
all 13958
imp 13959 89
imp 5556 13960
spec 13961 5 1901
mp 598 13962 1901
mp 13926 13953 13963
mp 13822 13922 13964
intro 13965
intro 13966
gen 13967
gen 13968
mp 13657 13818 13969
intro 13970
mp 13660 13666 13971
intro 13972
mp 13628 1901 13973
intro 13974
gen 13975
mp 13587 13610 13976
intro 13977
dne 13978
intro 13979
intro 13980
intro 13981
gen 13982
gen 13983
gen 13984
gen 13985
mp 639 13575 13986
intro 13987
mp 547 1901 1901
intro 13989
intro 13990
mp 555 1901 13991
intro 13992
dne 13993
mp 547 1901 13994
mp 553 1901 1901
intro 13996
intro 13997
mp 555 1901 13998
intro 13999
dne 14000
+ 599 17
= 14002 13611
imp 14003 89
all 14004
imp 14005 89
= 12864 17
imp 14007 89
all 14008
+ 606 127
+ 12324 142
= 14010 14011
imp 14012 89
all 14013
imp 14014 89
* 8 12292
+ 14016 127
= 14002 14017
spec 14013 8 1901
* 18 12319
+ 14020 142
= 7222 14021
* 5 12292
+ 14023 127
refl 599
law 14025
subst 2355 599 14024 1901 14026
* 17 12319
+ 14028 142
+ 14029 1
= 14030 14021
* 12319 5
= 1 14032
refl 12864
law 14034
subst 14033 12864 17 1901 14035
subst 1344 17 12864 14036 6340
+ 14029 14032
= 14038 1
* 1 4522
* 5 4522
+ 283 127
+ 14041 14042
+ 5 14043
+ 3136 14044
+ 14040 14045
+ 1 14046
= 1 14021
= 14021 1
+ 14041 283
+ 5 14050
+ 3136 14051
+ 14040 14052
+ 1 14053
+ 14054 127
* 5 4584
* 17 4584
+ 14057 6805
+ 17 14058
+ 924 14059
+ 14056 14060
+ 5 14061
+ 14062 142
= 14063 1
+ 14053 127
+ 1 14065
+ 14061 142
+ 5 14067
= 14068 8
= 14067 1
+ 14052 127
+ 14040 14071
+ 14060 142
+ 14056 14073
+ 14056 1
= 14074 14075
= 14073 1
+ 14051 127
+ 3136 14078
+ 14059 142
+ 924 14080
+ 924 1
= 14081 14082
= 14080 1
+ 14050 127
+ 5 14085
+ 14058 142
+ 17 14087
= 14088 25
+ 14058 1
+ 6805 1
+ 14057 14091
= 14090 14092
* 599 606
* 127 14094
+ 14095 5
+ 14096 1
+ 14095 8
= 14097 14098
all 14099
spec 23 14041 1901
spec 14100 283 14101
spec 14093 127 14102
refl 14086
law 14104
subst 14089 14085 14043 14103 14105
+ 14059 1
+ 17 14090
= 14107 14108
+ 127 8
= 174 14110
all 14111
spec 23 5 1901
spec 14112 14050 14113
spec 14109 127 14114
subst 14084 14086 14044 14106 14115
refl 14079
law 14117
subst 14083 14078 14044 14116 14118
+ 14060 1
+ 924 14107
= 14120 14121
+ 6943 5
+ 14123 1
+ 6943 8
= 14124 14125
all 14126
spec 23 3136 1901
spec 14127 14051 14128
spec 14122 127 14129
subst 14077 14079 14045 14119 14130
refl 14072
law 14132
subst 14076 14071 14045 14131 14133
+ 14061 1
+ 14056 14120
= 14135 14136
* 17 14094
+ 14138 5
+ 14139 1
+ 14138 8
= 14140 14141
all 14142
spec 23 14040 1901
spec 14143 14052 14144
spec 14137 127 14145
subst 14070 14072 14046 14134 14146
refl 14066
law 14148
subst 14069 14065 14046 14147 14149
+ 14062 1
+ 5 14135
= 14151 14152
spec 23 1 1901
spec 22 14053 14154
spec 14153 127 14155
subst 14064 14066 14047 14150 14156
= 14021 3891
= 14020 1
+ 4522 282
+ 51 14160
* 13 14161
+ 4584 599
+ 51 14163
* 7632 14164
= 14165 1
+ 14040 3136
+ 1 14167
+ 14168 14051
+ 14056 924
+ 5 14170
+ 14171 14059
= 14172 1
+ 14167 14051
+ 1 14174
+ 14170 14059
+ 5 14176
= 14177 8
+ 14170 1
+ 14056 14082
= 14179 14180
spec 14143 3136 14144
spec 14181 14051 14182
refl 14175
law 14184
subst 14178 14174 14053 14183 14185
+ 14171 1
+ 5 14179
= 14187 14188
spec 22 14167 14154
spec 14189 14051 14190
subst 14173 14175 14054 14186 14191
* 1 14161
* 5 14161
+ 14193 14194
* 5 14164
* 17 14164
+ 14196 14197
= 14198 1
+ 14168 14194
+ 14171 14197
= 14201 14187
= 14197 1
* 5 51
* 5 14160
+ 14204 14205
* 17 14163
+ 4289 14207
= 14208 1
+ 5 14205
+ 17 14207
= 14211 25
+ 4584 1
* 17 14213
+ 14057 70
= 14214 14215
* 127 8
+ 163 341
= 14217 14218
all 14219
spec 74 5 1901
spec 14220 4522 14221
spec 14216 282 14222
refl 14210
law 14224
subst 14212 14205 14050 14223 14225
+ 1 14207
= 14208 14227
refl 14206
law 14229
subst 14228 14204 5 9096 14230
subst 14209 14210 14051 14226 14231
* 17 319
+ 4289 70
= 14233 14234
spec 14220 51 14221
spec 14235 14160 14236
subst 14203 14206 14051 14232 14237
refl 14200
law 14239
subst 14202 14194 14051 14238 14240
+ 1 14197
= 14198 14242
= 14196 1
* 1 14160
+ 52 14245
* 5 14163
+ 14204 14247
= 14248 1
+ 1 14245
+ 5 14247
= 14251 8
* 5 14213
+ 14056 59
= 14253 14254
spec 74 1 1901
spec 73 4522 14256
spec 14255 282 14257
refl 14250
law 14259
subst 14252 14245 14167 14258 14260
+ 1 14247
= 14248 14262
spec 53 1 1901
refl 14246
law 14265
subst 14263 52 1 14264 14266
subst 14249 14250 14168 14261 14267
* 5 319
+ 14204 59
= 14269 14270
spec 73 51 14256
spec 14271 14160 14272
subst 14244 14246 14168 14268 14273
refl 14195
law 14275
subst 14243 14193 14168 14274 14276
subst 14199 14200 14169 14241 14277
* 7632 1
+ 59 70
= 14279 14280
spec 80 1 1901
spec 79 5 14282
spec 14281 14161 14283
subst 14166 14195 14169 14278 14284
subst 14166 14169 14054 14192 14285
* 13 12292
* 7632 12319
= 14288 14279
= 12319 1
+ 14160 51
+ 14163 51
= 14292 1
+ 51 282
+ 4522 14294
+ 4584 319
+ 51 14213
= 14296 14297
+ 14094 8
+ 14094 1
+ 5 14300
= 14299 14301
all 14302
spec 34 4522 1901
spec 14303 51 14304
spec 14298 282 14305
+ 4522 9377
+ 599 51
+ 4584 14308
= 14309 14213
spec 7294 51 7295
refl 14307
law 14312
subst 14310 9377 14294 14311 14313
+ 14163 1
+ 4584 3422
= 14315 14316
+ 14094 5
+ 14318 1
= 14319 14299
all 14320
spec 23 4522 1901
spec 14321 282 14322
spec 14317 51 14323
subst 14293 14307 14295 14314 14324
subst 14293 14295 14161 14306 14325
s 14160
= 1 14292
+ 14160 0
s 14329
+ 14163 0
s 14331
= 14332 208
add0 14160
law 14334
refl 14330
law 14336
subst 14333 14329 14160 14335 14337
addS 14160 0
law 14339
subst 14293 14330 14327 14338 14340
refl 14291
law 14342
subst 14328 14291 14327 14341 14343
= 12319 208
= 12318 1
* 3858 282
* 14294 599
= 14348 1
+ 282 4522
spec 7294 4522 7295
+ 13700 4522
* 51 599
+ 14353 4584
+ 1 4584
= 14354 14355
spec 56 282 1901
refl 14352
law 14358
subst 14356 13700 282 14357 14359
* 14294 1
+ 55 1436
= 14361 14362
spec 3882 142 3883
spec 14363 282 14364
subst 14349 14352 14350 14360 14365
subst 14349 14350 14160 14351 14366
= 12318 6829
= 650 1
= 1 9377
= 9377 1
= 9009 208
add0 142
law 14373
refl 3901
law 14375
subst 14372 3900 142 14374 14376
addS 142 0
law 14378
subst 14371 3901 648 14377 14379
refl 3895
law 14381
subst 14370 3895 648 14380 14382
subst 14369 3895 3858 9380 14383
refl 12291
law 14385
subst 14368 648 3858 14384 14386
subst 14346 14347 14160 14367 14387
refl 12292
law 14389
subst 14345 12291 14160 14388 14390
subst 14290 14327 14291 14344 14391
subst 14290 14291 14161 14326 14392
refl 14287
law 14394
subst 14289 12292 14161 14393 14395
= 14020 12324
refl 14016
law 14398
subst 14397 8 13 7654 14399
subst 14159 14287 14162 14396 14400
subst 14159 14162 14054 14286 14401
refl 14017
law 14403
subst 14158 14016 14054 14402 14404
subst 14049 14055 14047 14157 14405
subst 14048 14017 14047 14406 14404
+ 14044 14168
+ 6805 142
+ 14057 14409
+ 17 14410
+ 14411 14171
= 14412 1
+ 3136 14043
+ 14040 14414
+ 1 14415
+ 5 14416
+ 924 14410
+ 14056 14418
+ 5 14419
+ 17 14420
= 14421 1
+ 5 14415
+ 1 14423
+ 17 14419
+ 5 14425
= 14426 8
= 14425 1
+ 5 14414
+ 14040 14429
+ 17 14418
+ 14056 14431
= 14432 14075
+ 17 14082
+ 924 25
= 14434 14435
+ 5 128
= 14110 14437
all 14438
spec 34 5 1901
spec 14439 3136 14440
spec 14436 14043 14441
refl 14430
law 14443
subst 14433 14429 14045 14442 14444
+ 17 14075
+ 14056 25
= 14446 14447
spec 14439 14040 14440
spec 14448 14414 14449
subst 14428 14430 14046 14445 14450
refl 14424
law 14452
subst 14427 14423 14046 14451 14453
spec 14439 1 14440
spec 32 14415 14455
subst 14422 14424 14047 14454 14456
+ 14043 14168
+ 5 14458
+ 14410 14171
+ 17 14460
= 14461 25
= 14460 1
+ 3136 14042
+ 14040 14464
+ 1 14465
+ 14041 14466
+ 924 14409
+ 14056 14468
+ 5 14469
+ 14057 14470
= 14471 1
+ 14041 14465
+ 1 14473
+ 14057 14469
+ 5 14475
= 14476 8
= 14475 1
+ 14041 14464
+ 14040 14479
+ 14057 14468
+ 14056 14481
= 14482 14075
+ 14057 14082
+ 14057 1
+ 924 14485
= 14484 14486
+ 14095 1
+ 5 14488
= 14098 14489
all 14490
spec 34 14041 1901
spec 14491 3136 14492
spec 14487 14042 14493
refl 14480
law 14495
subst 14483 14479 14414 14494 14496
+ 14057 14075
+ 14056 14485
= 14498 14499
spec 14491 14040 14492
spec 14500 14464 14501
subst 14478 14480 14415 14497 14502
refl 14474
law 14504
subst 14477 14473 14415 14503 14505
+ 14057 8
+ 5 14485
= 14507 14508
spec 14491 1 14492
spec 14509 14465 14510
subst 14472 14474 14416 14506 14511
+ 14042 14168
+ 14041 14513
+ 14409 14171
+ 14057 14515
= 14516 14485
= 14515 1
+ 3136 127
+ 14040 14519
+ 1 14520
+ 283 14521
+ 924 142
+ 14056 14523
+ 5 14524
+ 6805 14525
= 14526 1
+ 283 14520
+ 1 14528
+ 6805 14524
+ 5 14530
= 14531 8
= 14530 1
+ 283 14519
+ 14040 14534
+ 6805 14523
+ 14056 14536
= 14537 14075
+ 6805 14082
+ 924 14091
= 14539 14540
+ 6871 8
+ 6871 1
+ 5 14543
= 14542 14544
all 14545
spec 34 283 1901
spec 14546 3136 14547
spec 14541 127 14548
refl 14535
law 14550
subst 14538 14534 14464 14549 14551
+ 6805 14075
+ 14056 14091
= 14553 14554
spec 14546 14040 14547
spec 14555 14519 14556
subst 14533 14535 14465 14552 14557
refl 14529
law 14559
subst 14532 14528 14465 14558 14560
+ 6805 8
+ 5 14091
= 14562 14563
spec 14546 1 14547
spec 14564 14520 14565
subst 14527 14529 14466 14561 14566
+ 127 14168
+ 283 14568
+ 142 14171
+ 6805 14570
= 14571 14091
= 14570 1
+ 127 14167
+ 1 14574
+ 142 14170
+ 5 14576
= 14577 8
= 14576 1
+ 127 3136
+ 14040 14580
+ 142 924
+ 14056 14582
= 14583 14075
spec 3892 3136 3893
refl 14581
law 14586
subst 14584 14580 14519 14585 14587
+ 142 14075
+ 14056 143
= 14589 14590
+ 282 8
+ 5 2641
= 14592 14593
all 14594
spec 34 127 1901
spec 14595 14040 14596
spec 14591 3136 14597
subst 14579 14581 14520 14588 14598
refl 14575
law 14600
subst 14578 14574 14520 14599 14601
spec 14595 1 14596
spec 9371 14167 14603
subst 14573 14575 14521 14602 14604
refl 14569
law 14606
subst 14572 14568 14521 14605 14607
+ 14409 1
+ 6805 143
= 14609 14610
+ 6871 5
+ 14612 1
= 14613 14542
all 14614
spec 23 283 1901
spec 14615 127 14616
spec 14611 14168 14617
subst 14518 14569 14522 14608 14618
subst 14518 14522 14466 14567 14619
refl 14514
law 14621
subst 14517 14513 14466 14620 14622
+ 14410 1
+ 14057 14609
= 14624 14625
spec 14100 14042 14101
spec 14626 14168 14627
subst 14463 14514 14467 14623 14628
subst 14463 14467 14416 14512 14629
refl 14459
law 14631
subst 14462 14458 14416 14630 14632
+ 14411 1
+ 17 14624
= 14634 14635
spec 14112 14043 14113
spec 14636 14168 14637
subst 14413 14459 14417 14633 14638
subst 14413 14417 14047 14457 14639
+ 14044 12864
+ 14411 14032
= 14642 14634
= 14032 1
* 14161 1
* 14164 5
= 14646 1
* 14160 1
+ 55 14648
* 14163 5
+ 248 14650
= 14651 1
+ 1 14648
+ 5 14650
= 14654 8
= 14650 1
+ 4799 1436
* 4584 5
+ 14658 3073
= 14659 1
+ 14040 1436
+ 14056 3073
= 14662 14075
= 2330 6829
spec 66 282 1901
spec 14664 1 14665
refl 14661
law 14667
subst 14663 1436 3136 14666 14668
= 14659 7939
= 14658 1
* 142 3136
* 282 924
= 14673 1
* 3558 282
* 283 1
* 5 1436
= 14676 14677
spec 85 142 4869
spec 14678 282 14679
* 1469 282
* 1434 599
= 14682 6829
spec 3137 1 3138
refl 14681
law 14685
subst 14683 1469 3558 14684 14686
= 1 14682
spec 4968 1 4969
spec 4785 282 14689
subst 14688 14681 14672 14690 14686
subst 14674 14681 14675 14687 14691
subst 14674 14675 14040 14680 14692
* 282 3073
= 14694 1436
refl 4800
law 14696
subst 14695 1436 3136 14666 14697
* 4584 1
* 282 2330
= 14699 14700
spec 4968 282 4969
spec 14701 1 14702
subst 14671 4800 14672 14698 14703
subst 14671 14672 14040 14693 14704
refl 14657
law 14706
subst 14670 4799 14040 14705 14707
subst 14660 14661 14167 14669 14708
* 14163 1
+ 14699 2330
= 14710 14711
* 14318 1
* 14094 1
+ 14714 59
= 14713 14715
all 14716
spec 80 4522 1901
spec 14717 282 14718
spec 14712 1 14719
subst 14656 14657 14167 14709 14720
refl 14653
law 14722
subst 14655 14648 14167 14721 14723
+ 1 14650
= 14651 14725
refl 14649
law 14727
subst 14726 55 1 8481 14728
subst 14652 14653 14168 14724 14729
* 14164 1
+ 55 14710
= 14731 14732
spec 3882 14160 3883
spec 14733 1 14734
subst 14647 14649 14168 14730 14735
= 14032 64
subst 14737 12292 14161 14393 14035
subst 14644 14645 14168 14736 14738
refl 14641
law 14740
subst 14643 12864 14168 14739 14741
+ 1 14032
= 14038 14743
= 14029 1
= 14029 3891
= 14028 1
= 14028 70
refl 14023
law 14749
subst 14748 12292 14161 14393 14750
subst 14747 14194 14051 14238 14751
refl 14024
law 14753
subst 14746 14023 14051 14752 14754
subst 14745 14078 14044 14116 14755
+ 14024 12864
refl 14757
law 14758
subst 14744 14024 14044 14756 14759
subst 14039 14641 14408 14742 14760
subst 14039 14408 14047 14640 14761
subst 14039 14047 14017 14407 14762
subst 14031 12864 17 14037 14763
subst 14022 14024 599 14027 14764
mp 14018 14019 14765
intro 14766
mp 14015 1901 14767
intro 14768
gen 14769
mp 14009 1901 14770
intro 14771
dne 14772
mp 14006 1901 14773
intro 14774
gen 14775
mp 552 14001 14776
intro 14777
dne 14778
mp 566 13995 14779
intro 14780
intro 14781
intro 14782
gen 14783
gen 14784
gen 14785
gen 14786
gen 14787
mp 576 13988 14788
intro 14789
* 753 1564
+ 127 14791
= 14792 1
* 1 3705
* 127 127
* 17 14795
* 1 14796
+ 17 1709
+ 5 14798
+ 14797 14799
+ 4852 14800
+ 14794 14801
+ 64 14802
* 5 1564
+ 14804 127
* 14805 648
+ 14806 17
= 1 14807
= 14807 1
+ 14797 14798
+ 4852 14810
+ 14794 14811
+ 64 14812
+ 14813 5
* 5 1704
* 142 142
* 127 14816
* 5 14817
+ 127 4226
+ 14818 14819
+ 4756 14820
+ 14815 14821
+ 4254 14822
+ 14823 17
= 14824 1
+ 14812 5
+ 64 14826
+ 14822 17
+ 4254 14828
+ 4254 1
= 14829 14830
= 14828 1
+ 14811 5
+ 14794 14833
+ 14821 17
+ 14815 14835
+ 14815 1
= 14836 14837
= 14835 1
+ 14810 5
+ 4852 14840
+ 14820 17
+ 4756 14842
+ 4756 1
= 14843 14844
= 14842 1
+ 14798 5
+ 14797 14847
+ 14819 17
+ 14818 14849
+ 14818 1
= 14850 14851
= 14849 1
+ 5 1709
+ 17 14854
+ 127 25
+ 17 128
= 14856 14857
spec 9372 5 9373
spec 14858 1709 14859
+ 1709 5
+ 17 14861
+ 4226 17
+ 127 14863
= 14864 128
+ 4226 1
+ 1 4226
= 14866 14867
spec 15 1709 1901
spec 14868 5 14869
refl 14862
law 14871
subst 14865 14861 14854 14870 14872
+ 14819 1
+ 127 14866
= 14874 14875
spec 9388 1709 9389
spec 14876 5 14877
subst 14853 14862 14855 14873 14878
subst 14853 14855 14799 14860 14879
refl 14848
law 14881
subst 14852 14847 14799 14880 14882
+ 14820 1
+ 14818 14874
= 14884 14885
* 282 282
* 142 14887
* 17 14888
+ 14889 5
+ 14890 1
+ 14889 8
= 14891 14892
all 14893
spec 23 14797 1901
spec 14894 14798 14895
spec 14886 5 14896
subst 14846 14848 14800 14883 14897
refl 14841
law 14899
subst 14845 14840 14800 14898 14900
+ 14821 1
+ 4756 14884
= 14902 14903
* 17 4522
+ 14905 5
+ 14906 1
+ 14905 8
= 14907 14908
all 14909
spec 23 4852 1901
spec 14910 14810 14911
spec 14904 5 14912
subst 14839 14841 14801 14901 14913
refl 14834
law 14915
subst 14838 14833 14801 14914 14916
+ 14822 1
+ 14815 14902
= 14918 14919
* 17 884
+ 14921 5
+ 14922 1
+ 14921 8
= 14923 14924
all 14925
spec 23 14794 1901
spec 14926 14811 14927
spec 14920 5 14928
subst 14832 14834 14802 14917 14929
refl 14827
law 14931
subst 14831 14826 14802 14930 14932
+ 14823 1
+ 4254 14918
= 14934 14935
+ 14861 1
+ 1709 8
= 14937 14938
all 14939
spec 23 64 1901
spec 14940 14812 14941
spec 14936 5 14942
subst 14825 14827 14803 14933 14943
= 14807 42
= 14806 1
+ 4852 17
+ 64 14947
* 14948 3856
+ 4756 127
+ 4254 14950
* 14951 3858
= 14952 1
+ 64 14794
+ 14954 14811
+ 4254 14815
+ 14956 1
+ 4254 14837
= 14957 14958
spec 14940 14794 14941
spec 14959 14811 14960
* 64 3856
* 14947 3856
+ 14962 14963
* 4254 3858
* 14950 3858
+ 14965 14966
= 14967 1
+ 14954 14963
+ 14956 14966
= 14970 14957
= 14966 1
+ 4852 14797
+ 14973 14798
+ 4756 14818
+ 14975 1
+ 4756 14851
= 14976 14977
spec 14910 14797 14911
spec 14978 14798 14979
* 4852 3856
* 17 3856
+ 14981 14982
* 4756 3858
* 127 3858
+ 14984 14985
= 14986 1
+ 14973 14982
+ 14975 14985
= 14989 14976
= 14985 1
+ 4289 1709
* 127 51
+ 14993 4226
= 14994 14867
refl 14992
law 14996
subst 14995 4289 17 4290 14997
* 127 319
+ 14993 341
= 14999 15000
* 142 8
+ 1467 1469
= 15002 15003
all 15004
spec 74 17 1901
spec 15005 51 15006
spec 15001 127 15007
subst 14991 14992 14798 14998 15008
refl 14988
law 15010
subst 14990 14982 14798 15009 15011
+ 1 14985
= 14986 15013
= 14984 1
* 4852 51
* 4852 127
+ 15016 15017
* 4756 51
* 4756 142
+ 15019 15020
= 15021 1
+ 4852 15017
+ 4756 15020
= 15024 14844
= 15020 1
* 1709 127
* 1 15027
* 4226 142
* 5 15029
= 15030 59
spec 4921 127 4922
refl 15028
law 15033
subst 15031 15027 14796 15032 15034
* 4756 1
* 5 4919
= 15036 15037
spec 85 1709 4869
spec 15038 127 15039
subst 15026 15028 14797 15035 15040
refl 15023
law 15042
subst 15025 15017 14797 15041 15043
+ 1 15020
= 15021 15045
spec 53 4852 1901
refl 15018
law 15048
subst 15046 15016 4852 15047 15049
subst 15022 15023 14973 15044 15050
* 4756 319
+ 15019 15036
= 15052 15053
* 14905 8
* 14905 5
* 14905 1
+ 15056 15057
= 15055 15058
all 15059
spec 74 4852 1901
spec 15060 51 15061
spec 15054 127 15062
subst 15015 15018 14973 15051 15063
refl 14983
law 15065
subst 15014 14981 14973 15064 15066
subst 14987 14988 14974 15012 15067
* 14950 1
+ 15036 341
= 15069 15070
* 14906 1
+ 15057 59
= 15072 15073
all 15074
spec 80 4852 1901
spec 15075 17 15076
spec 15071 3856 15077
subst 14972 14983 14974 15068 15078
subst 14972 14974 14811 14980 15079
refl 14969
law 15081
subst 14971 14963 14811 15080 15082
+ 1 14966
= 14967 15084
= 14965 1
* 64 51
* 64 127
+ 15087 15088
* 4254 51
* 4254 142
+ 15090 15091
= 15092 1
+ 64 15088
+ 4254 15091
= 15095 14830
* 4254 1
* 5 70
= 15097 15098
spec 85 5 4869
spec 15099 127 15100
refl 15094
law 15102
subst 15096 15088 14794 15101 15103
+ 1 15091
= 15092 15105
spec 53 64 1901
refl 15089
law 15108
subst 15106 15087 64 15107 15109
subst 15093 15094 14954 15104 15110
* 4254 319
+ 15090 15097
= 15112 15113
* 1709 8
* 1709 5
+ 15116 4891
= 15115 15117
all 15118
spec 74 64 1901
spec 15119 51 15120
spec 15114 127 15121
subst 15086 15089 14954 15111 15122
refl 14964
law 15124
subst 15085 14962 14954 15123 15125
subst 14968 14969 14955 15083 15126
* 14951 1
+ 15097 15069
= 15128 15129
* 14861 1
+ 4891 59
= 15131 15132
all 15133
spec 80 64 1901
spec 15134 14947 15135
spec 15130 3856 15136
subst 14953 14964 14955 15127 15137
subst 14953 14955 14813 14961 15138
* 14948 386
* 14951 648
= 15141 15128
refl 15140
law 15143
subst 15142 386 3856 3914 15144
* 1 648
= 14806 15146
= 14805 1
+ 64 4852
+ 15149 17
+ 4254 4756
+ 15151 1
+ 4254 14844
= 15152 15153
spec 14940 4852 14941
spec 15154 17 15155
= 14805 7222
= 14804 1
* 1 14854
* 5 25
+ 4254 59
= 15160 15161
spec 73 5 14256
spec 15162 1709 15163
= 14804 59
= 1564 1
= 1564 42
refl 532
law 15168
subst 15167 436 1709 4861 15169
subst 15166 14861 14854 14870 15170
refl 535
law 15172
subst 15165 532 14854 15171 15173
subst 15158 15159 15149 15164 15174
refl 536
law 15176
subst 15157 535 15149 15175 15177
subst 15148 15150 14948 15156 15178
refl 537
law 15180
subst 15147 536 14948 15179 15181
subst 14946 15140 14949 15145 15182
subst 14946 14949 14813 15139 15183
refl 538
law 15185
subst 14945 537 14813 15184 15186
subst 14809 14814 14803 14944 15187
subst 14808 538 14803 15188 15186
+ 14797 14854
+ 4852 15190
+ 14794 15191
+ 64 15192
+ 17 15193
+ 17 4226
+ 14818 15195
+ 4756 15196
+ 14815 15197
+ 4254 15198
+ 127 15199
= 15200 1
+ 17 15192
+ 64 15202
+ 127 15198
+ 4254 15204
= 15205 14830
= 15204 1
+ 17 15191
+ 14794 15208
+ 127 15197
+ 14815 15210
= 15211 14837
= 15210 1
+ 17 15190
+ 4852 15214
+ 127 15196
+ 4756 15216
= 15217 14844
= 15216 1
+ 14797 14855
+ 127 15195
+ 14818 15221
= 15222 14851
refl 15220
law 15224
subst 15223 14855 14799 14860 15225
+ 127 14851
+ 14818 128
= 15227 15228
spec 9372 14797 9373
spec 15229 14854 15230
subst 15219 15220 14800 15226 15231
refl 15215
law 15233
subst 15218 15214 14800 15232 15234
+ 127 14844
+ 4756 128
= 15236 15237
spec 9372 4852 9373
spec 15238 15190 15239
subst 15213 15215 14801 15235 15240
refl 15209
law 15242
subst 15212 15208 14801 15241 15243
+ 127 14837
+ 14815 128
= 15245 15246
spec 9372 14794 9373
spec 15247 15191 15248
subst 15207 15209 14802 15244 15249
refl 15203
law 15251
subst 15206 15202 14802 15250 15252
+ 127 14830
+ 4254 128
= 15254 15255
spec 9372 64 9373
spec 15256 15192 15257
subst 15201 15203 14803 15253 15258
= 14792 128
= 14791 1
+ 1 1045
+ 51 15262
* 15263 14854
+ 5 2958
+ 51 15265
* 15266 15195
= 15267 1
+ 14794 14973
+ 64 15269
+ 14854 15270
+ 14815 14975
+ 4254 15272
+ 15195 15273
= 15274 1
+ 14797 1709
+ 4852 15276
+ 14794 15277
+ 64 15278
+ 5 15279
+ 14818 4226
+ 4756 15281
+ 14815 15282
+ 4254 15283
+ 17 15284
= 15285 1
+ 5 15278
+ 64 15287
+ 17 15283
+ 4254 15289
= 15290 14830
= 15289 1
+ 5 15277
+ 14794 15293
+ 17 15282
+ 14815 15295
= 15296 14837
= 15295 1
+ 5 15276
+ 4852 15299
+ 17 15281
+ 4756 15301
= 15302 14844
+ 17 14851
+ 14818 25
= 15304 15305
spec 14439 14797 14440
spec 15306 1709 15307
refl 15300
law 15309
subst 15303 15299 15190 15308 15310
+ 17 14844
+ 4756 25
= 15312 15313
spec 14439 4852 14440
spec 15314 15276 15315
subst 15298 15300 15191 15311 15316
refl 15294
law 15318
subst 15297 15293 15191 15317 15319
+ 17 14837
+ 14815 25
= 15321 15322
spec 14439 14794 14440
spec 15323 15277 15324
subst 15292 15294 15192 15320 15325
refl 15288
law 15327
subst 15291 15287 15192 15326 15328
+ 17 14830
+ 4254 25
= 15330 15331
spec 14439 64 14440
spec 15332 15278 15333
subst 15286 15288 15193 15329 15334
+ 1709 15270
+ 5 15336
+ 4226 15273
+ 17 15338
= 15339 25
= 15338 1
+ 1709 15269
+ 64 15342
+ 4226 15272
+ 4254 15344
= 15345 14830
= 15344 1
+ 1709 14973
+ 14794 15348
+ 4226 14975
+ 14815 15350
= 15351 14837
= 15350 1
+ 1709 14797
+ 4852 15354
+ 4226 14818
+ 4756 15356
= 15357 14844
spec 14868 14797 14869
refl 15355
law 15360
subst 15358 15354 15276 15359 15361
+ 4226 14844
+ 4756 14866
= 15363 15364
+ 4522 8
+ 4522 1
+ 5 15367
= 15366 15368
all 15369
spec 34 1709 1901
spec 15370 4852 15371
spec 15365 14797 15372
subst 15353 15355 15277 15362 15373
refl 15349
law 15375
subst 15352 15348 15277 15374 15376
+ 4226 14837
+ 14815 14866
= 15378 15379
spec 15370 14794 15371
spec 15380 14973 15381
subst 15347 15349 15278 15377 15382
refl 15343
law 15384
subst 15346 15342 15278 15383 15385
+ 4226 14830
+ 4254 14866
= 15387 15388
spec 15370 64 15371
spec 15389 15269 15390
subst 15341 15343 15279 15386 15391
refl 15337
law 15393
subst 15340 15336 15279 15392 15394
+ 15195 1
+ 17 14866
= 15396 15397
spec 14112 1709 14113
spec 15398 15270 15399
subst 15275 15337 15280 15395 15400
subst 15275 15280 15193 15335 15401
* 51 14854
* 15262 14854
+ 15403 15404
* 51 15195
* 15265 15195
+ 15406 15407
= 15408 1
+ 14854 15404
+ 15195 15407
= 15411 15396
= 15407 1
+ 14794 14797
+ 15149 15414
+ 14815 14818
+ 15151 15416
= 15417 1
+ 4852 15414
+ 64 15419
+ 4756 15416
+ 4254 15421
= 15422 14830
+ 4756 14837
+ 14815 14844
= 15424 15425
+ 14905 1
+ 5 15427
= 14908 15428
all 15429
spec 34 4852 1901
spec 15430 14794 15431
spec 15426 14797 15432
refl 15420
law 15434
subst 15423 15419 15269 15433 15435
spec 15154 15414 15155
subst 15418 15420 15270 15436 15437
* 1045 14854
+ 15159 15439
* 5 15195
* 2958 15195
+ 15441 15442
= 15443 1
+ 15149 15439
+ 15151 15442
= 15446 15152
= 15442 1
* 1045 5
* 1045 1709
+ 15449 15450
* 2958 17
* 2958 4226
+ 15452 15453
= 15454 1
+ 14794 15450
+ 14815 15453
= 15457 14837
= 15453 1
* 127 1709
* 1 15460
* 142 4226
* 5 15462
= 15463 59
= 15462 1
* 436 127
* 1563 142
= 15467 3558
refl 15466
law 15469
subst 15468 436 1709 4861 15470
= 1 15467
* 142 341
= 4839 15473
spec 4786 17 4787
spec 15474 127 15475
subst 15472 15466 15460 15476 15470
subst 15465 15466 15027 15471 15477
subst 15465 15027 14796 15032 15478
refl 15461
law 15480
subst 15464 15460 14796 15479 15481
spec 4868 1709 4870
subst 15459 15461 14797 15482 15483
refl 15456
law 15485
subst 15458 15450 14797 15484 15486
+ 1 15453
= 15454 15488
= 15452 1
* 1 163
* 5 161
= 15492 59
refl 15491
law 15494
subst 15493 163 3705 3719 15495
spec 4868 5 4870
subst 15490 15491 14794 15496 15497
refl 15451
law 15499
subst 15489 15449 14794 15498 15500
subst 15455 15456 15414 15487 15501
* 2958 25
+ 15452 4866
= 15503 15504
* 1699 8
* 1699 5
* 1699 1
+ 15507 15508
= 15506 15509
all 15510
spec 74 1045 1901
spec 15511 5 15512
spec 15505 1709 15513
subst 15448 15451 15414 15502 15514
refl 15445
law 15516
subst 15447 15439 15414 15515 15517
+ 1 15442
= 15443 15519
refl 15440
law 15521
subst 15520 15159 15149 15164 15522
subst 15444 15445 15415 15518 15523
* 15265 1
+ 59 4866
= 15525 15526
spec 79 1045 14282
spec 15527 14854 15528
subst 15413 15440 15415 15524 15529
subst 15413 15415 15270 15438 15530
refl 15410
law 15532
subst 15412 15404 15270 15531 15533
+ 1 15407
= 15408 15535
= 15406 1
* 51 1709
+ 248 15538
* 51 4226
+ 2961 15540
= 15541 1
+ 5 15538
+ 17 15540
= 15544 25
spec 56 1709 1901
refl 15543
law 15547
subst 15545 15538 1709 15546 15548
+ 1 15540
= 15541 15550
refl 15539
law 15552
subst 15551 248 5 3019 15553
subst 15542 15543 14854 15549 15554
* 51 25
+ 2961 55
= 15556 15557
* 51 8
+ 248 55
= 15559 15560
all 15561
spec 74 51 1901
spec 15562 5 15563
spec 15558 1709 15564
subst 15537 15539 14854 15555 15565
refl 15405
law 15567
subst 15536 15403 14854 15566 15568
subst 15409 15410 15271 15534 15569
* 15266 1
+ 55 15525
= 15571 15572
spec 3882 15262 3883
spec 15573 14854 15574
subst 15268 15405 15271 15570 15575
subst 15268 15271 15193 15402 15576
* 15263 532
* 15266 1564
= 15579 15571
refl 15578
law 15581
subst 15580 532 14854 15171 15582
* 1 1564
= 14791 15584
= 753 1
+ 15262 51
+ 15265 51
= 15588 1
+ 51 1045
+ 1 15590
+ 5 319
+ 51 8
= 15592 15593
spec 34 1 1901
spec 33 51 15595
spec 15594 1045 15596
+ 1045 51
+ 1 15598
+ 2958 51
+ 5 15600
= 15601 8
+ 2958 1
+ 1 2958
= 15603 15604
spec 15 1045 1901
spec 15605 51 15606
refl 15599
law 15608
subst 15602 15598 15590 15607 15609
+ 15265 1
+ 5 15603
= 15611 15612
spec 22 1045 14154
spec 15613 51 15614
subst 15589 15599 15591 15610 15615
subst 15589 15591 15263 15597 15616
s 15262
= 1 15588
+ 15262 0
s 15620
+ 15265 0
s 15622
= 15623 208
add0 15262
law 15625
refl 15621
law 15627
subst 15624 15620 15262 15626 15628
addS 15262 0
law 15630
subst 15589 15621 15618 15629 15631
refl 15587
law 15633
subst 15619 15587 15618 15632 15634
= 753 208
= 655 1
* 3856 1
* 3858 5
= 15639 1
+ 55 341
+ 248 1467
= 15642 1
+ 1 341
+ 5 1467
= 15645 8
refl 15644
law 15647
subst 15646 341 1045 4875 15648
+ 1 1467
= 15642 15650
refl 15641
law 15652
subst 15651 55 1 8481 15653
subst 15643 15644 15262 15649 15654
spec 3878 1 3884
subst 15640 15641 15262 15655 15656
= 655 64
refl 391
law 15659
subst 15658 386 3856 3914 15660
subst 15637 15638 15262 15657 15661
refl 531
law 15663
subst 15636 391 15262 15662 15664
subst 15586 15618 15587 15635 15665
subst 15586 15587 15263 15617 15666
refl 533
law 15668
subst 15585 531 15263 15667 15669
subst 15261 15578 15264 15583 15670
subst 15261 15264 15193 15577 15671
refl 534
law 15673
subst 15260 533 15193 15672 15674
subst 14793 15194 14803 15259 15675
subst 14793 14803 538 15189 15676
gen 15677
gen 15678
gen 15679
gen 15680
mp 543 14790 15681
intro 15682
imp 510 13583
all 15684
imp 15685 89
all 15686
imp 15687 89
imp 219 15688
all 15689
spec 15689 1 1901
spec 107 1 1901
mp 107 15691 15692
intro 15693
imp 390 13583
all 15695
imp 15696 89
all 15697
imp 15698 89
imp 466 15699
imp 15689 15700
all 15701
= 7 0
imp 15703 89
all 15704
imp 15705 89
imp 15706 521
all 15707
imp 15708 89
all 15709
imp 15710 89
imp 112 15711
ind 15689
s 6030
* 15714 1
* 268 0
s 15716
= 15715 15717
imp 15718 89
all 15719
imp 15720 89
imp 15706 15721
all 15722
spec 15709 0 1901
imp 112 201
imp 266 15725
spec 2681 0 2682
spec 15726 1 15727
mp 15706 15728 1901
mp 112 15729 6239
mp 195 2668 15730
intro 15731
dne 15732
intro 15733
gen 15734
mp 15723 15724 15735
intro 15736
intro 15737
mp 15712 15713 15738
spec 12823 5 12824
mp 117 15740 12826
mp 466 15741 1901
mp 219 1901 15742
* 12319 17
s 15744
= 13593 15745
imp 15746 89
all 15747
imp 15748 89
imp 5112 15749
all 15750
imp 15751 89
all 15752
imp 15753 89
* 471 5
= 15755 13787
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
all 15760
* 601 5
= 15762 13798
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
all 15767
imp 15768 89
imp 1531 15769
imp 13734 15770
imp 12317 15771
imp 1832 15772
imp 6020 2261
imp 332 15774
all 15775
* 772 5
s 13823
= 15777 15778
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
all 15783
imp 15784 89
imp 466 15785
imp 5099 15786
imp 15776 15787
imp 2502 15788
all 15789
imp 451 2354
imp 332 15791
all 15792
* 805 5
* 11612 1
s 15795
= 15794 15796
imp 15797 89
all 15798
imp 15799 89
imp 15800 89
all 15801
imp 15802 89
imp 466 15803
imp 462 15804
imp 15793 15805
imp 3227 15806
all 15807
all 15808
spec 487 127 1901
spec 15809 17 15810
spec 15790 17 15811
spec 15773 5 15812
mp 447 15813 1901
mp 458 15814 1901
spec 107 17 1901
mp 4998 15815 15816
mp 827 15817 1901
* 13928 17
s 15819
= 13956 15820
imp 15821 89
all 15822
imp 15823 89
imp 8194 15824
all 15825
imp 15826 89
all 15827
imp 15828 89
= 7 876
imp 15830 89
all 15831
imp 15832 89
* 12576 1
* 12607 17
s 15835
= 15834 15836
imp 15837 89
all 15838
imp 15839 89
imp 15833 15840
all 15841
imp 15842 89
all 15843
imp 15844 89
* 142 15820
+ 15846 17
* 13928 15847
s 15848
= 13956 15849
imp 15850 89
all 15851
imp 15852 89
imp 8194 15853
all 15854
* 17 13787
+ 15856 1
spec 15843 15857 1901
* 805 1
= 15859 5
imp 15860 89
all 15861
imp 15862 89
s 14032
* 13642 15864
* 127 15864
+ 15866 5
* 12319 15867
s 15868
= 1 15849
* 13928 1
s 15871
* 142 15872
+ 15873 1
* 13928 15874
s 15875
* 13930 15872
= 15876 15877
* 12607 1
s 15879
* 5 15880
+ 15881 1
* 12607 15882
s 15883
* 12607 5
s 15885
* 15886 15880
= 15884 15887
all 15888
spec 498 12319 1901
spec 15889 127 15890
spec 15878 5 15891
refl 15869
law 15893
subst 15870 15869 15865 15892 15894
imp 4129 89
* 13930 15820
= 13956 15897
imp 15898 89
all 15899
imp 15900 89
* 12607 282
s 15902
= 15859 15903
imp 15904 89
all 15905
imp 15906 89
* 15903 5
= 15859 15908
imp 15909 89
all 15910
imp 15911 89
imp 15907 15912
= 13880 17
imp 15914 89
all 15915
imp 15916 89
= 13880 69
imp 15918 89
all 15919
imp 15920 89
imp 15917 15921
all 15922
* 208 599
s 15924
spec 352 15925 1901
spec 15923 13642 15926
spec 15913 15864 15927
= 15834 15903
imp 15929 89
all 15930
imp 15931 89
imp 5556 15932
spec 15933 1 1901
spec 224 142 13540
spec 354 142 5113
mp 8194 15936 1901
mp 2649 15935 15937
mp 15896 15938 1901
mp 1572 15934 15939
mp 13960 15928 15940
mp 15901 1901 15941
intro 15942
* 12607 127
s 15944
* 15903 15945
= 15834 15946
imp 15947 89
all 15948
imp 15949 89
subst 1275 1 142 1901 3465
* 876 777
s 15952
* 15953 1
= 15954 5
imp 15955 89
all 15956
imp 15957 89
* 15864 13642
= 1 15897
* 13930 1
* 1 13930
= 15961 15962
spec 66 13642 1901
spec 15963 15864 15964
refl 15865
law 15966
subst 15960 15865 15959 15965 15967
* 11582 1
= 15969 15820
imp 15970 89
all 15971
imp 15972 89
= 15954 15945
imp 15974 89
all 15975
imp 15976 89
* 15945 5
= 15954 15978
imp 15979 89
all 15980
imp 15981 89
imp 15977 15982
* 1974 810
s 15984
* 15985 1
= 15986 17
imp 15987 89
all 15988
imp 15989 89
= 15986 69
imp 15991 89
all 15992
imp 15993 89
imp 15990 15994
all 15995
spec 352 11553 1901
spec 15996 15864 15997
spec 15983 13642 15998
* 11553 17
= 16000 15864
spec 15971 17 1901
mp 16001 16002 1901
intro 16003
mp 15973 15999 16004
subst 15958 15959 15865 15968 16005
subst 15950 142 1 15951 16006
mp 15901 1901 16007
intro 16008
mp 15896 15943 16009
intro 16010
dne 16011
subst 15863 15865 15869 15895 16012
intro 16013
gen 16014
mp 15855 15858 16015
intro 16016
mp 15845 1901 16017
intro 16018
gen 16019
mp 15758 1901 16020
intro 16021
dne 16022
mp 15829 1901 16023
intro 16024
gen 16025
mp 15761 15818 16026
intro 16027
dne 16028
mp 15754 1901 16029
intro 16030
gen 16031
mp 15687 15743 16032
intro 16033
dne 16034
intro 16035
intro 16036
gen 16037
mp 15702 15739 16038
mp 15690 15694 16039
intro 16040
intro 16041
gen 16042
gen 16043
mp 530 15683 16044
intro 16045
* 17 3671
+ 16047 5
* 127 16048
s 16049
= 16050 1
* 17 17
* 5 16052
* 1 16053
+ 3887 4254
+ 16054 16055
+ 51 16056
s 436
* 16058 3671
= 1 16059
= 16059 1
+ 51 4254
+ 51 3887
* 16062 16063
+ 51 1709
* 16065 3706
= 16066 1
+ 16054 4254
+ 16063 16068
* 5 14796
+ 16070 1709
+ 3706 16071
= 16072 1
+ 3887 16068
+ 51 16074
+ 3705 16071
+ 51 16076
= 16077 319
+ 16070 1
+ 3705 16079
+ 3705 1
+ 16070 16081
= 16080 16082
+ 1704 8
+ 5 3710
= 16084 16085
all 16086
spec 34 3887 1901
spec 16087 16054 16088
spec 16083 4254 16089
refl 16075
law 16091
subst 16078 16074 16056 16090 16092
+ 3706 1
+ 51 16081
= 16094 16095
+ 2992 1
= 16097 15593
all 16098
spec 23 51 1901
spec 16099 3887 16100
spec 16096 16068 16101
subst 16073 16075 16057 16093 16102
* 51 16063
* 4254 16063
+ 16104 16105
* 51 3706
* 1709 3706
+ 16107 16108
= 16109 1
+ 16063 16105
+ 3706 16108
= 16112 16094
= 16108 1
+ 4254 16054
+ 1709 1
+ 1 1709
= 16116 16117
spec 15 4254 1901
spec 16118 16054 16119
* 4254 3887
+ 15090 16121
* 1709 51
* 1709 3705
+ 16123 16124
= 16125 1
+ 4254 16121
+ 1709 16124
= 16128 16116
= 16124 1
* 1 16052
* 5 16131
* 5 14795
* 17 16133
= 16134 1
* 64 16052
spec 15099 16052 15100
* 59 16052
* 69 14795
* 1 14795
= 16139 16140
refl 16138
law 16142
subst 16141 59 64 4169 16143
= 1 16139
spec 4771 1 4772
spec 84 16052 16146
subst 16145 16138 16132 16147 16143
subst 16135 16138 16136 16144 16148
subst 16135 16136 16054 16137 16149
* 17 3887
* 5 16151
* 127 3705
* 17 16153
= 16154 70
= 16153 1
* 3887 17
spec 4898 17 4899
* 70 17
* 163 127
= 16160 1045
refl 16159
law 16162
subst 16161 70 3887 4376 16163
= 1 16160
spec 4770 17 4909
subst 16165 16159 16151 16166 16163
subst 16156 16159 16157 16164 16167
subst 16156 16157 16131 16158 16168
refl 16152
law 16170
subst 16155 16151 16131 16169 16171
spec 6947 3887 6948
subst 16130 16152 16132 16172 16173
subst 16130 16132 16054 16150 16174
refl 16127
law 16176
subst 16129 16121 16054 16175 16177
+ 1 16124
= 16125 16179
spec 53 4254 1901
refl 16122
law 16182
subst 16180 15090 4254 16181 16183
subst 16126 16127 16115 16178 16184
* 1709 319
+ 16123 4891
= 16186 16187
* 4226 8
+ 4758 4919
= 16189 16190
all 16191
spec 74 4254 1901
spec 16192 51 16193
spec 16188 3887 16194
subst 16114 16122 16115 16185 16195
subst 16114 16115 16068 16120 16196
refl 16111
law 16198
subst 16113 16105 16068 16197 16199
+ 1 16108
= 16109 16201
= 16107 1
* 51 51
* 51 3887
+ 16204 16205
* 51 3705
+ 16204 16207
= 16208 1
+ 51 16205
+ 51 16207
= 16211 319
spec 56 3887 1901
refl 16210
law 16214
subst 16212 16205 3887 16213 16215
+ 1 16207
= 16208 16217
spec 56 51 1901
refl 16206
law 16220
subst 16218 16204 51 16219 16221
subst 16209 16210 16063 16216 16222
* 51 319
+ 16204 55
= 16224 16225
spec 15562 51 15563
spec 16226 3887 16227
subst 16203 16206 16063 16223 16228
refl 16106
law 16230
subst 16202 16104 16063 16229 16231
subst 16110 16111 16069 16200 16232
* 16065 1
+ 55 4891
= 16234 16235
spec 3882 4254 3883
spec 16236 16063 16237
subst 16067 16106 16069 16233 16238
subst 16067 16069 16057 16103 16239
* 16062 489
* 16065 3671
= 16242 16234
= 3671 1
+ 3887 51
+ 1 3705
= 16081 16246
spec 15 3887 1901
spec 16247 51 16248
s 3887
= 1 3709
= 3709 1
+ 3887 0
s 16253
= 3730 208
add0 3887
law 16256
refl 16254
law 16258
subst 16255 16253 3887 16257 16259
addS 3887 0
law 16261
subst 16252 16254 16250 16260 16262
refl 16245
law 16264
subst 16251 16245 16250 16263 16265
= 3671 208
refl 489
law 16268
subst 16267 70 3887 4376 16269
subst 16244 16250 16245 16266 16270
subst 16244 16245 16063 16249 16271
refl 16241
law 16273
subst 16243 489 16063 16272 16274
* 1 3671
= 16059 16276
= 16058 1
+ 4254 51
spec 16118 51 16119
s 4254
+ 1709 51
= 1 16282
= 16282 1
+ 4254 0
s 16285
+ 1709 0
s 16287
= 16288 208
add0 4254
law 16290
refl 16286
law 16292
subst 16289 16285 4254 16291 16293
addS 4254 0
law 16295
subst 16284 16286 16281 16294 16296
refl 16279
law 16298
subst 16283 16279 16281 16297 16299
= 16058 208
refl 494
law 16302
subst 16301 69 4254 4257 16303
subst 16278 16281 16279 16300 16304
subst 16278 16279 16062 16280 16305
refl 495
law 16307
subst 16277 494 16062 16306 16308
subst 16061 16241 16064 16275 16309
subst 16061 16064 16057 16240 16310
subst 16060 495 16057 16311 16308
+ 16056 51
+ 3705 1709
+ 16070 16314
+ 16315 51
= 16316 1
+ 51 16055
+ 16054 16318
+ 16070 319
+ 51 16079
= 16320 16321
* 17 14817
+ 16323 8
+ 16323 1
+ 5 16325
= 16324 16326
all 16327
spec 34 16054 1901
spec 16328 51 16329
spec 16322 16055 16330
+ 16055 51
+ 16054 16332
+ 16314 51
+ 16070 16334
= 16335 16079
= 16334 1
+ 3887 16062
+ 3705 319
= 16339 16095
spec 16087 51 16088
spec 16340 4254 16341
+ 3887 16279
+ 3705 16282
= 16344 16081
refl 16343
law 16346
subst 16345 16279 16062 16280 16347
+ 16314 1
+ 3705 16116
= 16349 16350
+ 1704 5
+ 16352 1
= 16353 16084
all 16354
spec 23 3887 1901
spec 16355 4254 16356
spec 16351 51 16357
subst 16337 16343 16338 16348 16358
subst 16337 16338 16318 16342 16359
refl 16333
law 16361
subst 16336 16332 16318 16360 16362
+ 16315 1
+ 16070 16349
= 16364 16365
+ 16323 5
+ 16367 1
= 16368 16324
all 16369
spec 23 16054 1901
spec 16370 16055 16371
spec 16366 51 16372
subst 16317 16333 16319 16363 16373
subst 16317 16319 16057 16331 16374
s 16056
= 1 16316
+ 16056 0
s 16378
+ 16315 0
s 16380
= 16381 208
add0 16056
law 16383
refl 16379
law 16385
subst 16382 16378 16056 16384 16386
addS 16056 0
law 16388
subst 16317 16379 16376 16387 16389
refl 16313
law 16391
subst 16377 16313 16376 16390 16392
= 16050 208
= 16049 1
* 1 4254
+ 16396 5
+ 1 16397
* 17 16398
* 5 1709
+ 16400 17
+ 5 16401
* 127 16402
= 16403 1
* 17 16397
+ 70 16405
* 127 16401
+ 163 16407
= 16408 1
+ 3887 16405
+ 3705 16407
= 16411 16081
= 16407 1
* 17 16396
+ 16414 69
* 127 16400
+ 16416 436
= 16417 1
+ 16054 69
+ 16070 436
= 16420 16079
refl 16419
law 16422
subst 16421 69 4254 4257 16423
+ 1 436
= 16417 16425
= 16416 1
* 17 4254
* 1 16428
* 5 15460
= 16430 59
= 15460 1
* 4254 17
spec 6947 17 6948
* 69 17
= 15466 1045
refl 16435
law 16437
subst 16436 69 4254 4257 16438
= 1 15466
spec 6957 17 6958
subst 16440 16435 16428 16441 16438
subst 16432 16435 16433 16439 16442
subst 16432 16433 16053 16434 16443
refl 16429
law 16445
subst 16431 16428 16053 16444 16446
* 3887 4254
spec 4898 4254 4899
* 70 4254
* 163 1709
= 16451 4852
refl 16450
law 16453
subst 16452 70 3887 4376 16454
= 1 16451
spec 4770 4254 4909
subst 16456 16450 16414 16457 16454
subst 16427 16450 16448 16455 16458
subst 16427 16448 16429 16449 16459
subst 16427 16429 16054 16447 16460
refl 16415
law 16462
subst 16426 16414 16054 16461 16463
subst 16418 16419 16068 16424 16464
+ 16400 1
* 127 16466
+ 16416 341
= 16467 16468
spec 15005 16396 15006
spec 16469 5 16470
subst 16413 16415 16068 16465 16471
refl 16410
law 16473
subst 16412 16405 16068 16472 16474
+ 1 16407
= 16408 16476
refl 16406
law 16478
subst 16477 70 3887 4376 16479
subst 16409 16410 16074 16475 16480
spec 15005 1 15006
spec 14219 16397 16482
subst 16404 16406 16074 16481 16483
subst 16404 16074 16056 16090 16484
= 16049 341
= 16048 1
+ 16397 1
+ 16401 5
= 16489 1
+ 16396 13
+ 16400 8
+ 5 16466
= 16492 16493
* 17 4226
+ 16495 8
+ 16495 1
+ 5 16497
= 16496 16498
all 16499
spec 34 16396 1901
spec 16500 1 16501
spec 16494 5 16502
+ 16396 8
+ 16400 18
= 16505 16466
refl 16504
law 16507
subst 16506 8 13 7654 16508
+ 16401 1
+ 16400 25
= 16510 16511
+ 16495 5
+ 16513 1
= 16514 16496
all 16515
spec 23 16396 1901
spec 16516 5 16517
spec 16512 1 16518
subst 16490 16504 16491 16509 16519
subst 16490 16491 16398 16503 16520
= 16048 13
= 16047 1
* 5 16063
* 17 3706
= 16525 1
+ 5 16396
spec 2996 16396 2997
* 5 3887
+ 14204 16529
* 17 3705
+ 4289 16531
= 16532 1
+ 5 16529
+ 17 16531
= 16535 25
= 16531 1
* 64 17
spec 15099 17 15100
* 59 17
* 69 127
= 16541 1045
refl 16540
law 16543
subst 16542 59 64 4169 16544
= 1 16541
spec 84 17 16146
subst 16546 16540 16529 16547 16544
subst 16537 16540 16538 16545 16548
subst 16537 16538 16396 16539 16549
refl 16534
law 16551
subst 16536 16529 16396 16550 16552
+ 1 16531
= 16532 16554
refl 16530
law 16556
subst 16555 14204 5 9096 16557
subst 16533 16534 16527 16553 16558
spec 14235 3887 14236
subst 16526 16530 16527 16559 16560
subst 16526 16527 16397 16528 16561
= 16047 70
refl 490
law 16564
subst 16563 489 16063 16272 16565
subst 16523 16524 16397 16562 16566
refl 491
law 16568
subst 16522 490 16397 16567 16569
subst 16487 16488 16398 16521 16570
refl 492
law 16572
subst 16486 491 16398 16571 16573
subst 16395 16399 16056 16485 16574
refl 493
law 16576
subst 16394 492 16056 16575 16577
subst 16051 16376 16313 16393 16578
subst 16051 16313 16057 16375 16579
subst 16051 16057 495 16312 16580
gen 16581
gen 16582
gen 16583
mp 499 16046 16584
intro 16585
* 10933 5
* 11553 1
s 16588
= 16587 16589
imp 16590 89
all 16591
imp 16592 89
imp 16593 89
all 16594
imp 16595 89
= 58 282
imp 16597 89
all 16598
spec 12316 208 1901
spec 323 1 1901
mp 323 16600 16601
spec 5120 127 5121
+ 208 5
= 16604 17
spec 508 5 1901
+ 6 17
= 16607 1
+ 51 13
+ 183 5
= 1 16610
= 16610 1
+ 9323 5
= 16613 1
+ 51 18
= 16615 319
refl 15593
law 16617
subst 16616 8 13 7654 16618
+ 9323 1
+ 51 25
= 16620 16621
spec 16099 5 16100
spec 16622 1 16623
subst 16614 15593 16609 16619 16624
= 16610 13
refl 7
law 16627
subst 16626 6 2992 3026 16628
subst 16612 16097 16609 16625 16629
subst 16611 7 16609 16630 16628
+ 319 5
spec 16099 1 16100
spec 16098 5 16633
= 16607 42
= 6 1
spec 15 1 1901
spec 14 51 16637
= 1 2995
= 2995 1
+ 1 0
s 16641
= 3003 208
add0 1
law 16644
refl 16642
law 16646
subst 16643 16641 1 16645 16647
addS 1 0
law 16649
subst 16640 16642 208 16648 16650
refl 3715
law 16652
subst 16639 3715 208 16651 16653
subst 16636 3715 319 16638 16654
refl 16604
law 16656
subst 16635 208 319 16655 16657
subst 16608 16632 16609 16634 16658
subst 16608 16609 7 16631 16659
subst 16608 7 17 1901 16660
mp 16605 16606 16661
intro 16662
mp 510 16603 16663
mp 2640 16664 1901
mp 1531 16602 16665
* 12458 5
s 15969
= 16667 16668
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
all 16673
imp 16674 89
* 10933 1
* 10932 10932
* 10932 16677
s 16678
= 16676 16679
imp 16680 89
all 16681
= 319 10932
imp 16683 89
all 16684
imp 16685 89
spec 434 467 1901
= 319 655
imp 16688 89
all 16689
imp 16690 89
imp 332 16691
imp 5968 16692
spec 339 183 1901
spec 16693 282 16694
mp 5964 16695 13765
mp 2502 16696 1901
mp 16686 16687 16697
* 650 777
s 16699
* 16700 5
s 15954
= 16701 16702
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
* 648 12457
* 3630 16710
+ 16711 5
* 12458 16712
= 16713 16668
imp 16714 89
all 16715
imp 16716 89
* 386 10932
* 3670 16718
+ 16719 1
spec 16707 16720 1901
* 10933 16720
* 11553 16719
s 16723
= 16722 16724
spec 16715 16719 1901
= 16713 1
* 10933 16719
+ 16728 16676
* 12458 16711
+ 16730 16667
= 16731 1
+ 16728 16679
* 12457 12457
* 12457 16734
s 16735
+ 16730 16736
= 16737 1
* 600 16719
s 16739
+ 16728 16740
* 11491 16711
s 16742
+ 16730 16743
= 16744 1
+ 10933 600
* 16746 16719
s 16747
+ 12458 11491
* 16749 16711
s 16750
* 1 16711
s 16752
= 16751 16753
= 1 11582
= 11582 1
+ 386 183
* 16757 599
s 16758
+ 648 386
* 16760 606
s 16761
= 16762 1
+ 10932 600
s 16764
= 1 16749
+ 12458 1
+ 12457 1
s 16768
= 16767 16769
spec 11 10932 1901
spec 16770 600 16771
refl 16746
law 16773
subst 16766 16746 16765 16772 16774
= 16762 208
* 16760 1
+ 658 391
= 16777 16778
+ 650 5
* 16780 1
+ 13041 59
= 16781 16782
all 16783
spec 80 386 1901
spec 16784 183 16785
spec 16779 599 16786
refl 16759
law 16788
subst 16776 16758 16764 16787 16789
subst 16763 16765 16746 16775 16790
s 6822
= 11582 16792
+ 386 17
s 16794
= 1 16760
addS 386 17
law 16797
refl 16757
law 16799
subst 16796 16757 16795 16798 16800
= 650 208
+ 648 127
= 1 16803
refl 16794
law 16805
subst 16804 16794 142 1901 16806
refl 648
law 16808
subst 16802 142 16794 16807 16809
subst 14369 16795 16757 16801 16810
refl 11553
law 16812
subst 16793 648 16757 16811 16813
subst 16756 16759 16746 16791 16814
subst 16755 11553 16746 16815 16813
refl 16748
law 16817
subst 16754 16746 11553 16816 16818
+ 16728 16739
s 16820
+ 16730 16742
s 16822
= 16823 208
= 1 16750
* 16749 1
* 12458 1
* 11491 1
+ 16827 16828
= 16826 16829
+ 16700 5
* 16831 1
* 16700 1
+ 16833 59
= 16832 16834
all 16835
spec 80 10933 1901
spec 16836 600 16837
spec 16830 16719 16838
refl 16747
law 16840
subst 16825 16747 16820 16839 16841
refl 16821
law 16843
subst 16824 16820 16747 16842 16844
addS 16728 16739
law 16846
subst 16745 16821 16748 16845 16847
subst 16745 16748 16724 16819 16848
+ 16730 208
= 16737 16850
= 1 16742
= 16742 1
* 183 3670
* 599 16718
* 16854 16855
* 606 16710
* 1 16857
= 16858 16735
* 386 3630
= 1 16860
= 16860 1
* 386 6042
* 386 17
* 648 16864
= 16865 658
refl 16863
law 16867
subst 16866 6042 599 1901 16868
+ 16400 3705
+ 4254 16870
+ 5 16871
= 1 16865
= 16865 1
+ 5 4254
* 3856 16875
* 3858 14798
= 16877 1
+ 16875 16870
+ 14798 1
+ 17 16116
= 16880 16881
spec 14112 4254 14113
spec 16882 16870 16883
* 51 16875
* 127 16875
+ 16885 16886
* 51 14798
* 142 14798
+ 16888 16889
= 16890 1
+ 16875 16886
+ 14798 16889
= 16893 16880
= 16889 1
+ 3705 16400
spec 3712 16400 3713
* 127 4254
+ 163 16898
* 142 1709
+ 161 16900
= 16901 1
+ 3705 16898
+ 1704 16900
= 16904 3710
= 16900 1
* 5 436
* 17 1563
= 16908 70
refl 16907
law 16910
subst 16909 436 1709 4861 16911
* 3705 17
spec 4767 17 4773
* 163 17
* 161 127
= 16916 1045
refl 16915
law 16918
subst 16917 163 3705 3719 16919
= 1 16916
spec 4782 17 4788
subst 16921 16915 16898 16922 16919
subst 16906 16915 16913 16920 16923
subst 16906 16913 16907 16914 16924
subst 16906 16907 16400 16912 16925
refl 16903
law 16927
subst 16905 16898 16400 16926 16928
+ 1 16900
= 16901 16930
refl 16899
law 16932
subst 16931 163 3705 3719 16933
subst 16902 16903 16896 16929 16934
* 142 25
+ 161 1469
= 16936 16937
* 282 8
+ 1434 1436
= 16939 16940
all 16941
spec 74 127 1901
spec 16942 5 16943
spec 16938 4254 16944
subst 16895 16899 16896 16935 16945
subst 16895 16896 16870 16897 16946
refl 16892
law 16948
subst 16894 16886 16870 16947 16949
+ 1 16889
= 16890 16951
= 16888 1
* 51 4254
+ 248 16954
+ 2961 15538
= 16956 1
+ 5 16954
+ 17 15538
= 16959 25
spec 56 4254 1901
refl 16958
law 16962
subst 16960 16954 4254 16961 16963
+ 1 15538
= 16956 16965
refl 16955
law 16967
subst 16966 248 5 3019 16968
subst 16957 16958 16875 16964 16969
spec 15558 4254 15564
subst 16953 16955 16875 16970 16971
refl 16887
law 16973
subst 16952 16885 16875 16972 16974
subst 16891 16892 16879 16950 16975
spec 3878 16875 3884
subst 16878 16887 16879 16976 16977
subst 16878 16879 16872 16884 16978
* 3856 6042
* 3858 16864
= 16981 3876
= 16864 1
* 9323 5
* 3856 17
= 16985 1
+ 248 69
+ 2961 436
= 16988 1
+ 5 69
+ 17 436
= 16991 25
refl 16990
law 16993
subst 16992 69 4254 4257 16994
= 16988 16425
refl 16987
law 16997
subst 16996 248 5 3019 16998
subst 16989 16990 16875 16995 16999
= 15638 15641
spec 3882 17 3883
spec 17001 5 17002
subst 16986 16987 16875 17000 17003
= 16864 3887
refl 6042
law 17006
subst 17005 183 9323 9355 17007
subst 16983 16984 16875 17004 17008
refl 16980
law 17010
subst 16982 6042 16875 17009 17011
* 1 16864
= 16865 17013
subst 17014 386 3856 3914 16868
subst 16874 16980 16876 17012 17015
subst 16874 16876 16872 16979 17016
subst 16873 16863 16872 17017 16868
* 9323 3853
+ 17 1704
* 3856 17020
= 17021 1
+ 4254 16400
+ 3853 17023
+ 1709 16495
+ 17020 17025
= 17026 1
+ 3705 17023
+ 5 17028
+ 1704 17025
+ 17 17030
= 17031 25
= 17030 1
+ 4254 16896
+ 1704 16495
+ 1709 17035
= 17036 16116
refl 17034
law 17038
subst 17037 16896 16870 16897 17039
+ 1704 16116
+ 1709 3710
= 17041 17042
+ 884 8
+ 884 1
+ 5 17045
= 17044 17046
all 17047
spec 34 3705 1901
spec 17048 4254 17049
spec 17043 16400 17050
subst 17033 17034 16871 17040 17051
refl 17029
law 17053
subst 17032 17028 16871 17052 17054
+ 17020 1
+ 17 3710
= 17056 17057
spec 14112 3705 14113
spec 17058 17023 17059
subst 17027 17029 16872 17055 17060
* 51 3853
* 17 3853
+ 17062 17063
* 51 17020
* 127 17020
+ 17065 17066
= 17067 1
+ 3853 17063
+ 17020 17066
= 17070 17056
= 17066 1
+ 69 16531
* 127 1704
+ 436 17074
= 17075 1
+ 4254 16531
+ 1709 17074
= 17078 16116
= 17074 1
* 4254 127
spec 6947 127 6948
* 436 142
= 17083 3558
refl 16541
law 17085
subst 17084 69 4254 4257 17086
= 1 17083
spec 6957 127 6958
subst 17088 16541 16531 17089 17086
subst 17080 16541 17081 17087 17090
subst 17080 17081 16400 17082 17091
refl 17077
law 17093
subst 17079 16531 16400 17092 17094
+ 1 17074
= 17075 17096
refl 17073
law 17098
subst 17097 69 4254 4257 17099
subst 17076 17077 17023 17095 17100
* 127 25
+ 436 341
= 17102 17103
spec 15005 5 15006
spec 17104 3705 17105
subst 17072 17073 17023 17101 17106
refl 17069
law 17108
subst 17071 17063 17023 17107 17109
+ 1 17066
= 17067 17111
= 17065 1
+ 248 16207
* 51 1704
+ 2961 17115
= 17116 1
+ 5 16207
+ 17 17115
= 17119 25
spec 56 3705 1901
refl 17118
law 17122
subst 17120 16207 3705 17121 17123
+ 1 17115
= 17116 17125
refl 17114
law 17127
subst 17126 248 5 3019 17128
subst 17117 17118 3853 17124 17129
spec 15558 3705 15564
subst 17113 17114 3853 17130 17131
refl 17064
law 17133
subst 17112 17062 3853 17132 17134
subst 17068 17069 17024 17110 17135
spec 17001 3853 17002
subst 17022 17064 17024 17136 17137
subst 17022 17024 16872 17061 17138
* 9323 3670
* 3856 3630
= 17141 15638
refl 17140
law 17143
subst 17142 3670 3853 3918 17144
* 1 3630
= 16860 17146
refl 16854
law 17148
subst 17147 183 9323 9355 17149
subst 16862 17140 17019 17145 17150
subst 16862 17019 16872 17139 17151
subst 16862 16872 16863 17018 17152
subst 16862 16863 10932 16869 17153
subst 16861 16854 10932 17154 17149
* 12457 1
= 17156 16735
= 1 16857
= 16857 1
* 599 386
* 17160 10932
* 606 648
* 17162 12457
* 1 12457
= 17163 17164
spec 6823 386 6824
refl 17161
law 17167
subst 17165 17160 10932 17166 17168
= 1 17163
* 17162 1
* 606 658
= 17171 17172
spec 6850 386 6851
spec 17173 10932 17174
subst 17170 17161 16855 17175 17168
subst 17159 17161 16677 17169 17176
refl 16855
law 17178
subst 17158 16855 16677 17177 17179
refl 16678
law 17181
subst 17157 16677 16855 17180 17182
subst 16859 10932 16854 17155 17183
* 3630 1
* 11491 17185
* 16860 2362
= 17186 17187
* 11537 59
* 655 2405
= 17189 17190
all 17191
* 9948 59
* 1018 70
= 17193 17194
all 17195
all 17196
spec 442 183 1901
spec 17197 599 17198
spec 17192 3670 17199
spec 17188 16718 17200
subst 16853 16856 16678 17184 17201
refl 16739
law 17203
subst 16852 16739 16678 17202 17204
refl 16733
law 17206
subst 16851 16678 16739 17205 17207
subst 16738 16741 16724 16849 17208
+ 16730 1
= 16731 17210
refl 16729
law 17212
subst 17211 16676 16679 1901 17213
subst 16732 16733 16724 17209 17214
+ 16711 1
* 12458 17216
+ 16730 16827
= 17217 17218
* 16700 8
+ 16701 16833
= 17220 17221
all 17222
spec 74 10933 1901
spec 17223 16719 17224
spec 17219 1 17225
subst 16727 16729 16724 17215 17226
mp 16725 16726 17227
intro 17228
mp 16717 16721 17229
intro 17230
mp 16709 1901 17231
intro 17232
gen 17233
mp 16682 16698 17234
intro 17235
dne 17236
mp 16675 1901 17237
intro 17238
gen 17239
mp 16599 16666 17240
intro 17241
dne 17242
mp 16596 1901 17243
intro 17244
gen 17245
mp 465 1901 17246
intro 17247
dne 17248
intro 17249
intro 17250
intro 17251
intro 17252
gen 17253
gen 17254
gen 17255
gen 17256
mp 488 16586 17257
intro 17258
* 1563 69
= 17260 1
* 127 83
* 127 69
* 142 17263
= 17264 1
* 127 15098
* 161 163
= 1 17267
spec 4782 70 4788
refl 438
law 17270
subst 17268 438 17266 17269 17271
= 17264 1469
= 17263 1
* 17 163
= 1 17275
= 17275 1
= 17275 70
refl 15098
law 17279
subst 17278 70 3887 4376 17280
subst 17277 16529 16396 16550 17281
subst 17276 15098 16396 17282 17280
* 17 64
= 16898 1
* 1 69
= 16907 59
refl 17286
law 17288
subst 17287 69 4254 4257 17289
* 3887 5
spec 4898 5 4899
* 70 5
= 16915 3887
refl 17293
law 17295
subst 17294 70 3887 4376 17296
= 1 16915
spec 4770 5 4909
subst 17298 17293 17284 17299 17296
subst 17285 17293 17291 17297 17300
subst 17285 17291 17286 17292 17301
subst 17285 17286 16396 17290 17302
= 17263 341
refl 83
law 17305
subst 17304 59 64 4169 17306
subst 17274 17284 16396 17303 17307
subst 17274 16396 15098 17283 17308
refl 17262
law 17310
subst 17273 83 15098 17309 17311
subst 17265 17266 438 17272 17312
spec 15474 59 15475
subst 17261 17262 438 17313 17314
gen 17315
gen 17316
gen 17317
gen 17318
mp 443 17259 17319
intro 17320
* 17 16052
s 17322
= 6045 17323
imp 17324 89
all 17325
imp 17326 89
s 59
* 6 17328
= 17329 429
spec 17325 17328 1901
s 64
* 208 17332
* 1 1
* 1 17334
s 17335
= 17333 17336
* 6 5
s 17338
* 11173 17339
= 17340 1
+ 17334 17335
+ 17334 17342
+ 17334 17343
+ 1 17344
+ 1 17345
+ 1 17346
+ 51 17347
+ 51 17348
* 208 208
* 208 17350
s 17351
* 6 6
* 6 17353
s 17354
= 1 17355
= 17355 1
+ 17348 51
+ 427 428
+ 427 17359
+ 427 17360
+ 5 17361
+ 5 17362
+ 5 17363
+ 51 17364
+ 17365 51
= 17366 1
+ 17347 51
+ 51 17368
+ 17364 51
+ 51 17370
= 17371 319
= 17370 1
+ 51 17346
+ 1 17374
spec 15594 17346 15596
+ 17346 51
+ 1 17377
+ 17363 51
+ 5 17379
= 17380 8
= 17379 1
+ 51 17345
+ 1 17383
spec 15594 17345 15596
+ 17345 51
+ 1 17386
+ 17362 51
+ 5 17388
= 17389 8
= 17388 1
+ 51 17344
+ 1 17392
spec 15594 17344 15596
+ 17344 51
+ 1 17395
+ 17361 51
+ 5 17397
= 17398 8
= 17397 1
+ 51 17343
+ 17334 17401
+ 427 319
+ 427 1
+ 51 17404
= 17403 17405
+ 16052 8
+ 16052 1
+ 5 17408
= 17407 17409
all 17410
spec 34 17334 1901
spec 17411 51 17412
spec 17406 17343 17413
+ 17343 51
+ 17334 17415
+ 17360 51
+ 427 17417
= 17418 17404
= 17417 1
+ 51 17342
+ 17334 17421
spec 17406 17342 17413
+ 17342 51
+ 17334 17424
+ 17359 51
+ 427 17426
= 17427 17404
= 17426 1
+ 51 17335
+ 17334 17430
spec 17406 17335 17413
+ 17335 51
+ 17334 17433
+ 428 51
+ 427 17435
= 17436 17404
+ 428 1
+ 1 428
= 17438 17439
spec 15 17335 1901
spec 17440 51 17441
refl 17434
law 17443
subst 17437 17433 17430 17442 17444
+ 17359 1
+ 427 17438
= 17446 17447
+ 16052 5
+ 17449 1
= 17450 17407
all 17451
spec 23 17334 1901
spec 17452 17335 17453
spec 17448 51 17454
subst 17429 17434 17431 17445 17455
subst 17429 17431 17421 17432 17456
refl 17425
law 17458
subst 17428 17424 17421 17457 17459
+ 17360 1
+ 427 17446
= 17461 17462
spec 17452 17342 17453
spec 17463 51 17464
subst 17420 17425 17422 17460 17465
subst 17420 17422 17401 17423 17466
refl 17416
law 17468
subst 17419 17415 17401 17467 17469
+ 17361 1
+ 427 17461
= 17471 17472
spec 17452 17343 17453
spec 17473 51 17474
subst 17400 17416 17402 17470 17475
subst 17400 17402 17392 17414 17476
refl 17396
law 17478
subst 17399 17395 17392 17477 17479
+ 17362 1
+ 5 17471
= 17481 17482
spec 22 17344 14154
spec 17483 51 17484
subst 17391 17396 17393 17480 17485
subst 17391 17393 17383 17394 17486
refl 17387
law 17488
subst 17390 17386 17383 17487 17489
+ 17363 1
+ 5 17481
= 17491 17492
spec 22 17345 14154
spec 17493 51 17494
subst 17382 17387 17384 17490 17495
subst 17382 17384 17374 17385 17496
refl 17378
law 17498
subst 17381 17377 17374 17497 17499
+ 17364 1
+ 5 17491
= 17501 17502
spec 22 17346 14154
spec 17503 51 17504
subst 17373 17378 17375 17500 17505
subst 17373 17375 17348 17376 17506
refl 17369
law 17508
subst 17372 17368 17348 17507 17509
+ 17365 1
+ 51 17501
= 17511 17512
spec 16099 17347 16100
spec 17513 51 17514
subst 17367 17369 17349 17510 17515
s 17348
= 1 17366
+ 17348 0
s 17519
+ 17365 0
s 17521
= 17522 208
add0 17348
law 17524
refl 17520
law 17526
subst 17523 17519 17348 17525 17527
addS 17348 0
law 17529
subst 17367 17520 17517 17528 17530
refl 17358
law 17532
subst 17518 17358 17517 17531 17533
= 17355 208
= 17354 1
+ 1 17334
+ 1 17537
+ 51 17538
* 319 17539
+ 5 427
+ 5 17541
+ 51 17542
* 2992 17543
= 17544 1
+ 1 17343
+ 17539 17546
+ 5 17360
+ 17543 17548
= 17549 1
+ 17538 17546
+ 51 17551
+ 17542 17548
+ 51 17553
= 17554 319
= 17553 1
+ 17537 17546
+ 1 17557
+ 17541 17548
+ 5 17559
= 17560 8
= 17559 1
+ 17334 17546
+ 1 17563
+ 427 17548
+ 5 17565
= 17566 8
+ 427 8
+ 5 17404
= 17568 17569
spec 17411 1 17412
spec 17570 17343 17571
refl 17564
law 17573
subst 17567 17563 17345 17572 17574
+ 17541 1
= 17576 17569
spec 22 17334 14154
spec 17577 17546 17578
subst 17562 17564 17346 17575 17579
refl 17558
law 17581
subst 17561 17557 17346 17580 17582
+ 17542 1
+ 5 17576
= 17584 17585
spec 22 17537 14154
spec 17586 17546 17587
subst 17556 17558 17347 17583 17588
refl 17552
law 17590
subst 17555 17551 17347 17589 17591
+ 17543 1
+ 51 17584
= 17593 17594
spec 16099 17538 16100
spec 17595 17546 17596
subst 17550 17552 17348 17592 17597
* 51 17539
* 1 17539
+ 17599 17600
* 51 17543
* 5 17543
+ 17602 17603
= 17604 1
+ 17539 17600
+ 17543 17603
= 17607 17593
= 17603 1
* 1 17538
+ 52 17610
* 5 17542
+ 14204 17612
= 17613 1
+ 1 17610
+ 5 17612
= 17616 8
= 17612 1
* 1 17537
+ 17334 17619
* 5 17541
+ 427 17621
= 17622 17404
* 5 8
+ 427 59
= 17624 17625
spec 73 1 14256
spec 17626 17334 17627
refl 17620
law 17629
subst 17623 17619 17342 17628 17630
spec 17626 17537 17627
subst 17618 17620 17343 17631 17632
refl 17615
law 17634
subst 17617 17610 17343 17633 17635
+ 1 17612
= 17613 17637
refl 17611
law 17639
subst 17638 52 1 14264 17640
subst 17614 17615 17546 17636 17641
spec 14271 17538 14272
subst 17609 17611 17546 17642 17643
refl 17606
law 17645
subst 17608 17600 17546 17644 17646
+ 1 17603
= 17604 17648
= 17602 1
* 51 17538
+ 16204 17651
* 51 17542
+ 16204 17653
= 17654 1
+ 51 17651
+ 51 17653
= 17657 319
= 17653 1
* 51 17537
+ 55 17660
* 51 17541
+ 248 17662
= 17663 1
+ 1 17660
+ 5 17662
= 17666 8
= 17662 1
* 51 17334
+ 55 17669
* 51 427
+ 248 17671
= 17672 1
+ 1 17669
+ 5 17671
= 17675 8
spec 56 17334 1901
refl 17674
law 17678
subst 17676 17669 17334 17677 17679
+ 1 17671
= 17672 17681
refl 17670
law 17683
subst 17682 55 1 8481 17684
subst 17673 17674 17537 17680 17685
spec 15562 1 15563
spec 15561 17334 17687
subst 17668 17670 17537 17686 17688
refl 17665
law 17690
subst 17667 17660 17537 17689 17691
+ 1 17662
= 17663 17693
refl 17661
law 17695
subst 17694 55 1 8481 17696
subst 17664 17665 17538 17692 17697
spec 15561 17537 17687
subst 17659 17661 17538 17698 17699
refl 17656
law 17701
subst 17658 17651 17538 17700 17702
+ 1 17653
= 17654 17704
refl 17652
law 17706
subst 17705 16204 51 16219 17707
subst 17655 17656 17539 17703 17708
spec 16226 17538 16227
subst 17650 17652 17539 17709 17710
refl 17601
law 17712
subst 17649 17599 17539 17711 17713
subst 17605 17606 17547 17647 17714
spec 3882 1 3883
spec 3881 17539 17716
subst 17545 17601 17547 17715 17717
subst 17545 17547 17348 17598 17718
* 319 17350
* 2992 17353
= 17721 3879
= 17353 1
* 319 319
* 2992 2992
= 17725 1
+ 319 17537
spec 16098 17537 16633
* 1 319
+ 16224 17729
* 51 2992
* 5 2992
+ 17731 17732
= 17733 1
+ 319 17729
+ 2992 17732
= 17736 16097
= 17732 1
+ 52 17334
+ 14204 427
+ 1 427
= 17740 17741
refl 17739
law 17743
subst 17742 52 1 14264 17744
spec 14271 1 14272
subst 17738 17739 17537 17745 17746
refl 17735
law 17748
subst 17737 17729 17537 17747 17749
+ 1 17732
= 17733 17751
= 17731 1
+ 16204 248
= 17754 1
+ 51 55
+ 51 248
= 17757 319
refl 17756
law 17759
subst 17758 55 1 8481 17760
+ 1 248
= 17754 17762
refl 16225
law 17764
subst 17763 16204 51 16219 17765
subst 17755 17756 319 17761 17766
spec 16226 1 16227
subst 17753 16225 319 17767 17768
refl 17730
law 17770
subst 17752 16224 319 17769 17771
subst 17734 17735 17727 17750 17772
spec 3881 319 17716
subst 17726 17730 17727 17773 17774
subst 17726 17727 17539 17728 17775
* 319 208
* 2992 6
= 17778 3879
refl 17777
law 17780
subst 17779 208 319 16655 17781
* 1 6
= 17353 17783
refl 17350
law 17785
subst 17784 208 319 16655 17786
subst 17723 17777 17724 17782 17787
subst 17723 17724 17539 17776 17788
refl 17720
law 17790
subst 17722 17350 17539 17789 17791
* 1 17353
= 17354 17793
refl 17351
law 17795
subst 17794 208 319 16655 17796
subst 17536 17720 17540 17792 17797
subst 17536 17540 17348 17719 17798
refl 17352
law 17800
subst 17535 17351 17348 17799 17801
subst 17357 17517 17358 17534 17802
subst 17357 17358 17349 17516 17803
subst 17356 17352 17349 17804 17801
+ 51 319
+ 51 17537
* 17806 17807
+ 51 2992
+ 51 17541
* 17809 17810
= 17811 1
+ 1 17546
+ 51 17813
+ 17807 17814
+ 5 17548
+ 51 17816
+ 17810 17817
= 17818 1
+ 17537 17814
+ 51 17820
+ 17541 17817
+ 51 17822
= 17823 319
= 17822 1
+ 17334 17814
+ 1 17826
+ 427 17817
+ 5 17828
= 17829 8
= 17828 1
+ 17334 17813
+ 51 17832
+ 427 17816
+ 51 17834
= 17835 319
= 17834 1
spec 17570 17546 17571
subst 17837 17564 17346 17575 17838
refl 17833
law 17840
subst 17836 17832 17346 17839 17841
spec 17406 17813 17413
subst 17831 17833 17374 17842 17843
refl 17827
law 17845
subst 17830 17826 17374 17844 17846
spec 17577 17814 17578
subst 17825 17827 17375 17847 17848
subst 17825 17375 17348 17376 17849
refl 17821
law 17851
subst 17824 17820 17348 17850 17852
+ 17810 1
+ 51 17576
= 17854 17855
spec 16099 17537 16100
spec 17856 17814 17857
subst 17819 17821 17349 17853 17858
* 51 17807
* 319 17807
+ 17860 17861
* 51 17810
* 2992 17810
+ 17863 17864
= 17865 1
+ 17807 17861
+ 17810 17864
= 17868 17854
= 17864 1
+ 1 17342
+ 17807 17871
+ 5 17359
+ 17810 17873
= 17874 1
+ 17537 17871
+ 51 17876
+ 17541 17873
+ 51 17878
= 17879 319
= 17878 1
+ 17334 17871
+ 1 17882
+ 427 17873
+ 5 17884
= 17885 8
spec 17570 17342 17571
refl 17883
law 17888
subst 17886 17882 17546 17887 17889
spec 17577 17871 17578
subst 17881 17883 17813 17890 17891
refl 17877
law 17893
subst 17880 17876 17813 17892 17894
spec 17856 17871 17857
subst 17875 17877 17814 17895 17896
* 1 17807
+ 17860 17898
* 5 17810
+ 17863 17900
= 17901 1
+ 17807 17898
+ 17810 17900
= 17904 17854
= 17900 1
+ 52 17619
+ 14204 17621
= 17908 1
+ 1 17619
+ 5 17621
= 17911 8
refl 17910
law 17913
subst 17912 17619 17342 17628 17914
+ 1 17621
= 17908 17916
refl 17907
law 17918
subst 17917 52 1 14264 17919
subst 17909 17910 17871 17915 17920
spec 14271 17537 14272
subst 17906 17907 17871 17921 17922
refl 17903
law 17924
subst 17905 17898 17871 17923 17925
+ 1 17900
= 17901 17927
= 17863 1
+ 16204 17660
+ 16204 17662
= 17931 1
+ 51 17660
+ 51 17662
= 17934 319
refl 17933
law 17936
subst 17935 17660 17537 17689 17937
= 17931 17693
refl 17930
law 17940
subst 17939 16204 51 16219 17941
subst 17932 17933 17807 17938 17942
spec 16226 17537 16227
subst 17929 17930 17807 17943 17944
refl 17899
law 17946
subst 17928 17860 17807 17945 17947
subst 17902 17903 17872 17926 17948
spec 3881 17807 17716
subst 17870 17899 17872 17949 17950
subst 17870 17872 17814 17897 17951
refl 17867
law 17953
subst 17869 17861 17814 17952 17954
+ 1 17864
= 17865 17956
refl 17862
law 17958
subst 17957 17860 17807 17945 17959
subst 17866 17867 17815 17955 17960
* 17809 1
+ 55 3879
= 17962 17963
spec 3882 319 3883
spec 17964 17807 17965
subst 17812 17862 17815 17961 17966
subst 17812 17815 17349 17859 17967
* 208 1
s 17969
* 17806 17970
* 17809 17339
= 17972 17962
= 17339 1
+ 17537 51
+ 17541 51
= 17976 1
+ 51 17334
+ 1 17978
spec 15594 17334 15596
+ 17334 51
+ 1 17981
+ 427 51
+ 5 17983
= 17984 8
= 17404 17741
spec 15 17334 1901
spec 17986 51 17987
refl 17982
law 17989
subst 17985 17981 17978 17988 17990
spec 17577 51 17578
subst 17977 17982 17979 17991 17992
subst 17977 17979 17807 17980 17993
s 17537
= 1 17976
+ 17537 0
s 17997
+ 17541 0
s 17999
= 18000 208
add0 17537
law 18002
refl 17998
law 18004
subst 18001 17997 17537 18003 18005
addS 17537 0
law 18007
subst 17977 17998 17995 18006 18008
refl 17975
law 18010
subst 17996 17975 17995 18009 18011
= 17339 208
= 17338 1
* 319 1
* 2992 5
= 18016 1
+ 55 17334
+ 248 427
= 18019 17741
refl 18018
law 18021
subst 18020 55 1 8481 18022
spec 3881 1 17716
subst 18017 18018 17537 18023 18024
= 17338 64
refl 17969
law 18027
subst 18026 208 319 16655 18028
subst 18014 18015 17537 18025 18029
refl 17970
law 18031
subst 18013 17969 17537 18030 18032
subst 17974 17995 17975 18012 18033
subst 17974 17975 17807 17994 18034
refl 17971
law 18036
subst 17973 17970 17807 18035 18037
* 1 17339
= 17340 18039
s 208
= 11173 1
+ 319 51
+ 2992 51
= 18044 1
+ 51 3715
+ 51 2995
= 18047 319
refl 18046
law 18049
subst 18048 3715 319 16638 18050
spec 16098 51 16633
subst 18045 18046 17806 18051 18052
s 319
= 1 18044
+ 319 0
s 18056
+ 2992 0
s 18058
= 18059 208
add0 319
law 18061
refl 18057
law 18063
subst 18060 18056 319 18062 18064
addS 319 0
law 18066
subst 18045 18057 18054 18065 18067
refl 18043
law 18069
subst 18055 18043 18054 18068 18070
= 11173 208
refl 18041
law 18073
subst 18072 208 319 16655 18074
subst 18042 18054 18043 18071 18075
subst 18042 18043 17806 18053 18076
* 18041 17970
refl 18078
law 18079
subst 18040 18041 17806 18077 18080
subst 17341 17971 17808 18038 18081
subst 17341 17808 17349 17968 18082
subst 17341 17349 17352 17805 18083
subst 17337 208 5 8163 18084
mp 17330 17331 18085
intro 18086
mp 17327 1901 18087
intro 18088
gen 18089
mp 211 8156 18090
intro 18091
dne 18092
intro 18093
gen 18094
mp 435 17321 18095
intro 18096
spec 213 1 1901
mp 207 18098 6306
intro 18099
gen 18100
mp 426 18097 18101
intro 18102
imp 413 89
all 18104
= 12844 17
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
imp 703 18110
imp 18111 89
imp 18112 89
all 18113
imp 18114 89
* 208 5
spec 403 18116 1901
spec 18115 17 18117
imp 711 89
all 18119
imp 18120 89
spec 18119 1 1901
imp 12851 711
* 468 1
+ 18124 5
= 18125 599
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 10667 18130
imp 18131 89
imp 18132 10676
all 18133
= 406 606
imp 18135 89
all 18136
imp 18137 89
imp 18138 89
imp 272 18139
imp 18140 89
= 606 274
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
imp 272 18146
imp 18147 89
imp 18141 18148
all 18149
all 18150
spec 417 127 1901
spec 18151 17 18152
spec 18134 5 18153
spec 18123 1 18154
mp 413 18155 1901
mp 281 18122 18156
intro 18157
mp 18121 1901 18158
intro 18159
gen 18160
mp 18105 18118 18161
intro 18162
dne 18163
gen 18164
gen 18165
gen 18166
mp 424 18103 18167
intro 18168
mp 412 1901 12990
intro 18170
dne 18171
mp 272 1901 18172
mp 410 1901 1901
intro 18174
intro 18175
mp 412 1901 18176
intro 18177
dne 18178
spec 551 1 1901
= 1 13003
subst 18181 406 142 1901 13011
subst 6021 406 274 13012 18182
mp 275 18180 18183
intro 18184
mp 553 1901 18185
intro 18186
gen 18187
mp 409 18179 18188
intro 18189
dne 18190
mp 278 18173 18191
intro 18192
intro 18193
gen 18194
gen 18195
gen 18196
gen 18197
mp 418 18169 18198
intro 18199
= 392 183
imp 18201 89
all 18202
imp 18203 89
imp 18204 89
imp 390 18205
imp 18206 89
imp 18207 89
all 18208
imp 18209 89
imp 402 18210
all 18211
= 8168 0
imp 18213 89
all 18214
imp 18215 89
imp 18216 89
imp 8167 18217
imp 18218 89
imp 18219 89
all 18220
imp 18221 89
ind 402
+ 58 0
= 18224 0
imp 18225 89
all 18226
imp 18227 89
imp 18228 89
imp 323 18229
imp 18230 89
spec 18220 0 1901
mp 323 1901 16601
* 208 0
+ 18234 0
= 18235 0
spec 18226 0 1901
* 6 0
+ 18238 0
= 18239 1
mul0 208
law 18241
add0 18234
law 18243
subst 18240 18234 0 18242 18244
mp 18236 18237 18245
intro 18246
mp 18228 18233 18247
intro 18248
mp 18231 18232 18249
intro 18250
mp 18222 18223 18251
+ 658 5
= 18253 386
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
imp 5112 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
mp 396 1901 1901
intro 18264
intro 18265
mp 398 1901 18266
intro 18267
dne 18268
+ 13041 5
= 18270 648
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
imp 8194 18275
imp 18276 89
imp 18277 89
all 18278
imp 18279 89
= 6 386
imp 18281 89
= 10876 648
imp 18283 89
all 18284
imp 18285 89
+ 658 183
= 18287 386
imp 18288 89
all 18289
imp 18290 89
imp 18291 89
imp 18286 18292
imp 18293 89
spec 18278 6 1901
imp 2988 89
= 10881 5
imp 18297 89
all 18298
imp 18299 89
imp 18296 18300
imp 2678 18301
spec 225 6 1901
spec 18302 386 18303
mp 12197 18304 1901
mp 18282 18305 1901
mp 18286 1901 18306
+ 391 6
= 18308 183
spec 18289 1 1901
+ 655 183
= 18311 1
s 392
s 13033
= 18314 208
refl 18313
law 18316
subst 18315 392 17 1901 18317
addS 391 5
law 18319
subst 18312 18313 183 18318 18320
mp 18309 18310 18321
intro 18322
mp 18291 18307 18323
intro 18324
mp 18294 18295 18325
intro 18326
mp 18280 1901 18327
intro 18328
+ 658 0
= 18330 386
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
imp 5968 18335
imp 18336 89
spec 18278 0 1901
spec 323 127 1901
mp 5968 1901 18339
* 386 208
+ 18341 0
= 18342 183
spec 18332 208 1901
+ 13449 0
= 18345 1
+ 391 386
= 13295 1
+ 64 1
+ 64 183
= 18349 18350
= 1 648
= 1 183
refl 6
law 18354
subst 18353 6 386 1901 18355
refl 386
law 18357
subst 18352 386 6 18356 18358
+ 58 6
refl 18360
law 18361
subst 18351 6 386 18359 18362
subst 18348 18308 183 18321 18363
mulS 386 1
law 18365
add0 18341
law 18367
subst 18346 18341 18347 18366 18368
subst 18346 18347 183 18364 18369
mp 18343 18344 18370
intro 18371
mp 18334 18340 18372
intro 18373
mp 18337 18338 18374
intro 18375
mp 18280 1901 18376
intro 18377
mp 18282 18329 18378
intro 18379
dne 18380
mp 18280 1901 18381
intro 18382
gen 18383
mp 395 18269 18384
intro 18385
dne 18386
intro 18387
mp 398 1901 13187
intro 18389
dne 18390
mp 390 18388 18391
mp 18263 1901 18392
intro 18393
gen 18394
mp 401 1901 18395
intro 18396
dne 18397
intro 18398
gen 18399
mp 18212 18252 18400
gen 18401
mp 404 18200 18402
intro 18403
= 8 386
imp 18405 89
all 18406
imp 18407 89
imp 18408 371
imp 332 18409
all 18410
imp 18411 375
imp 18412 89
imp 18413 89
imp 332 18414
imp 18415 89
imp 18416 89
all 18417
imp 18418 89
imp 383 18419
all 18420
imp 1316 371
imp 332 18422
all 18423
imp 18424 215
imp 18425 89
imp 18426 89
imp 332 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
ind 383
= 59 183
imp 18434 89
all 18435
imp 18436 89
imp 1316 18437
imp 332 18438
all 18439
imp 117 89
imp 18440 18441
imp 18442 89
imp 18443 89
imp 323 18444
imp 18445 89
spec 18430 208 1901
= 319 0
imp 18448 89
all 18449
imp 18450 89
spec 196 0 1901
spec 3116 1 3117
spec 3115 0 18453
mp 332 18454 1901
mp 1316 18455 1901
mp 18451 18452 18456
intro 18457
dne 18458
intro 18459
intro 18460
gen 18461
mp 18440 1901 18462
mp 117 18463 12826
intro 18464
mp 18443 18233 18465
intro 18466
mp 18446 18447 18467
intro 18468
mp 18432 18433 18469
= 8 648
imp 18471 89
all 18472
imp 18473 89
imp 18474 371
imp 332 18475
all 18476
imp 722 89
imp 18477 18478
imp 18479 89
imp 18480 89
imp 332 18481
imp 18482 89
imp 18483 89
all 18484
imp 18485 89
* 5 183
= 319 18487
imp 18488 89
all 18489
imp 18490 89
* 17 386
= 59 18492
imp 18493 89
all 18494
imp 18495 89
imp 18408 18496
imp 332 18497
all 18498
= 128 18487
imp 18500 89
all 18501
imp 18502 89
imp 18503 89
imp 18499 18504
imp 18505 89
imp 18506 89
imp 18491 18507
imp 18508 89
spec 18484 17783 1901
spec 338 6 3601
mp 332 18511 1901
spec 323 5 1901
mp 6326 18512 18513
mp 18491 1901 18514
imp 18353 89
spec 4274 183 4276
imp 451 503
imp 332 18518
spec 18519 1 1901
mp 332 18520 1901
spec 354 17 5113
spec 224 183 13540
mp 18408 18523 1901
mp 18516 18524 1901
mp 390 18522 18525
mp 367 18521 18526
mp 371 18517 18527
mp 18496 1901 18528
intro 18529
= 64 18487
spec 18494 5 1901
= 3887 18492
subst 1275 1 183 1901 3465
* 1 386
= 391 18535
spec 66 183 1901
spec 18536 5 18537
subst 18533 183 1 18534 18538
mp 18531 18532 18539
intro 18540
mp 18496 1901 18541
intro 18542
mp 18516 18530 18543
intro 18544
dne 18545
intro 18546
intro 18547
gen 18548
mp 18499 1901 18549
= 8 18487
imp 18551 89
all 18552
imp 18553 89
spec 8396 1 8397
spec 13685 17783 18555
mp 136 18556 1901
spec 362 1 1901
spec 361 6 18558
mp 6326 18559 18513
mp 18554 18557 18560
mp 18503 18550 18561
intro 18562
mp 18506 18515 18563
intro 18564
mp 18509 18510 18565
intro 18566
intro 18567
mp 136 1901 1901
intro 18569
intro 18570
mp 376 1901 18571
intro 18572
dne 18573
mp 136 18568 18574
intro 18575
mp 374 1901 1901
intro 18577
intro 18578
mp 376 1901 18579
intro 18580
dne 18581
mp 374 18576 18582
intro 18583
mp 377 1901 1901
intro 18585
intro 18586
mp 379 1901 18587
intro 18588
dne 18589
mp 377 18584 18590
intro 18591
mp 379 1901 12163
intro 18593
dne 18594
mp 332 18592 18595
intro 18596
mp 380 18597 1901
mp 18486 1901 18598
intro 18599
gen 18600
mp 382 1901 18601
intro 18602
dne 18603
intro 18604
gen 18605
mp 18421 18470 18606
gen 18607
mp 385 18404 18608
intro 18609
+ 4289 1
= 18611 69
imp 18612 89
all 18613
imp 18614 89
= 25 4289
imp 18616 89
all 18617
imp 18618 89
= 128 14993
imp 18620 89
all 18621
imp 18622 89
+ 14993 1
= 18624 5
imp 18625 89
all 18626
imp 18627 89
imp 18628 136
imp 18623 18629
spec 13686 14204 13687
spec 18630 59 18631
= 5 14204
spec 2810 14204 2811
= 1 4289
refl 14204
law 18636
subst 18635 14204 5 9096 18637
mp 18633 18634 18638
mp 18619 18632 18639
= 18624 163
imp 18641 89
all 18642
imp 18643 89
imp 332 18644
imp 4998 18645
= 162 1467
imp 18647 89
all 18648
imp 18649 89
imp 123 18650
imp 13734 18651
all 18652
= 3031 163
imp 18654 89
all 18655
imp 18656 89
imp 123 18657
imp 6012 18658
all 18659
all 18660
spec 172 5 1901
spec 18661 5 18662
spec 18653 51 18663
spec 18646 1 18664
mp 3072 18665 3128
mp 332 18666 1901
mp 18615 18640 18667
intro 18668
gen 18669
gen 18670
mp 363 18610 18671
intro 18672
+ 2999 1
= 18674 2995
imp 18675 89
all 18676
imp 18677 89
= 7689 18
imp 18679 89
all 18680
imp 18681 89
imp 18682 13683
all 18683
spec 181 5 1901
spec 18684 1 18685
spec 179 51 18686
= 184 2995
imp 18688 89
all 18689
imp 18690 89
= 18674 183
imp 18692 89
all 18693
imp 18694 89
+ 3890 1
= 18696 386
imp 18697 89
all 18698
imp 18699 89
= 18696 5
imp 18701 89
all 18702
imp 18703 89
imp 2678 18704
imp 18700 18705
+ 3895 1
= 18707 17
imp 18708 89
all 18709
imp 18710 89
= 18707 5
imp 18712 89
all 18713
imp 18714 89
imp 123 18715
imp 18711 18716
all 18717
spec 140 2995 1901
spec 18718 6 18719
spec 18706 3715 18720
= 2995 6
imp 3001 18704
spec 125 2995 1901
spec 18723 6 18724
subst 18353 6 2992 3026 18355
subst 3001 2992 6 18726 2998
mp 18722 18725 18727
mp 18695 18721 18728
= 7 2995
imp 18730 89
all 18731
imp 18732 89
imp 201 2678
imp 6029 18734
spec 2839 208 2840
spec 18735 3715 18736
mp 188 18737 1901
= 208 3715
imp 16636 201
spec 125 208 1901
spec 18740 3715 18741
subst 16639 3715 319 16638 16653
subst 16636 319 3715 18743 16655
mp 18739 18742 18744
mp 18733 18738 18745
mp 18691 18729 18746
mp 18678 18687 18747
intro 18748
gen 18749
gen 18750
mp 356 18673 18751
intro 18752
= 1469 436
imp 18754 89
all 18755
imp 18756 89
* 127 64
= 18758 69
spec 18755 64 1901
* 142 4254
= 18761 1
* 341 5
* 1467 17
= 18764 3887
refl 18763
law 18766
subst 18765 341 17 1901 18767
= 1 18764
spec 4881 5 4882
subst 18769 18763 18758 18770 18767
subst 18762 18763 69 18768 18771
mp 18759 18760 18772
intro 18773
mp 18757 1901 18774
intro 18775
gen 18776
mp 344 1901 18777
intro 18778
dne 18779
intro 18780
gen 18781
gen 18782
gen 18783
mp 353 18753 18784
intro 18785
+ 16204 1
= 18787 69
imp 18788 89
all 18789
imp 18790 89
= 319 16204
imp 18792 89
all 18793
imp 18794 89
= 18787 5
imp 18796 89
all 18797
imp 18798 89
imp 18799 332
imp 18795 18800
spec 3116 16204 3117
spec 18801 59 18802
= 51 16204
imp 8280 332
spec 125 51 1901
spec 18805 16204 18806
= 1 16204
refl 16204
law 18809
subst 18808 16204 51 16219 18810
mp 18804 18807 18811
mp 18795 18803 18812
= 18787 163
imp 18814 89
all 18815
imp 18816 89
imp 332 18817
imp 580 18818
= 13745 1467
imp 18820 89
all 18821
imp 18822 89
imp 123 18823
imp 447 18824
all 18825
spec 13760 5 13761
spec 18826 51 18827
spec 18819 1 18828
mp 328 18829 1901
mp 332 18830 1901
mp 18791 18813 18831
intro 18832
intro 18833
gen 18834
gen 18835
mp 340 18786 18836
intro 18837
gen 6332
mp 324 18838 18839
intro 18840
= 51 255
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
imp 253 18846
imp 18847 89
= 51 274
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
imp 272 18853
imp 18854 89
s 2958
+ 18856 1
= 18857 288
imp 18858 89
all 18859
imp 18860 89
+ 293 2958
= 51 18862
imp 18863 89
all 18864
imp 18865 89
imp 18866 89
imp 18861 18867
imp 18868 89
imp 18855 18869
imp 266 18870
all 18871
all 18872
imp 18848 89
imp 18873 18874
imp 18875 89
imp 18876 89
imp 18848 18877
imp 18878 89
imp 18879 89
all 18880
imp 18881 89
spec 315 51 1901
s 16204
= 247 18884
imp 18885 89
all 18886
imp 18887 89
* 1 18884
+ 18889 51
= 51 18890
imp 18891 89
all 18892
imp 18893 89
imp 18894 89
imp 18888 18895
imp 18896 89
* 183 51
s 18898
= 7 18899
imp 18900 89
all 18901
imp 18902 89
* 1 18899
+ 18904 5
= 51 18905
imp 18906 89
all 18907
imp 18908 89
imp 18909 89
imp 18903 18910
imp 18911 89
+ 3725 1
* 286 51
s 18914
= 18913 18915
imp 18916 89
all 18917
imp 18918 89
* 1 18915
+ 18920 3705
= 51 18921
imp 18922 89
all 18923
imp 18924 89
imp 18925 89
imp 18919 18926
imp 18927 89
imp 18912 18928
imp 266 18929
all 18930
all 18931
imp 18897 89
imp 18932 18933
imp 18934 89
imp 18935 89
imp 18897 18936
imp 18937 89
spec 18880 51 1901
+ 246 0
= 18940 18884
spec 18886 0 1901
= 18940 1
+ 51 51
= 1 18884
= 18884 1
= 1 18944
= 18944 1
+ 51 0
s 18949
= 18950 208
add0 51
law 18952
refl 18950
law 18954
subst 18951 18949 51 18953 18955
addS 51 0
law 18957
subst 18948 18950 246 18956 18958
refl 18944
law 18960
subst 18947 18944 246 18959 18961
= 18884 208
refl 18884
law 18964
subst 18963 16204 51 16219 18965
subst 18946 246 18944 18962 18966
subst 18945 18884 18944 18967 18965
+ 18944 0
add0 18944
law 18970
= 18940 16641
refl 18940
law 18973
subst 18972 246 18944 18962 18974
subst 18943 18969 18944 18971 18975
subst 18943 18944 18884 18968 18976
mp 18941 18942 18977
intro 18978
mp 18888 1901 18979
* 0 18884
+ 18981 51
= 51 18982
spec 18892 0 1901
= 1 18982
= 18982 1
+ 0 51
spec 3 51 1901
= 18982 3715
= 18981 1
* 0 18944
spec 49 18944 1901
= 18981 48
refl 18981
law 18994
subst 18993 18884 18944 18967 18995
subst 18990 18991 0 18992 18996
refl 18982
law 18998
subst 18989 18981 0 18997 18999
subst 18986 18987 51 18988 19000
subst 18985 18982 51 19001 18999
mp 18983 18984 19002
intro 19003
mp 18894 18980 19004
intro 19005
mp 18897 1901 19006
mp 18932 1901 12248
mp 18897 19008 19006
intro 19009
mp 18935 19007 19010
intro 19011
mp 18938 18939 19012
intro 19013
mp 18882 18883 19014
intro 19015
gen 19016
mp 318 18841 19017
intro 19018
imp 132 89
= 236 235
= 235 4734
imp 19022 5165
imp 2640 19023
= 4734 236
imp 19025 1578
imp 13683 19026
all 19027
spec 241 5 1901
spec 19028 17 19029
spec 19024 1 19030
imp 18478 451
spec 221 17 1901
spec 19032 5 19033
mp 19020 19034 1901
mp 462 19031 19035
* 127 6
= 1 19037
refl 235
law 19039
subst 19038 235 236 1901 19040
mp 19021 19036 19041
subst 1264 5 17 19042 2918
mp 37 1901 19043
intro 19044
= 4734 235
imp 19046 1855
imp 147 19047
* 142 208
= 19049 236
imp 19050 5774
imp 7708 19051
all 19052
spec 241 17 1901
spec 19053 5 19054
spec 19048 1 19055
mp 132 19056 1901
mp 237 19057 1901
mp 37 1901 19058
intro 19059
mp 19020 19045 19060
intro 19061
dne 19062
intro 19063
gen 19064
gen 19065
gen 19066
mp 245 19019 19067
intro 19068
= 17783 0
= 142 143
= 1 3900
refl 3898
law 19073
subst 19072 3898 127 3904 19074
subst 19071 0 1 3466 19075
subst 2650 128 17 1901 19076
intro 19077
= 18349 0
= 14830 0
imp 19080 206
spec 233 64 1901
spec 19081 1 19082
+ 4254 5
= 19084 1
= 1 18487
mulS 1 5
law 19087
refl 17783
law 19089
subst 19086 17783 18349 19088 19090
subst 19085 17783 0 1901 19091
mp 19079 19083 19092
mp 206 19078 19093
intro 19094
+ 19037 17783
+ 19037 0
= 19096 19097
+ 1 18487
= 19099 16641
= 18487 0
imp 19100 19101
+ 1 18492
= 19103 13
= 18492 5
imp 19104 19105
all 19106
spec 46 17783 1901
spec 19107 0 19108
spec 19102 19037 19109
* 142 183
+ 19111 18487
= 19112 1
* 128 6
* 7568 183
= 19115 1
* 17 6
* 127 183
= 19118 1
+ 19111 0
= 1 19120
add0 19037
law 19122
refl 19097
law 19124
subst 19121 19097 19037 19123 19125
= 1 19111
refl 19037
law 19128
subst 19127 19037 19117 1901 19129
subst 19119 19037 19097 19126 19130
* 1 183
= 19115 19132
refl 19114
law 19134
subst 19133 128 17 1901 19135
subst 19116 19117 19097 19131 19136
+ 3705 127
+ 64 19138
+ 1 19139
= 1 19115
* 7222 2992
+ 5 142
* 19143 9323
= 19144 1
+ 1 64
+ 19146 19138
+ 16875 1
+ 5 14830
= 19148 19149
spec 22 64 14154
spec 19150 19138 19151
* 1 2992
* 127 2992
+ 19153 19154
* 5 9323
* 142 9323
+ 19156 19157
= 19158 1
+ 19146 19154
+ 16875 19157
= 19161 19148
= 19157 1
+ 127 3705
spec 3892 3705 3893
+ 14993 163
+ 4321 161
= 19167 1
+ 127 163
+ 142 161
= 19170 143
refl 19169
law 19172
subst 19171 163 3705 3719 19173
= 19167 3870
spec 53 127 1901
refl 19166
law 19177
subst 19175 14993 127 19176 19178
subst 19168 19169 19164 19174 19179
* 142 319
+ 4321 1469
= 19181 19182
spec 16942 51 16943
spec 19183 5 19184
subst 19163 19166 19164 19180 19185
subst 19163 19164 19138 19165 19186
refl 19160
law 19188
subst 19162 19154 19138 19187 19189
+ 1 19157
= 19158 19191
= 19156 1
+ 52 64
+ 14204 4254
+ 1 4254
= 19195 19196
refl 19194
law 19198
subst 19197 52 1 14264 19199
spec 14271 5 14272
subst 19193 19194 19146 19200 19201
refl 19155
law 19203
subst 19192 19153 19146 19202 19204
subst 19159 19160 19147 19190 19205
* 19143 1
+ 59 1469
= 19207 19208
spec 79 127 14282
spec 19209 2992 19210
subst 19145 19155 19147 19206 19211
subst 19145 19147 19140 19152 19212
* 7222 6
* 19143 183
= 19215 19207
refl 19214
law 19217
subst 19216 6 2992 3026 19218
spec 3892 1 3893
subst 19133 128 7222 19220 19135
subst 19116 19214 19142 19219 19221
subst 19116 19142 19140 19213 19222
subst 19141 19114 19140 19223 19135
+ 19138 19146
+ 1704 142
+ 19226 16875
= 19227 1
+ 64 127
+ 1 19229
+ 3705 19230
+ 4254 142
+ 5 19232
+ 1704 19233
= 19234 1
+ 3705 19229
+ 1 19236
+ 1704 19232
+ 5 19238
= 19239 8
+ 1704 14830
+ 4254 3710
= 19241 19242
spec 17048 64 17049
spec 19243 127 19244
refl 19237
law 19246
subst 19240 19236 19139 19245 19247
spec 17048 1 17049
spec 16086 19229 19249
subst 19235 19237 19140 19248 19250
+ 127 19146
+ 3705 19252
+ 142 16875
+ 1704 19254
= 19255 3710
= 19254 1
+ 127 64
+ 1 19258
+ 142 4254
+ 5 19260
= 19261 8
spec 3892 64 3893
refl 19259
law 19264
subst 19262 19258 19229 19263 19265
spec 9371 64 14603
subst 19257 19259 19230 19266 19267
refl 19253
law 19269
subst 19256 19252 19230 19268 19270
+ 19226 1
+ 1704 143
= 19272 19273
+ 884 5
+ 19275 1
= 19276 17044
all 19277
spec 23 3705 1901
spec 19278 127 19279
spec 19274 19146 19280
subst 19228 19253 19231 19271 19281
subst 19228 19231 19140 19251 19282
+ 19138 17783
+ 19226 18487
= 19285 19272
= 18487 1
= 18487 59
subst 19288 6 2992 3026 19090
subst 19287 19153 19146 19202 19289
refl 19284
law 19291
subst 19286 17783 19146 19290 19292
= 19112 19099
= 19111 1
= 19111 1469
subst 19296 6 2992 3026 19129
subst 19295 19154 19138 19187 19297
refl 19096
law 19299
subst 19294 19037 19138 19298 19300
subst 19113 19284 19225 19293 19301
subst 19113 19225 19140 19283 19302
subst 19113 19140 19114 19224 19303
subst 19113 19114 19097 19137 19304
mp 19098 19110 19305
mp 19070 19095 19306
mp 1855 1901 19307
intro 19308
gen 19309
mp 131 1901 19310
intro 19311
dne 19312
intro 19313
intro 19314
gen 19315
gen 19316
gen 19317
mp 242 19069 19318
intro 19319
+ 5 208
= 19321 0
= 208 0
imp 19322 19323
imp 232 19324
all 19325
= 16641 0
imp 19327 6286
ind 232
mp 19328 19329 6302
= 9 0
nz 8
law 19332
s 18
= 19334 1
+ 17 6
= 1 19336
addS 5 1
law 19338
refl 19321
law 19340
subst 19337 19321 9 19339 19341
subst 19335 19321 0 1901 19342
mp 19331 19333 19343
intro 19344
dne 19345
intro 19346
intro 19347
gen 19348
mp 19326 19330 19349
gen 19350
mp 234 19320 19351
intro 19352
spec 11154 1 11155
mp 123 19354 1901
mp 202 19355 1901
mp 201 2842 19356
mp 219 19357 1901
mp 2831 2832 19358
intro 19359
dne 19360
intro 19361
intro 19362
gen 19363
gen 19364
mp 230 19353 19365
intro 19366
mp 207 18098 1901
spec 1808 1 1901
+ 648 5
= 19370 1
= 1 148
refl 150
law 19373
subst 19372 150 17 1901 19374
subst 1344 17 150 19375 6340
= 19370 143
+ 51 7222
+ 127 208
+ 142 6
= 1 19380
= 19380 1
+ 142 2992
= 19383 1
+ 51 7568
= 19385 319
refl 9367
law 19387
subst 19386 128 7222 19220 19388
+ 142 319
+ 51 143
= 19390 19391
spec 14595 51 14596
spec 19392 1 19393
subst 19384 9367 19378 19389 19394
= 19380 143
refl 19379
law 19397
subst 19396 208 319 16655 19398
subst 19382 9366 19378 19395 19399
subst 19381 19379 19378 19400 19398
+ 3856 1
+ 3858 5
= 19403 1
+ 3858 1
= 19405 19391
spec 16099 127 16100
spec 19406 1 19407
subst 19404 9367 19378 19389 19408
= 19370 13
refl 752
law 19411
subst 19410 386 3856 3914 19412
subst 19371 19402 19378 19409 19413
subst 19371 19378 19379 19401 19414
subst 19377 208 5 8163 19415
subst 19371 150 17 19376 19416
mp 2671 19369 19417
intro 19418
mp 1810 1901 19419
intro 19420
gen 19421
mp 211 19368 19422
intro 19423
dne 19424
mp 2674 1901 19425
intro 19426
= 127 128
subst 19428 0 1 3466 9131
subst 5752 25 5 1901 19429
mp 37 1901 19430
intro 19431
dne 19432
mp 2674 1901 19433
intro 19434
mp 207 19427 19435
intro 19436
dne 19437
mp 2674 1901 19438
intro 19439
gen 19440
mp 122 1901 19441
intro 19442
dne 19443
intro 19444
intro 19445
gen 19446
gen 19447
mp 226 19367 19448
intro 19449
= 8 183
imp 19451 89
all 19452
imp 19453 89
imp 1803 19454
all 19455
imp 221 19456
all 19457
imp 112 89
imp 19459 1316
all 19460
ind 221
mp 112 1901 6239
intro 19463
dne 19464
intro 19465
gen 19466
mp 19461 19462 19467
spec 190 1 1901
spec 189 17 19469
spec 19032 1 1901
imp 722 5992
spec 190 17 1901
spec 19472 1 19473
mp 136 19474 1901
subst 2663 208 5 8163 19475
mp 2674 1901 19476
intro 19477
mp 375 19471 19478
mp 367 19470 19479
subst 18474 208 5 8163 19480
mp 5028 1901 19481
intro 19482
gen 19483
mp 211 19368 19484
intro 19485
dne 19486
mp 19454 1901 19487
intro 19488
spec 112 6 1901
subst 18408 0 1 3466 19490
mp 19454 1901 19491
intro 19492
mp 207 19489 19493
intro 19494
dne 19495
intro 19496
gen 19497
intro 19498
gen 19499
mp 19458 19468 19500
mp 222 19450 19501
intro 19502
imp 19323 89
= 6 208
imp 19505 89
all 19506
imp 19507 89
imp 19504 19508
imp 213 19509
all 19510
imp 6286 89
= 0 208
imp 19513 89
all 19514
imp 19515 89
imp 19512 19516
ind 213
mp 6286 1901 2603
intro 19519
dne 19520
intro 19521
mp 19517 19518 19522
= 208 208
spec 19506 1 1901
refl 208
law 19526
mp 19524 19525 19527
intro 19528
intro 19529
intro 19530
gen 19531
mp 19511 19523 19532
mp 214 19503 19533
intro 19534
mp 201 2842 1901
mp 219 19536 2920
mp 2831 2832 19537
intro 19538
intro 19539
gen 19540
gen 19541
mp 205 19535 19542
intro 19543
nz 1
law 19545
= 19321 3002
+ 1 6
= 19548 16641
= 6 0
imp 19549 19550
+ 1 183
= 19552 13
= 183 5
imp 19553 19554
all 19555
spec 46 208 1901
spec 19556 0 19557
spec 19551 5 19558
= 19336 1
= 1 3004
refl 3002
law 19562
subst 19561 3002 5 3008 19563
subst 16612 5 3002 19564 1901
+ 17 2992
= 19566 1
+ 17 319
= 19568 16621
spec 14439 51 14440
spec 19569 1 19570
subst 19567 15593 16609 16619 19571
= 19336 25
subst 19573 208 319 16655 19341
subst 19560 15592 16609 19572 19574
subst 19560 16609 7 16631 19575
subst 19560 7 3002 19565 19576
mp 19547 19559 19577
mp 19323 19546 19578
mp 89 1901 19579
intro 19580
gen 19581
mp 194 1901 19582
intro 19583
dne 19584
intro 19585
gen 19586
mp 197 19544 19587
intro 19588
spec 6027 1 1901
+ 386 5
= 19591 208
= 1 150
refl 25
law 19594
subst 19593 25 5 1901 19595
subst 1264 5 25 19596 2918
= 19591 1
+ 51 42
s 25
s 150
= 1 19601
= 19601 1
+ 42 51
+ 7187 51
= 19605 1
+ 1 9323
spec 15594 17 15596
+ 1 2999
+ 5 3890
= 19610 8
refl 19609
law 19612
subst 19611 2999 9323 9342 19613
+ 7187 1
= 19615 14437
spec 22 17 14154
spec 19616 51 19617
subst 19606 19609 19607 19614 19618
subst 19606 19607 19599 19608 19619
s 42
= 1 19605
+ 42 0
s 19623
+ 7187 0
s 19625
= 19626 208
add0 42
law 19628
refl 19624
law 19630
subst 19627 19623 42 19629 19631
addS 42 0
law 19633
subst 19606 19624 19621 19632 19634
refl 19604
law 19636
subst 19622 19604 19621 19635 19637
= 19601 208
refl 19600
law 19640
subst 19639 25 42 7225 19641
subst 19603 19621 19604 19638 19642
subst 19603 19604 19599 19620 19643
subst 19602 19600 19599 19644 19641
+ 3856 5
= 19646 1
+ 51 150
= 19648 319
refl 16621
law 19650
subst 19649 25 42 7225 19651
= 19402 9367
spec 16099 17 16100
spec 19653 1 19654
subst 19647 16621 19599 19652 19655
= 19591 13
refl 184
law 19658
subst 19657 183 9323 9355 19659
subst 19598 16620 19599 19656 19660
subst 19598 19599 19600 19645 19661
subst 19592 25 5 19597 19662
mp 185 19590 19663
intro 19664
mp 6029 1901 19665
intro 19666
gen 19667
mp 122 1901 19668
intro 19669
dne 19670
intro 19671
gen 19672
gen 19673
mp 191 19589 19674
intro 19675
spec 145 1 1901
+ 128 5
= 19678 18
= 7689 128
= 7568 127
imp 19680 19681
= 11699 8
= 11698 5
imp 19683 19684
all 19685
spec 40 128 1901
spec 19686 17 19687
spec 19682 5 19688
+ 7568 17
= 19690 1
+ 1 7187
+ 148 5
= 1 19693
= 19693 1
+ 7487 5
= 19696 1
+ 5 7222
spec 32 127 14455
+ 17 7568
= 19700 25
refl 14437
law 19702
subst 19701 128 7222 19220 19703
+ 7487 1
+ 17 143
= 19705 19706
spec 14112 127 14113
spec 19707 1 19708
subst 19697 14437 19698 19704 19709
subst 19697 19698 19692 19699 19710
= 19693 13
refl 174
law 19713
subst 19712 150 7187 7512 19714
subst 19695 19615 19692 19711 19715
subst 19694 174 19692 19716 19714
+ 7222 5
+ 19143 17
= 19719 1
+ 1 150
+ 5 148
= 19722 8
refl 19721
law 19724
subst 19723 150 7187 7512 19725
+ 19143 1
= 19727 9370
spec 22 127 14154
spec 19728 5 19729
subst 19720 19721 19692 19726 19730
= 19690 42
refl 19678
law 19733
subst 19732 128 7222 19220 19734
subst 19691 19718 19692 19731 19735
subst 19691 19692 174 19717 19736
subst 19691 174 18 1901 19737
mp 19679 19689 19738
mp 129 19677 19739
intro 19740
mp 147 1901 19741
intro 19742
gen 19743
mp 177 1901 19744
intro 19745
dne 19746
intro 19747
gen 19748
gen 19749
gen 19750
mp 182 19676 19751
intro 19752
= 3797 161
imp 19754 89
all 19755
imp 19756 89
= 3809 1125
imp 19758 89
all 19759
imp 19760 89
+ 3705 1469
+ 1125 19762
= 19763 161
spec 19759 19762 1901
+ 1704 64
+ 3656 19766
= 19767 1045
= 1 14002
refl 562
law 19770
subst 19769 562 142 1901 19771
subst 2343 142 562 19772 6149
* 14002 5
+ 1704 19774
+ 3656 19775
* 14002 1
= 19776 19777
= 1 7568
refl 128
law 19780
subst 19779 128 17 1901 19781
subst 1344 17 128 19782 6340
= 19776 1
+ 3705 884
+ 3136 19785
+ 64 19786
* 562 128
* 14002 7568
= 1 19789
= 19789 1
+ 5 282
* 19792 7222
+ 17 599
* 19794 19143
= 19795 1
+ 64 3705
+ 3136 884
+ 19797 19798
+ 4254 1704
+ 924 4450
+ 19800 19801
= 19802 1
+ 3705 19798
+ 64 19804
+ 1704 19801
+ 4254 19806
= 19807 14830
+ 1704 14082
+ 924 3710
= 19809 19810
spec 17048 3136 17049
spec 19811 884 19812
refl 19805
law 19814
subst 19808 19804 19786 19813 19815
+ 19800 1
= 19817 19242
spec 14940 3705 14941
spec 19818 19798 19819
subst 19803 19805 19787 19816 19820
* 5 7222
* 282 7222
+ 19822 19823
* 17 19143
* 599 19143
+ 19825 19826
= 19827 1
+ 19797 19823
+ 19800 19826
= 19830 19817
= 19826 1
+ 1436 1125
+ 3073 3656
= 19834 1
+ 3136 1125
+ 924 3656
= 19837 14082
spec 14664 127 14665
refl 19836
law 19840
subst 19838 1125 884 19839 19841
+ 1 3656
= 19834 19843
refl 19833
law 19845
subst 19844 1436 3136 14666 19846
subst 19835 19836 19798 19842 19847
* 599 8
+ 3073 2330
= 19849 19850
spec 7970 1 7971
spec 19851 127 19852
subst 19832 19833 19798 19848 19853
refl 19829
law 19855
subst 19831 19823 19798 19854 19856
+ 1 19826
= 19827 19858
= 19825 1
+ 59 3705
+ 69 1704
= 19862 3711
refl 19861
law 19864
subst 19863 59 64 4169 19865
spec 14220 1 14221
spec 72 127 19867
subst 19860 19861 19797 19866 19868
refl 19824
law 19870
subst 19859 19822 19797 19869 19871
subst 19828 19829 19799 19857 19872
* 19794 1
+ 70 2330
= 19874 19875
* 150 1
+ 341 59
= 19877 19878
all 19879
spec 80 5 1901
spec 19880 282 19881
spec 19876 7222 19882
subst 19796 19824 19799 19873 19883
subst 19796 19799 19787 19821 19884
* 19792 128
* 19794 7568
= 19887 19874
refl 19886
law 19889
subst 19888 128 7222 19220 19890
* 1 7568
= 19789 19892
spec 7294 5 7295
refl 19788
law 19895
subst 19893 562 19792 19894 19896
subst 19791 19886 19793 19891 19897
subst 19791 19793 19787 19885 19898
subst 19790 19788 19787 19899 19896
+ 3136 3705
+ 64 19901
+ 884 19902
+ 924 1704
+ 4254 19904
+ 4450 19905
= 19906 1
+ 884 19901
+ 64 19908
+ 4450 19904
+ 4254 19910
= 19911 14830
= 19910 1
+ 884 3705
+ 3136 19914
+ 4450 1704
+ 924 19916
= 19917 14082
+ 4450 1
+ 1 4450
= 19919 19920
spec 15 884 1901
spec 19921 3705 19922
refl 19915
law 19924
subst 19918 19914 19785 19923 19925
+ 4450 14082
+ 924 19919
= 19927 19928
+ 4547 8
+ 4547 1
+ 5 19931
= 19930 19932
all 19933
spec 34 884 1901
spec 19934 3136 19935
spec 19929 3705 19936
subst 19913 19915 19786 19926 19937
refl 19909
law 19939
subst 19912 19908 19786 19938 19940
+ 4450 14830
+ 4254 19919
= 19942 19943
spec 19934 64 19935
spec 19944 19901 19945
subst 19907 19909 19787 19941 19946
* 562 1
+ 3705 19948
+ 884 19949
+ 4450 19775
= 19951 19919
= 19775 1
+ 64 3136
+ 3705 19954
+ 4254 924
+ 1704 19956
= 19957 1
+ 3705 3136
+ 64 19959
+ 1704 924
+ 4254 19961
= 19962 14830
spec 3712 3136 3713
refl 19960
law 19965
subst 19963 19959 19901 19964 19966
spec 19243 3136 19244
subst 19958 19960 19902 19967 19968
= 19775 3710
= 19774 1
* 19792 1
* 19794 5
= 19973 1
+ 59 1436
+ 69 3073
= 19976 1
+ 64 1436
+ 4254 3073
= 19979 14830
refl 19978
law 19981
subst 19980 1436 3136 14666 19982
= 19976 7939
refl 19975
law 19985
subst 19984 59 64 4169 19986
subst 19977 19978 19954 19983 19987
spec 19876 1 19882
subst 19974 19975 19954 19988 19989
= 19774 64
refl 19948
law 19992
subst 19991 562 19792 19894 19993
subst 19971 19972 19954 19990 19994
refl 19949
law 19996
subst 19970 19948 19954 19995 19997
subst 19953 19955 19902 19969 19998
refl 19950
law 20000
subst 19952 19949 19902 19999 20001
+ 1 19775
= 19776 20003
+ 1125 19949
refl 20005
law 20006
subst 20004 1125 884 19839 20007
subst 19784 19950 19903 20002 20008
subst 19784 19903 19787 19947 20009
subst 19784 19787 19788 19900 20010
subst 19778 128 17 19783 20011
subst 19768 562 142 19773 20012
mp 19764 19765 20013
intro 20014
mp 19761 1901 20015
intro 20016
gen 20017
mp 131 1901 20018
intro 20019
dne 20020
mp 19757 1901 20021
intro 20022
gen 20023
mp 146 1901 20024
intro 20025
dne 20026
intro 20027
intro 20028
gen 20029
gen 20030
gen 20031
gen 20032
mp 173 19753 20033
intro 20034
+ 9316 1
= 20036 148
imp 20037 89
all 20038
imp 20039 89
+ 1128 1
= 20041 9316
imp 20042 89
all 20043
imp 20044 89
+ 9316 8
= 20046 148
spec 20043 8 1901
+ 1128 18
= 20049 7222
+ 14002 1
= 20049 20051
= 20049 1
+ 5 9362
+ 1 20054
+ 562 128
+ 14002 7568
= 1 20057
= 20057 1
+ 19792 7222
+ 19794 19143
= 20061 1
+ 1 9362
+ 5 20063
spec 32 9362 14455
+ 282 7222
+ 5 20066
+ 599 19143
+ 17 20068
= 20069 25
= 20068 1
+ 1 9316
+ 5 1128
= 20073 8
spec 7294 127 7295
refl 20072
law 20076
subst 20074 9316 9362 20075 20077
+ 606 8
+ 5 3431
= 20079 20080
all 20081
spec 34 282 1901
spec 20082 1 20083
spec 7178 127 20084
subst 20071 20072 20063 20078 20085
refl 20067
law 20087
subst 20070 20066 20063 20086 20088
+ 19794 1
+ 17 3422
= 20090 20091
spec 14112 282 14113
spec 20092 7222 20093
subst 20062 20067 20064 20089 20094
subst 20062 20064 20055 20065 20095
+ 19792 128
+ 19794 7568
= 20098 20090
refl 20097
law 20100
subst 20099 128 7222 19220 20101
+ 1 7568
= 20057 20103
refl 20056
law 20105
subst 20104 562 19792 19894 20106
subst 20059 20097 20060 20102 20107
subst 20059 20060 20055 20096 20108
subst 20058 20056 20055 20109 20106
+ 9362 13
+ 142 599
+ 20112 7632
= 20113 1
+ 1 19792
+ 127 20115
+ 5 19794
+ 142 20117
= 20118 1
+ 127 19792
+ 1 20120
+ 142 19794
+ 5 20122
= 20123 8
+ 142 25
= 20125 19706
spec 14595 5 14596
spec 20126 282 20127
refl 20121
law 20129
subst 20124 20120 20054 20128 20130
spec 9371 19792 14603
subst 20119 20121 20055 20131 20132
+ 282 13
+ 127 20134
+ 599 7632
+ 142 20136
= 20137 143
= 20136 1
+ 1 562
+ 5 14002
= 20141 8
refl 20140
law 20143
subst 20142 562 19792 19894 20144
spec 7178 5 20084
subst 20139 20140 20115 20145 20146
refl 20135
law 20148
subst 20138 20134 20115 20147 20149
+ 20112 1
+ 142 3422
= 20151 20152
= 7700 14592
all 20154
spec 23 127 1901
spec 20155 282 20156
spec 20153 13 20157
subst 20114 20135 20116 20150 20158
subst 20114 20116 20055 20133 20159
+ 9362 8
+ 20112 18
= 20162 20151
refl 20161
law 20164
subst 20163 8 13 7654 20165
+ 1 18
= 20049 20167
refl 20046
law 20169
subst 20168 9316 9362 20075 20170
subst 20053 20161 20111 20166 20171
subst 20053 20111 20055 20160 20172
subst 20053 20055 20056 20110 20173
subst 20052 128 17 19783 20174
subst 20050 562 142 19773 20175
mp 20047 20048 20176
intro 20177
mp 20045 1901 20178
intro 20179
gen 20180
mp 131 1901 20181
intro 20182
dne 20183
mp 20040 1901 20184
intro 20185
gen 20186
mp 146 1901 20187
intro 20188
dne 20189
intro 20190
intro 20191
gen 20192
gen 20193
gen 20194
gen 20195
mp 160 20035 20196
intro 20197
= 9369 17
spec 6010 8 1901
+ 282 18
= 20201 1
= 20201 13
= 1 11698
subst 20204 7568 127 1901 11824
refl 127
law 20206
subst 4129 127 7568 20205 20207
+ 1 19143
+ 11698 5
= 1 20210
= 20210 1
+ 11999 5
= 20213 1
+ 5 3891
spec 32 142 14455
+ 17 562
= 20217 25
spec 6934 1 6935
refl 9370
law 20220
subst 20218 143 3891 20219 20221
+ 11999 1
+ 17 2641
= 20223 20224
spec 14112 142 14113
spec 20225 1 20226
subst 20214 9370 20215 20222 20227
subst 20214 20215 20209 20216 20228
= 20210 13
spec 6934 5 6935
refl 7689
law 20232
subst 20230 7568 19143 20231 20233
subst 20212 19727 20209 20229 20234
subst 20211 7689 20209 20235 20233
+ 142 13
+ 282 7632
= 20238 1
+ 5 11698
= 20240 8
refl 20103
law 20242
subst 20241 7568 19143 20231 20243
spec 7179 1 7180
spec 14594 5 20245
subst 20239 20103 20209 20244 20246
= 20201 2641
refl 9369
law 20249
subst 20248 8 13 7654 20250
subst 20202 20237 20209 20247 20251
subst 20202 20209 7689 20236 20252
subst 20203 7568 127 20208 20253
subst 20202 128 17 19783 20254
mp 20199 20200 20255
intro 20256
mp 6012 1901 20257
intro 20258
gen 20259
mp 131 1901 20260
intro 20261
dne 20262
mp 13683 1901 20263
intro 20264
gen 20265
mp 131 1901 20266
intro 20267
dne 20268
intro 20269
intro 20270
gen 20271
gen 20272
gen 20273
mp 141 20198 20274
intro 20275
= 3002 1
spec 121 0 1901
= 3004 1
subst 20279 5 1 1901 3008
mp 20277 20278 20280
intro 20281
intro 20282
gen 20283
gen 20284
mp 126 20276 20285
intro 20286
= 3715 208
spec 115 51 1901
= 1 6
subst 20290 208 319 16655 19527
subst 16640 319 208 20291 16638
mp 20288 20289 20292
intro 20293
gen 20294
mp 118 20287 20295
intro 20296
spec 110 1 1901
mp 3 20298 5701
intro 20299
gen 20300
mp 113 20297 20301
intro 20302
= 16641 1
spec 105 0 1901
mp 20304 20305 16645
intro 20306
gen 20307
mp 108 20303 20308
intro 20309
* 1 0
= 20311 0
spec 100 0 1901
mul0 1
law 20314
mp 20312 20313 20315
intro 20316
gen 20317
mp 103 20310 20318
intro 20319
spec 95 1 1901
mp 56 20321 8481
intro 20322
gen 20323
mp 98 20320 20324
intro 20325
spec 90 51 1901
mp 53 20327 14264
intro 20328
gen 20329
mp 93 20326 20330
intro 20331
* 69 208
* 17 236
= 20333 20334
imp 84 20335
all 20336
* 59 0
* 5 20311
= 20338 20339
ind 84
* 69 0
= 20342 1
= 5492 70
= 1 6288
refl 20311
law 20346
subst 20345 20311 0 20315 20347
refl 6288
law 20349
subst 20344 0 20311 20348 20350
= 1 5492
mul0 5
law 20353
subst 20352 6288 0 20354 20350
subst 2594 6288 20339 20351 20355
mul0 59
law 20357
subst 20343 0 20339 20356 20358
mp 20340 20341 20359
* 436 6
= 20361 1
+ 82 69
* 436 5
+ 20364 436
= 20365 1
+ 83 69
+ 17263 436
= 20368 1
+ 59 5
* 17 20370
+ 69 17
* 127 20372
= 20373 341
= 1 19117
mulS 5 1
law 20376
refl 236
law 20378
subst 20375 236 20370 20377 20379
refl 20371
law 20381
subst 20374 20370 236 20380 20382
= 1 20373
* 127 1329
+ 17263 341
= 20385 20386
spec 15005 59 15006
spec 20387 5 20388
subst 20384 20371 20367 20389 20382
subst 20369 20371 20334 20383 20390
= 20365 16425
refl 20363
law 20393
subst 20392 82 83 1901 20394
subst 20366 20367 20334 20391 20395
mulS 69 1
law 20397
subst 20362 20363 20334 20396 20398
intro 20399
gen 20400
mp 20337 20360 20401
gen 20402
gen 20403
mp 87 20332 20404
intro 20405
* 7664 5
= 20407 1
* 1 18
* 5 7664
= 20410 1
+ 3887 64
+ 3705 4254
= 20413 1
+ 70 64
+ 163 4254
= 20416 5452
spec 66 1 1901
spec 65 5 20418
refl 20415
law 20420
subst 20417 64 59 20419 20421
= 20413 19196
spec 65 17 20418
refl 20412
law 20425
subst 20423 3887 70 20424 20426
subst 20414 20415 77 20422 20427
* 5 128
+ 3705 59
= 20429 20430
spec 73 17 14256
spec 20431 5 20432
subst 20411 20412 77 20428 20433
* 7664 1
* 1 7664
= 20435 20436
spec 66 18 1901
spec 20437 1 20438
subst 20408 20409 77 20434 20439
gen 20440
gen 20441
gen 20442
mp 81 20406 20443
intro 20444
* 17 19321
+ 69 235
= 20446 20447
imp 72 20448
all 20449
* 5 16641
+ 59 6288
= 20451 20452
ind 72
* 17 3002
= 20455 1
= 69 1
+ 59 0
+ 69 0
= 20459 1329
refl 20458
law 20461
subst 20460 0 6288 20355 20462
= 1 20459
add0 59
law 20465
subst 20464 20458 59 20466 20462
subst 20457 20458 20452 20463 20467
= 20455 70
refl 20451
law 20470
subst 20469 16641 1 16645 20471
subst 20456 59 20452 20468 20472
mp 20453 20454 20473
* 127 19336
= 20475 1
* 17 9
* 127 19334
= 20478 1
+ 68 17
* 127 18
+ 20481 127
= 20482 1
+ 71 17
+ 436 163
+ 20485 127
= 20486 1
+ 70 17
+ 69 20488
+ 163 127
+ 436 20490
= 20491 1532
mulS 17 1
law 20493
subst 19038 235 20488 20494 19040
refl 20489
law 20496
subst 20492 20488 235 20495 20497
+ 20485 1
+ 436 5452
= 20499 20500
+ 5755 1
+ 1563 8
= 20502 20503
all 20504
spec 23 69 1901
spec 20505 70 20506
spec 20501 17 20507
subst 20487 20489 20447 20498 20508
= 20482 7222
refl 20480
law 20511
subst 20510 68 71 1901 20512
subst 20483 20484 20447 20509 20513
mulS 17 8
law 20515
subst 20479 20480 20447 20514 20516
= 20475 341
refl 20446
law 20519
subst 20518 19321 9 19339 20520
subst 20476 20477 20447 20517 20521
intro 20522
gen 20523
mp 20450 20474 20524
gen 20525
gen 20526
mp 75 20445 20527
intro 20528
= 236 18116
imp 65 20530
all 20531
= 20311 48
ind 65
= 6288 1
subst 8361 48 0 8360 8363
subst 20535 0 48 20536 20315
mp 20533 20534 20537
= 19117 1
= 20372 1
+ 64 5
* 6 17
= 1 20542
spec 62 1 1901
spec 61 5 20544
refl 18116
law 20546
subst 20543 18116 20541 20545 20547
= 20372 42
refl 20370
law 20550
subst 20549 59 64 1901 20551
subst 20540 20541 18116 20548 20552
subst 20539 20370 18116 20553 20377
intro 20554
gen 20555
mp 20532 20538 20556
gen 20557
mp 67 20529 20558
intro 20559
* 6 208
+ 236 208
= 20561 20562
imp 61 20563
all 20564
+ 20311 0
= 18234 20566
ind 61
= 18238 1
+ 6288 0
= 1 20570
add0 20311
law 20572
refl 20566
law 20574
subst 20571 20566 20311 20573 20575
subst 2594 20311 20566 20576 20348
subst 20569 0 20566 20577 18242
mp 20567 20568 20578
* 183 6
= 20580 1
+ 6042 183
= 20582 1
+ 60 6
+ 69 5
+ 20585 183
= 20586 1
+ 60 5
s 20588
+ 20585 17
s 20590
= 20591 1
+ 20370 1
s 20593
+ 20372 5
s 20595
= 20596 1
+ 20370 208
+ 20372 6
= 20599 19548
refl 20598
law 20601
subst 20600 20370 236 20380 20602
= 1 20599
addS 20370 1
law 20605
subst 20604 20598 20594 20606 20602
subst 20597 20598 20562 20603 20607
= 20591 208
+ 20585 1
+ 1329 5
= 20610 20611
+ 532 1
+ 1532 5
= 20613 20614
all 20615
spec 29 59 1901
spec 20616 1 20617
spec 20612 5 20618
refl 20589
law 20620
subst 20609 20588 20593 20619 20621
subst 20592 20594 20562 20608 20622
addS 60 5
law 20624
subst 20587 20589 20562 20623 20625
= 20582 19552
subst 20627 58 60 1901 18362
subst 20583 20584 20562 20626 20628
mulS 6 1
law 20630
subst 20581 18360 20562 20629 20631
intro 20632
gen 20633
mp 20565 20579 20634
gen 20635
mp 63 20560 20636
intro 20637
* 51 208
= 20639 208
imp 56 20640
all 20641
* 51 0
= 20643 0
ind 56
mul0 51
law 20646
mp 20644 20645 20647
* 51 6
= 20649 1
+ 55 51
+ 248 51
= 20652 1
+ 55 0
s 20654
+ 248 0
s 20656
= 20657 1
s 55
= 249 208
refl 20659
law 20661
subst 20660 55 1 1901 20662
= 20657 208
add0 55
law 20665
refl 20655
law 20667
subst 20664 20654 55 20666 20668
subst 20658 20659 208 20663 20669
addS 55 0
law 20671
subst 20653 20655 208 20670 20672
mulS 51 1
law 20674
subst 20650 20651 208 20673 20675
intro 20676
gen 20677
mp 20642 20648 20678
mp 57 20638 20679
intro 20680
= 14204 1
+ 20311 1
+ 6288 5
= 20684 1
= 20684 13
refl 20683
law 20687
subst 20686 20311 0 20315 20688
subst 20685 2 1 5701 20689
mulS 1 0
law 20691
subst 20682 20683 1 20690 20692
gen 20693
mp 54 20681 20694
intro 20695
* 0 208
= 20697 0
imp 49 20698
all 20699
* 0 0
= 20701 0
ind 49
mul0 0
law 20704
mp 20702 20703 20705
* 0 6
= 20707 1
+ 48 0
+ 5704 0
= 20710 1
add0 48
law 20712
subst 20711 48 0 1901 20713
mulS 0 1
law 20715
subst 20708 20709 0 20714 20716
intro 20717
gen 20718
mp 20700 20706 20719
mp 50 20696 20720
intro 20721
= 128 25
imp 20723 1855
= 143 8
imp 20725 5774
all 20726
spec 40 17 1901
spec 20727 5 20728
spec 20724 1 20729
= 150 1
= 7187 1
spec 14 5 16637
subst 20732 13 8 20733 1901
subst 20731 42 8 20734 7225
mp 36 20730 20735
intro 20736
gen 20737
gen 20738
gen 20739
mp 47 20722 20740
intro 20741
+ 17 208
= 20743 19321
imp 20744 37
imp 38 20745
all 20746
= 3002 16641
imp 20748 119
ind 38
subst 20279 16641 1 16645 1901
subst 1579 3002 1 20751 19564
intro 20752
mp 20749 20750 20753
= 19600 9
inj 25 8
law 20756
+ 127 6
= 20758 1
subst 20759 19321 9 19339 1901
= 1 20758
addS 17 1
law 20762
refl 20743
law 20764
subst 20761 20743 19600 20763 20765
subst 19603 20743 9 20760 20766
mp 20755 20757 20767
mp 36 1901 20768
intro 20769
intro 20770
gen 20771
mp 20747 20754 20772
gen 20773
gen 20774
mp 41 20742 20775
intro 20776
+ 127 18
= 20778 1
+ 7664 5
= 20780 1
+ 7632 1
+ 7754 1
= 20783 14857
spec 14112 17 14113
spec 20784 1 20785
= 20780 13
spec 7223 5 7224
refl 19
law 20789
subst 20787 18 7632 20788 20790
subst 20781 20782 31 20786 20791
= 1 20780
+ 7664 1
= 20794 14856
spec 9388 5 9389
spec 20795 1 20796
subst 20793 19 20 20797 20790
subst 20779 19 31 20792 20798
gen 20799
gen 20800
gen 20801
mp 35 20777 20802
intro 20803
+ 17 13
+ 150 17
= 1 20806
spec 9388 1 9389
spec 14111 5 20808
refl 26
law 20810
subst 20807 26 20805 20809 20811
= 20778 128
refl 20
law 20814
subst 20813 8 13 7654 20815
subst 20779 20805 26 20812 20816
subst 20781 20 26 20817 20797
gen 20818
gen 20819
gen 20820
mp 30 20804 20821
intro 20822
+ 18 208
+ 17 19321
= 20824 20825
imp 21 20826
all 20827
+ 8 0
+ 5 16641
= 20829 20830
ind 21
+ 18 0
= 20833 1
= 18 25
= 1 3002
refl 16641
law 20837
subst 20836 16641 1 16645 20838
refl 8
law 20840
subst 20835 1 16641 20839 20841
add0 8
law 20843
subst 20834 8 20830 20842 20844
mp 20831 20832 20845
+ 7664 6
= 20847 1
s 19
s 20780
= 20850 1
s 20
s 20778
= 20853 1
+ 17 9
+ 127 19334
= 20856 128
refl 20855
law 20858
subst 20857 9 19321 19342 20859
= 1 20856
addS 17 8
law 20862
subst 20861 20855 20852 20863 20859
subst 20854 20855 20825 20860 20864
= 20850 208
refl 20849
law 20867
subst 20866 19 20 1901 20868
subst 20851 20852 20825 20865 20869
addS 18 1
law 20871
subst 20848 20849 20825 20870 20872
intro 20873
gen 20874
mp 20828 20846 20875
gen 20876
gen 20877
mp 24 20823 20878
intro 20879
= 19321 16604
imp 14 20881
all 20882
= 16641 2
ind 14
= 1 7690
refl 2
law 20887
subst 20886 2 1 5701 20888
subst 20277 1 2 20889 16645
mp 20884 20885 20890
s 13
= 1 16607
spec 11 1 1901
spec 10 5 20894
subst 20893 16604 20892 20895 16657
= 19334 208
refl 9
law 20898
subst 20897 8 13 1901 20899
subst 19335 20892 16604 20896 20900
subst 19560 9 16604 20901 19339
intro 20902
gen 20903
mp 20883 20891 20904
gen 20905
mp 16 20880 20906
intro 20907
+ 6 208
s 19321
= 20909 20910
imp 10 20911
all 20912
+ 208 0
= 20914 16642
ind 10
+ 6 0
= 20917 1
subst 19505 1 16641 20839 19527
add0 208
law 20920
subst 20918 208 16642 20919 20921
mp 20915 20916 20922
+ 183 6
= 20924 1
s 7
s 16610
= 20927 1
s 9
s 19334
= 20930 208
refl 20929
law 20932
subst 20931 9 19321 19342 20933
= 20927 208
refl 20926
law 20936
subst 20935 7 9 1901 20937
subst 20928 20929 20910 20934 20938
addS 6 1
law 20940
subst 20925 20926 20910 20939 20941
intro 20942
gen 20943
mp 20913 20923 20944
gen 20945
mp 12 20908 20946
intro 20947
+ 0 208
= 20949 208
imp 3 20950
all 20951
+ 0 0
= 20953 0
ind 3
add0 0
law 20956
mp 20954 20955 20957
+ 0 6
= 20959 1
s 2
s 7690
= 20962 208
refl 20961
law 20964
subst 20963 2 1 1901 20965
addS 0 1
law 20967
subst 20960 20961 208 20966 20968
intro 20969
gen 20970
mp 20952 20958 20971
mp 4 20948 20972"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 15
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 10
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 11
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 3
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 15 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 10 result12
    (link Peanis.Theory.pa target part12.rest 11 result13
    (link Peanis.Theory.pa target part13.rest 3 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))) → (((n0 = n1) → ((n2 = n3) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((n2 = 0) → False) → (((n3 = 0) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (n4 = n5))))) → ((n0 = n1) ∧ (n2 = n3))))))))))) :=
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
