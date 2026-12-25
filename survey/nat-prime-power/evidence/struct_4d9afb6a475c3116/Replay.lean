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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
v n1
* 11 3
v n4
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
* 5 3
= 27 11
imp 28 7
all 29
imp 30 7
imp 31 7
* 1 11
s 33
= 4 34
imp 35 7
all 36
imp 37 7
v n2
* 3 34
+ 40 1
= 39 41
imp 42 7
all 43
imp 44 7
imp 45 7
imp 38 46
imp 47 7
s 39
+ 49 3
v n7
= 50 51
imp 52 7
all 53
imp 54 7
s 11
+ 56 3
* 49 5
s 58
= 57 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 11
= 13 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
v n8
* 11 73
s 74
+ 75 3
s 49
* 77 5
s 78
= 76 79
imp 80 7
all 81
imp 82 7
* 3 79
+ 84 74
= 13 85
imp 86 7
all 87
imp 88 7
imp 89 7
imp 83 90
imp 91 7
imp 72 92
imp 55 93
all 94
all 95
s 5
+ 97 3
v n5
s 99
* 100 11
s 101
= 98 102
imp 103 7
all 104
imp 105 7
* 3 102
+ 107 5
= 39 108
imp 109 7
all 110
imp 111 7
imp 112 7
imp 106 113
imp 114 7
imp 115 7
imp 96 116
imp 117 7
imp 118 7
imp 48 119
imp 120 7
imp 121 7
all 122
imp 123 7
imp 124 7
all 125
imp 126 7
= 12 5
imp 128 7
all 129
imp 130 7
= 12 39
imp 132 7
all 133
imp 134 7
imp 135 18
imp 131 136
all 137
imp 127 138
all 139
imp 32 140
imp 26 141
all 142
all 143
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
imp 188 123
all 246
all 247
s 51
+ 249 1
= 250 5
imp 251 89
all 252
imp 253 89
= 59 17
imp 255 89
all 256
imp 257 89
= 1 51
imp 259 89
= 1 5
imp 260 261
imp 258 262
all 263
imp 264 89
imp 254 265
imp 266 89
imp 267 89
imp 261 89
imp 269 89
imp 260 270
imp 271 89
imp 272 89
imp 258 273
imp 274 89
imp 275 89
all 276
imp 277 89
imp 268 278
imp 254 279
all 280
= 48 5
imp 282 89
all 283
imp 284 89
imp 285 206
all 286
= 70 5
imp 288 89
all 289
imp 290 89
= 5 0
imp 292 89
imp 207 293
imp 291 294
all 295
all 296
+ 51 1
= 298 5
imp 299 89
all 300
imp 301 89
= 25 69
imp 303 89
all 304
imp 305 89
imp 302 306
all 307
all 308
imp 207 123
imp 291 310
all 311
all 312
= 7 17
imp 314 89
all 315
imp 316 89
imp 317 89
imp 254 318
imp 319 89
imp 320 89
imp 258 321
imp 322 89
imp 323 89
all 324
imp 325 89
imp 268 326
imp 254 327
all 328
* 127 1
= 330 17
imp 331 89
all 332
imp 333 89
= 330 5
imp 335 89
all 336
imp 337 89
imp 291 338
imp 334 339
all 340
all 341
all 342
* 0 0
+ 344 1
= 345 0
imp 346 89
all 347
imp 348 89
* 51 51
= 298 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 215 317
all 358
all 359
imp 201 89
imp 361 219
all 362
all 363
* 5 5
s 365
+ 366 1
* 6 6
= 367 368
imp 369 89
all 370
imp 371 89
all 372
+ 365 1
= 374 365
imp 375 89
all 376
imp 377 89
imp 372 89
imp 378 379
imp 380 89
all 381
= 374 17
imp 383 89
all 384
imp 385 89
= 184 368
imp 387 89
all 388
imp 389 89
imp 390 89
imp 386 391
imp 392 89
s 127
= 374 394
imp 395 89
all 396
imp 397 89
s 394
+ 399 1
= 400 368
imp 401 89
all 402
imp 403 89
imp 404 89
imp 398 405
imp 406 89
imp 407 89
all 408
imp 409 89
imp 393 410
all 411
all 412
imp 393 89
all 414
imp 415 89
all 416
= 5 51
imp 418 89
imp 202 268
imp 419 420
imp 291 421
all 422
all 423
= 250 17
imp 425 89
all 426
imp 427 89
imp 201 268
imp 428 429
imp 291 430
all 431
all 432
s 142
+ 434 1
= 435 127
imp 436 89
all 437
imp 438 89
= 298 17
imp 440 89
all 441
imp 442 89
s 161
+ 444 1
= 445 163
imp 446 89
all 447
imp 448 89
imp 123 449
imp 443 450
imp 439 451
all 452
all 453
all 454
all 455
= 7 365
imp 457 89
all 458
imp 459 89
imp 254 460
all 461
imp 393 317
imp 428 463
all 464
all 465
all 463
imp 254 467
all 468
* 17 17
+ 470 1
= 471 127
imp 472 89
all 473
imp 474 89
= 374 127
imp 476 89
all 477
imp 478 89
+ 394 1
= 480 368
imp 481 89
all 482
imp 483 89
imp 484 89
imp 479 485
imp 486 89
imp 487 123
imp 475 488
all 489
all 490
all 491
all 488
imp 258 89
imp 493 494
imp 254 495
all 496
imp 497 89
imp 254 498
imp 499 89
imp 267 500
imp 500 267
imp 502 89
imp 501 503
imp 504 89
all 505
= 59 127
imp 507 89
all 508
imp 509 89
imp 510 89
imp 219 511
imp 254 512
all 513
= 1 17
imp 260 515
imp 510 516
all 517
imp 518 89
imp 428 519
imp 520 89
imp 514 521
imp 390 522
imp 428 523
all 524
all 525
= 250 249
imp 527 89
all 528
imp 529 89
= 59 249
imp 531 89
all 532
imp 533 89
= 1 249
imp 260 535
imp 534 536
all 537
imp 538 89
imp 530 539
imp 540 89
imp 267 494
imp 542 89
imp 543 89
all 544
imp 545 89
imp 260 546
all 547
imp 510 494
imp 267 549
all 550
imp 258 259
imp 510 552
all 553
imp 551 554
all 555
all 556
imp 291 119
imp 119 291
imp 559 89
imp 558 560
imp 561 89
imp 267 562
imp 521 563
all 564
all 565
imp 258 119
imp 291 567
all 568
all 569
= 59 51
imp 571 89
all 572
imp 573 89
imp 574 259
all 575
imp 574 89
imp 267 577
all 578
v n5
s 580
= 435 581
imp 582 89
all 583
imp 584 89
* 434 5
+ 586 127
= 587 580
* 434 1
+ 589 17
= 590 580
imp 591 219
imp 588 592
imp 585 593
all 594
all 595
all 596
all 597
all 598
all 599
= 184 394
imp 601 89
all 602
imp 603 89
* 394 1
+ 605 17
= 606 142
imp 607 89
all 608
imp 609 89
imp 610 89
imp 604 611
imp 612 89
= 7 394
imp 614 89
all 615
imp 616 89
+ 605 5
= 618 142
imp 619 89
all 620
imp 621 89
imp 622 89
imp 617 623
imp 624 89
imp 625 119
imp 613 626
all 627
all 628
all 629
all 630
* 183 127
s 632
= 7 633
imp 634 89
all 635
imp 636 89
* 1 633
+ 638 5
= 142 639
imp 640 89
all 641
imp 642 89
imp 643 89
imp 637 644
imp 645 89
* 633 1
+ 647 5
= 648 142
imp 649 89
all 650
imp 651 89
imp 652 89
imp 637 653
imp 654 89
imp 646 655
all 656
all 657
all 658
all 659
* 394 142
s 661
= 184 662
imp 663 89
all 664
imp 665 89
* 1 662
+ 667 17
= 580 668
imp 669 89
all 670
imp 671 89
imp 672 89
imp 666 673
imp 674 89
= 7 662
imp 676 89
all 677
imp 678 89
+ 667 5
= 580 680
imp 681 89
all 682
imp 683 89
imp 684 89
imp 679 685
imp 686 89
imp 687 119
imp 675 688
all 689
all 690
all 691
all 692
all 693
* 51 5
s 695
= 250 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 51
= 17 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
= 184 0
imp 710 89
all 711
imp 712 89
v n6
* 5 714
s 715
+ 716 1
s 183
* 718 127
s 719
= 717 720
imp 721 89
all 722
imp 723 89
* 1 720
+ 725 715
= 142 726
imp 727 89
all 728
imp 729 89
imp 730 89
imp 724 731
imp 732 89
imp 646 733
imp 713 734
all 735
all 736
= 480 696
imp 738 89
all 739
imp 740 89
+ 701 127
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 741 747
imp 748 89
imp 749 89
imp 737 750
imp 751 89
imp 752 89
imp 709 753
imp 754 89
imp 755 89
all 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 259
all 762
all 763
= 298 6
imp 765 89
all 766
imp 767 89
all 768
= 618 17
imp 770 89
all 771
imp 772 89
imp 773 89
imp 617 774
imp 775 89
imp 776 89
all 777
imp 778 89
all 779
all 780
imp 655 646
all 782
all 783
all 784
all 785
imp 646 89
all 787
imp 788 89
all 789
all 790
all 791
s 714
= 184 793
imp 794 89
all 795
imp 796 89
v n7
* 5 798
s 799
+ 800 1
= 801 720
imp 802 89
all 803
imp 804 89
+ 725 799
= 142 806
imp 807 89
all 808
imp 809 89
imp 810 89
imp 805 811
imp 812 89
imp 646 813
imp 797 814
all 815
all 816
s 434
* 818 5
s 819
= 480 820
imp 821 89
all 822
imp 823 89
* 1 820
+ 825 127
= 17 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
imp 833 89
imp 817 834
imp 835 89
imp 836 89
imp 709 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
= 184 798
imp 846 89
all 847
imp 848 89
v n8
* 5 850
s 851
+ 852 1
= 853 720
imp 854 89
all 855
imp 856 89
+ 725 851
= 142 858
imp 859 89
all 860
imp 861 89
imp 862 89
imp 857 863
imp 864 89
imp 646 865
imp 849 866
all 867
all 868
* 581 5
s 870
= 480 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 127
= 17 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 89
imp 869 885
imp 886 89
imp 887 89
imp 709 888
imp 889 89
imp 890 89
all 891
imp 892 89
imp 893 89
all 894
imp 895 89
* 1 127
= 5 897
imp 898 89
imp 896 899
imp 900 89
imp 901 89
all 902
imp 903 89
imp 845 904
all 905
all 906
all 907
imp 231 89
all 909
imp 910 89
imp 911 206
all 912
imp 258 258
imp 102 914
all 915
imp 916 89
imp 92 917
imp 918 89
imp 919 89
imp 102 920
imp 921 89
all 922
imp 302 212
all 924
= 7 127
imp 926 89
all 927
imp 928 89
+ 69 1
= 930 127
imp 931 89
imp 929 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 302 940
all 941
all 942
= 17 0
= 1 127
imp 944 945
= 298 127
imp 947 89
all 948
imp 949 89
+ 330 5
= 951 142
imp 952 89
all 953
imp 954 89
imp 955 89
imp 929 956
imp 957 89
imp 950 958
imp 959 89
imp 946 960
imp 961 89
imp 934 962
all 963
all 964
all 965
all 966
imp 292 515
+ 70 5
= 969 127
imp 970 89
all 971
imp 972 89
imp 973 89
imp 317 974
imp 975 89
imp 443 976
imp 977 89
imp 968 978
imp 979 89
imp 980 89
all 981
imp 982 89
all 983
all 984
= 59 142
imp 986 89
all 987
imp 988 89
imp 510 258
imp 989 990
all 991
imp 992 89
imp 258 993
imp 994 89
imp 995 89
imp 510 996
imp 997 89
imp 989 258
imp 510 999
all 1000
imp 1001 89
imp 510 1002
imp 1003 89
imp 1004 89
imp 258 1005
imp 1006 89
imp 998 1007
all 1008
all 1009
all 1010
= 330 18
imp 1012 89
all 1013
imp 1014 89
imp 1015 338
imp 334 1016
all 1017
all 1018
all 1019
imp 1015 334
imp 338 1021
all 1022
all 1023
all 1024
+ 17 163
+ 0 330
= 1026 1027
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
imp 1034 291
all 1035
all 1036
* 580 5
+ 142 1038
* 580 1
+ 127 1040
= 1039 1041
imp 1042 89
all 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
+ 127 1038
+ 17 1040
= 1049 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
= 1039 1050
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 1057 1064
imp 1048 1065
all 1066
all 1067
all 1068
all 1069
* 142 5
+ 127 1071
* 142 1
+ 17 1073
= 1072 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
+ 17 1071
+ 127 1073
= 1082 1083
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1081 1090
all 1091
all 1092
all 1093
= 1073 127
imp 1095 89
all 1096
imp 1097 89
imp 1081 1057
imp 1098 1099
all 1100
all 1101
all 1102
all 1103
imp 291 1034
all 1105
all 1106
= 59 580
imp 1108 89
all 1109
imp 1110 89
imp 1111 258
imp 989 1112
all 1113
imp 1114 89
imp 989 1115
imp 1116 89
imp 1117 89
imp 510 1118
imp 1119 89
imp 510 1112
all 1121
imp 1122 89
imp 989 1123
imp 1124 89
imp 1125 89
imp 258 1126
imp 1127 89
imp 1120 1128
imp 1048 1129
all 1130
all 1131
all 1132
all 1133
imp 944 292
= 7 142
imp 1136 89
all 1137
imp 1138 89
* 127 17
+ 1140 1
= 1141 142
imp 1142 89
imp 1139 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 950 1148
imp 1149 89
imp 1135 1150
imp 1151 89
imp 934 1152
all 1153
all 1154
all 1155
all 1156
imp 292 206
imp 443 937
imp 1159 89
imp 1158 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
all 1165
all 1166
= 480 580
imp 1168 89
all 1169
imp 1170 89
* 142 127
+ 1172 17
= 1173 580
imp 1174 89
imp 1171 1175
imp 1176 89
= 7 580
imp 1178 89
all 1179
imp 1180 89
+ 1071 1
= 1182 580
imp 1183 89
imp 1181 1184
imp 1185 89
= 127 5
= 17 1
imp 1188 89
imp 1187 1189
imp 1190 89
imp 1186 1191
imp 1177 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
imp 962 934
imp 1152 1200
imp 950 1201
all 1202
all 1203
all 1204
all 1205
imp 962 931
imp 1152 1207
all 1208
all 1209
all 1210
all 1211
+ 142 330
= 1026 1213
imp 1214 89
all 1215
imp 1216 89
imp 1217 89
all 1218
imp 1219 89
imp 980 1220
all 1221
all 1222
all 1223
= 127 0
= 5 17
imp 1225 1226
= 298 142
imp 1228 89
all 1229
imp 1230 89
= 184 142
imp 1232 89
all 1233
imp 1234 89
+ 1073 17
= 1236 127
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
imp 1235 1241
imp 1242 89
imp 1231 1243
imp 1244 89
imp 1227 1245
imp 1246 89
imp 1111 999
all 1248
imp 1249 89
imp 510 1250
imp 1251 89
imp 1252 89
imp 989 1253
imp 1254 89
imp 1128 1255
imp 1247 1256
all 1257
all 1258
all 1259
all 1260
= 25 127
imp 1262 89
all 1263
imp 1264 89
imp 998 89
all 1266
imp 1267 89
imp 1265 1268
all 1269
all 1270
all 1271
all 1268
all 1273
* 1140 1
= 1275 163
imp 1276 89
all 1277
imp 1278 89
imp 291 1279
all 1280
all 1281
all 1282
imp 944 89
imp 1279 291
imp 1284 1285
all 1286
all 1287
all 1288
= 330 580
imp 1290 89
all 1291
imp 1292 89
= 330 142
imp 1294 89
all 1295
imp 1296 89
= 59 714
imp 1298 89
all 1299
imp 1300 89
imp 1111 989
imp 1301 1302
all 1303
imp 1304 89
imp 1297 1305
imp 1306 89
imp 1307 89
imp 1293 1308
imp 1309 89
* 17 580
= 59 1311
imp 1312 89
all 1313
imp 1314 89
* 17 142
= 59 1316
imp 1317 89
all 1318
imp 1319 89
* 17 127
= 59 1321
imp 1322 89
all 1323
imp 1324 89
imp 1320 1325
imp 1315 1326
imp 1310 1327
all 1328
all 1329
all 1330
all 1331
all 1332
all 559
all 1334
= 55 17
imp 1336 89
all 1337
imp 1338 89
imp 258 574
imp 510 1340
all 1341
imp 1342 89
imp 97 1343
imp 1344 89
imp 1345 89
imp 1339 1346
imp 1347 89
imp 554 1348
all 1349
all 1350
= 330 69
imp 1352 89
all 1353
imp 1354 89
imp 334 1355
all 1356
all 1357
all 1358
imp 510 259
imp 258 1360
all 1361
= 59 1140
imp 1363 89
all 1364
imp 1365 89
imp 1366 510
imp 510 1366
imp 1368 89
imp 1367 1369
imp 1370 89
imp 1362 1371
all 1372
all 1373
all 1374
imp 989 259
imp 258 1376
all 1377
imp 1366 258
imp 258 1366
imp 1380 89
imp 1379 1381
imp 1382 89
imp 1378 1383
all 1384
all 1385
all 1386
= 250 127
imp 1388 89
all 1389
imp 1390 89
imp 260 945
imp 989 1392
all 1393
imp 1394 89
imp 1391 1395
imp 1396 89
imp 334 89
imp 1398 338
imp 1355 1399
imp 1399 1355
imp 1401 89
imp 1400 1402
imp 1403 89
imp 1397 1404
all 1405
all 1406
all 1407
= 184 714
imp 1409 89
all 1410
imp 1411 89
imp 1412 814
all 1413
all 1414
s 586
= 480 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 127
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 89
imp 1415 1430
imp 1431 89
imp 1432 89
imp 709 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
= 1073 5
imp 1442 89
all 1443
imp 1444 89
imp 1445 1098
imp 1441 1446
all 1447
all 1448
imp 521 1449
all 1450
all 1451
imp 989 494
imp 267 1453
all 1454
imp 989 552
all 1456
imp 1455 1457
hyp
spec 556 5 1459
spec 1458 1 1460
= 1040 127
imp 1462 89
all 1463
imp 1464 89
= 1 142
imp 1111 1466
imp 1466 1111
imp 1468 89
imp 1467 1469
= 250 580
imp 1471 89
all 1472
imp 1473 89
= 1 580
imp 260 1475
imp 1301 1476
all 1477
imp 1478 89
imp 1474 1479
imp 1480 89
spec 565 1 1459
spec 564 142 1482
mp 267 1483 1459
mp 1481 1484 1459
mp 1467 1459 1459
intro 1486
intro 1487
mp 1470 1485 1488
intro 1489
dne 1490
= 184 850
imp 1492 89
all 1493
imp 1494 89
v n9
* 5 1496
s 1497
+ 1498 1
= 1499 720
imp 1500 89
all 1501
imp 1502 89
+ 725 1497
= 142 1504
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
imp 1503 1509
imp 1510 89
imp 646 1511
imp 1495 1512
all 1513
all 1514
* 793 5
s 1516
= 435 1517
imp 1518 89
all 1519
imp 1520 89
* 1 1517
+ 1522 142
= 17 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1521 1528
imp 1529 89
imp 1530 89
imp 1515 1531
imp 1532 89
imp 1533 89
imp 709 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
= 184 1496
imp 1543 89
all 1544
imp 1545 89
v n10
* 5 1547
s 1548
+ 1549 1
= 1550 720
imp 1551 89
all 1552
imp 1553 89
+ 725 1548
= 142 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1554 1560
imp 1561 89
imp 646 1562
imp 1546 1563
all 1564
all 1565
s 798
* 1567 5
s 1568
= 480 1569
imp 1570 89
all 1571
imp 1572 89
* 1 1569
+ 1574 127
= 17 1575
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 1573 1580
imp 1581 89
imp 1582 89
imp 1566 1583
imp 1584 89
imp 1585 89
imp 709 1586
imp 1587 89
imp 1588 89
all 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
= 70 714
imp 1595 89
all 1596
imp 1597 89
imp 291 1598
imp 1594 1599
v n11
* 5 1601
s 1602
+ 1603 1
= 1604 720
imp 1605 89
all 1606
imp 1607 89
+ 725 1602
= 142 1609
imp 1610 89
all 1611
imp 1612 89
imp 1613 89
imp 1608 1614
imp 1615 89
imp 646 1616
imp 1412 1617
all 1618
all 1619
imp 1620 1430
imp 1621 89
imp 1622 89
imp 709 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
= 330 798
imp 1632 89
all 1633
imp 1634 89
imp 338 1635
imp 1631 1636
all 1637
spec 1451 1 1459
spec 1450 142 1639
mp 267 1640 1459
spec 1638 127 1641
spec 1600 5 1642
mp 1542 1643 1459
mp 258 1644 1459
mp 1111 1491 1645
subst 989 1 142 1646 1459
mp 1465 1459 1647
intro 1648
intro 1649
intro 1650
gen 1651
mp 551 1461 1652
intro 1653
gen 1654
intro 1655
intro 1656
gen 1657
gen 1658
gen 1659
intro 1660
imp 845 1446
all 1662
imp 1448 1663
all 1664
imp 338 334
imp 761 1666
all 1667
ind 1448
= 330 51
imp 1670 89
all 1671
imp 1672 89
spec 578 17 1459
mp 1397 1674 1459
imp 713 814
all 1676
all 1677
imp 1678 750
imp 1679 89
imp 1680 89
imp 709 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
all 1687
imp 1688 89
imp 1689 259
spec 763 5 1459
spec 1690 1 1691
mp 761 1692 1459
subst 1445 1 51 1693 1459
mp 1673 1675 1694
intro 1695
dne 1696
intro 1697
intro 1698
gen 1699
mp 1668 1669 1700
= 184 1567
imp 1702 89
all 1703
imp 1704 89
imp 1705 866
all 1706
all 1707
s 581
* 1709 5
s 1710
= 480 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 127
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1708 1725
imp 1726 89
imp 1727 89
imp 709 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
= 480 1517
imp 1737 89
all 1738
imp 1739 89
+ 1522 127
= 17 1741
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
imp 1740 1746
imp 1747 89
imp 1748 89
imp 1515 1749
imp 1750 89
imp 1751 89
imp 709 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
* 1 142
= 5 1761
imp 1762 89
imp 1760 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1736 1768
imp 797 1512
all 1770
all 1771
imp 1772 834
imp 1773 89
imp 1774 89
imp 709 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 849 1563
all 1784
all 1785
imp 1786 885
imp 1787 89
imp 1788 89
imp 709 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
* 1 580
= 5 1798
imp 1799 89
imp 1797 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1783 1805
all 1806
spec 907 17 1459
spec 1807 5 1808
spec 1769 1 1809
mp 845 1810 1459
= 1040 142
imp 1812 89
all 1813
imp 1814 89
= 1040 5
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
* 5 142
= 1040 1821
imp 1822 89
all 1823
imp 1824 89
imp 1820 1815
imp 1825 1826
imp 1826 1825
imp 1828 89
imp 1827 1829
= 250 714
imp 1831 89
all 1832
imp 1833 89
= 59 798
imp 1835 89
all 1836
imp 1837 89
= 1 714
imp 260 1839
imp 1838 1840
all 1841
imp 1842 89
imp 1834 1843
imp 1844 89
* 714 1
= 1846 69
imp 1847 89
all 1848
imp 1849 89
= 1846 17
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
= 1846 5
imp 1856 89
all 1857
imp 1858 89
imp 1855 1859
imp 1850 1860
imp 1860 1850
imp 1862 89
imp 1861 1863
imp 1864 89
imp 1845 1865
= 250 798
imp 1867 89
all 1868
imp 1869 89
= 59 850
imp 1871 89
all 1872
imp 1873 89
= 1 798
imp 260 1875
imp 1874 1876
all 1877
imp 1878 89
imp 1870 1879
imp 1880 89
* 798 1
= 1882 69
imp 1883 89
all 1884
imp 1885 89
= 1882 17
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
= 1882 5
imp 1892 89
all 1893
imp 1894 89
imp 1891 1895
imp 1886 1896
imp 1896 1886
imp 1898 89
imp 1897 1899
imp 1900 89
imp 1881 1901
all 1902
spec 1407 142 1459
spec 1903 1 1904
spec 1866 127 1905
mp 1481 1906 1459
mp 1827 1459 1459
intro 1908
intro 1909
mp 1830 1907 1910
intro 1911
dne 1912
subst 1859 5 897 1459 1459
mp 1825 1913 1914
mp 1820 1915 1459
mp 1815 1459 1916
intro 1917
= 1846 580
imp 1919 89
all 1920
imp 1921 89
imp 1859 1922
imp 1760 1923
spec 1924 1 1459
mp 896 1925 1459
mp 1819 1926 1459
mp 1815 1459 1927
intro 1928
mp 1820 1918 1929
intro 1930
dne 1931
intro 1932
mp 898 1459 1459
intro 1934
intro 1935
mp 900 1459 1936
intro 1937
dne 1938
mp 898 1933 1939
intro 1940
mp 896 1459 1459
intro 1942
intro 1943
mp 900 1459 1944
intro 1945
dne 1946
mp 896 1941 1947
intro 1948
mp 901 1949 1459
mp 1815 1459 1950
intro 1951
gen 1952
mp 903 1811 1953
intro 1954
dne 1955
intro 1956
intro 1957
gen 1958
intro 1959
gen 1960
mp 1665 1701 1961
intro 1962
gen 1963
gen 1964
mp 1452 1661 1965
intro 1966
imp 1355 338
imp 338 1355
imp 1969 89
imp 1968 1970
imp 989 1360
all 1972
imp 1111 259
imp 258 1974
all 1975
= 59 161
imp 1977 89
all 1978
imp 1979 89
imp 1980 258
imp 258 1980
imp 1982 89
imp 1981 1983
imp 1984 89
imp 1976 1985
all 1986
spec 1386 5 1459
spec 1987 1 1988
spec 1384 17 1989
imp 260 1466
imp 1111 1991
= 250 142
imp 1993 89
all 1994
imp 1995 89
all 1992
imp 1997 89
imp 1996 1998
mp 1997 1459 1459
intro 2000
intro 2001
mp 1999 1459 2002
intro 2003
dne 2004
spec 1992 1 2005
mp 989 2006 1459
mp 260 2007 1459
subst 989 1 127 2008 1459
mp 1098 1459 2009
intro 2010
dne 2011
intro 2012
intro 2013
gen 2014
mp 1973 1990 2015
mp 1968 1459 1459
intro 2017
intro 2018
mp 1971 2016 2019
intro 2020
dne 2021
mp 1355 2022 1459
intro 2023
intro 2024
mp 1400 1459 2025
= 1 69
* 1 17
= 70 2028
spec 66 5 1459
spec 2029 1 2030
refl 59
law 2032
subst 2027 59 64 2031 2033
= 1073 17
imp 2035 89
all 2036
imp 2037 89
= 1073 69
imp 2039 89
all 2040
imp 2041 89
imp 2038 2042
= 1040 17
imp 2044 89
all 2045
imp 2046 89
= 1040 69
imp 2048 89
all 2049
imp 2050 89
imp 2047 2051
all 2052
spec 1358 17 1459
spec 2053 1 2054
spec 2043 5 2055
mp 1398 1459 1459
mp 338 2056 2057
subst 1445 64 59 2034 2058
mp 1355 1459 2059
intro 2060
= 1073 163
imp 2062 89
all 2063
imp 2064 89
imp 1098 2065
spec 2053 5 2054
spec 2066 1 2067
mp 334 2068 1459
mp 1355 1459 2069
intro 2070
mp 1398 2061 2071
intro 2072
dne 2073
intro 2074
mp 1401 2026 2075
intro 2076
intro 2077
gen 2078
gen 2079
gen 2080
mp 1408 1967 2081
intro 2082
imp 1325 258
imp 258 1325
imp 2085 89
imp 2084 2086
* 127 142
= 59 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 510
imp 510 2092
imp 2094 89
imp 2093 2095
imp 2096 89
imp 1976 2097
imp 1980 989
imp 989 1980
imp 2100 89
imp 2099 2101
imp 2102 89
imp 1362 2103
all 2104
spec 1374 5 1459
spec 2105 17 2106
spec 2098 1 2107
mp 1378 2108 1459
mp 2084 1459 1459
intro 2110
intro 2111
mp 2087 2109 2112
intro 2113
dne 2114
* 5 17
= 330 897
spec 66 17 1459
spec 2117 5 2118
subst 291 69 2116 2119 1459
mp 1325 2115 2120
intro 2121
mp 1379 1459 2122
= 1 1140
refl 69
law 2125
subst 2124 69 2116 2119 2126
= 70 127
imp 2128 89
all 2129
imp 2130 89
= 70 163
imp 2132 89
all 2133
imp 2134 89
imp 2131 2135
spec 1358 1 1459
spec 1357 5 2137
spec 2136 17 2138
mp 258 2139 1459
subst 291 2116 69 2127 2140
intro 2141
mp 1380 2123 2142
intro 2143
intro 2144
gen 2145
gen 2146
gen 2147
mp 1387 2083 2148
intro 2149
* 17 51
spec 53 17 1459
= 59 163
imp 2153 89
all 2154
imp 2155 89
imp 510 574
imp 258 2157
all 2158
imp 2159 89
imp 1339 2160
imp 2161 89
imp 2162 89
imp 97 2163
imp 2164 89
= 55 127
imp 2166 89
all 2167
imp 2168 89
imp 989 574
imp 510 2170
all 2171
imp 2172 89
imp 2169 2173
imp 2174 89
imp 2175 89
imp 1339 2176
imp 2177 89
= 59 1172
imp 2179 89
all 2180
imp 2181 89
* 142 51
= 59 2183
imp 2184 89
all 2185
imp 2186 89
imp 2182 2187
imp 1980 2188
imp 2178 2189
= 55 142
imp 2191 89
all 2192
imp 2193 89
imp 1111 574
imp 989 2195
all 2196
imp 2197 89
imp 2194 2198
imp 2199 89
imp 2200 89
imp 2169 2201
imp 2202 89
= 59 2151
imp 2204 89
all 2205
imp 2206 89
imp 1320 2207
imp 1325 2208
imp 2203 2209
all 2210
imp 1301 989
imp 1111 2212
all 2213
imp 2214 89
imp 1293 2215
imp 2216 89
imp 2217 89
imp 1297 2218
imp 2219 89
imp 1315 1325
imp 1320 2221
imp 2220 2222
all 2223
all 2224
spec 1332 1 1459
spec 1331 5 2226
spec 2225 51 2227
spec 2211 17 2228
spec 2190 1 2229
spec 1350 1 1459
spec 1349 5 2231
mp 1362 2232 1459
mp 2165 2230 2233
= 2028 70
spec 2154 17 1459
= 1 163
spec 2117 1 2118
refl 70
law 2239
subst 2237 70 2028 2238 2240
mp 2235 2236 2241
intro 2242
mp 2156 2234 2243
mp 1366 2244 1459
subst 291 2151 17 2152 2245
intro 2246
mp 1367 1459 2247
= 70 142
imp 2249 89
all 2250
imp 2251 89
= 70 1071
imp 2253 89
all 2254
imp 2255 89
imp 2252 2256
spec 1357 17 2137
spec 2257 5 2258
mp 510 2259 1459
intro 2260
mp 1368 2248 2261
intro 2262
intro 2263
gen 2264
gen 2265
gen 2266
mp 1375 2150 2267
intro 2268
= 1073 1140
imp 2270 89
all 2271
imp 2272 89
* 127 64
= 2274 69
spec 2271 64 1459
* 142 2116
= 2277 1
* 330 5
* 1071 17
= 2280 2028
refl 2279
law 2282
subst 2281 330 17 1459 2283
= 1 2280
* 1071 1
* 142 59
= 2286 2287
* 1038 1
* 580 59
= 2289 2290
all 2291
spec 86 127 1459
spec 2292 1 2293
spec 2288 5 2294
subst 2285 2279 2274 2295 2283
subst 2278 2279 69 2284 2296
mp 2275 2276 2297
intro 2298
mp 2273 1459 2299
intro 2300
gen 2301
mp 333 1459 2302
intro 2303
dne 2304
intro 2305
gen 2306
gen 2307
gen 2308
mp 1359 2269 2309
intro 2310
spec 97 5 1459
mp 1339 1459 2312
spec 97 1 1459
mp 97 1459 2314
spec 1334 1 1459
spec 559 51 2316
spec 1972 1 1459
mp 510 2318 1459
mp 258 2319 1459
mp 259 2317 2320
intro 2321
intro 2322
gen 2323
mp 1342 2315 2324
intro 2325
mp 1345 2313 2326
intro 2327
intro 2328
gen 2329
gen 2330
mp 1351 2311 2331
intro 2332
spec 92 5 1459
subst 338 5 1 1459 2334
intro 2335
gen 2336
gen 2337
mp 1335 2333 2338
intro 2339
* 127 714
= 59 2341
imp 2342 89
all 2343
imp 2344 89
* 127 580
= 59 2346
imp 2347 89
all 2348
imp 2349 89
* 142 798
= 59 2351
imp 2352 89
all 2353
imp 2354 89
* 142 714
= 59 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 258
imp 2355 2361
all 2362
imp 2363 89
imp 2350 2364
imp 2365 89
imp 2366 89
imp 2345 2367
imp 2368 89
imp 2369 89
all 2370
* 580 850
= 59 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 990
all 2377
imp 2378 89
imp 258 2379
imp 2380 89
imp 2381 89
imp 2355 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
* 5 127
spec 1273 1821 1459
spec 2387 2388 2389
= 70 2088
imp 2391 89
all 2392
imp 2393 89
= 330 2346
imp 2395 89
all 2396
imp 2397 89
= 330 2341
imp 2399 89
all 2400
imp 2401 89
mp 2366 1459 1459
intro 2403
intro 2404
mp 2368 1459 2405
intro 2406
dne 2407
mp 2363 1459 1459
intro 2409
intro 2410
mp 2365 2408 2411
intro 2412
dne 2413
spec 2362 17 2414
= 1311 1311
spec 2400 580 1459
refl 1311
law 2418
mp 2416 2417 2419
intro 2420
mp 2402 2415 2421
= 1316 1316
spec 2396 142 1459
refl 1316
law 2425
mp 2423 2424 2426
intro 2427
mp 2398 2422 2428
* 142 580
= 330 2430
imp 2431 89
all 2432
imp 2433 89
= 70 2430
imp 2435 89
all 2436
imp 2437 89
imp 338 1445
imp 1098 2439
imp 291 1819
imp 2047 2441
all 2442
spec 342 17 1459
spec 2443 5 2444
spec 2440 2088 2445
= 330 2356
imp 2447 89
all 2448
imp 2449 89
= 330 2351
imp 2451 89
all 2452
imp 2453 89
* 580 798
= 59 2455
imp 2456 89
all 2457
imp 2458 89
imp 2459 510
imp 2376 2460
= 70 2356
imp 2462 89
all 2463
imp 2464 89
all 2461
imp 2466 89
imp 2465 2467
= 70 2351
imp 2469 89
all 2470
imp 2471 89
imp 2468 89
imp 2473 89
imp 2472 2474
mp 2473 1459 1459
intro 2476
intro 2477
mp 2475 1459 2478
intro 2479
dne 2480
mp 2466 1459 1459
intro 2482
intro 2483
mp 2468 2481 2484
intro 2485
dne 2486
spec 2461 17 2487
mp 2454 2488 1459
mp 2450 2489 1459
mp 334 2446 2490
* 580 714
= 59 2492
imp 2493 89
all 2494
imp 2495 89
* 580 17
* 2497 1
= 2498 1038
imp 2499 89
all 2500
imp 2501 89
imp 291 2502
* 714 17
* 2504 1
* 714 5
= 2505 2506
imp 2507 89
all 2508
imp 2509 89
imp 291 2510
all 2511
spec 1282 127 1459
spec 2512 1 2513
spec 2503 142 2514
imp 1838 1301
imp 1874 2516
= 1040 714
imp 2518 89
all 2519
imp 2520 89
all 2517
imp 2522 89
imp 2521 2523
= 1040 798
imp 2525 89
all 2526
imp 2527 89
imp 2524 89
imp 2529 89
imp 2528 2530
mp 2529 1459 1459
intro 2532
intro 2533
mp 2531 1459 2534
intro 2535
dne 2536
mp 2522 1459 1459
intro 2538
intro 2539
mp 2524 2537 2540
intro 2541
dne 2542
spec 2517 1 2543
= 2286 2351
imp 2545 89
all 2546
imp 2547 89
imp 1225 89
= 142 0
imp 2550 89
imp 2502 291
imp 2551 2552
= 580 0
imp 2554 89
imp 2510 291
imp 2555 2556
all 2557
spec 1288 127 1459
spec 2558 1 2559
spec 2553 714 2560
mp 2549 2561 1459
= 1 1071
refl 330
law 2564
subst 2563 330 5 1459 2565
mp 2472 1459 1459
intro 2567
intro 2568
mp 2475 1459 2569
intro 2570
dne 2571
subst 2376 5 330 2566 2572
mp 2548 2562 2573
mp 1838 2544 2574
= 2286 2356
imp 2576 89
all 2577
imp 2578 89
spec 2553 580 2560
mp 2549 2580 1459
mp 2465 1459 1459
intro 2582
intro 2583
mp 2468 2481 2584
intro 2585
dne 2586
subst 2459 5 330 2566 2587
mp 2579 2581 2588
mp 1301 2575 2589
mp 1111 2515 2590
subst 2496 330 5 1459 2591
mp 2438 2491 2592
mp 2434 1459 2593
intro 2594
gen 2595
mp 337 2429 2596
intro 2597
dne 2598
mp 2394 1459 2599
intro 2600
gen 2601
mp 2371 2390 2602
intro 2603
dne 2604
mp 1325 1459 2605
intro 2606
= 1 1321
= 897 0
refl 5
law 2610
subst 515 5 0 1459 2611
spec 49 17 1459
subst 2609 0 5 2612 2613
refl 2116
law 2615
subst 2608 2116 0 2614 2616
spec 102 1 1459
subst 291 0 2116 2617 2618
mp 1325 1459 2619
intro 2620
mp 293 2607 2621
intro 2622
dne 2623
intro 2624
intro 2625
intro 2626
gen 2627
gen 2628
gen 2629
gen 2630
gen 2631
mp 1333 2340 2632
intro 2633
spec 332 1 1459
= 142 208
imp 2636 89
all 2637
spec 213 127 1459
mp 2549 2639 1459
= 163 17
* 163 208
= 2642 235
* 161 208
* 127 208
= 2644 2645
= 161 127
imp 2646 2647
* 580 127
* 2649 208
= 2650 236
= 2649 5
imp 2651 2652
all 2653
spec 244 163 1459
spec 2654 17 2655
spec 2648 1 2656
* 161 1
= 2658 330
* 161 580
= 2660 1
* 1172 5
* 580 142
* 2663 17
= 2664 1
= 1040 1798
spec 66 142 1459
spec 2666 17 2667
subst 2665 161 1316 2668 1459
* 5 2088
= 1 2664
* 2088 5
* 2430 17
= 2673 1
* 127 1821
* 142 1311
= 2676 1
* 2388 142
* 1316 1
* 17 1073
= 2679 2680
* 163 1
* 127 59
= 2682 2683
all 2684
spec 86 5 1459
spec 2685 127 2686
spec 2681 142 2687
* 163 142
= 2660 1798
= 1073 1761
spec 66 127 1459
spec 2691 5 2692
refl 2689
law 2694
subst 2690 163 2388 2693 2695
= 1 2660
* 142 70
= 2658 2698
spec 2292 5 2293
spec 2699 142 2700
subst 2697 2689 2675 2701 2695
subst 2677 2689 2678 2696 2702
subst 2677 2678 2670 2688 2703
* 127 1071
* 142 2497
= 2706 1073
spec 2666 5 2667
refl 2705
law 2709
subst 2707 1071 1821 2708 2710
* 2430 1
* 142 1040
= 2712 2713
spec 2292 142 2293
spec 2714 5 2715
subst 2674 2705 2675 2711 2716
subst 2674 2675 2670 2704 2717
= 2664 2028
spec 2666 127 2667
refl 2662
law 2721
subst 2719 1172 2088 2720 2722
subst 2665 2672 2670 2718 2723
subst 2671 2662 2670 2724 2722
subst 2661 2678 2670 2688 2696
subst 2661 2670 2662 2725 2726
subst 2661 2662 1316 2669 2727
subst 2659 142 208 1459 2728
mp 2643 2657 2729
mp 2641 1459 2730
intro 2731
gen 2732
mp 2638 2640 2733
intro 2734
dne 2735
mp 288 2635 2736
intro 2737
mp 334 1459 2738
intro 2739
gen 2740
mp 1278 1459 2741
intro 2742
dne 2743
intro 2744
intro 2745
gen 2746
gen 2747
gen 2748
mp 1289 2634 2749
intro 2750
* 1172 1
= 2752 161
imp 2753 89
all 2754
imp 2755 89
spec 2754 1 1459
= 2662 1
* 127 70
* 142 163
= 2760 1073
refl 2759
law 2762
subst 2761 70 5 1459 2763
* 1 1321
= 1 2760
= 2760 1
* 127 2028
* 142 2388
= 2769 1
* 1 1140
* 5 1172
= 2772 59
spec 2691 17 2692
refl 2771
law 2775
subst 2773 1140 1321 2774 2776
* 897 17
* 1821 1
* 5 1073
= 2779 2780
spec 86 1 1459
spec 85 127 2782
spec 2781 17 2783
* 330 17
* 1071 127
= 2786 897
spec 2691 1 2692
refl 2785
law 2789
subst 2787 330 897 2788 2790
= 1 2786
spec 2288 17 2294
subst 2792 2785 2768 2793 2790
subst 2770 2785 2778 2791 2794
subst 2770 2778 2771 2784 2795
subst 2770 2771 2765 2777 2796
subst 2761 70 2028 2238 2763
subst 2767 2768 2765 2797 2798
subst 2766 2759 2765 2799 2763
* 1321 1
= 2672 1
* 17 897
= 2675 1
* 2028 127
* 2388 1
* 5 330
= 2806 2807
spec 85 17 2782
spec 2808 127 2809
* 70 127
= 2689 1761
refl 2811
law 2813
subst 2812 70 2028 2238 2814
= 1 2689
all 2288
spec 86 17 1459
spec 2817 1 2818
spec 2684 127 2819
subst 2816 2811 2803 2820 2814
subst 2804 2811 2805 2815 2821
subst 2804 2805 2765 2810 2822
* 17 330
= 2705 330
refl 2824
law 2826
subst 2825 330 897 2788 2827
* 2088 1
* 127 1073
= 2829 2830
spec 2817 127 2818
spec 2831 1 2832
subst 2802 2824 2803 2828 2833
subst 2802 2803 2765 2823 2834
= 2662 64
refl 1275
law 2837
subst 2836 1140 1321 2774 2838
subst 2758 2801 2765 2835 2839
subst 2758 2765 2759 2800 2840
subst 2758 2759 163 2764 2841
mp 1276 2757 2842
intro 2843
mp 2756 1459 2844
intro 2845
gen 2846
mp 290 1459 2847
intro 2848
dne 2849
intro 2850
gen 2851
gen 2852
gen 2853
mp 1283 2751 2854
intro 2855
= 25 17
imp 2857 89
all 2858
imp 2859 89
= 128 127
imp 2861 89
all 2862
imp 2863 89
imp 1111 990
all 2865
imp 2866 89
imp 258 2867
imp 2868 89
imp 2869 89
imp 989 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2864 2875
= 25 142
imp 2877 89
all 2878
imp 2879 89
imp 2880 1268
all 2881
spec 1271 5 1459
spec 2882 5 2883
spec 2876 1 2884
spec 107 5 1459
mp 2860 2885 2886
gen 2887
gen 2888
mp 1274 2856 2889
intro 2890
= 25 394
imp 2892 89
all 2893
imp 2894 89
imp 2895 1268
all 2896
all 2897
imp 1271 2898
all 2899
= 25 0
imp 2901 89
all 2902
imp 2903 89
imp 2904 1268
all 2905
all 2906
ind 1271
imp 510 914
all 2909
imp 2910 89
imp 92 2911
imp 2912 89
imp 2913 89
imp 258 2914
imp 2915 89
spec 1266 1 1459
= 70 17
imp 2918 89
all 2919
imp 2920 89
imp 510 510
imp 258 2922
all 2923
imp 2924 89
imp 2921 2925
imp 2926 89
imp 2927 89
imp 291 2928
imp 2929 89
spec 912 5 1459
mp 2904 2931 1459
subst 515 5 0 2932 2611
spec 922 1 1459
subst 2930 0 5 2933 2934
mp 2916 2917 2935
intro 2936
intro 2937
gen 2938
gen 2939
mp 2907 2908 2940
imp 944 261
= 951 17
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 929 2947
imp 2948 89
imp 950 2949
imp 2950 89
imp 2942 2951
imp 2952 89
imp 2953 89
all 2954
spec 984 1 1459
spec 983 5 2956
imp 1255 89
all 2958
imp 2959 89
imp 1128 89
all 2961
= 8 142
imp 2963 89
all 2964
imp 2965 89
= 25 580
imp 2967 89
all 2968
imp 2969 89
imp 2970 1268
= 25 714
imp 2972 89
all 2973
imp 2974 89
imp 2975 1268
all 2976
spec 2977 1 1459
spec 2971 17 2978
= 7 434
imp 2980 89
all 2981
imp 2982 89
spec 247 1 1459
spec 246 127 2984
= 128 434
imp 2986 89
all 2987
imp 2988 89
= 143 5
imp 2990 89
all 2991
imp 2992 89
imp 2993 201
imp 1235 2994
= 480 17
imp 2996 89
all 2997
imp 2998 89
= 480 5
imp 3000 89
all 3001
imp 3002 89
imp 123 3003
imp 2999 3004
all 3005
spec 140 208 1459
spec 3006 17 3007
spec 2995 394 3008
mp 2950 1459 1459
intro 3010
intro 3011
mp 2952 1459 3012
intro 3013
dne 3014
= 0 17
imp 3016 89
= 2 127
imp 3018 89
all 3019
imp 3020 89
= 0 1
imp 3022 89
imp 3023 302
imp 112 3024
spec 225 0 1459
spec 3025 17 3026
spec 112 17 1459
mp 3021 3027 3028
refl 0
law 3030
subst 206 0 17 1459 3031
mp 944 1459 3032
intro 3033
mp 3017 3029 3034
mp 950 3015 3035
mp 929 1459 1459
intro 3037
intro 3038
mp 2948 3036 3039
intro 3040
dne 3041
mp 929 3009 3042
mp 2989 3043 1459
mp 2983 2985 3044
mp 2966 2979 3045
imp 1301 1112
all 3047
imp 3048 89
imp 989 3049
imp 3050 89
imp 3051 89
imp 1111 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
spec 3055 1 1459
= 17 127
imp 2550 3059
= 298 580
imp 3061 89
all 3062
imp 3063 89
+ 1040 127
= 3065 142
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 1171 3070
imp 3071 89
imp 3064 3072
imp 3073 89
imp 3060 3074
imp 3075 89
imp 1301 258
imp 989 3077
all 3078
imp 3079 89
imp 1111 3080
imp 3081 89
imp 3082 89
imp 510 3083
imp 3084 89
imp 3085 3054
imp 3076 3086
= 5 142
imp 2554 3088
= 298 714
imp 3090 89
all 3091
imp 3092 89
+ 1846 17
= 3094 580
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 1412 3099
imp 3100 89
imp 3093 3101
imp 3102 89
imp 3089 3103
imp 3104 89
imp 1838 258
imp 510 3106
all 3107
imp 3108 89
imp 1301 3109
imp 3110 89
imp 3111 89
imp 258 3112
imp 3113 89
imp 1838 3077
all 3115
imp 3116 89
imp 1111 3117
imp 3118 89
imp 3119 89
imp 1301 3120
imp 3121 89
imp 3114 3122
imp 3105 3123
all 3124
= 714 0
imp 3126 1226
= 298 798
imp 3128 89
all 3129
imp 3130 89
+ 1882 17
= 3132 127
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
imp 849 3137
imp 3138 89
imp 3131 3139
imp 3140 89
imp 3127 3141
imp 3142 89
imp 1874 258
imp 510 3144
all 3145
imp 3146 89
imp 1838 3147
imp 3148 89
imp 3149 89
imp 258 3150
imp 3151 89
imp 1874 999
all 3153
imp 3154 89
imp 510 3155
imp 3156 89
imp 3157 89
imp 1838 3158
imp 3159 89
imp 3152 3160
imp 3143 3161
all 3162
all 3163
spec 1260 127 1459
spec 3164 17 3165
spec 3125 5 3166
spec 3087 1 3167
mp 1247 3168 1459
mp 1128 3169 1459
mp 1255 3058 3170
intro 3171
mp 3057 1459 3172
intro 3173
gen 3174
mp 2962 3046 3175
intro 3176
dne 3177
mp 2960 1459 3178
intro 3179
gen 3180
mp 2955 2957 3181
intro 3182
dne 3183
mp 1268 1459 3184
intro 3185
subst 2930 0 5 2612 2934
mp 2916 2917 3187
intro 3188
mp 1268 1459 3189
intro 3190
mp 293 3186 3191
intro 3192
dne 3193
intro 3194
gen 3195
gen 3196
intro 3197
gen 3198
mp 2900 2941 3199
mp 1272 2891 3200
intro 3201
imp 1111 3077
all 3203
imp 3204 89
imp 1111 3205
imp 3206 89
imp 3207 89
imp 989 3208
imp 3209 89
imp 3210 3054
imp 1301 990
all 3212
imp 3213 89
imp 258 3214
imp 3215 89
imp 3216 89
imp 1111 3217
imp 3218 89
imp 510 3077
all 3220
imp 3221 89
imp 1111 3222
imp 3223 89
imp 3224 89
imp 258 3225
imp 3226 89
imp 3219 3227
all 3228
spec 1010 17 1459
spec 3229 127 3230
spec 3211 1 3231
+ 142 1040
= 1049 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
+ 142 2506
+ 580 1846
= 3241 3242
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3085 3210
imp 3249 3250
* 798 5
+ 580 3252
+ 127 1882
= 3253 3254
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 1111 3106
all 3262
imp 3263 89
imp 1301 3264
imp 3265 89
imp 3266 89
imp 989 3267
imp 3268 89
imp 3269 3114
imp 3261 3270
all 3271
* 850 5
+ 142 3273
* 850 1
+ 127 3275
= 3274 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
all 3281
imp 3282 89
imp 989 3144
all 3284
imp 3285 89
imp 1838 3286
imp 3287 89
imp 3288 89
imp 510 3289
imp 3290 89
imp 3291 3152
imp 3283 3292
all 3293
all 3294
spec 1133 127 1459
spec 3295 5 3296
spec 3272 17 3297
spec 3251 1 3298
imp 2550 945
+ 1040 5
= 3301 142
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 1181 3306
imp 3307 89
imp 3064 3308
imp 3309 89
imp 3300 3310
imp 3311 89
+ 17 2506
= 3313 3242
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3312 3320
imp 292 1466
= 969 580
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 317 3327
imp 3328 89
imp 443 3329
imp 3330 89
imp 3322 3331
imp 3332 89
+ 714 330
= 1026 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3333 3341
all 3342
spec 1223 17 1459
spec 3343 127 3344
spec 3321 5 3345
mp 1247 3346 1459
mp 3240 3299 3347
mp 1128 3348 1459
mp 1120 3232 3349
intro 3350
intro 3351
gen 3352
gen 3353
gen 3354
gen 3355
mp 1261 3202 3356
intro 3357
imp 944 206
+ 163 1
= 3360 142
imp 3361 89
imp 1139 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 950 3367
imp 3368 89
imp 3359 3369
imp 3370 89
imp 3371 89
all 3372
= 930 580
imp 3374 89
imp 929 3375
imp 3376 89
imp 3377 89
all 3378
imp 3379 89
imp 443 3380
imp 3381 89
imp 1158 3382
imp 3383 89
imp 3384 89
all 3385
imp 3386 89
spec 1166 17 1459
spec 3387 5 3388
+ 580 1073
= 1072 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
spec 3395 1 1459
+ 5 70
* 17 0
+ 127 3400
= 3399 3401
spec 1215 0 1459
= 1026 1
+ 163 17
= 3405 1
* 127 0
+ 142 3407
= 1 3408
= 3408 1
+ 127 0
add0 127
law 3412
= 3408 143
mul0 17
law 3415
refl 3401
law 3417
subst 3414 3400 0 3416 3418
subst 3410 3411 127 3413 3419
subst 3409 3401 127 3420 3418
= 5 127
imp 944 3422
= 184 127
imp 3424 89
all 3425
imp 3426 89
+ 330 17
= 3428 142
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 950 3435
imp 3436 89
imp 3423 3437
imp 3438 89
imp 1225 292
= 162 580
imp 3441 89
imp 1181 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 1231 3447
imp 3448 89
imp 3440 3449
imp 3450 89
imp 1225 1466
+ 1073 5
= 3453 580
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 1139 3458
imp 3459 89
imp 1231 3460
imp 3461 89
imp 3452 3462
imp 3463 89
imp 3464 3361
imp 3451 3465
imp 2550 292
= 7 714
imp 3468 89
all 3469
imp 3470 89
+ 2497 1
= 3472 714
imp 3473 89
imp 3471 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3064 3479
imp 3480 89
imp 3467 3481
imp 3482 89
imp 2550 1475
= 3301 714
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 1181 3489
imp 3490 89
imp 3064 3491
imp 3492 89
imp 3484 3493
imp 3494 89
imp 3495 1183
imp 3483 3496
all 3497
= 1141 798
imp 3499 89
imp 1139 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 950 3505
imp 3506 89
imp 1135 3507
imp 3508 89
imp 944 1839
= 951 798
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
imp 929 3515
imp 3516 89
imp 950 3517
imp 3518 89
imp 3510 3519
imp 3520 89
= 930 714
imp 3521 3522
imp 3509 3523
all 3524
all 3525
spec 1211 127 1459
spec 3526 17 3527
spec 3498 1 3528
spec 3466 5 3529
mp 3371 3530 1459
mp 3439 3531 1459
subst 3406 127 3401 3421 3532
+ 2028 5
= 1 3405
= 3405 42
refl 969
law 3537
subst 3536 70 2028 2238 3538
subst 3535 969 3534 3539 3538
+ 5 2028
= 25 42
spec 15 5 1459
spec 3542 2028 3543
= 1026 25
refl 3399
law 3546
subst 3545 70 2028 2238 3547
subst 3404 3541 3534 3544 3548
subst 3404 3534 969 3540 3549
subst 3404 969 3401 3533 3550
mp 3402 3403 3551
intro 3552
mp 1217 3398 3553
intro 3554
mp 3397 1459 3555
intro 3556
gen 3557
mp 3373 3389 3558
intro 3559
dne 3560
intro 3561
gen 3562
gen 3563
gen 3564
mp 1224 3358 3565
intro 3566
imp 1225 944
+ 1172 1
= 3569 580
imp 3570 89
imp 1181 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 1231 3576
imp 3577 89
imp 3568 3578
imp 3579 89
imp 3464 1145
imp 3580 3581
imp 1231 3582
imp 3495 1186
imp 3483 3584
imp 3064 3585
all 3586
imp 3522 89
imp 929 3588
imp 3589 89
imp 3521 3590
imp 3509 3591
imp 950 3592
all 3593
all 3594
spec 1205 127 1459
spec 3595 17 3596
spec 3587 5 3597
spec 3583 1 3598
mp 950 3599 3035
mp 1152 3600 1459
mp 962 3601 1459
mp 931 1459 1459
intro 3603
intro 3604
mp 933 3602 3605
intro 3606
dne 3607
mp 931 1459 3608
intro 3609
+ 1140 5
= 3611 1
mp 946 1459 1459
intro 3613
intro 3614
mp 961 1459 3615
intro 3616
dne 3617
mp 944 3618 1459
spec 3 1 1459
= 3611 13
= 1140 1
* 0 5
spec 49 5 1459
= 1140 2028
subst 3625 17 0 1459 2126
subst 3622 3623 0 3624 3626
refl 930
law 3628
subst 3621 69 0 3627 3629
subst 3612 2 1 3620 3630
subst 3612 1 127 3619 3631
mp 931 1459 3632
intro 3633
mp 1284 3610 3634
intro 3635
dne 3636
intro 3637
intro 3638
gen 3639
gen 3640
gen 3641
gen 3642
mp 1212 3567 3643
intro 3644
mp 1149 1459 1459
intro 3646
intro 3647
mp 1151 1459 3648
intro 3649
dne 3650
mp 950 3651 1459
= 3611 142
imp 3653 89
imp 1235 3654
imp 3655 89
= 1236 580
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 1235 3661
imp 3662 89
imp 1171 3658
imp 3664 89
+ 2663 1
= 3666 714
imp 3667 89
imp 3471 3668
imp 3669 89
= 127 1
imp 1226 89
imp 3671 3672
= 184 580
imp 3674 89
all 3675
imp 3676 89
+ 1172 5
= 3678 580
imp 3679 89
imp 3677 3680
imp 3681 89
= 480 714
imp 3683 89
all 3684
imp 3685 89
+ 2663 17
= 3687 714
imp 3688 89
imp 3686 3689
imp 3690 89
+ 1038 1
= 3692 714
imp 3693 89
imp 3471 3694
imp 3695 89
= 142 5
imp 3697 1189
imp 3698 89
imp 3696 3699
imp 3691 3700
= 435 798
imp 3702 89
all 3703
imp 3704 89
* 714 580
+ 3706 127
= 3707 798
imp 3708 89
imp 3705 3709
imp 3710 89
= 7 798
imp 3712 89
all 3713
imp 3714 89
+ 2506 1
= 3716 798
imp 3717 89
imp 3715 3718
imp 3719 89
= 580 5
imp 3671 89
imp 3721 3722
imp 3723 89
imp 3720 3724
imp 3711 3725
all 3726
= 480 850
imp 3728 89
all 3729
imp 3730 89
* 798 714
+ 3732 17
= 3733 850
imp 3734 89
imp 3731 3735
imp 3736 89
= 7 850
imp 3738 89
all 3739
imp 3740 89
+ 3252 1
= 3742 850
imp 3743 89
imp 3741 3744
imp 3745 89
= 714 5
imp 3747 1189
imp 3748 89
imp 3746 3749
imp 3737 3750
all 3751
all 3752
= 480 1496
imp 3754 89
all 3755
imp 3756 89
* 850 127
+ 3758 17
= 3759 1496
imp 3760 89
imp 3757 3761
imp 3762 89
= 7 1496
imp 3764 89
all 3765
imp 3766 89
+ 3273 1
= 3768 1496
imp 3769 89
imp 3767 3770
imp 3771 89
imp 3772 1191
imp 3763 3773
all 3774
all 3775
all 3776
= 1173 1547
imp 3778 89
imp 1171 3779
imp 3780 89
= 1182 1547
imp 3782 89
imp 1181 3783
imp 3784 89
imp 3785 1191
imp 3781 3786
all 3787
all 3788
all 3789
all 3790
spec 1198 580 1459
spec 3791 142 3792
spec 3777 127 3793
spec 3753 5 3794
spec 3727 1 3795
spec 3701 17 3796
mp 3682 3797 1459
mp 3665 3798 1459
mp 1226 1459 1459
intro 3800
intro 3801
mp 3673 3799 3802
intro 3803
dne 3804
subst 3670 5 17 3805 1459
intro 3806
mp 1171 1459 1459
mp 3657 3808 1459
intro 3809
mp 3665 3807 3810
mp 1177 1459 3811
intro 3812
gen 3813
mp 3659 1459 3814
intro 3815
dne 3816
intro 3817
mp 3660 1459 1459
intro 3819
intro 3820
mp 3662 1459 3821
intro 3822
dne 3823
mp 3660 3818 3824
intro 3825
mp 1235 1459 1459
intro 3827
intro 3828
mp 3662 1459 3829
intro 3830
dne 3831
mp 1235 3826 3832
intro 3833
imp 1225 3088
imp 1231 3663
imp 3836 89
imp 3835 3837
mp 3836 1459 1459
intro 3839
intro 3840
mp 3838 1459 3841
intro 3842
dne 3843
mp 1231 3844 1459
mp 3663 3834 3845
intro 3846
mp 1142 1459 1459
intro 3848
intro 3849
mp 1144 1459 3850
intro 3851
dne 3852
mp 1142 3847 3853
intro 3854
mp 1139 1459 1459
intro 3856
intro 3857
mp 1144 1459 3858
intro 3859
dne 3860
mp 1139 3855 3861
intro 3862
mp 1145 3863 1459
mp 3656 1459 3864
intro 3865
gen 3866
mp 1147 3652 3867
intro 3868
dne 3869
intro 3870
intro 3871
intro 3872
gen 3873
gen 3874
gen 3875
gen 3876
mp 1206 3645 3877
intro 3878
= 580 208
imp 3880 89
all 3881
spec 924 142 1459
= 298 394
imp 3884 89
all 3885
imp 3886 89
= 298 434
imp 3888 89
all 3889
imp 3890 89
= 435 5
imp 3892 89
all 3893
imp 3894 89
imp 3895 302
imp 3891 3896
imp 123 302
imp 443 3898
all 3899
spec 140 51 1459
spec 3900 183 3901
spec 3897 142 3902
imp 112 768
spec 190 0 1459
spec 3904 17 3905
mp 3021 3906 3028
mp 3887 3903 3907
intro 3808
intro 3909
mp 1176 1459 3910
intro 3911
dne 3912
mp 1171 3908 3913
mp 3064 3883 3914
= 142 17
imp 1187 89
imp 3916 3917
imp 3918 89
= 435 6
imp 3920 89
all 3921
imp 3922 89
* 208 142
+ 3924 127
= 3925 714
imp 3926 89
imp 3923 3927
imp 3928 89
* 208 17
+ 3930 5
= 3931 714
imp 3932 89
imp 188 3933
imp 3934 89
= 128 580
imp 3936 89
all 3937
imp 3938 89
+ 580 1
= 3940 127
imp 3941 89
all 3942
imp 3943 89
+ 714 1
= 3945 5
imp 3946 89
all 3947
imp 3948 89
= 8 714
imp 3950 89
all 3951
imp 3952 89
= 580 1
imp 3953 3954
imp 3949 3955
spec 229 142 1459
spec 3956 17 3957
= 480 183
imp 3959 89
all 3960
imp 3961 89
* 6 127
+ 3963 17
= 3964 798
+ 58 142
= 3966 798
imp 3967 2966
imp 3965 3968
imp 3962 3969
= 435 394
imp 3971 89
all 3972
imp 3973 89
* 183 5
+ 3975 127
= 3976 850
* 183 1
+ 3978 580
= 3979 850
imp 3980 219
imp 3977 3981
imp 3974 3982
all 3983
+ 581 1
= 3985 434
imp 3986 89
all 3987
imp 3988 89
* 394 5
+ 3990 142
= 3991 1496
= 606 1496
imp 3993 219
imp 3992 3994
imp 3989 3995
all 3996
all 3997
= 587 1547
= 590 1547
imp 4000 219
imp 3999 4001
imp 585 4002
all 4003
all 4004
all 4005
= 587 1601
= 590 1601
imp 4008 219
imp 4007 4009
imp 585 4010
all 4011
all 4012
all 4013
all 4014
spec 599 714 1459
spec 4015 1 4016
spec 4006 5 4017
spec 3998 127 4018
spec 3984 17 4019
spec 3970 142 4020
mp 188 4021 1459
mp 3932 4022 1459
mp 3926 4023 1459
mp 3944 3958 4024
= 3985 183
imp 4026 89
all 4027
imp 4028 89
* 6 580
+ 4030 142
= 4031 798
+ 58 17
= 4033 798
imp 4034 3953
imp 4032 4035
imp 4029 4036
+ 793 1
= 4038 394
imp 4039 89
all 4040
imp 4041 89
+ 3975 580
= 4043 850
+ 3978 127
= 4045 850
imp 4046 219
imp 4044 4047
imp 4042 4048
all 4049
+ 1567 1
= 4051 434
imp 4052 89
all 4053
imp 4054 89
+ 3990 714
= 4056 1496
imp 4057 3994
imp 4055 4058
all 4059
all 4060
spec 4006 127 4017
spec 4061 5 4062
spec 4050 142 4063
spec 4037 17 4064
mp 3923 4065 1459
mp 3926 4066 1459
mp 3932 4067 1459
mp 3939 4025 4068
mp 3916 1459 4069
+ 3924 5
= 3925 4071
+ 1 142
= 4073 42
imp 4074 3916
+ 1 580
= 4076 13
imp 4077 3721
all 4078
spec 46 127 1459
spec 4079 5 4080
spec 4075 3924 4081
= 4031 1
= 798 1
= 3964 4033
refl 142
law 4086
subst 1475 142 17 4069 4087
refl 3931
law 4089
subst 4085 17 142 4088 4090
= 1 3964
subst 4092 3931 714 1459 4090
subst 4084 3931 4071 4091 4093
subst 4083 714 4071 4094 1459
mp 4072 4082 4095
mp 1187 4070 4096
intro 4097
intro 4098
mp 3932 1459 1459
intro 4100
intro 4101
mp 3934 1459 4102
intro 4103
dne 4104
mp 3932 4099 4105
intro 4106
mp 188 1459 1459
intro 4108
intro 4109
mp 3934 1459 4110
intro 4111
dne 4112
mp 188 4107 4113
intro 4114
+ 897 17
= 4116 798
imp 4117 89
imp 3003 4118
imp 4119 89
subst 4120 580 208 1459 1459
mp 3935 4115 4121
intro 4122
mp 3926 1459 1459
intro 4124
intro 4125
mp 3928 1459 4126
intro 4127
dne 4128
mp 3926 4123 4129
intro 4130
mp 3923 1459 1459
intro 4132
intro 4133
mp 3928 1459 4134
intro 4135
dne 4136
mp 3923 4131 4137
intro 4138
= 3985 5
imp 4140 89
all 4141
imp 4142 89
+ 1798 142
= 4144 798
imp 4145 89
imp 4143 4146
imp 4147 89
subst 4148 580 208 1459 1459
mp 3929 4139 4149
mp 3919 1459 4150
intro 4151
gen 4152
mp 3882 3915 4153
intro 4154
dne 4155
intro 4156
intro 4157
gen 4158
gen 4159
gen 4160
gen 4161
gen 4162
gen 4163
mp 1199 3879 4164
intro 4165
= 930 142
imp 4167 89
imp 929 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 302 4176
spec 942 5 1459
spec 4177 1 4178
spec 3025 1 3026
spec 112 1 1459
mp 112 4180 4181
subst 206 0 1 1459 3031
mp 206 1459 4183
intro 4184
mp 3023 4182 4185
mp 302 4179 4186
imp 3373 89
imp 1225 206
imp 1186 89
all 4190
imp 4191 89
imp 1231 4192
imp 4193 89
imp 4189 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
spec 4197 5 1459
imp 1145 3580
imp 1186 3483
all 4202
imp 3590 3509
all 4204
all 4205
spec 1156 127 1459
spec 4206 17 4207
spec 4203 5 4208
spec 4201 1 4209
mp 934 4210 1459
mp 1152 4200 4211
intro 4212
mp 4199 1459 4213
intro 4214
gen 4215
mp 936 1459 4216
intro 4217
dne 4218
mp 4188 1459 4219
intro 4220
gen 4221
mp 939 4187 4222
intro 4223
dne 4224
mp 1165 1459 4225
intro 4226
= 0 0
imp 206 4228
* 5 0
+ 4230 1
= 4231 17
imp 4232 89
imp 317 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 302 4238
imp 4239 89
imp 4229 4240
imp 4241 89
spec 1163 0 1459
intro 3031
mp 4229 1459 4244
imp 302 3023
spec 204 0 1459
spec 4246 1 4247
mp 302 4248 1459
refl 1
law 4250
subst 261 1 0 1459 4251
mp 3022 4249 4252
intro 4253
dne 4254
intro 4255
mp 4239 4245 4256
intro 4257
mp 4242 4243 4258
intro 4259
mp 1165 1459 4260
intro 4261
mp 207 4227 4262
intro 4263
dne 4264
gen 4265
gen 4266
mp 1167 4166 4267
intro 4268
spec 4246 17 4247
= 298 183
imp 4271 89
all 4272
imp 4273 89
imp 201 302
imp 4274 4275
spec 3900 208 3901
spec 4276 17 4277
spec 3904 1 3905
mp 112 4279 4181
mp 768 4278 4280
mp 933 1459 3039
intro 4282
dne 4283
mp 929 4281 4284
mp 950 4270 4285
refl 17
law 4287
subst 945 17 0 1459 4288
mp 3016 4286 4289
intro 4290
dne 4291
intro 4292
mp 1135 1459 4293
spec 1146 1 1459
mp 934 4295 1459
intro 4296
intro 4297
mp 1149 4294 4298
intro 4299
intro 4300
gen 4301
gen 4302
gen 4303
gen 4304
mp 1157 4269 4305
intro 4306
+ 127 69
+ 0 70
= 4308 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
spec 1036 1 1459
spec 1035 5 4317
+ 142 69
= 4319 4309
imp 4320 89
all 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
+ 142 70
= 4308 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
+ 142 163
+ 580 330
= 4335 4336
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
+ 580 163
+ 17 330
= 4344 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
= 4335 4345
imp 4353 89
all 4354
imp 4355 89
imp 4356 89
all 4357
imp 4358 89
imp 4352 4359
imp 4343 4360
+ 580 1071
= 4362 1083
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
= 4362 1074
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
imp 1081 4376
imp 4369 4377
all 4378
spec 1069 1 1459
spec 1068 5 4380
spec 4379 17 4381
spec 4361 0 4382
+ 127 70
= 4319 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
= 1026 4336
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4352 4398
spec 1093 1 1459
spec 1092 17 4400
spec 4399 5 4401
= 70 580
imp 4403 89
all 4404
imp 4405 89
+ 580 2506
+ 17 1846
= 4407 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
all 4413
imp 4414 89
imp 4415 4352
imp 4406 4416
= 330 714
imp 4418 89
all 4419
imp 4420 89
+ 127 3252
+ 17 1882
= 4422 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 1081
imp 4421 4431
all 4432
spec 1103 1 1459
spec 1102 127 4434
spec 4433 17 4435
spec 4417 5 4436
mp 1117 1459 1459
intro 4438
intro 4439
mp 1119 1459 4440
intro 4441
dne 4442
mp 989 1459 1459
intro 4444
intro 4445
mp 1116 4443 4446
intro 4447
dne 4448
mp 989 4437 4449
mp 1048 4450 1459
mp 4391 4402 4451
mp 4334 4383 4452
spec 1106 1 1459
spec 1105 17 4454
mp 510 1459 1459
intro 4456
intro 4457
mp 1119 1459 4458
intro 4459
dne 4460
mp 510 4455 4461
mp 4326 4453 4462
mp 4316 4318 4463
mp 258 1459 4464
mp 989 1459 4449
imp 1301 510
imp 1111 4467
all 4468
imp 4469 89
imp 4406 4470
imp 4471 89
imp 4472 89
imp 2252 4473
mp 4472 1459 1459
intro 4475
intro 4476
mp 4474 1459 4477
intro 4478
dne 4479
mp 4469 1459 1459
intro 4481
intro 4482
mp 4471 4480 4483
intro 4484
dne 4485
spec 4468 1 4486
+ 580 69
= 4488 4309
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
spec 1035 127 4317
= 4488 4327
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
+ 714 163
= 4504 4336
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
= 4504 4345
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4352 4518
imp 4511 4519
+ 798 1071
= 4521 1083
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
= 4521 1074
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 1081 4535
imp 4528 4536
all 4537
spec 1068 127 4380
spec 4538 17 4539
spec 4520 0 4540
+ 580 70
= 4319 4542
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
spec 4399 127 4401
= 3253 4423
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 4352
imp 1598 4558
+ 127 3273
+ 17 3275
= 4560 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 1081
imp 1635 4569
all 4570
spec 1102 142 4434
spec 4571 17 4572
spec 4559 127 4573
mp 1111 4574 1459
+ 142 1846
= 4407 4576
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
+ 714 3252
= 4584 4423
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
+ 17 3252
+ 714 1882
= 4592 4593
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4591 4600
+ 17 3273
= 4602 3276
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4568 4609
all 4610
spec 1093 142 1459
spec 4611 127 4612
spec 4601 17 4613
mp 4583 4614 1459
mp 3249 4575 4615
mp 4549 4550 4616
mp 4503 4541 4617
mp 510 4455 1459
mp 4326 4618 4619
mp 4495 4496 4620
mp 989 4487 4621
mp 1111 4622 1459
intro 4623
intro 4624
gen 4625
mp 1122 4466 4626
intro 4627
mp 1125 4465 4628
intro 4629
intro 4630
intro 4631
gen 4632
gen 4633
gen 4634
gen 4635
mp 1134 4307 4636
intro 4637
+ 0 1073
= 1072 4639
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
+ 17 3407
= 4647 1027
imp 4648 89
all 4649
imp 4650 89
spec 4644 0 1459
+ 5 3400
= 4653 4309
spec 4649 1 1459
= 4647 1
= 163 1
+ 0 163
= 1 4658
= 4658 1
+ 0 2028
spec 3 2028 1459
= 4658 2
refl 4309
law 4664
subst 4663 70 2028 2238 4665
subst 4660 4661 2028 4662 4666
subst 4659 4309 2028 4667 4665
subst 4657 2028 4309 4668 2238
subst 2237 70 5 1459 2240
subst 1188 70 4309 4669 4670
+ 5 0
add0 5
law 4673
= 4647 25
refl 4653
law 4676
subst 4675 3400 0 3416 4677
subst 4656 4672 5 4674 4678
subst 4656 5 4309 4671 4679
mp 4654 4655 4680
intro 4681
mp 4651 4652 4682
intro 4683
mp 4646 1459 4684
intro 4685
gen 4686
mp 290 1459 4687
intro 4688
dne 4689
intro 4690
gen 4691
gen 4692
mp 1107 4638 4693
intro 4694
+ 127 1846
= 3241 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
+ 142 1882
= 3253 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
+ 714 3273
+ 580 3275
= 4712 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
* 798 1140
+ 580 4721
= 4722 4704
imp 4723 89
all 4724
imp 4725 89
spec 4718 69 1459
* 714 69
+ 142 4728
* 714 70
+ 127 4730
= 4729 4731
spec 4724 70 1459
= 4722 1
* 2504 5
+ 142 4735
* 798 127
* 4737 17
+ 580 4738
= 4739 1
+ 580 2504
= 4741 1
= 3241 1
+ 127 2505
* 4737 5
+ 142 4745
= 4746 1
* 17 714
* 1 4748
+ 4749 127
* 798 163
+ 142 4751
= 1 4752
= 4752 1
+ 127 4749
= 143 4073
spec 15 127 1459
spec 4756 4749 4757
= 4752 143
= 4751 1
* 714 2028
* 798 2388
= 4762 1
* 1 2504
* 5 4737
= 4765 59
* 1 798
= 1882 4767
spec 66 714 1459
spec 4768 17 4769
refl 4764
law 4771
subst 4766 2504 4748 4770 4772
* 1 714
* 4774 17
* 799 1
* 5 1882
= 4776 4777
spec 85 714 2782
spec 4778 17 4779
* 1846 17
* 3252 127
= 4782 897
spec 4768 1 4769
refl 4781
law 4785
subst 4783 1846 4774 4784 4786
= 1 4782
* 3252 1
* 798 59
= 4789 4790
* 3273 1
* 850 59
= 4792 4793
all 4794
spec 86 714 1459
spec 4795 1 4796
spec 4791 17 4797
subst 4788 4781 4761 4798 4786
subst 4763 4781 4775 4787 4799
subst 4763 4775 4764 4780 4800
subst 4763 4764 4749 4773 4801
= 4751 1882
refl 4730
law 4804
subst 4803 70 2028 2238 4805
subst 4760 4761 4749 4802 4806
refl 4731
law 4808
subst 4759 4730 4749 4807 4809
subst 4754 4755 4750 4758 4810
subst 4753 4731 4750 4811 4809
= 4746 143
= 4745 1
* 4748 1
* 127 798
* 4816 5
= 4817 1
* 17 4774
* 127 799
= 4820 1
* 2028 714
spec 2808 714 2809
* 70 714
* 163 798
= 4825 4767
refl 4824
law 4827
subst 4826 70 2028 2238 4828
= 1 4825
spec 2684 714 2819
subst 4830 4824 4819 4831 4828
subst 4821 4824 4822 4829 4832
subst 4821 4822 4749 4823 4833
* 17 1846
* 127 3252
= 4836 330
refl 4835
law 4838
subst 4837 1846 4774 4784 4839
* 4816 1
* 127 1882
= 4841 4842
spec 2817 714 2818
spec 4843 1 4844
subst 4818 4835 4819 4840 4845
subst 4818 4819 4749 4834 4846
= 4745 64
refl 2505
law 4849
subst 4848 2504 4748 4770 4850
subst 4814 4815 4749 4847 4851
refl 4744
law 4853
subst 4813 2505 4749 4852 4854
subst 4747 4755 4750 4758 4855
subst 4747 4750 4731 4812 4856
+ 142 64
= 3241 4858
= 1 4737
refl 2504
law 4861
subst 4860 2504 580 1459 4862
refl 1041
law 4864
subst 4859 580 2504 4863 4865
subst 4743 4744 4731 4857 4866
subst 4742 1041 4731 4867 1459
+ 580 2028
= 4739 4869
refl 4736
law 4871
subst 4870 2504 580 1459 4872
subst 4740 1039 4731 4868 4873
* 5 4748
+ 4875 142
= 1 4739
+ 142 4875
= 3940 4076
spec 15 142 1459
spec 4879 4875 4880
= 4739 3940
= 4738 1
* 4748 5
* 4816 17
= 4885 1
* 17 715
* 17 798
* 127 4888
= 4889 1
* 2116 714
= 2801 2824
spec 2685 17 2686
spec 4892 714 4893
* 69 714
* 1140 798
= 4896 4767
refl 4895
law 4898
subst 4897 69 2116 2119 4899
= 1 4896
= 1275 2759
spec 2817 5 2818
spec 4902 714 4903
subst 4901 4895 4887 4904 4899
subst 4890 4895 4891 4900 4905
subst 4890 4891 4875 4894 4906
* 17 2506
* 798 17
* 127 4909
= 4910 330
spec 4768 5 4769
refl 4908
law 4913
subst 4911 2506 715 4912 4914
spec 4843 5 4844
subst 4886 4908 4887 4915 4916
subst 4886 4887 4875 4907 4917
= 4738 2028
refl 4735
law 4920
subst 4919 2504 4748 4770 4921
subst 4883 4884 4875 4918 4922
subst 4882 4735 4875 4923 4872
subst 4740 4878 4876 4881 4924
subst 4877 4736 4876 4925 4872
= 4722 3940
= 4721 1
* 714 2116
* 798 1321
= 4930 1
* 5 2504
* 17 4737
= 4933 70
refl 4932
law 4935
subst 4934 2504 4748 4770 4936
* 715 17
* 4888 1
* 17 1882
= 4939 4940
spec 2685 714 2686
spec 4941 17 4942
* 2506 17
* 4909 127
= 4945 897
refl 4944
law 4947
subst 4946 2506 715 4912 4948
= 1 4945
* 4909 1
* 798 70
= 4951 4952
spec 4795 5 4796
spec 4953 17 4954
subst 4950 4944 4929 4955 4948
subst 4931 4944 4938 4949 4956
subst 4931 4938 4932 4943 4957
subst 4931 4932 4875 4937 4958
= 4721 1882
refl 4728
law 4961
subst 4960 69 2116 2119 4962
subst 4928 4929 4875 4959 4963
refl 4729
law 4965
subst 4927 4728 4875 4964 4966
subst 4734 4878 4876 4881 4967
subst 4734 4876 4736 4926 4968
subst 4734 4736 4731 4874 4969
mp 4732 4733 4970
intro 4971
mp 4726 4727 4972
intro 4973
mp 4720 1459 4974
intro 4975
gen 4976
mp 1044 1459 4977
intro 4978
dne 4979
mp 4711 1459 4980
intro 4981
gen 4982
mp 1047 1459 4983
intro 4984
dne 4985
mp 4703 1459 4986
intro 4987
gen 4988
mp 1097 1459 4989
intro 4990
dne 4991
intro 4992
intro 4993
gen 4994
gen 4995
gen 4996
gen 4997
mp 1104 4695 4998
intro 4999
spec 3247 1 1459
= 1074 1072
spec 3235 5 1459
+ 142 2497
= 1 5004
refl 1072
law 5006
subst 5005 1072 1074 1459 5007
mp 5002 5003 5008
intro 5009
mp 3237 5001 5010
intro 5011
mp 3249 1459 5012
intro 5013
gen 5014
mp 1077 1459 5015
intro 5016
dne 5017
mp 3240 1459 5018
intro 5019
gen 5020
mp 1080 1459 5021
intro 5022
dne 5023
intro 5024
gen 5025
gen 5026
gen 5027
mp 1094 5000 5028
intro 5029
= 4407 4696
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
= 4584 4704
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
+ 798 3273
= 5045 4713
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
* 1496 5
+ 850 5053
* 1496 1
+ 714 5055
= 5054 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
* 850 148
+ 798 5064
= 5065 4713
imp 5066 89
all 5067
imp 5068 89
spec 5061 150 1459
* 798 150
+ 714 5071
* 798 25
+ 142 5073
= 5072 5074
spec 5067 25 1459
= 5065 1
+ 714 4737
+ 5078 3252
* 850 142
+ 798 5080
* 850 17
+ 5081 5082
= 5083 1
+ 580 4909
+ 5085 3252
+ 714 3758
+ 5087 5082
= 5088 1
+ 3253 4909
+ 714 5082
+ 5091 3758
= 5092 1
+ 4704 4909
+ 580 3273
+ 5095 3758
= 5096 1
+ 4888 142
+ 4767 5098
* 850 150
+ 580 5100
= 1 5101
= 5101 1
+ 4767 4888
+ 142 5104
* 127 850
+ 851 5106
+ 580 5107
= 5108 1
+ 142 4888
+ 4767 5110
+ 580 5106
+ 851 5112
+ 851 1
= 5113 5114
spec 4879 4888 4880
refl 5111
law 5117
subst 5115 5110 5098 5116 5118
+ 580 5114
+ 851 3940
= 5120 5121
+ 714 8
+ 5 3945
= 5123 5124
all 5125
spec 34 142 1459
spec 5126 4767 5127
spec 5122 4888 5128
subst 5109 5111 5099 5119 5129
= 5101 3940
= 5100 1
* 798 42
+ 5 127
* 850 5134
= 5135 1
+ 1882 4909
+ 3273 3758
= 5138 1
+ 4767 4909
+ 851 3758
= 5141 5114
* 1 850
= 3275 5143
spec 66 798 1459
spec 5144 17 5145
refl 5140
law 5147
subst 5142 4909 4888 5146 5148
+ 1 3758
= 5138 5150
spec 5144 1 5145
refl 5137
law 5153
subst 5151 1882 4767 5152 5154
subst 5139 5140 5104 5149 5155
* 850 8
+ 3273 3275
= 5157 5158
* 1496 8
+ 5053 5055
= 5160 5161
all 5162
spec 74 798 1459
spec 5163 1 5164
spec 5159 17 5165
subst 5136 5137 5104 5156 5166
= 5100 3275
+ 1 127
= 128 5169
spec 15 17 1459
spec 5170 1 5171
refl 5073
law 5173
subst 5168 25 42 5172 5174
subst 5132 5133 5104 5167 5175
refl 5074
law 5177
subst 5131 5073 5104 5176 5178
subst 5103 5105 5099 5130 5179
subst 5102 5074 5099 5180 5178
+ 4767 142
+ 5182 4888
+ 851 580
+ 5184 5106
= 5185 1
+ 5184 1
= 5187 5121
* 17 1496
+ 5189 5
+ 5190 1
+ 5189 8
= 5191 5192
all 5193
spec 23 4767 1459
spec 5194 142 5195
spec 5188 4888 5196
subst 5186 5111 5099 5119 5197
+ 5182 4909
+ 5184 3758
= 5200 5187
refl 5199
law 5202
subst 5201 4909 4888 5146 5203
= 5096 5150
= 5095 1
+ 142 4767
spec 4879 4767 4880
= 5095 3940
refl 4704
law 5210
subst 5209 1882 4767 5152 5211
subst 5206 5207 5182 5208 5212
refl 5094
law 5214
subst 5205 4704 5182 5213 5215
subst 5097 5199 5183 5204 5216
subst 5097 5183 5099 5198 5217
subst 5097 5099 5074 5181 5218
= 5092 5150
refl 5090
law 5221
subst 5220 3253 4704 1459 5222
subst 5093 5094 5074 5219 5223
+ 4888 580
+ 799 5225
= 1 5092
+ 799 580
+ 5228 4888
* 17 850
+ 5230 714
+ 5231 5106
= 5232 1
+ 580 4888
+ 799 5234
+ 714 5106
+ 5230 5236
+ 5230 1
= 5237 5238
+ 1 714
= 3945 5240
spec 15 580 1459
spec 5241 4888 5242
refl 5235
law 5244
subst 5239 5234 5225 5243 5245
+ 5231 1
+ 5230 3945
= 5247 5248
* 127 1496
+ 5250 5
+ 5251 1
+ 5250 8
= 5252 5253
all 5254
spec 23 799 1459
spec 5255 580 5256
spec 5249 4888 5257
subst 5233 5235 5226 5246 5258
+ 5228 4909
+ 5231 3758
= 5261 5247
refl 5260
law 5263
subst 5262 4909 4888 5146 5264
= 5091 1
+ 580 799
spec 5241 799 5242
= 5091 3945
spec 5144 5 5145
refl 3253
law 5271
subst 5269 3252 799 5270 5272
subst 5266 5267 5228 5268 5273
subst 5220 3253 5228 5274 5222
subst 5093 5260 5229 5265 5275
subst 5093 5229 5226 5259 5276
subst 5227 5090 5226 5277 5222
+ 5225 799
+ 5106 714
+ 5280 5230
= 5281 1
+ 4888 5228
+ 5106 5238
+ 5106 1
+ 5230 5285
= 5284 5286
* 142 1496
+ 5288 8
+ 5288 1
+ 5 5290
= 5289 5291
all 5292
spec 34 4888 1459
spec 5293 799 5294
spec 5287 580 5295
+ 4888 5267
+ 714 5230
+ 5106 5298
= 5299 5285
refl 5297
law 5301
subst 5300 5267 5228 5268 5302
+ 5280 1
+ 5106 3945
= 5304 5305
+ 5288 5
+ 5307 1
= 5308 5289
all 5309
spec 23 4888 1459
spec 5310 580 5311
spec 5306 799 5312
subst 5282 5297 5283 5303 5313
subst 5282 5283 5226 5296 5314
+ 5225 3252
+ 5280 5082
= 5317 5304
refl 5316
law 5319
subst 5318 3252 799 5270 5320
+ 1 5082
= 5088 5322
= 5087 1
= 5087 3945
refl 5085
law 5326
subst 5325 4909 4888 5146 5327
subst 5324 5234 5225 5243 5328
refl 5086
law 5330
subst 5323 5085 5225 5329 5331
subst 5089 5316 5279 5321 5332
subst 5089 5279 5226 5315 5333
subst 5089 5226 5090 5278 5334
subst 5089 5090 5074 5224 5335
= 5083 5322
refl 5079
law 5338
subst 5337 5078 5085 1459 5339
subst 5084 5086 5074 5336 5340
+ 4816 714
+ 799 5342
= 1 5083
+ 5342 799
* 142 850
+ 5346 798
+ 5347 5230
= 5348 1
+ 799 714
+ 4816 5350
+ 5346 5238
+ 5346 1
+ 5230 5353
= 5352 5354
* 580 1496
+ 5356 8
+ 5356 1
+ 5 5358
= 5357 5359
all 5360
spec 34 4816 1459
spec 5361 799 5362
spec 5355 714 5363
+ 714 799
+ 4816 5365
+ 798 5230
+ 5346 5367
= 5368 5353
+ 798 1
+ 1 798
= 5370 5371
spec 15 714 1459
spec 5372 799 5373
refl 5366
law 5375
subst 5369 5365 5350 5374 5376
+ 5347 1
+ 5346 5370
= 5378 5379
+ 5356 5
+ 5381 1
= 5382 5357
all 5383
spec 23 4816 1459
spec 5384 714 5385
spec 5380 799 5386
subst 5349 5366 5351 5377 5387
subst 5349 5351 5343 5364 5388
+ 5342 3252
+ 5347 5082
= 5391 5378
refl 5390
law 5393
subst 5392 3252 799 5270 5394
= 5081 1
+ 714 4816
spec 5372 4816 5373
= 5081 5370
spec 5144 127 5145
refl 5078
law 5401
subst 5399 4737 4816 5400 5402
subst 5396 5397 5342 5398 5403
subst 5337 5078 5342 5404 5339
subst 5084 5390 5345 5395 5405
subst 5084 5345 5343 5389 5406
subst 5344 5079 5343 5407 5339
+ 799 4816
+ 714 5409
+ 5230 5346
+ 798 5411
= 5412 1
+ 799 5397
+ 798 5346
+ 5230 5415
= 5416 5238
refl 5414
law 5418
subst 5417 5397 5342 5398 5419
+ 798 5238
+ 5230 5370
= 5421 5422
+ 850 8
+ 850 1
+ 5 5425
= 5424 5426
all 5427
spec 34 714 1459
spec 5428 799 5429
spec 5423 4816 5430
subst 5413 5414 5343 5420 5431
= 5065 5370
= 5064 1
* 798 5134
+ 17 142
* 850 5436
= 5437 1
+ 3252 4737
+ 5082 5080
= 5440 1
+ 799 4737
+ 5230 5080
= 5443 5238
refl 5442
law 5445
subst 5444 4737 4816 5400 5446
+ 1 5080
= 5440 5448
refl 5439
law 5450
subst 5449 3252 799 5270 5451
subst 5441 5442 5409 5447 5452
* 850 25
+ 5082 3275
= 5454 5455
spec 5163 5 5164
spec 5456 127 5457
subst 5438 5439 5409 5453 5458
= 5064 3275
spec 4756 5 4757
refl 5071
law 5462
subst 5460 150 5134 5461 5463
subst 5434 5435 5409 5459 5464
refl 5072
law 5466
subst 5433 5071 5409 5465 5467
subst 5077 5410 5343 5432 5468
subst 5077 5343 5079 5408 5469
subst 5077 5079 5074 5341 5470
mp 5075 5076 5471
intro 5472
mp 5069 5070 5473
intro 5474
mp 5063 1459 5475
intro 5476
gen 5477
mp 4707 1459 5478
intro 5479
dne 5480
mp 5052 1459 5481
intro 5482
gen 5483
mp 4710 1459 5484
intro 5485
dne 5486
mp 5044 1459 5487
intro 5488
gen 5489
mp 1044 1459 5490
intro 5491
dne 5492
mp 5037 1459 5493
intro 5494
gen 5495
mp 1047 1459 5496
intro 5497
dne 5498
intro 5499
intro 5500
gen 5501
gen 5502
gen 5503
gen 5504
mp 1070 5030 5505
intro 5506
+ 127 161
= 1073 5508
imp 5509 89
all 5510
imp 5511 89
= 1073 161
imp 5513 89
all 5514
imp 5515 89
+ 142 5
= 1040 5517
imp 5518 89
all 5519
imp 5520 89
imp 5521 1815
imp 1819 5522
= 1846 18
imp 5524 89
all 5525
imp 5526 89
imp 5527 1854
imp 1859 5528
all 5529
spec 1024 127 1459
spec 5530 17 5531
spec 5523 163 5532
= 163 163
spec 5514 5 1459
refl 163
law 5536
mp 5534 5535 5537
intro 5538
mp 5516 5533 5539
= 330 1026
spec 5510 1 1459
= 1071 1
= 1 5508
refl 1026
law 5545
subst 5544 1026 1027 1459 5546
+ 0 1071
= 1 5548
= 5548 1
+ 0 897
spec 3 897 1459
= 5548 2
refl 1027
law 5554
subst 5553 330 897 2788 5555
subst 5550 5551 897 5552 5556
subst 5549 1027 897 5557 5555
subst 5543 897 1027 5558 2788
subst 5543 1027 1026 5547 5559
mp 5541 5542 5560
intro 5561
mp 5512 5540 5562
mp 1098 1459 5563
intro 5564
gen 5565
mp 1030 1459 5566
intro 5567
dne 5568
mp 334 1459 5569
intro 5570
gen 5571
mp 1033 1459 5572
intro 5573
dne 5574
intro 5575
gen 5576
gen 5577
mp 1037 5507 5578
intro 5579
+ 5 17
= 330 5581
imp 5582 89
all 5583
imp 5584 89
= 1073 18
imp 5586 89
all 5587
imp 5588 89
imp 5589 1445
imp 2038 5590
= 1040 18
imp 5592 89
all 5593
imp 5594 89
imp 5595 1819
imp 2047 5596
all 5597
spec 1019 17 1459
spec 5598 1 5599
spec 5591 5 5600
mp 338 5601 1459
spec 3542 1 3543
subst 1445 8 13 5603 1459
mp 5585 5602 5604
intro 5605
intro 5606
gen 5607
gen 5608
gen 5609
mp 1025 5580 5610
intro 5611
+ 127 17
= 1073 5613
imp 5614 89
all 5615
+ 142 127
+ 5617 1
= 5618 142
imp 5619 89
all 5620
imp 5621 89
spec 102 142 1459
subst 1859 0 17 4289 5623
intro 5624
= 128 0
imp 5626 89
all 5627
imp 5628 89
spec 912 17 1459
+ 127 142
+ 5631 1
+ 0 142
= 5632 5633
imp 5634 89
all 5635
imp 5636 89
+ 5517 1
+ 0 5
= 5638 5639
imp 5640 89
all 5641
imp 5642 89
= 143 0
imp 5644 89
all 5645
imp 5646 89
imp 5643 5647
+ 580 5
+ 5649 1
= 5650 18
imp 5651 89
all 5652
imp 5653 89
= 3940 17
imp 5655 89
all 5656
imp 5657 89
imp 5654 5658
all 5659
spec 181 17 1459
spec 5660 0 5661
spec 5648 127 5662
= 5618 5633
imp 5664 89
all 5665
imp 5666 89
= 5632 5617
imp 5668 89
all 5669
imp 5670 89
+ 142 580
+ 5672 1
+ 580 142
= 5673 5674
imp 5675 89
all 5676
imp 5677 89
+ 5674 1
= 5679 5
imp 5680 89
all 5681
imp 5682 89
= 5673 5
imp 5684 89
all 5685
imp 5686 89
imp 5683 5687
imp 5678 5688
+ 0 127
+ 580 714
+ 5691 1
= 5692 17
imp 5693 89
all 5694
imp 5695 89
= 5692 5
imp 5697 89
all 5698
imp 5699 89
imp 123 5700
imp 5696 5701
all 5702
+ 17 127
spec 140 5704 1459
spec 5703 5613 5705
spec 5689 5690 5706
= 5704 5613
= 5631 1
imp 5709 5687
spec 125 5704 1459
spec 5710 5613 5711
= 1 5617
spec 4756 17 4757
refl 5613
law 5715
subst 5713 5613 5704 5714 5716
mp 5708 5712 5717
mp 5671 5707 5718
= 143 5633
imp 5720 89
all 5721
imp 5722 89
= 5679 580
imp 5724 89
all 5725
imp 5726 89
= 3940 5
imp 5728 89
all 5729
imp 5730 89
imp 5731 5683
imp 5727 5732
+ 714 580
+ 5734 1
= 5735 17
imp 5736 89
all 5737
imp 5738 89
= 5735 5
imp 5740 89
all 5741
imp 5742 89
imp 123 5743
imp 5739 5744
all 5745
spec 140 5613 1459
spec 5746 127 5747
spec 5733 5690 5748
mp 5622 5749 1459
= 127 5690
= 142 1
imp 5752 5731
spec 125 127 1459
spec 5753 5690 5754
= 1 5633
spec 3 127 1459
refl 5690
law 5758
subst 5756 5690 127 5757 5759
mp 5751 5755 5760
mp 5723 5750 5761
mp 5667 5719 5762
mp 5637 5663 5763
mp 5629 5630 5764
mp 944 5625 5765
intro 5766
= 3692 142
imp 5768 89
all 5769
imp 5770 89
= 5618 1038
imp 5772 89
all 5773
imp 5774 89
= 5679 2504
imp 5776 89
all 5777
imp 5778 89
+ 2504 1
= 5780 5
imp 5781 89
all 5782
imp 5783 89
imp 5784 5683
imp 5779 5785
spec 5746 1073 5747
spec 5786 127 5787
= 5613 1073
= 5617 1
imp 5790 5683
spec 125 5613 1459
spec 5791 1073 5792
= 1 1038
refl 1073
law 5795
subst 5794 1073 5613 1459 5796
mp 5789 5793 5797
mp 5775 5788 5798
= 3472 142
imp 5800 89
all 5801
imp 5802 89
= 3692 2497
imp 5804 89
all 5805
imp 5806 89
* 714 127
= 5780 5808
imp 5809 89
all 5810
imp 5811 89
+ 5808 1
= 5813 5
imp 5814 89
all 5815
imp 5816 89
imp 5817 5784
imp 5812 5818
+ 4737 1
= 5820 17
imp 5821 89
all 5822
imp 5823 89
= 5820 5
imp 5825 89
all 5826
imp 5827 89
imp 123 5828
imp 5824 5829
all 5830
spec 140 1073 1459
spec 5831 1071 5832
spec 5819 127 5833
= 3940 580
imp 5835 89
all 5836
imp 5837 89
= 3945 714
imp 5839 89
all 5840
imp 5841 89
= 5780 2506
imp 5843 89
all 5844
imp 5845 89
imp 123 5846
imp 5842 5847
= 5370 798
imp 5849 89
all 5850
imp 5851 89
+ 4909 1
= 5853 3252
imp 5854 89
all 5855
imp 5856 89
imp 123 5857
imp 5852 5858
all 5859
= 5425 127
imp 5861 89
all 5862
imp 5863 89
+ 5082 1
= 5865 163
imp 5866 89
all 5867
imp 5868 89
imp 123 5869
imp 5864 5870
all 5871
all 5872
spec 172 142 1459
spec 5873 142 5874
spec 5860 1 5875
spec 5848 5 5876
spec 107 142 1459
mp 5838 5877 5878
imp 136 89
= 8 127
imp 5881 89
all 5882
imp 5883 89
imp 5880 5884
spec 221 5 1459
spec 5885 1 5886
mp 215 5887 1459
mp 219 5879 5888
mp 5807 5834 5889
= 1071 127
= 2497 1
imp 5892 5817
spec 125 1071 1459
spec 5893 127 5894
mp 5891 5895 1459
mp 5803 5890 5896
mp 5771 5799 5897
mp 5622 5767 5898
mp 1465 1459 5899
intro 5900
= 1846 142
imp 5902 89
all 5903
imp 5904 89
spec 5903 1 1459
= 3233 5617
+ 1 2506
= 5908 4073
= 2506 142
imp 5909 5910
+ 1 4909
= 5912 13
= 4909 5
imp 5913 5914
all 5915
spec 46 1040 1459
spec 5916 127 5917
spec 5911 142 5918
= 4407 1
+ 2497 1040
+ 5808 2506
= 5922 1
* 580 25
* 714 150
= 5925 1
= 5925 1846
refl 5924
law 5928
subst 5927 25 5 1459 5929
subst 5926 1038 5617 1459 5930
= 1 5925
* 714 128
+ 5808 1846
= 5933 5934
* 798 8
+ 3252 1882
= 5936 5937
all 5938
spec 74 580 1459
spec 5939 17 5940
spec 5935 1 5941
subst 5932 5924 5921 5942 5929
subst 5923 5924 5617 5931 5943
= 4407 5908
= 1 5808
refl 2497
law 5947
subst 5946 2497 142 1459 5948
refl 3233
law 5950
subst 5945 142 2497 5949 5951
subst 5920 5921 5617 5944 5952
mp 5907 5919 5953
mp 1462 5906 5954
intro 5955
mp 5905 1459 5956
intro 5957
gen 5958
mp 122 1459 5959
intro 5960
dne 5961
mp 1465 1459 5962
intro 5963
mp 215 5901 5964
intro 5965
dne 5966
mp 1465 1459 5967
intro 5968
gen 5969
mp 5616 1459 5970
intro 5971
dne 5972
mp 2038 1459 5973
intro 5974
gen 5975
mp 333 1459 5976
intro 5977
dne 5978
intro 5979
intro 5980
gen 5981
gen 5982
gen 5983
mp 1020 5612 5984
intro 5985
mp 995 1459 1459
intro 5987
intro 5988
mp 997 1459 5989
intro 5990
dne 5991
mp 258 1459 1459
intro 5993
intro 5994
mp 994 5992 5995
intro 5996
dne 5997
mp 258 1459 5998
mp 997 1459 4458
intro 6000
dne 6001
mp 510 1459 6002
imp 989 510
imp 1111 6004
all 6005
imp 6006 89
imp 2131 6007
imp 6008 89
imp 6009 89
imp 2252 6010
mp 6009 1459 1459
intro 6012
intro 6013
mp 6011 1459 6014
intro 6015
dne 6016
mp 6006 1459 1459
intro 6018
intro 6019
mp 6008 6017 6020
intro 6021
dne 6022
spec 6005 1 6023
mp 989 6024 1459
mp 510 6025 1459
intro 6026
intro 6027
gen 6028
mp 1001 6003 6029
intro 6030
mp 1004 5999 6031
intro 6032
intro 6033
gen 6034
gen 6035
gen 6036
mp 1011 5986 6037
intro 6038
imp 962 89
all 6040
imp 6041 89
imp 3464 89
all 6043
imp 6044 89
spec 6043 1 1459
imp 1145 3464
imp 1186 3495
all 6048
imp 3590 3521
all 6050
all 6051
spec 966 127 1459
spec 6052 17 6053
spec 6049 5 6054
spec 6047 1 6055
mp 934 6056 1459
mp 962 6046 6057
intro 6058
mp 6045 1459 6059
intro 6060
gen 6061
mp 936 1459 6062
intro 6063
dne 6064
mp 6042 1459 6065
intro 6066
gen 6067
mp 939 4187 6068
intro 6069
dne 6070
mp 983 1459 6071
intro 6072
= 5 5
imp 206 6074
+ 59 17
= 6076 17
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 201 6081
imp 6082 89
imp 302 6083
imp 6084 89
imp 6075 6085
imp 6086 89
spec 981 5 1459
intro 2611
mp 6075 1459 6089
mp 6084 6090 4256
intro 6091
mp 6087 6088 6092
intro 6093
mp 983 1459 6094
intro 6095
mp 207 6073 6096
intro 6097
dne 6098
gen 6099
gen 6100
mp 985 6039 6101
intro 6102
mp 946 1459 4293
mp 929 1459 4284
spec 953 5 1459
mp 933 1459 3605
intro 6107
dne 6108
mp 931 6106 6109
intro 6110
mp 955 6105 6111
intro 6112
intro 6113
mp 959 6104 6114
intro 6115
intro 6116
gen 6117
gen 6118
gen 6119
gen 6120
mp 967 6103 6121
intro 6122
spec 924 1 1459
mp 302 6124 1459
imp 3367 89
all 6126
imp 6127 89
imp 3380 89
all 6129
imp 6130 89
subst 515 5 208 1459 2611
= 7 183
imp 6133 89
all 6134
imp 6135 89
+ 3978 5
= 6137 142
imp 6138 89
all 6139
imp 6140 89
imp 6141 89
imp 6136 6142
imp 6143 89
imp 6144 89
all 6145
spec 780 1 1459
spec 779 17 6147
+ 3990 1
= 6149 580
imp 6150 89
imp 2983 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
= 7 581
imp 6160 89
all 6161
imp 6162 89
+ 586 1
= 6164 714
imp 6165 89
imp 6163 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
spec 6172 1 1459
imp 604 6139
imp 6176 89
spec 6154 5 1459
mp 604 1459 1459
mp 6138 6179 1459
intro 6180
mp 6177 6178 6181
intro 6182
mp 6156 6175 6183
intro 6184
mp 6174 1459 6185
intro 6186
gen 6187
mp 6140 1459 6188
intro 6189
dne 6190
intro 6191
mp 6141 1459 1459
intro 6193
intro 6194
mp 6143 1459 6195
intro 6196
dne 6197
mp 6141 6192 6198
intro 6199
mp 6136 1459 1459
intro 6201
intro 6202
mp 6143 1459 6203
intro 6204
dne 6205
mp 6136 6200 6206
intro 6207
mp 6144 6208 1459
mp 6159 1459 6209
intro 6210
gen 6211
mp 6146 6148 6212
intro 6213
dne 6214
subst 6131 208 5 6132 6215
mp 6128 1459 6216
intro 6217
gen 6218
mp 211 6125 6219
intro 6220
dne 6221
intro 6222
gen 6223
gen 6224
mp 943 6123 6225
intro 6226
spec 213 1 1459
mp 207 6228 4254
intro 6229
gen 6230
mp 925 6227 6231
intro 6232
mp 102 1459 2618
spec 92 1 1459
mp 92 1459 6235
intro 1459
intro 6237
gen 6238
mp 916 6236 6239
intro 6240
mp 919 6234 6241
intro 6242
gen 6243
mp 923 6233 6244
intro 6245
spec 229 1 1459
spec 228 0 6247
mp 911 6248 1459
mp 112 6249 4181
intro 6250
gen 6251
mp 913 6246 6252
intro 6253
= 17 1761
imp 6255 89
imp 1760 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
= 127 1798
imp 6262 89
imp 1594 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
* 581 17
s 6269
= 7 6270
imp 6271 89
all 6272
imp 6273 89
* 1 6270
+ 6275 5
= 127 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
imp 6274 6281
imp 6282 89
imp 6283 89
all 6284
= 580 639
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 637 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
all 6295
spec 791 5 1459
spec 6296 1 6297
spec 789 127 6298
= 184 1547
imp 6300 89
all 6301
imp 6302 89
imp 6303 1617
all 6304
all 6305
s 850
* 6307 5
s 6308
= 480 6309
imp 6310 89
all 6311
imp 6312 89
* 1 6309
+ 6314 127
= 17 6315
imp 6316 89
all 6317
imp 6318 89
imp 6319 89
imp 6313 6320
imp 6321 89
imp 6322 89
imp 6306 6323
imp 6324 89
imp 6325 89
imp 709 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
= 142 4774
imp 6335 89
imp 6334 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
spec 6339 1 1459
= 142 702
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 700 6347
imp 6348 89
= 714 639
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 637 6354
imp 6355 89
= 714 1504
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 1503 6361
imp 6362 89
imp 6356 6363
imp 1495 6364
all 6365
all 6366
= 184 1517
imp 6368 89
all 6369
imp 6370 89
+ 1522 17
= 142 6372
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 6371 6377
imp 6378 89
imp 6379 89
imp 6367 6380
imp 6381 89
imp 6382 89
imp 6349 6383
imp 6384 89
imp 6385 89
all 6386
imp 6387 89
spec 1592 17 1459
* 51 17
s 6390
= 250 6391
imp 6392 89
all 6393
imp 6394 89
* 1 6391
+ 6396 51
= 127 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6395 6402
imp 6403 89
* 183 142
s 6405
= 7 6406
imp 6407 89
all 6408
imp 6409 89
* 1 6406
+ 6411 5
= 580 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6410 6417
imp 6418 89
* 718 142
s 6420
= 853 6421
imp 6422 89
all 6423
imp 6424 89
* 1 6421
+ 6426 851
= 580 6427
imp 6428 89
all 6429
imp 6430 89
imp 6431 89
imp 6425 6432
imp 6433 89
imp 6419 6434
imp 849 6435
all 6436
all 6437
imp 6438 6284
imp 6439 89
imp 6440 89
imp 6404 6441
imp 6442 89
spec 6386 5 1459
mp 6404 1459 1459
= 480 6307
imp 6446 89
all 6447
imp 6448 89
* 394 580
s 6450
= 7 6451
imp 6452 89
all 6453
imp 6454 89
* 1 6451
+ 6456 5
= 714 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
* 399 580
s 6465
= 1499 6466
imp 6467 89
all 6468
imp 6469 89
* 1 6466
+ 6471 1497
= 714 6472
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6470 6477
imp 6478 89
imp 6464 6479
imp 6449 6480
s 1496
= 184 6482
imp 6483 89
all 6484
imp 6485 89
* 183 714
s 6487
= 7 6488
imp 6489 89
all 6490
imp 6491 89
* 1 6488
+ 6493 5
= 798 6494
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
imp 6492 6499
imp 6500 89
* 718 714
s 6502
= 1550 6503
imp 6504 89
all 6505
imp 6506 89
* 1 6503
+ 6508 1548
= 798 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6507 6514
imp 6515 89
imp 6501 6516
imp 6486 6517
all 6518
spec 6519 5 1459
spec 6481 1 6520
= 5370 1567
imp 6522 89
all 6523
imp 6524 89
= 5425 5
imp 6526 89
all 6527
imp 6528 89
imp 6529 3003
imp 3731 6530
= 435 17
imp 6532 89
all 6533
imp 6534 89
imp 123 3895
imp 6535 6536
all 6537
spec 140 6 1459
spec 6538 714 6539
spec 6531 793 6540
mp 849 6541 1459
spec 117 714 1459
mp 6525 6542 6543
mp 1705 6521 6544
mp 6419 6545 1459
intro 6546
intro 6547
gen 6548
gen 6549
mp 6438 1459 6550
mp 6283 6551 1459
intro 6552
mp 6440 6445 6553
intro 6554
mp 6443 6444 6555
intro 6556
mp 6388 6389 6557
intro 6558
mp 1594 1459 6559
* 1709 17
s 6561
= 717 6562
imp 6563 89
all 6564
imp 6565 89
* 1 6562
+ 6567 715
= 127 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6566 6573
imp 6574 89
= 435 6562
imp 6576 89
all 6577
imp 6578 89
+ 6567 142
= 127 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
s 793
* 6588 127
s 6589
= 3985 6590
imp 6591 89
all 6592
imp 6593 89
* 1 6590
+ 6595 580
= 142 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6594 6601
imp 6602 89
= 7 6590
imp 6604 89
all 6605
imp 6606 89
+ 6595 5
= 142 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6607 6613
imp 6614 89
imp 6615 5752
imp 6603 6616
s 1567
* 6618 142
s 6619
= 184 6620
imp 6621 89
all 6622
imp 6623 89
* 1 6620
+ 6625 17
= 580 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
= 7 6620
imp 6634 89
all 6635
imp 6636 89
+ 6625 5
= 580 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 6645 119
imp 6633 6646
all 6647
= 184 6451
imp 6649 89
all 6650
imp 6651 89
+ 6456 17
= 714 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6464 119
imp 6660 6661
all 6662
all 6663
= 798 668
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 666 6669
imp 6670 89
= 798 680
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 679 6676
imp 6677 89
imp 6678 119
imp 6671 6679
all 6680
all 6681
all 6682
spec 693 17 1459
spec 6683 5 6684
spec 6664 434 6685
spec 6648 127 6686
spec 6617 1798 6687
mp 6587 6688 1459
= 3985 581
imp 6690 89
all 6691
imp 6692 89
= 4038 793
imp 6694 89
all 6695
imp 6696 89
* 793 127
s 6698
= 7 6699
imp 6700 89
all 6701
imp 6702 89
* 1 6699
+ 6704 5
= 142 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6703 6710
imp 6711 89
= 801 6590
imp 6713 89
all 6714
imp 6715 89
+ 6595 799
= 142 6717
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
imp 6716 6722
imp 6723 89
imp 6712 6724
imp 6697 6725
imp 1705 6435
all 6727
spec 6728 142 1459
spec 6726 1 6729
spec 107 434 1459
mp 6693 6730 6731
mp 6283 6732 1459
mp 6575 6689 6733
mp 6262 6560 6734
intro 6735
mp 6265 6342 6736
intro 6737
mp 6341 1459 6738
intro 6739
gen 6740
mp 6285 6299 6741
intro 6742
dne 6743
intro 6744
mp 833 1459 1459
intro 6746
intro 6747
mp 835 1459 6748
intro 6749
dne 6750
mp 833 6745 6751
intro 6752
mp 817 1459 1459
intro 6754
intro 6755
mp 835 1459 6756
intro 6757
dne 6758
mp 817 6753 6759
intro 6760
mp 836 1459 1459
intro 6762
intro 6763
mp 838 1459 6764
intro 6765
dne 6766
mp 836 6761 6767
intro 6768
mp 709 1459 1459
intro 6770
intro 6771
mp 838 1459 6772
intro 6773
dne 6774
mp 709 6769 6775
intro 6776
mp 839 6777 1459
mp 6268 1459 6778
intro 6779
gen 6780
mp 841 1459 6781
intro 6782
dne 6783
mp 6261 1459 6784
intro 6785
gen 6786
mp 844 1459 6787
intro 6788
dne 6789
intro 6790
gen 6791
gen 6792
gen 6793
mp 908 6254 6794
intro 6795
imp 655 89
all 6797
* 662 1
+ 6799 5
= 6800 17
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 679 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
* 208 5
spec 780 6811 1459
spec 6810 17 6812
imp 687 89
all 6814
imp 6815 89
spec 6814 1 1459
= 6800 580
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 679 6822
imp 6823 89
imp 6824 687
* 183 580
s 6826
= 7 6827
imp 6828 89
all 6829
imp 6830 89
* 6827 1
+ 6832 5
= 6833 714
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
* 1 6827
+ 6841 5
= 714 6842
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
imp 6831 6847
imp 6848 89
imp 6840 6849
all 6850
= 648 798
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 637 6856
imp 6857 89
= 798 639
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 637 6863
imp 6864 89
imp 6858 6865
all 6866
all 6867
spec 785 127 1459
spec 6868 17 6869
spec 6851 5 6870
spec 6825 1 6871
mp 655 6872 1459
mp 646 6817 6873
intro 6874
mp 6816 1459 6875
intro 6876
gen 6877
mp 6798 6813 6878
intro 6879
dne 6880
gen 6881
gen 6882
gen 6883
mp 792 6796 6884
intro 6885
mp 637 1459 1459
intro 6887
intro 6888
mp 654 1459 6889
intro 6890
dne 6891
mp 637 1459 6892
mp 652 1459 1459
intro 6894
intro 6895
mp 654 1459 6896
intro 6897
dne 6898
spec 670 1 1459
* 662 5
+ 6901 17
= 6902 42
= 6799 667
spec 66 633 1459
spec 6904 1 6905
refl 648
law 6907
subst 6903 647 638 6906 6908
= 1 6902
subst 6910 648 142 1459 6908
subst 3954 648 639 6909 6911
mp 640 6900 6912
intro 6913
mp 672 1459 6914
intro 6915
gen 6916
mp 651 6899 6917
intro 6918
dne 6919
mp 643 6893 6920
intro 6921
intro 6922
gen 6923
gen 6924
gen 6925
gen 6926
mp 786 6886 6927
intro 6928
= 618 183
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 617 6934
imp 6935 89
imp 6936 89
all 6937
imp 6938 89
imp 779 6939
all 6940
= 6137 0
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6136 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
ind 779
+ 58 0
= 6953 0
imp 6954 89
all 6955
imp 6956 89
imp 6957 89
imp 768 6958
imp 6959 89
spec 6949 0 1459
spec 768 1 1459
mp 768 1459 6962
* 208 0
+ 6964 0
= 6965 0
spec 6955 0 1459
* 6 0
+ 6968 0
= 6969 1
mul0 208
law 6971
add0 6964
law 6973
subst 6970 6964 0 6972 6974
mp 6966 6967 6975
intro 6976
mp 6957 6963 6977
intro 6978
mp 6960 6961 6979
intro 6980
mp 6951 6952 6981
+ 589 5
= 6983 394
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 2983 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
mp 773 1459 1459
intro 6994
intro 6995
mp 775 1459 6996
intro 6997
dne 6998
* 581 1
+ 7000 5
= 7001 434
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6163 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
= 6 394
imp 7012 89
+ 718 1
= 7014 434
imp 7015 89
all 7016
imp 7017 89
+ 589 183
= 7019 394
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7018 7024
imp 7025 89
spec 7009 6 1459
= 184 434
imp 7028 89
all 7029
imp 7030 89
= 183 1
imp 7032 89
= 400 5
imp 7034 89
all 7035
imp 7036 89
imp 7033 7037
imp 3003 7038
spec 225 6 1459
spec 7039 394 7040
mp 7031 7041 1459
mp 7013 7042 1459
mp 7018 1459 7043
+ 605 6
= 7045 183
spec 7021 1 1459
+ 586 183
= 7048 1
s 618
+ 586 17
s 7051
= 7052 208
refl 7050
law 7054
subst 7053 618 17 1459 7055
addS 605 5
law 7057
subst 7049 7050 183 7056 7058
mp 7046 7047 7059
intro 7060
mp 7023 7044 7061
intro 7062
mp 7026 7027 7063
intro 7064
mp 7011 1459 7065
intro 7066
+ 589 0
= 7068 394
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 3891 7073
imp 7074 89
spec 7009 0 1459
spec 768 127 1459
mp 3891 1459 7077
* 394 208
+ 7079 0
= 7080 183
spec 7070 208 1459
* 434 6
+ 7083 0
= 7084 1
+ 605 394
+ 586 434
= 7087 1
+ 64 1
+ 64 183
= 7089 7090
= 1 434
= 1 183
refl 6
law 7094
subst 7093 6 394 1459 7095
refl 394
law 7097
subst 7092 394 6 7096 7098
+ 58 6
refl 7100
law 7101
subst 7091 6 394 7099 7102
subst 7088 7045 183 7059 7103
mulS 394 1
law 7105
add0 7079
law 7107
subst 7085 7079 7086 7106 7108
subst 7085 7086 183 7104 7109
mp 7081 7082 7110
intro 7111
mp 7072 7078 7112
intro 7113
mp 7075 7076 7114
intro 7115
mp 7011 1459 7116
intro 7117
mp 7013 7067 7118
intro 7119
dne 7120
mp 7011 1459 7121
intro 7122
gen 7123
mp 772 6999 7124
intro 7125
dne 7126
intro 7127
mp 617 1459 1459
intro 7129
intro 7130
mp 775 1459 7131
intro 7132
dne 7133
mp 617 7128 7134
mp 6993 1459 7135
intro 7136
gen 7137
mp 778 1459 7138
intro 7139
dne 7140
intro 7141
gen 7142
mp 6941 6982 7143
gen 7144
mp 781 6929 7145
intro 7146
gen 4280
mp 769 7147 7148
intro 7149
= 17 51
= 435 6391
imp 7152 89
all 7153
imp 7154 89
+ 6396 142
= 127 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
= 7 6391
imp 7164 89
all 7165
imp 7166 89
+ 6396 5
= 127 7168
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
imp 7167 7173
imp 7174 89
imp 7175 3671
imp 7163 7176
* 51 127
s 7178
= 184 7179
imp 7180 89
all 7181
imp 7182 89
* 1 7179
+ 7184 17
= 142 7185
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
imp 7183 7190
imp 7191 89
= 7 7179
imp 7193 89
all 7194
imp 7195 89
+ 7184 5
= 142 7197
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 7196 7202
imp 7203 89
imp 7204 119
imp 7192 7205
all 7206
= 714 668
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 666 7212
imp 7213 89
= 714 680
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
imp 679 7219
imp 7220 89
imp 7221 119
imp 7214 7222
all 7223
all 7224
all 7225
spec 693 5 1459
spec 7226 1 7227
spec 691 0 7228
spec 7207 17 7229
spec 7177 51 7230
mp 749 7231 1459
mp 709 7232 1459
intro 7233
mp 749 1459 1459
intro 7235
intro 7236
mp 751 1459 7237
intro 7238
dne 7239
mp 749 7234 7240
intro 7241
mp 737 1459 1459
intro 7243
intro 7244
mp 751 1459 7245
intro 7246
dne 7247
mp 737 7242 7248
intro 7249
mp 752 1459 1459
intro 7251
intro 7252
mp 754 1459 7253
intro 7254
dne 7255
mp 752 7250 7256
intro 7257
mp 754 1459 6772
intro 7259
dne 7260
mp 709 7258 7261
intro 7262
mp 755 7263 1459
mp 7151 1459 7264
intro 7265
gen 7266
mp 757 1459 7267
intro 7268
dne 7269
mp 418 1459 7270
intro 7271
gen 7272
mp 760 1459 7273
intro 7274
dne 7275
intro 7276
gen 7277
gen 7278
mp 764 7150 7279
intro 7280
+ 6799 17
= 7282 580
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 666 7287
imp 7288 89
* 434 580
s 7290
= 480 7291
imp 7292 89
all 7293
imp 7294 89
* 7291 1
+ 7296 127
= 7297 714
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7295 7302
imp 7303 89
= 7 7291
imp 7305 89
all 7306
imp 7307 89
+ 7296 5
= 7309 714
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 7316 1188
imp 7304 7317
* 581 714
s 7319
= 184 7320
imp 7321 89
all 7322
imp 7323 89
* 7320 1
+ 7325 17
= 7326 798
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7324 7331
imp 7332 89
= 7 7320
imp 7334 89
all 7335
imp 7336 89
+ 7325 5
= 7338 798
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
imp 7337 7343
imp 7344 89
imp 7345 119
imp 7333 7346
all 7347
= 606 850
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
imp 604 7353
imp 7354 89
= 618 850
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 617 7360
imp 7361 89
imp 7362 119
imp 7355 7363
all 7364
all 7365
spec 630 142 1459
spec 7366 632 7367
spec 7348 5 7368
spec 7318 1 7369
* 1 7291
+ 7371 5
= 714 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7308 7377
imp 7378 89
imp 7379 7316
* 6488 1
+ 7381 5
= 7382 798
imp 7383 89
all 7384
imp 7385 89
imp 7386 89
imp 6492 7387
imp 7388 89
imp 6501 7389
all 7390
= 850 639
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 637 7396
imp 7397 89
= 648 850
imp 7399 89
all 7400
imp 7401 89
imp 7402 89
imp 637 7403
imp 7404 89
imp 7398 7405
all 7406
all 7407
spec 659 142 1459
spec 7408 127 7409
spec 7391 17 7410
spec 7380 5 7411
mp 675 7412 1459
mp 7289 7370 7413
spec 7380 1 7411
mp 687 7415 1459
mp 6824 7414 7416
intro 7417
intro 7418
gen 7419
gen 7420
gen 7421
gen 7422
gen 7423
mp 694 7281 7424
intro 7425
mp 645 1459 6889
intro 7427
dne 7428
mp 637 1459 7429
mp 643 1459 1459
intro 7431
intro 7432
mp 645 1459 7433
intro 7434
dne 7435
spec 7284 1 1459
= 6902 1
subst 1475 142 639 1459 4087
subst 7438 639 142 7439 6909
mp 649 7437 7440
intro 7441
mp 7286 1459 7442
intro 7443
gen 7444
mp 642 7436 7445
intro 7446
dne 7447
mp 652 7430 7448
intro 7449
intro 7450
gen 7451
gen 7452
gen 7453
gen 7454
mp 660 7426 7455
intro 7456
imp 591 89
all 7458
= 127 17
= 587 7051
= 4073 5169
= 142 127
imp 7462 7463
spec 4079 17 4080
spec 7464 586 7465
+ 6269 142
= 7467 1
= 714 1
+ 7000 127
+ 6269 127
= 7470 7471
imp 5884 1188
imp 136 7473
spec 229 5 1459
spec 7474 1 7475
= 480 581
imp 7477 89
all 7478
imp 7479 89
= 435 793
imp 7481 89
all 7482
imp 7483 89
+ 870 127
= 7485 714
+ 7000 142
= 7487 714
imp 7488 219
imp 7486 7489
imp 7484 7490
= 3985 1567
imp 7492 89
all 7493
imp 7494 89
+ 1516 142
= 7496 798
* 793 1
+ 7498 580
= 7499 798
imp 7500 219
imp 7497 7501
imp 7495 7502
all 7503
= 4038 6307
imp 7505 89
all 7506
imp 7507 89
+ 1568 580
= 7509 850
* 1567 1
+ 7511 17
= 7512 850
imp 7513 219
imp 7510 7514
imp 7508 7515
all 7516
all 7517
= 435 6482
imp 7519 89
all 7520
imp 7521 89
+ 6308 127
= 7523 1496
* 6307 1
+ 7525 17
= 7526 1496
imp 7527 219
imp 7524 7528
imp 7522 7529
all 7530
all 7531
all 7532
all 4006
spec 599 580 1459
spec 7534 142 7535
spec 7533 17 7536
spec 7518 127 7537
spec 7504 1 7538
spec 7491 5 7539
mp 7480 7540 1459
mp 591 7541 1459
mp 588 7542 1459
mp 123 7476 7543
= 3985 793
imp 7545 89
all 7546
imp 7547 89
= 7467 714
= 7470 714
imp 7550 5884
imp 7549 7551
imp 7548 7552
= 4038 1567
imp 7554 89
all 7555
imp 7556 89
+ 1516 580
= 7558 798
+ 7498 142
= 7560 798
imp 7561 219
imp 7559 7562
imp 7557 7563
all 7564
= 4051 6307
imp 7566 89
all 7567
imp 7568 89
+ 1568 714
= 7570 850
imp 7571 7514
imp 7569 7572
all 7573
all 7574
spec 7533 127 7536
spec 7575 17 7576
spec 7565 5 7577
spec 7553 1 7578
mp 585 7579 1459
mp 588 7580 1459
mp 591 7581 1459
mp 219 7544 7582
subst 515 5 1 7583 2611
subst 261 1 5 7584 4251
refl 7051
law 7586
subst 7472 5 1 7585 7587
= 1 7485
refl 590
law 7590
subst 7589 590 580 1459 7591
subst 7469 590 7051 7588 7592
subst 7468 580 7051 7593 1459
mp 7461 7466 7594
mp 7460 1459 7595
intro 7596
gen 7597
mp 7459 1459 7598
intro 7599
dne 7600
mp 37 1459 7601
intro 7602
gen 7603
mp 609 1459 7604
intro 7605
dne 7606
intro 7607
mp 622 1459 1459
intro 7609
intro 7610
mp 624 1459 7611
intro 7612
dne 7613
mp 622 7608 7614
intro 7615
mp 624 1459 7131
intro 7617
dne 7618
mp 617 7616 7619
intro 7620
mp 625 7621 1459
intro 7622
mp 610 1459 1459
intro 7624
intro 7625
mp 612 1459 7626
intro 7627
dne 7628
mp 610 7623 7629
intro 7630
intro 6179
intro 7632
mp 612 1459 7633
intro 7634
dne 7635
mp 604 7631 7636
intro 7637
mp 613 7638 1459
intro 7639
intro 7640
gen 7641
gen 7642
gen 7643
gen 7644
mp 631 7457 7645
intro 7646
s 7467
+ 7648 1
= 7649 7467
imp 7650 89
all 7651
imp 7652 89
spec 196 587 1459
+ 7485 1
= 7655 7467
imp 7656 89
all 7657
imp 7658 89
= 7649 7485
imp 7660 89
all 7661
imp 7662 89
+ 6698 580
s 7664
+ 7665 1
* 793 17
+ 7667 142
= 7666 7668
imp 7669 89
all 7670
imp 7671 89
+ 7668 1
= 7673 5
imp 7674 89
all 7675
imp 7676 89
= 7666 5
imp 7678 89
all 7679
imp 7680 89
imp 7677 7681
imp 7672 7682
* 1567 142
+ 7684 714
s 7685
+ 7686 1
= 7687 17
imp 7688 89
all 7689
imp 7690 89
= 7687 5
imp 7692 89
all 7693
imp 7694 89
imp 123 7695
imp 7691 7696
all 7697
s 587
spec 140 7699 1459
spec 7698 590 7700
spec 7683 587 7701
+ 6269 581
+ 7703 1
= 7704 7485
imp 7705 89
all 7706
imp 7707 89
= 7649 7703
imp 7709 89
all 7710
imp 7711 89
+ 6698 793
= 7666 7713
imp 7714 89
all 7715
imp 7716 89
+ 7713 1
= 7718 5
imp 7719 89
all 7720
imp 7721 89
imp 7722 7681
imp 7717 7723
spec 7698 7087 7700
spec 7724 590 7725
+ 6269 434
+ 7727 1
= 7728 7703
imp 7729 89
all 7730
imp 7731 89
= 7649 7727
imp 7733 89
all 7734
imp 7735 89
+ 6698 581
= 7666 7737
imp 7738 89
all 7739
imp 7740 89
+ 7737 1
= 7742 5
imp 7743 89
all 7744
imp 7745 89
imp 7746 7681
imp 7741 7747
+ 586 394
spec 7698 7749 7700
spec 7748 7087 7750
= 7699 7749
= 7648 1
imp 7753 7681
spec 125 7699 1459
spec 7754 7749 7755
= 1 7727
addS 586 127
law 7758
refl 7749
law 7760
subst 7757 7749 7699 7759 7761
mp 7752 7756 7762
mp 7736 7751 7763
+ 6269 1
= 7765 6269
imp 7766 89
all 7767
imp 7768 89
+ 6698 1
= 7770 6698
imp 7771 89
all 7772
imp 7773 89
+ 6698 5
= 7742 7775
imp 7776 89
all 7777
imp 7778 89
imp 4143 7779
imp 7774 7780
+ 7684 1
= 7782 7684
imp 7783 89
all 7784
imp 7785 89
+ 7684 17
+ 7787 1
+ 7684 5
= 7788 7789
imp 7790 89
all 7791
imp 7792 89
imp 123 7793
imp 7786 7794
all 7795
* 6307 580
+ 7797 1
= 7798 127
imp 7799 89
all 7800
imp 7801 89
+ 7797 17
+ 7803 1
= 7804 150
imp 7805 89
all 7806
imp 7807 89
imp 123 7808
imp 7802 7809
all 7810
all 7811
spec 159 586 1459
spec 7812 586 7813
spec 7796 394 7814
spec 7781 434 7815
spec 107 586 1459
mp 7769 7816 7817
mp 585 7818 1459
mp 7732 7764 7819
mp 7712 7726 7820
+ 870 1
= 7822 7485
imp 7823 89
all 7824
imp 7825 89
= 7704 870
imp 7827 89
all 7828
imp 7829 89
= 7718 7667
imp 7831 89
all 7832
imp 7833 89
+ 7667 1
= 7835 5
imp 7836 89
all 7837
imp 7838 89
imp 7839 7722
imp 7834 7840
+ 7684 1567
+ 7842 1
= 7843 17
imp 7844 89
all 7845
imp 7846 89
= 7843 5
imp 7848 89
all 7849
imp 7850 89
imp 123 7851
imp 7847 7852
all 7853
spec 140 7087 1459
spec 7854 589 7855
spec 7841 590 7856
* 581 183
+ 7858 1
= 7859 870
imp 7860 89
all 7861
imp 7862 89
= 7704 7858
imp 7864 89
all 7865
imp 7866 89
* 793 394
= 7718 7868
imp 7869 89
all 7870
imp 7871 89
+ 7868 1
= 7873 5
imp 7874 89
all 7875
imp 7876 89
imp 7877 7722
imp 7872 7878
spec 7854 7083 7855
spec 7879 589 7880
= 7087 7083
= 7703 1
imp 7883 7722
spec 125 7087 1459
spec 7884 7083 7885
= 1 7858
mulS 434 5
law 7888
refl 7083
law 7890
subst 7887 7083 7087 7889 7891
mp 7882 7886 7892
mp 7867 7881 7893
= 7873 1516
imp 7895 89
all 7896
imp 7897 89
imp 3003 7898
imp 6697 7899
= 4051 1567
imp 7901 89
all 7902
imp 7903 89
* 1567 17
+ 7905 1
= 7906 1568
imp 7907 89
all 7908
imp 7909 89
imp 123 7910
imp 7904 7911
all 7912
+ 6307 1
= 7914 127
imp 7915 89
all 7916
imp 7917 89
* 6307 17
+ 7919 1
= 7920 163
imp 7921 89
all 7922
imp 7923 89
imp 123 7924
imp 7918 7925
all 7926
all 7927
spec 172 434 1459
spec 7928 434 7929
spec 7913 6 7930
spec 7900 1 7931
mp 6693 7932 6731
mp 201 7933 1459
mp 7863 7894 7934
mp 7830 7857 7935
= 590 590
spec 7824 17 1459
mp 7937 7938 7591
intro 7939
mp 7826 7936 7940
mp 7708 7821 7941
mp 7663 7702 7942
= 590 587
= 7485 1
imp 7945 7677
spec 125 590 1459
spec 7946 587 7947
= 1 7467
refl 587
law 7950
subst 7949 587 580 1459 7951
subst 7945 580 587 7952 1459
mp 7944 7948 7953
mp 7659 7943 7954
mp 7653 7654 7955
intro 7956
imp 219 89
spec 359 1 1459
spec 358 5 7959
mp 7958 7960 1459
mp 201 7957 7961
intro 7962
dne 7963
intro 7964
intro 7965
intro 7966
gen 7967
gen 7968
gen 7969
gen 7970
gen 7971
gen 7972
mp 600 7647 7973
intro 7974
= 51 1
imp 7976 89
imp 254 7977
spec 204 51 1459
spec 7978 1 7979
mp 254 1459 1459
intro 7981
intro 7982
mp 266 1459 7983
intro 7984
dne 7985
mp 254 7980 7986
subst 261 1 51 1459 4251
mp 7976 7987 7988
intro 7989
spec 575 1 1459
mp 574 7991 1459
mp 259 7990 7992
intro 7993
intro 7994
gen 7995
mp 579 7975 7996
intro 7997
spec 569 1 1459
spec 568 51 7999
mp 574 8000 1459
mp 97 8001 2314
intro 8002
gen 8003
mp 576 7998 8004
intro 8005
imp 207 136
imp 338 8007
spec 312 5 1459
spec 8008 1 8009
mp 291 8010 1459
mp 207 8011 1459
mp 123 7476 8012
spec 312 1 1459
spec 311 5 8014
mp 258 8015 1459
mp 293 8016 1459
mp 219 8013 8017
mp 119 1459 8018
intro 8019
subst 119 0 5 2612 1459
intro 8021
= 48 17
imp 8023 89
all 8024
imp 8025 89
spec 286 5 1459
subst 510 1 0 1459 1459
mp 8026 8027 8028
mp 292 8022 8029
subst 261 1 5 8030 4251
mp 119 1459 8031
intro 8032
mp 207 8020 8033
intro 8034
dne 8035
mp 119 1459 8036
intro 8037
subst 1188 0 1 4252 1459
intro 8039
spec 286 1 1459
subst 258 5 0 1459 1459
mp 285 8041 8042
mp 206 8040 8043
mp 119 1459 8044
intro 8045
mp 293 8038 8046
intro 8047
dne 8048
intro 8049
intro 8050
gen 8051
gen 8052
mp 570 8006 8053
intro 8054
mp 264 1459 1459
intro 8056
intro 8057
mp 266 1459 8058
intro 8059
dne 8060
spec 263 5 8061
mp 291 8062 1459
= 51 5
spec 7978 5 7979
mp 428 1459 1459
intro 8066
intro 8067
mp 520 1459 8068
intro 8069
dne 8070
mp 428 8065 8071
subst 515 5 51 1459 2611
mp 8064 8072 8073
intro 8074
mp 419 8063 8075
intro 8076
mp 558 1459 8077
mp 559 8078 2336
intro 8079
intro 8080
intro 8081
gen 8082
gen 8083
mp 566 8055 8084
intro 8085
spec 547 1 1459
mp 260 8087 1459
imp 989 89
imp 1111 8089
imp 267 8090
spec 8091 1 1459
mp 267 8092 1459
imp 338 291
imp 2131 8094
spec 342 1 1459
spec 341 5 8096
spec 8095 127 8097
mp 258 8098 1459
mp 2252 8099 1459
mp 989 8093 8100
spec 8095 17 8097
mp 258 8102 1459
mp 2131 8103 1459
mp 510 8101 8104
intro 8105
mp 542 1459 5995
intro 8107
dne 8108
mp 258 8106 8109
intro 8110
mp 267 1459 1459
intro 8112
intro 8113
mp 542 1459 8114
intro 8115
dne 8116
mp 267 8111 8117
intro 8118
mp 543 8119 1459
mp 89 1459 8120
intro 8121
gen 8122
mp 545 8088 8123
intro 8124
dne 8125
intro 8126
dne 8127
intro 8128
intro 8129
gen 8130
intro 8131
gen 8132
gen 8133
mp 557 8086 8134
intro 8135
imp 317 547
all 8137
all 8138
= 7 6
imp 8140 89
all 8141
imp 8142 89
imp 6136 547
spec 8138 208 1459
spec 8144 1 8145
spec 107 208 1459
mp 8143 8146 8147
gen 8148
intro 8149
all 8144
imp 8138 8151
all 8152
= 7 0
imp 8154 89
all 8155
imp 8156 89
imp 8157 547
all 8158
ind 8138
spec 196 1 1459
imp 112 201
imp 713 8162
spec 3006 0 3007
spec 8163 1 8164
mp 8157 8165 1459
mp 112 8166 4181
mp 195 8161 8167
intro 8168
dne 8169
intro 8170
gen 8171
mp 8159 8160 8172
spec 328 1 1459
imp 7977 254
imp 302 8175
spec 225 51 1459
spec 8176 1 8177
mp 302 8178 4186
refl 51
law 8180
subst 259 51 1 1459 8181
mp 259 1459 8182
intro 8183
mp 7977 8179 8184
mp 254 8174 8185
mp 268 8186 1459
imp 267 511
imp 8188 89
imp 8189 89
all 8190
imp 8191 89
imp 929 547
spec 8193 1 1459
mp 317 8194 1459
mp 254 7980 1459
mp 7976 8196 7988
intro 8197
mp 260 8195 8198
imp 267 8089
imp 8200 89
imp 8201 89
all 8202
imp 8203 89
spec 8202 1 1459
mp 510 8112 8104
intro 8206
mp 8189 8205 8207
intro 8208
intro 8209
mp 258 8210 8109
intro 8211
mp 267 8212 8117
intro 8213
mp 543 8214 1459
mp 8204 1459 8215
intro 8216
gen 8217
mp 545 8199 8218
intro 8219
dne 8220
intro 8221
mp 317 1459 1459
intro 8223
intro 8224
mp 319 1459 8225
intro 8226
dne 8227
mp 317 8222 8228
intro 8229
mp 319 1459 7983
intro 8231
dne 8232
mp 254 8230 8233
intro 8234
mp 320 1459 1459
intro 8236
intro 8237
mp 322 1459 8238
intro 8239
dne 8240
mp 320 8235 8241
intro 8242
mp 322 1459 5995
intro 8244
dne 8245
mp 258 8243 8246
intro 8247
mp 323 8248 1459
mp 8192 1459 8249
intro 8250
gen 8251
mp 325 8187 8252
intro 8253
dne 8254
mp 546 1459 8255
intro 8256
imp 92 89
imp 267 8258
imp 8259 89
spec 544 1 1459
mp 92 8112 6235
intro 8262
mp 8260 8261 8263
intro 8264
mp 546 1459 8265
intro 8266
mp 268 8257 8267
intro 8268
dne 8269
mp 546 1459 8270
intro 8271
* 249 1
= 8273 5
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 541 8278
imp 8279 89
spec 544 249 1459
mp 541 1459 1459
spec 102 249 1459
subst 8277 0 1 4252 8283
mp 8277 8282 8284
intro 8285
mp 8280 8281 8286
intro 8287
mp 546 1459 8288
intro 8289
mp 207 8272 8290
intro 8291
dne 8292
intro 8293
intro 8294
imp 1139 547
spec 8296 1 1459
imp 136 201
imp 3427 8298
spec 3006 5 3007
spec 8299 17 8300
mp 317 8301 1459
= 480 6
imp 8303 89
all 8304
imp 8305 89
imp 8306 136
spec 247 5 1459
spec 8307 17 8308
mp 604 8309 1459
mp 1265 8302 8310
mp 929 8297 8311
intro 8312
gen 8313
mp 8138 8295 8314
intro 8315
gen 8316
intro 8317
gen 8318
mp 8153 8173 8319
mp 8139 8150 8320
mp 548 8136 8321
intro 8322
= 8 51
imp 8324 89
all 8325
imp 8326 89
imp 534 89
imp 8327 8328
imp 254 8329
all 8330
s 249
+ 8332 1
* 249 249
= 8333 8334
imp 8335 89
all 8336
imp 8337 89
= 8333 368
imp 8339 89
all 8340
imp 8341 89
imp 219 8328
imp 254 8343
all 8344
imp 8345 541
imp 8342 8346
imp 530 8347
spec 525 249 1459
spec 8348 51 8349
+ 249 0
= 8351 249
spec 528 0 1459
= 8351 1
+ 51 51
= 1 8355
= 8355 1
+ 51 0
s 8358
= 8359 208
add0 51
law 8361
refl 8359
law 8363
subst 8360 8358 51 8362 8364
addS 51 0
law 8366
subst 8357 8359 249 8365 8367
refl 8355
law 8369
subst 8356 8355 249 8368 8370
refl 249
law 8372
subst 535 249 8355 8371 8373
+ 8355 0
add0 8355
law 8376
+ 1 0
= 8351 8378
refl 8351
law 8380
subst 8379 249 8355 8371 8381
subst 8354 8375 8355 8377 8382
subst 8354 8355 249 8374 8383
mp 8352 8353 8384
intro 8385
mp 530 8350 8386
+ 8332 51
= 8388 8334
spec 8336 51 1459
= 8388 1
+ 51 8355
+ 51 8392
= 1 8334
= 8334 1
* 8355 8355
= 8396 1
+ 8355 8355
+ 8355 1
+ 51 298
= 8399 8400
+ 51 5
+ 8402 1
+ 51 8
= 8403 8404
all 8405
spec 23 51 1459
spec 8406 51 8407
spec 8401 8355 8408
* 51 8355
+ 8410 8410
= 8411 1
+ 8355 8410
= 8413 8399
= 8410 1
+ 350 350
= 8416 1
+ 51 350
= 8418 298
spec 56 51 1459
refl 8418
law 8421
subst 8419 350 51 8420 8422
+ 1 350
= 8416 8424
refl 8416
law 8426
subst 8425 350 51 8420 8427
subst 8417 8418 8355 8423 8428
* 51 298
+ 350 55
= 8430 8431
* 51 8
+ 695 55
= 8433 8434
all 8435
spec 74 51 1459
spec 8436 51 8437
spec 8432 51 8438
subst 8415 8416 8355 8429 8439
refl 8413
law 8441
subst 8414 8410 8355 8440 8442
+ 1 8410
= 8411 8444
refl 8411
law 8446
subst 8445 8410 8355 8440 8447
subst 8412 8413 8398 8443 8448
* 8355 1
+ 55 55
= 8450 8451
* 8402 1
+ 55 59
= 8453 8454
all 8455
spec 80 51 1459
spec 8456 51 8457
spec 8452 8355 8458
subst 8397 8411 8398 8449 8459
subst 8397 8398 8393 8409 8460
* 8355 249
= 8462 8450
refl 8462
law 8464
subst 8463 249 8355 8371 8465
* 1 249
= 8334 8467
refl 8334
law 8469
subst 8468 249 8355 8371 8470
subst 8395 8462 8396 8466 8471
subst 8395 8396 8393 8461 8472
subst 8394 8334 8393 8473 8470
+ 8392 51
= 8475 1
+ 8355 51
+ 51 8477
= 8478 298
spec 8401 51 8408
refl 8478
law 8481
subst 8479 8477 8392 8480 8482
+ 8392 1
+ 51 8399
= 8484 8485
spec 8406 8355 8407
spec 8486 51 8487
subst 8476 8478 8393 8483 8488
+ 1 51
= 8388 8490
= 8332 1
s 8355
= 1 8477
= 8477 1
s 8375
= 8496 208
refl 8496
law 8498
subst 8497 8375 8355 8377 8499
addS 8355 0
law 8501
subst 8495 8496 8493 8500 8502
refl 8477
law 8504
subst 8494 8477 8493 8503 8505
= 8332 208
refl 8332
law 8508
subst 8507 249 8355 8371 8509
subst 8492 8493 8477 8506 8510
subst 8492 8477 8392 8480 8511
refl 8388
law 8513
subst 8491 8332 8392 8512 8514
subst 8391 8475 8393 8489 8515
subst 8391 8393 8334 8474 8516
mp 8389 8390 8517
intro 8518
mp 8338 8387 8519
= 250 51
imp 8521 89
all 8522
imp 8523 89
spec 196 51 1459
imp 123 254
imp 428 8526
all 8527
spec 140 249 1459
spec 8528 1 8529
spec 8527 51 8530
mp 254 8531 1459
mp 8327 8532 1459
mp 8524 8525 8533
intro 8534
intro 8535
intro 8536
gen 8537
mp 8331 8520 8538
mp 541 8323 8539
intro 8540
= 374 142
imp 8542 89
all 8543
imp 8544 89
= 435 368
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 8545 8550
imp 8551 89
imp 8552 123
all 8553
imp 8554 511
imp 254 8555
all 8556
imp 8557 89
imp 428 8558
imp 8559 89
imp 521 8560
imp 8560 521
imp 8562 89
imp 8561 8563
spec 505 5 1459
mp 8562 1459 1459
intro 8566
intro 8567
mp 8564 8565 8568
intro 8569
dne 8570
imp 5884 8089
imp 254 8572
spec 8573 1 1459
mp 254 8574 1459
imp 3003 89
imp 8576 5884
spec 363 5 1459
spec 8577 1 8578
imp 8552 89
all 8580
spec 416 17 1459
= 435 142
imp 8583 89
all 8584
imp 8585 89
spec 196 127 1459
* 394 394
+ 8588 1
= 8589 142
imp 8590 89
all 8591
imp 8592 89
= 435 8588
imp 8594 89
all 8595
imp 8596 89
* 434 434
= 3985 8598
imp 8599 89
all 8600
imp 8601 89
+ 8598 1
= 8603 5
imp 8604 89
all 8605
imp 8606 89
imp 8607 4143
imp 8602 8608
= 4038 17
imp 8610 89
all 8611
imp 8612 89
= 4038 5
imp 8614 89
all 8615
imp 8616 89
imp 123 8617
imp 8613 8618
all 8619
* 183 183
spec 140 394 1459
spec 8620 8621 8622
spec 8609 127 8623
mp 8597 8624 1459
= 8589 365
imp 8626 89
all 8627
imp 8628 89
= 8603 470
imp 8630 89
all 8631
imp 8632 89
= 471 5
imp 8634 89
all 8635
imp 8636 89
imp 8637 8607
imp 8633 8638
* 581 581
+ 8640 1
= 8641 17
imp 8642 89
all 8643
imp 8644 89
= 8641 5
imp 8646 89
all 8647
imp 8648 89
imp 123 8649
imp 8645 8650
all 8651
* 1 1
spec 140 8621 1459
spec 8652 8653 8654
spec 8639 127 8655
= 8603 69
imp 8657 89
all 8658
imp 8659 89
imp 3895 8660
imp 6535 8661
= 3985 127
imp 8663 89
all 8664
imp 8665 89
= 7765 163
imp 8667 89
all 8668
imp 8669 89
imp 123 8670
imp 8666 8671
all 8672
= 4038 127
imp 8674 89
all 8675
imp 8676 89
= 7835 163
imp 8678 89
all 8679
imp 8680 89
imp 123 8681
imp 8677 8682
all 8683
all 8684
spec 172 183 1459
spec 8685 1 8686
spec 8673 183 8687
spec 8662 1 8688
imp 136 3895
imp 439 8690
= 3985 17
imp 8692 89
all 8693
imp 8694 89
imp 123 4143
imp 8695 8696
all 8697
spec 140 183 1459
spec 8698 5 8699
spec 8691 1 8700
mp 2999 8701 1459
= 374 580
imp 8703 89
all 8704
imp 8705 89
= 3985 368
imp 8707 89
all 8708
imp 8709 89
imp 8710 89
imp 8706 8711
imp 8712 89
imp 8713 136
spec 8714 1 1459
mp 8552 8715 1459
mp 123 8702 8716
mp 3003 8689 8717
mp 3003 8718 8717
mp 8629 8656 8719
mp 8545 1459 1459
intro 8721
intro 8722
mp 8551 1459 8723
intro 8724
dne 8725
mp 8545 8720 8726
mp 8593 8625 8727
mp 8586 8587 8728
mp 89 1459 8729
intro 8730
gen 8731
mp 8581 8582 8732
intro 8733
dne 8734
intro 8735
mp 361 8579 8736
mp 219 8575 8737
mp 510 8738 1459
intro 8739
intro 8740
intro 8741
gen 8742
mp 8557 8066 8743
intro 8744
mp 8560 8571 8745
intro 8746
intro 8747
intro 8748
gen 8749
gen 8750
mp 526 8541 8751
intro 8752
mp 254 1459 7986
imp 487 89
all 8755
spec 416 5 1459
imp 3003 268
imp 1391 8758
imp 338 8759
spec 432 5 1459
spec 8760 17 8761
mp 2131 8762 1459
mp 428 8763 1459
imp 201 3003
imp 3962 8765
spec 6538 208 6539
spec 8766 17 8767
imp 136 8306
spec 190 5 1459
spec 8769 1 8770
imp 8552 136
spec 8772 1 1459
mp 487 8773 1459
mp 123 8771 8774
mp 188 8768 8775
imp 8552 1139
spec 468 17 1459
mp 1391 1459 1459
intro 8779
intro 8780
mp 1396 1459 8781
intro 8782
dne 8783
mp 1391 8778 8784
spec 8777 1 8785
mp 487 8786 1459
mp 929 8776 8787
mp 3427 8764 8788
mp 1397 8789 1459
mp 89 1459 8790
intro 8791
gen 8792
mp 8756 8757 8793
intro 8794
dne 8795
intro 8796
intro 8797
intro 8798
gen 8799
mp 497 8754 8800
intro 8801
intro 8802
mp 501 1459 8803
mp 254 8174 1459
mp 268 8805 1459
imp 8713 123
all 8807
imp 8808 8089
imp 254 8809
spec 8810 1 1459
spec 296 1 1459
spec 295 17 8812
= 64 17
spec 508 5 1459
= 2116 1
subst 8816 59 17 1459 2034
mp 8814 8815 8817
intro 8818
mp 510 8813 8819
= 298 249
imp 8821 89
all 8822
imp 8823 89
imp 254 302
imp 8824 8825
spec 3900 249 3901
spec 8826 17 8827
spec 117 51 1459
mp 8824 8828 8829
mp 1391 8830 1459
mp 950 4270 8831
mp 3016 8832 4289
intro 8833
mp 1284 8820 8834
mp 206 8835 4183
intro 8836
mp 3023 4182 8837
mp 302 8178 8838
imp 3003 1189
spec 204 5 1459
spec 8840 17 8841
mp 3427 8842 1459
spec 53 5 1459
subst 2918 51 1 7988 8844
subst 2027 59 5 8845 2033
subst 1188 59 17 1459 8846
mp 1226 8843 8847
intro 8848
mp 259 8849 8182
intro 8850
mp 7977 8839 8851
mp 254 8811 8852
= 471 142
imp 8854 89
all 8855
imp 8856 89
* 127 127
+ 8858 1
= 8859 580
imp 8860 89
all 8861
imp 8862 89
imp 8863 8714
= 471 714
imp 8865 89
all 8866
imp 8867 89
= 374 714
imp 8869 89
all 8870
imp 8871 89
= 4038 368
imp 8873 89
all 8874
imp 8875 89
imp 8876 89
imp 8872 8877
imp 8878 89
imp 8879 123
imp 8868 8880
all 8881
spec 491 127 1459
spec 8882 5 8883
spec 8864 1 8884
all 1143
imp 8886 89
= 471 1140
imp 8888 89
all 8889
imp 8890 89
= 8859 1172
imp 8892 89
all 8893
imp 8894 89
= 3569 5
imp 8896 89
all 8897
imp 8898 89
= 8859 5
imp 8900 89
all 8901
imp 8902 89
imp 8899 8903
imp 8895 8904
* 142 142
+ 8906 1
= 8907 17
imp 8908 89
all 8909
imp 8910 89
= 8907 5
imp 8912 89
all 8913
imp 8914 89
imp 123 8915
imp 8911 8916
all 8917
spec 140 365 1459
spec 8918 69 8919
spec 8905 127 8920
= 128 142
imp 8922 89
all 8923
imp 8924 89
= 8859 1071
imp 8926 89
all 8927
imp 8928 89
imp 136 8929
imp 8925 8930
= 143 580
imp 8932 89
all 8933
imp 8934 89
= 162 1038
imp 8936 89
all 8937
imp 8938 89
imp 123 8939
imp 8935 8940
all 8941
= 3472 163
imp 8943 89
all 8944
imp 8945 89
imp 123 8946
imp 3944 8947
all 8948
all 8949
spec 172 5 1459
spec 8950 17 8951
spec 8942 5 8952
spec 8931 5 8953
imp 132 89
imp 2993 89
imp 8956 2966
spec 221 17 1459
spec 8957 5 8958
mp 8955 8959 1459
mp 1265 8954 8960
mp 2860 8961 2886
mp 8891 8921 8962
= 69 127
imp 3622 8899
spec 125 69 1459
spec 8965 127 8966
mp 8964 8967 1459
mp 8887 8963 8968
mp 8857 8885 8969
mp 8552 8970 1459
intro 8971
gen 8972
mp 8554 8853 8973
mp 510 8974 8819
mp 89 1459 8975
intro 8976
all 8772
spec 8810 5 1459
mp 428 8979 1459
= 8859 142
imp 8981 89
all 8982
imp 8983 89
= 8907 580
imp 8985 89
all 8986
imp 8987 89
imp 8713 2993
imp 8988 8989
spec 8882 17 8883
spec 8990 1 8991
= 8859 1140
imp 8993 89
all 8994
imp 8995 89
= 8907 1172
imp 8997 89
all 8998
imp 8999 89
imp 8899 8915
imp 9000 9001
* 580 580
+ 9003 1
= 9004 17
imp 9005 89
all 9006
imp 9007 89
= 9004 5
imp 9009 89
all 9010
imp 9011 89
imp 123 9012
imp 9008 9013
all 9014
spec 140 470 1459
spec 9015 69 9016
spec 9002 127 9017
= 143 142
imp 9019 89
all 9020
imp 9021 89
= 8907 1071
imp 9023 89
all 9024
imp 9025 89
imp 2993 9026
imp 9022 9027
= 3472 1038
imp 9029 89
all 9030
imp 9031 89
imp 123 9032
imp 5838 9033
all 9034
= 3945 127
imp 9036 89
all 9037
imp 9038 89
= 5780 163
imp 9040 89
all 9041
imp 9042 89
imp 123 9043
imp 9039 9044
all 9045
all 9046
spec 172 17 1459
spec 9047 17 9048
spec 9035 17 9049
spec 9028 5 9050
spec 107 17 1459
mp 2864 9051 9052
mp 132 9053 1459
mp 8996 9018 9054
mp 8887 9055 8968
mp 8984 8992 9056
mp 8552 9057 1459
intro 9058
gen 9059
mp 8978 8980 9060
mp 2131 9061 1459
mp 89 1459 9062
intro 9063
mp 215 8977 9064
intro 9065
dne 9066
mp 89 1459 9067
intro 9068
gen 9069
mp 257 1459 9070
intro 9071
dne 9072
intro 9073
mp 317 9074 8228
intro 9075
mp 254 9076 8233
intro 9077
mp 320 9078 8241
intro 9079
mp 258 9080 8246
intro 9081
mp 323 9082 1459
mp 89 1459 9083
intro 9084
gen 9085
mp 325 8806 9086
intro 9087
dne 9088
intro 9089
dne 9090
intro 9091
mp 497 1459 1459
intro 9093
intro 9094
mp 499 1459 9095
intro 9096
dne 9097
mp 497 9092 9098
intro 9099
mp 499 1459 7983
intro 9101
dne 9102
mp 254 9100 9103
intro 9104
mp 500 9105 1459
intro 9106
mp 502 8804 9107
intro 9108
gen 9109
mp 506 8753 9110
intro 9111
spec 363 1 1459
spec 362 5 9113
= 480 127
imp 9115 89
all 9116
imp 9117 89
spec 196 17 1459
+ 368 1
= 9120 127
imp 9121 89
all 9122
imp 9123 89
= 435 8621
imp 9125 89
all 9126
imp 9127 89
+ 8621 1
= 9129 5
imp 9130 89
all 9131
imp 9132 89
imp 9133 3895
imp 9128 9134
* 208 208
spec 8698 9136 8699
spec 9135 17 9137
mp 484 1459 1459
intro 9139
intro 9140
mp 486 1459 9141
intro 9142
dne 9143
mp 484 9138 9144
= 9120 470
imp 9146 89
all 9147
imp 9148 89
= 9129 8858
imp 9150 89
all 9151
imp 9152 89
imp 8903 9133
imp 9153 9154
= 8589 17
imp 9156 89
all 9157
imp 9158 89
= 8589 5
imp 9160 89
all 9161
imp 9162 89
imp 123 9163
imp 9159 9164
all 9165
spec 140 9136 1459
spec 9166 365 9167
spec 9155 17 9168
= 9129 163
imp 9170 89
all 9171
imp 9172 89
imp 201 9173
imp 3427 9174
= 480 142
imp 9176 89
all 9177
imp 9178 89
* 394 17
+ 9180 1
= 9181 1071
imp 9182 89
all 9183
imp 9184 89
imp 123 9185
imp 9179 9186
all 9187
* 434 17
+ 9189 1
= 9190 163
imp 9191 89
all 9192
imp 9193 89
imp 123 9194
imp 439 9195
all 9196
all 9197
spec 172 208 1459
spec 9198 5 9199
spec 9188 208 9200
spec 9175 5 9201
mp 317 9202 1459
mp 317 9203 1459
mp 9149 9169 9204
mp 475 9205 1459
mp 9124 9145 9206
mp 9118 9119 9207
intro 9208
mp 318 9114 9209
intro 9210
intro 9211
gen 9212
gen 9213
gen 9214
mp 492 9112 9215
intro 9216
imp 487 929
imp 1391 9218
spec 465 5 1459
spec 9219 1 9220
mp 428 9221 1459
mp 393 9222 1459
intro 9223
gen 9224
intro 9225
gen 9226
mp 469 9217 9227
intro 9228
imp 5880 929
spec 359 5 1459
spec 9230 1 9231
= 184 17
imp 9233 89
all 9234
imp 9235 89
spec 196 5 1459
= 471 17
imp 9238 89
all 9239
imp 9240 89
= 184 470
imp 9242 89
all 9243
imp 9244 89
= 480 8858
imp 9246 89
all 9247
imp 9248 89
imp 8903 3003
imp 9249 9250
spec 6538 365 6539
spec 9251 5 9252
spec 461 5 1459
mp 428 9254 1459
mp 9245 9253 9255
= 471 365
imp 9257 89
all 9258
imp 9259 89
= 8859 470
imp 9261 89
all 9262
imp 9263 89
imp 8637 8903
imp 9264 9265
spec 8918 8653 8919
spec 9266 5 9267
= 8859 69
imp 9269 89
all 9270
imp 9271 89
imp 136 9272
imp 132 9273
spec 8950 1 8951
spec 170 5 9275
spec 9274 1 9276
mp 123 9277 1459
mp 123 9278 1459
mp 9260 9268 9279
mp 386 1459 1459
intro 9281
intro 9282
mp 392 1459 9283
intro 9284
dne 9285
mp 386 9280 9286
mp 9241 9256 9287
mp 9236 9237 9288
intro 9289
mp 215 9232 9290
intro 9291
intro 9292
gen 9293
gen 9294
mp 466 9229 9295
intro 9296
+ 696 1
= 9298 365
imp 9299 89
all 9300
imp 9301 89
= 7 696
imp 9303 89
all 9304
imp 9305 89
= 184 6391
imp 9307 89
all 9308
imp 9309 89
+ 6391 1
= 9311 5
imp 9312 89
all 9313
imp 9314 89
imp 9315 201
imp 9310 9316
s 55
spec 3006 9318 3007
spec 9317 8653 9319
= 208 9318
= 6 1
imp 9322 201
spec 125 208 1459
spec 9323 9318 9324
= 1 696
= 696 1
spec 15 1 1459
spec 14 51 9328
+ 5 51
= 1 9330
= 9330 1
s 8378
s 4672
= 9334 208
add0 1
law 9336
refl 9333
law 9338
subst 9335 8378 1 9337 9339
addS 1 0
law 9341
subst 9332 9333 208 9340 9342
refl 8490
law 9344
subst 9331 8490 208 9343 9345
= 696 208
spec 56 1 1459
refl 9318
law 9349
subst 9347 55 1 9348 9350
subst 9327 208 8490 9346 9351
subst 9327 8490 298 9329 9352
subst 9326 9318 298 9353 9350
subst 9322 8490 298 9329 9346
subst 9322 298 9318 9354 9355
mp 9321 9325 9356
mp 9306 9320 9357
= 9311 470
imp 9359 89
all 9360
imp 9361 89
imp 8637 9315
imp 9362 9363
+ 7179 1
= 9365 17
imp 9366 89
all 9367
imp 9368 89
= 9365 5
imp 9370 89
all 9371
imp 9372 89
imp 123 9373
imp 9369 9374
all 9375
spec 140 9318 1459
spec 9376 8653 9377
spec 9364 8653 9378
= 9311 69
imp 9380 89
all 9381
imp 9382 89
imp 123 9383
imp 443 9384
imp 428 9385
= 9311 163
imp 9387 89
all 9388
imp 9389 89
imp 123 9390
imp 443 9391
imp 1391 9392
all 9393
all 9394
spec 455 51 1459
spec 9395 1 9396
spec 9394 1 9397
spec 9386 1 9398
mp 254 9399 1459
spec 8826 1 8827
mp 8824 9401 8829
mp 254 9402 1459
mp 302 9400 9403
spec 107 1 1459
mp 107 9404 9405
mp 9302 9379 9406
= 8653 8653
= 365 1
imp 9409 8637
spec 125 8653 1459
spec 9410 8653 9411
refl 8653
law 9413
mp 9408 9412 9414
mp 378 9407 9415
mp 9302 9358 9416
intro 9417
gen 9418
mp 462 9297 9419
intro 9420
= 445 9189
imp 9422 89
all 9423
imp 9424 89
s 2649
+ 9426 1
* 581 127
= 9427 9428
imp 9429 89
all 9430
imp 9431 89
+ 9428 1
= 9433 5
imp 9434 89
all 9435
imp 9436 89
= 9427 5
imp 9438 89
all 9439
imp 9440 89
imp 9437 9441
imp 9432 9442
* 714 142
s 9444
+ 9445 1
= 9446 17
imp 9447 89
all 9448
imp 9449 89
= 9446 5
imp 9451 89
all 9452
imp 9453 89
imp 123 9454
imp 9450 9455
all 9456
s 163
spec 140 9458 1459
spec 9457 3990 9459
spec 9443 70 9460
+ 161 51
+ 9462 1
= 9463 9189
imp 9464 89
all 9465
imp 9466 89
= 445 9462
imp 9468 89
all 9469
imp 9470 89
+ 2649 51
= 9427 9472
imp 9473 89
all 9474
imp 9475 89
+ 9472 1
= 9477 5
imp 9478 89
all 9479
imp 9480 89
imp 9481 9441
imp 9476 9482
+ 163 51
spec 9457 9484 9459
spec 9483 3990 9485
= 9458 9484
= 444 1
imp 9488 9441
spec 125 9458 1459
spec 9489 9484 9490
+ 51 2388
= 1 9462
= 9462 1
+ 2388 51
+ 1316 1
+ 1 1316
= 9496 9497
spec 15 2388 1459
spec 9498 51 9499
= 9462 8490
refl 9484
law 9502
subst 9501 163 2388 2693 9503
subst 9494 9495 9492 9500 9504
subst 9493 9484 9492 9505 9503
s 2388
+ 1316 51
= 1 9508
= 9508 1
+ 2388 0
s 9511
+ 1316 0
s 9513
= 9514 208
add0 2388
law 9516
refl 9512
law 9518
subst 9515 9511 2388 9517 9519
addS 2388 0
law 9521
subst 9510 9512 9507 9520 9522
refl 9495
law 9524
subst 9509 9495 9507 9523 9525
= 444 208
refl 9458
law 9528
subst 9527 163 2388 2693 9529
subst 9488 9507 9495 9526 9530
subst 9488 9495 9492 9500 9531
subst 9488 9492 9484 9506 9532
mp 9487 9491 9533
mp 9471 9486 9534
+ 161 17
+ 9536 1
= 9537 9189
imp 9538 89
all 9539
imp 9540 89
= 9463 9536
imp 9542 89
all 9543
imp 9544 89
+ 2649 127
= 9477 9546
imp 9547 89
all 9548
imp 9549 89
+ 9546 1
= 9551 5
imp 9552 89
all 9553
imp 9554 89
imp 9555 9481
imp 9550 9556
+ 9444 51
+ 9558 1
= 9559 17
imp 9560 89
all 9561
imp 9562 89
= 9559 5
imp 9564 89
all 9565
imp 9566 89
imp 123 9567
imp 9563 9568
all 9569
+ 163 5
spec 140 9484 1459
spec 9570 9571 9572
spec 9557 3990 9573
= 162 161
imp 9575 89
all 9576
imp 9577 89
+ 2649 1
= 9579 2649
imp 9580 89
all 9581
imp 9582 89
+ 2649 5
= 9477 9584
imp 9585 89
all 9586
imp 9587 89
imp 302 9588
imp 9583 9589
+ 9444 1
= 9591 9444
imp 9592 89
all 9593
imp 9594 89
+ 9444 17
+ 9596 1
+ 9444 5
= 9597 9598
imp 9599 89
all 9600
imp 9601 89
imp 123 9602
imp 9595 9603
all 9604
* 798 580
+ 9606 1
= 9607 127
imp 9608 89
all 9609
imp 9610 89
+ 9606 17
+ 9612 1
= 9613 150
imp 9614 89
all 9615
imp 9616 89
imp 123 9617
imp 9611 9618
all 9619
all 9620
spec 159 163 1459
spec 9621 163 9622
spec 9605 51 9623
spec 9590 5 9624
spec 107 163 1459
mp 9578 9625 9626
mp 443 9627 1459
mp 9545 9574 9628
= 9571 3990
= 9536 1
imp 9631 9555
spec 125 9571 1459
spec 9632 3990 9633
+ 5 2388
= 1 9189
= 9189 1
+ 51 127
* 9638 5
+ 51 142
* 9640 17
= 9641 1
+ 695 163
+ 6390 161
= 9644 1
+ 5 163
+ 17 161
= 9647 25
refl 9646
law 9649
subst 9648 163 2388 2693 9650
+ 1 161
= 9644 9652
spec 56 5 1459
refl 9643
law 9655
subst 9653 695 5 9654 9656
subst 9645 9646 9635 9651 9657
* 9640 1
+ 55 1073
= 9659 9660
spec 8456 127 8457
spec 9661 5 9662
subst 9642 9643 9635 9658 9663
= 9189 2028
= 434 1
+ 127 51
spec 4756 51 4757
+ 142 51
= 1 9669
= 9669 1
s 3411
+ 142 0
s 9673
= 9674 208
refl 9672
law 9676
subst 9675 3411 127 3413 9677
addS 127 0
law 9679
subst 9671 9672 394 9678 9680
refl 9667
law 9682
subst 9670 9667 394 9681 9683
subst 9666 9667 9638 9668 9684
refl 3990
law 9686
subst 9665 394 9638 9685 9687
subst 9637 9639 9635 9664 9688
subst 9636 3990 9635 9689 9687
+ 2388 5
spec 9498 5 9499
= 9536 42
refl 9571
law 9694
subst 9693 163 2388 2693 9695
subst 9631 9691 9635 9692 9696
subst 9631 9635 3990 9690 9697
mp 9630 9634 9698
mp 9541 9629 9699
mp 9467 9535 9700
mp 9425 9461 9701
= 3985 142
imp 9703 89
all 9704
imp 9705 89
= 9433 1071
imp 9707 89
all 9708
imp 9709 89
imp 136 9710
imp 9706 9711
= 4038 580
imp 9713 89
all 9714
imp 9715 89
= 7835 1038
imp 9717 89
all 9718
imp 9719 89
imp 123 9720
imp 9716 9721
all 9722
= 4051 127
imp 9724 89
all 9725
imp 9726 89
= 7906 163
imp 9728 89
all 9729
imp 9730 89
imp 123 9731
imp 9727 9732
all 9733
all 9734
spec 172 394 1459
spec 9735 17 9736
spec 9723 5 9737
spec 9712 1 9738
mp 439 9739 1459
mp 123 9740 1459
mp 9194 9702 9741
intro 9742
intro 9743
intro 9744
gen 9745
gen 9746
gen 9747
gen 9748
mp 456 9421 9749
intro 9750
imp 7151 89
imp 1189 268
imp 9752 9753
imp 338 9754
spec 423 5 1459
spec 9755 1 9756
mp 291 9757 1459
mp 428 8065 1459
mp 8064 9759 8073
intro 9760
mp 419 9758 9761
spec 8840 1 8841
mp 201 9763 1459
mp 202 9762 9764
intro 9765
intro 9766
intro 9767
gen 9768
gen 9769
mp 433 9751 9770
intro 9771
mp 419 8063 1459
mp 119 1459 9773
intro 9774
intro 9775
intro 9776
intro 9777
gen 9778
gen 9779
mp 424 9772 9780
intro 9781
= 374 183
imp 9783 89
all 9784
imp 9785 89
= 7014 368
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9786 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 416 9796
all 9797
= 374 0
imp 9799 89
all 9800
imp 9801 89
= 298 368
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9802 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
ind 416
spec 9810 0 1459
mp 357 9814 1459
intro 9815
mp 9812 9813 9816
= 374 434
imp 9818 89
all 9819
imp 9820 89
+ 818 1
= 9822 368
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
imp 9821 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 487 9832
spec 412 5 1459
spec 9833 1 9834
mp 393 9835 1459
mp 410 1459 9836
intro 9837
gen 9838
mp 415 1459 9839
intro 9840
dne 9841
intro 9842
gen 9843
mp 9798 9817 9844
mp 417 9782 9845
intro 9846
= 9120 183
imp 9848 89
all 9849
imp 9850 89
s 6
* 9852 9852
= 7014 9853
imp 9854 89
all 9855
imp 9856 89
imp 9857 89
imp 9851 9858
imp 9859 89
spec 408 208 1459
* 718 718
= 7 9862
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
imp 9133 9867
imp 9868 89
= 8 8621
imp 9870 89
all 9871
imp 9872 89
= 368 1
imp 9873 9874
imp 9133 9875
spec 229 9136 1459
spec 9876 6 9877
imp 7037 89
= 8 394
imp 9880 89
all 9881
imp 9882 89
imp 9879 9883
spec 363 6 1459
spec 9884 9136 9885
mp 9791 9886 1459
mp 9851 9878 9887
mp 390 1459 1459
intro 9889
intro 9890
mp 392 1459 9891
intro 9892
dne 9893
mp 390 9888 9894
spec 381 208 1459
subst 9869 9136 6 9895 9896
mp 9860 9861 9897
intro 9898
mp 410 1459 9899
intro 9900
spec 408 1 1459
= 25 183
imp 9903 89
all 9904
imp 9905 89
imp 136 8637
imp 475 9907
= 8859 17
imp 9909 89
all 9910
imp 9911 89
imp 123 8903
imp 9912 9913
all 9914
spec 140 8653 1459
spec 9915 5 9916
spec 9908 6 9917
mp 386 9918 9286
spec 117 5 1459
mp 9906 9919 9920
mp 9786 1459 9921
mp 9790 9922 1459
intro 9923
mp 9793 9902 9924
intro 9925
mp 410 1459 9926
intro 9927
mp 9791 9901 9928
intro 9929
dne 9930
intro 9931
gen 9932
gen 9933
mp 413 9847 9934
intro 9935
spec 107 8653 1459
mp 378 1459 9937
spec 372 1 1459
mp 372 9938 9939
intro 9940
gen 9941
mp 382 9936 9942
intro 9943
s 8653
+ 1 1
+ 9945 9946
= 9947 9136
spec 370 9946 1459
+ 5 5
+ 366 9950
= 9951 1
+ 1 8653
+ 1 9953
+ 51 9954
= 1 368
* 298 298
* 8402 8402
= 9958 1
+ 298 9953
spec 8406 1 8407
spec 8405 9953 9961
* 1 298
+ 8430 9963
* 51 8402
* 5 8402
+ 9965 9966
= 9967 1
+ 298 9963
+ 8402 9966
= 9970 8403
= 9966 1
+ 52 8653
* 5 51
+ 9974 365
+ 1 365
= 9975 9976
spec 53 1 1459
refl 9973
law 9979
subst 9977 52 1 9978 9980
* 5 298
+ 9974 59
= 9982 9983
spec 74 1 1459
spec 73 51 9985
spec 9984 1 9986
subst 9972 9973 9953 9981 9987
refl 9969
law 9989
subst 9971 9963 9953 9988 9990
+ 1 9966
= 9967 9992
= 9965 1
+ 350 695
= 9995 1
+ 51 55
+ 51 695
= 9998 298
refl 9997
law 10000
subst 9999 55 1 9348 10001
+ 1 695
= 9995 10003
refl 8431
law 10005
subst 10004 350 51 8420 10006
subst 9996 9997 298 10002 10007
spec 8432 1 8438
subst 9994 8431 298 10008 10009
refl 9964
law 10011
subst 9993 8430 298 10010 10012
subst 9968 9969 9960 9991 10013
spec 8456 1 8457
spec 8455 298 10015
subst 9959 9964 9960 10014 10016
subst 9959 9960 9955 9962 10017
* 298 208
* 8402 6
= 10020 8453
refl 10019
law 10022
subst 10021 208 298 9355 10023
* 1 6
= 368 10025
refl 9136
law 10027
subst 10026 208 298 9355 10028
subst 9874 10019 9957 10024 10029
subst 9874 9957 9955 10018 10030
subst 9956 9136 9955 10031 10028
+ 51 8653
+ 10033 9946
+ 51 365
+ 10035 9950
= 10036 1
+ 8653 9946
+ 51 10038
+ 365 9950
+ 51 10040
= 10041 298
= 10040 1
+ 8653 1
+ 1 10044
+ 365 5
+ 5 10046
= 10047 8
= 374 9976
spec 15 8653 1459
spec 10049 1 10050
refl 10045
law 10052
subst 10048 10044 9953 10051 10053
+ 365 8
+ 5 374
= 10055 10056
+ 470 8
+ 5 471
= 10058 10059
all 10060
spec 34 8653 1459
spec 10061 1 10062
spec 10057 1 10063
subst 10043 10045 9954 10054 10064
refl 10039
law 10066
subst 10042 10038 9954 10065 10067
+ 10035 1
+ 51 374
= 10069 10070
spec 8406 8653 8407
spec 10071 9946 10072
subst 10037 10039 9955 10068 10073
+ 1 9950
= 9951 10075
= 366 1
+ 8653 51
spec 10049 51 10050
+ 365 51
= 1 10080
= 10080 1
+ 8653 0
s 10083
+ 365 0
s 10085
= 10086 208
add0 8653
law 10088
refl 10084
law 10090
subst 10087 10083 8653 10089 10091
addS 8653 0
law 10093
subst 10082 10084 9945 10092 10094
refl 10078
law 10096
subst 10081 10078 9945 10095 10097
subst 10077 10078 10033 10079 10098
refl 9947
law 10100
subst 10076 9945 10033 10099 10101
subst 9952 10034 9955 10074 10102
subst 9952 9955 9136 10032 10103
mp 9948 9949 10104
intro 10105
gen 10106
mp 373 9944 10107
intro 10108
mp 201 1459 7961
intro 10110
dne 10111
intro 10112
gen 10113
gen 10114
mp 364 10109 10115
intro 10116
spec 225 1 1459
spec 224 5 10118
mp 219 10119 5888
imp 1188 136
spec 125 5 1459
spec 10121 1 10122
subst 261 1 5 1459 4251
mp 119 10123 10124
mp 123 1459 10125
intro 10126
mp 269 10120 10127
intro 10128
gen 10129
gen 10130
mp 360 10117 10131
intro 10132
+ 344 0
= 10134 0
spec 347 0 1459
= 10134 1
+ 0 0
add0 0
law 10139
= 10134 8378
mul0 0
law 10142
refl 10134
law 10144
subst 10141 344 0 10143 10145
subst 10137 10138 0 10140 10146
mp 10135 10136 10147
intro 10148
mp 349 1459 10149
= 8358 350
spec 352 0 1459
= 8358 1
= 1 350
refl 350
law 10155
subst 10154 350 51 8420 10156
subst 10153 51 350 10157 8362
mp 10151 10152 10158
intro 10159
mp 354 10150 10160
intro 10161
mp 357 10133 10162
intro 10163
= 2287 17
spec 1463 59 1459
* 580 69
= 10167 1
* 2497 5
= 10169 1
= 10169 64
refl 2286
law 10172
subst 10171 1071 127 1459 10173
subst 10170 330 17 1459 10174
= 1 10169
* 580 70
= 2498 10177
* 2506 1
* 714 59
= 10179 10180
all 10181
spec 86 142 1459
spec 10182 5 10183
spec 10178 1 10184
subst 10176 2286 2287 10185 10173
subst 10168 2286 17 10175 10186
mp 10165 10166 10187
intro 10188
mp 1465 1459 10189
intro 10190
gen 10191
mp 333 1459 10192
intro 10193
dne 10194
mp 2038 1459 10195
intro 10196
gen 10197
mp 333 1459 10198
intro 10199
dne 10200
intro 10201
intro 10202
gen 10203
gen 10204
gen 10205
mp 343 10164 10206
intro 10207
spec 280 1 1459
mp 254 10209 1459
mp 268 10210 1459
imp 929 89
imp 254 10212
imp 10213 89
imp 10214 89
imp 510 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
spec 10218 1 1459
spec 295 5 8812
mp 258 10222 1459
= 0 5
spec 4246 5 4247
spec 8826 5 8827
mp 8824 10226 8829
mp 428 10227 1459
mp 443 10225 10228
mp 10224 10229 2612
intro 10230
mp 293 10223 10231
mp 206 10232 4183
intro 10233
mp 3023 4182 10234
mp 302 8178 10235
mp 7977 10236 8184
mp 254 1459 10237
mp 293 8016 10231
mp 219 10119 10239
mp 269 10240 1459
mp 317 10238 10241
intro 10242
mp 320 5993 10243
intro 10244
mp 323 10221 10245
intro 10246
intro 10247
mp 269 1459 1459
intro 10249
intro 10250
mp 271 1459 10251
intro 10252
dne 10253
mp 269 10248 10254
intro 10255
mp 260 1459 1459
intro 10257
intro 10258
mp 271 1459 10259
intro 10260
dne 10261
mp 260 10256 10262
intro 10263
mp 272 1459 1459
intro 10265
intro 10266
mp 274 1459 10267
intro 10268
dne 10269
mp 272 10264 10270
intro 10271
mp 274 1459 5995
intro 10273
dne 10274
mp 258 10272 10275
intro 10276
mp 275 10277 1459
mp 10220 1459 10278
intro 10279
gen 10280
mp 277 10211 10281
intro 10282
dne 10283
intro 10284
intro 10285
gen 10286
mp 329 10208 10287
intro 10288
= 3360 17
imp 10290 89
all 10291
imp 10292 89
= 128 163
imp 10294 89
all 10295
imp 10296 89
= 143 161
imp 10298 89
all 10299
imp 10300 89
= 162 5
imp 10302 89
all 10303
imp 10304 89
imp 10305 2993
imp 10301 10306
imp 123 5731
imp 5658 10308
all 10309
spec 140 17 1459
spec 10310 70 10311
spec 10307 5 10312
= 143 1071
imp 10314 89
all 10315
imp 10316 89
imp 302 10317
spec 308 17 1459
spec 10318 1 10319
mp 302 10320 4186
mp 10297 10313 10321
imp 4657 10305
spec 125 70 1459
spec 10323 5 10324
mp 288 10325 1459
mp 10293 10322 10326
intro 10327
= 163 330
subst 10329 1 0 1459 2240
subst 4657 3400 0 3416 10330
subst 1188 70 0 10331 4670
mp 292 1459 10332
intro 10333
mp 207 10328 10334
mp 132 1459 10335
intro 10336
gen 10337
mp 290 1459 10338
intro 10339
dne 10340
intro 10341
intro 10342
gen 10343
gen 10344
mp 313 10289 10345
intro 10346
+ 2151 1
= 10348 69
imp 10349 89
all 10350
imp 10351 89
= 25 2151
imp 10353 89
all 10354
imp 10355 89
* 127 51
= 128 10357
imp 10358 89
all 10359
imp 10360 89
+ 10357 1
= 10362 5
imp 10363 89
all 10364
imp 10365 89
imp 10366 136
imp 10361 10367
= 143 17
imp 10369 89
all 10370
imp 10371 89
imp 123 2993
imp 10372 10373
all 10374
spec 140 5 1459
spec 10375 9974 10376
spec 10368 59 10377
= 5 9974
spec 10121 9974 10122
= 1 2151
refl 9974
law 10382
subst 10381 9974 5 8844 10383
mp 10379 10380 10384
mp 10356 10378 10385
= 10362 163
imp 10387 89
all 10388
imp 10389 89
imp 302 10390
imp 2864 10391
= 162 1071
imp 10393 89
all 10394
imp 10395 89
imp 123 10396
imp 9022 10397
all 10398
spec 8950 5 8951
spec 10399 51 10400
spec 10392 1 10401
mp 2860 10402 2886
mp 302 10403 1459
mp 10352 10386 10404
intro 10405
gen 10406
gen 10407
mp 309 10347 10408
intro 10409
mp 206 1459 8043
intro 10411
intro 10412
intro 10413
gen 10414
gen 10415
mp 297 10410 10416
intro 10417
spec 49 1 1459
= 1 3623
refl 48
law 10421
subst 10420 48 5 1459 10422
subst 1188 48 0 10419 10423
mp 292 1459 10424
intro 10425
gen 10426
mp 284 1459 10427
intro 10428
dne 10429
intro 10430
gen 10431
mp 287 10418 10432
intro 10433
imp 515 89
imp 10435 89
imp 260 10436
imp 10437 89
imp 10438 89
imp 510 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
spec 10442 1 1459
mp 269 10257 1459
intro 10446
mp 272 5993 10447
intro 10448
mp 275 10445 10449
intro 10450
mp 10444 1459 10451
intro 10452
dne 10453
intro 10454
intro 10455
gen 10456
mp 264 7981 10457
intro 10458
mp 267 1459 10459
intro 10460
dne 10461
intro 10462
intro 10463
gen 10464
mp 281 10434 10465
intro 10466
+ 17 51
+ 10468 1
= 10469 9330
imp 10470 89
all 10471
imp 10472 89
= 5638 18
imp 10474 89
all 10475
imp 10476 89
imp 10477 10372
all 10478
spec 181 5 1459
spec 10479 1 10480
spec 179 51 10481
= 184 9330
imp 10483 89
all 10484
imp 10485 89
= 10469 183
imp 10487 89
all 10488
imp 10489 89
+ 9667 1
= 10491 394
imp 10492 89
all 10493
imp 10494 89
= 10491 5
imp 10496 89
all 10497
imp 10498 89
imp 3003 10499
imp 10495 10500
+ 9669 1
= 10502 17
imp 10503 89
all 10504
imp 10505 89
= 10502 5
imp 10507 89
all 10508
imp 10509 89
imp 123 10510
imp 10506 10511
all 10512
spec 140 9330 1459
spec 10513 6 10514
spec 10501 8490 10515
= 9330 6
= 10468 1
imp 10518 10499
spec 125 9330 1459
spec 10519 6 10520
spec 3542 51 3543
= 1 10468
+ 17 0
s 10524
= 10525 208
refl 9334
law 10527
subst 10526 4672 5 4674 10528
addS 5 0
law 10530
subst 10518 9334 6 10529 10531
refl 9330
law 10533
subst 10523 9330 6 10532 10534
subst 7032 9330 8402 10522 10535
subst 7093 6 8402 10536 7095
subst 10518 8402 6 10537 10522
mp 10517 10521 10538
mp 10490 10516 10539
= 7 9330
imp 10541 89
all 10542
imp 10543 89
spec 8766 8490 8767
mp 188 10545 1459
= 208 8490
spec 9323 8490 9324
subst 9331 8490 298 9329 9345
subst 9322 298 8490 10549 9355
mp 10547 10548 10550
mp 10544 10546 10551
mp 10486 10540 10552
mp 10473 10482 10553
intro 10554
gen 10555
gen 10556
mp 248 10467 10557
intro 10558
= 236 235
= 235 2645
imp 10561 3059
imp 8925 10562
= 2645 236
imp 10564 1187
imp 10372 10565
all 10566
spec 241 5 1459
spec 10567 17 10568
spec 10563 1 10569
mp 1265 10570 8960
* 127 6
= 1 10572
refl 235
law 10574
subst 10573 235 236 1459 10575
mp 10560 10571 10576
subst 515 5 17 10577 2611
mp 37 1459 10578
intro 10579
= 2645 235
imp 10581 7460
imp 147 10582
* 142 208
= 10584 236
imp 10585 3697
imp 5658 10586
all 10587
spec 241 17 1459
spec 10588 5 10589
spec 10583 1 10590
mp 132 10591 1459
mp 237 10592 1459
mp 37 1459 10593
intro 10594
mp 8955 10580 10595
intro 10596
dne 10597
intro 10598
gen 10599
gen 10600
gen 10601
mp 245 10559 10602
intro 10603
= 10025 0
= 142 143
= 1 9673
refl 3411
law 10608
subst 10607 3411 127 3413 10609
subst 10606 0 1 4252 10610
subst 5752 128 17 1459 10611
intro 10612
= 7089 0
+ 2116 1
= 10615 0
imp 10616 206
spec 233 64 1459
spec 10617 1 10618
+ 2116 5
= 10620 1
* 5 183
= 1 10622
mulS 1 5
law 10624
refl 10025
law 10626
subst 10623 10025 7089 10625 10627
subst 10621 10025 0 1459 10628
mp 10614 10619 10629
mp 206 10613 10630
intro 10631
+ 10572 10025
+ 10572 0
= 10633 10634
+ 1 10622
= 10636 8378
= 10622 0
imp 10637 10638
* 17 394
+ 1 10640
= 10641 13
= 10640 5
imp 10642 10643
all 10644
spec 46 10025 1459
spec 10645 0 10646
spec 10639 10572 10647
* 142 183
+ 10649 10622
= 10650 1
* 128 6
* 5517 183
= 10653 1
* 17 6
* 127 183
= 10656 1
+ 10649 0
= 1 10658
add0 10572
law 10660
refl 10634
law 10662
subst 10659 10634 10572 10661 10663
= 1 10649
refl 10572
law 10666
subst 10665 10572 10655 1459 10667
subst 10657 10572 10634 10664 10668
* 1 183
= 10653 10670
refl 10652
law 10672
subst 10671 128 17 1459 10673
subst 10654 10655 10634 10669 10674
+ 2388 127
+ 64 10676
+ 1 10677
= 1 10653
* 5169 8402
+ 5 142
+ 51 17
* 10681 10682
= 10683 1
+ 1 64
+ 10685 10676
+ 5 2116
+ 10687 1
+ 5 10615
= 10688 10689
spec 23 1 1459
spec 22 64 10691
spec 10690 10676 10692
* 1 8402
* 127 8402
+ 10694 10695
* 5 10682
* 142 10682
+ 10697 10698
= 10699 1
+ 10685 10695
+ 10687 10698
= 10702 10688
= 10698 1
+ 127 2388
spec 4756 2388 4757
+ 10357 163
+ 2183 161
= 10708 1
+ 127 163
+ 142 161
= 10711 143
refl 10710
law 10713
subst 10712 163 2388 2693 10714
= 10708 9652
spec 53 127 1459
refl 10707
law 10718
subst 10716 10357 127 10717 10719
subst 10709 10710 10705 10715 10720
* 142 298
+ 2183 1073
= 10722 10723
* 580 8
+ 1038 1040
= 10725 10726
all 10727
spec 74 127 1459
spec 10728 51 10729
spec 10724 5 10730
subst 10704 10707 10705 10721 10731
subst 10704 10705 10676 10706 10732
refl 10701
law 10734
subst 10703 10695 10676 10733 10735
+ 1 10698
= 10699 10737
= 10697 1
+ 52 64
+ 9974 2116
+ 1 2116
= 10741 10742
refl 10740
law 10744
subst 10743 52 1 9978 10745
spec 9984 5 9986
subst 10739 10740 10685 10746 10747
refl 10696
law 10749
subst 10738 10694 10685 10748 10750
subst 10700 10701 10686 10736 10751
* 10681 1
+ 59 1073
= 10753 10754
spec 80 1 1459
spec 79 127 10756
spec 10755 8402 10757
subst 10684 10696 10686 10752 10758
subst 10684 10686 10678 10693 10759
* 5169 6
* 10681 183
= 10762 10753
refl 10761
law 10764
subst 10763 6 8402 10536 10765
spec 4756 1 4757
subst 10671 128 5169 10767 10673
subst 10654 10761 10680 10766 10768
subst 10654 10680 10678 10760 10769
subst 10679 10652 10678 10770 10673
+ 10676 10685
+ 1316 142
+ 10773 10687
= 10774 1
+ 64 127
+ 1 10776
+ 2388 10777
+ 2116 142
+ 5 10779
+ 1316 10780
= 10781 1
+ 2388 10776
+ 1 10783
+ 1316 10779
+ 5 10785
= 10786 8
+ 1316 10615
+ 2116 9496
= 10788 10789
+ 2346 8
+ 2346 1
+ 5 10792
= 10791 10793
all 10794
spec 34 2388 1459
spec 10795 64 10796
spec 10790 127 10797
refl 10784
law 10799
subst 10787 10783 10677 10798 10800
+ 1316 8
+ 5 9496
= 10802 10803
spec 10795 1 10796
spec 10804 10776 10805
subst 10782 10784 10678 10801 10806
+ 127 10685
+ 2388 10808
+ 142 10687
+ 1316 10810
= 10811 9496
= 10810 1
+ 127 64
+ 1 10814
+ 142 2116
+ 5 10816
= 10817 8
spec 4756 64 4757
refl 10815
law 10820
subst 10818 10814 10776 10819 10821
+ 142 8
+ 5 143
= 10823 10824
+ 580 8
+ 5 3940
= 10826 10827
all 10828
spec 34 127 1459
spec 10829 1 10830
spec 10825 64 10831
subst 10813 10815 10777 10822 10832
refl 10809
law 10834
subst 10812 10808 10777 10833 10835
+ 10773 1
+ 1316 143
= 10837 10838
+ 2346 5
+ 10840 1
= 10841 10791
all 10842
spec 23 2388 1459
spec 10843 127 10844
spec 10839 10685 10845
subst 10775 10809 10778 10836 10846
subst 10775 10778 10678 10807 10847
+ 10676 10025
+ 10773 10622
= 10850 10837
= 10622 1
= 10622 59
subst 10853 6 8402 10536 10627
subst 10852 10694 10685 10748 10854
refl 10849
law 10856
subst 10851 10025 10685 10855 10857
= 10650 10636
= 10649 1
= 10649 1073
subst 10861 6 8402 10536 10667
subst 10860 10695 10676 10733 10862
refl 10633
law 10864
subst 10859 10572 10676 10863 10865
subst 10651 10849 10772 10858 10866
subst 10651 10772 10678 10848 10867
subst 10651 10678 10652 10771 10868
subst 10651 10652 10634 10675 10869
mp 10635 10648 10870
mp 10605 10632 10871
mp 7460 1459 10872
intro 10873
gen 10874
mp 131 1459 10875
intro 10876
dne 10877
intro 10878
intro 10879
gen 10880
gen 10881
gen 10882
mp 242 10604 10883
intro 10884
+ 5 208
= 10886 0
= 208 0
imp 10887 10888
imp 232 10889
all 10890
= 8378 0
imp 10892 4228
ind 232
mp 10893 10894 4244
= 9 0
nz 8
law 10897
s 18
= 10899 1
+ 17 6
= 1 10901
addS 5 1
law 10903
refl 10886
law 10905
subst 10902 10886 9 10904 10906
subst 10900 10886 0 1459 10907
mp 10896 10898 10908
intro 10909
dne 10910
intro 10911
intro 10912
gen 10913
mp 10891 10895 10914
gen 10915
mp 234 10885 10916
intro 10917
spec 6538 1 6539
spec 3005 5 10919
imp 1189 3003
imp 136 10921
spec 225 5 1459
spec 10922 1 10923
mp 123 10924 1459
mp 202 10925 1459
mp 201 10920 10926
mp 219 10927 1459
mp 9236 9237 10928
intro 10929
dne 10930
intro 10931
intro 10932
gen 10933
gen 10934
mp 230 10918 10935
intro 10936
mp 207 6228 1459
spec 437 1 1459
+ 434 5
= 10940 1
= 1 148
refl 150
law 10943
subst 10942 150 17 1459 10944
subst 945 17 150 10945 4288
= 10940 143
+ 51 5169
+ 127 208
+ 142 6
= 1 10950
= 10950 1
+ 127 298
+ 142 8402
= 10954 1
+ 51 128
+ 51 5517
= 10957 298
refl 10956
law 10959
subst 10958 128 5169 10767 10960
+ 142 298
+ 51 143
= 10962 10963
spec 10829 51 10830
spec 10964 1 10965
subst 10955 10956 10948 10961 10966
= 10950 143
refl 10949
law 10969
subst 10968 208 298 9355 10970
subst 10952 10953 10948 10967 10971
subst 10951 10949 10948 10972 10970
+ 9638 1
+ 9640 5
= 10975 1
+ 9640 1
= 10977 10963
spec 8406 127 8407
spec 10978 1 10979
subst 10976 10956 10948 10961 10980
= 10940 13
refl 480
law 10983
subst 10982 394 9638 9685 10984
subst 10941 10974 10948 10981 10985
subst 10941 10948 10949 10973 10986
subst 10947 208 5 6132 10987
subst 10941 150 17 10946 10988
mp 2996 10939 10989
intro 10990
mp 439 1459 10991
intro 10992
gen 10993
mp 211 10938 10994
intro 10995
dne 10996
mp 2999 1459 10997
intro 10998
= 127 128
= 1 3411
add0 17
law 11002
refl 10524
law 11004
subst 11001 10524 17 11003 11005
subst 11000 0 1 4252 11006
subst 3671 25 5 1459 11007
mp 37 1459 11008
intro 11009
dne 11010
mp 2999 1459 11011
intro 11012
mp 207 10999 11013
intro 11014
dne 11015
mp 2999 1459 11016
intro 11017
gen 11018
mp 122 1459 11019
intro 11020
dne 11021
intro 11022
intro 11023
gen 11024
gen 11025
mp 226 10937 11026
intro 11027
= 8 183
imp 11029 89
all 11030
imp 11031 89
imp 361 11032
all 11033
imp 221 11034
all 11035
imp 112 89
imp 11037 911
all 11038
ind 221
mp 112 1459 4181
intro 11041
dne 11042
intro 11043
gen 11044
mp 11039 11040 11045
= 8 434
imp 11047 89
all 11048
imp 11049 89
spec 190 1 1459
spec 189 17 11051
spec 8957 1 1459
imp 2993 3923
spec 190 17 1459
spec 11054 1 11055
mp 136 11056 1459
subst 3895 208 5 6132 11057
mp 2999 1459 11058
intro 11059
mp 5880 11053 11060
mp 5884 11052 11061
subst 11050 208 5 6132 11062
mp 2895 1459 11063
intro 11064
gen 11065
mp 211 10938 11066
intro 11067
dne 11068
mp 11032 1459 11069
intro 11070
spec 112 6 1459
subst 9883 0 1 4252 11072
mp 11032 1459 11073
intro 11074
mp 207 11071 11075
intro 11076
dne 11077
intro 11078
gen 11079
intro 11080
gen 11081
mp 11036 11046 11082
mp 222 11028 11083
intro 11084
imp 10888 89
= 6 208
imp 11087 89
all 11088
imp 11089 89
imp 11086 11090
imp 213 11091
all 11092
imp 4228 89
= 0 208
imp 11095 89
all 11096
imp 11097 89
imp 11094 11098
ind 213
mp 4228 1459 3031
intro 11101
dne 11102
intro 11103
mp 11099 11100 11104
= 208 208
spec 11088 1 1459
refl 208
law 11108
mp 11106 11107 11109
intro 11110
intro 11111
intro 11112
gen 11113
mp 11093 11105 11114
mp 214 11085 11115
intro 11116
mp 201 10920 1459
spec 125 1 1459
spec 124 5 11119
subst 515 5 1 1459 2611
mp 261 11120 11121
mp 219 11118 11122
mp 9236 9237 11123
intro 11124
intro 11125
gen 11126
gen 11127
mp 205 11117 11128
intro 11129
nz 1
law 11131
= 10886 4672
+ 1 6
= 11134 8378
= 6 0
imp 11135 11136
+ 1 183
= 11138 13
= 183 5
imp 11139 11140
all 11141
spec 46 208 1459
spec 11142 0 11143
spec 11137 5 11144
= 10901 1
+ 183 5
= 11147 1
= 1 10524
refl 4672
law 11150
subst 11149 4672 5 4674 11151
subst 11148 5 4672 11152 1459
+ 51 13
= 1 11147
+ 10682 5
= 11156 1
+ 51 18
= 11158 298
refl 8404
law 11160
subst 11159 8 13 5603 11161
+ 10682 1
+ 51 25
= 11163 11164
spec 8406 5 8407
spec 11165 1 11166
subst 11157 8404 11154 11162 11167
= 11147 13
refl 7
law 11170
subst 11169 6 8402 10536 11171
subst 11148 8403 11154 11168 11172
subst 11155 7 11154 11173 11171
+ 5 298
+ 17 8402
= 11176 1
+ 17 298
= 11178 11164
+ 127 8
+ 5 128
= 11180 11181
all 11182
spec 34 5 1459
spec 11183 51 11184
spec 11179 1 11185
subst 11177 8404 11154 11162 11186
= 10901 25
subst 11188 208 298 9355 10906
subst 11146 11175 11154 11187 11189
subst 11146 11154 7 11174 11190
subst 11146 7 4672 11153 11191
mp 11133 11145 11192
mp 10888 11132 11193
mp 89 1459 11194
intro 11195
gen 11196
mp 194 1459 11197
intro 11198
dne 11199
intro 11200
gen 11201
mp 197 11130 11202
intro 11203
spec 3960 1 1459
+ 394 5
= 11206 208
= 1 150
refl 25
law 11209
subst 11208 25 5 1459 11210
subst 515 5 25 11211 2611
= 11206 1
+ 51 42
s 25
s 150
= 1 11216
= 11216 1
+ 42 51
+ 5134 51
= 11220 1
+ 1 10682
= 11175 8404
spec 34 1 1459
spec 33 51 11224
spec 11223 17 11225
+ 1 10468
+ 5 9667
= 11228 8
spec 5170 51 5171
refl 11227
law 11231
subst 11229 10468 10682 11230 11232
+ 5134 1
= 11234 11181
spec 22 17 10691
spec 11235 51 11236
subst 11221 11227 11222 11233 11237
subst 11221 11222 11214 11226 11238
s 42
= 1 11220
+ 42 0
s 11242
+ 5134 0
s 11244
= 11245 208
add0 42
law 11247
refl 11243
law 11249
subst 11246 11242 42 11248 11250
addS 42 0
law 11252
subst 11221 11243 11240 11251 11253
refl 11219
law 11255
subst 11241 11219 11240 11254 11256
= 11216 208
refl 11215
law 11259
subst 11258 25 42 5172 11260
subst 11218 11240 11219 11257 11261
subst 11218 11219 11214 11239 11262
subst 11217 11215 11214 11263 11260
+ 9638 5
= 11265 1
+ 51 150
= 11267 298
refl 11164
law 11269
subst 11268 25 42 5172 11270
= 10974 10956
spec 8406 17 8407
spec 11272 1 11273
subst 11266 11164 11214 11271 11274
= 11206 13
= 394 1
= 1 9667
= 9667 1
= 9672 208
refl 10525
law 11281
subst 11280 10524 17 11003 11282
addS 17 0
law 11284
subst 11279 10525 183 11283 11285
refl 10468
law 11287
subst 11278 10468 183 11286 11288
subst 11277 10468 10682 11230 11289
refl 184
law 11291
subst 11276 183 10682 11290 11292
subst 11213 11163 11214 11275 11293
subst 11213 11214 11215 11264 11294
subst 11207 25 5 11212 11295
mp 185 11205 11296
intro 11297
mp 3962 1459 11298
intro 11299
gen 11300
mp 122 1459 11301
intro 11302
dne 11303
intro 11304
gen 11305
gen 11306
mp 191 11204 11307
intro 11308
spec 145 1 1459
+ 128 5
= 11311 18
= 5638 128
= 5517 127
imp 11313 11314
+ 580 17
+ 11316 1
= 11317 8
= 11316 5
imp 11318 11319
all 11320
spec 40 128 1459
spec 11321 17 11322
spec 11315 5 11323
+ 5517 17
= 11325 1
+ 1 5134
+ 148 5
= 1 11328
= 11328 1
+ 5436 5
= 11331 1
+ 5 5169
spec 11183 1 11184
spec 32 127 11334
+ 17 5517
= 11336 25
refl 11181
law 11338
subst 11337 128 5169 10767 11339
+ 5436 1
+ 17 143
= 11341 11342
= 174 11180
all 11344
spec 23 5 1459
spec 11345 127 11346
spec 11343 1 11347
subst 11332 11181 11333 11340 11348
subst 11332 11333 11327 11335 11349
= 11328 13
refl 174
law 11352
subst 11351 150 5134 5461 11353
subst 11330 11234 11327 11350 11354
subst 11329 174 11327 11355 11353
+ 5169 5
+ 10681 17
= 11358 1
+ 1 150
+ 5 148
= 11361 8
refl 11360
law 11363
subst 11362 150 5134 5461 11364
+ 10681 1
= 11366 10824
spec 22 127 10691
spec 11367 5 11368
subst 11359 11360 11327 11365 11369
= 11325 42
refl 11311
law 11372
subst 11371 128 5169 10767 11373
subst 11326 11357 11327 11370 11374
subst 11326 11327 174 11356 11375
subst 11326 174 18 1459 11376
mp 11312 11324 11377
mp 129 11310 11378
intro 11379
mp 147 1459 11380
intro 11381
gen 11382
mp 177 1459 11383
intro 11384
dne 11385
intro 11386
gen 11387
gen 11388
gen 11389
mp 182 11309 11390
intro 11391
= 9579 161
imp 11393 89
all 11394
imp 11395 89
= 9591 2649
imp 11397 89
all 11398
imp 11399 89
+ 2388 1073
+ 2649 11401
= 11402 161
spec 11398 11401 1459
+ 1316 64
+ 9444 11405
= 11406 897
+ 714 17
= 1 11408
refl 5649
law 11410
subst 11409 5649 142 1459 11411
subst 1475 142 5649 11412 4087
* 11408 5
+ 1316 11414
+ 9444 11415
* 11408 1
= 11416 11417
= 1 5517
refl 128
law 11420
subst 11419 128 17 1459 11421
subst 945 17 128 11422 4288
= 11416 1
+ 2388 2346
+ 1798 11425
+ 64 11426
* 5649 128
* 11408 5517
= 1 11429
= 11429 1
+ 5 580
* 11432 5169
+ 17 714
* 11434 10681
= 11435 1
+ 64 2388
+ 1798 2346
+ 11437 11438
+ 2116 1316
+ 715 2356
+ 11440 11441
= 11442 1
+ 2388 11438
+ 64 11444
+ 1316 11441
+ 2116 11446
= 11447 10615
+ 715 1
+ 1316 11449
+ 715 9496
= 11450 11451
spec 10795 1798 10796
spec 11452 2346 11453
refl 11445
law 11455
subst 11448 11444 11426 11454 11456
+ 11440 1
= 11458 10789
+ 1321 5
+ 11460 1
+ 1321 8
= 11461 11462
all 11463
spec 23 64 1459
spec 11464 2388 11465
spec 11459 11438 11466
subst 11443 11445 11427 11457 11467
* 5 5169
* 580 5169
+ 11469 11470
* 17 10681
* 714 10681
+ 11472 11473
= 11474 1
+ 11437 11470
+ 11440 11473
= 11477 11458
= 11473 1
+ 1040 2649
+ 2506 9444
= 11481 1
+ 1798 2649
+ 715 9444
= 11484 11449
= 1846 4774
spec 66 580 1459
spec 11486 127 11487
refl 11483
law 11489
subst 11485 2649 2346 11488 11490
+ 1 9444
= 11481 11492
spec 11486 1 11487
refl 11480
law 11495
subst 11493 1040 1798 11494 11496
subst 11482 11483 11438 11491 11497
* 714 8
+ 2506 1846
= 11499 11500
spec 5939 1 5940
spec 11501 127 11502
subst 11479 11480 11438 11498 11503
refl 11476
law 11505
subst 11478 11470 11438 11504 11506
+ 1 11473
= 11474 11508
= 11472 1
+ 59 2388
+ 69 1316
= 11512 9497
refl 11511
law 11514
subst 11513 59 64 2031 11515
* 127 8
+ 163 330
= 11517 11518
all 11519
spec 74 5 1459
spec 11520 1 11521
spec 72 127 11522
subst 11510 11511 11437 11516 11523
refl 11471
law 11525
subst 11509 11469 11437 11524 11526
subst 11475 11476 11439 11507 11527
* 11434 1
+ 70 1846
= 11529 11530
* 150 1
+ 330 59
= 11532 11533
all 11534
spec 80 5 1459
spec 11535 580 11536
spec 11531 5169 11537
subst 11436 11471 11439 11528 11538
subst 11436 11439 11427 11468 11539
* 11432 128
* 11434 5517
= 11542 11529
refl 11541
law 11544
subst 11543 128 5169 10767 11545
* 1 5517
= 11429 11547
spec 5241 5 5242
refl 11428
law 11550
subst 11548 5649 11432 11549 11551
subst 11431 11541 11433 11546 11552
subst 11431 11433 11427 11540 11553
subst 11430 11428 11427 11554 11551
+ 1798 2388
+ 64 11556
+ 2346 11557
+ 715 1316
+ 2116 11559
+ 2356 11560
= 11561 1
+ 2346 11556
+ 64 11563
+ 2356 11559
+ 2116 11565
= 11566 10615
= 11565 1
+ 2346 2388
+ 1798 11569
+ 2356 1316
+ 715 11571
= 11572 11449
+ 2356 1
+ 1 2356
= 11574 11575
spec 15 2346 1459
spec 11576 2388 11577
refl 11570
law 11579
subst 11573 11569 11425 11578 11580
+ 2356 11449
+ 715 11574
= 11582 11583
+ 2455 8
+ 2455 1
+ 5 11586
= 11585 11587
all 11588
spec 34 2346 1459
spec 11589 1798 11590
spec 11584 2388 11591
subst 11568 11570 11426 11581 11592
refl 11564
law 11594
subst 11567 11563 11426 11593 11595
+ 2356 10615
+ 2116 11574
= 11597 11598
spec 11589 64 11590
spec 11599 11556 11600
subst 11562 11564 11427 11596 11601
* 5649 1
+ 2388 11603
+ 2346 11604
+ 2356 11415
= 11606 11574
= 11415 1
+ 64 1798
+ 2388 11609
+ 2116 715
+ 1316 11611
= 11612 1
+ 2388 1798
+ 64 11614
+ 1316 715
+ 2116 11616
= 11617 10615
spec 9498 1798 9499
refl 11615
law 11620
subst 11618 11614 11556 11619 11621
spec 10790 1798 10797
subst 11613 11615 11557 11622 11623
= 11415 9496
= 11414 1
* 11432 1
* 11434 5
= 11628 1
+ 59 1040
+ 69 2506
= 11631 1
+ 64 1040
+ 2116 2506
= 11634 10615
refl 11633
law 11636
subst 11635 1040 1798 11494 11637
= 11631 5908
refl 11630
law 11640
subst 11639 59 64 2031 11641
subst 11632 11633 11609 11638 11642
spec 11531 1 11537
subst 11629 11630 11609 11643 11644
= 11414 64
refl 11603
law 11647
subst 11646 5649 11432 11549 11648
subst 11626 11627 11609 11645 11649
refl 11604
law 11651
subst 11625 11603 11609 11650 11652
subst 11608 11610 11557 11624 11653
refl 11605
law 11655
subst 11607 11604 11557 11654 11656
+ 1 11415
= 11416 11658
+ 2649 11604
refl 11660
law 11661
subst 11659 2649 2346 11488 11662
subst 11424 11605 11558 11657 11663
subst 11424 11558 11427 11602 11664
subst 11424 11427 11428 11555 11665
subst 11418 128 17 11423 11666
subst 11407 5649 142 11413 11667
mp 11403 11404 11668
intro 11669
mp 11400 1459 11670
intro 11671
gen 11672
mp 131 1459 11673
intro 11674
dne 11675
mp 11396 1459 11676
intro 11677
gen 11678
mp 146 1459 11679
intro 11680
dne 11681
intro 11682
intro 11683
gen 11684
gen 11685
gen 11686
gen 11687
mp 173 11392 11688
intro 11689
+ 580 127
+ 11691 1
= 11692 148
imp 11693 89
all 11694
imp 11695 89
+ 714 142
+ 11697 1
= 11698 11691
imp 11699 89
all 11700
imp 11701 89
+ 11691 8
= 11703 148
spec 11700 8 1459
+ 11697 18
= 11706 5169
+ 11408 1
= 11706 11708
= 11706 1
+ 127 580
+ 5 11711
+ 1 11712
+ 5649 128
+ 11408 5517
= 1 11715
= 11715 1
+ 11432 5169
+ 11434 10681
= 11719 1
+ 1 11711
+ 5 11721
spec 32 11711 11334
+ 580 5169
+ 5 11724
+ 714 10681
+ 17 11726
= 11727 25
= 11726 1
+ 1 11691
+ 5 11697
= 11731 8
spec 5241 127 5242
refl 11730
law 11734
subst 11732 11691 11711 11733 11735
+ 798 8
+ 5 5370
= 11737 11738
all 11739
spec 34 580 1459
spec 11740 1 11741
spec 5125 127 11742
subst 11729 11730 11721 11736 11743
refl 11725
law 11745
subst 11728 11724 11721 11744 11746
+ 11434 1
+ 17 3945
= 11748 11749
spec 11345 580 11346
spec 11750 5169 11751
subst 11720 11725 11722 11747 11752
subst 11720 11722 11713 11723 11753
+ 11432 128
+ 11434 5517
= 11756 11748
refl 11755
law 11758
subst 11757 128 5169 10767 11759
+ 1 5517
= 11715 11761
refl 11714
law 11763
subst 11762 5649 11432 11549 11764
subst 11717 11755 11718 11760 11765
subst 11717 11718 11713 11754 11766
subst 11716 11714 11713 11767 11764
+ 11711 13
+ 142 714
+ 11770 5581
= 11771 1
+ 1 11432
+ 127 11773
+ 5 11434
+ 142 11775
= 11776 1
+ 127 11432
+ 1 11778
+ 142 11434
+ 5 11780
= 11781 8
+ 142 25
= 11783 11342
spec 10829 5 10830
spec 11784 580 11785
refl 11779
law 11787
subst 11782 11778 11712 11786 11788
spec 10825 11432 10831
subst 11777 11779 11713 11789 11790
+ 580 13
+ 127 11792
+ 714 5581
+ 142 11794
= 11795 143
= 11794 1
+ 1 5649
+ 5 11408
= 11799 8
refl 11798
law 11801
subst 11800 5649 11432 11549 11802
spec 5125 5 11742
subst 11797 11798 11773 11803 11804
refl 11793
law 11806
subst 11796 11792 11773 11805 11807
+ 11770 1
+ 142 3945
= 11809 11810
= 5650 10826
all 11812
spec 23 127 1459
spec 11813 580 11814
spec 11811 13 11815
subst 11772 11793 11774 11808 11816
subst 11772 11774 11713 11791 11817
+ 11711 8
+ 11770 18
= 11820 11809
refl 11819
law 11822
subst 11821 8 13 5603 11823
+ 1 18
= 11706 11825
refl 11703
law 11827
subst 11826 11691 11711 11733 11828
subst 11710 11819 11769 11824 11829
subst 11710 11769 11713 11818 11830
subst 11710 11713 11714 11768 11831
subst 11709 128 17 11423 11832
subst 11707 5649 142 11413 11833
mp 11704 11705 11834
intro 11835
mp 11702 1459 11836
intro 11837
gen 11838
mp 131 1459 11839
intro 11840
dne 11841
mp 11696 1459 11842
intro 11843
gen 11844
mp 146 1459 11845
intro 11846
dne 11847
intro 11848
intro 11849
gen 11850
gen 11851
gen 11852
gen 11853
mp 160 11690 11854
intro 11855
= 10823 17
spec 3942 8 1459
+ 580 18
= 11859 1
= 11859 13
= 1 11316
refl 5517
law 11863
subst 11862 5517 127 1459 11864
refl 127
law 11866
subst 1466 127 5517 11865 11867
+ 1 10681
+ 11316 5
= 1 11870
= 11870 1
+ 17 580
+ 11873 5
= 11874 1
+ 5 4073
spec 32 142 11334
+ 17 5649
= 11878 25
spec 4879 1 4880
refl 10824
law 11881
subst 11879 143 4073 11880 11882
+ 11873 1
+ 17 3940
= 11884 11885
spec 11345 142 11346
spec 11886 1 11887
subst 11875 10824 11876 11883 11888
subst 11875 11876 11869 11877 11889
= 11870 13
spec 4879 5 4880
refl 5638
law 11893
subst 11891 5517 10681 11892 11894
subst 11872 11366 11869 11890 11895
subst 11871 5638 11869 11896 11894
+ 142 13
+ 580 5581
= 11899 1
+ 5 11316
= 11901 8
refl 11761
law 11903
subst 11902 5517 10681 11892 11904
spec 5126 1 5127
spec 10828 5 11906
subst 11900 11761 11869 11905 11907
= 11859 3940
refl 10823
law 11910
subst 11909 8 13 5603 11911
subst 11860 11898 11869 11908 11912
subst 11860 11869 5638 11897 11913
subst 11861 5517 127 11868 11914
subst 11860 128 17 11423 11915
mp 11857 11858 11916
intro 11917
mp 3944 1459 11918
intro 11919
gen 11920
mp 131 1459 11921
intro 11922
dne 11923
mp 10372 1459 11924
intro 11925
gen 11926
mp 131 1459 11927
intro 11928
dne 11929
intro 11930
intro 11931
gen 11932
gen 11933
gen 11934
mp 141 11856 11935
intro 11936
= 4672 1
spec 121 0 1459
= 10524 1
subst 11940 5 1 1459 4674
mp 11938 11939 11941
intro 11942
intro 11943
gen 11944
gen 11945
mp 126 11937 11946
intro 11947
= 8490 208
spec 115 51 1459
= 1 6
subst 11951 208 298 9355 11109
subst 9332 298 208 11952 9329
mp 11949 11950 11953
intro 11954
gen 11955
mp 118 11948 11956
intro 11957
spec 110 1 1459
mp 3 11959 3620
intro 11960
gen 11961
mp 113 11958 11962
intro 11963
= 8378 1
spec 105 0 1459
mp 11965 11966 9337
intro 11967
gen 11968
mp 108 11964 11969
intro 11970
* 1 0
= 11972 0
spec 100 0 1459
mul0 1
law 11975
mp 11973 11974 11976
intro 11977
gen 11978
mp 103 11971 11979
intro 11980
spec 95 1 1459
mp 56 11982 9348
intro 11983
gen 11984
mp 98 11981 11985
intro 11986
spec 90 51 1459
mp 53 11988 9978
intro 11989
gen 11990
mp 93 11987 11991
intro 11992
* 69 208
* 17 236
= 11994 11995
imp 84 11996
all 11997
* 59 0
* 5 11972
= 11999 12000
ind 84
* 69 0
= 12003 1
= 3400 70
= 1 4230
refl 11972
law 12007
subst 12006 11972 0 11976 12008
refl 4230
law 12010
subst 12005 0 11972 12009 12011
= 1 3400
mul0 5
law 12014
subst 12013 4230 0 12015 12011
subst 3022 4230 12000 12012 12016
mul0 59
law 12018
subst 12004 0 12000 12017 12019
mp 12001 12002 12020
* 1140 6
= 12022 1
+ 82 69
* 1140 5
+ 12025 1140
= 12026 1
+ 83 69
* 127 69
+ 12029 1140
= 12030 1
+ 59 5
* 17 12032
+ 69 17
* 127 12034
= 12035 330
= 1 10655
mulS 5 1
law 12038
refl 236
law 12040
subst 12037 236 12032 12039 12041
refl 12033
law 12043
subst 12036 12032 236 12042 12044
= 1 12035
* 127 930
+ 12029 330
= 12047 12048
* 142 8
+ 1071 1073
= 12050 12051
all 12052
spec 74 17 1459
spec 12053 59 12054
spec 12049 5 12055
subst 12046 12033 12028 12056 12044
subst 12031 12033 11995 12045 12057
+ 1 1140
= 12026 12059
refl 12024
law 12061
subst 12060 82 83 1459 12062
subst 12027 12028 11995 12058 12063
mulS 69 1
law 12065
subst 12023 12024 11995 12064 12066
intro 12067
gen 12068
mp 11998 12021 12069
gen 12070
gen 12071
mp 87 11993 12072
intro 12073
* 5613 5
= 12075 1
* 1 18
* 5 5613
= 12078 1
+ 2028 64
+ 2388 2116
= 12081 1
+ 70 64
+ 163 2116
= 12084 3360
spec 66 1 1459
spec 65 5 12086
refl 12083
law 12088
subst 12085 64 59 12087 12089
= 12081 10742
spec 65 17 12086
refl 12080
law 12093
subst 12091 2028 70 12092 12094
subst 12082 12083 77 12090 12095
* 5 128
+ 2388 59
= 12097 12098
spec 73 17 9985
spec 12099 5 12100
subst 12079 12080 77 12096 12101
* 5613 1
* 1 5613
= 12103 12104
spec 66 18 1459
spec 12105 1 12106
subst 12076 12077 77 12102 12107
gen 12108
gen 12109
gen 12110
mp 81 12074 12111
intro 12112
* 17 10886
+ 69 235
= 12114 12115
imp 72 12116
all 12117
* 5 8378
+ 59 4230
= 12119 12120
ind 72
* 17 4672
= 12123 1
= 69 1
+ 59 0
+ 69 0
= 12127 930
refl 12126
law 12129
subst 12128 0 4230 12016 12130
= 1 12127
add0 59
law 12133
subst 12132 12126 59 12134 12130
subst 12125 12126 12120 12131 12135
= 12123 70
refl 12119
law 12138
subst 12137 8378 1 9337 12139
subst 12124 59 12120 12136 12140
mp 12121 12122 12141
* 127 10901
= 12143 1
* 17 9
* 127 10899
= 12146 1
+ 68 17
* 127 18
+ 12149 127
= 12150 1
+ 71 17
+ 1140 163
+ 12153 127
= 12154 1
+ 70 17
+ 69 12156
+ 163 127
+ 1140 12158
= 12159 1141
mulS 17 1
law 12161
subst 10573 235 12156 12162 10575
refl 12157
law 12164
subst 12160 12156 235 12163 12165
+ 12153 1
+ 1140 3360
= 12167 12168
+ 3678 1
+ 1172 8
= 12170 12171
all 12172
spec 23 69 1459
spec 12173 70 12174
spec 12169 17 12175
subst 12155 12157 12115 12166 12176
= 12150 5169
refl 12148
law 12179
subst 12178 68 71 1459 12180
subst 12151 12152 12115 12177 12181
mulS 17 8
law 12183
subst 12147 12148 12115 12182 12184
= 12143 330
refl 12114
law 12187
subst 12186 10886 9 10904 12188
subst 12144 12145 12115 12185 12189
intro 12190
gen 12191
mp 12118 12142 12192
gen 12193
gen 12194
mp 75 12113 12195
intro 12196
= 236 6811
imp 65 12198
all 12199
= 11972 48
ind 65
= 4230 1
subst 10420 48 0 10419 10422
subst 12203 0 48 12204 11976
mp 12201 12202 12205
= 10655 1
= 12034 1
+ 64 5
* 6 17
= 1 12210
spec 62 1 1459
spec 61 5 12212
refl 6811
law 12214
subst 12211 6811 12209 12213 12215
= 12034 42
refl 12032
law 12218
subst 12217 59 64 1459 12219
subst 12208 12209 6811 12216 12220
subst 12207 12032 6811 12221 12039
intro 12222
gen 12223
mp 12200 12206 12224
gen 12225
mp 67 12197 12226
intro 12227
* 6 208
+ 236 208
= 12229 12230
imp 61 12231
all 12232
+ 11972 0
= 6964 12234
ind 61
= 6968 1
+ 4230 0
= 1 12238
add0 11972
law 12240
refl 12234
law 12242
subst 12239 12234 11972 12241 12243
subst 3022 11972 12234 12244 12009
subst 12237 0 12234 12245 6972
mp 12235 12236 12246
* 183 6
= 12248 1
+ 3975 183
= 12250 1
+ 60 6
+ 69 5
+ 12253 183
= 12254 1
+ 60 5
s 12256
+ 12253 17
s 12258
= 12259 1
+ 12032 1
s 12261
+ 12034 5
s 12263
= 12264 1
+ 12032 208
+ 12034 6
= 12267 11134
refl 12266
law 12269
subst 12268 12032 236 12042 12270
= 1 12267
addS 12032 1
law 12273
subst 12272 12266 12262 12274 12270
subst 12265 12266 12230 12271 12275
= 12259 208
+ 12253 1
+ 930 5
= 12278 12279
+ 3611 1
+ 1141 5
= 12281 12282
all 12283
spec 29 59 1459
spec 12284 1 12285
spec 12280 5 12286
refl 12257
law 12288
subst 12277 12256 12261 12287 12289
subst 12260 12262 12230 12276 12290
addS 60 5
law 12292
subst 12255 12257 12230 12291 12293
= 12250 11138
subst 12295 58 60 1459 7102
subst 12251 12252 12230 12294 12296
mulS 6 1
law 12298
subst 12249 7100 12230 12297 12299
intro 12300
gen 12301
mp 12233 12247 12302
gen 12303
mp 63 12228 12304
intro 12305
* 51 208
= 12307 208
imp 56 12308
all 12309
* 51 0
= 12311 0
ind 56
mul0 51
law 12314
mp 12312 12313 12315
* 51 6
= 12317 1
+ 55 51
+ 695 51
= 12320 1
+ 55 0
s 12322
+ 695 0
s 12324
= 12325 1
subst 9347 55 1 1459 9350
= 12325 208
add0 55
law 12329
refl 12323
law 12331
subst 12328 12322 55 12330 12332
subst 12326 9318 208 12327 12333
addS 55 0
law 12335
subst 12321 12323 208 12334 12336
mulS 51 1
law 12338
subst 12318 12319 208 12337 12339
intro 12340
gen 12341
mp 12310 12316 12342
mp 57 12306 12343
intro 12344
= 9974 1
+ 11972 1
+ 4230 5
= 12348 1
= 12348 13
refl 12347
law 12351
subst 12350 11972 0 11976 12352
subst 12349 2 1 3620 12353
mulS 1 0
law 12355
subst 12346 12347 1 12354 12356
gen 12357
mp 54 12345 12358
intro 12359
* 0 208
= 12361 0
imp 49 12362
all 12363
= 344 0
ind 49
mp 12365 12366 10143
* 0 6
= 12368 1
+ 48 0
+ 3623 0
= 12371 1
add0 48
law 12373
subst 12372 48 0 1459 12374
mulS 0 1
law 12376
subst 12369 12370 0 12375 12377
intro 12378
gen 12379
mp 12364 12367 12380
mp 50 12360 12381
intro 12382
= 128 25
imp 12384 7460
= 143 8
imp 12386 3697
all 12387
spec 40 17 1459
spec 12388 5 12389
spec 12385 1 12390
= 150 1
= 5134 1
spec 14 5 9328
subst 12393 13 8 12394 1459
subst 12392 42 8 12395 5172
mp 36 12391 12396
intro 12397
gen 12398
gen 12399
gen 12400
mp 47 12383 12401
intro 12402
+ 17 208
= 12404 10886
imp 12405 37
imp 38 12406
all 12407
= 4672 8378
imp 12409 119
ind 38
subst 11940 8378 1 9337 1459
subst 1188 4672 1 12412 11152
intro 12413
mp 12410 12411 12414
= 11215 9
inj 25 8
law 12417
+ 127 6
= 12419 1
subst 12420 10886 9 10904 1459
= 1 12419
addS 17 1
law 12423
refl 12404
law 12425
subst 12422 12404 11215 12424 12426
subst 11218 12404 9 12421 12427
mp 12416 12418 12428
mp 36 1459 12429
intro 12430
intro 12431
gen 12432
mp 12408 12415 12433
gen 12434
gen 12435
mp 41 12403 12436
intro 12437
+ 127 18
= 12439 1
+ 5613 5
= 12441 1
+ 5581 1
+ 5704 1
+ 17 128
= 12444 12445
spec 11345 17 11346
spec 12446 1 12447
= 12441 13
spec 5170 5 5171
refl 19
law 12451
subst 12449 18 5581 12450 12452
subst 12442 12443 31 12448 12453
= 1 12441
+ 5613 1
+ 127 25
= 12456 12457
= 5638 10823
all 12459
spec 23 17 1459
spec 12460 5 12461
spec 12458 1 12462
subst 12455 19 20 12463 12452
subst 12440 19 31 12454 12464
gen 12465
gen 12466
gen 12467
mp 35 12438 12468
intro 12469
+ 17 13
+ 150 17
= 1 12472
spec 12460 1 12461
spec 11344 5 12474
refl 26
law 12476
subst 12473 26 12471 12475 12477
= 12439 128
refl 20
law 12480
subst 12479 8 13 5603 12481
subst 12440 12471 26 12478 12482
subst 12442 20 26 12483 12463
gen 12484
gen 12485
gen 12486
mp 30 12470 12487
intro 12488
+ 18 208
+ 17 10886
= 12490 12491
imp 21 12492
all 12493
+ 8 0
+ 5 8378
= 12495 12496
ind 21
+ 18 0
= 12499 1
= 18 25
= 1 4672
refl 8378
law 12503
subst 12502 8378 1 9337 12504
refl 8
law 12506
subst 12501 1 8378 12505 12507
add0 8
law 12509
subst 12500 8 12496 12508 12510
mp 12497 12498 12511
+ 5613 6
= 12513 1
s 19
s 12441
= 12516 1
s 20
s 12439
= 12519 1
+ 17 9
+ 127 10899
= 12522 128
refl 12521
law 12524
subst 12523 9 10886 10907 12525
= 1 12522
addS 17 8
law 12528
subst 12527 12521 12518 12529 12525
subst 12520 12521 12491 12526 12530
= 12516 208
refl 12515
law 12533
subst 12532 19 20 1459 12534
subst 12517 12518 12491 12531 12535
addS 18 1
law 12537
subst 12514 12515 12491 12536 12538
intro 12539
gen 12540
mp 12494 12512 12541
gen 12542
gen 12543
mp 24 12489 12544
intro 12545
+ 208 5
= 10886 12547
imp 14 12548
all 12549
= 8378 2
ind 14
= 1 5639
refl 2
law 12554
subst 12553 2 1 3620 12555
subst 11938 1 2 12556 9337
mp 12551 12552 12557
s 13
+ 6 17
= 1 12560
spec 11 1 1459
spec 10 5 12562
refl 12547
law 12564
subst 12561 12547 12559 12563 12565
= 10899 208
refl 9
law 12568
subst 12567 8 13 1459 12569
subst 10900 12559 12547 12566 12570
subst 11146 9 12547 12571 10904
intro 12572
gen 12573
mp 12550 12558 12574
gen 12575
mp 16 12546 12576
intro 12577
+ 6 208
s 10886
= 12579 12580
imp 10 12581
all 12582
+ 208 0
= 12584 9333
ind 10
+ 6 0
= 12587 1
subst 11087 1 8378 12505 11109
add0 208
law 12590
subst 12588 208 9333 12589 12591
mp 12585 12586 12592
+ 183 6
= 12594 1
s 7
s 11147
= 12597 1
s 9
s 10899
= 12600 208
refl 12599
law 12602
subst 12601 9 10886 10907 12603
= 12597 208
refl 12596
law 12606
subst 12605 7 9 1459 12607
subst 12598 12599 12580 12604 12608
addS 6 1
law 12610
subst 12595 12596 12580 12609 12611
intro 12612
gen 12613
mp 12583 12593 12614
gen 12615
mp 12 12578 12616
intro 12617
+ 0 208
= 12619 208
imp 3 12620
all 12621
= 10138 0
ind 3
mp 12623 12624 10140
+ 0 6
= 12626 1
s 2
s 5639
= 12629 208
refl 12628
law 12631
subst 12630 2 1 1459 12632
addS 0 1
law 12634
subst 12627 12628 208 12633 12635
intro 12636
gen 12637
mp 12622 12625 12638
mp 4 12618 12639"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 11
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 3
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 10
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 13
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 11 result3
    (link Peanis.Theory.pa target part3.rest 3 result4
    (link Peanis.Theory.pa target part4.rest 10 result5
    (link Peanis.Theory.pa target part5.rest 13 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → (((∃ n3 : Nat, ((n0 * n3) = n2)) → False) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n2)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0)))))))))))) :=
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
