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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
s 1
+ 10 2
v n1
* 1 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 2 14
+ 20 1
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 2
v n8
= 30 31
imp 32 6
all 33
imp 34 6
s 12
+ 36 2
* 29 4
s 38
= 37 39
imp 40 6
all 41
imp 42 6
v n4
* 2 39
+ 45 12
= 44 46
imp 47 6
all 48
imp 49 6
imp 50 6
imp 43 51
imp 52 6
v n6
* 12 54
s 55
+ 56 2
s 29
* 58 4
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 44 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 53 73
imp 35 74
all 75
all 76
s 4
+ 78 2
s 54
* 80 12
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 4
= 19 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 95 6
imp 77 96
imp 97 6
imp 98 6
imp 28 99
imp 100 6
imp 101 6
all 102
imp 103 6
imp 104 6
all 105
imp 106 6
* 12 2
= 108 44
imp 109 6
all 110
imp 111 6
= 108 19
imp 113 6
all 114
imp 115 6
= 2 1
imp 116 117
imp 112 118
all 119
imp 107 120
all 121
= 108 4
imp 123 6
all 124
imp 125 6
imp 126 118
all 127
imp 122 128
imp 128 122
imp 130 6
imp 129 131
imp 132 6
imp 9 133
all 134
all 135
all 136"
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
= 341 5
imp 928 89
all 929
imp 930 89
imp 927 931
imp 345 932
all 933
all 934
all 935
= 1 51
imp 371 937
imp 584 938
all 939
imp 503 937
imp 584 941
all 942
imp 940 943
imp 927 944
all 945
all 946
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
imp 991 937
all 992
all 993
= 752 889
imp 995 89
all 996
imp 997 89
+ 894 127
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 1006 89
imp 883 1007
imp 1008 89
imp 1009 89
imp 262 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
= 184 606
imp 1019 89
all 1020
imp 1021 89
* 5 777
s 1023
+ 1024 1
= 1025 288
imp 1026 89
all 1027
imp 1028 89
+ 293 1023
= 142 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1029 1035
imp 1036 89
imp 281 1037
imp 1022 1038
all 1039
all 1040
* 650 5
s 1042
= 752 1043
imp 1044 89
all 1045
imp 1046 89
* 1 1043
+ 1048 127
= 17 1049
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
imp 1047 1054
imp 1055 89
imp 1056 89
imp 1041 1057
imp 1058 89
imp 1059 89
imp 262 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
all 1066
imp 1067 89
* 1 127
= 5 1069
imp 1070 89
imp 1068 1071
imp 1072 89
imp 1073 89
all 1074
imp 1075 89
imp 1018 1076
all 1077
all 1078
all 1079
= 649 1043
imp 1081 89
all 1082
imp 1083 89
+ 1048 142
= 17 1085
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1084 1090
imp 1091 89
imp 1092 89
imp 1041 1093
imp 1094 89
imp 1095 89
imp 262 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 1101 89
all 1102
imp 1103 89
imp 1068 119
imp 1104 1105
all 1106
all 1107
all 1108
all 1109
* 5 810
s 1111
+ 1112 1
= 1113 288
imp 1114 89
all 1115
imp 1116 89
+ 293 1111
= 142 1118
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
imp 1117 1123
imp 1124 89
imp 281 1125
imp 770 1126
all 1127
all 1128
imp 1129 864
imp 1130 89
imp 1131 89
imp 262 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
+ 777 599
= 184 1141
imp 1142 89
all 1143
imp 1144 89
imp 1145 1126
all 1146
all 1147
* 282 127
s 1149
+ 1150 1
+ 599 142
s 1152
* 1153 5
s 1154
= 1151 1155
imp 1156 89
all 1157
imp 1158 89
* 1 1155
+ 1160 1149
= 17 1161
imp 1162 89
all 1163
imp 1164 89
imp 1165 89
imp 1159 1166
imp 1167 89
imp 1168 89
imp 1148 1169
imp 1170 89
imp 1171 89
imp 262 1172
imp 1173 89
imp 1174 89
all 1175
imp 1176 89
imp 1177 89
all 1178
imp 1179 89
imp 1140 1180
all 1181
all 1182
imp 875 1183
all 1184
all 1185
all 1186
= 184 777
imp 1188 89
all 1189
imp 1190 89
imp 1191 1126
all 1192
all 1193
* 876 5
s 1195
= 649 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 142
= 17 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
imp 1209 89
imp 1194 1210
imp 1211 89
imp 1212 89
imp 262 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1022 1126
all 1222
all 1223
imp 1224 1057
imp 1225 89
imp 1226 89
imp 262 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 927
imp 1221 1236
imp 147 1237
all 1238
all 1239
all 1240
all 1241
all 1242
= 184 51
imp 1244 89
all 1245
imp 1246 89
imp 1247 302
all 1248
all 1249
* 246 5
s 1251
= 752 1252
imp 1253 89
all 1254
imp 1255 89
* 1 1252
+ 1257 127
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
imp 1265 89
imp 1250 1266
imp 1267 89
imp 1268 89
imp 262 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
all 1277
= 247 5
imp 1279 89
all 1280
imp 1281 89
imp 937 89
= 1 5
imp 1283 1284
imp 371 1285
all 1286
imp 1287 89
imp 1282 1288
imp 1289 89
imp 1290 89
imp 1284 89
imp 1292 89
imp 1283 1293
imp 1294 89
imp 1295 89
imp 371 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1291 1301
imp 1282 1302
all 1303
= 48 5
imp 1305 89
all 1306
imp 1307 89
imp 1308 206
all 1309
= 5 0
imp 1311 89
imp 207 1312
imp 927 1313
all 1314
all 1315
imp 207 123
imp 927 1317
all 1318
all 1319
imp 466 89
imp 1282 1321
imp 1322 89
imp 1323 89
imp 371 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1291 1329
imp 1282 1330
all 1331
* 0 0
+ 1333 1
= 1334 0
imp 1335 89
all 1336
imp 1337 89
* 51 51
= 319 1339
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
imp 1338 1344
imp 1345 89
imp 201 89
imp 1347 219
all 1348
all 1349
s 427
+ 1351 1
* 6 6
= 1352 1353
imp 1354 89
all 1355
imp 1356 89
all 1357
+ 427 1
= 1359 427
imp 1360 89
all 1361
imp 1362 89
imp 1357 89
imp 1363 1364
imp 1365 89
all 1366
= 1359 17
imp 1368 89
all 1369
imp 1370 89
= 184 1353
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1371 1376
imp 1377 89
= 1359 386
imp 1379 89
all 1380
imp 1381 89
s 386
+ 1383 1
= 1384 1353
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1378 1394
all 1395
all 1396
imp 1378 89
all 1398
imp 1399 89
all 1400
= 5 51
imp 1402 89
imp 202 1291
imp 1403 1404
imp 927 1405
all 1406
all 1407
= 247 17
imp 1409 89
all 1410
imp 1411 89
imp 201 1291
imp 1412 1413
imp 927 1414
all 1415
all 1416
= 649 127
imp 1418 89
all 1419
imp 1420 89
s 161
+ 1422 1
= 1423 163
imp 1424 89
all 1425
imp 1426 89
imp 123 1427
imp 328 1428
imp 1421 1429
all 1430
all 1431
all 1432
all 1433
= 7 427
imp 1435 89
all 1436
imp 1437 89
imp 1282 1438
all 1439
imp 1378 466
imp 1412 1441
all 1442
all 1443
all 1441
imp 1282 1445
all 1446
* 17 17
+ 1448 1
= 1449 127
imp 1450 89
all 1451
imp 1452 89
= 1359 127
imp 1454 89
all 1455
imp 1456 89
= 752 1353
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
imp 1457 1462
imp 1463 89
imp 1464 123
imp 1453 1465
all 1466
all 1467
all 1468
all 1465
imp 371 89
imp 1470 1471
imp 1282 1472
all 1473
imp 1474 89
imp 1282 1475
imp 1476 89
imp 1290 1477
imp 1477 1290
imp 1479 89
imp 1478 1480
imp 1481 89
all 1482
imp 503 89
imp 219 1484
imp 1282 1485
all 1486
= 1 17
imp 1283 1488
imp 503 1489
all 1490
imp 1491 89
imp 1412 1492
imp 1493 89
imp 1487 1494
imp 1375 1495
imp 1412 1496
all 1497
all 1498
= 247 246
imp 1500 89
all 1501
imp 1502 89
= 59 246
imp 1504 89
all 1505
imp 1506 89
= 1 246
imp 1283 1508
imp 1507 1509
all 1510
imp 1511 89
imp 1503 1512
imp 1513 89
imp 1290 1471
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1283 1519
all 1520
imp 503 1471
imp 1290 1522
all 1523
imp 503 938
all 1525
imp 1524 1526
all 1527
all 1528
imp 371 119
imp 927 1530
all 1531
all 1532
= 59 51
imp 1534 89
all 1535
imp 1536 89
imp 1537 937
all 1538
imp 1537 89
imp 1290 1540
all 1541
imp 231 89
all 1543
imp 1544 89
imp 1545 206
all 1546
imp 371 371
imp 102 1548
all 1549
imp 1550 89
imp 92 1551
imp 1552 89
imp 1553 89
imp 102 1554
imp 1555 89
all 1556
+ 69 1
= 1558 127
imp 1559 89
imp 510 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 332 1568
all 1569
all 1570
= 17 0
= 1 127
imp 1572 1573
+ 341 5
= 1575 142
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
imp 510 1580
imp 1581 89
imp 580 1582
imp 1583 89
imp 1574 1584
imp 1585 89
imp 1562 1586
all 1587
all 1588
all 1589
all 1590
imp 1311 1488
+ 70 5
= 1593 127
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 466 1598
imp 1599 89
imp 328 1600
imp 1601 89
imp 1592 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
all 1607
all 1608
imp 503 371
imp 584 1610
all 1611
imp 1612 89
imp 371 1613
imp 1614 89
imp 1615 89
imp 503 1616
imp 1617 89
imp 584 371
imp 503 1619
all 1620
imp 1621 89
imp 503 1622
imp 1623 89
imp 1624 89
imp 371 1625
imp 1626 89
imp 1618 1627
all 1628
all 1629
all 1630
= 341 18
imp 1632 89
all 1633
imp 1634 89
imp 1635 931
imp 345 1636
all 1637
all 1638
all 1639
imp 1635 345
imp 931 1641
all 1642
all 1643
all 1644
+ 17 163
+ 0 341
= 1646 1647
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 927
all 1655
all 1656
* 282 5
+ 142 1658
* 282 1
+ 127 1660
= 1659 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
+ 127 1658
+ 17 1660
= 1669 1670
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
= 1659 1670
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
all 1682
imp 1683 89
imp 1677 1684
imp 1668 1685
all 1686
all 1687
all 1688
all 1689
* 142 5
+ 127 1691
* 142 1
+ 17 1693
= 1692 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
+ 17 1691
+ 127 1693
= 1702 1703
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1701 1710
all 1711
all 1712
all 1713
= 1693 127
imp 1715 89
all 1716
imp 1717 89
imp 1701 1677
imp 1718 1719
all 1720
all 1721
all 1722
all 1723
imp 927 1654
all 1725
all 1726
imp 455 371
imp 584 1728
all 1729
imp 1730 89
imp 584 1731
imp 1732 89
imp 1733 89
imp 503 1734
imp 1735 89
imp 503 1728
all 1737
imp 1738 89
imp 584 1739
imp 1740 89
imp 1741 89
imp 371 1742
imp 1743 89
imp 1736 1744
imp 1668 1745
all 1746
all 1747
all 1748
all 1749
imp 1572 1311
= 7 142
imp 1752 89
all 1753
imp 1754 89
+ 436 1
= 1756 142
imp 1757 89
imp 1755 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 580 1763
imp 1764 89
imp 1751 1765
imp 1766 89
imp 1562 1767
all 1768
all 1769
all 1770
all 1771
imp 1311 206
imp 328 1565
imp 1774 89
imp 1773 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
all 1780
all 1781
= 752 282
imp 1783 89
all 1784
imp 1785 89
* 142 127
+ 1787 17
= 1788 282
imp 1789 89
imp 1786 1790
imp 1791 89
= 7 282
imp 1793 89
all 1794
imp 1795 89
+ 1691 1
= 1797 282
imp 1798 89
imp 1796 1799
imp 1800 89
= 127 5
= 17 1
imp 1803 89
imp 1802 1804
imp 1805 89
imp 1801 1806
imp 1792 1807
all 1808
all 1809
all 1810
all 1811
all 1812
all 1813
imp 1586 1562
imp 1767 1815
imp 580 1816
all 1817
all 1818
all 1819
all 1820
imp 1586 1559
imp 1767 1822
all 1823
all 1824
all 1825
all 1826
+ 142 341
= 1646 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1604 1835
all 1836
all 1837
all 1838
= 127 0
= 5 17
imp 1840 1841
= 184 142
imp 1843 89
all 1844
imp 1845 89
+ 1693 17
= 1847 127
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
imp 1846 1852
imp 1853 89
imp 447 1854
imp 1855 89
imp 1842 1856
imp 1857 89
imp 455 1619
all 1859
imp 1860 89
imp 503 1861
imp 1862 89
imp 1863 89
imp 584 1864
imp 1865 89
imp 1744 1866
imp 1858 1867
all 1868
all 1869
all 1870
all 1871
imp 1618 89
all 1873
imp 1874 89
imp 462 1875
all 1876
all 1877
all 1878
all 1875
all 1880
* 436 1
= 1882 163
imp 1883 89
all 1884
imp 1885 89
imp 927 1886
all 1887
all 1888
all 1889
imp 1572 89
imp 1886 927
imp 1891 1892
all 1893
all 1894
all 1895
= 341 282
imp 1897 89
all 1898
imp 1899 89
= 341 142
imp 1901 89
all 1902
imp 1903 89
= 59 599
imp 1905 89
all 1906
imp 1907 89
imp 455 584
imp 1908 1909
all 1910
imp 1911 89
imp 1904 1912
imp 1913 89
imp 1914 89
imp 1900 1915
imp 1916 89
* 17 282
= 59 1918
imp 1919 89
all 1920
imp 1921 89
* 17 142
= 59 1923
imp 1924 89
all 1925
imp 1926 89
* 17 127
= 59 1928
imp 1929 89
all 1930
imp 1931 89
imp 1927 1932
imp 1922 1933
imp 1917 1934
all 1935
all 1936
all 1937
all 1938
all 1939
imp 119 927
all 1941
all 1942
= 55 17
imp 1944 89
all 1945
imp 1946 89
imp 371 1537
imp 503 1948
all 1949
imp 1950 89
imp 97 1951
imp 1952 89
imp 1953 89
imp 1947 1954
imp 1955 89
imp 1526 1956
all 1957
all 1958
imp 371 941
all 1960
= 59 436
imp 1962 89
all 1963
imp 1964 89
imp 1965 503
imp 503 1965
imp 1967 89
imp 1966 1968
imp 1969 89
imp 1961 1970
all 1971
all 1972
all 1973
imp 584 937
imp 371 1975
all 1976
imp 1965 371
imp 371 1965
imp 1979 89
imp 1978 1980
imp 1981 89
imp 1977 1982
all 1983
all 1984
all 1985
= 247 127
imp 1987 89
all 1988
imp 1989 89
imp 1283 1573
imp 584 1991
all 1992
imp 1993 89
imp 1990 1994
imp 1995 89
imp 345 89
imp 1997 931
imp 349 1998
imp 1998 349
imp 2000 89
imp 1999 2001
imp 2002 89
imp 1996 2003
all 2004
all 2005
all 2006
= 1693 5
imp 2008 89
all 2009
imp 2010 89
imp 2011 1718
imp 875 2012
all 2013
all 2014
imp 1494 2015
all 2016
all 2017
imp 1191 964
all 2019
all 2020
= 752 1196
imp 2022 89
all 2023
imp 2024 89
+ 1201 127
= 17 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
imp 2033 89
imp 2021 2034
imp 2035 89
imp 2036 89
imp 262 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 940
all 2046
imp 1526 2047
imp 2047 1526
hyp
imp 2045 89
all 2051
spec 922 1 2050
spec 921 17 2053
imp 455 938
all 2055
imp 455 1975
all 2057
imp 2056 2058
imp 931 2059
imp 1908 938
all 2061
imp 1908 941
all 2063
imp 2062 2064
imp 927 2065
all 2066
spec 947 17 2050
spec 2067 5 2068
spec 2060 1 2069
imp 1247 964
all 2071
all 2072
= 649 1252
imp 2074 89
all 2075
imp 2076 89
+ 1257 142
= 17 2078
imp 2079 89
all 2080
imp 2081 89
imp 2082 89
imp 2077 2083
imp 2084 89
imp 2085 89
imp 2073 2086
imp 2087 89
imp 2088 89
imp 262 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 319 282
imp 2098 89
all 2099
imp 2100 89
imp 1247 860
all 2102
all 2103
+ 650 1
= 2105 1252
imp 2106 89
all 2107
imp 2108 89
+ 1257 282
= 17 2110
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
imp 2104 2118
imp 2119 89
imp 2120 89
imp 262 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
= 184 810
imp 2130 89
all 2131
imp 2132 89
imp 2133 860
all 2134
all 2135
s 606
* 2137 5
s 2138
= 752 2139
imp 2140 89
all 2141
imp 2142 89
* 1 2139
+ 2144 127
= 17 2145
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2143 2150
imp 2151 89
imp 2152 89
imp 2136 2153
imp 2154 89
imp 2155 89
imp 262 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 931
imp 2129 2165
imp 2101 2166
= 319 599
imp 2168 89
all 2169
imp 2170 89
imp 1247 1038
all 2172
all 2173
imp 2174 2086
imp 2175 89
imp 2176 89
imp 262 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
v n10
= 184 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 1038
all 2191
all 2192
s 777
* 2194 5
s 2195
= 752 2196
imp 2197 89
all 2198
imp 2199 89
* 1 2196
+ 2201 127
= 17 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 89
imp 2200 2207
imp 2208 89
imp 2209 89
imp 2193 2210
imp 2211 89
imp 2212 89
imp 262 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 927
imp 2185 2222
imp 2171 2223
all 2224
imp 1247 1126
all 2226
all 2227
imp 2228 2086
imp 2229 89
imp 2230 89
imp 262 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 1236
imp 580 2240
all 2241
all 2242
* 5 2186
s 2244
+ 2245 1
= 2246 288
imp 2247 89
all 2248
imp 2249 89
+ 293 2244
= 142 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2250 2256
imp 2257 89
imp 281 2258
imp 1191 2259
all 2260
all 2261
imp 2262 1210
imp 2263 89
imp 2264 89
imp 262 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 1022 2259
all 2274
all 2275
imp 2276 1057
imp 2277 89
imp 2278 89
imp 262 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 927
imp 2273 2288
imp 147 2289
all 2290
all 2291
all 2292
spec 1242 5 2050
spec 2293 51 2294
spec 2243 127 2295
spec 2225 5 2296
spec 2167 1 2297
mp 447 2298 2050
spec 1277 5 2050
mp 2097 2299 2300
mp 2045 2301 2050
mp 927 2070 2302
imp 2164 2056
spec 2304 1 2050
mp 2045 2305 2050
mp 940 2303 2306
mp 943 2050 2307
intro 2308
gen 2309
mp 2052 2054 2310
intro 2311
dne 2312
intro 2313
mp 2049 2050 2314
imp 584 1471
imp 1290 2316
all 2317
imp 455 1471
imp 1290 2319
all 2320
imp 2321 2056
spec 1528 17 2050
spec 2322 1 2323
= 51 1
imp 2325 89
imp 1282 2326
spec 204 51 2050
spec 2327 1 2328
mp 1282 2050 2050
intro 2330
intro 2331
mp 1289 2050 2332
intro 2333
dne 2334
mp 1282 2329 2335
refl 1
law 2337
subst 1284 1 51 2050 2338
mp 2325 2336 2339
intro 2340
spec 2057 1 2050
mp 584 2342 2050
= 649 2139
imp 2344 89
all 2345
imp 2346 89
+ 2144 142
= 17 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 2355 89
imp 2136 2356
imp 2357 89
imp 2358 89
imp 262 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
= 70 142
imp 2368 89
all 2369
imp 2370 89
imp 927 2371
imp 2221 2372
imp 931 1900
imp 1140 2374
all 2375
spec 2017 1 2050
spec 2016 17 2377
mp 1290 2378 2050
spec 2376 142 2379
spec 2373 5 2380
mp 2367 2381 2050
mp 371 2382 2050
mp 503 2343 2383
mp 937 2341 2384
intro 2385
intro 2386
intro 2387
gen 2388
mp 2318 2324 2389
intro 2390
gen 2391
intro 2392
mp 2048 2315 2393
intro 2394
intro 2395
gen 2396
gen 2397
gen 2398
intro 2399
imp 1018 2012
all 2401
imp 2014 2402
all 2403
imp 931 345
imp 991 2405
all 2406
ind 2014
= 341 51
imp 2409 89
all 2410
imp 2411 89
spec 1541 17 2050
mp 1996 2413 2050
imp 266 860
all 2415
all 2416
imp 2417 980
imp 2418 89
imp 2419 89
imp 262 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 937
spec 993 5 2050
spec 2429 1 2430
mp 991 2431 2050
subst 2011 1 51 2432 2050
mp 2412 2414 2433
intro 2434
dne 2435
intro 2436
intro 2437
gen 2438
mp 2407 2408 2439
= 184 2137
imp 2441 89
all 2442
imp 2443 89
imp 2444 1038
all 2445
all 2446
s 650
* 2448 5
s 2449
= 752 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 127
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 2463 89
imp 2447 2464
imp 2465 89
imp 2466 89
imp 262 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 1194 2034
imp 2476 89
imp 2477 89
imp 262 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
* 1 142
= 5 2487
imp 2488 89
imp 2486 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2475 2494
imp 880 1126
all 2496
all 2497
imp 2498 1007
imp 2499 89
imp 2500 89
imp 262 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
* 1 282
= 5 2510
imp 2511 89
imp 2287 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2509 2517
all 2518
spec 1079 17 2050
spec 2519 5 2520
spec 2495 1 2521
mp 1018 2522 2050
= 1660 142
imp 2524 89
all 2525
imp 2526 89
= 1660 5
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
* 5 142
= 1660 2533
imp 2534 89
all 2535
imp 2536 89
imp 2532 2527
imp 2537 2538
imp 2538 2537
imp 2540 89
imp 2539 2541
= 247 282
imp 2543 89
all 2544
imp 2545 89
= 1 282
imp 1283 2547
imp 1908 2548
all 2549
imp 2550 89
imp 2546 2551
imp 2552 89
= 247 599
imp 2554 89
all 2555
imp 2556 89
= 59 606
imp 2558 89
all 2559
imp 2560 89
= 1 599
imp 1283 2562
imp 2561 2563
all 2564
imp 2565 89
imp 2557 2566
imp 2567 89
* 599 1
= 2569 69
imp 2570 89
all 2571
imp 2572 89
= 2569 17
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
= 2569 5
imp 2579 89
all 2580
imp 2581 89
imp 2578 2582
imp 2573 2583
imp 2583 2573
imp 2585 89
imp 2584 2586
imp 2587 89
imp 2568 2588
= 247 606
imp 2590 89
all 2591
imp 2592 89
= 59 777
imp 2594 89
all 2595
imp 2596 89
= 1 606
imp 1283 2598
imp 2597 2599
all 2600
imp 2601 89
imp 2593 2602
imp 2603 89
* 606 1
= 2605 69
imp 2606 89
all 2607
imp 2608 89
= 2605 17
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
= 2605 5
imp 2615 89
all 2616
imp 2617 89
imp 2614 2618
imp 2609 2619
imp 2619 2609
imp 2621 89
imp 2620 2622
imp 2623 89
imp 2604 2624
all 2625
spec 2006 142 2050
spec 2626 1 2627
spec 2589 127 2628
mp 2553 2629 2050
mp 2539 2050 2050
intro 2631
intro 2632
mp 2542 2630 2633
intro 2634
dne 2635
subst 2582 5 1069 2050 2050
mp 2537 2636 2637
mp 2532 2638 2050
mp 2527 2050 2639
intro 2640
= 2569 282
imp 2642 89
all 2643
imp 2644 89
imp 2582 2645
imp 2486 2646
spec 2647 1 2050
mp 1068 2648 2050
mp 2531 2649 2050
mp 2527 2050 2650
intro 2651
mp 2532 2641 2652
intro 2653
dne 2654
intro 2655
mp 1070 2050 2050
intro 2657
intro 2658
mp 1072 2050 2659
intro 2660
dne 2661
mp 1070 2656 2662
intro 2663
mp 1068 2050 2050
intro 2665
intro 2666
mp 1072 2050 2667
intro 2668
dne 2669
mp 1068 2664 2670
intro 2671
mp 1073 2672 2050
mp 2527 2050 2673
intro 2674
gen 2675
mp 1075 2523 2676
intro 2677
dne 2678
intro 2679
intro 2680
gen 2681
intro 2682
gen 2683
mp 2404 2440 2684
intro 2685
gen 2686
gen 2687
mp 2018 2400 2688
intro 2689
imp 349 931
imp 931 349
imp 2692 89
imp 2691 2693
imp 455 937
imp 371 2695
all 2696
= 59 161
imp 2698 89
all 2699
imp 2700 89
imp 2701 371
imp 371 2701
imp 2703 89
imp 2702 2704
imp 2705 89
imp 2697 2706
all 2707
spec 1985 5 2050
spec 2708 1 2709
spec 1983 17 2710
= 1 142
imp 1283 2712
imp 455 2713
= 247 142
imp 2715 89
all 2716
imp 2717 89
all 2714
imp 2719 89
imp 2718 2720
mp 2719 2050 2050
intro 2722
intro 2723
mp 2721 2050 2724
intro 2725
dne 2726
spec 2714 1 2727
mp 584 2728 2050
mp 1283 2729 2050
subst 584 1 127 2730 2050
mp 1718 2050 2731
intro 2732
dne 2733
intro 2734
intro 2735
gen 2736
mp 943 2711 2737
mp 2691 2050 2050
intro 2739
intro 2740
mp 2694 2738 2741
intro 2742
dne 2743
mp 349 2744 2050
intro 2745
intro 2746
mp 1999 2050 2747
= 1 69
* 1 17
= 70 2750
spec 66 5 2050
spec 2751 1 2752
refl 59
law 2754
subst 2749 59 64 2753 2755
= 1693 17
imp 2757 89
all 2758
imp 2759 89
= 1693 69
imp 2761 89
all 2762
imp 2763 89
imp 2760 2764
= 1660 17
imp 2766 89
all 2767
imp 2768 89
= 1660 69
imp 2770 89
all 2771
imp 2772 89
imp 2769 2773
all 2774
spec 352 17 2050
spec 2775 1 2776
spec 2765 5 2777
mp 1997 2050 2050
mp 931 2778 2779
subst 2011 64 59 2756 2780
mp 349 2050 2781
intro 2782
= 1693 163
imp 2784 89
all 2785
imp 2786 89
imp 1718 2787
spec 2775 5 2776
spec 2788 1 2789
mp 345 2790 2050
mp 349 2050 2791
intro 2792
mp 1997 2783 2793
intro 2794
dne 2795
intro 2796
mp 2000 2748 2797
intro 2798
intro 2799
gen 2800
gen 2801
gen 2802
mp 2007 2690 2803
intro 2804
imp 1932 371
imp 371 1932
imp 2807 89
imp 2806 2808
* 127 142
= 59 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 503
imp 503 2814
imp 2816 89
imp 2815 2817
imp 2818 89
imp 2697 2819
imp 2701 584
imp 584 2701
imp 2822 89
imp 2821 2823
imp 2824 89
imp 1961 2825
all 2826
spec 1973 5 2050
spec 2827 17 2828
spec 2820 1 2829
mp 1977 2830 2050
mp 2806 2050 2050
intro 2832
intro 2833
mp 2809 2831 2834
intro 2835
dne 2836
* 5 17
= 341 1069
spec 66 17 2050
spec 2839 5 2840
subst 927 69 2838 2841 2050
mp 1932 2837 2842
intro 2843
mp 1978 2050 2844
= 1 436
refl 69
law 2847
subst 2846 69 2838 2841 2848
= 70 127
imp 2850 89
all 2851
imp 2852 89
= 70 163
imp 2854 89
all 2855
imp 2856 89
imp 2853 2857
spec 352 1 2050
spec 351 5 2859
spec 2858 17 2860
mp 371 2861 2050
subst 927 2838 69 2849 2862
intro 2863
mp 1979 2845 2864
intro 2865
intro 2866
gen 2867
gen 2868
gen 2869
mp 1986 2805 2870
intro 2871
* 17 51
spec 53 17 2050
= 59 163
imp 2875 89
all 2876
imp 2877 89
imp 503 1537
imp 371 2879
all 2880
imp 2881 89
imp 1947 2882
imp 2883 89
imp 2884 89
imp 97 2885
imp 2886 89
= 55 127
imp 2888 89
all 2889
imp 2890 89
imp 584 1537
imp 503 2892
all 2893
imp 2894 89
imp 2891 2895
imp 2896 89
imp 2897 89
imp 1947 2898
imp 2899 89
= 59 1787
imp 2901 89
all 2902
imp 2903 89
* 142 51
= 59 2905
imp 2906 89
all 2907
imp 2908 89
imp 2904 2909
imp 2701 2910
imp 2900 2911
= 55 142
imp 2913 89
all 2914
imp 2915 89
imp 455 1537
imp 584 2917
all 2918
imp 2919 89
imp 2916 2920
imp 2921 89
imp 2922 89
imp 2891 2923
imp 2924 89
= 59 2873
imp 2926 89
all 2927
imp 2928 89
imp 1927 2929
imp 1932 2930
imp 2925 2931
all 2932
imp 1908 584
imp 455 2934
all 2935
imp 2936 89
imp 1900 2937
imp 2938 89
imp 2939 89
imp 1904 2940
imp 2941 89
imp 1922 1932
imp 1927 2943
imp 2942 2944
all 2945
all 2946
spec 1939 1 2050
spec 1938 5 2948
spec 2947 51 2949
spec 2933 17 2950
spec 2912 1 2951
spec 1958 1 2050
spec 1957 5 2953
mp 1961 2954 2050
mp 2887 2952 2955
= 2750 70
spec 2876 17 2050
= 1 163
spec 2839 1 2840
refl 70
law 2961
subst 2959 70 2750 2960 2962
mp 2957 2958 2963
intro 2964
mp 2878 2956 2965
mp 1965 2966 2050
subst 927 2873 17 2874 2967
intro 2968
mp 1966 2050 2969
= 70 1691
imp 2971 89
all 2972
imp 2973 89
imp 2371 2974
spec 351 17 2859
spec 2975 5 2976
mp 503 2977 2050
intro 2978
mp 1967 2970 2979
intro 2980
intro 2981
gen 2982
gen 2983
gen 2984
mp 1974 2872 2985
intro 2986
spec 97 5 2050
mp 1947 2050 2988
spec 97 1 2050
mp 97 2050 2990
spec 1942 1 2050
spec 1941 51 2992
spec 942 1 2050
mp 503 2994 2050
mp 371 2995 2050
mp 937 2993 2996
intro 2997
intro 2998
gen 2999
mp 1950 2991 3000
intro 3001
mp 1953 2989 3002
intro 3003
intro 3004
gen 3005
gen 3006
mp 1959 2987 3007
intro 3008
spec 92 5 2050
subst 931 5 1 2050 3010
intro 3011
gen 3012
gen 3013
mp 1943 3009 3014
intro 3015
* 127 599
= 59 3017
imp 3018 89
all 3019
imp 3020 89
= 59 884
imp 3022 89
all 3023
imp 3024 89
* 142 606
= 59 3026
imp 3027 89
all 3028
imp 3029 89
* 142 599
= 59 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 371
imp 3030 3036
all 3037
imp 3038 89
imp 3025 3039
imp 3040 89
imp 3041 89
imp 3021 3042
imp 3043 89
imp 3044 89
all 3045
* 282 777
= 59 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 1610
all 3052
imp 3053 89
imp 371 3054
imp 3055 89
imp 3056 89
imp 3030 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
* 5 127
spec 1880 2533 2050
spec 3062 3063 3064
= 70 2810
imp 3066 89
all 3067
imp 3068 89
= 341 884
imp 3070 89
all 3071
imp 3072 89
= 341 3017
imp 3074 89
all 3075
imp 3076 89
mp 3041 2050 2050
intro 3078
intro 3079
mp 3043 2050 3080
intro 3081
dne 3082
mp 3038 2050 2050
intro 3084
intro 3085
mp 3040 3083 3086
intro 3087
dne 3088
spec 3037 17 3089
= 1918 1918
spec 3075 282 2050
refl 1918
law 3093
mp 3091 3092 3094
intro 3095
mp 3077 3090 3096
= 1923 1923
spec 3071 142 2050
refl 1923
law 3100
mp 3098 3099 3101
intro 3102
mp 3073 3097 3103
* 142 282
= 341 3105
imp 3106 89
all 3107
imp 3108 89
= 70 3105
imp 3110 89
all 3111
imp 3112 89
imp 931 2011
imp 1718 3114
imp 927 2531
imp 2769 3116
all 3117
spec 935 17 2050
spec 3118 5 3119
spec 3115 2810 3120
= 341 3031
imp 3122 89
all 3123
imp 3124 89
= 341 3026
imp 3126 89
all 3127
imp 3128 89
* 282 606
= 59 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 503
imp 3051 3135
= 70 3031
imp 3137 89
all 3138
imp 3139 89
all 3136
imp 3141 89
imp 3140 3142
= 70 3026
imp 3144 89
all 3145
imp 3146 89
imp 3143 89
imp 3148 89
imp 3147 3149
mp 3148 2050 2050
intro 3151
intro 3152
mp 3150 2050 3153
intro 3154
dne 3155
mp 3141 2050 2050
intro 3157
intro 3158
mp 3143 3156 3159
intro 3160
dne 3161
spec 3136 17 3162
mp 3129 3163 2050
mp 3125 3164 2050
mp 345 3121 3165
* 282 599
= 59 3167
imp 3168 89
all 3169
imp 3170 89
* 282 17
* 3172 1
= 3173 1658
imp 3174 89
all 3175
imp 3176 89
imp 927 3177
* 599 17
* 3179 1
* 599 5
= 3180 3181
imp 3182 89
all 3183
imp 3184 89
imp 927 3185
all 3186
spec 1889 127 2050
spec 3187 1 3188
spec 3178 142 3189
imp 2561 1908
imp 2597 3191
= 1660 599
imp 3193 89
all 3194
imp 3195 89
all 3192
imp 3197 89
imp 3196 3198
= 1660 606
imp 3200 89
all 3201
imp 3202 89
imp 3199 89
imp 3204 89
imp 3203 3205
mp 3204 2050 2050
intro 3207
intro 3208
mp 3206 2050 3209
intro 3210
dne 3211
mp 3197 2050 2050
intro 3213
intro 3214
mp 3199 3212 3215
intro 3216
dne 3217
spec 3192 1 3218
* 1691 1
= 3220 3026
imp 3221 89
all 3222
imp 3223 89
imp 1840 89
= 142 0
imp 3226 89
imp 3177 927
imp 3227 3228
= 282 0
imp 3230 89
imp 3185 927
imp 3231 3232
all 3233
spec 1895 127 2050
spec 3234 1 3235
spec 3229 599 3236
mp 3225 3237 2050
= 1 1691
refl 341
law 3240
subst 3239 341 5 2050 3241
mp 3147 2050 2050
intro 3243
intro 3244
mp 3150 2050 3245
intro 3246
dne 3247
subst 3051 5 341 3242 3248
mp 3224 3238 3249
mp 2561 3219 3250
= 3220 3031
imp 3252 89
all 3253
imp 3254 89
spec 3229 282 3236
mp 3225 3256 2050
mp 3140 2050 2050
intro 3258
intro 3259
mp 3143 3156 3260
intro 3261
dne 3262
subst 3134 5 341 3242 3263
mp 3255 3257 3264
mp 1908 3251 3265
mp 455 3190 3266
subst 3171 341 5 2050 3267
mp 3113 3166 3268
mp 3109 2050 3269
intro 3270
gen 3271
mp 930 3104 3272
intro 3273
dne 3274
mp 3069 2050 3275
intro 3276
gen 3277
mp 3046 3065 3278
intro 3279
dne 3280
mp 1932 2050 3281
intro 3282
= 1 1928
= 1069 0
refl 5
law 3286
subst 1488 5 0 2050 3287
spec 49 17 2050
subst 3285 0 5 3288 3289
refl 2838
law 3291
subst 3284 2838 0 3290 3292
spec 102 1 2050
subst 927 0 2838 3293 3294
mp 1932 2050 3295
intro 3296
mp 1312 3283 3297
intro 3298
dne 3299
intro 3300
intro 3301
intro 3302
gen 3303
gen 3304
gen 3305
gen 3306
gen 3307
mp 1940 3016 3308
intro 3309
spec 343 1 2050
= 142 208
imp 3312 89
all 3313
spec 213 127 2050
mp 3225 3315 2050
= 163 17
* 163 208
= 3318 235
* 161 208
* 127 208
= 3320 3321
= 161 127
imp 3322 3323
* 1149 208
= 3325 236
= 1149 5
imp 3326 3327
all 3328
spec 244 163 2050
spec 3329 17 3330
spec 3324 1 3331
* 161 1
= 3333 341
* 161 282
= 3335 1
* 1787 5
* 282 142
* 3338 17
= 3339 1
= 1660 2510
spec 66 142 2050
spec 3341 17 3342
subst 3340 161 1923 3343 2050
* 5 2810
= 1 3339
* 2810 5
* 3105 17
= 3348 1
* 127 2533
* 142 1918
= 3351 1
* 3063 142
* 1923 1
* 17 1693
= 3354 3355
* 163 1
* 127 59
= 3357 3358
all 3359
spec 86 5 2050
spec 3360 127 3361
spec 3356 142 3362
* 163 142
= 3335 2510
= 1693 2487
spec 66 127 2050
spec 3366 5 3367
refl 3364
law 3369
subst 3365 163 3063 3368 3370
= 1 3335
* 142 70
= 3333 3373
* 1658 1
* 282 59
= 3375 3376
all 3377
spec 86 127 2050
spec 3378 5 3379
spec 3374 142 3380
subst 3372 3364 3350 3381 3370
subst 3352 3364 3353 3371 3382
subst 3352 3353 3345 3363 3383
* 127 1691
* 142 3172
= 3386 1693
spec 3341 5 3342
refl 3385
law 3389
subst 3387 1691 2533 3388 3390
* 3105 1
* 142 1660
= 3392 3393
spec 3378 142 3379
spec 3394 5 3395
subst 3349 3385 3350 3391 3396
subst 3349 3350 3345 3384 3397
= 3339 2750
spec 3341 127 3342
refl 3337
law 3401
subst 3399 1787 2810 3400 3402
subst 3340 3347 3345 3398 3403
subst 3346 3337 3345 3404 3402
subst 3336 3353 3345 3363 3371
subst 3336 3345 3337 3405 3406
subst 3336 3337 1923 3344 3407
subst 3334 142 208 2050 3408
mp 3319 3332 3409
mp 3317 2050 3410
intro 3411
gen 3412
mp 3314 3316 3413
intro 3414
dne 3415
mp 924 3311 3416
intro 3417
mp 345 2050 3418
intro 3419
gen 3420
mp 1885 2050 3421
intro 3422
dne 3423
intro 3424
intro 3425
gen 3426
gen 3427
gen 3428
mp 1896 3310 3429
intro 3430
* 1787 1
= 3432 161
imp 3433 89
all 3434
imp 3435 89
spec 3434 1 2050
= 3337 1
* 127 70
* 142 163
= 3440 1693
refl 3439
law 3442
subst 3441 70 5 2050 3443
* 1 1928
= 1 3440
= 3440 1
* 127 2750
* 142 3063
= 3449 1
* 1 436
* 5 1787
= 3452 59
spec 3366 17 3367
refl 3451
law 3455
subst 3453 436 1928 3454 3456
* 1069 17
* 2533 1
* 5 1693
= 3459 3460
spec 86 1 2050
spec 85 127 3462
spec 3461 17 3463
* 341 17
* 1691 127
= 3466 1069
spec 3366 1 3367
refl 3465
law 3469
subst 3467 341 1069 3468 3470
= 1 3466
* 142 59
= 3220 3473
spec 3378 1 3379
spec 3474 17 3475
subst 3472 3465 3448 3476 3470
subst 3450 3465 3458 3471 3477
subst 3450 3458 3451 3464 3478
subst 3450 3451 3445 3457 3479
subst 3441 70 2750 2960 3443
subst 3447 3448 3445 3480 3481
subst 3446 3439 3445 3482 3443
* 1928 1
= 3347 1
* 17 1069
= 3350 1
* 2750 127
* 3063 1
* 5 341
= 3489 3490
spec 85 17 3462
spec 3491 127 3492
* 70 127
= 3364 2487
refl 3494
law 3496
subst 3495 70 2750 2960 3497
= 1 3364
all 3474
spec 86 17 2050
spec 3500 1 3501
spec 3359 127 3502
subst 3499 3494 3486 3503 3497
subst 3487 3494 3488 3498 3504
subst 3487 3488 3445 3493 3505
* 17 341
= 3385 341
refl 3507
law 3509
subst 3508 341 1069 3468 3510
* 2810 1
* 127 1693
= 3512 3513
spec 3500 127 3501
spec 3514 1 3515
subst 3485 3507 3486 3511 3516
subst 3485 3486 3445 3506 3517
= 3337 64
refl 1882
law 3520
subst 3519 436 1928 3454 3521
subst 3438 3484 3445 3518 3522
subst 3438 3445 3439 3483 3523
subst 3438 3439 163 3444 3524
mp 1883 3437 3525
intro 3526
mp 3436 2050 3527
intro 3528
gen 3529
mp 926 2050 3530
intro 3531
dne 3532
intro 3533
gen 3534
gen 3535
gen 3536
mp 1890 3431 3537
intro 3538
= 25 17
imp 3540 89
all 3541
imp 3542 89
= 128 127
imp 3544 89
all 3545
imp 3546 89
imp 455 1610
all 3548
imp 3549 89
imp 371 3550
imp 3551 89
imp 3552 89
imp 584 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3547 3558
= 25 142
imp 3560 89
all 3561
imp 3562 89
imp 3563 1875
all 3564
spec 1878 5 2050
spec 3565 5 3566
spec 3559 1 3567
spec 107 5 2050
mp 3543 3568 3569
gen 3570
gen 3571
mp 1881 3539 3572
intro 3573
= 25 386
imp 3575 89
all 3576
imp 3577 89
imp 3578 1875
all 3579
all 3580
imp 1878 3581
all 3582
= 25 0
imp 3584 89
all 3585
imp 3586 89
imp 3587 1875
all 3588
all 3589
ind 1878
imp 503 1548
all 3592
imp 3593 89
imp 92 3594
imp 3595 89
imp 3596 89
imp 371 3597
imp 3598 89
spec 1873 1 2050
= 70 17
imp 3601 89
all 3602
imp 3603 89
imp 503 503
imp 371 3605
all 3606
imp 3607 89
imp 3604 3608
imp 3609 89
imp 3610 89
imp 927 3611
imp 3612 89
spec 1546 5 2050
mp 3587 3614 2050
subst 1488 5 0 3615 3287
spec 1556 1 2050
subst 3613 0 5 3616 3617
mp 3599 3600 3618
intro 3619
intro 3620
gen 3621
gen 3622
mp 3590 3591 3623
imp 1572 1284
= 1575 17
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 510 3630
imp 3631 89
imp 580 3632
imp 3633 89
imp 3625 3634
imp 3635 89
imp 3636 89
all 3637
spec 1608 1 2050
spec 1607 5 3639
imp 1866 89
all 3641
imp 3642 89
imp 1744 89
all 3644
= 25 282
imp 3646 89
all 3647
imp 3648 89
imp 3649 1875
= 25 599
imp 3651 89
all 3652
imp 3653 89
imp 3654 1875
all 3655
spec 3656 1 2050
spec 3650 17 3657
= 7 648
imp 3659 89
all 3660
imp 3661 89
spec 355 1 2050
spec 354 127 3663
= 128 648
imp 3665 89
all 3666
imp 3667 89
imp 722 201
imp 1846 3669
= 752 17
imp 3671 89
all 3672
imp 3673 89
= 752 5
imp 3675 89
all 3676
imp 3677 89
imp 123 3678
imp 3674 3679
all 3680
spec 140 208 2050
spec 3681 17 3682
spec 3670 386 3683
mp 3633 2050 2050
intro 3685
intro 3686
mp 3635 2050 3687
intro 3688
dne 3689
= 0 17
imp 3691 89
= 2 127
imp 3693 89
all 3694
imp 3695 89
= 0 1
imp 3697 89
imp 3698 332
imp 112 3699
spec 225 0 2050
spec 3700 17 3701
spec 112 17 2050
mp 3696 3702 3703
refl 0
law 3705
subst 206 0 17 2050 3706
mp 1572 2050 3707
intro 3708
mp 3692 3704 3709
mp 580 3690 3710
mp 510 2050 2050
intro 3712
intro 3713
mp 3631 3711 3714
intro 3715
dne 3716
mp 510 3684 3717
mp 3668 3718 2050
mp 3662 3664 3719
mp 451 3658 3720
imp 1908 1728
all 3722
imp 3723 89
imp 584 3724
imp 3725 89
imp 3726 89
imp 455 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
spec 3730 1 2050
= 17 127
imp 3226 3734
+ 1660 127
= 3736 142
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 1786 3741
imp 3742 89
imp 2101 3743
imp 3744 89
imp 3735 3745
imp 3746 89
imp 1908 371
imp 584 3748
all 3749
imp 3750 89
imp 455 3751
imp 3752 89
imp 3753 89
imp 503 3754
imp 3755 89
imp 3756 3729
imp 3747 3757
= 5 142
imp 3230 3759
+ 2569 17
= 3761 282
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 770 3766
imp 3767 89
imp 2171 3768
imp 3769 89
imp 3760 3770
imp 3771 89
imp 2561 371
imp 503 3773
all 3774
imp 3775 89
imp 1908 3776
imp 3777 89
imp 3778 89
imp 371 3779
imp 3780 89
imp 2561 3748
all 3782
imp 3783 89
imp 455 3784
imp 3785 89
imp 3786 89
imp 1908 3787
imp 3788 89
imp 3781 3789
imp 3772 3790
all 3791
= 599 0
imp 3793 1841
= 319 606
imp 3795 89
all 3796
imp 3797 89
+ 2605 17
= 3799 127
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 1022 3804
imp 3805 89
imp 3798 3806
imp 3807 89
imp 3794 3808
imp 3809 89
imp 2597 371
imp 503 3811
all 3812
imp 3813 89
imp 2561 3814
imp 3815 89
imp 3816 89
imp 371 3817
imp 3818 89
imp 2597 1619
all 3820
imp 3821 89
imp 503 3822
imp 3823 89
imp 3824 89
imp 2561 3825
imp 3826 89
imp 3819 3827
imp 3810 3828
all 3829
all 3830
spec 1871 127 2050
spec 3831 17 3832
spec 3792 5 3833
spec 3758 1 3834
mp 1858 3835 2050
mp 1744 3836 2050
mp 1866 3733 3837
intro 3838
mp 3732 2050 3839
intro 3840
gen 3841
mp 3645 3721 3842
intro 3843
dne 3844
mp 3643 2050 3845
intro 3846
gen 3847
mp 3638 3640 3848
intro 3849
dne 3850
mp 1875 2050 3851
intro 3852
subst 3613 0 5 3288 3617
mp 3599 3600 3854
intro 3855
mp 1875 2050 3856
intro 3857
mp 1312 3853 3858
intro 3859
dne 3860
intro 3861
gen 3862
gen 3863
intro 3864
gen 3865
mp 3583 3624 3866
mp 1879 3574 3867
intro 3868
imp 455 3748
all 3870
imp 3871 89
imp 455 3872
imp 3873 89
imp 3874 89
imp 584 3875
imp 3876 89
imp 3877 3729
imp 1908 1610
all 3879
imp 3880 89
imp 371 3881
imp 3882 89
imp 3883 89
imp 455 3884
imp 3885 89
imp 503 3748
all 3887
imp 3888 89
imp 455 3889
imp 3890 89
imp 3891 89
imp 371 3892
imp 3893 89
imp 3886 3894
all 3895
spec 1630 17 2050
spec 3896 127 3897
spec 3878 1 3898
+ 142 1660
= 1669 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
+ 142 3181
+ 282 2569
= 3908 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3756 3877
imp 3916 3917
* 606 5
+ 282 3919
+ 127 2605
= 3920 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
imp 455 3773
all 3929
imp 3930 89
imp 1908 3931
imp 3932 89
imp 3933 89
imp 584 3934
imp 3935 89
imp 3936 3781
imp 3928 3937
all 3938
* 777 5
+ 142 3940
* 777 1
+ 127 3942
= 3941 3943
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 584 3811
all 3951
imp 3952 89
imp 2561 3953
imp 3954 89
imp 3955 89
imp 503 3956
imp 3957 89
imp 3958 3819
imp 3950 3959
all 3960
all 3961
spec 1749 127 2050
spec 3962 5 3963
spec 3939 17 3964
spec 3918 1 3965
imp 3226 1573
+ 1660 5
= 3968 142
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 1796 3973
imp 3974 89
imp 2101 3975
imp 3976 89
imp 3967 3977
imp 3978 89
+ 17 3181
= 3980 3909
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3979 3987
imp 1311 2712
= 1593 282
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 466 3994
imp 3995 89
imp 328 3996
imp 3997 89
imp 3989 3998
imp 3999 89
+ 599 341
= 1646 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4000 4008
all 4009
spec 1838 17 2050
spec 4010 127 4011
spec 3988 5 4012
mp 1858 4013 2050
mp 3907 3966 4014
mp 1744 4015 2050
mp 1736 3899 4016
intro 4017
intro 4018
gen 4019
gen 4020
gen 4021
gen 4022
mp 1872 3869 4023
intro 4024
imp 1572 206
+ 163 1
= 4027 142
imp 4028 89
imp 1755 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 580 4034
imp 4035 89
imp 4026 4036
imp 4037 89
imp 4038 89
all 4039
= 1558 282
imp 4041 89
imp 510 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 328 4047
imp 4048 89
imp 1773 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
spec 1781 17 2050
spec 4054 5 4055
+ 282 1693
= 1692 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
spec 4062 1 2050
+ 5 70
* 17 0
+ 127 4067
= 4066 4068
spec 1830 0 2050
= 1646 1
+ 163 17
= 4072 1
* 127 0
+ 142 4074
= 1 4075
= 4075 1
+ 127 0
add0 127
law 4079
= 4075 143
mul0 17
law 4082
refl 4068
law 4084
subst 4081 4067 0 4083 4085
subst 4077 4078 127 4080 4086
subst 4076 4068 127 4087 4085
= 5 127
imp 1572 4089
+ 341 17
= 4091 142
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 827 4096
imp 4097 89
imp 580 4098
imp 4099 89
imp 4090 4100
imp 4101 89
imp 1840 1311
= 162 282
imp 4104 89
imp 1796 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 447 4110
imp 4111 89
imp 4103 4112
imp 4113 89
imp 1840 2712
+ 1693 5
= 4116 282
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
imp 1755 4121
imp 4122 89
imp 447 4123
imp 4124 89
imp 4115 4125
imp 4126 89
imp 4127 4028
imp 4114 4128
imp 3226 1311
= 7 599
imp 4131 89
all 4132
imp 4133 89
+ 3172 1
= 4135 599
imp 4136 89
imp 4134 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 2101 4142
imp 4143 89
imp 4130 4144
imp 4145 89
imp 3226 2547
= 3968 599
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
imp 1796 4152
imp 4153 89
imp 2101 4154
imp 4155 89
imp 4147 4156
imp 4157 89
imp 4158 1798
imp 4146 4159
all 4160
= 1756 606
imp 4162 89
imp 1755 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 580 4168
imp 4169 89
imp 1751 4170
imp 4171 89
imp 1572 2562
= 1575 606
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 510 4178
imp 4179 89
imp 580 4180
imp 4181 89
imp 4173 4182
imp 4183 89
= 1558 599
imp 4184 4185
imp 4172 4186
all 4187
all 4188
spec 1826 127 2050
spec 4189 17 4190
spec 4161 1 4191
spec 4129 5 4192
mp 4038 4193 2050
mp 4102 4194 2050
subst 4073 127 4068 4088 4195
+ 2750 5
= 1 4072
= 4072 42
refl 1593
law 4200
subst 4199 70 2750 2960 4201
subst 4198 1593 4197 4202 4201
+ 5 2750
= 25 42
spec 15 5 2050
spec 4205 2750 4206
= 1646 25
refl 4066
law 4209
subst 4208 70 2750 2960 4210
subst 4071 4204 4197 4207 4211
subst 4071 4197 1593 4203 4212
subst 4071 1593 4068 4196 4213
mp 4069 4070 4214
intro 4215
mp 1832 4065 4216
intro 4217
mp 4064 2050 4218
intro 4219
gen 4220
mp 4040 4056 4221
intro 4222
dne 4223
intro 4224
gen 4225
gen 4226
gen 4227
mp 1839 4025 4228
intro 4229
imp 1840 1572
+ 1787 1
= 4232 282
imp 4233 89
imp 1796 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 447 4239
imp 4240 89
imp 4231 4241
imp 4242 89
imp 4127 1760
imp 4243 4244
imp 447 4245
imp 4158 1801
imp 4146 4247
imp 2101 4248
all 4249
imp 4185 89
imp 510 4251
imp 4252 89
imp 4184 4253
imp 4172 4254
imp 580 4255
all 4256
all 4257
spec 1820 127 2050
spec 4258 17 4259
spec 4250 5 4260
spec 4246 1 4261
mp 580 4262 3710
mp 1767 4263 2050
mp 1586 4264 2050
mp 1559 2050 2050
intro 4266
intro 4267
mp 1561 4265 4268
intro 4269
dne 4270
mp 1559 2050 4271
intro 4272
= 532 1
mp 1574 2050 2050
intro 4275
intro 4276
mp 1585 2050 4277
intro 4278
dne 4279
mp 1572 4280 2050
spec 3 1 2050
= 532 13
= 436 1
* 0 5
spec 49 5 2050
= 436 2750
subst 4287 17 0 2050 2848
subst 4284 4285 0 4286 4288
refl 1558
law 4290
subst 4283 69 0 4289 4291
subst 4274 2 1 4282 4292
subst 4274 1 127 4281 4293
mp 1559 2050 4294
intro 4295
mp 1891 4273 4296
intro 4297
dne 4298
intro 4299
intro 4300
gen 4301
gen 4302
gen 4303
gen 4304
mp 1827 4230 4305
intro 4306
mp 1764 2050 2050
intro 4308
intro 4309
mp 1766 2050 4310
intro 4311
dne 4312
mp 580 4313 2050
= 532 142
imp 4315 89
imp 1846 4316
imp 4317 89
= 1847 282
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
imp 1846 4323
imp 4324 89
imp 1786 4320
imp 4326 89
+ 3338 1
= 4328 599
imp 4329 89
imp 4134 4330
imp 4331 89
= 127 1
imp 1841 89
imp 4333 4334
+ 1787 5
= 4336 282
imp 4337 89
imp 598 4338
imp 4339 89
= 752 599
imp 4341 89
all 4342
imp 4343 89
+ 3338 17
= 4345 599
imp 4346 89
imp 4344 4347
imp 4348 89
+ 1658 1
= 4350 599
imp 4351 89
imp 4134 4352
imp 4353 89
= 142 5
imp 4355 1804
imp 4356 89
imp 4354 4357
imp 4349 4358
= 649 606
imp 4360 89
all 4361
imp 4362 89
* 599 282
+ 4364 127
= 4365 606
imp 4366 89
imp 4363 4367
imp 4368 89
= 7 606
imp 4370 89
all 4371
imp 4372 89
+ 3181 1
= 4374 606
imp 4375 89
imp 4373 4376
imp 4377 89
= 282 5
imp 4333 89
imp 4379 4380
imp 4381 89
imp 4378 4382
imp 4369 4383
all 4384
= 752 777
imp 4386 89
all 4387
imp 4388 89
* 606 599
+ 4390 17
= 4391 777
imp 4392 89
imp 4389 4393
imp 4394 89
= 7 777
imp 4396 89
all 4397
imp 4398 89
+ 3919 1
= 4400 777
imp 4401 89
imp 4399 4402
imp 4403 89
= 599 5
imp 4405 1804
imp 4406 89
imp 4404 4407
imp 4395 4408
all 4409
all 4410
= 752 810
imp 4412 89
all 4413
imp 4414 89
* 777 127
+ 4416 17
= 4417 810
imp 4418 89
imp 4415 4419
imp 4420 89
= 7 810
imp 4422 89
all 4423
imp 4424 89
+ 3940 1
= 4426 810
imp 4427 89
imp 4425 4428
imp 4429 89
imp 4430 1806
imp 4421 4431
all 4432
all 4433
all 4434
= 1788 2186
imp 4436 89
imp 1786 4437
imp 4438 89
= 1797 2186
imp 4440 89
imp 1796 4441
imp 4442 89
imp 4443 1806
imp 4439 4444
all 4445
all 4446
all 4447
all 4448
spec 1813 282 2050
spec 4449 142 4450
spec 4435 127 4451
spec 4411 5 4452
spec 4385 1 4453
spec 4359 17 4454
mp 4340 4455 2050
mp 4327 4456 2050
mp 1841 2050 2050
intro 4458
intro 4459
mp 4335 4457 4460
intro 4461
dne 4462
subst 4332 5 17 4463 2050
intro 4464
mp 1786 2050 2050
mp 4319 4466 2050
intro 4467
mp 4327 4465 4468
mp 1792 2050 4469
intro 4470
gen 4471
mp 4321 2050 4472
intro 4473
dne 4474
intro 4475
mp 4322 2050 2050
intro 4477
intro 4478
mp 4324 2050 4479
intro 4480
dne 4481
mp 4322 4476 4482
intro 4483
mp 1846 2050 2050
intro 4485
intro 4486
mp 4324 2050 4487
intro 4488
dne 4489
mp 1846 4484 4490
intro 4491
imp 1840 3759
imp 447 4325
imp 4494 89
imp 4493 4495
mp 4494 2050 2050
intro 4497
intro 4498
mp 4496 2050 4499
intro 4500
dne 4501
mp 447 4502 2050
mp 4325 4492 4503
intro 4504
mp 1757 2050 2050
intro 4506
intro 4507
mp 1759 2050 4508
intro 4509
dne 4510
mp 1757 4505 4511
intro 4512
mp 1755 2050 2050
intro 4514
intro 4515
mp 1759 2050 4516
intro 4517
dne 4518
mp 1755 4513 4519
intro 4520
mp 1760 4521 2050
mp 4318 2050 4522
intro 4523
gen 4524
mp 1762 4314 4525
intro 4526
dne 4527
intro 4528
intro 4529
intro 4530
gen 4531
gen 4532
gen 4533
gen 4534
mp 1821 4307 4535
intro 4536
= 282 208
imp 4538 89
all 4539
spec 425 142 2050
= 319 386
imp 4542 89
all 4543
imp 4544 89
= 319 648
imp 4546 89
all 4547
imp 4548 89
= 649 5
imp 4550 89
all 4551
imp 4552 89
imp 4553 332
imp 4549 4554
imp 123 332
imp 328 4556
all 4557
spec 140 51 2050
spec 4558 183 4559
spec 4555 142 4560
imp 112 323
spec 190 0 2050
spec 4562 17 4563
mp 3696 4564 3703
mp 4545 4561 4565
intro 4466
intro 4567
mp 1791 2050 4568
intro 4569
dne 4570
mp 1786 4566 4571
mp 2101 4541 4572
= 142 17
imp 1802 89
imp 4574 4575
imp 4576 89
= 649 6
imp 4578 89
all 4579
imp 4580 89
* 208 142
+ 4582 127
= 4583 599
imp 4584 89
imp 4581 4585
imp 4586 89
* 208 17
+ 4588 5
= 4589 599
imp 4590 89
imp 188 4591
imp 4592 89
= 128 282
imp 4594 89
all 4595
imp 4596 89
+ 282 1
= 4598 127
imp 4599 89
all 4600
imp 4601 89
+ 599 1
= 4603 5
imp 4604 89
all 4605
imp 4606 89
= 8 599
imp 4608 89
all 4609
imp 4610 89
= 282 1
imp 4611 4612
imp 4607 4613
spec 229 142 2050
spec 4614 17 4615
= 752 183
imp 4617 89
all 4618
imp 4619 89
* 6 127
+ 4621 17
= 4622 606
+ 58 142
= 4624 606
imp 4625 451
imp 4623 4626
imp 4620 4627
= 649 386
imp 4629 89
all 4630
imp 4631 89
* 183 5
+ 4633 127
= 4634 777
* 183 1
+ 4636 282
= 4637 777
imp 4638 219
imp 4635 4639
imp 4632 4640
all 4641
= 2105 648
imp 4643 89
all 4644
imp 4645 89
* 386 5
+ 4647 142
= 4648 810
= 674 810
imp 4650 219
imp 4649 4651
imp 4646 4652
all 4653
all 4654
= 656 2186
= 659 2186
imp 4657 219
imp 4656 4658
imp 654 4659
all 4660
all 4661
all 4662
v n11
= 656 4664
= 659 4664
imp 4666 219
imp 4665 4667
imp 654 4668
all 4669
all 4670
all 4671
all 4672
spec 668 599 2050
spec 4673 1 4674
spec 4663 5 4675
spec 4655 127 4676
spec 4642 17 4677
spec 4628 142 4678
mp 188 4679 2050
mp 4590 4680 2050
mp 4584 4681 2050
mp 4602 4616 4682
= 2105 183
imp 4684 89
all 4685
imp 4686 89
* 6 282
+ 4688 142
= 4689 606
+ 58 17
= 4691 606
imp 4692 4611
imp 4690 4693
imp 4687 4694
+ 876 1
= 4696 386
imp 4697 89
all 4698
imp 4699 89
+ 4633 282
= 4701 777
+ 4636 127
= 4703 777
imp 4704 219
imp 4702 4705
imp 4700 4706
all 4707
+ 2137 1
= 4709 648
imp 4710 89
all 4711
imp 4712 89
+ 4647 599
= 4714 810
imp 4715 4651
imp 4713 4716
all 4717
all 4718
spec 4663 127 4675
spec 4719 5 4720
spec 4708 142 4721
spec 4695 17 4722
mp 4581 4723 2050
mp 4584 4724 2050
mp 4590 4725 2050
mp 4597 4683 4726
mp 4574 2050 4727
+ 4582 5
= 4583 4729
+ 1 142
= 4731 42
imp 4732 4574
+ 1 282
= 4734 13
imp 4735 4379
all 4736
spec 46 127 2050
spec 4737 5 4738
spec 4733 4582 4739
= 4689 1
= 606 1
= 4622 4691
refl 142
law 4744
subst 2547 142 17 4727 4745
refl 4589
law 4747
subst 4743 17 142 4746 4748
= 1 4622
subst 4750 4589 599 2050 4748
subst 4742 4589 4729 4749 4751
subst 4741 599 4729 4752 2050
mp 4730 4740 4753
mp 1802 4728 4754
intro 4755
intro 4756
mp 4590 2050 2050
intro 4758
intro 4759
mp 4592 2050 4760
intro 4761
dne 4762
mp 4590 4757 4763
intro 4764
mp 188 2050 2050
intro 4766
intro 4767
mp 4592 2050 4768
intro 4769
dne 4770
mp 188 4765 4771
intro 4772
+ 1069 17
= 4774 606
imp 4775 89
imp 3678 4776
imp 4777 89
subst 4778 282 208 2050 2050
mp 4593 4773 4779
intro 4780
mp 4584 2050 2050
intro 4782
intro 4783
mp 4586 2050 4784
intro 4785
dne 4786
mp 4584 4781 4787
intro 4788
mp 4581 2050 2050
intro 4790
intro 4791
mp 4586 2050 4792
intro 4793
dne 4794
mp 4581 4789 4795
intro 4796
= 2105 5
imp 4798 89
all 4799
imp 4800 89
+ 2510 142
= 4802 606
imp 4803 89
imp 4801 4804
imp 4805 89
subst 4806 282 208 2050 2050
mp 4587 4797 4807
mp 4577 2050 4808
intro 4809
gen 4810
mp 4540 4573 4811
intro 4812
dne 4813
intro 4814
intro 4815
gen 4816
gen 4817
gen 4818
gen 4819
gen 4820
gen 4821
mp 1814 4537 4822
intro 4823
= 1558 142
imp 4825 89
imp 510 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 332 4834
spec 1570 5 2050
spec 4835 1 4836
spec 3700 1 3701
spec 112 1 2050
mp 112 4838 4839
subst 206 0 1 2050 3706
mp 206 2050 4841
intro 4842
mp 3698 4840 4843
mp 332 4837 4844
imp 4040 89
imp 1840 206
imp 1801 89
all 4848
imp 4849 89
imp 447 4850
imp 4851 89
imp 4847 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
spec 4855 5 2050
imp 1760 4243
imp 1801 4146
all 4860
imp 4253 4172
all 4862
all 4863
spec 1771 127 2050
spec 4864 17 4865
spec 4861 5 4866
spec 4859 1 4867
mp 1562 4868 2050
mp 1767 4858 4869
intro 4870
mp 4857 2050 4871
intro 4872
gen 4873
mp 1564 2050 4874
intro 4875
dne 4876
mp 4846 2050 4877
intro 4878
gen 4879
mp 1567 4845 4880
intro 4881
dne 4882
mp 1780 2050 4883
intro 4884
= 0 0
imp 206 4886
* 5 0
+ 4888 1
= 4889 17
imp 4890 89
imp 466 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 332 4896
imp 4897 89
imp 4887 4898
imp 4899 89
spec 1778 0 2050
intro 3706
mp 4887 2050 4902
imp 332 3698
spec 204 0 2050
spec 4904 1 4905
mp 332 4906 2050
subst 1284 1 0 2050 2338
mp 3697 4907 4908
intro 4909
dne 4910
intro 4911
mp 4897 4903 4912
intro 4913
mp 4900 4901 4914
intro 4915
mp 1780 2050 4916
intro 4917
mp 207 4885 4918
intro 4919
dne 4920
gen 4921
gen 4922
mp 1782 4824 4923
intro 4924
spec 4904 17 4905
= 319 183
imp 4927 89
all 4928
imp 4929 89
imp 201 332
imp 4930 4931
spec 4558 208 4559
spec 4932 17 4933
spec 4562 1 4563
mp 112 4935 4839
mp 323 4934 4936
mp 1561 2050 3714
intro 4938
dne 4939
mp 510 4937 4940
mp 580 4926 4941
refl 17
law 4943
subst 1573 17 0 2050 4944
mp 3691 4942 4945
intro 4946
dne 4947
intro 4948
mp 1751 2050 4949
spec 1761 1 2050
mp 1562 4951 2050
intro 4952
intro 4953
mp 1764 4950 4954
intro 4955
intro 4956
gen 4957
gen 4958
gen 4959
gen 4960
mp 1772 4925 4961
intro 4962
+ 127 69
+ 0 70
= 4964 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
spec 1656 1 2050
spec 1655 5 4973
+ 142 69
= 4975 4965
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
+ 142 70
= 4964 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
+ 142 163
+ 282 341
= 4991 4992
imp 4993 89
all 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
+ 282 163
+ 17 341
= 5000 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
= 4991 5001
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5008 5015
imp 4999 5016
+ 282 1691
= 5018 1703
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
= 5018 1694
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 1701 5032
imp 5025 5033
all 5034
spec 1689 1 2050
spec 1688 5 5036
spec 5035 17 5037
spec 5017 0 5038
+ 127 70
= 4975 5040
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
= 1646 4992
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5008 5054
spec 1713 1 2050
spec 1712 17 5056
spec 5055 5 5057
= 70 282
imp 5059 89
all 5060
imp 5061 89
+ 282 3181
+ 17 2569
= 5063 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
all 5069
imp 5070 89
imp 5071 5008
imp 5062 5072
= 341 599
imp 5074 89
all 5075
imp 5076 89
+ 127 3919
+ 17 2605
= 5078 5079
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 1701
imp 5077 5087
all 5088
spec 1723 1 2050
spec 1722 127 5090
spec 5089 17 5091
spec 5073 5 5092
mp 1733 2050 2050
intro 5094
intro 5095
mp 1735 2050 5096
intro 5097
dne 5098
mp 584 2050 2050
intro 5100
intro 5101
mp 1732 5099 5102
intro 5103
dne 5104
mp 584 5093 5105
mp 1668 5106 2050
mp 5047 5058 5107
mp 4990 5039 5108
spec 1726 1 2050
spec 1725 17 5110
mp 503 2050 2050
intro 5112
intro 5113
mp 1735 2050 5114
intro 5115
dne 5116
mp 503 5111 5117
mp 4982 5109 5118
mp 4972 4974 5119
mp 371 2050 5120
mp 584 2050 5105
imp 1908 503
imp 455 5123
all 5124
imp 5125 89
imp 5062 5126
imp 5127 89
imp 5128 89
imp 2371 5129
mp 5128 2050 2050
intro 5131
intro 5132
mp 5130 2050 5133
intro 5134
dne 5135
mp 5125 2050 2050
intro 5137
intro 5138
mp 5127 5136 5139
intro 5140
dne 5141
spec 5124 1 5142
+ 282 69
= 5144 4965
imp 5145 89
all 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
spec 1655 127 4973
= 5144 4983
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
+ 599 163
= 5160 4992
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
= 5160 5001
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5008 5174
imp 5167 5175
+ 606 1691
= 5177 1703
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
= 5177 1694
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 1701 5191
imp 5184 5192
all 5193
spec 1688 127 5036
spec 5194 17 5195
spec 5176 0 5196
+ 282 70
= 4975 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
spec 5055 127 5057
= 70 599
imp 5207 89
all 5208
imp 5209 89
= 3920 5079
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 5008
imp 5210 5218
= 341 606
imp 5220 89
all 5221
imp 5222 89
+ 127 3940
+ 17 3942
= 5224 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 1701
imp 5223 5233
all 5234
spec 1722 142 5090
spec 5235 17 5236
spec 5219 127 5237
mp 455 5238 2050
+ 142 2569
= 5063 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
+ 599 3919
= 5248 5079
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
+ 17 3919
+ 599 2605
= 5256 5257
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5255 5264
+ 17 3940
= 5266 3943
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5232 5273
all 5274
spec 1713 142 2050
spec 5275 127 5276
spec 5265 17 5277
mp 5247 5278 2050
mp 3916 5239 5279
mp 5205 5206 5280
mp 5159 5197 5281
mp 503 5111 2050
mp 4982 5282 5283
mp 5151 5152 5284
mp 584 5143 5285
mp 455 5286 2050
intro 5287
intro 5288
gen 5289
mp 1738 5122 5290
intro 5291
mp 1741 5121 5292
intro 5293
intro 5294
intro 5295
gen 5296
gen 5297
gen 5298
gen 5299
mp 1750 4963 5300
intro 5301
+ 0 1693
= 1692 5303
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
+ 17 4074
= 5311 1647
imp 5312 89
all 5313
imp 5314 89
spec 5308 0 2050
+ 5 4067
= 5317 4965
spec 5313 1 2050
= 5311 1
= 163 1
+ 0 163
= 1 5322
= 5322 1
+ 0 2750
spec 3 2750 2050
= 5322 2
refl 4965
law 5328
subst 5327 70 2750 2960 5329
subst 5324 5325 2750 5326 5330
subst 5323 4965 2750 5331 5329
subst 5321 2750 4965 5332 2960
subst 2959 70 5 2050 2962
subst 1803 70 4965 5333 5334
+ 5 0
add0 5
law 5337
= 5311 25
refl 5317
law 5340
subst 5339 4067 0 4083 5341
subst 5320 5336 5 5338 5342
subst 5320 5 4965 5335 5343
mp 5318 5319 5344
intro 5345
mp 5315 5316 5346
intro 5347
mp 5310 2050 5348
intro 5349
gen 5350
mp 926 2050 5351
intro 5352
dne 5353
intro 5354
gen 5355
gen 5356
mp 1727 5302 5357
intro 5358
+ 127 2569
= 3908 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
+ 142 2605
= 3920 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
+ 599 3940
+ 282 3942
= 5376 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
* 606 436
+ 282 5385
= 5386 5368
imp 5387 89
all 5388
imp 5389 89
spec 5382 69 2050
* 599 69
+ 142 5392
* 599 70
+ 127 5394
= 5393 5395
spec 5388 70 2050
= 5386 1
* 3179 5
+ 142 5399
* 606 127
* 5401 17
+ 282 5402
= 5403 1
+ 282 3179
= 5405 1
= 3908 1
+ 127 3180
* 5401 5
+ 142 5409
= 5410 1
* 17 599
* 1 5412
+ 5413 127
* 606 163
+ 142 5415
= 1 5416
= 5416 1
+ 127 5413
= 143 4731
spec 15 127 2050
spec 5420 5413 5421
= 5416 143
= 5415 1
* 599 2750
* 606 3063
= 5426 1
* 1 3179
* 5 5401
= 5429 59
* 1 606
= 2605 5431
spec 66 599 2050
spec 5432 17 5433
refl 5428
law 5435
subst 5430 3179 5412 5434 5436
* 1 599
* 5438 17
* 845 1
* 5 2605
= 5440 5441
spec 85 599 3462
spec 5442 17 5443
* 2569 17
* 3919 127
= 5446 1069
spec 5432 1 5433
refl 5445
law 5449
subst 5447 2569 5438 5448 5450
= 1 5446
* 3919 1
* 606 59
= 5453 5454
* 3940 1
* 777 59
= 5456 5457
all 5458
spec 86 599 2050
spec 5459 1 5460
spec 5455 17 5461
subst 5452 5445 5425 5462 5450
subst 5427 5445 5439 5451 5463
subst 5427 5439 5428 5444 5464
subst 5427 5428 5413 5437 5465
= 5415 2605
refl 5394
law 5468
subst 5467 70 2750 2960 5469
subst 5424 5425 5413 5466 5470
refl 5395
law 5472
subst 5423 5394 5413 5471 5473
subst 5418 5419 5414 5422 5474
subst 5417 5395 5414 5475 5473
= 5410 143
= 5409 1
* 5412 1
* 127 606
* 5480 5
= 5481 1
* 17 5438
* 127 845
= 5484 1
* 2750 599
spec 3491 599 3492
* 70 599
* 163 606
= 5489 5431
refl 5488
law 5491
subst 5490 70 2750 2960 5492
= 1 5489
spec 3359 599 3502
subst 5494 5488 5483 5495 5492
subst 5485 5488 5486 5493 5496
subst 5485 5486 5413 5487 5497
* 17 2569
* 127 3919
= 5500 341
refl 5499
law 5502
subst 5501 2569 5438 5448 5503
* 5480 1
* 127 2605
= 5505 5506
spec 3500 599 3501
spec 5507 1 5508
subst 5482 5499 5483 5504 5509
subst 5482 5483 5413 5498 5510
= 5409 64
refl 3180
law 5513
subst 5512 3179 5412 5434 5514
subst 5478 5479 5413 5511 5515
refl 5408
law 5517
subst 5477 3180 5413 5516 5518
subst 5411 5419 5414 5422 5519
subst 5411 5414 5395 5476 5520
+ 142 64
= 3908 5522
= 1 5401
refl 3179
law 5525
subst 5524 3179 282 2050 5526
refl 1661
law 5528
subst 5523 282 3179 5527 5529
subst 5407 5408 5395 5521 5530
subst 5406 1661 5395 5531 2050
+ 282 2750
= 5403 5533
refl 5400
law 5535
subst 5534 3179 282 2050 5536
subst 5404 1659 5395 5532 5537
* 5 5412
+ 5539 142
= 1 5403
+ 142 5539
= 4598 4734
spec 15 142 2050
spec 5543 5539 5544
= 5403 4598
= 5402 1
* 5412 5
* 5480 17
= 5549 1
* 17 949
* 17 606
* 127 5552
= 5553 1
* 2838 599
= 3484 3507
spec 3360 17 3361
spec 5556 599 5557
* 69 599
* 436 606
= 5560 5431
refl 5559
law 5562
subst 5561 69 2838 2841 5563
= 1 5560
= 1882 3439
spec 3500 5 3501
spec 5566 599 5567
subst 5565 5559 5551 5568 5563
subst 5554 5559 5555 5564 5569
subst 5554 5555 5539 5558 5570
* 17 3181
* 606 17
* 127 5573
= 5574 341
spec 5432 5 5433
refl 5572
law 5577
subst 5575 3181 949 5576 5578
spec 5507 5 5508
subst 5550 5572 5551 5579 5580
subst 5550 5551 5539 5571 5581
= 5402 2750
refl 5399
law 5584
subst 5583 3179 5412 5434 5585
subst 5547 5548 5539 5582 5586
subst 5546 5399 5539 5587 5536
subst 5404 5542 5540 5545 5588
subst 5541 5400 5540 5589 5536
= 5386 4598
= 5385 1
* 599 2838
* 606 1928
= 5594 1
* 5 3179
* 17 5401
= 5597 70
refl 5596
law 5599
subst 5598 3179 5412 5434 5600
* 949 17
* 5552 1
* 17 2605
= 5603 5604
spec 3360 599 3361
spec 5605 17 5606
* 3181 17
* 5573 127
= 5609 1069
refl 5608
law 5611
subst 5610 3181 949 5576 5612
= 1 5609
* 5573 1
* 606 70
= 5615 5616
spec 5459 5 5460
spec 5617 17 5618
subst 5614 5608 5593 5619 5612
subst 5595 5608 5602 5613 5620
subst 5595 5602 5596 5607 5621
subst 5595 5596 5539 5601 5622
= 5385 2605
refl 5392
law 5625
subst 5624 69 2838 2841 5626
subst 5592 5593 5539 5623 5627
refl 5393
law 5629
subst 5591 5392 5539 5628 5630
subst 5398 5542 5540 5545 5631
subst 5398 5540 5400 5590 5632
subst 5398 5400 5395 5538 5633
mp 5396 5397 5634
intro 5635
mp 5390 5391 5636
intro 5637
mp 5384 2050 5638
intro 5639
gen 5640
mp 1664 2050 5641
intro 5642
dne 5643
mp 5375 2050 5644
intro 5645
gen 5646
mp 1667 2050 5647
intro 5648
dne 5649
mp 5367 2050 5650
intro 5651
gen 5652
mp 1717 2050 5653
intro 5654
dne 5655
intro 5656
intro 5657
gen 5658
gen 5659
gen 5660
gen 5661
mp 1724 5359 5662
intro 5663
spec 3914 1 2050
= 1694 1692
spec 3902 5 2050
+ 142 3172
= 1 5668
refl 1692
law 5670
subst 5669 1692 1694 2050 5671
mp 5666 5667 5672
intro 5673
mp 3904 5665 5674
intro 5675
mp 3916 2050 5676
intro 5677
gen 5678
mp 1697 2050 5679
intro 5680
dne 5681
mp 3907 2050 5682
intro 5683
gen 5684
mp 1700 2050 5685
intro 5686
dne 5687
intro 5688
gen 5689
gen 5690
gen 5691
mp 1714 5664 5692
intro 5693
= 5063 5360
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
= 5248 5368
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
+ 606 3940
= 5709 5377
imp 5710 89
all 5711
imp 5712 89
imp 5713 89
all 5714
imp 5715 89
* 810 5
+ 777 5717
* 810 1
+ 599 5719
= 5718 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
* 777 148
+ 606 5728
= 5729 5377
imp 5730 89
all 5731
imp 5732 89
spec 5725 150 2050
* 606 150
+ 599 5735
* 606 25
+ 142 5737
= 5736 5738
spec 5731 25 2050
= 5729 1
+ 599 5401
+ 5742 3919
* 777 142
+ 606 5744
* 777 17
+ 5745 5746
= 5747 1
+ 282 5573
+ 5749 3919
+ 599 4416
+ 5751 5746
= 5752 1
+ 3920 5573
+ 599 5746
+ 5755 4416
= 5756 1
+ 5368 5573
+ 282 3940
+ 5759 4416
= 5760 1
+ 5552 142
+ 5431 5762
* 777 150
+ 282 5764
= 1 5765
= 5765 1
+ 5431 5552
+ 142 5768
* 127 777
+ 1023 5770
+ 282 5771
= 5772 1
+ 142 5552
+ 5431 5774
+ 282 5770
+ 1023 5776
+ 1023 1
= 5777 5778
spec 5543 5552 5544
refl 5775
law 5781
subst 5779 5774 5762 5780 5782
+ 282 5778
+ 1023 4598
= 5784 5785
+ 599 8
+ 5 4603
= 5787 5788
all 5789
spec 34 142 2050
spec 5790 5431 5791
spec 5786 5552 5792
subst 5773 5775 5763 5783 5793
= 5765 4598
= 5764 1
* 606 42
+ 5 127
* 777 5798
= 5799 1
+ 2605 5573
+ 3940 4416
= 5802 1
+ 5431 5573
+ 1023 4416
= 5805 5778
* 1 777
= 3942 5807
spec 66 606 2050
spec 5808 17 5809
refl 5804
law 5811
subst 5806 5573 5552 5810 5812
+ 1 4416
= 5802 5814
spec 5808 1 5809
refl 5801
law 5817
subst 5815 2605 5431 5816 5818
subst 5803 5804 5768 5813 5819
* 777 8
+ 3940 3942
= 5821 5822
* 810 8
+ 5717 5719
= 5824 5825
all 5826
spec 74 606 2050
spec 5827 1 5828
spec 5823 17 5829
subst 5800 5801 5768 5820 5830
= 5764 3942
+ 1 127
= 128 5833
spec 15 17 2050
spec 5834 1 5835
refl 5737
law 5837
subst 5832 25 42 5836 5838
subst 5796 5797 5768 5831 5839
refl 5738
law 5841
subst 5795 5737 5768 5840 5842
subst 5767 5769 5763 5794 5843
subst 5766 5738 5763 5844 5842
+ 5431 142
+ 5846 5552
+ 1023 282
+ 5848 5770
= 5849 1
+ 5848 1
= 5851 5785
* 17 810
+ 5853 5
+ 5854 1
+ 5853 8
= 5855 5856
all 5857
spec 23 5431 2050
spec 5858 142 5859
spec 5852 5552 5860
subst 5850 5775 5763 5783 5861
+ 5846 5573
+ 5848 4416
= 5864 5851
refl 5863
law 5866
subst 5865 5573 5552 5810 5867
= 5760 5814
= 5759 1
+ 142 5431
spec 5543 5431 5544
= 5759 4598
refl 5368
law 5874
subst 5873 2605 5431 5816 5875
subst 5870 5871 5846 5872 5876
refl 5758
law 5878
subst 5869 5368 5846 5877 5879
subst 5761 5863 5847 5868 5880
subst 5761 5847 5763 5862 5881
subst 5761 5763 5738 5845 5882
= 5756 5814
refl 5754
law 5885
subst 5884 3920 5368 2050 5886
subst 5757 5758 5738 5883 5887
+ 5552 282
+ 845 5889
= 1 5756
+ 845 282
+ 5892 5552
* 17 777
+ 5894 599
+ 5895 5770
= 5896 1
+ 282 5552
+ 845 5898
+ 599 5770
+ 5894 5900
+ 5894 1
= 5901 5902
+ 1 599
= 4603 5904
spec 15 282 2050
spec 5905 5552 5906
refl 5899
law 5908
subst 5903 5898 5889 5907 5909
+ 5895 1
+ 5894 4603
= 5911 5912
* 127 810
+ 5914 5
+ 5915 1
+ 5914 8
= 5916 5917
all 5918
spec 23 845 2050
spec 5919 282 5920
spec 5913 5552 5921
subst 5897 5899 5890 5910 5922
+ 5892 5573
+ 5895 4416
= 5925 5911
refl 5924
law 5927
subst 5926 5573 5552 5810 5928
= 5755 1
+ 282 845
spec 5905 845 5906
= 5755 4603
spec 5808 5 5809
refl 3920
law 5935
subst 5933 3919 845 5934 5936
subst 5930 5931 5892 5932 5937
subst 5884 3920 5892 5938 5886
subst 5757 5924 5893 5929 5939
subst 5757 5893 5890 5923 5940
subst 5891 5754 5890 5941 5886
+ 5889 845
+ 5770 599
+ 5944 5894
= 5945 1
+ 5552 5892
+ 5770 5902
+ 5770 1
+ 5894 5949
= 5948 5950
* 142 810
+ 5952 8
+ 5952 1
+ 5 5954
= 5953 5955
all 5956
spec 34 5552 2050
spec 5957 845 5958
spec 5951 282 5959
+ 5552 5931
+ 599 5894
+ 5770 5962
= 5963 5949
refl 5961
law 5965
subst 5964 5931 5892 5932 5966
+ 5944 1
+ 5770 4603
= 5968 5969
+ 5952 5
+ 5971 1
= 5972 5953
all 5973
spec 23 5552 2050
spec 5974 282 5975
spec 5970 845 5976
subst 5946 5961 5947 5967 5977
subst 5946 5947 5890 5960 5978
+ 5889 3919
+ 5944 5746
= 5981 5968
refl 5980
law 5983
subst 5982 3919 845 5934 5984
+ 1 5746
= 5752 5986
= 5751 1
= 5751 4603
refl 5749
law 5990
subst 5989 5573 5552 5810 5991
subst 5988 5898 5889 5907 5992
refl 5750
law 5994
subst 5987 5749 5889 5993 5995
subst 5753 5980 5943 5985 5996
subst 5753 5943 5890 5979 5997
subst 5753 5890 5754 5942 5998
subst 5753 5754 5738 5888 5999
= 5747 5986
refl 5743
law 6002
subst 6001 5742 5749 2050 6003
subst 5748 5750 5738 6000 6004
+ 5480 599
+ 845 6006
= 1 5747
+ 6006 845
* 142 777
+ 6010 606
+ 6011 5894
= 6012 1
+ 845 599
+ 5480 6014
+ 6010 5902
+ 6010 1
+ 5894 6017
= 6016 6018
* 282 810
+ 6020 8
+ 6020 1
+ 5 6022
= 6021 6023
all 6024
spec 34 5480 2050
spec 6025 845 6026
spec 6019 599 6027
+ 599 845
+ 5480 6029
+ 606 5894
+ 6010 6031
= 6032 6017
+ 606 1
+ 1 606
= 6034 6035
spec 15 599 2050
spec 6036 845 6037
refl 6030
law 6039
subst 6033 6029 6014 6038 6040
+ 6011 1
+ 6010 6034
= 6042 6043
+ 6020 5
+ 6045 1
= 6046 6021
all 6047
spec 23 5480 2050
spec 6048 599 6049
spec 6044 845 6050
subst 6013 6030 6015 6041 6051
subst 6013 6015 6007 6028 6052
+ 6006 3919
+ 6011 5746
= 6055 6042
refl 6054
law 6057
subst 6056 3919 845 5934 6058
= 5745 1
+ 599 5480
spec 6036 5480 6037
= 5745 6034
spec 5808 127 5809
refl 5742
law 6065
subst 6063 5401 5480 6064 6066
subst 6060 6061 6006 6062 6067
subst 6001 5742 6006 6068 6003
subst 5748 6054 6009 6059 6069
subst 5748 6009 6007 6053 6070
subst 6008 5743 6007 6071 6003
+ 845 5480
+ 599 6073
+ 5894 6010
+ 606 6075
= 6076 1
+ 845 6061
+ 606 6010
+ 5894 6079
= 6080 5902
refl 6078
law 6082
subst 6081 6061 6006 6062 6083
+ 606 5902
+ 5894 6034
= 6085 6086
+ 777 8
+ 777 1
+ 5 6089
= 6088 6090
all 6091
spec 34 599 2050
spec 6092 845 6093
spec 6087 5480 6094
subst 6077 6078 6007 6084 6095
= 5729 6034
= 5728 1
* 606 5798
+ 17 142
* 777 6100
= 6101 1
+ 3919 5401
+ 5746 5744
= 6104 1
+ 845 5401
+ 5894 5744
= 6107 5902
refl 6106
law 6109
subst 6108 5401 5480 6064 6110
+ 1 5744
= 6104 6112
refl 6103
law 6114
subst 6113 3919 845 5934 6115
subst 6105 6106 6073 6111 6116
* 777 25
+ 5746 3942
= 6118 6119
spec 5827 5 5828
spec 6120 127 6121
subst 6102 6103 6073 6117 6122
= 5728 3942
spec 5420 5 5421
refl 5735
law 6126
subst 6124 150 5798 6125 6127
subst 6098 6099 6073 6123 6128
refl 5736
law 6130
subst 6097 5735 6073 6129 6131
subst 5741 6074 6007 6096 6132
subst 5741 6007 5743 6072 6133
subst 5741 5743 5738 6005 6134
mp 5739 5740 6135
intro 6136
mp 5733 5734 6137
intro 6138
mp 5727 2050 6139
intro 6140
gen 6141
mp 5371 2050 6142
intro 6143
dne 6144
mp 5716 2050 6145
intro 6146
gen 6147
mp 5374 2050 6148
intro 6149
dne 6150
mp 5708 2050 6151
intro 6152
gen 6153
mp 1664 2050 6154
intro 6155
dne 6156
mp 5701 2050 6157
intro 6158
gen 6159
mp 1667 2050 6160
intro 6161
dne 6162
intro 6163
intro 6164
gen 6165
gen 6166
gen 6167
gen 6168
mp 1690 5694 6169
intro 6170
+ 127 161
= 1693 6172
imp 6173 89
all 6174
imp 6175 89
= 1693 161
imp 6177 89
all 6178
imp 6179 89
+ 142 5
= 1660 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 2527
imp 2531 6186
= 2569 18
imp 6188 89
all 6189
imp 6190 89
imp 6191 2577
imp 2582 6192
all 6193
spec 1644 127 2050
spec 6194 17 6195
spec 6187 163 6196
= 163 163
spec 6178 5 2050
refl 163
law 6200
mp 6198 6199 6201
intro 6202
mp 6180 6197 6203
= 341 1646
spec 6174 1 2050
= 1691 1
= 1 6172
refl 1646
law 6209
subst 6208 1646 1647 2050 6210
+ 0 1691
= 1 6212
= 6212 1
+ 0 1069
spec 3 1069 2050
= 6212 2
refl 1647
law 6218
subst 6217 341 1069 3468 6219
subst 6214 6215 1069 6216 6220
subst 6213 1647 1069 6221 6219
subst 6207 1069 1647 6222 3468
subst 6207 1647 1646 6211 6223
mp 6205 6206 6224
intro 6225
mp 6176 6204 6226
mp 1718 2050 6227
intro 6228
gen 6229
mp 1650 2050 6230
intro 6231
dne 6232
mp 345 2050 6233
intro 6234
gen 6235
mp 1653 2050 6236
intro 6237
dne 6238
intro 6239
gen 6240
gen 6241
mp 1657 6171 6242
intro 6243
+ 5 17
= 341 6245
imp 6246 89
all 6247
imp 6248 89
= 1693 18
imp 6250 89
all 6251
imp 6252 89
imp 6253 2011
imp 2760 6254
= 1660 18
imp 6256 89
all 6257
imp 6258 89
imp 6259 2531
imp 2769 6260
all 6261
spec 1639 17 2050
spec 6262 1 6263
spec 6255 5 6264
mp 931 6265 2050
spec 4205 1 4206
subst 2011 8 13 6267 2050
mp 6249 6266 6268
intro 6269
intro 6270
gen 6271
gen 6272
gen 6273
mp 1645 6244 6274
intro 6275
+ 127 17
= 1693 6277
imp 6278 89
all 6279
= 1660 127
imp 6281 89
all 6282
imp 6283 89
+ 142 127
+ 6285 1
= 6286 142
imp 6287 89
all 6288
imp 6289 89
spec 102 142 2050
subst 2582 0 17 4945 6291
intro 6292
= 128 0
imp 6294 89
all 6295
imp 6296 89
spec 1546 17 2050
+ 127 142
+ 6299 1
+ 0 142
= 6300 6301
imp 6302 89
all 6303
imp 6304 89
+ 6181 1
+ 0 5
= 6306 6307
imp 6308 89
all 6309
imp 6310 89
= 143 0
imp 6312 89
all 6313
imp 6314 89
imp 6311 6315
+ 562 1
= 6317 18
imp 6318 89
all 6319
imp 6320 89
= 4598 17
imp 6322 89
all 6323
imp 6324 89
imp 6321 6325
all 6326
spec 181 17 2050
spec 6327 0 6328
spec 6316 127 6329
= 6286 6301
imp 6331 89
all 6332
imp 6333 89
= 6300 6285
imp 6335 89
all 6336
imp 6337 89
+ 142 282
+ 6339 1
+ 282 142
= 6340 6341
imp 6342 89
all 6343
imp 6344 89
+ 6341 1
= 6346 5
imp 6347 89
all 6348
imp 6349 89
= 6340 5
imp 6351 89
all 6352
imp 6353 89
imp 6350 6354
imp 6345 6355
+ 0 127
+ 282 599
+ 6358 1
= 6359 17
imp 6360 89
all 6361
imp 6362 89
= 6359 5
imp 6364 89
all 6365
imp 6366 89
imp 123 6367
imp 6363 6368
all 6369
+ 17 127
spec 140 6371 2050
spec 6370 6277 6372
spec 6356 6357 6373
= 6371 6277
= 6299 1
imp 6376 6354
spec 125 6371 2050
spec 6377 6277 6378
= 1 6285
spec 5420 17 5421
refl 6277
law 6382
subst 6380 6277 6371 6381 6383
mp 6375 6379 6384
mp 6338 6374 6385
= 143 6301
imp 6387 89
all 6388
imp 6389 89
= 6346 282
imp 6391 89
all 6392
imp 6393 89
= 4598 5
imp 6395 89
all 6396
imp 6397 89
imp 6398 6350
imp 6394 6399
+ 599 282
+ 6401 1
= 6402 17
imp 6403 89
all 6404
imp 6405 89
= 6402 5
imp 6407 89
all 6408
imp 6409 89
imp 123 6410
imp 6406 6411
all 6412
spec 140 6277 2050
spec 6413 127 6414
spec 6400 6357 6415
mp 6290 6416 2050
= 127 6357
= 142 1
imp 6419 6398
spec 125 127 2050
spec 6420 6357 6421
= 1 6301
spec 3 127 2050
refl 6357
law 6425
subst 6423 6357 127 6424 6426
mp 6418 6422 6427
mp 6390 6417 6428
mp 6334 6386 6429
mp 6305 6330 6430
mp 6297 6298 6431
mp 1572 6293 6432
intro 6433
= 4350 142
imp 6435 89
all 6436
imp 6437 89
= 6286 1658
imp 6439 89
all 6440
imp 6441 89
= 6346 3179
imp 6443 89
all 6444
imp 6445 89
+ 3179 1
= 6447 5
imp 6448 89
all 6449
imp 6450 89
imp 6451 6350
imp 6446 6452
spec 6413 1693 6414
spec 6453 127 6454
= 6277 1693
= 6285 1
imp 6457 6350
spec 125 6277 2050
spec 6458 1693 6459
= 1 1658
refl 1693
law 6462
subst 6461 1693 6277 2050 6463
mp 6456 6460 6464
mp 6442 6455 6465
= 4135 142
imp 6467 89
all 6468
imp 6469 89
= 4350 3172
imp 6471 89
all 6472
imp 6473 89
* 599 127
= 6447 6475
imp 6476 89
all 6477
imp 6478 89
+ 6475 1
= 6480 5
imp 6481 89
all 6482
imp 6483 89
imp 6484 6451
imp 6479 6485
+ 5401 1
= 6487 17
imp 6488 89
all 6489
imp 6490 89
= 6487 5
imp 6492 89
all 6493
imp 6494 89
imp 123 6495
imp 6491 6496
all 6497
spec 140 1693 2050
spec 6498 1691 6499
spec 6486 127 6500
= 4598 282
imp 6502 89
all 6503
imp 6504 89
= 4603 599
imp 6506 89
all 6507
imp 6508 89
= 6447 3181
imp 6510 89
all 6511
imp 6512 89
imp 123 6513
imp 6509 6514
= 6034 606
imp 6516 89
all 6517
imp 6518 89
+ 5573 1
= 6520 3919
imp 6521 89
all 6522
imp 6523 89
imp 123 6524
imp 6519 6525
all 6526
= 6089 127
imp 6528 89
all 6529
imp 6530 89
+ 5746 1
= 6532 163
imp 6533 89
all 6534
imp 6535 89
imp 123 6536
imp 6531 6537
all 6538
all 6539
spec 172 142 2050
spec 6540 142 6541
spec 6527 1 6542
spec 6515 5 6543
spec 107 142 2050
mp 6505 6544 6545
imp 375 367
spec 221 5 2050
spec 6547 1 6548
mp 215 6549 2050
mp 219 6546 6550
mp 6474 6501 6551
= 1691 127
= 3172 1
imp 6554 6484
spec 125 1691 2050
spec 6555 127 6556
mp 6553 6557 2050
mp 6470 6552 6558
mp 6438 6466 6559
mp 6290 6434 6560
mp 6284 2050 6561
intro 6562
= 2569 142
imp 6564 89
all 6565
imp 6566 89
spec 6565 1 2050
= 3900 6285
+ 1 3181
= 6570 4731
= 3181 142
imp 6571 6572
+ 1 5573
= 6574 13
= 5573 5
imp 6575 6576
all 6577
spec 46 1660 2050
spec 6578 127 6579
spec 6573 142 6580
= 5063 1
+ 3172 1660
+ 6475 3181
= 6584 1
* 282 25
* 599 150
= 6587 1
= 6587 2569
refl 6586
law 6590
subst 6589 25 5 2050 6591
subst 6588 1658 6285 2050 6592
= 1 6587
* 599 128
+ 6475 2569
= 6595 6596
* 606 8
+ 3919 2605
= 6598 6599
all 6600
spec 74 282 2050
spec 6601 17 6602
spec 6597 1 6603
subst 6594 6586 6583 6604 6591
subst 6585 6586 6285 6593 6605
= 5063 6570
= 1 6475
refl 3172
law 6609
subst 6608 3172 142 2050 6610
refl 3900
law 6612
subst 6607 142 3172 6611 6613
subst 6582 6583 6285 6606 6614
mp 6569 6581 6615
mp 6281 6568 6616
intro 6617
mp 6567 2050 6618
intro 6619
gen 6620
mp 122 2050 6621
intro 6622
dne 6623
mp 6284 2050 6624
intro 6625
mp 215 6563 6626
intro 6627
dne 6628
mp 6284 2050 6629
intro 6630
gen 6631
mp 6280 2050 6632
intro 6633
dne 6634
mp 2760 2050 6635
intro 6636
gen 6637
mp 344 2050 6638
intro 6639
dne 6640
intro 6641
intro 6642
gen 6643
gen 6644
gen 6645
mp 1640 6276 6646
intro 6647
mp 1615 2050 2050
intro 6649
intro 6650
mp 1617 2050 6651
intro 6652
dne 6653
mp 371 2050 2050
intro 6655
intro 6656
mp 1614 6654 6657
intro 6658
dne 6659
mp 371 2050 6660
mp 1617 2050 5114
intro 6662
dne 6663
mp 503 2050 6664
imp 584 503
imp 455 6666
all 6667
imp 6668 89
imp 2853 6669
imp 6670 89
imp 6671 89
imp 2371 6672
mp 6671 2050 2050
intro 6674
intro 6675
mp 6673 2050 6676
intro 6677
dne 6678
mp 6668 2050 2050
intro 6680
intro 6681
mp 6670 6679 6682
intro 6683
dne 6684
spec 6667 1 6685
mp 584 6686 2050
mp 503 6687 2050
intro 6688
intro 6689
gen 6690
mp 1621 6665 6691
intro 6692
mp 1624 6661 6693
intro 6694
intro 6695
gen 6696
gen 6697
gen 6698
mp 1631 6648 6699
intro 6700
imp 1586 89
all 6702
imp 6703 89
imp 4127 89
all 6705
imp 6706 89
spec 6705 1 2050
imp 1760 4127
imp 1801 4158
all 6710
imp 4253 4184
all 6712
all 6713
spec 1590 127 2050
spec 6714 17 6715
spec 6711 5 6716
spec 6709 1 6717
mp 1562 6718 2050
mp 1586 6708 6719
intro 6720
mp 6707 2050 6721
intro 6722
gen 6723
mp 1564 2050 6724
intro 6725
dne 6726
mp 6704 2050 6727
intro 6728
gen 6729
mp 1567 4845 6730
intro 6731
dne 6732
mp 1607 2050 6733
intro 6734
= 5 5
imp 206 6736
+ 59 17
= 6738 17
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 201 6743
imp 6744 89
imp 332 6745
imp 6746 89
imp 6737 6747
imp 6748 89
spec 1605 5 2050
intro 3287
mp 6737 2050 6751
mp 6746 6752 4912
intro 6753
mp 6749 6750 6754
intro 6755
mp 1607 2050 6756
intro 6757
mp 207 6735 6758
intro 6759
dne 6760
gen 6761
gen 6762
mp 1609 6701 6763
intro 6764
mp 1574 2050 4949
mp 510 2050 4940
spec 1577 5 2050
mp 1561 2050 4268
intro 6769
dne 6770
mp 1559 6768 6771
intro 6772
mp 1579 6767 6773
intro 6774
intro 6775
mp 1583 6766 6776
intro 6777
intro 6778
gen 6779
gen 6780
gen 6781
gen 6782
mp 1591 6765 6783
intro 6784
spec 425 1 2050
mp 332 6786 2050
imp 4034 89
all 6788
imp 6789 89
imp 4047 89
all 6791
imp 6792 89
subst 1488 5 208 2050 3287
= 7 183
imp 6795 89
all 6796
imp 6797 89
+ 4636 5
= 6799 142
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 6798 6804
imp 6805 89
imp 6806 89
all 6807
spec 403 1 2050
spec 402 17 6809
+ 4647 1
= 6811 282
imp 6812 89
imp 3662 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
= 7 650
imp 6822 89
all 6823
imp 6824 89
+ 655 1
= 6826 599
imp 6827 89
imp 6825 6828
imp 6829 89
imp 6830 89
all 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
spec 6834 1 2050
imp 673 6801
imp 6838 89
spec 6816 5 2050
mp 673 2050 2050
mp 6800 6841 2050
intro 6842
mp 6839 6840 6843
intro 6844
mp 6818 6837 6845
intro 6846
mp 6836 2050 6847
intro 6848
gen 6849
mp 6802 2050 6850
intro 6851
dne 6852
intro 6853
mp 6803 2050 2050
intro 6855
intro 6856
mp 6805 2050 6857
intro 6858
dne 6859
mp 6803 6854 6860
intro 6861
mp 6798 2050 2050
intro 6863
intro 6864
mp 6805 2050 6865
intro 6866
dne 6867
mp 6798 6862 6868
intro 6869
mp 6806 6870 2050
mp 6821 2050 6871
intro 6872
gen 6873
mp 6808 6810 6874
intro 6875
dne 6876
subst 6793 208 5 6794 6877
mp 6790 2050 6878
intro 6879
gen 6880
mp 211 6787 6881
intro 6882
dne 6883
intro 6884
gen 6885
gen 6886
mp 1571 6785 6887
intro 6888
mp 102 2050 3294
spec 92 1 2050
mp 92 2050 6891
intro 2050
intro 6893
gen 6894
mp 1550 6892 6895
intro 6896
mp 1553 6890 6897
intro 6898
gen 6899
mp 1557 6889 6900
intro 6901
spec 229 1 2050
spec 228 0 6903
mp 1545 6904 2050
mp 112 6905 4839
intro 6906
gen 6907
mp 1547 6902 6908
intro 6909
spec 1538 1 2050
mp 1537 6911 2050
mp 937 2341 6912
intro 6913
intro 6914
gen 6915
mp 1542 6910 6916
intro 6917
spec 1532 1 2050
spec 1531 51 6919
mp 1537 6920 2050
mp 97 6921 2990
intro 6922
gen 6923
mp 1539 6918 6924
intro 6925
imp 367 1803
imp 136 6927
spec 229 5 2050
spec 6928 1 6929
imp 207 136
imp 931 6931
spec 1319 5 2050
spec 6932 1 6933
mp 927 6934 2050
mp 207 6935 2050
mp 123 6930 6936
spec 1319 1 2050
spec 1318 5 6938
mp 371 6939 2050
mp 1312 6940 2050
mp 219 6937 6941
mp 119 2050 6942
intro 6943
subst 119 0 5 3288 2050
intro 6945
= 48 17
imp 6947 89
all 6948
imp 6949 89
spec 1309 5 2050
subst 503 1 0 2050 2050
mp 6950 6951 6952
mp 1311 6946 6953
subst 1284 1 5 6954 2338
mp 119 2050 6955
intro 6956
mp 207 6944 6957
intro 6958
dne 6959
mp 119 2050 6960
intro 6961
subst 1803 0 1 4908 2050
intro 6963
spec 1309 1 2050
subst 371 5 0 2050 2050
mp 1308 6965 6966
mp 206 6964 6967
mp 119 2050 6968
intro 6969
mp 1312 6962 6970
intro 6971
dne 6972
intro 6973
intro 6974
gen 6975
gen 6976
mp 1533 6926 6977
intro 6978
spec 1520 1 2050
mp 1283 6980 2050
imp 584 89
imp 455 6982
imp 1290 6983
spec 6984 1 2050
mp 1290 6985 2050
imp 931 927
imp 2853 6987
spec 935 1 2050
spec 934 5 6989
spec 6988 127 6990
mp 371 6991 2050
mp 2371 6992 2050
mp 584 6986 6993
spec 6988 17 6990
mp 371 6995 2050
mp 2853 6996 2050
mp 503 6994 6997
intro 6998
mp 1515 2050 6657
intro 7000
dne 7001
mp 371 6999 7002
intro 7003
mp 1290 2050 2050
intro 7005
intro 7006
mp 1515 2050 7007
intro 7008
dne 7009
mp 1290 7004 7010
intro 7011
mp 1516 7012 2050
mp 89 2050 7013
intro 7014
gen 7015
mp 1518 6981 7016
intro 7017
dne 7018
intro 7019
dne 7020
intro 7021
intro 7022
gen 7023
intro 7024
gen 7025
gen 7026
mp 1529 6979 7027
intro 7028
imp 466 1520
all 7030
all 7031
= 7 6
imp 7033 89
all 7034
imp 7035 89
imp 6798 1520
spec 7031 208 2050
spec 7037 1 7038
spec 107 208 2050
mp 7036 7039 7040
gen 7041
intro 7042
all 7037
imp 7031 7044
all 7045
= 7 0
imp 7047 89
all 7048
imp 7049 89
imp 7050 1520
all 7051
ind 7031
spec 196 1 2050
imp 112 201
imp 266 7055
spec 3681 0 3682
spec 7056 1 7057
mp 7050 7058 2050
mp 112 7059 4839
mp 195 7054 7060
intro 7061
dne 7062
intro 7063
gen 7064
mp 7052 7053 7065
spec 1331 1 2050
imp 2326 1282
imp 332 7068
spec 225 51 2050
spec 7069 1 7070
mp 332 7071 4844
refl 51
law 7073
subst 937 51 1 2050 7074
mp 937 2050 7075
intro 7076
mp 2326 7072 7077
mp 1282 7067 7078
mp 1291 7079 2050
imp 1290 1484
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 510 1520
spec 7086 1 2050
mp 466 7087 2050
mp 1282 2329 2050
mp 2325 7089 2339
intro 7090
mp 1283 7088 7091
imp 1290 6982
imp 7093 89
imp 7094 89
all 7095
imp 7096 89
spec 7095 1 2050
mp 503 7005 6997
intro 7099
mp 7082 7098 7100
intro 7101
intro 7102
mp 371 7103 7002
intro 7104
mp 1290 7105 7010
intro 7106
mp 1516 7107 2050
mp 7097 2050 7108
intro 7109
gen 7110
mp 1518 7092 7111
intro 7112
dne 7113
intro 7114
mp 466 2050 2050
intro 7116
intro 7117
mp 1322 2050 7118
intro 7119
dne 7120
mp 466 7115 7121
intro 7122
mp 1322 2050 2332
intro 7124
dne 7125
mp 1282 7123 7126
intro 7127
mp 1323 2050 2050
intro 7129
intro 7130
mp 1325 2050 7131
intro 7132
dne 7133
mp 1323 7128 7134
intro 7135
mp 1325 2050 6657
intro 7137
dne 7138
mp 371 7136 7139
intro 7140
mp 1326 7141 2050
mp 7085 2050 7142
intro 7143
gen 7144
mp 1328 7080 7145
intro 7146
dne 7147
mp 1519 2050 7148
intro 7149
imp 92 89
imp 1290 7151
imp 7152 89
spec 1517 1 2050
mp 92 7005 6891
intro 7155
mp 7153 7154 7156
intro 7157
mp 1519 2050 7158
intro 7159
mp 1291 7150 7160
intro 7161
dne 7162
mp 1519 2050 7163
intro 7164
* 246 1
= 7166 5
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 1514 7171
imp 7172 89
spec 1517 246 2050
mp 1514 2050 2050
spec 102 246 2050
subst 7170 0 1 4908 7176
mp 7170 7175 7177
intro 7178
mp 7173 7174 7179
intro 7180
mp 1519 2050 7181
intro 7182
mp 207 7165 7183
intro 7184
dne 7185
intro 7186
intro 7187
imp 1755 1520
spec 7189 1 2050
imp 136 201
imp 827 7191
spec 3681 5 3682
spec 7192 17 7193
mp 466 7194 2050
= 752 6
imp 7196 89
all 7197
imp 7198 89
imp 7199 136
spec 355 5 2050
spec 7200 17 7201
mp 673 7202 2050
mp 462 7195 7203
mp 510 7190 7204
intro 7205
gen 7206
mp 7031 7188 7207
intro 7208
gen 7209
intro 7210
gen 7211
mp 7046 7066 7212
mp 7032 7043 7213
mp 1521 7029 7214
intro 7215
= 8 51
imp 7217 89
all 7218
imp 7219 89
imp 1507 89
imp 7220 7221
imp 1282 7222
all 7223
s 246
+ 7225 1
* 246 246
= 7226 7227
imp 7228 89
all 7229
imp 7230 89
= 7226 1353
imp 7232 89
all 7233
imp 7234 89
imp 219 7221
imp 1282 7236
all 7237
imp 7238 1514
imp 7235 7239
imp 1503 7240
spec 1498 246 2050
spec 7241 51 7242
+ 246 0
= 7244 246
spec 1501 0 2050
= 7244 1
+ 51 51
= 1 7248
= 7248 1
+ 51 0
s 7251
= 7252 208
add0 51
law 7254
refl 7252
law 7256
subst 7253 7251 51 7255 7257
addS 51 0
law 7259
subst 7250 7252 246 7258 7260
refl 7248
law 7262
subst 7249 7248 246 7261 7263
refl 246
law 7265
subst 1508 246 7248 7264 7266
+ 7248 0
add0 7248
law 7269
+ 1 0
= 7244 7271
refl 7244
law 7273
subst 7272 246 7248 7264 7274
subst 7247 7268 7248 7270 7275
subst 7247 7248 246 7267 7276
mp 7245 7246 7277
intro 7278
mp 1503 7243 7279
+ 7225 51
= 7281 7227
spec 7229 51 2050
= 7281 1
+ 51 7248
+ 51 7285
= 1 7227
= 7227 1
* 7248 7248
= 7289 1
+ 7248 7248
+ 7248 1
+ 51 319
= 7292 7293
+ 51 5
+ 7295 1
+ 51 8
= 7296 7297
all 7298
spec 23 51 2050
spec 7299 51 7300
spec 7294 7248 7301
* 51 7248
+ 7303 7303
= 7304 1
+ 7248 7303
= 7306 7292
= 7303 1
+ 1339 1339
= 7309 1
+ 51 1339
= 7311 319
spec 56 51 2050
refl 7311
law 7314
subst 7312 1339 51 7313 7315
+ 1 1339
= 7309 7317
refl 7309
law 7319
subst 7318 1339 51 7313 7320
subst 7310 7311 7248 7316 7321
* 51 319
+ 1339 55
= 7323 7324
* 51 8
+ 248 55
= 7326 7327
all 7328
spec 74 51 2050
spec 7329 51 7330
spec 7325 51 7331
subst 7308 7309 7248 7322 7332
refl 7306
law 7334
subst 7307 7303 7248 7333 7335
+ 1 7303
= 7304 7337
refl 7304
law 7339
subst 7338 7303 7248 7333 7340
subst 7305 7306 7291 7336 7341
* 7248 1
+ 55 55
= 7343 7344
* 7295 1
+ 55 59
= 7346 7347
all 7348
spec 80 51 2050
spec 7349 51 7350
spec 7345 7248 7351
subst 7290 7304 7291 7342 7352
subst 7290 7291 7286 7302 7353
* 7248 246
= 7355 7343
refl 7355
law 7357
subst 7356 246 7248 7264 7358
* 1 246
= 7227 7360
refl 7227
law 7362
subst 7361 246 7248 7264 7363
subst 7288 7355 7289 7359 7364
subst 7288 7289 7286 7354 7365
subst 7287 7227 7286 7366 7363
+ 7285 51
= 7368 1
+ 7248 51
+ 51 7370
= 7371 319
spec 7294 51 7301
refl 7371
law 7374
subst 7372 7370 7285 7373 7375
+ 7285 1
+ 51 7292
= 7377 7378
spec 7299 7248 7300
spec 7379 51 7380
subst 7369 7371 7286 7376 7381
+ 1 51
= 7281 7383
= 7225 1
s 7248
= 1 7370
= 7370 1
s 7268
= 7389 208
refl 7389
law 7391
subst 7390 7268 7248 7270 7392
addS 7248 0
law 7394
subst 7388 7389 7386 7393 7395
refl 7370
law 7397
subst 7387 7370 7386 7396 7398
= 7225 208
refl 7225
law 7401
subst 7400 246 7248 7264 7402
subst 7385 7386 7370 7399 7403
subst 7385 7370 7285 7373 7404
refl 7281
law 7406
subst 7384 7225 7285 7405 7407
subst 7284 7368 7286 7382 7408
subst 7284 7286 7227 7367 7409
mp 7282 7283 7410
intro 7411
mp 7231 7280 7412
= 247 51
imp 7414 89
all 7415
imp 7416 89
spec 196 51 2050
imp 123 1282
imp 1412 7419
all 7420
spec 140 246 2050
spec 7421 1 7422
spec 7420 51 7423
mp 1282 7424 2050
mp 7220 7425 2050
mp 7417 7418 7426
intro 7427
intro 7428
intro 7429
gen 7430
mp 7224 7413 7431
mp 1514 7216 7432
intro 7433
= 1359 142
imp 7435 89
all 7436
imp 7437 89
= 649 1353
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7438 7443
imp 7444 89
imp 7445 123
all 7446
imp 7447 1484
imp 1282 7448
all 7449
imp 7450 89
imp 1412 7451
imp 7452 89
imp 1494 7453
imp 7453 1494
imp 7455 89
imp 7454 7456
spec 1482 5 2050
mp 7455 2050 2050
intro 7459
intro 7460
mp 7457 7458 7461
intro 7462
dne 7463
mp 1412 2050 2050
imp 367 6982
imp 1282 7466
spec 7467 1 2050
mp 1282 7468 2050
imp 3678 89
imp 7470 367
spec 1349 5 2050
spec 7471 1 7472
imp 7445 89
all 7474
spec 1400 17 2050
= 649 142
imp 7477 89
all 7478
imp 7479 89
spec 196 127 2050
* 386 386
+ 7482 1
= 7483 142
imp 7484 89
all 7485
imp 7486 89
= 649 7482
imp 7488 89
all 7489
imp 7490 89
* 648 648
= 2105 7492
imp 7493 89
all 7494
imp 7495 89
+ 7492 1
= 7497 5
imp 7498 89
all 7499
imp 7500 89
imp 7501 4801
imp 7496 7502
= 4696 17
imp 7504 89
all 7505
imp 7506 89
= 4696 5
imp 7508 89
all 7509
imp 7510 89
imp 123 7511
imp 7507 7512
all 7513
* 183 183
spec 140 386 2050
spec 7514 7515 7516
spec 7503 127 7517
mp 7491 7518 2050
= 7483 427
imp 7520 89
all 7521
imp 7522 89
= 7497 1448
imp 7524 89
all 7525
imp 7526 89
= 1449 5
imp 7528 89
all 7529
imp 7530 89
imp 7531 7501
imp 7527 7532
* 650 650
+ 7534 1
= 7535 17
imp 7536 89
all 7537
imp 7538 89
= 7535 5
imp 7540 89
all 7541
imp 7542 89
imp 123 7543
imp 7539 7544
all 7545
* 1 1
spec 140 7515 2050
spec 7546 7547 7548
spec 7533 127 7549
= 649 17
imp 7551 89
all 7552
imp 7553 89
= 7497 69
imp 7555 89
all 7556
imp 7557 89
imp 4553 7558
imp 7554 7559
= 2105 127
imp 7561 89
all 7562
imp 7563 89
* 650 17
+ 7565 1
= 7566 163
imp 7567 89
all 7568
imp 7569 89
imp 123 7570
imp 7564 7571
all 7572
= 4696 127
imp 7574 89
all 7575
imp 7576 89
* 876 17
+ 7578 1
= 7579 163
imp 7580 89
all 7581
imp 7582 89
imp 123 7583
imp 7577 7584
all 7585
all 7586
spec 172 183 2050
spec 7587 1 7588
spec 7573 183 7589
spec 7560 1 7590
imp 136 4553
imp 1421 7592
= 2105 17
imp 7594 89
all 7595
imp 7596 89
imp 123 4801
imp 7597 7598
all 7599
spec 140 183 2050
spec 7600 5 7601
spec 7593 1 7602
mp 3674 7603 2050
= 1359 282
imp 7605 89
all 7606
imp 7607 89
= 2105 1353
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
imp 7608 7613
imp 7614 89
imp 7615 136
spec 7616 1 2050
mp 7445 7617 2050
mp 123 7604 7618
mp 3678 7591 7619
mp 3678 7620 7619
mp 7523 7550 7621
mp 7438 2050 2050
intro 7623
intro 7624
mp 7444 2050 7625
intro 7626
dne 7627
mp 7438 7622 7628
mp 7487 7519 7629
mp 7480 7481 7630
mp 89 2050 7631
intro 7632
gen 7633
mp 7475 7476 7634
intro 7635
dne 7636
intro 7637
mp 1347 7473 7638
mp 219 7469 7639
mp 503 7640 2050
intro 7641
intro 7642
intro 7643
gen 7644
mp 7450 7465 7645
intro 7646
mp 7453 7464 7647
intro 7648
intro 7649
intro 7650
gen 7651
gen 7652
mp 1499 7434 7653
intro 7654
mp 1282 2050 2335
imp 1464 89
all 7657
spec 1400 5 2050
imp 3678 1291
imp 1990 7660
imp 931 7661
spec 1416 5 2050
spec 7662 17 7663
mp 2853 7664 2050
mp 1412 7665 2050
imp 201 3678
imp 4620 7667
imp 123 4553
imp 7554 7669
all 7670
spec 140 6 2050
spec 7671 208 7672
spec 7668 17 7673
imp 136 7199
spec 190 5 2050
spec 7675 1 7676
imp 7445 136
spec 7678 1 2050
mp 1464 7679 2050
mp 123 7677 7680
mp 188 7674 7681
imp 7445 1755
spec 1446 17 2050
mp 1990 2050 2050
intro 7685
intro 7686
mp 1995 2050 7687
intro 7688
dne 7689
mp 1990 7684 7690
spec 7683 1 7691
mp 1464 7692 2050
mp 510 7682 7693
mp 827 7666 7694
mp 1996 7695 2050
mp 89 2050 7696
intro 7697
gen 7698
mp 7658 7659 7699
intro 7700
dne 7701
intro 7702
intro 7703
intro 7704
gen 7705
mp 1474 7656 7706
intro 7707
intro 7708
mp 1478 2050 7709
mp 1282 7067 2050
mp 1291 7711 2050
imp 7615 123
all 7713
imp 7714 6982
imp 1282 7715
spec 7716 1 2050
spec 1315 1 2050
spec 1314 17 7718
= 64 17
spec 501 5 2050
= 2838 1
subst 7722 59 17 2050 2756
mp 7720 7721 7723
intro 7724
mp 503 7719 7725
= 319 246
imp 7727 89
all 7728
imp 7729 89
imp 1282 332
imp 7730 7731
spec 4558 246 4559
spec 7732 17 7733
spec 117 51 2050
mp 7730 7734 7735
mp 1990 7736 2050
mp 580 4926 7737
mp 3691 7738 4945
intro 7739
mp 1891 7726 7740
mp 206 7741 4841
intro 7742
mp 3698 4840 7743
mp 332 7071 7744
imp 3678 1804
spec 204 5 2050
spec 7746 17 7747
mp 827 7748 2050
spec 53 5 2050
subst 3601 51 1 2339 7750
subst 2749 59 5 7751 2755
subst 1803 59 17 2050 7752
mp 1841 7749 7753
intro 7754
mp 937 7755 7075
intro 7756
mp 2326 7745 7757
mp 1282 7717 7758
= 1449 142
imp 7760 89
all 7761
imp 7762 89
* 127 127
+ 7764 1
= 7765 282
imp 7766 89
all 7767
imp 7768 89
imp 7769 7616
= 1449 599
imp 7771 89
all 7772
imp 7773 89
= 1359 599
imp 7775 89
all 7776
imp 7777 89
= 4696 1353
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
imp 7778 7783
imp 7784 89
imp 7785 123
imp 7774 7786
all 7787
spec 1468 127 2050
spec 7788 5 7789
spec 7770 1 7790
all 1758
imp 7792 89
= 1449 436
imp 7794 89
all 7795
imp 7796 89
= 7765 1787
imp 7798 89
all 7799
imp 7800 89
= 4232 5
imp 7802 89
all 7803
imp 7804 89
= 7765 5
imp 7806 89
all 7807
imp 7808 89
imp 7805 7809
imp 7801 7810
* 142 142
+ 7812 1
= 7813 17
imp 7814 89
all 7815
imp 7816 89
= 7813 5
imp 7818 89
all 7819
imp 7820 89
imp 123 7821
imp 7817 7822
all 7823
spec 140 427 2050
spec 7824 69 7825
spec 7811 127 7826
= 128 142
imp 7828 89
all 7829
imp 7830 89
= 7765 1691
imp 7832 89
all 7833
imp 7834 89
imp 136 7835
imp 7831 7836
= 143 282
imp 7838 89
all 7839
imp 7840 89
= 162 1658
imp 7842 89
all 7843
imp 7844 89
imp 123 7845
imp 7841 7846
all 7847
= 4135 163
imp 7849 89
all 7850
imp 7851 89
imp 123 7852
imp 4602 7853
all 7854
all 7855
spec 172 5 2050
spec 7856 17 7857
spec 7848 5 7858
spec 7837 5 7859
imp 132 89
imp 722 89
imp 7862 451
spec 221 17 2050
spec 7863 5 7864
mp 7861 7865 2050
mp 462 7860 7866
mp 3543 7867 3569
mp 7797 7827 7868
= 69 127
imp 4284 7805
spec 125 69 2050
spec 7871 127 7872
mp 7870 7873 2050
mp 7793 7869 7874
mp 7763 7791 7875
mp 7445 7876 2050
intro 7877
gen 7878
mp 7447 7759 7879
mp 503 7880 7725
mp 89 2050 7881
intro 7882
all 7678
spec 7716 5 2050
mp 1412 7885 2050
= 7765 142
imp 7887 89
all 7888
imp 7889 89
= 7813 282
imp 7891 89
all 7892
imp 7893 89
imp 7615 722
imp 7894 7895
spec 7788 17 7789
spec 7896 1 7897
= 7765 436
imp 7899 89
all 7900
imp 7901 89
= 7813 1787
imp 7903 89
all 7904
imp 7905 89
imp 7805 7821
imp 7906 7907
* 282 282
+ 7909 1
= 7910 17
imp 7911 89
all 7912
imp 7913 89
= 7910 5
imp 7915 89
all 7916
imp 7917 89
imp 123 7918
imp 7914 7919
all 7920
spec 140 1448 2050
spec 7921 69 7922
spec 7908 127 7923
= 143 142
imp 7925 89
all 7926
imp 7927 89
= 7813 1691
imp 7929 89
all 7930
imp 7931 89
imp 722 7932
imp 7928 7933
= 4135 1658
imp 7935 89
all 7936
imp 7937 89
imp 123 7938
imp 6505 7939
all 7940
= 4603 127
imp 7942 89
all 7943
imp 7944 89
= 6447 163
imp 7946 89
all 7947
imp 7948 89
imp 123 7949
imp 7945 7950
all 7951
all 7952
spec 172 17 2050
spec 7953 17 7954
spec 7941 17 7955
spec 7934 5 7956
spec 107 17 2050
mp 3547 7957 7958
mp 132 7959 2050
mp 7902 7924 7960
mp 7793 7961 7874
mp 7890 7898 7962
mp 7445 7963 2050
intro 7964
gen 7965
mp 7884 7886 7966
mp 2853 7967 2050
mp 89 2050 7968
intro 7969
mp 215 7883 7970
intro 7971
dne 7972
mp 89 2050 7973
intro 7974
gen 7975
mp 370 2050 7976
intro 7977
dne 7978
intro 7979
mp 466 7980 7121
intro 7981
mp 1282 7982 7126
intro 7983
mp 1323 7984 7134
intro 7985
mp 371 7986 7139
intro 7987
mp 1326 7988 2050
mp 89 2050 7989
intro 7990
gen 7991
mp 1328 7712 7992
intro 7993
dne 7994
intro 7995
dne 7996
intro 7997
mp 1474 2050 2050
intro 7999
intro 8000
mp 1476 2050 8001
intro 8002
dne 8003
mp 1474 7998 8004
intro 8005
mp 1476 2050 2332
intro 8007
dne 8008
mp 1282 8006 8009
intro 8010
mp 1477 8011 2050
intro 8012
mp 1479 7710 8013
intro 8014
gen 8015
mp 1483 7655 8016
intro 8017
spec 1349 1 2050
spec 1348 5 8019
= 752 127
imp 8021 89
all 8022
imp 8023 89
spec 196 17 2050
+ 1353 1
= 8026 127
imp 8027 89
all 8028
imp 8029 89
= 649 7515
imp 8031 89
all 8032
imp 8033 89
+ 7515 1
= 8035 5
imp 8036 89
all 8037
imp 8038 89
imp 8039 4553
imp 8034 8040
* 208 208
spec 7600 8042 7601
spec 8041 17 8043
mp 1461 2050 2050
intro 8045
intro 8046
mp 1463 2050 8047
intro 8048
dne 8049
mp 1461 8044 8050
= 8026 1448
imp 8052 89
all 8053
imp 8054 89
= 8035 7764
imp 8056 89
all 8057
imp 8058 89
imp 7809 8039
imp 8059 8060
= 7483 17
imp 8062 89
all 8063
imp 8064 89
= 7483 5
imp 8066 89
all 8067
imp 8068 89
imp 123 8069
imp 8065 8070
all 8071
spec 140 8042 2050
spec 8072 427 8073
spec 8061 17 8074
= 8035 163
imp 8076 89
all 8077
imp 8078 89
imp 201 8079
imp 827 8080
= 752 142
imp 8082 89
all 8083
imp 8084 89
* 386 17
+ 8086 1
= 8087 1691
imp 8088 89
all 8089
imp 8090 89
imp 123 8091
imp 8085 8092
all 8093
* 648 17
+ 8095 1
= 8096 163
imp 8097 89
all 8098
imp 8099 89
imp 123 8100
imp 1421 8101
all 8102
all 8103
spec 172 208 2050
spec 8104 5 8105
spec 8094 208 8106
spec 8081 5 8107
mp 466 8108 2050
mp 466 8109 2050
mp 8055 8075 8110
mp 1453 8111 2050
mp 8030 8051 8112
mp 8024 8025 8113
intro 8114
mp 1321 8020 8115
intro 8116
intro 8117
gen 8118
gen 8119
gen 8120
mp 1469 8018 8121
intro 8122
imp 1464 510
imp 1990 8124
spec 1443 5 2050
spec 8125 1 8126
mp 1412 8127 2050
mp 1378 8128 2050
intro 8129
gen 8130
intro 8131
gen 8132
mp 1447 8123 8133
intro 8134
imp 375 510
spec 646 5 2050
spec 8136 1 8137
= 184 17
imp 8139 89
all 8140
imp 8141 89
spec 196 5 2050
= 1449 17
imp 8144 89
all 8145
imp 8146 89
= 184 1448
imp 8148 89
all 8149
imp 8150 89
= 752 7764
imp 8152 89
all 8153
imp 8154 89
imp 7809 3678
imp 8155 8156
spec 7671 427 7672
spec 8157 5 8158
spec 1439 5 2050
mp 1412 8160 2050
mp 8151 8159 8161
= 1449 427
imp 8163 89
all 8164
imp 8165 89
= 7765 1448
imp 8167 89
all 8168
imp 8169 89
imp 7531 7809
imp 8170 8171
spec 7824 7547 7825
spec 8172 5 8173
= 7765 69
imp 8175 89
all 8176
imp 8177 89
imp 136 8178
imp 132 8179
spec 7856 1 7857
spec 170 5 8181
spec 8180 1 8182
mp 123 8183 2050
mp 123 8184 2050
mp 8166 8174 8185
mp 1371 2050 2050
intro 8187
intro 8188
mp 1377 2050 8189
intro 8190
dne 8191
mp 1371 8186 8192
mp 8147 8162 8193
mp 8142 8143 8194
intro 8195
mp 215 8138 8196
intro 8197
intro 8198
gen 8199
gen 8200
mp 1444 8135 8201
intro 8202
+ 249 1
= 8204 427
imp 8205 89
all 8206
imp 8207 89
= 7 249
imp 8209 89
all 8210
imp 8211 89
* 51 17
s 8213
= 184 8214
imp 8215 89
all 8216
imp 8217 89
+ 8214 1
= 8219 5
imp 8220 89
all 8221
imp 8222 89
imp 8223 201
imp 8218 8224
s 55
spec 3681 8226 3682
spec 8225 7547 8227
= 208 8226
= 6 1
imp 8230 201
spec 125 208 2050
spec 8231 8226 8232
= 1 249
= 249 1
spec 15 1 2050
spec 14 51 8236
+ 5 51
= 1 8238
= 8238 1
s 7271
s 5336
= 8242 208
add0 1
law 8244
refl 8241
law 8246
subst 8243 7271 1 8245 8247
addS 1 0
law 8249
subst 8240 8241 208 8248 8250
refl 7383
law 8252
subst 8239 7383 208 8251 8253
= 249 208
spec 56 1 2050
refl 8226
law 8257
subst 8255 55 1 8256 8258
subst 8235 208 7383 8254 8259
subst 8235 7383 319 8237 8260
subst 8234 8226 319 8261 8258
subst 8230 7383 319 8237 8254
subst 8230 319 8226 8262 8263
mp 8229 8233 8264
mp 8212 8228 8265
= 8219 1448
imp 8267 89
all 8268
imp 8269 89
imp 7531 8223
imp 8270 8271
* 51 127
s 8273
+ 8274 1
= 8275 17
imp 8276 89
all 8277
imp 8278 89
= 8275 5
imp 8280 89
all 8281
imp 8282 89
imp 123 8283
imp 8279 8284
all 8285
spec 140 8226 2050
spec 8286 7547 8287
spec 8272 7547 8288
= 8219 69
imp 8290 89
all 8291
imp 8292 89
imp 123 8293
imp 328 8294
imp 1412 8295
= 8219 163
imp 8297 89
all 8298
imp 8299 89
imp 123 8300
imp 328 8301
imp 1990 8302
all 8303
all 8304
spec 1433 51 2050
spec 8305 1 8306
spec 8304 1 8307
spec 8296 1 8308
mp 1282 8309 2050
spec 7732 1 7733
mp 7730 8311 7735
mp 1282 8312 2050
mp 332 8310 8313
spec 107 1 2050
mp 107 8314 8315
mp 8208 8289 8316
= 7547 7547
= 427 1
imp 8319 7531
spec 125 7547 2050
spec 8320 7547 8321
refl 7547
law 8323
mp 8318 8322 8324
mp 1363 8317 8325
mp 8208 8266 8326
intro 8327
gen 8328
mp 1440 8203 8329
intro 8330
= 1423 8095
imp 8332 89
all 8333
imp 8334 89
* 650 127
= 1151 8336
imp 8337 89
all 8338
imp 8339 89
+ 8336 1
= 8341 5
imp 8342 89
all 8343
imp 8344 89
= 1151 5
imp 8346 89
all 8347
imp 8348 89
imp 8345 8349
imp 8340 8350
* 599 142
s 8352
+ 8353 1
= 8354 17
imp 8355 89
all 8356
imp 8357 89
= 8354 5
imp 8359 89
all 8360
imp 8361 89
imp 123 8362
imp 8358 8363
all 8364
s 163
spec 140 8366 2050
spec 8365 4647 8367
spec 8351 70 8368
+ 161 51
+ 8370 1
= 8371 8095
imp 8372 89
all 8373
imp 8374 89
= 1423 8370
imp 8376 89
all 8377
imp 8378 89
+ 1149 51
= 1151 8380
imp 8381 89
all 8382
imp 8383 89
+ 8380 1
= 8385 5
imp 8386 89
all 8387
imp 8388 89
imp 8389 8349
imp 8384 8390
+ 163 51
spec 8365 8392 8367
spec 8391 4647 8393
= 8366 8392
= 1422 1
imp 8396 8349
spec 125 8366 2050
spec 8397 8392 8398
+ 51 3063
= 1 8370
= 8370 1
+ 3063 51
+ 1923 1
+ 1 1923
= 8404 8405
spec 15 3063 2050
spec 8406 51 8407
= 8370 7383
refl 8392
law 8410
subst 8409 163 3063 3368 8411
subst 8402 8403 8400 8408 8412
subst 8401 8392 8400 8413 8411
s 3063
+ 1923 51
= 1 8416
= 8416 1
+ 3063 0
s 8419
+ 1923 0
s 8421
= 8422 208
add0 3063
law 8424
refl 8420
law 8426
subst 8423 8419 3063 8425 8427
addS 3063 0
law 8429
subst 8418 8420 8415 8428 8430
refl 8403
law 8432
subst 8417 8403 8415 8431 8433
= 1422 208
refl 8366
law 8436
subst 8435 163 3063 3368 8437
subst 8396 8415 8403 8434 8438
subst 8396 8403 8400 8408 8439
subst 8396 8400 8392 8414 8440
mp 8395 8399 8441
mp 8379 8394 8442
+ 161 17
+ 8444 1
= 8445 8095
imp 8446 89
all 8447
imp 8448 89
= 8371 8444
imp 8450 89
all 8451
imp 8452 89
+ 1149 127
= 8385 8454
imp 8455 89
all 8456
imp 8457 89
+ 8454 1
= 8459 5
imp 8460 89
all 8461
imp 8462 89
imp 8463 8389
imp 8458 8464
+ 8352 51
+ 8466 1
= 8467 17
imp 8468 89
all 8469
imp 8470 89
= 8467 5
imp 8472 89
all 8473
imp 8474 89
imp 123 8475
imp 8471 8476
all 8477
+ 163 5
spec 140 8392 2050
spec 8478 8479 8480
spec 8465 4647 8481
= 162 161
imp 8483 89
all 8484
imp 8485 89
+ 1149 1
= 8487 1149
imp 8488 89
all 8489
imp 8490 89
+ 1149 5
= 8385 8492
imp 8493 89
all 8494
imp 8495 89
imp 332 8496
imp 8491 8497
+ 8352 1
= 8499 8352
imp 8500 89
all 8501
imp 8502 89
+ 8352 17
+ 8504 1
+ 8352 5
= 8505 8506
imp 8507 89
all 8508
imp 8509 89
imp 123 8510
imp 8503 8511
all 8512
* 606 282
+ 8514 1
= 8515 127
imp 8516 89
all 8517
imp 8518 89
+ 8514 17
+ 8520 1
= 8521 150
imp 8522 89
all 8523
imp 8524 89
imp 123 8525
imp 8519 8526
all 8527
all 8528
spec 159 163 2050
spec 8529 163 8530
spec 8513 51 8531
spec 8498 5 8532
spec 107 163 2050
mp 8486 8533 8534
mp 328 8535 2050
mp 8453 8482 8536
= 8479 4647
= 8444 1
imp 8539 8463
spec 125 8479 2050
spec 8540 4647 8541
+ 5 3063
= 1 8095
= 8095 1
+ 51 127
* 8546 5
+ 51 142
* 8548 17
= 8549 1
+ 248 163
+ 8213 161
= 8552 1
+ 5 163
+ 17 161
= 8555 25
refl 8554
law 8557
subst 8556 163 3063 3368 8558
+ 1 161
= 8552 8560
spec 56 5 2050
refl 8551
law 8563
subst 8561 248 5 8562 8564
subst 8553 8554 8543 8559 8565
* 8548 1
+ 55 1693
= 8567 8568
spec 7349 127 7350
spec 8569 5 8570
subst 8550 8551 8543 8566 8571
= 8095 2750
= 648 1
+ 127 51
spec 5420 51 5421
+ 142 51
= 1 8577
= 8577 1
s 4078
+ 142 0
s 8581
= 8582 208
refl 8580
law 8584
subst 8583 4078 127 4080 8585
addS 127 0
law 8587
subst 8579 8580 386 8586 8588
refl 8575
law 8590
subst 8578 8575 386 8589 8591
subst 8574 8575 8546 8576 8592
refl 4647
law 8594
subst 8573 386 8546 8593 8595
subst 8545 8547 8543 8572 8596
subst 8544 4647 8543 8597 8595
+ 3063 5
spec 8406 5 8407
= 8444 42
refl 8479
law 8602
subst 8601 163 3063 3368 8603
subst 8539 8599 8543 8600 8604
subst 8539 8543 4647 8598 8605
mp 8538 8542 8606
mp 8449 8537 8607
mp 8375 8443 8608
mp 8335 8369 8609
= 2105 142
imp 8611 89
all 8612
imp 8613 89
= 8341 1691
imp 8615 89
all 8616
imp 8617 89
imp 136 8618
imp 8614 8619
= 4696 282
imp 8621 89
all 8622
imp 8623 89
= 7579 1658
imp 8625 89
all 8626
imp 8627 89
imp 123 8628
imp 8624 8629
all 8630
= 4709 127
imp 8632 89
all 8633
imp 8634 89
* 2137 17
+ 8636 1
= 8637 163
imp 8638 89
all 8639
imp 8640 89
imp 123 8641
imp 8635 8642
all 8643
all 8644
spec 172 386 2050
spec 8645 17 8646
spec 8631 5 8647
spec 8620 1 8648
mp 1421 8649 2050
mp 123 8650 2050
mp 8100 8610 8651
intro 8652
intro 8653
intro 8654
gen 8655
gen 8656
gen 8657
gen 8658
mp 1434 8331 8659
intro 8660
= 17 51
imp 8662 89
imp 1804 1291
imp 8663 8664
imp 931 8665
spec 1407 5 2050
spec 8666 1 8667
mp 927 8668 2050
= 51 5
spec 2327 5 2328
mp 1412 8671 2050
subst 1488 5 51 2050 3287
mp 8670 8672 8673
intro 8674
mp 1403 8669 8675
spec 7746 1 7747
mp 201 8677 2050
mp 202 8676 8678
intro 8679
intro 8680
intro 8681
gen 8682
gen 8683
mp 1417 8661 8684
intro 8685
mp 1287 2050 2050
intro 8687
intro 8688
mp 1289 2050 8689
intro 8690
dne 8691
spec 1286 5 8692
mp 927 8693 2050
mp 1403 8694 2050
mp 119 2050 8695
intro 8696
intro 8697
intro 8698
intro 8699
gen 8700
gen 8701
mp 1408 8686 8702
intro 8703
= 1359 183
imp 8705 89
all 8706
imp 8707 89
+ 286 1
= 8709 1353
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8708 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 1400 8719
all 8720
= 1359 0
imp 8722 89
all 8723
imp 8724 89
= 319 1353
imp 8726 89
all 8727
imp 8728 89
imp 8729 89
imp 8725 8730
imp 8731 89
imp 8732 89
all 8733
imp 8734 89
ind 1400
spec 8733 0 2050
mp 1346 8737 2050
intro 8738
mp 8735 8736 8739
= 1359 648
imp 8741 89
all 8742
imp 8743 89
+ 887 1
= 8745 1353
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
imp 8744 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 1464 8755
spec 1396 5 2050
spec 8756 1 8757
mp 1378 8758 2050
mp 1394 2050 8759
intro 8760
gen 8761
mp 1399 2050 8762
intro 8763
dne 8764
intro 8765
gen 8766
mp 8721 8740 8767
mp 1401 8704 8768
intro 8769
= 8026 183
imp 8771 89
all 8772
imp 8773 89
s 6
* 8775 8775
= 8709 8776
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8774 8781
imp 8782 89
spec 1392 208 2050
* 286 286
= 7 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 8039 8790
imp 8791 89
= 8 7515
imp 8793 89
all 8794
imp 8795 89
= 1353 1
imp 8796 8797
imp 8039 8798
spec 229 8042 2050
spec 8799 6 8800
= 1384 5
imp 8802 89
all 8803
imp 8804 89
imp 8805 89
= 8 386
imp 8807 89
all 8808
imp 8809 89
imp 8806 8810
spec 1349 6 2050
spec 8811 8042 8812
mp 8714 8813 2050
mp 8774 8801 8814
mp 1375 2050 2050
intro 8816
intro 8817
mp 1377 2050 8818
intro 8819
dne 8820
mp 1375 8815 8821
spec 1366 208 2050
subst 8792 8042 6 8822 8823
mp 8783 8784 8824
intro 8825
mp 1394 2050 8826
intro 8827
spec 1392 1 2050
= 25 183
imp 8830 89
all 8831
imp 8832 89
imp 136 7531
imp 1453 8834
= 7765 17
imp 8836 89
all 8837
imp 8838 89
imp 123 7809
imp 8839 8840
all 8841
spec 140 7547 2050
spec 8842 5 8843
spec 8835 6 8844
mp 1371 8845 8192
spec 117 5 2050
mp 8833 8846 8847
mp 8708 2050 8848
mp 8713 8849 2050
intro 8850
mp 8716 8829 8851
intro 8852
mp 1394 2050 8853
intro 8854
mp 8714 8828 8855
intro 8856
dne 8857
intro 8858
gen 8859
gen 8860
mp 1397 8770 8861
intro 8862
spec 107 7547 2050
mp 1363 2050 8864
spec 1357 1 2050
mp 1357 8865 8866
intro 8867
gen 8868
mp 1367 8863 8869
intro 8870
s 7547
+ 1 1
+ 8872 8873
= 8874 8042
spec 1355 8873 2050
+ 5 5
+ 1351 8877
= 8878 1
+ 1 7547
+ 1 8880
+ 51 8881
= 1 1353
* 319 319
* 7295 7295
= 8885 1
+ 319 8880
spec 7299 1 7300
spec 7298 8880 8888
* 1 319
+ 7323 8890
* 51 7295
* 5 7295
+ 8892 8893
= 8894 1
+ 319 8890
+ 7295 8893
= 8897 7296
= 8893 1
+ 52 7547
* 5 51
+ 8901 427
+ 1 427
= 8902 8903
spec 53 1 2050
refl 8900
law 8906
subst 8904 52 1 8905 8907
* 5 319
+ 8901 59
= 8909 8910
spec 74 1 2050
spec 73 51 8912
spec 8911 1 8913
subst 8899 8900 8880 8908 8914
refl 8896
law 8916
subst 8898 8890 8880 8915 8917
+ 1 8893
= 8894 8919
= 8892 1
+ 1339 248
= 8922 1
+ 51 55
+ 51 248
= 8925 319
refl 8924
law 8927
subst 8926 55 1 8256 8928
+ 1 248
= 8922 8930
refl 7324
law 8932
subst 8931 1339 51 7313 8933
subst 8923 8924 319 8929 8934
spec 7325 1 7331
subst 8921 7324 319 8935 8936
refl 8891
law 8938
subst 8920 7323 319 8937 8939
subst 8895 8896 8887 8918 8940
spec 7349 1 7350
spec 7348 319 8942
subst 8886 8891 8887 8941 8943
subst 8886 8887 8882 8889 8944
* 319 208
* 7295 6
= 8947 7346
refl 8946
law 8949
subst 8948 208 319 8263 8950
* 1 6
= 1353 8952
refl 8042
law 8954
subst 8953 208 319 8263 8955
subst 8797 8946 8884 8951 8956
subst 8797 8884 8882 8945 8957
subst 8883 8042 8882 8958 8955
+ 51 7547
+ 8960 8873
+ 51 427
+ 8962 8877
= 8963 1
+ 7547 8873
+ 51 8965
+ 427 8877
+ 51 8967
= 8968 319
= 8967 1
+ 7547 1
+ 1 8971
+ 427 5
+ 5 8973
= 8974 8
= 1359 8903
spec 15 7547 2050
spec 8976 1 8977
refl 8972
law 8979
subst 8975 8971 8880 8978 8980
+ 427 8
+ 5 1359
= 8982 8983
+ 1448 8
+ 5 1449
= 8985 8986
all 8987
spec 34 7547 2050
spec 8988 1 8989
spec 8984 1 8990
subst 8970 8972 8881 8981 8991
refl 8966
law 8993
subst 8969 8965 8881 8992 8994
+ 8962 1
+ 51 1359
= 8996 8997
spec 7299 7547 7300
spec 8998 8873 8999
subst 8964 8966 8882 8995 9000
+ 1 8877
= 8878 9002
= 1351 1
+ 7547 51
spec 8976 51 8977
+ 427 51
= 1 9007
= 9007 1
+ 7547 0
s 9010
+ 427 0
s 9012
= 9013 208
add0 7547
law 9015
refl 9011
law 9017
subst 9014 9010 7547 9016 9018
addS 7547 0
law 9020
subst 9009 9011 8872 9019 9021
refl 9005
law 9023
subst 9008 9005 8872 9022 9024
subst 9004 9005 8960 9006 9025
refl 8874
law 9027
subst 9003 8872 8960 9026 9028
subst 8879 8961 8882 9001 9029
subst 8879 8882 8042 8959 9030
mp 8875 8876 9031
intro 9032
gen 9033
mp 1358 8871 9034
intro 9035
imp 219 89
spec 646 1 2050
spec 645 5 9038
mp 9037 9039 2050
mp 201 2050 9040
intro 9041
dne 9042
intro 9043
gen 9044
gen 9045
mp 1350 9036 9046
intro 9047
+ 1333 0
= 9049 0
spec 1336 0 2050
= 9049 1
+ 0 0
add0 0
law 9054
= 9049 7271
mul0 0
law 9057
refl 9049
law 9059
subst 9056 1333 0 9058 9060
subst 9052 9053 0 9055 9061
mp 9050 9051 9062
intro 9063
mp 1338 2050 9064
= 7251 1339
spec 1341 0 2050
= 7251 1
= 1 1339
refl 1339
law 9070
subst 9069 1339 51 7313 9071
subst 9068 51 1339 9072 7255
mp 9066 9067 9073
intro 9074
mp 1343 9065 9075
intro 9076
mp 1346 9048 9077
intro 9078
spec 1303 1 2050
mp 1282 9080 2050
mp 1291 9081 2050
imp 510 89
imp 1282 9083
imp 9084 89
imp 9085 89
imp 503 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
spec 9089 1 2050
spec 1314 5 7718
mp 371 9093 2050
= 0 5
spec 4904 5 4905
spec 7732 5 7733
mp 7730 9097 7735
mp 1412 9098 2050
mp 328 9096 9099
mp 9095 9100 3288
intro 9101
mp 1312 9094 9102
mp 206 9103 4841
intro 9104
mp 3698 4840 9105
mp 332 7071 9106
mp 2326 9107 7077
mp 1282 2050 9108
spec 225 1 2050
spec 224 5 9110
mp 1312 6940 9102
mp 219 9111 9112
mp 1292 9113 2050
mp 466 9109 9114
intro 9115
mp 1323 6655 9116
intro 9117
mp 1326 9092 9118
intro 9119
intro 9120
mp 1292 2050 2050
intro 9122
intro 9123
mp 1294 2050 9124
intro 9125
dne 9126
mp 1292 9121 9127
intro 9128
mp 1283 2050 2050
intro 9130
intro 9131
mp 1294 2050 9132
intro 9133
dne 9134
mp 1283 9129 9135
intro 9136
mp 1295 2050 2050
intro 9138
intro 9139
mp 1297 2050 9140
intro 9141
dne 9142
mp 1295 9137 9143
intro 9144
mp 1297 2050 6657
intro 9146
dne 9147
mp 371 9145 9148
intro 9149
mp 1298 9150 2050
mp 9091 2050 9151
intro 9152
gen 9153
mp 1300 9082 9154
intro 9155
dne 9156
intro 9157
intro 9158
gen 9159
mp 1332 9079 9160
intro 9161
= 4027 17
imp 9163 89
all 9164
imp 9165 89
= 128 163
imp 9167 89
all 9168
imp 9169 89
= 143 161
imp 9171 89
all 9172
imp 9173 89
= 162 5
imp 9175 89
all 9176
imp 9177 89
imp 9178 722
imp 9174 9179
imp 123 6398
imp 6325 9181
all 9182
spec 140 17 2050
spec 9183 70 9184
spec 9180 5 9185
= 143 1691
imp 9187 89
all 9188
imp 9189 89
imp 332 9190
spec 362 17 2050
spec 9191 1 9192
mp 332 9193 4844
mp 9170 9186 9194
imp 5321 9178
spec 125 70 2050
spec 9196 5 9197
mp 924 9198 2050
mp 9166 9195 9199
intro 9200
= 163 341
subst 9202 1 0 2050 2962
subst 5321 4067 0 4083 9203
subst 1803 70 0 9204 5334
mp 1311 2050 9205
intro 9206
mp 207 9201 9207
mp 132 2050 9208
intro 9209
gen 9210
mp 926 2050 9211
intro 9212
dne 9213
intro 9214
intro 9215
gen 9216
gen 9217
mp 1320 9162 9218
intro 9219
mp 206 2050 6967
intro 9221
intro 9222
intro 9223
gen 9224
gen 9225
mp 1316 9220 9226
intro 9227
spec 49 1 2050
= 1 4285
refl 48
law 9231
subst 9230 48 5 2050 9232
subst 1803 48 0 9229 9233
mp 1311 2050 9234
intro 9235
gen 9236
mp 1307 2050 9237
intro 9238
dne 9239
intro 9240
gen 9241
mp 1310 9228 9242
intro 9243
imp 1488 89
imp 9245 89
imp 1283 9246
imp 9247 89
imp 9248 89
imp 503 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
spec 9252 1 2050
mp 1292 9130 2050
intro 9256
mp 1295 6655 9257
intro 9258
mp 1298 9255 9259
intro 9260
mp 9254 2050 9261
intro 9262
dne 9263
intro 9264
intro 9265
gen 9266
mp 1287 2330 9267
intro 9268
mp 1290 2050 9269
intro 9270
dne 9271
intro 9272
intro 9273
gen 9274
mp 1304 9244 9275
intro 9276
imp 2073 1266
imp 9278 89
imp 9279 89
imp 262 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
s 2810
+ 9289 1
= 9290 1252
imp 9291 89
all 9292
imp 9293 89
+ 1257 2810
= 17 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9294 9300
imp 9301 89
imp 9302 89
imp 2073 9303
imp 9304 89
imp 9305 89
imp 262 9306
imp 9307 89
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
all 9312
imp 9313 89
imp 991 9314
spec 917 1 2050
spec 916 0 9316
spec 9315 51 9317
spec 317 1 2050
mp 317 9318 9319
subst 9288 55 1 8256 9320
gen 9321
mp 1278 9277 9322
intro 9323
* 5 4664
s 9325
+ 9326 1
= 9327 288
imp 9328 89
all 9329
imp 9330 89
+ 293 9325
= 142 9332
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 9331 9337
imp 9338 89
imp 281 9339
imp 770 9340
all 9341
all 9342
imp 9343 864
imp 9344 89
imp 9345 89
imp 262 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
all 9355
v n12
* 5 9357
s 9358
+ 9359 1
= 9360 288
imp 9361 89
all 9362
imp 9363 89
+ 293 9358
= 142 9365
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
imp 9364 9370
imp 9371 89
imp 281 9372
imp 770 9373
all 9374
all 9375
imp 9376 864
imp 9377 89
imp 9378 89
imp 262 9379
imp 9380 89
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
spec 922 282 2050
spec 9390 1 9391
imp 2133 9340
all 9393
all 9394
= 2105 2139
imp 9396 89
all 9397
imp 9398 89
+ 2144 282
= 17 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 89
imp 9399 9405
imp 9406 89
imp 9407 89
imp 9395 9408
imp 9409 89
imp 9410 89
imp 262 9411
imp 9412 89
imp 9413 89
all 9414
imp 9415 89
imp 9416 89
all 9417
imp 9418 89
s 6475
+ 9420 1
= 9421 2139
imp 9422 89
all 9423
imp 9424 89
+ 2144 6475
= 17 9426
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
imp 9425 9431
imp 9432 89
imp 9433 89
imp 9395 9434
imp 9435 89
imp 9436 89
imp 262 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
imp 2190 9373
all 9446
all 9447
* 606 142
s 9449
+ 9450 1
= 9451 2196
imp 9452 89
all 9453
imp 9454 89
+ 2201 9449
= 17 9456
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 9455 9461
imp 9462 89
imp 9463 89
imp 9448 9464
imp 9465 89
imp 9466 89
imp 262 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
all 9473
imp 9474 89
imp 9448 2210
imp 9476 89
imp 9477 89
imp 262 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 6207
imp 9475 9487
= 184 4664
imp 9489 89
all 9490
imp 9491 89
v n13
* 5 9493
s 9494
+ 9495 1
= 9496 288
imp 9497 89
all 9498
imp 9499 89
+ 293 9494
= 142 9501
imp 9502 89
all 9503
imp 9504 89
imp 9505 89
imp 9500 9506
imp 9507 89
imp 281 9508
imp 9492 9509
all 9510
all 9511
s 810
* 9513 5
s 9514
= 649 9515
imp 9516 89
all 9517
imp 9518 89
* 1 9515
+ 9520 142
= 17 9521
imp 9522 89
all 9523
imp 9524 89
imp 9525 89
imp 9519 9526
imp 9527 89
imp 9528 89
imp 9512 9529
imp 9530 89
imp 9531 89
imp 262 9532
imp 9533 89
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
all 9538
imp 9539 89
= 752 9515
imp 9541 89
all 9542
imp 9543 89
+ 9520 127
= 17 9545
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 9544 9550
imp 9551 89
imp 9552 89
imp 9512 9553
imp 9554 89
imp 9555 89
imp 262 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 89
all 9562
imp 9563 89
imp 9564 119
imp 9540 9565
all 9566
v n14
* 5 9568
s 9569
+ 9570 1
= 9571 288
imp 9572 89
all 9573
imp 9574 89
+ 293 9569
= 142 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 9575 9581
imp 9582 89
imp 281 9583
imp 1022 9584
all 9585
all 9586
imp 9587 1093
imp 9588 89
imp 9589 89
imp 262 9590
imp 9591 89
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9587 1057
imp 9599 89
imp 9600 89
imp 262 9601
imp 9602 89
imp 9603 89
all 9604
imp 9605 89
imp 9606 89
all 9607
imp 9608 89
imp 9609 119
imp 9598 9610
all 9611
all 9612
spec 1109 599 2050
spec 9613 142 9614
spec 9567 341 9615
spec 9488 17 9616
imp 598 9373
all 9618
all 9619
s 4647
= 9451 9621
imp 9622 89
all 9623
imp 9624 89
* 1 9621
+ 9626 9449
= 17 9627
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
imp 9625 9632
imp 9633 89
imp 9634 89
imp 9620 9635
imp 9636 89
imp 9637 89
imp 262 9638
imp 9639 89
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
all 9644
imp 9645 89
imp 1022 9373
all 9647
all 9648
imp 9649 1057
imp 9650 89
imp 9651 89
imp 262 9652
imp 9653 89
imp 9654 89
all 9655
imp 9656 89
imp 9657 89
all 9658
imp 9659 89
+ 4664 606
= 184 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 9373
all 9666
all 9667
s 5401
+ 9669 1
+ 810 282
s 9671
* 9672 5
s 9673
= 9670 9674
imp 9675 89
all 9676
imp 9677 89
* 1 9674
+ 9679 5401
= 17 9680
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
imp 9678 9685
imp 9686 89
imp 9687 89
imp 9668 9688
imp 9689 89
imp 9690 89
imp 262 9691
imp 9692 89
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
all 9697
imp 9698 89
imp 9660 9699
imp 770 9509
all 9701
all 9702
imp 9703 864
imp 9704 89
imp 9705 89
imp 262 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
+ 9357 599
= 184 9715
imp 9716 89
all 9717
imp 9718 89
imp 9719 9509
all 9720
all 9721
s 4416
+ 9723 1
+ 2186 142
s 9725
* 9726 5
s 9727
= 9724 9728
imp 9729 89
all 9730
imp 9731 89
* 1 9728
+ 9733 4416
= 17 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9732 9739
imp 9740 89
imp 9741 89
imp 9722 9742
imp 9743 89
imp 9744 89
imp 262 9745
imp 9746 89
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9714 9753
all 9754
imp 2190 9340
all 9756
all 9757
= 4696 2196
imp 9759 89
all 9760
imp 9761 89
+ 2201 599
= 17 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 9762 9768
imp 9769 89
imp 9770 89
imp 9758 9771
imp 9772 89
imp 9773 89
imp 262 9774
imp 9775 89
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 9492 9373
all 9783
all 9784
imp 9785 9553
imp 9786 89
imp 9787 89
imp 262 9788
imp 9789 89
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 770 9584
all 9797
all 9798
imp 9799 864
imp 9800 89
imp 9801 89
imp 262 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
+ 9493 599
= 184 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 9584
all 9816
all 9817
+ 4664 142
s 9819
* 9820 5
s 9821
= 1151 9822
imp 9823 89
all 9824
imp 9825 89
* 1 9822
+ 9827 1149
= 17 9828
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 9826 9833
imp 9834 89
imp 9835 89
imp 9818 9836
imp 9837 89
imp 9838 89
imp 262 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
imp 9810 9847
all 9848
all 9849
imp 9796 9850
v n15
* 5 9852
s 9853
+ 9854 1
= 9855 288
imp 9856 89
all 9857
imp 9858 89
+ 293 9853
= 142 9860
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
imp 9859 9865
imp 9866 89
imp 281 9867
imp 770 9868
all 9869
all 9870
imp 9871 864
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
imp 1145 9868
all 9883
all 9884
imp 9885 1169
imp 9886 89
imp 9887 89
imp 262 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9882 9896
all 9897
all 9898
imp 9714 9899
all 9900
spec 1186 599 2050
spec 9901 282 9902
spec 9851 127 9903
mp 9782 9904 2050
spec 9755 5 9905
spec 9700 1 9906
mp 9354 9907 2050
subst 9646 562 142 2050 9908
mp 9445 9617 9909
mp 9419 9910 2050
= 341 341
= 1693 1691
imp 9913 89
spec 9914 1 2050
mp 9912 9915 3241
intro 9916
subst 2531 341 17 9911 9917
mp 1718 2050 9918
intro 9919
gen 9920
mp 9356 9392 9921
intro 9922
dne 9923
mp 345 2050 9924
intro 9925
gen 9926
mp 146 2050 9927
intro 9928
dne 9929
intro 9930
intro 9931
intro 9932
gen 9933
gen 9934
gen 9935
gen 9936
gen 9937
mp 1243 9324 9938
intro 9939
+ 777 876
= 184 9941
imp 9942 89
all 9943
imp 9944 89
imp 9945 1126
all 9946
all 9947
+ 599 648
s 9949
* 9950 5
s 9951
= 1151 9952
imp 9953 89
all 9954
imp 9955 89
* 1 9952
+ 9957 1149
= 17 9958
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 9956 9963
imp 9964 89
imp 9965 89
imp 9948 9966
imp 9967 89
imp 9968 89
imp 262 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
imp 2509 9977
all 9978
imp 1182 9979
all 9980
imp 266 1038
all 9982
all 9983
imp 9984 980
imp 9985 89
imp 9986 89
imp 262 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
+ 606 0
= 184 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 1038
all 10001
all 10002
s 1787
+ 10004 1
+ 282 0
s 10006
* 10007 5
s 10008
= 10005 10009
imp 10010 89
all 10011
imp 10012 89
* 1 10009
+ 10014 1787
= 17 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 10013 10020
imp 10021 89
imp 10022 89
imp 10003 10023
imp 10024 89
imp 10025 89
imp 262 10026
imp 10027 89
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 9995 10034
all 10035
ind 1182
+ 777 0
= 184 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 1126
all 10043
all 10044
+ 599 0
s 10046
* 10047 5
s 10048
= 752 10049
imp 10050 89
all 10051
imp 10052 89
* 1 10049
+ 10054 127
= 17 10055
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 10053 10060
imp 10061 89
imp 10062 89
imp 10045 10063
imp 10064 89
imp 10065 89
imp 262 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
imp 10071 89
all 10072
imp 10073 89
imp 266 1126
all 10075
all 10076
imp 10077 980
imp 10078 89
imp 10079 89
imp 262 10080
imp 10081 89
imp 10082 89
all 10083
imp 10084 89
imp 10085 89
all 10086
imp 10087 89
imp 10088 937
spec 993 127 2050
spec 10089 1 10090
mp 9995 10091 2050
subst 1284 1 51 10092 2338
subst 3601 51 1 10093 7750
subst 2749 59 5 10094 2755
imp 598 1126
all 10096
all 10097
= 2105 9621
imp 10099 89
all 10100
imp 10101 89
+ 9626 282
= 17 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10102 10108
imp 10109 89
imp 10110 89
imp 10098 10111
imp 10112 89
imp 10113 89
imp 262 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10119 89
all 10120
imp 10121 89
+ 17 0
= 1 4078
add0 17
law 10125
refl 10123
law 10127
subst 10124 10123 17 10126 10128
subst 10122 17 10123 10129 2050
subst 10074 5 59 10095 10130
intro 10131
gen 10132
mp 10036 10037 10133
imp 2444 2259
all 10135
all 10136
imp 10137 2464
imp 10138 89
imp 10139 89
imp 262 10140
imp 10141 89
imp 10142 89
all 10143
imp 10144 89
imp 10145 89
all 10146
imp 10147 89
imp 1191 9340
all 10149
all 10150
imp 10151 2034
imp 10152 89
imp 10153 89
imp 262 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
= 5 5438
imp 10163 89
imp 10162 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10148 10169
imp 880 9340
all 10171
all 10172
imp 10173 1007
imp 10174 89
imp 10175 89
imp 262 10176
imp 10177 89
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
= 5 5431
imp 10185 89
imp 9660 10186
imp 10187 89
imp 10188 89
all 10189
imp 10190 89
imp 10184 10191
all 10192
spec 1079 142 2050
spec 10193 5 10194
spec 10170 1 10195
mp 2509 10196 2050
+ 810 2137
= 184 10198
imp 10199 89
all 10200
imp 10201 89
imp 10202 2259
all 10203
all 10204
+ 606 650
s 10206
* 10207 5
s 10208
= 8354 10209
imp 10210 89
all 10211
imp 10212 89
* 1 10209
+ 10214 8352
= 17 10215
imp 10216 89
all 10217
imp 10218 89
imp 10219 89
imp 10213 10220
imp 10221 89
imp 10222 89
imp 10205 10223
imp 10224 89
imp 10225 89
imp 262 10226
imp 10227 89
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
all 10232
imp 10233 89
+ 2186 2194
= 184 10235
imp 10236 89
all 10237
imp 10238 89
imp 10239 9340
all 10240
all 10241
s 9941
* 10243 5
s 10244
= 752 10245
imp 10246 89
all 10247
imp 10248 89
* 1 10245
+ 10250 127
= 17 10251
imp 10252 89
all 10253
imp 10254 89
imp 10255 89
imp 10249 10256
imp 10257 89
imp 10258 89
imp 10242 10259
imp 10260 89
imp 10261 89
imp 262 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
* 341 282
* 1691 599
= 10272 1
* 127 2510
* 142 949
= 10275 1693
subst 1488 5 2510 2050 3287
refl 10274
law 10278
subst 10276 2510 5 10277 10279
* 1 884
= 1 10275
= 10275 1
* 1069 282
spec 3461 282 3463
= 10272 5438
refl 10271
law 10287
subst 10286 341 1069 3468 10288
= 1 10272
spec 3474 282 3475
subst 10290 10271 10274 10291 10288
subst 10283 10271 10284 10289 10292
subst 10283 10284 10281 10285 10293
subst 10282 10274 10281 10294 10279
subst 10273 10284 10281 10285 10289
subst 10273 10281 10274 10295 10296
subst 10273 10274 163 10280 10297
imp 598 9340
all 10299
all 10300
* 9449 810
s 10302
+ 10303 1
= 10304 9621
imp 10305 89
all 10306
imp 10307 89
+ 9626 10302
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 10316 89
imp 10301 10317
imp 10318 89
imp 10319 89
imp 262 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
s 148
+ 142 183
+ 282 127
s 10331
= 10332 1
+ 51 6100
+ 282 386
= 1 10335
= 10335 1
+ 51 17
+ 142 10338
+ 282 8546
= 10340 1
+ 51 148
+ 51 10331
= 10343 319
spec 5543 17 5544
refl 10342
law 10346
subst 10344 148 6100 10345 10347
+ 282 319
+ 51 4598
= 10349 10350
spec 5790 51 5791
spec 10351 17 10352
subst 10341 10342 10334 10348 10353
= 10335 4598
= 386 1
+ 17 51
spec 5834 51 5835
= 1 8575
= 8575 1
s 10123
= 8580 208
refl 10361
law 10363
subst 10362 10123 17 10126 10364
addS 17 0
law 10366
subst 10360 10361 183 10365 10367
refl 10357
law 10369
subst 10359 10357 183 10368 10370
subst 10356 10357 10338 10358 10371
refl 10330
law 10373
subst 10355 183 10338 10372 10374
subst 10337 10339 10334 10354 10375
subst 10336 10330 10334 10376 10374
+ 6100 51
+ 127 282
+ 10379 51
= 10380 1
+ 17 8548
+ 127 319
+ 51 128
= 10383 10384
+ 142 8
+ 5 143
= 10386 10387
all 10388
spec 34 17 2050
spec 10389 51 10390
spec 10385 142 10391
+ 17 8577
+ 282 51
+ 127 10394
= 10395 128
spec 5543 51 5544
refl 10393
law 10398
subst 10396 8577 8548 10397 10399
+ 10379 1
+ 127 4598
= 10401 10402
= 6306 10386
all 10404
spec 23 17 2050
spec 10405 142 10406
spec 10403 51 10407
subst 10381 10393 10382 10400 10408
subst 10381 10382 10334 10392 10409
s 6100
= 1 10380
+ 6100 0
s 10413
+ 10379 0
s 10415
= 10416 208
add0 6100
law 10418
refl 10414
law 10420
subst 10417 10413 6100 10419 10421
addS 6100 0
law 10423
subst 10381 10414 10411 10422 10424
refl 10378
law 10426
subst 10412 10378 10411 10425 10427
= 10332 208
refl 10329
law 10430
subst 10429 148 6100 10345 10431
subst 10333 10411 10378 10428 10432
subst 10333 10378 10334 10410 10433
subst 10333 10334 10330 10377 10434
+ 810 606
= 184 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 2259
all 10441
all 10442
+ 606 282
s 10444
* 10445 5
s 10446
= 9421 10447
imp 10448 89
all 10449
imp 10450 89
* 1 10447
+ 10452 6475
= 17 10453
imp 10454 89
all 10455
imp 10456 89
imp 10457 89
imp 10451 10458
imp 10459 89
imp 10460 89
imp 10443 10461
imp 10462 89
imp 10463 89
imp 262 10464
imp 10465 89
imp 10466 89
all 10467
imp 10468 89
imp 10469 89
all 10470
imp 10471 89
+ 2186 777
= 184 10473
imp 10474 89
all 10475
imp 10476 89
imp 10477 9340
all 10478
all 10479
s 1141
* 10481 5
s 10482
= 752 10483
imp 10484 89
all 10485
imp 10486 89
* 1 10483
+ 10488 127
= 17 10489
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 10487 10494
imp 10495 89
imp 10496 89
imp 10480 10497
imp 10498 89
imp 10499 89
imp 262 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
s 10473
= 184 10509
imp 10510 89
all 10511
imp 10512 89
imp 10513 9340
all 10514
all 10515
s 5914
+ 10517 1
s 10481
* 10519 5
s 10520
= 10518 10521
imp 10522 89
all 10523
imp 10524 89
* 1 10521
+ 10526 5914
= 17 10527
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
imp 10525 10532
imp 10533 89
imp 10534 89
imp 10516 10535
imp 10536 89
imp 10537 89
imp 262 10538
imp 10539 89
imp 10540 89
all 10541
imp 10542 89
imp 10543 89
all 10544
imp 10545 89
imp 10508 10546
imp 880 9373
all 10548
all 10549
* 127 2186
s 10551
+ 10552 1
= 10553 889
imp 10554 89
all 10555
imp 10556 89
+ 894 10551
= 17 10558
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10557 10563
imp 10564 89
imp 10565 89
imp 10550 10566
imp 10567 89
imp 10568 89
imp 262 10569
imp 10570 89
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
all 10575
imp 10576 89
imp 9387 10577
all 10578
spec 917 282 2050
spec 10579 148 10580
spec 10547 341 10581
= 9670 10483
imp 10583 89
all 10584
imp 10585 89
+ 10488 5401
= 17 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10586 10592
imp 10593 89
imp 10594 89
imp 10480 10595
imp 10596 89
imp 10597 89
imp 262 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10162 10606
spec 10607 1 2050
mp 2287 10608 2050
mp 10472 10582 10609
subst 10328 10329 10330 10435 10610
subst 10270 10271 163 10298 10611
intro 10612
mp 2511 2050 2050
intro 10614
intro 10615
mp 2513 2050 10616
intro 10617
dne 10618
mp 2511 10613 10619
intro 10620
mp 2287 2050 2050
intro 10622
intro 10623
mp 2513 2050 10624
intro 10625
dne 10626
mp 2287 10621 10627
intro 10628
mp 2514 10629 2050
mp 10234 2050 10630
intro 10631
gen 10632
mp 2516 10197 10633
intro 10634
dne 10635
intro 10636
gen 10637
intro 10638
gen 10639
mp 9981 10134 10640
intro 10641
gen 10642
gen 10643
gen 10644
mp 1187 9940 10645
intro 10646
= 649 2450
imp 10648 89
all 10649
imp 10650 89
+ 2455 142
= 17 10652
imp 10653 89
all 10654
imp 10655 89
imp 10656 89
imp 10651 10657
imp 10658 89
imp 10659 89
imp 2447 10660
imp 10661 89
imp 10662 89
imp 262 10663
imp 10664 89
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
all 10669
imp 10670 89
imp 2475 119
imp 10671 10672
all 10673
all 10674
imp 1108 10675
all 10676
= 649 249
imp 10678 89
all 10679
imp 10680 89
+ 254 142
= 17 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 10681 10687
imp 10688 89
imp 10689 89
imp 2417 10690
imp 10691 89
imp 10692 89
imp 262 10693
imp 10694 89
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
all 10699
imp 10700 89
imp 2428 119
imp 10701 10702
all 10703
all 10704
ind 1108
imp 9995 937
spec 993 17 2050
spec 10707 1 10708
mp 2428 10709 2050
subst 1284 1 51 10710 2338
spec 10707 5 10708
mp 10701 10712 2050
subst 1803 51 1 10711 10713
intro 10714
intro 10715
gen 10716
gen 10717
mp 10705 10706 10718
= 17 2487
imp 10720 89
imp 2486 10721
imp 10722 89
imp 10723 89
all 10724
= 184 2194
imp 10726 89
all 10727
imp 10728 89
imp 10729 1126
all 10730
all 10731
s 876
* 10733 5
s 10734
= 752 10735
imp 10736 89
all 10737
imp 10738 89
* 1 10735
+ 10740 127
= 17 10741
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 10739 10746
imp 10747 89
imp 10748 89
imp 10732 10749
imp 10750 89
imp 10751 89
imp 262 10752
imp 10753 89
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
imp 2133 2259
all 10761
all 10762
imp 10763 2153
imp 10764 89
imp 10765 89
imp 262 10766
imp 10767 89
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 2512
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10760 10779
imp 880 2259
all 10781
all 10782
imp 10783 1007
imp 10784 89
imp 10785 89
imp 262 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 1022 9340
all 10795
all 10796
imp 10797 1057
imp 10798 89
imp 10799 89
imp 262 10800
imp 10801 89
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
all 10806
imp 10807 89
imp 10808 10164
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10794 10813
all 10814
spec 1079 127 2050
spec 10815 17 10816
spec 10780 5 10817
mp 10671 10818 2050
= 17 2510
imp 10820 89
imp 10774 10821
imp 10822 89
imp 10823 89
all 10824
= 649 10735
imp 10826 89
all 10827
imp 10828 89
+ 10740 142
= 17 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10829 10835
imp 10836 89
imp 10837 89
imp 10732 10838
imp 10839 89
imp 10840 89
imp 262 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
= 184 9513
imp 10850 89
all 10851
imp 10852 89
imp 10853 2259
all 10854
all 10855
s 2137
* 10857 5
s 10858
= 752 10859
imp 10860 89
all 10861
imp 10862 89
* 1 10859
+ 10864 127
= 17 10865
imp 10866 89
all 10867
imp 10868 89
imp 10869 89
imp 10863 10870
imp 10871 89
imp 10872 89
imp 10856 10873
imp 10874 89
imp 10875 89
imp 262 10876
imp 10877 89
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 9758 2210
imp 10885 89
imp 10886 89
imp 262 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
all 10893
imp 10894 89
imp 10895 10164
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10884 10900
spec 10193 127 10194
spec 10901 5 10902
mp 10849 10903 2050
= 127 17
= 5412 1
mp 10820 2050 2050
intro 10907
intro 10908
mp 10822 2050 10909
intro 10910
dne 10911
subst 1573 17 2510 10912 4944
= 5412 5438
imp 10763 2356
imp 10915 89
imp 10916 89
imp 262 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
all 10923
imp 10924 89
= 2105 2196
imp 10926 89
all 10927
imp 10928 89
+ 2201 282
= 17 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10929 10935
imp 10936 89
imp 10937 89
imp 9758 10938
imp 10939 89
imp 10940 89
imp 262 10941
imp 10942 89
imp 10943 89
all 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
imp 10895 1803
imp 10949 10950
imp 9785 9529
imp 10952 89
imp 10953 89
imp 262 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
all 10960
imp 10961 89
imp 9796 119
imp 10962 10963
all 10964
spec 10965 5 2050
spec 10951 1 10966
= 127 283
imp 10968 89
imp 10925 10969
mp 10925 2050 2050
intro 10971
intro 10972
mp 10970 2050 10973
intro 10974
dne 10975
mp 10925 10967 10976
mp 10774 2050 2050
intro 10978
intro 10979
mp 10822 2050 10980
intro 10981
dne 10982
mp 10774 10977 10983
refl 283
law 10985
subst 10914 5 1 10984 10986
subst 10906 2510 17 10913 10987
mp 10968 2050 2050
intro 10989
intro 10990
mp 10970 2050 10991
intro 10992
dne 10993
subst 6419 283 17 10988 10994
mp 10905 2050 10995
intro 10996
gen 10997
mp 10825 10904 10998
intro 10999
dne 11000
mp 37 2050 11001
intro 11002
gen 11003
mp 10725 10819 11004
intro 11005
dne 11006
intro 11007
intro 11008
gen 11009
gen 11010
intro 11011
gen 11012
mp 10677 10719 11013
gen 11014
mp 1110 10647 11015
intro 11016
imp 10725 89
= 127 2510
imp 11019 89
imp 10774 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
s 7565
= 7 11026
imp 11027 89
all 11028
imp 11029 89
* 1 11026
+ 11031 5
= 127 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 11030 11037
imp 11038 89
imp 11039 89
all 11040
= 282 274
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 272 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
all 11051
spec 423 5 2050
spec 11052 1 11053
spec 421 127 11054
= 142 5438
imp 11056 89
imp 10895 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
spec 11060 1 2050
= 142 255
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 253 11068
imp 11069 89
= 599 274
imp 11071 89
all 11072
imp 11073 89
imp 11074 89
imp 272 11075
imp 11076 89
= 599 1118
imp 11078 89
all 11079
imp 11080 89
imp 11081 89
imp 1117 11082
imp 11083 89
imp 11077 11084
imp 1191 11085
all 11086
all 11087
= 184 1196
imp 11089 89
all 11090
imp 11091 89
+ 1201 17
= 142 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11092 11098
imp 11099 89
imp 11100 89
imp 11088 11101
imp 11102 89
imp 11103 89
imp 11070 11104
imp 11105 89
imp 11106 89
all 11107
imp 11108 89
spec 10772 17 2050
= 247 8214
imp 11111 89
all 11112
imp 11113 89
* 1 8214
+ 11115 51
= 127 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11114 11121
imp 11122 89
* 286 142
s 11124
= 1025 11125
imp 11126 89
all 11127
imp 11128 89
* 1 11125
+ 11130 1023
= 282 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11129 11136
imp 11137 89
imp 834 11138
imp 1022 11139
all 11140
all 11141
imp 11142 11040
imp 11143 89
imp 11144 89
imp 11123 11145
imp 11146 89
spec 11107 5 2050
mp 11123 2050 2050
= 752 2194
imp 11150 89
all 11151
imp 11152 89
= 7 471
imp 11154 89
all 11155
imp 11156 89
* 1 471
+ 11158 5
= 599 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
* 1383 282
s 11167
= 1113 11168
imp 11169 89
all 11170
imp 11171 89
* 1 11168
+ 11173 1111
= 599 11174
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
imp 11172 11179
imp 11180 89
imp 11166 11181
imp 11153 11182
* 286 599
s 11184
= 2246 11185
imp 11186 89
all 11187
imp 11188 89
* 1 11185
+ 11190 2244
= 606 11191
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11189 11196
imp 11197 89
imp 615 11198
imp 10853 11199
all 11200
spec 11201 5 2050
spec 11183 1 11202
= 6034 2137
imp 11204 89
all 11205
imp 11206 89
= 6089 5
imp 11208 89
all 11209
imp 11210 89
imp 11211 3678
imp 4389 11212
spec 7671 599 7672
spec 11213 876 11214
mp 1022 11215 2050
spec 117 599 2050
mp 11207 11216 11217
mp 2444 11203 11218
mp 834 11219 2050
intro 11220
intro 11221
gen 11222
gen 11223
mp 11142 2050 11224
mp 11039 11225 2050
intro 11226
mp 11144 11149 11227
intro 11228
mp 11147 11148 11229
intro 11230
mp 11109 11110 11231
intro 11232
mp 10774 2050 11233
* 2448 17
s 11235
= 951 11236
imp 11237 89
all 11238
imp 11239 89
* 1 11236
+ 11241 949
= 127 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11240 11247
imp 11248 89
= 649 11236
imp 11250 89
all 11251
imp 11252 89
+ 11241 142
= 127 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 11253 11259
imp 11260 89
* 10733 127
s 11262
= 2105 11263
imp 11264 89
all 11265
imp 11266 89
* 1 11263
+ 11268 282
= 142 11269
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 11267 11274
imp 11275 89
= 7 11263
imp 11277 89
all 11278
imp 11279 89
+ 11268 5
= 142 11281
imp 11282 89
all 11283
imp 11284 89
imp 11285 89
imp 11280 11286
imp 11287 89
imp 11288 6419
imp 11276 11289
* 10857 142
s 11291
= 184 11292
imp 11293 89
all 11294
imp 11295 89
* 1 11292
+ 11297 17
= 282 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11296 11303
imp 11304 89
= 7 11292
imp 11306 89
all 11307
imp 11308 89
+ 11297 5
= 282 11310
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
imp 11309 11315
imp 11316 89
imp 11317 119
imp 11305 11318
all 11319
= 184 471
imp 11321 89
all 11322
imp 11323 89
+ 11158 17
= 599 11325
imp 11326 89
all 11327
imp 11328 89
imp 11329 89
imp 11324 11330
imp 11331 89
imp 11166 119
imp 11332 11333
all 11334
all 11335
= 606 549
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 547 11341
imp 11342 89
= 606 704
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 703 11348
imp 11349 89
imp 11350 119
imp 11343 11351
all 11352
all 11353
all 11354
spec 717 17 2050
spec 11355 5 11356
spec 11336 648 11357
spec 11320 127 11358
spec 11290 2510 11359
mp 11261 11360 2050
= 2105 650
imp 11362 89
all 11363
imp 11364 89
= 4696 876
imp 11366 89
all 11367
imp 11368 89
* 876 127
s 11370
= 7 11371
imp 11372 89
all 11373
imp 11374 89
* 1 11371
+ 11376 5
= 142 11377
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
imp 11375 11382
imp 11383 89
= 847 11263
imp 11385 89
all 11386
imp 11387 89
+ 11268 845
= 142 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
imp 11388 11394
imp 11395 89
imp 11384 11396
imp 11369 11397
imp 2444 11139
all 11399
spec 11400 142 2050
spec 11398 1 11401
spec 107 648 2050
mp 11365 11402 11403
mp 11039 11404 2050
mp 11249 11361 11405
mp 11019 11234 11406
intro 11407
mp 11022 11063 11408
intro 11409
mp 11062 2050 11410
intro 11411
gen 11412
mp 11041 11055 11413
intro 11414
dne 11415
intro 11416
mp 1006 2050 2050
intro 11418
intro 11419
mp 1008 2050 11420
intro 11421
dne 11422
mp 1006 11417 11423
intro 11424
mp 883 2050 2050
intro 11426
intro 11427
mp 1008 2050 11428
intro 11429
dne 11430
mp 883 11425 11431
intro 11432
mp 1009 2050 2050
intro 11434
intro 11435
mp 1011 2050 11436
intro 11437
dne 11438
mp 1009 11433 11439
intro 11440
mp 262 2050 2050
intro 11442
intro 11443
mp 1011 2050 11444
intro 11445
dne 11446
mp 262 11441 11447
intro 11448
mp 1012 11449 2050
mp 11025 2050 11450
intro 11451
gen 11452
mp 1014 2050 11453
intro 11454
dne 11455
mp 11018 2050 11456
intro 11457
gen 11458
mp 1017 2050 11459
intro 11460
dne 11461
intro 11462
gen 11463
gen 11464
gen 11465
mp 1080 11017 11466
intro 11467
= 649 8214
imp 11469 89
all 11470
imp 11471 89
+ 11115 142
= 127 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 11472 11478
imp 11479 89
= 7 8214
imp 11481 89
all 11482
imp 11483 89
+ 11115 5
= 127 11485
imp 11486 89
all 11487
imp 11488 89
imp 11489 89
imp 11484 11490
imp 11491 89
imp 11492 4333
imp 11480 11493
= 184 8274
imp 11495 89
all 11496
imp 11497 89
* 1 8274
+ 11499 17
= 142 11500
imp 11501 89
all 11502
imp 11503 89
imp 11504 89
imp 11498 11505
imp 11506 89
= 7 8274
imp 11508 89
all 11509
imp 11510 89
+ 11499 5
= 142 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11511 11517
imp 11518 89
imp 11519 119
imp 11507 11520
all 11521
= 599 549
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
imp 547 11527
imp 11528 89
= 599 704
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
imp 703 11534
imp 11535 89
imp 11536 119
imp 11529 11537
all 11538
all 11539
all 11540
spec 717 5 2050
spec 11541 1 11542
spec 715 0 11543
spec 11522 17 11544
spec 11494 51 11545
mp 979 11546 2050
mp 262 11547 2050
intro 11548
mp 979 2050 2050
intro 11550
intro 11551
mp 981 2050 11552
intro 11553
dne 11554
mp 979 11549 11555
intro 11556
mp 967 2050 2050
intro 11558
intro 11559
mp 981 2050 11560
intro 11561
dne 11562
mp 967 11557 11563
intro 11564
mp 982 2050 2050
intro 11566
intro 11567
mp 984 2050 11568
intro 11569
dne 11570
mp 982 11565 11571
intro 11572
mp 984 2050 11444
intro 11574
dne 11575
mp 262 11573 11576
intro 11577
mp 985 11578 2050
mp 8662 2050 11579
intro 11580
gen 11581
mp 987 2050 11582
intro 11583
dne 11584
mp 1402 2050 11585
intro 11586
gen 11587
mp 990 2050 11588
intro 11589
dne 11590
intro 11591
gen 11592
gen 11593
mp 994 11468 11594
intro 11595
imp 455 941
spec 11597 1 2050
mp 584 11598 2050
imp 2011 927
imp 2371 11600
spec 934 17 6989
spec 11601 5 11602
mp 503 11603 2050
mp 345 11604 2050
mp 371 11599 11605
intro 11606
intro 11607
gen 11608
intro 11609
intro 11610
gen 11611
gen 11612
gen 11613
mp 948 11596 11614
intro 11615
= 3473 17
spec 6282 59 2050
* 282 69
= 11619 1
* 3172 5
= 11621 1
= 11621 64
refl 3220
law 11624
subst 11623 1691 127 2050 11625
subst 11622 341 17 2050 11626
= 1 11621
* 282 70
= 3173 11629
* 3181 1
* 599 59
= 11631 11632
all 11633
spec 86 142 2050
spec 11634 5 11635
spec 11630 1 11636
subst 11628 3220 3473 11637 11625
subst 11620 3220 17 11627 11638
mp 11617 11618 11639
intro 11640
mp 6284 2050 11641
intro 11642
gen 11643
mp 344 2050 11644
intro 11645
dne 11646
mp 2760 2050 11647
intro 11648
gen 11649
mp 344 2050 11650
intro 11651
dne 11652
intro 11653
intro 11654
gen 11655
gen 11656
gen 11657
mp 936 11616 11658
intro 11659
imp 1018 89
all 11661
imp 11662 89
imp 921 11663
all 11664
imp 991 89
all 11666
imp 11667 89
ind 921
spec 11666 51 2050
mp 317 11670 9319
intro 11671
mp 11668 11669 11672
imp 2475 89
all 11674
imp 11675 89
spec 11674 2750 2050
s 3017
+ 11678 1
= 11679 2450
imp 11680 89
all 11681
imp 11682 89
+ 2455 3017
= 17 11684
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 11683 11689
imp 11690 89
imp 11691 89
imp 2447 11692
imp 11693 89
imp 11694 89
imp 262 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 1068 11703
s 5480
+ 11705 1
= 11706 889
imp 11707 89
all 11708
imp 11709 89
+ 894 5480
= 17 11711
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 11710 11716
imp 11717 89
imp 11718 89
imp 2498 11719
imp 11720 89
imp 11721 89
imp 262 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
imp 1140 11730
all 11731
spec 917 17 2050
spec 11732 5 11733
spec 11704 1 11734
mp 875 11735 2050
mp 914 11677 11736
intro 11737
mp 11676 2050 11738
intro 11739
gen 11740
mp 920 2050 11741
intro 11742
dne 11743
intro 11744
gen 11745
mp 11665 11673 11746
gen 11747
mp 923 11660 11748
intro 11749
s 3031
+ 11751 1
= 11752 2450
imp 11753 89
all 11754
imp 11755 89
+ 2455 3031
= 17 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
imp 11756 11762
imp 11763 89
imp 11764 89
imp 2447 11765
imp 11766 89
imp 11767 89
imp 262 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
s 3130
+ 11777 1
= 11778 10735
imp 11779 89
all 11780
imp 11781 89
+ 10740 3130
= 17 11783
imp 11784 89
all 11785
imp 11786 89
imp 11787 89
imp 11782 11788
imp 11789 89
imp 11790 89
imp 10732 11791
imp 11792 89
imp 11793 89
imp 262 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
= 7 468
imp 11803 89
all 11804
imp 11805 89
* 1 468
+ 11807 5
= 599 11808
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 11806 11813
imp 11814 89
imp 11815 281
imp 10729 11816
all 11817
all 11818
imp 11819 89
imp 11790 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 11825 89
all 11826
imp 615 281
imp 10853 11828
all 11829
all 11830
imp 11831 89
imp 10872 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
imp 11837 89
all 11838
imp 11839 89
= 810 779
imp 11841 89
all 11842
imp 11843 89
imp 11844 89
imp 776 11845
imp 11846 89
imp 11847 281
imp 770 11848
all 11849
all 11850
imp 11851 89
imp 766 11852
imp 11853 89
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
all 11860
all 11861
spec 802 5 2050
spec 11862 1 11863
spec 800 386 11864
spec 11840 1923 11865
* 599 777
s 11867
+ 11868 1
= 11869 10859
imp 11870 89
all 11871
imp 11872 89
+ 10864 11867
= 17 11874
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11873 11879
imp 11880 89
imp 11881 89
imp 10856 11882
imp 11883 89
imp 11884 89
imp 262 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
s 2186
= 184 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 9340
all 11899
all 11900
* 606 810
s 11902
+ 11903 1
s 2194
* 11905 5
s 11906
= 11904 11907
imp 11908 89
all 11909
imp 11910 89
* 1 11907
+ 11912 11902
= 17 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 11911 11918
imp 11919 89
imp 11920 89
imp 11901 11921
imp 11922 89
imp 11923 89
imp 262 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
= 127 255
imp 11933 89
all 11934
imp 11935 89
imp 11936 89
imp 253 11937
imp 11938 89
= 282 2251
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 2250 11944
imp 11945 89
imp 11048 11946
imp 10853 11947
all 11948
all 11949
= 127 11874
imp 11951 89
all 11952
imp 11953 89
imp 11954 89
imp 11873 11955
imp 11956 89
imp 11957 89
imp 11950 11958
imp 11959 89
imp 11960 89
imp 11939 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
spec 11930 5 2050
spec 11964 1 2050
= 247 8274
imp 11969 89
all 11970
imp 11971 89
+ 11499 51
= 142 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 11972 11978
imp 11979 89
= 319 876
imp 11981 89
all 11982
imp 11983 89
= 319 2137
imp 11985 89
all 11986
imp 11987 89
* 51 142
s 11989
= 7 11990
imp 11991 89
all 11992
imp 11993 89
* 1 11990
+ 11995 5
= 282 11996
imp 11997 89
all 11998
imp 11999 89
imp 12000 89
imp 11994 12001
imp 12002 89
imp 12003 11492
imp 11988 12004
spec 11818 0 2050
spec 12005 51 12006
spec 323 282 2050
mp 11984 12007 12008
mp 11980 12009 2050
mp 262 2050 12010
= 5 606
imp 12012 89
* 286 282
s 12014
= 1113 12015
imp 12016 89
all 12017
imp 12018 89
* 1 12015
+ 12020 1111
= 599 12021
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
imp 12019 12026
imp 12027 89
= 8709 2194
imp 12029 89
all 12030
imp 12031 89
= 1384 9513
imp 12033 89
all 12034
imp 12035 89
* 1383 599
s 12037
= 7 12038
imp 12039 89
all 12040
imp 12041 89
* 1 12038
+ 12043 5
= 606 12044
imp 12045 89
all 12046
imp 12047 89
imp 12048 89
imp 12042 12049
imp 12050 89
* 1383 142
s 12052
= 7 12053
imp 12054 89
all 12055
imp 12056 89
* 1 12053
+ 12058 5
= 282 12059
imp 12060 89
all 12061
imp 12062 89
imp 12063 89
imp 12057 12064
imp 12065 89
imp 12051 12066
imp 12036 12067
imp 786 11815
imp 11898 12069
all 12070
spec 12071 6 2050
spec 12068 5807 12072
= 1384 6
imp 12074 89
all 12075
imp 12076 89
imp 3678 12077
spec 190 6 2050
spec 12078 606 12079
mp 1191 12080 2050
mp 12032 12073 12081
* 386 599
s 12083
= 7 12084
imp 12085 89
all 12086
imp 12087 89
* 1 12084
+ 12089 5
= 606 12090
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 12088 12095
imp 12096 89
= 2246 12038
imp 12098 89
all 12099
imp 12100 89
+ 12043 2244
= 606 12102
imp 12103 89
all 12104
imp 12105 89
imp 12106 89
imp 12101 12107
imp 12108 89
imp 12097 12109
imp 4415 12110
* 286 606
s 12112
= 9327 12113
imp 12114 89
all 12115
imp 12116 89
* 1 12113
+ 12118 9325
= 777 12119
imp 12120 89
all 12121
imp 12122 89
imp 12123 89
imp 12117 12124
imp 12125 89
imp 786 12126
imp 2190 12127
all 12128
spec 12129 5 2050
spec 12111 1 12130
mp 1191 12131 2050
all 12071
s 4664
= 184 12134
imp 12135 89
all 12136
imp 12137 89
imp 12138 820
all 12139
all 12140
= 752 9513
imp 12142 89
all 12143
imp 12144 89
imp 711 12097
imp 12145 12146
imp 12141 12147
s 9357
= 184 12149
imp 12150 89
all 12151
imp 12152 89
* 183 810
s 12154
= 7 12155
imp 12156 89
all 12157
imp 12158 89
* 1 12155
+ 12160 5
= 2186 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 12159 12166
imp 12167 89
imp 12168 786
imp 12153 12169
all 12170
all 12171
imp 11815 786
imp 11898 12173
imp 12172 12174
all 12175
* 183 2186
s 12177
= 7 12178
imp 12179 89
all 12180
imp 12181 89
* 1 12178
+ 12183 5
= 4664 12184
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
imp 12182 12189
imp 12190 89
imp 12191 819
imp 598 12192
all 12193
all 12194
imp 615 819
imp 827 12196
imp 12195 12197
all 12198
all 12199
* 183 4664
s 12201
= 7 12202
imp 12203 89
all 12204
imp 12205 89
* 1 12202
+ 12207 5
= 9357 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 12206 12213
imp 12214 89
= 2186 608
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 605 12220
imp 12221 89
imp 12215 12222
imp 598 12223
all 12224
all 12225
= 777 730
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
imp 728 12231
imp 12232 89
imp 12233 12168
imp 827 12234
imp 12226 12235
all 12236
all 12237
all 12238
* 183 9357
s 12240
= 7 12241
imp 12242 89
all 12243
imp 12244 89
* 1 12241
+ 12246 5
= 9493 12247
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
imp 12245 12252
imp 12253 89
imp 12254 615
imp 598 12255
all 12256
all 12257
imp 834 12191
imp 827 12259
imp 12258 12260
all 12261
all 12262
all 12263
all 12264
= 9568 812
imp 12266 89
all 12267
imp 12268 89
imp 12269 89
imp 809 12270
imp 12271 89
imp 12272 615
imp 598 12273
all 12274
all 12275
= 9357 608
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 605 12281
imp 12282 89
imp 834 12283
imp 827 12284
imp 12276 12285
all 12286
all 12287
all 12288
all 12289
all 12290
spec 843 282 2050
spec 12291 142 12292
spec 12265 127 12293
spec 12239 17 12294
spec 12200 2137 12295
spec 12176 5 12296
spec 12148 1 12297
mp 12133 12298 2050
mp 10729 12299 2050
mp 281 12300 2050
mp 11815 12132 12301
mp 12028 12082 12302
intro 12303
= 25 777
imp 12305 89
all 12306
imp 12307 89
imp 1804 3678
imp 136 12309
spec 225 5 2050
spec 12310 606 12311
spec 7200 606 7201
mp 10729 12313 2050
mp 12308 12312 12314
mp 12013 12315 2050
mp 1191 12304 12316
mp 1125 2050 12317
intro 12318
* 17 2186
s 12320
+ 12321 1
* 8775 142
s 12323
= 12322 12324
imp 12325 89
all 12326
imp 12327 89
* 1 12324
+ 12329 12320
= 282 12330
imp 12331 89
all 12332
imp 12333 89
imp 12334 89
imp 12328 12335
imp 12336 89
subst 1488 5 606 2050 3287
s 9513
* 12339 142
s 12340
= 2246 12341
imp 12342 89
all 12343
imp 12344 89
* 1 12341
+ 12346 2244
= 282 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 12345 12352
imp 12353 89
* 2194 127
s 12355
= 7 12356
imp 12357 89
all 12358
imp 12359 89
* 1 12356
+ 12361 5
= 142 12362
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12360 12367
imp 12368 89
= 4709 12356
imp 12370 89
all 12371
imp 12372 89
+ 12361 606
= 142 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12373 12379
imp 12380 89
+ 2194 1
* 9513 142
s 12383
= 12382 12384
imp 12385 89
all 12386
imp 12387 89
* 1 12384
+ 12389 777
= 282 12390
imp 12391 89
all 12392
imp 12393 89
imp 12394 89
imp 12388 12395
imp 12396 89
= 7 12384
imp 12398 89
all 12399
imp 12400 89
+ 12389 5
= 282 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12401 12407
imp 12408 89
imp 12409 4742
imp 12397 12410
* 11894 282
s 12412
= 184 12413
imp 12414 89
all 12415
imp 12416 89
* 1 12413
+ 12418 17
= 599 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 12417 12424
imp 12425 89
= 7 12413
imp 12427 89
all 12428
imp 12429 89
+ 12418 5
= 599 12431
imp 12432 89
all 12433
imp 12434 89
imp 12435 89
imp 12430 12436
imp 12437 89
imp 12438 119
imp 12426 12439
all 12440
= 184 12084
imp 12442 89
all 12443
imp 12444 89
+ 12089 17
= 606 12446
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 12445 12451
imp 12452 89
imp 12097 119
imp 12453 12454
all 12455
all 12456
= 777 549
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
imp 547 12462
imp 12463 89
= 777 704
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 703 12469
imp 12470 89
imp 12471 119
imp 12464 12472
all 12473
all 12474
all 12475
spec 717 127 2050
spec 12476 17 12477
spec 12457 606 12478
spec 12441 599 12479
spec 12411 1 12480
* 2194 282
s 12482
= 4709 12483
imp 12484 89
all 12485
imp 12486 89
* 1 12483
+ 12488 606
= 599 12489
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 12487 12494
imp 12495 89
= 12382 2194
imp 12497 89
all 12498
imp 12499 89
+ 9513 1
= 12501 9513
imp 12502 89
all 12503
imp 12504 89
* 9513 599
s 12506
= 7 12507
imp 12508 89
all 12509
imp 12510 89
* 1 12507
+ 12512 5
= 606 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12511 12518
imp 12519 89
imp 12520 12409
imp 12505 12521
spec 12071 606 2050
spec 12522 599 12523
spec 107 2137 2050
mp 12500 12524 12525
mp 12496 12526 2050
mp 12381 12481 12527
= 184 512
imp 12529 89
all 12530
imp 12531 89
* 1 512
+ 12533 17
= 282 12534
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12532 12539
imp 12540 89
subst 12541 5 606 2050 2050
mp 12369 12528 12542
subst 12354 599 1 12543 2050
subst 12337 606 5 12338 12544
mp 1125 2050 12545
intro 12546
mp 12013 12319 12547
intro 12548
dne 12549
intro 12550
intro 12551
gen 12552
gen 12553
mp 10732 2050 12554
mp 11790 12555 2050
intro 12556
mp 11793 12011 12557
intro 12558
mp 11796 11968 12559
intro 12560
mp 11966 11967 12561
intro 12562
intro 12563
mp 11819 2050 2050
intro 12565
intro 12566
mp 11821 2050 12567
intro 12568
dne 12569
mp 11819 12564 12570
intro 12571
mp 11790 2050 2050
intro 12573
intro 12574
mp 11821 2050 12575
intro 12576
dne 12577
mp 11790 12572 12578
intro 12579
mp 11822 12580 2050
mp 11932 2050 12581
intro 12582
gen 12583
mp 11824 2050 12584
intro 12585
dne 12586
mp 11893 2050 12587
intro 12588
gen 12589
mp 11827 11866 12590
intro 12591
dne 12592
intro 12593
mp 766 2050 2050
intro 12595
intro 12596
mp 865 2050 12597
intro 12598
dne 12599
mp 766 12594 12600
intro 12601
mp 863 2050 2050
intro 12603
intro 12604
mp 865 2050 12605
intro 12606
dne 12607
mp 863 12602 12608
intro 12609
mp 866 2050 2050
intro 12611
intro 12612
mp 868 2050 12613
intro 12614
dne 12615
mp 866 12610 12616
intro 12617
mp 868 2050 11444
intro 12619
dne 12620
mp 262 12618 12621
intro 12622
mp 869 12623 2050
mp 11802 2050 12624
intro 12625
gen 12626
mp 871 2050 12627
intro 12628
dne 12629
mp 11776 2050 12630
intro 12631
gen 12632
mp 874 2050 12633
intro 12634
dne 12635
intro 12636
gen 12637
gen 12638
gen 12639
mp 918 11750 12640
intro 12641
* 386 606
s 12643
= 7 12644
imp 12645 89
all 12646
imp 12647 89
* 1 12644
+ 12649 5
= 777 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12648 12655
imp 12656 89
imp 12657 89
all 12658
imp 819 89
all 12660
imp 12661 89
= 2186 274
imp 12663 89
all 12664
imp 12665 89
imp 12666 89
imp 272 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
all 12672
spec 423 599 2050
spec 12673 282 12674
spec 12662 5 12675
= 184 12644
imp 12677 89
all 12678
imp 12679 89
+ 12649 17
= 777 12681
imp 12682 89
all 12683
imp 12684 89
imp 12685 89
imp 12680 12686
imp 12687 89
* 648 777
s 12689
= 7 12690
imp 12691 89
all 12692
imp 12693 89
* 1 12690
+ 12695 5
= 810 12696
imp 12697 89
all 12698
imp 12699 89
imp 12700 89
imp 12694 12701
imp 12702 89
* 648 599
s 12704
= 184 12705
imp 12706 89
all 12707
imp 12708 89
* 1 12705
+ 12710 17
= 606 12711
imp 12712 89
all 12713
imp 12714 89
imp 12715 89
imp 12709 12716
imp 12717 89
= 7 12705
imp 12719 89
all 12720
imp 12721 89
+ 12710 5
= 606 12723
imp 12724 89
all 12725
imp 12726 89
imp 12727 89
imp 12722 12728
imp 12729 89
imp 12730 119
imp 12718 12731
* 650 606
s 12733
= 184 12734
imp 12735 89
all 12736
imp 12737 89
* 1 12734
+ 12739 17
= 777 12740
imp 12741 89
all 12742
imp 12743 89
imp 12744 89
imp 12738 12745
imp 12746 89
= 7 12734
imp 12748 89
all 12749
imp 12750 89
+ 12739 5
= 777 12752
imp 12753 89
all 12754
imp 12755 89
imp 12756 89
imp 12751 12757
imp 12758 89
imp 12759 119
imp 12747 12760
all 12761
* 386 777
s 12763
= 184 12764
imp 12765 89
all 12766
imp 12767 89
* 1 12764
+ 12769 17
= 810 12770
imp 12771 89
all 12772
imp 12773 89
imp 12774 89
imp 12768 12775
imp 12776 89
= 7 12764
imp 12778 89
all 12779
imp 12780 89
+ 12769 5
= 810 12782
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 12781 12787
imp 12788 89
imp 12789 119
imp 12777 12790
all 12791
all 12792
= 2186 549
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
imp 547 12798
imp 12799 89
= 2186 704
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 703 12805
imp 12806 89
imp 12807 119
imp 12800 12808
all 12809
all 12810
all 12811
spec 717 282 2050
spec 12812 142 12813
spec 12793 17 12814
spec 12762 1 12815
spec 12732 5 12816
= 649 282
imp 12818 89
all 12819
imp 12820 89
imp 12703 12730
imp 12821 12822
imp 770 12169
all 12824
spec 12825 17 2050
spec 12823 1 12826
mp 8085 12827 2050
mp 12657 12828 2050
mp 11166 12817 12829
mp 11332 12830 2050
subst 12703 1 5 12831 2050
mp 12688 2050 12832
intro 12833
gen 12834
mp 12659 12676 12835
intro 12836
dne 12837
intro 12838
intro 12839
intro 12840
gen 12841
gen 12842
gen 12843
gen 12844
gen 12845
gen 12846
gen 12847
mp 844 12642 12848
intro 12849
imp 451 371
imp 332 12851
all 12852
+ 282 17
+ 12854 1
= 12855 5
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12853 12860
imp 12861 89
imp 12862 89
imp 332 12863
imp 12864 89
imp 12865 89
all 12866
+ 599 127
+ 12868 1
= 12869 5
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
imp 374 12874
imp 12875 89
imp 12876 89
imp 332 12877
imp 12878 89
imp 12879 89
all 12880
imp 12881 89
spec 384 128 2050
spec 12882 5 12883
imp 819 281
imp 1022 12885
all 12886
all 12887
imp 12888 89
imp 1092 12889
imp 12890 89
imp 12891 89
all 12892
imp 12893 89
imp 12894 89
all 12895
imp 12896 89
imp 786 737
imp 770 12898
all 12899
all 12900
imp 12901 89
all 12902
= 8 282
imp 12904 89
all 12905
imp 12906 89
imp 12907 371
imp 332 12908
all 12909
imp 819 737
imp 1022 12911
all 12912
all 12913
imp 12914 89
all 12915
imp 12916 89
imp 4607 12917
imp 12910 12918
imp 332 12919
= 6034 5
imp 12921 89
all 12922
imp 12923 89
imp 12168 737
imp 598 12925
all 12926
all 12927
imp 12928 89
all 12929
imp 12930 89
imp 12924 12931
imp 374 12932
imp 332 12933
all 12934
= 4664 608
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 605 12940
imp 12941 89
imp 12942 737
imp 598 12943
all 12944
all 12945
imp 12946 89
all 12947
imp 12948 89
imp 11211 12949
imp 374 12950
imp 332 12951
all 12952
all 12953
spec 750 142 2050
spec 12954 127 12955
spec 12935 17 12956
spec 12920 1 12957
mp 332 12958 2050
mp 12853 12959 2050
= 4598 12854
imp 12961 89
all 12962
imp 12963 89
= 4603 12868
imp 12965 89
all 12966
imp 12967 89
imp 12873 4607
imp 12968 12969
= 6034 17
imp 12971 89
all 12972
imp 12973 89
imp 123 12924
imp 12974 12975
all 12976
spec 140 142 2050
spec 12977 6181 12978
spec 12970 1 12979
= 6181 6181
spec 12962 5 2050
refl 6181
law 12983
mp 12981 12982 12984
intro 12985
mp 12964 12980 12986
mp 12859 12987 2050
mp 6398 12960 12988
= 2105 1196
imp 12990 89
all 12991
imp 12992 89
+ 1201 282
= 17 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12993 12999
imp 13000 89
imp 12168 281
imp 1191 13002
all 13003
all 13004
imp 13005 89
imp 13001 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
s 8336
= 649 13015
imp 13016 89
all 13017
imp 13018 89
* 1 13015
+ 13020 142
= 5 13021
imp 13022 89
all 13023
imp 13024 89
imp 13025 89
imp 13019 13026
imp 13027 89
= 142 11808
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 11806 13033
imp 13034 89
= 127 11808
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 11806 13040
imp 13041 89
imp 13035 13042
imp 1022 13043
all 13044
all 13045
imp 13046 89
imp 13028 13047
imp 13048 89
imp 13049 89
all 13050
imp 12907 503
imp 332 13052
all 13053
imp 4611 584
imp 332 13055
all 13056
* 876 142
s 13058
= 184 13059
imp 13060 89
all 13061
imp 13062 89
* 1 13059
+ 13064 17
= 5 13065
imp 13066 89
all 13067
imp 13068 89
imp 13069 89
imp 13063 13070
imp 13071 89
= 282 608
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 605 13077
imp 13078 89
imp 13079 622
imp 1191 13080
all 13081
all 13082
imp 13083 89
imp 13072 13084
imp 13085 89
imp 13086 89
all 13087
imp 13088 89
imp 367 13089
imp 13057 13090
imp 580 13091
imp 367 455
imp 332 13093
all 13094
= 5 11325
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 11324 13100
imp 13101 89
= 599 779
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 776 13107
imp 13108 89
= 127 779
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 776 13114
imp 13115 89
imp 13109 13116
imp 598 13117
all 13118
all 13119
imp 13120 89
imp 13102 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 451 13126
imp 13095 13127
imp 447 13128
all 13129
spec 638 1 2050
spec 637 5 13131
spec 13130 127 13132
spec 13092 17 13133
mp 328 13134 2050
mp 13054 13135 2050
= 12869 17
imp 13137 89
all 13138
imp 13139 89
= 128 12868
imp 13141 89
all 13142
imp 13143 89
+ 606 142
= 143 13145
imp 13146 89
all 13147
imp 13148 89
+ 13145 1
= 13150 5
imp 13151 89
all 13152
imp 13153 89
imp 13154 722
imp 13149 13155
spec 9183 12854 9184
spec 13156 5 13157
+ 17 282
= 13159 12854
spec 13142 282 2050
spec 5834 282 5835
mp 13160 13161 13162
intro 13163
mp 13144 13158 13164
mp 13140 13165 2050
mp 132 13136 13166
= 4696 2139
imp 13168 89
all 13169
imp 13170 89
+ 2144 599
= 17 13172
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
imp 13171 13177
imp 13178 89
imp 12191 281
imp 2133 13180
all 13181
all 13182
imp 13183 89
imp 13179 13184
imp 13185 89
imp 13186 89
all 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
spec 13190 1 2050
imp 819 13042
imp 1022 13194
all 13195
all 13196
imp 13197 89
imp 13028 13198
imp 13199 89
spec 13009 17 2050
mp 13028 2050 2050
= 282 12090
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 12088 13207
imp 13208 89
= 142 12090
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 12088 13214
imp 13215 89
imp 13209 13216
imp 4389 13217
= 282 779
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 776 13223
imp 13224 89
imp 13109 13225
imp 2133 13226
all 13227
spec 13228 5 2050
spec 13218 1 13229
mp 1022 13230 2050
* 386 810
s 13232
= 7 13233
imp 13234 89
all 13235
imp 13236 89
* 1 13233
+ 13238 5
= 2186 13239
imp 13240 89
all 13241
imp 13242 89
imp 13243 89
imp 13237 13244
imp 13245 89
imp 13246 13209
imp 4389 13247
imp 12191 13109
imp 2133 13249
all 13250
spec 13251 5 2050
spec 13248 1 13252
mp 1022 13253 2050
mp 819 13254 2050
mp 13035 13231 13255
intro 13256
intro 13257
gen 13258
gen 13259
mp 13197 13202 13260
intro 13261
mp 13200 13201 13262
intro 13263
mp 13011 13193 13264
intro 13265
intro 13266
mp 13046 2050 2050
intro 13268
intro 13269
mp 13048 2050 13270
intro 13271
dne 13272
mp 13046 13267 13273
intro 13274
intro 13202
intro 13276
mp 13048 2050 13277
intro 13278
dne 13279
mp 13028 13275 13280
intro 13281
mp 13049 13282 2050
mp 13192 2050 13283
intro 13284
gen 13285
mp 13051 13167 13286
intro 13287
dne 13288
mp 13014 2050 13289
intro 13290
gen 13291
mp 12903 12989 13292
intro 13293
dne 13294
intro 13295
mp 12859 2050 2050
intro 13297
intro 13298
mp 12861 2050 13299
intro 13300
dne 13301
mp 12859 13296 13302
intro 13303
mp 12853 2050 2050
intro 13305
intro 13306
mp 12861 2050 13307
intro 13308
dne 13309
mp 12853 13304 13310
intro 13311
mp 12862 2050 2050
intro 13313
intro 13314
mp 12864 2050 13315
intro 13316
dne 13317
mp 12862 13312 13318
intro 13319
mp 332 2050 2050
intro 13321
intro 13322
mp 12864 2050 13323
intro 13324
dne 13325
mp 332 13320 13326
intro 13327
mp 12865 13328 2050
mp 12897 2050 13329
intro 13330
gen 13331
mp 12867 12884 13332
intro 13333
dne 13334
gen 13335
gen 13336
gen 13337
gen 13338
mp 803 12850 13339
intro 13340
imp 786 13042
imp 1846 13342
all 13343
all 13344
imp 13345 89
all 13346
imp 13347 89
imp 367 13348
all 13349
spec 13349 5 2050
mp 3543 13351 3569
intro 13352
= 184 648
imp 13354 89
all 13355
imp 13356 89
imp 13357 13342
all 13358
all 13359
imp 13360 89
all 13361
imp 13362 89
imp 510 13363
imp 13349 13364
all 13365
= 2 17
imp 13367 89
all 13368
imp 13369 89
imp 266 738
all 13371
all 13372
imp 13373 89
all 13374
imp 13375 89
imp 13370 13376
ind 13349
= 0 274
imp 13379 89
all 13380
imp 13381 89
imp 13382 89
imp 272 13383
imp 13384 89
imp 11815 13385
imp 266 13386
all 13387
all 13388
spec 13374 0 2050
= 752 0
imp 13391 89
all 13392
imp 13393 89
imp 112 3678
imp 13394 13395
spec 7671 0 7672
spec 13396 5 13397
mp 266 13398 2050
spec 112 5 2050
mp 13370 13399 13400
mp 8142 8143 13401
intro 13402
dne 13403
intro 13404
intro 13405
gen 13406
gen 13407
mp 13389 13390 13408
intro 13409
intro 13410
mp 13377 13378 13411
mp 367 2050 2050
= 184 650
imp 13414 89
all 13415
imp 13416 89
imp 819 622
imp 13417 13418
all 13419
all 13420
imp 13421 89
all 13422
imp 13423 89
imp 12097 89
all 13425
imp 786 89
all 13427
imp 13428 89
= 810 274
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 272 13434
imp 13435 89
imp 13436 89
all 13437
imp 13438 89
all 13439
spec 423 282 2050
spec 13440 142 13441
spec 13429 5 13442
imp 12168 13116
imp 880 13444
all 13445
all 13446
imp 13447 89
all 13448
imp 13449 89
* 648 282
s 13451
= 184 13452
imp 13453 89
all 13454
imp 13455 89
* 1 13452
+ 13457 17
= 5 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13456 13463
imp 13464 89
imp 13225 13116
imp 770 13466
all 13467
all 13468
imp 13469 89
imp 13465 13470
imp 13471 89
imp 13472 89
all 13473
imp 12907 1908
imp 332 13475
all 13476
* 650 599
s 13478
= 184 13479
imp 13480 89
all 13481
imp 13482 89
* 1 13479
+ 13484 17
= 5 13485
imp 13486 89
all 13487
imp 13488 89
imp 13489 89
imp 13483 13490
imp 13491 89
= 599 812
imp 13493 89
all 13494
imp 13495 89
imp 13496 89
imp 809 13497
imp 13498 89
= 127 812
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 809 13504
imp 13505 89
imp 13499 13506
imp 1022 13507
all 13508
all 13509
imp 13510 89
imp 13492 13511
imp 13512 89
imp 13513 89
all 13514
imp 13515 89
imp 12907 13516
imp 13477 13517
imp 2101 13518
imp 367 2561
imp 332 13520
all 13521
= 5 12681
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 12680 13527
imp 13528 89
= 606 12161
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 12159 13534
imp 13535 89
= 127 12161
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 12159 13541
imp 13542 89
imp 13536 13543
imp 598 13544
all 13545
all 13546
imp 13547 89
imp 13529 13548
imp 13549 89
imp 13550 89
all 13551
imp 13552 89
imp 4611 13553
imp 13522 13554
imp 2171 13555
all 13556
= 777 608
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 605 13562
imp 13563 89
imp 13564 622
imp 598 13565
all 13566
all 13567
imp 13568 89
imp 594 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
imp 367 13574
imp 587 13575
imp 580 13576
all 13577
all 13578
spec 638 5 2050
spec 13579 127 13580
spec 13557 17 13581
spec 13519 1 13582
mp 447 13583 2050
= 8 606
imp 13585 89
all 13586
imp 13587 89
imp 13588 1908
imp 332 13589
spec 13590 1 2050
mp 332 13591 2050
= 143 599
imp 13593 89
all 13594
imp 13595 89
imp 6398 123
imp 3649 13597
spec 140 1 2050
spec 139 127 13599
spec 13598 282 13600
mp 451 13601 2050
mp 13596 13602 2050
mp 4611 13592 13603
intro 13604
intro 13605
gen 13606
mp 458 13584 13607
= 6034 142
imp 13609 89
all 13610
imp 13611 89
imp 11211 123
imp 12308 13613
spec 139 599 13599
spec 13614 127 13615
* 648 606
s 13617
= 7 13618
imp 13619 89
all 13620
imp 13621 89
* 1 13618
+ 13623 5
= 777 13624
imp 13625 89
all 13626
imp 13627 89
imp 13628 89
imp 13622 13629
imp 13630 89
= 8 777
imp 13632 89
all 13633
imp 13634 89
imp 13631 13635
= 8 810
imp 13637 89
all 13638
imp 13639 89
imp 819 13640
all 13641
= 8 2186
imp 13643 89
all 13644
imp 13645 89
imp 12669 13646
all 13647
all 13648
spec 643 599 2050
spec 13649 282 13650
spec 13642 17 13651
spec 13636 1 13652
mp 12097 13653 2050
mp 13588 13616 13654
mp 13612 13655 2050
mp 451 13608 13656
imp 12191 13506
imp 2444 13658
all 13659
all 13660
imp 13661 89
all 13662
imp 13663 89
spec 13662 1 2050
= 5 282
imp 13666 89
= 752 606
imp 13668 89
all 13669
imp 13670 89
= 599 12782
imp 13672 89
all 13673
imp 13674 89
imp 13675 89
imp 12781 13676
imp 13677 89
= 142 12782
imp 13679 89
all 13680
imp 13681 89
imp 13682 89
imp 12781 13683
imp 13684 89
imp 13678 13685
imp 13671 13686
= 282 12161
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 12159 13692
imp 13693 89
imp 13536 13694
imp 1191 13695
all 13696
spec 13697 5 2050
spec 13687 1 13698
mp 770 13699 2050
* 386 2186
s 13701
= 7 13702
imp 13703 89
all 13704
imp 13705 89
* 1 13702
+ 13707 5
= 4664 13708
imp 13709 89
all 13710
imp 13711 89
imp 13712 89
imp 13706 13713
imp 13714 89
imp 13715 13678
imp 13671 13716
imp 12215 13536
imp 1191 13718
all 13719
spec 13720 5 2050
spec 13717 1 13721
mp 770 13722 2050
mp 12168 13723 2050
mp 13225 13700 13724
intro 13725
spec 12310 282 12311
spec 7200 282 7201
mp 880 13728 2050
mp 3654 13727 13729
mp 13667 13730 2050
mp 770 13726 13731
mp 13116 2050 13732
intro 13733
* 6 777
s 13735
= 184 13736
imp 13737 89
all 13738
imp 13739 89
* 1 13736
+ 13741 17
= 142 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13740 13747
imp 13748 89
subst 1488 5 282 2050 3287
* 876 810
s 13751
= 7 13752
imp 13753 89
all 13754
imp 13755 89
* 1 13752
+ 13757 5
= 2186 13758
imp 13759 89
all 13760
imp 13761 89
imp 13762 89
imp 13756 13763
imp 13764 89
* 2137 777
s 13766
= 7 13767
imp 13768 89
all 13769
imp 13770 89
* 1 13767
+ 13772 5
= 142 13773
imp 13774 89
all 13775
imp 13776 89
imp 13777 89
imp 13771 13778
imp 13779 89
= 649 13752
imp 13781 89
all 13782
imp 13783 89
+ 13757 142
= 2186 13785
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13784 13790
imp 13791 89
* 2137 2186
s 13793
= 2105 13794
imp 13795 89
all 13796
imp 13797 89
* 1 13794
+ 13799 282
= 4664 13800
imp 13801 89
all 13802
imp 13803 89
imp 13804 89
imp 13798 13805
imp 13806 89
= 7 13794
imp 13808 89
all 13809
imp 13810 89
+ 13799 5
= 4664 13812
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
imp 13811 13817
imp 13818 89
imp 13819 6419
imp 13807 13820
* 2194 4664
s 13822
= 184 13823
imp 13824 89
all 13825
imp 13826 89
* 1 13823
+ 13828 17
= 9357 13829
imp 13830 89
all 13831
imp 13832 89
imp 13833 89
imp 13827 13834
imp 13835 89
= 7 13823
imp 13837 89
all 13838
imp 13839 89
+ 13828 5
= 9357 13841
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 13840 13846
imp 13847 89
imp 13848 119
imp 13836 13849
all 13850
* 386 9357
s 13852
= 184 13853
imp 13854 89
all 13855
imp 13856 89
* 1 13853
+ 13858 17
= 9493 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13857 13864
imp 13865 89
= 7 13853
imp 13867 89
all 13868
imp 13869 89
+ 13858 5
= 9493 13871
imp 13872 89
all 13873
imp 13874 89
imp 13875 89
imp 13870 13876
imp 13877 89
imp 13878 119
imp 13866 13879
all 13880
all 13881
= 9568 549
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 547 13887
imp 13888 89
= 9568 704
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 703 13894
imp 13895 89
imp 13896 119
imp 13889 13897
all 13898
all 13899
all 13900
spec 717 810 2050
spec 13901 777 13902
spec 13882 282 13903
spec 13851 127 13904
spec 13821 1 13905
mp 13792 13906 2050
mp 13765 13907 2050
subst 13780 127 1 13908 2050
intro 13909
* 6 2186
s 13911
= 184 13912
imp 13913 89
all 13914
imp 13915 89
* 1 13912
+ 13917 17
= 4664 13918
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 13916 13923
imp 13924 89
refl 282
law 13926
subst 2562 282 5 13750 13927
subst 13925 5 282 13928 2050
mp 13765 13910 13929
subst 13749 282 5 13750 13930
mp 13116 2050 13931
intro 13932
mp 13667 13734 13933
intro 13934
dne 13935
intro 13936
intro 13937
gen 13938
gen 13939
mp 13447 13665 13940
intro 13941
intro 13942
mp 13469 2050 2050
intro 13944
intro 13945
mp 13471 2050 13946
intro 13947
dne 13948
mp 13469 13943 13949
intro 13950
mp 13465 2050 2050
intro 13952
intro 13953
mp 13471 2050 13954
intro 13955
dne 13956
mp 13465 13951 13957
intro 13958
mp 13472 13959 2050
mp 13664 2050 13960
intro 13961
gen 13962
mp 13474 13657 13963
intro 13964
dne 13965
mp 13450 2050 13966
intro 13967
gen 13968
mp 13426 13443 13969
intro 13970
dne 13971
mp 13424 2050 13972
intro 13973
gen 13974
mp 13347 13413 13975
intro 13976
dne 13977
intro 13978
imp 201 123
imp 8833 13980
spec 139 208 13599
spec 13981 17 13982
spec 117 1 2050
mp 117 13983 13984
mp 510 13985 2050
mp 367 13979 13986
intro 13987
intro 13988
gen 13989
mp 13366 13412 13990
mp 13350 13353 13991
intro 13992
intro 13993
intro 13994
gen 13995
gen 13996
gen 13997
gen 13998
mp 751 13341 13999
intro 14000
+ 557 5
= 14002 282
imp 14003 89
all 14004
imp 14005 89
imp 14006 89
imp 703 14007
imp 14008 89
+ 557 17
= 14010 282
imp 14011 89
all 14012
imp 14013 89
imp 14014 89
imp 547 14015
imp 14016 89
= 752 13452
imp 14018 89
all 14019
imp 14020 89
* 13452 1
+ 14022 127
= 14023 599
imp 14024 89
all 14025
imp 14026 89
imp 14027 89
imp 14021 14028
imp 14029 89
= 7 13452
imp 14031 89
all 14032
imp 14033 89
+ 14022 5
= 14035 599
imp 14036 89
all 14037
imp 14038 89
imp 14039 89
imp 14034 14040
imp 14041 89
imp 14042 1803
imp 14030 14043
* 13479 1
+ 14045 17
= 14046 606
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 13483 14051
imp 14052 89
= 7 13479
imp 14054 89
all 14055
imp 14056 89
+ 14045 5
= 14058 606
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14057 14063
imp 14064 89
imp 14065 119
imp 14053 14066
all 14067
= 674 777
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 673 14073
imp 14074 89
= 392 777
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 390 14080
imp 14081 89
imp 14082 119
imp 14075 14083
all 14084
all 14085
spec 693 142 2050
spec 14086 267 14087
spec 14068 5 14088
spec 14044 1 14089
+ 13457 5
= 599 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14034 14096
imp 14097 89
imp 14098 14042
* 601 1
+ 14100 5
= 14101 606
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 605 14106
imp 14107 89
imp 615 14108
all 14109
= 777 274
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 272 14115
imp 14116 89
= 406 777
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 272 14122
imp 14123 89
imp 14117 14124
all 14125
all 14126
spec 698 142 2050
spec 14127 127 14128
spec 14110 17 14129
spec 14099 5 14130
mp 556 14131 2050
mp 14017 14090 14132
spec 14099 1 14130
mp 711 14134 2050
mp 14009 14133 14135
intro 14136
intro 14137
gen 14138
gen 14139
gen 14140
gen 14141
gen 14142
mp 718 14001 14143
intro 14144
mp 272 2050 2050
intro 14146
intro 14147
mp 280 2050 14148
intro 14149
dne 14150
mp 272 2050 14151
mp 278 2050 2050
intro 14153
intro 14154
mp 280 2050 14155
intro 14156
dne 14157
spec 14012 1 2050
* 515 5
+ 14160 17
= 14161 1
subst 2547 142 274 2050 4745
= 14161 42
= 557 548
spec 66 268 2050
spec 14165 1 14166
refl 406
law 14168
subst 14164 405 273 14167 14169
subst 14162 274 142 14163 14170
mp 407 14159 14171
intro 14172
mp 14014 2050 14173
intro 14174
gen 14175
mp 277 14158 14176
intro 14177
dne 14178
mp 410 14152 14179
intro 14180
intro 14181
gen 14182
gen 14183
gen 14184
gen 14185
mp 699 14145 14186
intro 14187
imp 660 89
all 14189
+ 655 17
= 656 14191
= 4731 5833
= 142 127
imp 14193 14194
spec 4737 17 4738
spec 14195 655 14196
+ 7565 142
= 14198 1
= 599 1
* 650 1
+ 14201 127
+ 7565 127
= 14202 14203
= 752 650
imp 14205 89
all 14206
imp 14207 89
= 649 876
imp 14209 89
all 14210
imp 14211 89
+ 1042 127
= 14213 599
+ 14201 142
= 14215 599
imp 14216 219
imp 14214 14217
imp 14212 14218
= 2105 2137
imp 14220 89
all 14221
imp 14222 89
+ 1195 142
= 14224 606
* 876 1
+ 14226 282
= 14227 606
imp 14228 219
imp 14225 14229
imp 14223 14230
all 14231
= 4696 2194
imp 14233 89
all 14234
imp 14235 89
+ 2138 282
= 14237 777
* 2137 1
+ 14239 17
= 14240 777
imp 14241 219
imp 14238 14242
imp 14236 14243
all 14244
all 14245
= 649 9513
imp 14247 89
all 14248
imp 14249 89
+ 2195 127
= 14251 810
* 2194 1
+ 14253 17
= 14254 810
imp 14255 219
imp 14252 14256
imp 14250 14257
all 14258
all 14259
all 14260
all 4663
spec 668 282 2050
spec 14262 142 14263
spec 14261 17 14264
spec 14246 127 14265
spec 14232 1 14266
spec 14219 5 14267
mp 14208 14268 2050
mp 660 14269 2050
mp 657 14270 2050
mp 123 6930 14271
= 2105 876
imp 14273 89
all 14274
imp 14275 89
= 14198 599
= 14202 599
imp 14278 367
imp 14277 14279
imp 14276 14280
= 4696 2137
imp 14282 89
all 14283
imp 14284 89
+ 1195 282
= 14286 606
+ 14226 142
= 14288 606
imp 14289 219
imp 14287 14290
imp 14285 14291
all 14292
= 4709 2194
imp 14294 89
all 14295
imp 14296 89
+ 2138 599
= 14298 777
imp 14299 14242
imp 14297 14300
all 14301
all 14302
spec 14261 127 14264
spec 14303 17 14304
spec 14293 5 14305
spec 14281 1 14306
mp 654 14307 2050
mp 657 14308 2050
mp 660 14309 2050
mp 219 14272 14310
subst 1488 5 1 14311 3287
subst 1284 1 5 14312 2338
refl 14191
law 14314
subst 14204 5 1 14313 14315
= 1 14213
refl 659
law 14318
subst 14317 659 282 2050 14319
subst 14200 659 14191 14316 14320
subst 14199 282 14191 14321 2050
mp 14192 14197 14322
mp 10905 2050 14323
intro 14324
gen 14325
mp 14190 2050 14326
intro 14327
dne 14328
mp 37 2050 14329
intro 14330
gen 14331
mp 677 2050 14332
intro 14333
dne 14334
intro 14335
mp 685 2050 2050
intro 14337
intro 14338
mp 687 2050 14339
intro 14340
dne 14341
mp 685 14336 14342
intro 14343
mp 390 2050 2050
intro 14345
intro 14346
mp 687 2050 14347
intro 14348
dne 14349
mp 390 14344 14350
intro 14351
mp 688 14352 2050
intro 14353
mp 678 2050 2050
intro 14355
intro 14356
mp 680 2050 14357
intro 14358
dne 14359
mp 678 14354 14360
intro 14361
intro 6841
intro 14363
mp 680 2050 14364
intro 14365
dne 14366
mp 673 14362 14367
intro 14368
mp 681 14369 2050
intro 14370
intro 14371
gen 14372
gen 14373
gen 14374
gen 14375
mp 694 14188 14376
intro 14377
s 14198
+ 14379 1
= 14380 14198
imp 14381 89
all 14382
imp 14383 89
spec 196 656 2050
+ 14213 1
= 14386 14198
imp 14387 89
all 14388
imp 14389 89
= 14380 14213
imp 14391 89
all 14392
imp 14393 89
+ 11370 282
s 14395
+ 14396 1
+ 7578 142
= 14397 14398
imp 14399 89
all 14400
imp 14401 89
+ 14398 1
= 14403 5
imp 14404 89
all 14405
imp 14406 89
= 14397 5
imp 14408 89
all 14409
imp 14410 89
imp 14407 14411
imp 14402 14412
* 2137 142
+ 14414 599
s 14415
+ 14416 1
= 14417 17
imp 14418 89
all 14419
imp 14420 89
= 14417 5
imp 14422 89
all 14423
imp 14424 89
imp 123 14425
imp 14421 14426
all 14427
s 656
spec 140 14429 2050
spec 14428 659 14430
spec 14413 656 14431
+ 7565 650
+ 14433 1
= 14434 14213
imp 14435 89
all 14436
imp 14437 89
= 14380 14433
imp 14439 89
all 14440
imp 14441 89
+ 11370 876
= 14397 14443
imp 14444 89
all 14445
imp 14446 89
+ 14443 1
= 14448 5
imp 14449 89
all 14450
imp 14451 89
imp 14452 14411
imp 14447 14453
+ 655 648
spec 14428 14455 14430
spec 14454 659 14456
+ 7565 648
+ 14458 1
= 14459 14433
imp 14460 89
all 14461
imp 14462 89
= 14380 14458
imp 14464 89
all 14465
imp 14466 89
+ 11370 650
= 14397 14468
imp 14469 89
all 14470
imp 14471 89
+ 14468 1
= 14473 5
imp 14474 89
all 14475
imp 14476 89
imp 14477 14411
imp 14472 14478
+ 655 386
spec 14428 14480 14430
spec 14479 14455 14481
= 14429 14480
= 14379 1
imp 14484 14411
spec 125 14429 2050
spec 14485 14480 14486
= 1 14458
addS 655 127
law 14489
refl 14480
law 14491
subst 14488 14480 14429 14490 14492
mp 14483 14487 14493
mp 14467 14482 14494
= 7566 7565
imp 14496 89
all 14497
imp 14498 89
+ 11370 1
= 14500 11370
imp 14501 89
all 14502
imp 14503 89
+ 11370 5
= 14473 14505
imp 14506 89
all 14507
imp 14508 89
imp 4801 14509
imp 14504 14510
+ 14414 1
= 14512 14414
imp 14513 89
all 14514
imp 14515 89
+ 14414 17
+ 14517 1
+ 14414 5
= 14518 14519
imp 14520 89
all 14521
imp 14522 89
imp 123 14523
imp 14516 14524
all 14525
+ 12482 1
= 14527 127
imp 14528 89
all 14529
imp 14530 89
+ 12482 17
+ 14532 1
= 14533 150
imp 14534 89
all 14535
imp 14536 89
imp 123 14537
imp 14531 14538
all 14539
all 14540
spec 159 655 2050
spec 14541 655 14542
spec 14526 386 14543
spec 14511 648 14544
spec 107 655 2050
mp 14499 14545 14546
mp 654 14547 2050
mp 14463 14495 14548
mp 14442 14457 14549
+ 1042 1
= 14551 14213
imp 14552 89
all 14553
imp 14554 89
= 14434 1042
imp 14556 89
all 14557
imp 14558 89
= 14448 7578
imp 14560 89
all 14561
imp 14562 89
= 7579 5
imp 14564 89
all 14565
imp 14566 89
imp 14567 14452
imp 14563 14568
+ 14414 2137
+ 14570 1
= 14571 17
imp 14572 89
all 14573
imp 14574 89
= 14571 5
imp 14576 89
all 14577
imp 14578 89
imp 123 14579
imp 14575 14580
all 14581
spec 140 14455 2050
spec 14582 658 14583
spec 14569 659 14584
* 650 183
+ 14586 1
= 14587 1042
imp 14588 89
all 14589
imp 14590 89
= 14434 14586
imp 14592 89
all 14593
imp 14594 89
* 876 386
= 14448 14596
imp 14597 89
all 14598
imp 14599 89
+ 14596 1
= 14601 5
imp 14602 89
all 14603
imp 14604 89
imp 14605 14452
imp 14600 14606
* 648 6
spec 14582 14608 14583
spec 14607 658 14609
= 14455 14608
= 14433 1
imp 14612 14452
spec 125 14455 2050
spec 14613 14608 14614
= 1 14586
mulS 648 5
law 14617
refl 14608
law 14619
subst 14616 14608 14455 14618 14620
mp 14611 14615 14621
mp 14595 14610 14622
= 14601 1195
imp 14624 89
all 14625
imp 14626 89
imp 3678 14627
imp 11369 14628
= 4709 2137
imp 14630 89
all 14631
imp 14632 89
= 8637 2138
imp 14634 89
all 14635
imp 14636 89
imp 123 14637
imp 14633 14638
all 14639
= 12382 127
imp 14641 89
all 14642
imp 14643 89
* 2194 17
+ 14645 1
= 14646 163
imp 14647 89
all 14648
imp 14649 89
imp 123 14650
imp 14644 14651
all 14652
all 14653
spec 172 648 2050
spec 14654 648 14655
spec 14640 6 14656
spec 14629 1 14657
mp 11365 14658 11403
mp 201 14659 2050
mp 14591 14623 14660
mp 14559 14585 14661
= 659 659
spec 14553 17 2050
mp 14663 14664 14319
intro 14665
mp 14555 14662 14666
mp 14438 14550 14667
mp 14394 14432 14668
= 659 656
= 14213 1
imp 14671 14407
spec 125 659 2050
spec 14672 656 14673
= 1 14198
refl 656
law 14676
subst 14675 656 282 2050 14677
subst 14671 282 656 14678 2050
mp 14670 14674 14679
mp 14390 14669 14680
mp 14384 14385 14681
intro 14682
mp 201 14683 9040
intro 14684
dne 14685
intro 14686
intro 14687
intro 14688
gen 14689
gen 14690
gen 14691
gen 14692
gen 14693
gen 14694
mp 669 14378 14695
intro 14696
mp 219 9111 6550
imp 1803 136
spec 125 5 2050
spec 14699 1 14700
subst 1284 1 5 2050 2338
mp 119 14701 14702
mp 123 2050 14703
intro 14704
mp 1292 14698 14705
intro 14706
gen 14707
gen 14708
mp 647 14697 14709
intro 14710
+ 5 273
= 14712 142
spec 3647 273 2050
* 5 515
+ 17 14715
= 14716 1
spec 4205 273 4206
subst 14717 274 142 14163 14718
mp 14713 14714 14719
intro 14720
mp 3649 2050 14721
intro 14722
gen 14723
mp 277 14158 14724
intro 14725
dne 14726
intro 14727
gen 14728
gen 14729
gen 14730
gen 14731
mp 644 14711 14732
intro 14733
s 4688
* 14735 1
* 13452 17
s 14737
= 14736 14738
imp 14739 89
all 14740
imp 14741 89
imp 1755 14742
all 14743
imp 14744 89
all 14745
imp 219 455
imp 332 14747
all 14748
* 6 599
s 14750
* 14751 1
* 12084 17
s 14753
= 14752 14754
imp 14755 89
all 14756
imp 14757 89
imp 510 14758
all 14759
imp 14760 89
all 14761
imp 14762 89
imp 14749 14763
imp 447 14764
spec 529 17 2050
spec 14765 5 14766
mp 580 14767 2050
mp 587 14768 2050
+ 13457 127
= 5 14770
imp 14771 89
all 14772
imp 14773 89
imp 14774 89
imp 14021 14775
imp 14776 89
imp 786 13116
imp 770 14778
all 14779
all 14780
imp 14781 89
imp 14777 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
s 14160
* 514 282
+ 14789 17
* 14788 14790
+ 282 14791
= 14792 549
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 547 14797
imp 14798 89
* 13479 127
s 14800
* 13478 606
+ 14802 142
* 14801 14803
+ 606 14804
= 14805 608
imp 14806 89
all 14807
imp 14808 89
imp 14809 89
imp 605 14810
imp 14811 89
imp 615 14812
imp 598 14813
all 14814
all 14815
imp 14816 89
imp 14799 14817
imp 14818 89
s 405
* 267 142
+ 14821 5
* 14820 14822
+ 142 14823
spec 14785 14824 2050
= 25 514
imp 14826 89
all 14827
imp 14828 89
spec 7675 267 7676
= 143 514
imp 14831 89
all 14832
imp 14833 89
imp 6398 136
imp 4597 14835
= 143 17
imp 14837 89
all 14838
imp 14839 89
imp 123 722
imp 14840 14841
all 14842
spec 140 5 2050
spec 14843 127 14844
spec 14836 267 14845
mp 3563 14846 2050
+ 11989 1
= 14848 514
imp 14849 89
all 14850
imp 14851 89
= 143 11989
imp 14853 89
all 14854
imp 14855 89
* 51 282
= 4598 14857
imp 14858 89
all 14859
imp 14860 89
+ 14857 1
= 14862 5
imp 14863 89
all 14864
imp 14865 89
imp 14866 6398
imp 14861 14867
= 4603 17
imp 14869 89
all 14870
imp 14871 89
imp 123 4607
imp 14872 14873
all 14874
spec 140 127 2050
spec 14875 8273 14876
spec 14868 267 14877
= 127 8273
spec 6420 8273 6421
= 1 11989
spec 56 127 2050
refl 8273
law 14883
subst 14881 8273 127 14882 14884
mp 14879 14880 14885
mp 14856 14878 14886
= 14862 655
imp 14888 89
all 14889
imp 14890 89
imp 6398 14891
imp 4549 14892
= 319 650
imp 14894 89
all 14895
imp 14896 89
+ 8213 1
= 14898 1042
imp 14899 89
all 14900
imp 14901 89
imp 123 14902
imp 14897 14903
all 14904
= 14898 163
imp 14906 89
all 14907
imp 14908 89
imp 123 14909
imp 580 14910
all 14911
all 14912
spec 172 51 2050
spec 14913 183 14914
spec 14905 127 14915
spec 14893 127 14916
spec 323 17 2050
mp 4545 14917 14918
spec 107 127 2050
mp 7928 14919 14920
mp 14852 14887 14921
mp 14834 14847 14922
mp 14829 14830 14923
mp 547 2050 14924
* 1 14822
+ 14926 142
* 14927 268
+ 14928 5
= 14824 14929
spec 14794 14927 2050
s 557
* 14932 14790
+ 282 14933
* 1 14790
+ 14935 282
* 14936 515
+ 14937 17
= 14934 14938
s 14022
* 13451 599
+ 14941 5
* 14940 14942
+ 599 14943
* 1 14942
+ 14945 599
* 14946 13452
+ 14947 5
= 14944 14948
all 14949
s 14045
* 13478 17
+ 14952 5
* 14951 14953
+ 17 14954
* 1 14953
+ 14956 17
* 14957 13479
+ 14958 5
= 14955 14959
all 14960
all 14961
spec 542 267 2050
spec 14962 142 14963
spec 14950 5 14964
spec 14939 1 14965
mp 14930 14931 14966
intro 14967
mp 14796 14925 14968
intro 14969
mp 14799 2050 14970
= 14100 14804
imp 14972 89
all 14973
imp 14974 89
* 12644 1
= 14976 5
imp 14977 89
all 14978
imp 14979 89
+ 777 5
= 14981 12681
imp 14982 89
all 14983
imp 14984 89
imp 14985 89
imp 12680 14986
imp 14987 89
imp 14980 14988
imp 12688 14989
+ 14941 127
* 14738 14991
= 184 12690
imp 14993 89
all 14994
imp 14995 89
+ 12695 17
= 810 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14996 15002
imp 15003 89
* 12690 1
= 15005 5
imp 15006 89
all 15007
imp 15008 89
+ 810 5
= 15010 14997
imp 15011 89
all 15012
imp 15013 89
imp 15014 89
imp 14996 15015
imp 15016 89
imp 15009 15017
imp 15004 15018
all 15019
= 184 13233
imp 15021 89
all 15022
imp 15023 89
+ 13238 17
= 2186 15025
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 15024 15030
imp 15031 89
* 13233 1
= 15033 5
imp 15034 89
all 15035
imp 15036 89
+ 2186 5
= 15038 15025
imp 15039 89
all 15040
imp 15041 89
imp 15042 89
imp 15024 15043
imp 15044 89
imp 15037 15045
imp 15032 15046
all 15047
all 15048
= 4664 549
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
imp 547 15054
imp 15055 89
+ 4664 5
= 15057 549
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 547 15062
imp 15063 89
imp 561 15064
imp 15056 15065
all 15066
all 15067
all 15068
spec 575 599 2050
spec 15069 282 15070
spec 15049 5 15071
spec 15020 1 15072
spec 14990 14992 15073
mp 615 15074 2050
= 14100 14801
imp 15076 89
all 15077
imp 15078 89
* 876 606
s 15080
* 15081 142
s 15082
= 14976 15083
imp 15084 89
all 15085
imp 15086 89
* 15083 5
= 14976 15088
imp 15089 89
all 15090
imp 15091 89
imp 15087 15092
= 15005 17
imp 15094 89
all 15095
imp 15096 89
= 15005 69
imp 15098 89
all 15099
imp 15100 89
imp 15097 15101
all 15102
spec 352 14735 2050
spec 15103 14738 15104
spec 15093 14991 15105
* 6 606
s 15107
* 15108 1
= 15109 15083
imp 15110 89
all 15111
imp 15112 89
imp 4134 15113
spec 15114 5 2050
mp 598 15115 2050
mp 15079 15106 15116
mp 14975 15075 15117
intro 15118
intro 15119
gen 15120
gen 15121
mp 14816 14971 15122
intro 15123
mp 14819 14825 15124
intro 15125
mp 14787 2050 15126
intro 15127
gen 15128
mp 14746 14769 15129
intro 15130
dne 15131
intro 15132
intro 15133
intro 15134
gen 15135
gen 15136
gen 15137
gen 15138
mp 639 14734 15139
intro 15140
mp 547 2050 2050
intro 15142
intro 15143
mp 555 2050 15144
intro 15145
dne 15146
mp 547 2050 15147
mp 553 2050 2050
intro 15149
intro 15150
mp 555 2050 15151
intro 15152
dne 15153
+ 599 17
= 15155 14770
imp 15156 89
all 15157
imp 15158 89
= 14022 17
imp 15160 89
all 15161
+ 606 127
+ 13484 142
= 15163 15164
imp 15165 89
all 15166
imp 15167 89
* 8 13452
+ 15169 127
= 15155 15170
spec 15166 8 2050
* 18 13479
+ 15173 142
= 5833 15174
* 5 13452
+ 15176 127
refl 599
law 15178
subst 2598 599 15177 2050 15179
* 17 13479
+ 15181 142
+ 15182 1
= 15183 15174
* 13479 5
= 1 15185
refl 14022
law 15187
subst 15186 14022 17 2050 15188
subst 1573 17 14022 15189 4944
+ 15182 15185
= 15191 1
* 1 3105
* 5 3105
+ 283 127
+ 15194 15195
+ 5 15196
+ 2510 15197
+ 15193 15198
+ 1 15199
= 1 15174
= 15174 1
+ 15194 283
+ 5 15203
+ 2510 15204
+ 15193 15205
+ 1 15206
+ 15207 127
* 5 3167
* 17 3167
+ 15210 5412
+ 17 15211
+ 949 15212
+ 15209 15213
+ 5 15214
+ 15215 142
= 15216 1
+ 15206 127
+ 1 15218
+ 15214 142
+ 5 15220
= 15221 8
= 15220 1
+ 15205 127
+ 15193 15224
+ 15213 142
+ 15209 15226
+ 15209 1
= 15227 15228
= 15226 1
+ 15204 127
+ 2510 15231
+ 15212 142
+ 949 15233
+ 949 1
= 15234 15235
= 15233 1
+ 15203 127
+ 5 15238
+ 15211 142
+ 17 15240
= 15241 25
+ 15211 1
+ 5412 1
+ 15210 15244
= 15243 15245
* 599 606
* 127 15247
+ 15248 5
+ 15249 1
+ 15248 8
= 15250 15251
all 15252
spec 23 15194 2050
spec 15253 283 15254
spec 15246 127 15255
refl 15239
law 15257
subst 15242 15238 15196 15256 15258
+ 15212 1
+ 17 15243
= 15260 15261
+ 127 8
= 174 15263
all 15264
spec 23 5 2050
spec 15265 15203 15266
spec 15262 127 15267
subst 15237 15239 15197 15259 15268
refl 15232
law 15270
subst 15236 15231 15197 15269 15271
+ 15213 1
+ 949 15260
= 15273 15274
+ 5552 5
+ 15276 1
+ 5552 8
= 15277 15278
all 15279
spec 23 2510 2050
spec 15280 15204 15281
spec 15275 127 15282
subst 15230 15232 15198 15272 15283
refl 15225
law 15285
subst 15229 15224 15198 15284 15286
+ 15214 1
+ 15209 15273
= 15288 15289
* 17 15247
+ 15291 5
+ 15292 1
+ 15291 8
= 15293 15294
all 15295
spec 23 15193 2050
spec 15296 15205 15297
spec 15290 127 15298
subst 15223 15225 15199 15287 15299
refl 15219
law 15301
subst 15222 15218 15199 15300 15302
+ 15215 1
+ 5 15288
= 15304 15305
spec 23 1 2050
spec 22 15206 15307
spec 15306 127 15308
subst 15217 15219 15200 15303 15309
= 15174 4731
= 15173 1
+ 3105 282
+ 51 15313
* 13 15314
+ 3167 599
+ 51 15316
* 6245 15317
= 15318 1
+ 15193 2510
+ 1 15320
+ 15321 15204
+ 15209 949
+ 5 15323
+ 15324 15212
= 15325 1
+ 15320 15204
+ 1 15327
+ 15323 15212
+ 5 15329
= 15330 8
+ 15323 1
+ 15209 15235
= 15332 15333
spec 15296 2510 15297
spec 15334 15204 15335
refl 15328
law 15337
subst 15331 15327 15206 15336 15338
+ 15324 1
+ 5 15332
= 15340 15341
spec 22 15320 15307
spec 15342 15204 15343
subst 15326 15328 15207 15339 15344
* 1 15314
* 5 15314
+ 15346 15347
* 5 15317
* 17 15317
+ 15349 15350
= 15351 1
+ 15321 15347
+ 15324 15350
= 15354 15340
= 15350 1
* 5 15313
+ 8901 15357
* 17 15316
+ 2873 15359
= 15360 1
+ 5 15357
+ 17 15359
= 15363 25
+ 3167 1
* 17 15365
+ 15210 70
= 15366 15367
* 127 8
+ 163 341
= 15369 15370
all 15371
spec 74 5 2050
spec 15372 3105 15373
spec 15368 282 15374
refl 15362
law 15376
subst 15364 15357 15203 15375 15377
+ 1 15359
= 15360 15379
refl 15358
law 15381
subst 15380 8901 5 7750 15382
subst 15361 15362 15204 15378 15383
* 17 319
+ 2873 70
= 15385 15386
spec 15372 51 15373
spec 15387 15313 15388
subst 15356 15358 15204 15384 15389
refl 15353
law 15391
subst 15355 15347 15204 15390 15392
+ 1 15350
= 15351 15394
= 15349 1
* 1 15313
+ 52 15397
* 5 15316
+ 8901 15399
= 15400 1
+ 1 15397
+ 5 15399
= 15403 8
* 5 15365
+ 15209 59
= 15405 15406
spec 73 3105 8912
spec 15407 282 15408
refl 15402
law 15410
subst 15404 15397 15320 15409 15411
+ 1 15399
= 15400 15413
refl 15398
law 15415
subst 15414 52 1 8905 15416
subst 15401 15402 15321 15412 15417
spec 8911 15313 8913
subst 15396 15398 15321 15418 15419
refl 15348
law 15421
subst 15395 15346 15321 15420 15422
subst 15352 15353 15322 15393 15423
* 6245 1
+ 59 70
= 15425 15426
spec 80 1 2050
spec 79 5 15428
spec 15427 15314 15429
subst 15319 15348 15322 15424 15430
subst 15319 15322 15207 15345 15431
* 13 13452
* 6245 13479
= 15434 15425
= 13479 1
+ 15313 51
+ 15316 51
= 15438 1
+ 51 282
+ 3105 15440
+ 3167 319
+ 51 15365
= 15442 15443
+ 15247 8
+ 15247 1
+ 5 15446
= 15445 15447
all 15448
spec 34 3105 2050
spec 15449 51 15450
spec 15444 282 15451
+ 3105 10394
+ 599 51
+ 3167 15454
= 15455 15365
spec 5905 51 5906
refl 15453
law 15458
subst 15456 10394 15440 15457 15459
+ 15316 1
+ 3167 4603
= 15461 15462
+ 15247 5
+ 15464 1
= 15465 15445
all 15466
spec 23 3105 2050
spec 15467 282 15468
spec 15463 51 15469
subst 15439 15453 15441 15460 15470
subst 15439 15441 15314 15452 15471
s 15313
= 1 15438
+ 15313 0
s 15475
+ 15316 0
s 15477
= 15478 208
add0 15313
law 15480
refl 15476
law 15482
subst 15479 15475 15313 15481 15483
addS 15313 0
law 15485
subst 15439 15476 15473 15484 15486
refl 15437
law 15488
subst 15474 15437 15473 15487 15489
= 13479 208
= 13478 1
* 8548 282
* 15440 599
= 15494 1
+ 282 3105
spec 5905 3105 5906
+ 14857 3105
* 51 599
+ 15499 3167
+ 1 3167
= 15500 15501
spec 56 282 2050
refl 15498
law 15504
subst 15502 14857 282 15503 15505
* 15440 1
+ 55 1660
= 15507 15508
spec 7349 142 7350
spec 15509 282 15510
subst 15495 15498 15496 15506 15511
subst 15495 15496 15313 15497 15512
= 13478 5438
= 650 1
= 1 10394
= 10394 1
= 10007 208
add0 142
law 15519
refl 8582
law 15521
subst 15518 8581 142 15520 15522
addS 142 0
law 15524
subst 15517 8582 648 15523 15525
refl 8577
law 15527
subst 15516 8577 648 15526 15528
subst 15515 8577 8548 10397 15529
refl 13451
law 15531
subst 15514 648 8548 15530 15532
subst 15492 15493 15313 15513 15533
refl 13452
law 15535
subst 15491 13451 15313 15534 15536
subst 15436 15473 15437 15490 15537
subst 15436 15437 15314 15472 15538
refl 15433
law 15540
subst 15435 13452 15314 15539 15541
= 15173 13484
refl 15169
law 15544
subst 15543 8 13 6267 15545
subst 15312 15433 15315 15542 15546
subst 15312 15315 15207 15432 15547
refl 15170
law 15549
subst 15311 15169 15207 15548 15550
subst 15202 15208 15200 15310 15551
subst 15201 15170 15200 15552 15550
+ 15197 15321
+ 5412 142
+ 15210 15555
+ 17 15556
+ 15557 15324
= 15558 1
+ 2510 15196
+ 15193 15560
+ 1 15561
+ 5 15562
+ 949 15556
+ 15209 15564
+ 5 15565
+ 17 15566
= 15567 1
+ 5 15561
+ 1 15569
+ 17 15565
+ 5 15571
= 15572 8
= 15571 1
+ 5 15560
+ 15193 15575
+ 17 15564
+ 15209 15577
= 15578 15228
+ 17 15235
+ 949 25
= 15580 15581
+ 5 128
= 15263 15583
all 15584
spec 34 5 2050
spec 15585 2510 15586
spec 15582 15196 15587
refl 15576
law 15589
subst 15579 15575 15198 15588 15590
+ 17 15228
+ 15209 25
= 15592 15593
spec 15585 15193 15586
spec 15594 15560 15595
subst 15574 15576 15199 15591 15596
refl 15570
law 15598
subst 15573 15569 15199 15597 15599
spec 15585 1 15586
spec 32 15561 15601
subst 15568 15570 15200 15600 15602
+ 15196 15321
+ 5 15604
+ 15556 15324
+ 17 15606
= 15607 25
= 15606 1
+ 2510 15195
+ 15193 15610
+ 1 15611
+ 15194 15612
+ 949 15555
+ 15209 15614
+ 5 15615
+ 15210 15616
= 15617 1
+ 15194 15611
+ 1 15619
+ 15210 15615
+ 5 15621
= 15622 8
= 15621 1
+ 15194 15610
+ 15193 15625
+ 15210 15614
+ 15209 15627
= 15628 15228
+ 15210 15235
+ 15210 1
+ 949 15631
= 15630 15632
+ 15248 1
+ 5 15634
= 15251 15635
all 15636
spec 34 15194 2050
spec 15637 2510 15638
spec 15633 15195 15639
refl 15626
law 15641
subst 15629 15625 15560 15640 15642
+ 15210 15228
+ 15209 15631
= 15644 15645
spec 15637 15193 15638
spec 15646 15610 15647
subst 15624 15626 15561 15643 15648
refl 15620
law 15650
subst 15623 15619 15561 15649 15651
+ 15210 8
+ 5 15631
= 15653 15654
spec 15637 1 15638
spec 15655 15611 15656
subst 15618 15620 15562 15652 15657
+ 15195 15321
+ 15194 15659
+ 15555 15324
+ 15210 15661
= 15662 15631
= 15661 1
+ 2510 127
+ 15193 15665
+ 1 15666
+ 283 15667
+ 949 142
+ 15209 15669
+ 5 15670
+ 5412 15671
= 15672 1
+ 283 15666
+ 1 15674
+ 5412 15670
+ 5 15676
= 15677 8
= 15676 1
+ 283 15665
+ 15193 15680
+ 5412 15669
+ 15209 15682
= 15683 15228
+ 5412 15235
+ 949 15244
= 15685 15686
+ 5480 8
+ 5480 1
+ 5 15689
= 15688 15690
all 15691
spec 34 283 2050
spec 15692 2510 15693
spec 15687 127 15694
refl 15681
law 15696
subst 15684 15680 15610 15695 15697
+ 5412 15228
+ 15209 15244
= 15699 15700
spec 15692 15193 15693
spec 15701 15665 15702
subst 15679 15681 15611 15698 15703
refl 15675
law 15705
subst 15678 15674 15611 15704 15706
+ 5412 8
+ 5 15244
= 15708 15709
spec 15692 1 15693
spec 15710 15666 15711
subst 15673 15675 15612 15707 15712
+ 127 15321
+ 283 15714
+ 142 15324
+ 5412 15716
= 15717 15244
= 15716 1
+ 127 15320
+ 1 15720
+ 142 15323
+ 5 15722
= 15723 8
= 15722 1
+ 127 2510
+ 15193 15726
+ 142 949
+ 15209 15728
= 15729 15228
spec 5420 2510 5421
refl 15727
law 15732
subst 15730 15726 15665 15731 15733
+ 142 15228
+ 15209 143
= 15735 15736
+ 282 8
+ 5 4598
= 15738 15739
all 15740
spec 34 127 2050
spec 15741 15193 15742
spec 15737 2510 15743
subst 15725 15727 15666 15734 15744
refl 15721
law 15746
subst 15724 15720 15666 15745 15747
spec 15741 1 15742
spec 10388 15320 15749
subst 15719 15721 15667 15748 15750
refl 15715
law 15752
subst 15718 15714 15667 15751 15753
+ 15555 1
+ 5412 143
= 15755 15756
+ 5480 5
+ 15758 1
= 15759 15688
all 15760
spec 23 283 2050
spec 15761 127 15762
spec 15757 15321 15763
subst 15664 15715 15668 15754 15764
subst 15664 15668 15612 15713 15765
refl 15660
law 15767
subst 15663 15659 15612 15766 15768
+ 15556 1
+ 15210 15755
= 15770 15771
spec 15253 15195 15254
spec 15772 15321 15773
subst 15609 15660 15613 15769 15774
subst 15609 15613 15562 15658 15775
refl 15605
law 15777
subst 15608 15604 15562 15776 15778
+ 15557 1
+ 17 15770
= 15780 15781
spec 15265 15196 15266
spec 15782 15321 15783
subst 15559 15605 15563 15779 15784
subst 15559 15563 15200 15603 15785
+ 15197 14022
+ 15557 15185
= 15788 15780
= 15185 1
* 15314 1
* 15317 5
= 15792 1
* 15313 1
+ 55 15794
* 15316 5
+ 248 15796
= 15797 1
+ 1 15794
+ 5 15796
= 15800 8
= 15796 1
+ 3392 1660
* 3167 5
+ 15804 3181
= 15805 1
+ 15193 1660
+ 15209 3181
= 15808 15228
= 2569 5438
spec 66 282 2050
spec 15810 1 15811
refl 15807
law 15813
subst 15809 1660 2510 15812 15814
= 15805 6570
= 15804 1
* 142 2510
* 282 949
= 15819 1
* 2487 282
* 283 1
* 5 1660
= 15822 15823
spec 85 142 3462
spec 15824 282 15825
* 1693 282
* 1658 599
= 15828 5438
spec 3341 1 3342
refl 15827
law 15831
subst 15829 1693 2487 15830 15832
= 1 15828
spec 11634 1 11635
spec 3377 282 15835
subst 15834 15827 15818 15836 15832
subst 15820 15827 15821 15833 15837
subst 15820 15821 15193 15826 15838
* 282 3181
= 15840 1660
refl 3393
law 15842
subst 15841 1660 2510 15812 15843
* 3167 1
* 282 2569
= 15845 15846
spec 11634 282 11635
spec 15847 1 15848
subst 15817 3393 15818 15844 15849
subst 15817 15818 15193 15839 15850
refl 15803
law 15852
subst 15816 3392 15193 15851 15853
subst 15806 15807 15320 15815 15854
* 15316 1
+ 15845 2569
= 15856 15857
* 15464 1
* 15247 1
+ 15860 59
= 15859 15861
all 15862
spec 80 3105 2050
spec 15863 282 15864
spec 15858 1 15865
subst 15802 15803 15320 15855 15866
refl 15799
law 15868
subst 15801 15794 15320 15867 15869
+ 1 15796
= 15797 15871
refl 15795
law 15873
subst 15872 55 1 8256 15874
subst 15798 15799 15321 15870 15875
* 15317 1
+ 55 15856
= 15877 15878
spec 7349 15313 7350
spec 15879 1 15880
subst 15793 15795 15321 15876 15881
= 15185 64
subst 15883 13452 15314 15539 15188
subst 15790 15791 15321 15882 15884
refl 15787
law 15886
subst 15789 14022 15321 15885 15887
+ 1 15185
= 15191 15889
= 15182 1
= 15182 4731
= 15181 1
= 15181 70
refl 15176
law 15895
subst 15894 13452 15314 15539 15896
subst 15893 15347 15204 15390 15897
refl 15177
law 15899
subst 15892 15176 15204 15898 15900
subst 15891 15231 15197 15269 15901
+ 15177 14022
refl 15903
law 15904
subst 15890 15177 15197 15902 15905
subst 15192 15787 15554 15888 15906
subst 15192 15554 15200 15786 15907
subst 15192 15200 15170 15553 15908
subst 15184 14022 17 15190 15909
subst 15175 15177 599 15180 15910
mp 15171 15172 15911
intro 15912
mp 15168 2050 15913
intro 15914
gen 15915
mp 15162 2050 15916
intro 15917
dne 15918
mp 15159 2050 15919
intro 15920
gen 15921
mp 552 15154 15922
intro 15923
dne 15924
mp 566 15148 15925
intro 15926
intro 15927
intro 15928
gen 15929
gen 15930
gen 15931
gen 15932
gen 15933
mp 576 15141 15934
intro 15935
* 753 1788
+ 127 15937
= 15938 1
* 1 3063
* 17 7764
* 1 15941
+ 17 1928
+ 5 15943
+ 15942 15944
+ 3445 15945
+ 15940 15946
+ 64 15947
* 5 1788
+ 15949 127
* 15950 648
+ 15951 17
= 1 15952
= 15952 1
+ 15942 15943
+ 3445 15955
+ 15940 15956
+ 64 15957
+ 15958 5
* 5 1923
* 127 7812
* 5 15961
+ 127 2810
+ 15962 15963
+ 3345 15964
+ 15960 15965
+ 2838 15966
+ 15967 17
= 15968 1
+ 15957 5
+ 64 15970
+ 15966 17
+ 2838 15972
+ 2838 1
= 15973 15974
= 15972 1
+ 15956 5
+ 15940 15977
+ 15965 17
+ 15960 15979
+ 15960 1
= 15980 15981
= 15979 1
+ 15955 5
+ 3445 15984
+ 15964 17
+ 3345 15986
+ 3345 1
= 15987 15988
= 15986 1
+ 15943 5
+ 15942 15991
+ 15963 17
+ 15962 15993
+ 15962 1
= 15994 15995
= 15993 1
+ 5 1928
+ 17 15998
+ 127 25
+ 17 128
= 16000 16001
spec 10389 5 10390
spec 16002 1928 16003
+ 1928 5
+ 17 16005
+ 2810 17
+ 127 16007
= 16008 128
+ 2810 1
+ 1 2810
= 16010 16011
spec 15 1928 2050
spec 16012 5 16013
refl 16006
law 16015
subst 16009 16005 15998 16014 16016
+ 15963 1
+ 127 16010
= 16018 16019
spec 10405 1928 10406
spec 16020 5 16021
subst 15997 16006 15999 16017 16022
subst 15997 15999 15944 16004 16023
refl 15992
law 16025
subst 15996 15991 15944 16024 16026
+ 15964 1
+ 15962 16018
= 16028 16029
* 142 7909
* 17 16031
+ 16032 5
+ 16033 1
+ 16032 8
= 16034 16035
all 16036
spec 23 15942 2050
spec 16037 15943 16038
spec 16030 5 16039
subst 15990 15992 15945 16027 16040
refl 15985
law 16042
subst 15989 15984 15945 16041 16043
+ 15965 1
+ 3345 16028
= 16045 16046
* 17 3105
+ 16048 5
+ 16049 1
+ 16048 8
= 16050 16051
all 16052
spec 23 3445 2050
spec 16053 15955 16054
spec 16047 5 16055
subst 15983 15985 15946 16044 16056
refl 15978
law 16058
subst 15982 15977 15946 16057 16059
+ 15966 1
+ 15960 16045
= 16061 16062
* 17 884
+ 16064 5
+ 16065 1
+ 16064 8
= 16066 16067
all 16068
spec 23 15940 2050
spec 16069 15956 16070
spec 16063 5 16071
subst 15976 15978 15947 16060 16072
refl 15971
law 16074
subst 15975 15970 15947 16073 16075
+ 15967 1
+ 2838 16061
= 16077 16078
+ 16005 1
+ 1928 8
= 16080 16081
all 16082
spec 23 64 2050
spec 16083 15957 16084
spec 16079 5 16085
subst 15969 15971 15948 16076 16086
= 15952 42
= 15951 1
+ 3445 17
+ 64 16090
* 16091 8546
+ 3345 127
+ 2838 16093
* 16094 8548
= 16095 1
+ 64 15940
+ 16097 15956
+ 2838 15960
+ 16099 1
+ 2838 15981
= 16100 16101
spec 16083 15940 16084
spec 16102 15956 16103
* 64 8546
* 16090 8546
+ 16105 16106
* 2838 8548
* 16093 8548
+ 16108 16109
= 16110 1
+ 16097 16106
+ 16099 16109
= 16113 16100
= 16109 1
+ 3445 15942
+ 16116 15943
+ 3345 15962
+ 16118 1
+ 3345 15995
= 16119 16120
spec 16053 15942 16054
spec 16121 15943 16122
* 3445 8546
* 17 8546
+ 16124 16125
* 3345 8548
* 127 8548
+ 16127 16128
= 16129 1
+ 16116 16125
+ 16118 16128
= 16132 16119
= 16128 1
+ 2873 1928
* 127 51
+ 16136 2810
= 16137 16011
refl 16135
law 16139
subst 16138 2873 17 2874 16140
* 127 319
+ 16136 341
= 16142 16143
* 142 8
+ 1691 1693
= 16145 16146
all 16147
spec 74 17 2050
spec 16148 51 16149
spec 16144 127 16150
subst 16134 16135 15943 16141 16151
refl 16131
law 16153
subst 16133 16125 15943 16152 16154
+ 1 16128
= 16129 16156
= 16127 1
* 3445 51
* 3445 127
+ 16159 16160
* 3345 51
* 3345 142
+ 16162 16163
= 16164 1
+ 3445 16160
+ 3345 16163
= 16167 15988
= 16163 1
* 1928 127
* 1 16170
* 2810 142
* 5 16172
= 16173 59
spec 3514 127 3515
refl 16171
law 16176
subst 16174 16170 15941 16175 16177
* 3345 1
* 5 3512
= 16179 16180
spec 85 1928 3462
spec 16181 127 16182
subst 16169 16171 15942 16178 16183
refl 16166
law 16185
subst 16168 16160 15942 16184 16186
+ 1 16163
= 16164 16188
spec 53 3445 2050
refl 16161
law 16191
subst 16189 16159 3445 16190 16192
subst 16165 16166 16116 16187 16193
* 3345 319
+ 16162 16179
= 16195 16196
* 16048 8
* 16048 5
* 16048 1
+ 16199 16200
= 16198 16201
all 16202
spec 74 3445 2050
spec 16203 51 16204
spec 16197 127 16205
subst 16158 16161 16116 16194 16206
refl 16126
law 16208
subst 16157 16124 16116 16207 16209
subst 16130 16131 16117 16155 16210
* 16093 1
+ 16179 341
= 16212 16213
* 16049 1
+ 16200 59
= 16215 16216
all 16217
spec 80 3445 2050
spec 16218 17 16219
spec 16214 8546 16220
subst 16115 16126 16117 16211 16221
subst 16115 16117 15956 16123 16222
refl 16112
law 16224
subst 16114 16106 15956 16223 16225
+ 1 16109
= 16110 16227
= 16108 1
* 64 51
* 64 127
+ 16230 16231
* 2838 51
* 2838 142
+ 16233 16234
= 16235 1
+ 64 16231
+ 2838 16234
= 16238 15974
* 2838 1
* 5 70
= 16240 16241
spec 85 5 3462
spec 16242 127 16243
refl 16237
law 16245
subst 16239 16231 15940 16244 16246
+ 1 16234
= 16235 16248
spec 53 64 2050
refl 16232
law 16251
subst 16249 16230 64 16250 16252
subst 16236 16237 16097 16247 16253
* 2838 319
+ 16233 16240
= 16255 16256
* 1928 8
* 1928 5
+ 16259 3484
= 16258 16260
all 16261
spec 74 64 2050
spec 16262 51 16263
spec 16257 127 16264
subst 16229 16232 16097 16254 16265
refl 16107
law 16267
subst 16228 16105 16097 16266 16268
subst 16111 16112 16098 16226 16269
* 16094 1
+ 16240 16212
= 16271 16272
* 16005 1
+ 3484 59
= 16274 16275
all 16276
spec 80 64 2050
spec 16277 16090 16278
spec 16273 8546 16279
subst 16096 16107 16098 16270 16280
subst 16096 16098 15958 16104 16281
* 16091 386
* 16094 648
= 16284 16271
refl 16283
law 16286
subst 16285 386 8546 8593 16287
* 1 648
= 15951 16289
= 15950 1
+ 64 3445
+ 16292 17
+ 2838 3345
+ 16294 1
+ 2838 15988
= 16295 16296
spec 16083 3445 16084
spec 16297 17 16298
= 15950 5833
= 15949 1
* 1 15998
* 5 25
+ 2838 59
= 16303 16304
spec 73 5 8912
spec 16305 1928 16306
= 15949 59
= 1788 1
= 1788 42
refl 532
law 16311
subst 16310 436 1928 3454 16312
subst 16309 16005 15998 16014 16313
refl 535
law 16315
subst 16308 532 15998 16314 16316
subst 16301 16302 16292 16307 16317
refl 536
law 16319
subst 16300 535 16292 16318 16320
subst 16291 16293 16091 16299 16321
refl 537
law 16323
subst 16290 536 16091 16322 16324
subst 16089 16283 16092 16288 16325
subst 16089 16092 15958 16282 16326
refl 538
law 16328
subst 16088 537 15958 16327 16329
subst 15954 15959 15948 16087 16330
subst 15953 538 15948 16331 16329
+ 15942 15998
+ 3445 16333
+ 15940 16334
+ 64 16335
+ 17 16336
+ 17 2810
+ 15962 16338
+ 3345 16339
+ 15960 16340
+ 2838 16341
+ 127 16342
= 16343 1
+ 17 16335
+ 64 16345
+ 127 16341
+ 2838 16347
= 16348 15974
= 16347 1
+ 17 16334
+ 15940 16351
+ 127 16340
+ 15960 16353
= 16354 15981
= 16353 1
+ 17 16333
+ 3445 16357
+ 127 16339
+ 3345 16359
= 16360 15988
= 16359 1
+ 15942 15999
+ 127 16338
+ 15962 16364
= 16365 15995
refl 16363
law 16367
subst 16366 15999 15944 16004 16368
+ 127 15995
+ 15962 128
= 16370 16371
spec 10389 15942 10390
spec 16372 15998 16373
subst 16362 16363 15945 16369 16374
refl 16358
law 16376
subst 16361 16357 15945 16375 16377
+ 127 15988
+ 3345 128
= 16379 16380
spec 10389 3445 10390
spec 16381 16333 16382
subst 16356 16358 15946 16378 16383
refl 16352
law 16385
subst 16355 16351 15946 16384 16386
+ 127 15981
+ 15960 128
= 16388 16389
spec 10389 15940 10390
spec 16390 16334 16391
subst 16350 16352 15947 16387 16392
refl 16346
law 16394
subst 16349 16345 15947 16393 16395
+ 127 15974
+ 2838 128
= 16397 16398
spec 10389 64 10390
spec 16399 16335 16400
subst 16344 16346 15948 16396 16401
= 15938 128
= 15937 1
+ 1 1069
+ 51 16405
* 16406 15998
+ 5 2533
+ 51 16408
* 16409 16338
= 16410 1
+ 15940 16116
+ 64 16412
+ 15998 16413
+ 15960 16118
+ 2838 16415
+ 16338 16416
= 16417 1
+ 15942 1928
+ 3445 16419
+ 15940 16420
+ 64 16421
+ 5 16422
+ 15962 2810
+ 3345 16424
+ 15960 16425
+ 2838 16426
+ 17 16427
= 16428 1
+ 5 16421
+ 64 16430
+ 17 16426
+ 2838 16432
= 16433 15974
= 16432 1
+ 5 16420
+ 15940 16436
+ 17 16425
+ 15960 16438
= 16439 15981
= 16438 1
+ 5 16419
+ 3445 16442
+ 17 16424
+ 3345 16444
= 16445 15988
+ 17 15995
+ 15962 25
= 16447 16448
spec 15585 15942 15586
spec 16449 1928 16450
refl 16443
law 16452
subst 16446 16442 16333 16451 16453
+ 17 15988
+ 3345 25
= 16455 16456
spec 15585 3445 15586
spec 16457 16419 16458
subst 16441 16443 16334 16454 16459
refl 16437
law 16461
subst 16440 16436 16334 16460 16462
+ 17 15981
+ 15960 25
= 16464 16465
spec 15585 15940 15586
spec 16466 16420 16467
subst 16435 16437 16335 16463 16468
refl 16431
law 16470
subst 16434 16430 16335 16469 16471
+ 17 15974
+ 2838 25
= 16473 16474
spec 15585 64 15586
spec 16475 16421 16476
subst 16429 16431 16336 16472 16477
+ 1928 16413
+ 5 16479
+ 2810 16416
+ 17 16481
= 16482 25
= 16481 1
+ 1928 16412
+ 64 16485
+ 2810 16415
+ 2838 16487
= 16488 15974
= 16487 1
+ 1928 16116
+ 15940 16491
+ 2810 16118
+ 15960 16493
= 16494 15981
= 16493 1
+ 1928 15942
+ 3445 16497
+ 2810 15962
+ 3345 16499
= 16500 15988
spec 16012 15942 16013
refl 16498
law 16503
subst 16501 16497 16419 16502 16504
+ 2810 15988
+ 3345 16010
= 16506 16507
+ 3105 8
+ 3105 1
+ 5 16510
= 16509 16511
all 16512
spec 34 1928 2050
spec 16513 3445 16514
spec 16508 15942 16515
subst 16496 16498 16420 16505 16516
refl 16492
law 16518
subst 16495 16491 16420 16517 16519
+ 2810 15981
+ 15960 16010
= 16521 16522
spec 16513 15940 16514
spec 16523 16116 16524
subst 16490 16492 16421 16520 16525
refl 16486
law 16527
subst 16489 16485 16421 16526 16528
+ 2810 15974
+ 2838 16010
= 16530 16531
spec 16513 64 16514
spec 16532 16412 16533
subst 16484 16486 16422 16529 16534
refl 16480
law 16536
subst 16483 16479 16422 16535 16537
+ 16338 1
+ 17 16010
= 16539 16540
spec 15265 1928 15266
spec 16541 16413 16542
subst 16418 16480 16423 16538 16543
subst 16418 16423 16336 16478 16544
* 51 15998
* 16405 15998
+ 16546 16547
* 51 16338
* 16408 16338
+ 16549 16550
= 16551 1
+ 15998 16547
+ 16338 16550
= 16554 16539
= 16550 1
+ 15940 15942
+ 16292 16557
+ 15960 15962
+ 16294 16559
= 16560 1
+ 3445 16557
+ 64 16562
+ 3345 16559
+ 2838 16564
= 16565 15974
+ 3345 15981
+ 15960 15988
= 16567 16568
+ 16048 1
+ 5 16570
= 16051 16571
all 16572
spec 34 3445 2050
spec 16573 15940 16574
spec 16569 15942 16575
refl 16563
law 16577
subst 16566 16562 16412 16576 16578
spec 16297 16557 16298
subst 16561 16563 16413 16579 16580
* 1069 15998
+ 16302 16582
* 5 16338
* 2533 16338
+ 16584 16585
= 16586 1
+ 16292 16582
+ 16294 16585
= 16589 16295
= 16585 1
* 1069 5
* 1069 1928
+ 16592 16593
* 2533 17
* 2533 2810
+ 16595 16596
= 16597 1
+ 15940 16593
+ 15960 16596
= 16600 15981
= 16596 1
* 127 1928
* 1 16603
* 142 2810
* 5 16605
= 16606 59
= 16605 1
* 436 127
* 1787 142
= 16610 2487
refl 16609
law 16612
subst 16611 436 1928 3454 16613
= 1 16610
* 142 341
= 3432 16616
spec 3378 17 3379
spec 16617 127 16618
subst 16615 16609 16603 16619 16613
subst 16608 16609 16170 16614 16620
subst 16608 16170 15941 16175 16621
refl 16604
law 16623
subst 16607 16603 15941 16622 16624
spec 3461 1928 3463
subst 16602 16604 15942 16625 16626
refl 16599
law 16628
subst 16601 16593 15942 16627 16629
+ 1 16596
= 16597 16631
= 16595 1
* 1 163
* 5 161
= 16635 59
refl 16634
law 16637
subst 16636 163 3063 3368 16638
spec 3461 5 3463
subst 16633 16634 15940 16639 16640
refl 16594
law 16642
subst 16632 16592 15940 16641 16643
subst 16598 16599 16557 16630 16644
* 2533 25
+ 16595 3459
= 16646 16647
* 1918 8
* 1918 5
* 1918 1
+ 16650 16651
= 16649 16652
all 16653
spec 74 1069 2050
spec 16654 5 16655
spec 16648 1928 16656
subst 16591 16594 16557 16645 16657
refl 16588
law 16659
subst 16590 16582 16557 16658 16660
+ 1 16585
= 16586 16662
refl 16583
law 16664
subst 16663 16302 16292 16307 16665
subst 16587 16588 16558 16661 16666
* 16408 1
+ 59 3459
= 16668 16669
spec 79 1069 15428
spec 16670 15998 16671
subst 16556 16583 16558 16667 16672
subst 16556 16558 16413 16581 16673
refl 16553
law 16675
subst 16555 16547 16413 16674 16676
+ 1 16550
= 16551 16678
= 16549 1
* 51 1928
+ 248 16681
* 51 2810
+ 8213 16683
= 16684 1
+ 5 16681
+ 17 16683
= 16687 25
spec 56 1928 2050
refl 16686
law 16690
subst 16688 16681 1928 16689 16691
+ 1 16683
= 16684 16693
refl 16682
law 16695
subst 16694 248 5 8562 16696
subst 16685 16686 15998 16692 16697
* 51 25
+ 8213 55
= 16699 16700
spec 7329 5 7330
spec 16701 1928 16702
subst 16680 16682 15998 16698 16703
refl 16548
law 16705
subst 16679 16546 15998 16704 16706
subst 16552 16553 16414 16677 16707
* 16409 1
+ 55 16668
= 16709 16710
spec 7349 16405 7350
spec 16711 15998 16712
subst 16411 16548 16414 16708 16713
subst 16411 16414 16336 16545 16714
* 16406 532
* 16409 1788
= 16717 16709
refl 16716
law 16719
subst 16718 532 15998 16314 16720
* 1 1788
= 15937 16722
= 753 1
+ 16405 51
+ 16408 51
= 16726 1
+ 51 1069
+ 1 16728
+ 5 319
= 16730 7297
spec 34 1 2050
spec 33 51 16732
spec 16731 1069 16733
+ 1069 51
+ 1 16735
+ 2533 51
+ 5 16737
= 16738 8
+ 2533 1
+ 1 2533
= 16740 16741
spec 15 1069 2050
spec 16742 51 16743
refl 16736
law 16745
subst 16739 16735 16728 16744 16746
+ 16408 1
+ 5 16740
= 16748 16749
spec 22 1069 15307
spec 16750 51 16751
subst 16727 16736 16729 16747 16752
subst 16727 16729 16406 16734 16753
s 16405
= 1 16726
+ 16405 0
s 16757
+ 16408 0
s 16759
= 16760 208
add0 16405
law 16762
refl 16758
law 16764
subst 16761 16757 16405 16763 16765
addS 16405 0
law 16767
subst 16727 16758 16755 16766 16768
refl 16725
law 16770
subst 16756 16725 16755 16769 16771
= 753 208
= 655 1
* 8546 1
* 8548 5
= 16776 1
+ 55 341
+ 248 1691
= 16779 1
+ 1 341
+ 5 1691
= 16782 8
refl 16781
law 16784
subst 16783 341 1069 3468 16785
+ 1 1691
= 16779 16787
refl 16778
law 16789
subst 16788 55 1 8256 16790
subst 16780 16781 16405 16786 16791
spec 8569 1 8570
subst 16777 16778 16405 16792 16793
= 655 64
refl 391
law 16796
subst 16795 386 8546 8593 16797
subst 16774 16775 16405 16794 16798
refl 531
law 16800
subst 16773 391 16405 16799 16801
subst 16724 16755 16725 16772 16802
subst 16724 16725 16406 16754 16803
refl 533
law 16805
subst 16723 531 16406 16804 16806
subst 16404 16716 16407 16721 16807
subst 16404 16407 16336 16715 16808
refl 534
law 16810
subst 16403 533 16336 16809 16811
subst 15939 16337 15948 16402 16812
subst 15939 15948 538 16332 16813
gen 16814
gen 16815
gen 16816
gen 16817
mp 543 15936 16818
intro 16819
imp 510 14742
all 16821
imp 16822 89
all 16823
imp 16824 89
imp 219 16825
all 16826
spec 16826 1 2050
mp 107 16828 8315
intro 16829
imp 390 14742
all 16831
imp 16832 89
all 16833
imp 16834 89
imp 466 16835
imp 16826 16836
all 16837
imp 7050 521
all 16839
imp 16840 89
all 16841
imp 16842 89
imp 112 16843
ind 16826
s 4621
* 16846 1
* 268 0
s 16848
= 16847 16849
imp 16850 89
all 16851
imp 16852 89
imp 7050 16853
all 16854
spec 16841 0 2050
mp 16855 16856 7065
intro 16857
intro 16858
mp 16844 16845 16859
spec 13981 5 13982
mp 117 16861 13984
mp 466 16862 2050
mp 219 2050 16863
* 13479 17
s 16865
= 14752 16866
imp 16867 89
all 16868
imp 16869 89
imp 3662 16870
all 16871
imp 16872 89
all 16873
imp 16874 89
* 471 5
= 16876 14940
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
all 16881
* 601 5
= 16883 14951
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 1755 16890
imp 7928 16891
imp 13477 16892
imp 2101 16893
imp 4611 2561
imp 332 16895
all 16896
* 772 5
s 14976
= 16898 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
all 16904
imp 16905 89
imp 466 16906
imp 3649 16907
imp 16897 16908
imp 2171 16909
all 16910
imp 451 2597
imp 332 16912
all 16913
* 805 5
* 12764 1
s 16916
= 16915 16917
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
imp 466 16924
imp 462 16925
imp 16914 16926
imp 3798 16927
all 16928
all 16929
spec 487 127 2050
spec 16930 17 16931
spec 16911 17 16932
spec 16894 5 16933
mp 447 16934 2050
mp 458 16935 2050
mp 3547 16936 7958
mp 827 16937 2050
* 15081 17
s 16939
= 15109 16940
imp 16941 89
all 16942
imp 16943 89
imp 6825 16944
all 16945
imp 16946 89
all 16947
imp 16948 89
= 7 876
imp 16950 89
all 16951
imp 16952 89
* 13736 1
* 13767 17
s 16955
= 16954 16956
imp 16957 89
all 16958
imp 16959 89
imp 16953 16960
all 16961
imp 16962 89
all 16963
imp 16964 89
* 142 16940
+ 16966 17
* 15081 16967
s 16968
= 15109 16969
imp 16970 89
all 16971
imp 16972 89
imp 6825 16973
all 16974
* 17 14940
+ 16976 1
spec 16963 16977 2050
* 805 1
= 16979 5
imp 16980 89
all 16981
imp 16982 89
s 15185
* 14801 16984
* 127 16984
+ 16986 5
* 13479 16987
s 16988
= 1 16969
* 15081 1
s 16991
* 142 16992
+ 16993 1
* 15081 16994
s 16995
* 15083 16992
= 16996 16997
* 13767 1
s 16999
* 5 17000
+ 17001 1
* 13767 17002
s 17003
* 13767 5
s 17005
* 17006 17000
= 17004 17007
all 17008
spec 498 13479 2050
spec 17009 127 17010
spec 16998 5 17011
refl 16989
law 17013
subst 16990 16989 16985 17012 17014
imp 2712 89
* 15083 16940
= 15109 17017
imp 17018 89
all 17019
imp 17020 89
* 13767 282
s 17022
= 16979 17023
imp 17024 89
all 17025
imp 17026 89
* 17023 5
= 16979 17028
imp 17029 89
all 17030
imp 17031 89
imp 17027 17032
= 15033 17
imp 17034 89
all 17035
imp 17036 89
= 15033 69
imp 17038 89
all 17039
imp 17040 89
imp 17037 17041
all 17042
* 208 599
s 17044
spec 352 17045 2050
spec 17043 14801 17046
spec 17033 16984 17047
= 16954 17023
imp 17049 89
all 17050
imp 17051 89
imp 4134 17052
spec 17053 1 2050
spec 224 142 9110
spec 354 142 3663
mp 6825 17056 2050
mp 12907 17055 17057
mp 17016 17058 2050
mp 1796 17054 17059
mp 15113 17048 17060
mp 17021 2050 17061
intro 17062
* 13767 127
s 17064
* 17023 17065
= 16954 17066
imp 17067 89
all 17068
imp 17069 89
subst 1284 1 142 2050 2338
* 876 777
s 17072
* 17073 1
= 17074 5
imp 17075 89
all 17076
imp 17077 89
* 16984 14801
= 1 17017
* 15083 1
* 1 15083
= 17081 17082
spec 66 14801 2050
spec 17083 16984 17084
refl 16985
law 17086
subst 17080 16985 17079 17085 17087
* 12734 1
= 17089 16940
imp 17090 89
all 17091
imp 17092 89
= 17074 17065
imp 17094 89
all 17095
imp 17096 89
* 17065 5
= 17074 17098
imp 17099 89
all 17100
imp 17101 89
imp 17097 17102
* 2137 810
s 17104
* 17105 1
= 17106 17
imp 17107 89
all 17108
imp 17109 89
= 17106 69
imp 17111 89
all 17112
imp 17113 89
imp 17110 17114
all 17115
spec 352 12705 2050
spec 17116 16984 17117
spec 17103 14801 17118
* 12705 17
= 17120 16984
spec 17091 17 2050
mp 17121 17122 2050
intro 17123
mp 17093 17119 17124
subst 17078 17079 16985 17088 17125
subst 17070 142 1 17071 17126
mp 17021 2050 17127
intro 17128
mp 17016 17063 17129
intro 17130
dne 17131
subst 16983 16985 16989 17015 17132
intro 17133
gen 17134
mp 16975 16978 17135
intro 17136
mp 16965 2050 17137
intro 17138
gen 17139
mp 16879 2050 17140
intro 17141
dne 17142
mp 16949 2050 17143
intro 17144
gen 17145
mp 16882 16938 17146
intro 17147
dne 17148
mp 16875 2050 17149
intro 17150
gen 17151
mp 16824 16864 17152
intro 17153
dne 17154
intro 17155
intro 17156
gen 17157
mp 16838 16860 17158
mp 16827 16830 17159
intro 17160
intro 17161
gen 17162
gen 17163
mp 530 16820 17164
intro 17165
* 17 8366
+ 17167 5
* 127 17168
s 17169
= 17170 1
* 5 1448
* 1 17172
+ 2750 2838
+ 17173 17174
+ 51 17175
s 436
* 17177 8366
= 1 17178
= 17178 1
+ 51 2838
+ 51 2750
* 17181 17182
+ 51 1928
* 17184 8400
= 17185 1
+ 17173 2838
+ 17182 17187
* 5 15941
+ 17189 1928
+ 8400 17190
= 17191 1
+ 2750 17187
+ 51 17193
+ 3063 17190
+ 51 17195
= 17196 319
+ 17189 1
+ 3063 17198
+ 3063 1
+ 17189 17200
= 17199 17201
+ 1923 8
+ 5 8404
= 17203 17204
all 17205
spec 34 2750 2050
spec 17206 17173 17207
spec 17202 2838 17208
refl 17194
law 17210
subst 17197 17193 17175 17209 17211
+ 8400 1
+ 51 17200
= 17213 17214
spec 7299 2750 7300
spec 17215 17187 17216
subst 17192 17194 17176 17212 17217
* 51 17182
* 2838 17182
+ 17219 17220
* 51 8400
* 1928 8400
+ 17222 17223
= 17224 1
+ 17182 17220
+ 8400 17223
= 17227 17213
= 17223 1
+ 2838 17173
+ 1928 1
+ 1 1928
= 17231 17232
spec 15 2838 2050
spec 17233 17173 17234
* 2838 2750
+ 16233 17236
* 1928 51
* 1928 3063
+ 17238 17239
= 17240 1
+ 2838 17236
+ 1928 17239
= 17243 17231
= 17239 1
* 1 1448
* 5 17246
* 5 7764
* 17 17248
= 17249 1
* 64 1448
spec 16242 1448 16243
* 59 1448
* 69 7764
* 1 7764
= 17254 17255
refl 17253
law 17257
subst 17256 59 64 2753 17258
= 1 17254
spec 3360 1 3361
spec 84 1448 17261
subst 17260 17253 17247 17262 17258
subst 17250 17253 17251 17259 17263
subst 17250 17251 17173 17252 17264
* 17 2750
* 5 17266
* 127 3063
* 17 17268
= 17269 70
= 17268 1
* 2750 17
spec 3491 17 3492
* 70 17
* 163 127
= 17275 1069
refl 17274
law 17277
subst 17276 70 2750 2960 17278
= 1 17275
spec 3359 17 3502
subst 17280 17274 17266 17281 17278
subst 17271 17274 17272 17279 17282
subst 17271 17272 17246 17273 17283
refl 17267
law 17285
subst 17270 17266 17246 17284 17286
spec 5556 2750 5557
subst 17245 17267 17247 17287 17288
subst 17245 17247 17173 17265 17289
refl 17242
law 17291
subst 17244 17236 17173 17290 17292
+ 1 17239
= 17240 17294
spec 53 2838 2050
refl 17237
law 17297
subst 17295 16233 2838 17296 17298
subst 17241 17242 17230 17293 17299
* 1928 319
+ 17238 3484
= 17301 17302
* 2810 8
+ 3347 3512
= 17304 17305
all 17306
spec 74 2838 2050
spec 17307 51 17308
spec 17303 2750 17309
subst 17229 17237 17230 17300 17310
subst 17229 17230 17187 17235 17311
refl 17226
law 17313
subst 17228 17220 17187 17312 17314
+ 1 17223
= 17224 17316
= 17222 1
* 51 2750
+ 1339 17319
* 51 3063
+ 1339 17321
= 17322 1
+ 51 17319
+ 51 17321
= 17325 319
spec 56 2750 2050
refl 17324
law 17328
subst 17326 17319 2750 17327 17329
+ 1 17321
= 17322 17331
refl 17320
law 17333
subst 17332 1339 51 7313 17334
subst 17323 17324 17182 17330 17335
spec 7325 2750 7331
subst 17318 17320 17182 17336 17337
refl 17221
law 17339
subst 17317 17219 17182 17338 17340
subst 17225 17226 17188 17315 17341
* 17184 1
+ 55 3484
= 17343 17344
spec 7349 2838 7350
spec 17345 17182 17346
subst 17186 17221 17188 17342 17347
subst 17186 17188 17176 17218 17348
* 17181 489
* 17184 8366
= 17351 17343
= 8366 1
+ 2750 51
+ 1 3063
= 17200 17355
spec 15 2750 2050
spec 17356 51 17357
s 2750
= 1 8403
= 8403 1
+ 2750 0
s 17362
= 8420 208
add0 2750
law 17365
refl 17363
law 17367
subst 17364 17362 2750 17366 17368
addS 2750 0
law 17370
subst 17361 17363 17359 17369 17371
refl 17354
law 17373
subst 17360 17354 17359 17372 17374
= 8366 208
refl 489
law 17377
subst 17376 70 2750 2960 17378
subst 17353 17359 17354 17375 17379
subst 17353 17354 17182 17358 17380
refl 17350
law 17382
subst 17352 489 17182 17381 17383
* 1 8366
= 17178 17385
= 17177 1
+ 2838 51
spec 17233 51 17234
s 2838
+ 1928 51
= 1 17391
= 17391 1
+ 2838 0
s 17394
+ 1928 0
s 17396
= 17397 208
add0 2838
law 17399
refl 17395
law 17401
subst 17398 17394 2838 17400 17402
addS 2838 0
law 17404
subst 17393 17395 17390 17403 17405
refl 17388
law 17407
subst 17392 17388 17390 17406 17408
= 17177 208
refl 494
law 17411
subst 17410 69 2838 2841 17412
subst 17387 17390 17388 17409 17413
subst 17387 17388 17181 17389 17414
refl 495
law 17416
subst 17386 494 17181 17415 17417
subst 17180 17350 17183 17384 17418
subst 17180 17183 17176 17349 17419
subst 17179 495 17176 17420 17417
+ 17175 51
+ 3063 1928
+ 17189 17423
+ 17424 51
= 17425 1
+ 51 17174
+ 17173 17427
+ 17189 319
+ 51 17198
= 17429 17430
* 17 15961
+ 17432 8
+ 17432 1
+ 5 17434
= 17433 17435
all 17436
spec 34 17173 2050
spec 17437 51 17438
spec 17431 17174 17439
+ 17174 51
+ 17173 17441
+ 17423 51
+ 17189 17443
= 17444 17198
= 17443 1
+ 2750 17181
+ 3063 319
= 17448 17214
spec 17206 51 17207
spec 17449 2838 17450
+ 2750 17388
+ 3063 17391
= 17453 17200
refl 17452
law 17455
subst 17454 17388 17181 17389 17456
+ 17423 1
+ 3063 17231
= 17458 17459
+ 1923 5
+ 17461 1
= 17462 17203
all 17463
spec 23 2750 2050
spec 17464 2838 17465
spec 17460 51 17466
subst 17446 17452 17447 17457 17467
subst 17446 17447 17427 17451 17468
refl 17442
law 17470
subst 17445 17441 17427 17469 17471
+ 17424 1
+ 17189 17458
= 17473 17474
+ 17432 5
+ 17476 1
= 17477 17433
all 17478
spec 23 17173 2050
spec 17479 17174 17480
spec 17475 51 17481
subst 17426 17442 17428 17472 17482
subst 17426 17428 17176 17440 17483
s 17175
= 1 17425
+ 17175 0
s 17487
+ 17424 0
s 17489
= 17490 208
add0 17175
law 17492
refl 17488
law 17494
subst 17491 17487 17175 17493 17495
addS 17175 0
law 17497
subst 17426 17488 17485 17496 17498
refl 17422
law 17500
subst 17486 17422 17485 17499 17501
= 17170 208
= 17169 1
* 1 2838
+ 17505 5
+ 1 17506
* 17 17507
* 5 1928
+ 17509 17
+ 5 17510
* 127 17511
= 17512 1
* 17 17506
+ 70 17514
* 127 17510
+ 163 17516
= 17517 1
+ 2750 17514
+ 3063 17516
= 17520 17200
= 17516 1
* 17 17505
+ 17523 69
* 127 17509
+ 17525 436
= 17526 1
+ 17173 69
+ 17189 436
= 17529 17198
refl 17528
law 17531
subst 17530 69 2838 2841 17532
+ 1 436
= 17526 17534
= 17525 1
* 17 2838
* 1 17537
* 5 16603
= 17539 59
= 16603 1
* 2838 17
spec 5556 17 5557
* 69 17
= 16609 1069
refl 17544
law 17546
subst 17545 69 2838 2841 17547
= 1 16609
spec 5566 17 5567
subst 17549 17544 17537 17550 17547
subst 17541 17544 17542 17548 17551
subst 17541 17542 17172 17543 17552
refl 17538
law 17554
subst 17540 17537 17172 17553 17555
* 2750 2838
spec 3491 2838 3492
* 70 2838
* 163 1928
= 17560 3445
refl 17559
law 17562
subst 17561 70 2750 2960 17563
= 1 17560
spec 3359 2838 3502
subst 17565 17559 17523 17566 17563
subst 17536 17559 17557 17564 17567
subst 17536 17557 17538 17558 17568
subst 17536 17538 17173 17556 17569
refl 17524
law 17571
subst 17535 17523 17173 17570 17572
subst 17527 17528 17187 17533 17573
+ 17509 1
* 127 17575
+ 17525 341
= 17576 17577
spec 16148 17505 16149
spec 17578 5 17579
subst 17522 17524 17187 17574 17580
refl 17519
law 17582
subst 17521 17514 17187 17581 17583
+ 1 17516
= 17517 17585
refl 17515
law 17587
subst 17586 70 2750 2960 17588
subst 17518 17519 17193 17584 17589
spec 16148 1 16149
spec 15371 17506 17591
subst 17513 17515 17193 17590 17592
subst 17513 17193 17175 17209 17593
= 17169 341
= 17168 1
+ 17506 1
+ 17510 5
= 17598 1
+ 17505 13
+ 17509 8
+ 5 17575
= 17601 17602
* 17 2810
+ 17604 8
+ 17604 1
+ 5 17606
= 17605 17607
all 17608
spec 34 17505 2050
spec 17609 1 17610
spec 17603 5 17611
+ 17505 8
+ 17509 18
= 17614 17575
refl 17613
law 17616
subst 17615 8 13 6267 17617
+ 17510 1
+ 17509 25
= 17619 17620
+ 17604 5
+ 17622 1
= 17623 17605
all 17624
spec 23 17505 2050
spec 17625 5 17626
spec 17621 1 17627
subst 17599 17613 17600 17618 17628
subst 17599 17600 17507 17612 17629
= 17168 13
= 17167 1
* 5 17182
* 17 8400
= 17634 1
+ 5 17505
spec 4205 17505 4206
* 5 2750
+ 8901 17638
* 17 3063
+ 2873 17640
= 17641 1
+ 5 17638
+ 17 17640
= 17644 25
= 17640 1
* 64 17
spec 16242 17 16243
* 59 17
* 69 127
= 17650 1069
refl 17649
law 17652
subst 17651 59 64 2753 17653
= 1 17650
spec 84 17 17261
subst 17655 17649 17638 17656 17653
subst 17646 17649 17647 17654 17657
subst 17646 17647 17505 17648 17658
refl 17643
law 17660
subst 17645 17638 17505 17659 17661
+ 1 17640
= 17641 17663
refl 17639
law 17665
subst 17664 8901 5 7750 17666
subst 17642 17643 17636 17662 17667
spec 15387 2750 15388
subst 17635 17639 17636 17668 17669
subst 17635 17636 17506 17637 17670
= 17167 70
refl 490
law 17673
subst 17672 489 17182 17381 17674
subst 17632 17633 17506 17671 17675
refl 491
law 17677
subst 17631 490 17506 17676 17678
subst 17596 17597 17507 17630 17679
refl 492
law 17681
subst 17595 491 17507 17680 17682
subst 17504 17508 17175 17594 17683
refl 493
law 17685
subst 17503 492 17175 17684 17686
subst 17171 17485 17422 17502 17687
subst 17171 17422 17176 17484 17688
subst 17171 17176 495 17421 17689
gen 17690
gen 17691
gen 17692
mp 499 17166 17693
intro 17694
* 12084 5
* 12705 1
s 17697
= 17696 17698
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
all 17703
imp 17704 89
= 58 282
imp 17706 89
all 17707
spec 13476 208 2050
spec 323 1 2050
mp 323 17709 17710
spec 3670 127 3683
+ 208 5
= 17713 17
spec 508 5 2050
+ 6 17
= 17716 1
+ 51 13
+ 183 5
= 1 17719
= 17719 1
+ 10338 5
= 17722 1
+ 51 18
= 17724 319
refl 7297
law 17726
subst 17725 8 13 6267 17727
+ 10338 1
+ 51 25
= 17729 17730
spec 7299 5 7300
spec 17731 1 17732
subst 17723 7297 17718 17728 17733
= 17719 13
= 183 1
spec 4205 51 4206
= 1 10357
= 10357 1
= 10361 208
refl 8242
law 17741
subst 17740 5336 5 5338 17742
addS 5 0
law 17744
subst 17739 8242 6 17743 17745
refl 8238
law 17747
subst 17738 8238 6 17746 17748
subst 17736 8238 7295 17737 17749
refl 7
law 17751
subst 17735 6 7295 17750 17752
subst 17721 7296 17718 17734 17753
subst 17720 7 17718 17754 17752
+ 319 5
spec 7298 5 8888
= 17716 42
refl 17713
law 17759
subst 17758 208 319 8263 17760
subst 17717 17756 17718 17757 17761
subst 17717 17718 7 17755 17762
subst 17717 7 17 2050 17763
mp 17714 17715 17764
intro 17765
mp 510 17712 17766
mp 7831 17767 2050
mp 1755 17711 17768
* 13618 5
s 17089
= 17770 17771
imp 17772 89
all 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
* 12084 1
* 12083 12083
* 12083 17780
s 17781
= 17779 17782
imp 17783 89
all 17784
= 319 12083
imp 17786 89
all 17787
imp 17788 89
spec 434 467 2050
= 319 655
imp 17791 89
all 17792
imp 17793 89
imp 332 17794
imp 4549 17795
spec 339 183 2050
spec 17796 282 17797
mp 4545 17798 14918
mp 2171 17799 2050
mp 17789 17790 17800
* 650 777
s 17802
* 17803 5
s 17074
= 17804 17805
imp 17806 89
all 17807
imp 17808 89
imp 17809 89
all 17810
imp 17811 89
* 648 13617
* 8095 17813
+ 17814 5
* 13618 17815
= 17816 17771
imp 17817 89
all 17818
imp 17819 89
* 386 12083
* 4647 17821
+ 17822 1
spec 17810 17823 2050
* 12084 17823
* 12705 17822
s 17826
= 17825 17827
spec 17818 17822 2050
= 17816 1
* 12084 17822
+ 17831 17779
* 13618 17814
+ 17833 17770
= 17834 1
+ 17831 17782
* 13617 13617
* 13617 17837
s 17838
+ 17833 17839
= 17840 1
* 600 17822
s 17842
+ 17831 17843
* 12643 17814
s 17845
+ 17833 17846
= 17847 1
+ 12084 600
* 17849 17822
s 17850
+ 13618 12643
* 17852 17814
s 17853
* 1 17814
s 17855
= 17854 17856
= 1 12734
= 12734 1
+ 386 183
* 17860 599
s 17861
+ 648 386
* 17863 606
s 17864
= 17865 1
+ 12083 600
s 17867
= 1 17852
+ 13618 1
+ 13617 1
s 17871
= 17870 17872
spec 11 12083 2050
spec 17873 600 17874
refl 17849
law 17876
subst 17869 17849 17868 17875 17877
= 17865 208
* 17863 1
+ 658 391
= 17880 17881
+ 650 5
* 17883 1
+ 14201 59
= 17884 17885
all 17886
spec 80 386 2050
spec 17887 183 17888
spec 17882 599 17889
refl 17862
law 17891
subst 17879 17861 17867 17890 17892
subst 17866 17868 17849 17878 17893
s 5431
= 12734 17895
+ 386 17
s 17897
= 1 17863
addS 386 17
law 17900
refl 17860
law 17902
subst 17899 17860 17898 17901 17903
= 650 208
+ 648 127
= 1 17906
refl 17897
law 17908
subst 17907 17897 142 2050 17909
refl 648
law 17911
subst 17905 142 17897 17910 17912
subst 15515 17898 17860 17904 17913
refl 12705
law 17915
subst 17896 648 17860 17914 17916
subst 17859 17862 17849 17894 17917
subst 17858 12705 17849 17918 17916
refl 17851
law 17920
subst 17857 17849 12705 17919 17921
+ 17831 17842
s 17923
+ 17833 17845
s 17925
= 17926 208
= 1 17853
* 17852 1
* 13618 1
* 12643 1
+ 17930 17931
= 17929 17932
+ 17803 5
* 17934 1
* 17803 1
+ 17936 59
= 17935 17937
all 17938
spec 80 12084 2050
spec 17939 600 17940
spec 17933 17822 17941
refl 17850
law 17943
subst 17928 17850 17923 17942 17944
refl 17924
law 17946
subst 17927 17923 17850 17945 17947
addS 17831 17842
law 17949
subst 17848 17924 17851 17948 17950
subst 17848 17851 17827 17922 17951
+ 17833 208
= 17840 17953
= 1 17845
= 17845 1
* 183 4647
* 599 17821
* 17957 17958
* 606 17813
* 1 17960
= 17961 17838
* 386 8095
= 1 17963
= 17963 1
* 386 4633
* 648 8086
= 17967 658
refl 17966
law 17969
subst 17968 4633 599 2050 17970
+ 17509 3063
+ 2838 17972
+ 5 17973
= 1 17967
= 17967 1
+ 5 2838
* 8546 17977
* 8548 15943
= 17979 1
+ 17977 17972
+ 15943 1
+ 17 17231
= 17982 17983
spec 15265 2838 15266
spec 17984 17972 17985
* 51 17977
* 127 17977
+ 17987 17988
* 51 15943
* 142 15943
+ 17990 17991
= 17992 1
+ 17977 17988
+ 15943 17991
= 17995 17982
= 17991 1
+ 3063 17509
spec 8406 17509 8407
* 127 2838
+ 163 18000
* 142 1928
+ 161 18002
= 18003 1
+ 3063 18000
+ 1923 18002
= 18006 8404
= 18002 1
* 5 436
* 17 1787
= 18010 70
refl 18009
law 18012
subst 18011 436 1928 3454 18013
* 3063 17
spec 3356 17 3362
* 163 17
* 161 127
= 18018 1069
refl 18017
law 18020
subst 18019 163 3063 3368 18021
= 1 18018
spec 3374 17 3380
subst 18023 18017 18000 18024 18021
subst 18008 18017 18015 18022 18025
subst 18008 18015 18009 18016 18026
subst 18008 18009 17509 18014 18027
refl 18005
law 18029
subst 18007 18000 17509 18028 18030
+ 1 18002
= 18003 18032
refl 18001
law 18034
subst 18033 163 3063 3368 18035
subst 18004 18005 17998 18031 18036
* 142 25
+ 161 1693
= 18038 18039
* 282 8
+ 1658 1660
= 18041 18042
all 18043
spec 74 127 2050
spec 18044 5 18045
spec 18040 2838 18046
subst 17997 18001 17998 18037 18047
subst 17997 17998 17972 17999 18048
refl 17994
law 18050
subst 17996 17988 17972 18049 18051
+ 1 17991
= 17992 18053
= 17990 1
* 51 2838
+ 248 18056
+ 8213 16681
= 18058 1
+ 5 18056
+ 17 16681
= 18061 25
spec 56 2838 2050
refl 18060
law 18064
subst 18062 18056 2838 18063 18065
+ 1 16681
= 18058 18067
refl 18057
law 18069
subst 18068 248 5 8562 18070
subst 18059 18060 17977 18066 18071
spec 16701 2838 16702
subst 18055 18057 17977 18072 18073
refl 17989
law 18075
subst 18054 17987 17977 18074 18076
subst 17993 17994 17981 18052 18077
spec 8569 17977 8570
subst 17980 17989 17981 18078 18079
subst 17980 17981 17974 17986 18080
* 8546 4633
* 8548 8086
= 18083 8567
= 8086 1
* 10338 5
* 8546 17
= 18087 1
+ 248 69
+ 8213 436
= 18090 1
+ 5 69
+ 17 436
= 18093 25
refl 18092
law 18095
subst 18094 69 2838 2841 18096
= 18090 17534
refl 18089
law 18099
subst 18098 248 5 8562 18100
subst 18091 18092 17977 18097 18101
= 16775 16778
spec 7349 17 7350
spec 18103 5 18104
subst 18088 18089 17977 18102 18105
= 8086 2750
refl 4633
law 18108
subst 18107 183 10338 10372 18109
subst 18085 18086 17977 18106 18110
refl 18082
law 18112
subst 18084 4633 17977 18111 18113
* 1 8086
= 17967 18115
subst 18116 386 8546 8593 17970
subst 17976 18082 17978 18114 18117
subst 17976 17978 17974 18081 18118
subst 17975 17966 17974 18119 17970
* 10338 8543
+ 17 1923
* 8546 18122
= 18123 1
+ 2838 17509
+ 8543 18125
+ 1928 17604
+ 18122 18127
= 18128 1
+ 3063 18125
+ 5 18130
+ 1923 18127
+ 17 18132
= 18133 25
= 18132 1
+ 2838 17998
+ 1923 17604
+ 1928 18137
= 18138 17231
refl 18136
law 18140
subst 18139 17998 17972 17999 18141
+ 1923 17231
+ 1928 8404
= 18143 18144
+ 884 8
+ 884 1
+ 5 18147
= 18146 18148
all 18149
spec 34 3063 2050
spec 18150 2838 18151
spec 18145 17509 18152
subst 18135 18136 17973 18142 18153
refl 18131
law 18155
subst 18134 18130 17973 18154 18156
+ 18122 1
+ 17 8404
= 18158 18159
spec 15265 3063 15266
spec 18160 18125 18161
subst 18129 18131 17974 18157 18162
* 51 8543
* 17 8543
+ 18164 18165
* 51 18122
* 127 18122
+ 18167 18168
= 18169 1
+ 8543 18165
+ 18122 18168
= 18172 18158
= 18168 1
+ 69 17640
* 127 1923
+ 436 18176
= 18177 1
+ 2838 17640
+ 1928 18176
= 18180 17231
= 18176 1
* 2838 127
spec 5556 127 5557
* 436 142
= 18185 2487
refl 17650
law 18187
subst 18186 69 2838 2841 18188
= 1 18185
spec 5566 127 5567
subst 18190 17650 17640 18191 18188
subst 18182 17650 18183 18189 18192
subst 18182 18183 17509 18184 18193
refl 18179
law 18195
subst 18181 17640 17509 18194 18196
+ 1 18176
= 18177 18198
refl 18175
law 18200
subst 18199 69 2838 2841 18201
subst 18178 18179 18125 18197 18202
* 127 25
+ 436 341
= 18204 18205
spec 16148 5 16149
spec 18206 3063 18207
subst 18174 18175 18125 18203 18208
refl 18171
law 18210
subst 18173 18165 18125 18209 18211
+ 1 18168
= 18169 18213
= 18167 1
+ 248 17321
* 51 1923
+ 8213 18217
= 18218 1
+ 5 17321
+ 17 18217
= 18221 25
spec 56 3063 2050
refl 18220
law 18224
subst 18222 17321 3063 18223 18225
+ 1 18217
= 18218 18227
refl 18216
law 18229
subst 18228 248 5 8562 18230
subst 18219 18220 8543 18226 18231
spec 16701 3063 16702
subst 18215 18216 8543 18232 18233
refl 18166
law 18235
subst 18214 18164 8543 18234 18236
subst 18170 18171 18126 18212 18237
spec 18103 8543 18104
subst 18124 18166 18126 18238 18239
subst 18124 18126 17974 18163 18240
* 10338 4647
* 8546 8095
= 18243 16775
refl 18242
law 18245
subst 18244 4647 8543 8597 18246
* 1 8095
= 17963 18248
refl 17957
law 18250
subst 18249 183 10338 10372 18251
subst 17965 18242 18121 18247 18252
subst 17965 18121 17974 18241 18253
subst 17965 17974 17966 18120 18254
subst 17965 17966 12083 17971 18255
subst 17964 17957 12083 18256 18251
* 13617 1
= 18258 17838
= 1 17960
= 17960 1
* 599 386
* 18262 12083
* 606 648
* 18264 13617
* 1 13617
= 18265 18266
spec 5432 386 5433
refl 18263
law 18269
subst 18267 18262 12083 18268 18270
= 1 18265
* 18264 1
* 606 658
= 18273 18274
spec 5459 386 5460
spec 18275 12083 18276
subst 18272 18263 17958 18277 18270
subst 18261 18263 17780 18271 18278
refl 17958
law 18280
subst 18260 17958 17780 18279 18281
refl 17781
law 18283
subst 18259 17780 17958 18282 18284
subst 17962 12083 17957 18257 18285
* 8095 1
* 12643 18287
* 17963 2605
= 18288 18289
* 12689 59
* 655 3942
= 18291 18292
all 18293
* 7565 59
* 1042 70
= 18295 18296
all 18297
all 18298
spec 442 183 2050
spec 18299 599 18300
spec 18294 4647 18301
spec 18290 17821 18302
subst 17956 17959 17781 18286 18303
refl 17842
law 18305
subst 17955 17842 17781 18304 18306
refl 17836
law 18308
subst 17954 17781 17842 18307 18309
subst 17841 17844 17827 17952 18310
+ 17833 1
= 17834 18312
refl 17832
law 18314
subst 18313 17779 17782 2050 18315
subst 17835 17836 17827 18311 18316
+ 17814 1
* 13618 18318
+ 17833 17930
= 18319 18320
* 17803 8
+ 17804 17936
= 18322 18323
all 18324
spec 74 12084 2050
spec 18325 17822 18326
spec 18321 1 18327
subst 17830 17832 17827 18317 18328
mp 17828 17829 18329
intro 18330
mp 17820 17824 18331
intro 18332
mp 17812 2050 18333
intro 18334
gen 18335
mp 17785 17801 18336
intro 18337
dne 18338
mp 17778 2050 18339
intro 18340
gen 18341
mp 17708 17769 18342
intro 18343
dne 18344
mp 17705 2050 18345
intro 18346
gen 18347
mp 465 2050 18348
intro 18349
dne 18350
intro 18351
intro 18352
intro 18353
intro 18354
gen 18355
gen 18356
gen 18357
gen 18358
mp 488 17695 18359
intro 18360
* 1787 69
= 18362 1
* 127 83
* 127 69
* 142 18365
= 18366 1
* 127 16241
* 161 163
= 1 18369
spec 3374 70 3380
refl 438
law 18372
subst 18370 438 18368 18371 18373
= 18366 1693
= 18365 1
* 17 163
= 1 18377
= 18377 1
= 18377 70
refl 16241
law 18381
subst 18380 70 2750 2960 18382
subst 18379 17638 17505 17659 18383
subst 18378 16241 17505 18384 18382
* 17 64
= 18000 1
* 1 69
= 18009 59
refl 18388
law 18390
subst 18389 69 2838 2841 18391
* 2750 5
spec 3491 5 3492
* 70 5
= 18017 2750
refl 18395
law 18397
subst 18396 70 2750 2960 18398
= 1 18017
spec 3359 5 3502
subst 18400 18395 18386 18401 18398
subst 18387 18395 18393 18399 18402
subst 18387 18393 18388 18394 18403
subst 18387 18388 17505 18392 18404
= 18365 341
refl 83
law 18407
subst 18406 59 64 2753 18408
subst 18376 18386 17505 18405 18409
subst 18376 17505 16241 18385 18410
refl 18364
law 18412
subst 18375 83 16241 18411 18413
subst 18367 18368 438 18374 18414
spec 16617 59 16618
subst 18363 18364 438 18415 18416
gen 18417
gen 18418
gen 18419
gen 18420
mp 443 18361 18421
intro 18422
* 17 1448
s 18424
= 4636 18425
imp 18426 89
all 18427
imp 18428 89
s 59
* 6 18430
= 18431 429
spec 18427 18430 2050
s 64
* 208 18434
* 1 7547
s 18436
= 18435 18437
* 6 5
s 18439
* 8775 18440
= 18441 1
+ 7547 18436
+ 7547 18443
+ 7547 18444
+ 1 18445
+ 1 18446
+ 1 18447
+ 51 18448
+ 51 18449
* 208 8042
s 18451
* 6 1353
s 18453
= 1 18454
= 18454 1
+ 18449 51
+ 427 428
+ 427 18458
+ 427 18459
+ 5 18460
+ 5 18461
+ 5 18462
+ 51 18463
+ 18464 51
= 18465 1
+ 18448 51
+ 51 18467
+ 18463 51
+ 51 18469
= 18470 319
= 18469 1
+ 51 18447
+ 1 18473
spec 16731 18447 16733
+ 18447 51
+ 1 18476
+ 18462 51
+ 5 18478
= 18479 8
= 18478 1
+ 51 18446
+ 1 18482
spec 16731 18446 16733
+ 18446 51
+ 1 18485
+ 18461 51
+ 5 18487
= 18488 8
= 18487 1
+ 51 18445
+ 1 18491
spec 16731 18445 16733
+ 18445 51
+ 1 18494
+ 18460 51
+ 5 18496
= 18497 8
= 18496 1
+ 51 18444
+ 7547 18500
+ 427 319
= 18502 8997
spec 8988 51 8989
spec 18503 18444 18504
+ 18444 51
+ 7547 18506
+ 18459 51
+ 427 18508
= 18509 1359
= 18508 1
+ 51 18443
+ 7547 18512
spec 18503 18443 18504
+ 18443 51
+ 7547 18515
+ 18458 51
+ 427 18517
= 18518 1359
= 18517 1
+ 51 18436
+ 7547 18521
spec 18503 18436 18504
+ 18436 51
+ 7547 18524
+ 428 51
+ 427 18526
= 18527 1359
+ 428 1
+ 1 428
= 18529 18530
spec 15 18436 2050
spec 18531 51 18532
refl 18525
law 18534
subst 18528 18524 18521 18533 18535
+ 18458 1
+ 427 18529
= 18537 18538
+ 1448 5
+ 18540 1
= 18541 8985
all 18542
spec 23 7547 2050
spec 18543 18436 18544
spec 18539 51 18545
subst 18520 18525 18522 18536 18546
subst 18520 18522 18512 18523 18547
refl 18516
law 18549
subst 18519 18515 18512 18548 18550
+ 18459 1
+ 427 18537
= 18552 18553
spec 18543 18443 18544
spec 18554 51 18555
subst 18511 18516 18513 18551 18556
subst 18511 18513 18500 18514 18557
refl 18507
law 18559
subst 18510 18506 18500 18558 18560
+ 18460 1
+ 427 18552
= 18562 18563
spec 18543 18444 18544
spec 18564 51 18565
subst 18499 18507 18501 18561 18566
subst 18499 18501 18491 18505 18567
refl 18495
law 18569
subst 18498 18494 18491 18568 18570
+ 18461 1
+ 5 18562
= 18572 18573
spec 22 18445 15307
spec 18574 51 18575
subst 18490 18495 18492 18571 18576
subst 18490 18492 18482 18493 18577
refl 18486
law 18579
subst 18489 18485 18482 18578 18580
+ 18462 1
+ 5 18572
= 18582 18583
spec 22 18446 15307
spec 18584 51 18585
subst 18481 18486 18483 18581 18586
subst 18481 18483 18473 18484 18587
refl 18477
law 18589
subst 18480 18476 18473 18588 18590
+ 18463 1
+ 5 18582
= 18592 18593
spec 22 18447 15307
spec 18594 51 18595
subst 18472 18477 18474 18591 18596
subst 18472 18474 18449 18475 18597
refl 18468
law 18599
subst 18471 18467 18449 18598 18600
+ 18464 1
+ 51 18592
= 18602 18603
spec 7299 18448 7300
spec 18604 51 18605
subst 18466 18468 18450 18601 18606
s 18449
= 1 18465
+ 18449 0
s 18610
+ 18464 0
s 18612
= 18613 208
add0 18449
law 18615
refl 18611
law 18617
subst 18614 18610 18449 18616 18618
addS 18449 0
law 18620
subst 18466 18611 18608 18619 18621
refl 18457
law 18623
subst 18609 18457 18608 18622 18624
= 18454 208
= 18453 1
* 319 8882
+ 5 427
+ 5 18629
+ 51 18630
* 7295 18631
= 18632 1
+ 1 18444
+ 8882 18634
+ 5 18459
+ 18631 18636
= 18637 1
+ 8881 18634
+ 51 18639
+ 18630 18636
+ 51 18641
= 18642 319
= 18641 1
+ 8880 18634
+ 1 18645
+ 18629 18636
+ 5 18647
= 18648 8
= 18647 1
+ 7547 18634
+ 1 18651
+ 427 18636
+ 5 18653
= 18654 8
spec 8984 18444 8990
refl 18652
law 18657
subst 18655 18651 18446 18656 18658
+ 18629 1
= 18660 8983
spec 22 7547 15307
spec 18661 18634 18662
subst 18650 18652 18447 18659 18663
refl 18646
law 18665
subst 18649 18645 18447 18664 18666
+ 18630 1
+ 5 18660
= 18668 18669
spec 22 8880 15307
spec 18670 18634 18671
subst 18644 18646 18448 18667 18672
refl 18640
law 18674
subst 18643 18639 18448 18673 18675
+ 18631 1
+ 51 18668
= 18677 18678
spec 7299 8881 7300
spec 18679 18634 18680
subst 18638 18640 18449 18676 18681
* 51 8882
* 1 8882
+ 18683 18684
* 51 18631
* 5 18631
+ 18686 18687
= 18688 1
+ 8882 18684
+ 18631 18687
= 18691 18677
= 18687 1
* 1 8881
+ 52 18694
* 5 18630
+ 8901 18696
= 18697 1
+ 1 18694
+ 5 18696
= 18700 8
= 18696 1
* 1 8880
+ 7547 18703
* 5 18629
+ 427 18705
= 18706 1359
* 5 8
+ 427 59
= 18708 18709
spec 73 1 8912
spec 18710 7547 18711
refl 18704
law 18713
subst 18707 18703 18443 18712 18714
spec 18710 8880 18711
subst 18702 18704 18444 18715 18716
refl 18699
law 18718
subst 18701 18694 18444 18717 18719
+ 1 18696
= 18697 18721
refl 18695
law 18723
subst 18722 52 1 8905 18724
subst 18698 18699 18634 18720 18725
spec 8911 8881 8913
subst 18693 18695 18634 18726 18727
refl 18690
law 18729
subst 18692 18684 18634 18728 18730
+ 1 18687
= 18688 18732
= 18686 1
* 51 8881
+ 1339 18735
* 51 18630
+ 1339 18737
= 18738 1
+ 51 18735
+ 51 18737
= 18741 319
= 18737 1
* 51 8880
+ 55 18744
* 51 18629
+ 248 18746
= 18747 1
+ 1 18744
+ 5 18746
= 18750 8
= 18746 1
* 51 7547
+ 55 18753
* 51 427
+ 248 18755
= 18756 1
+ 1 18753
+ 5 18755
= 18759 8
spec 56 7547 2050
refl 18758
law 18762
subst 18760 18753 7547 18761 18763
+ 1 18755
= 18756 18765
refl 18754
law 18767
subst 18766 55 1 8256 18768
subst 18757 18758 8880 18764 18769
spec 7329 1 7330
spec 7328 7547 18771
subst 18752 18754 8880 18770 18772
refl 18749
law 18774
subst 18751 18744 8880 18773 18775
+ 1 18746
= 18747 18777
refl 18745
law 18779
subst 18778 55 1 8256 18780
subst 18748 18749 8881 18776 18781
spec 7328 8880 18771
subst 18743 18745 8881 18782 18783
refl 18740
law 18785
subst 18742 18735 8881 18784 18786
+ 1 18737
= 18738 18788
refl 18736
law 18790
subst 18789 1339 51 7313 18791
subst 18739 18740 8882 18787 18792
spec 7325 8881 7331
subst 18734 18736 8882 18793 18794
refl 18685
law 18796
subst 18733 18683 8882 18795 18797
subst 18689 18690 18635 18731 18798
spec 7348 8882 8942
subst 18633 18685 18635 18799 18800
subst 18633 18635 18449 18682 18801
* 319 8042
* 7295 1353
= 18804 7346
refl 18803
law 18806
subst 18805 8042 8882 8958 18807
* 1 1353
= 18453 18809
refl 18451
law 18811
subst 18810 208 319 8263 18812
subst 18627 18803 18628 18808 18813
subst 18627 18628 18449 18802 18814
refl 18452
law 18816
subst 18626 18451 18449 18815 18817
subst 18456 18608 18457 18625 18818
subst 18456 18457 18450 18607 18819
subst 18455 18452 18450 18820 18817
+ 51 8880
* 7293 18822
+ 51 7295
+ 51 18629
* 18824 18825
= 18826 1
+ 1 18634
+ 51 18828
+ 18822 18829
+ 5 18636
+ 51 18831
+ 18825 18832
= 18833 1
+ 8880 18829
+ 51 18835
+ 18629 18832
+ 51 18837
= 18838 319
= 18837 1
+ 7547 18829
+ 1 18841
+ 427 18832
+ 5 18843
= 18844 8
= 18843 1
+ 7547 18828
+ 51 18847
+ 427 18831
+ 51 18849
= 18850 319
= 18849 1
spec 8984 18634 8990
subst 18852 18652 18447 18659 18853
refl 18848
law 18855
subst 18851 18847 18447 18854 18856
spec 18503 18828 18504
subst 18846 18848 18473 18857 18858
refl 18842
law 18860
subst 18845 18841 18473 18859 18861
spec 18661 18829 18662
subst 18840 18842 18474 18862 18863
subst 18840 18474 18449 18475 18864
refl 18836
law 18866
subst 18839 18835 18449 18865 18867
+ 18825 1
+ 51 18660
= 18869 18870
spec 7299 8880 7300
spec 18871 18829 18872
subst 18834 18836 18450 18868 18873
* 51 18822
* 319 18822
+ 18875 18876
* 51 18825
* 7295 18825
+ 18878 18879
= 18880 1
+ 18822 18876
+ 18825 18879
= 18883 18869
= 18879 1
+ 1 18443
+ 18822 18886
+ 5 18458
+ 18825 18888
= 18889 1
+ 8880 18886
+ 51 18891
+ 18629 18888
+ 51 18893
= 18894 319
= 18893 1
+ 7547 18886
+ 1 18897
+ 427 18888
+ 5 18899
= 18900 8
spec 8984 18443 8990
refl 18898
law 18903
subst 18901 18897 18634 18902 18904
spec 18661 18886 18662
subst 18896 18898 18828 18905 18906
refl 18892
law 18908
subst 18895 18891 18828 18907 18909
spec 18871 18886 18872
subst 18890 18892 18829 18910 18911
* 1 18822
+ 18875 18913
* 5 18825
+ 18878 18915
= 18916 1
+ 18822 18913
+ 18825 18915
= 18919 18869
= 18915 1
+ 52 18703
+ 8901 18705
= 18923 1
+ 1 18703
+ 5 18705
= 18926 8
refl 18925
law 18928
subst 18927 18703 18443 18712 18929
+ 1 18705
= 18923 18931
refl 18922
law 18933
subst 18932 52 1 8905 18934
subst 18924 18925 18886 18930 18935
spec 8911 8880 8913
subst 18921 18922 18886 18936 18937
refl 18918
law 18939
subst 18920 18913 18886 18938 18940
+ 1 18915
= 18916 18942
= 18878 1
+ 1339 18744
+ 1339 18746
= 18946 1
+ 51 18744
+ 51 18746
= 18949 319
refl 18948
law 18951
subst 18950 18744 8880 18773 18952
= 18946 18777
refl 18945
law 18955
subst 18954 1339 51 7313 18956
subst 18947 18948 18822 18953 18957
spec 7325 8880 7331
subst 18944 18945 18822 18958 18959
refl 18914
law 18961
subst 18943 18875 18822 18960 18962
subst 18917 18918 18887 18941 18963
spec 7348 18822 8942
subst 18885 18914 18887 18964 18965
subst 18885 18887 18829 18912 18966
refl 18882
law 18968
subst 18884 18876 18829 18967 18969
+ 1 18879
= 18880 18971
refl 18877
law 18973
subst 18972 18875 18822 18960 18974
subst 18881 18882 18830 18970 18975
* 18824 1
+ 55 7346
= 18977 18978
spec 7349 319 7350
spec 18979 18822 18980
subst 18827 18877 18830 18976 18981
subst 18827 18830 18450 18874 18982
* 208 1
s 18984
* 7293 18985
* 18824 18440
= 18987 18977
= 18440 1
+ 8880 51
+ 18629 51
= 18991 1
+ 1 8960
spec 16731 7547 16733
+ 1 9005
+ 5 9007
= 18996 8
refl 18995
law 18998
subst 18997 9005 8960 9006 18999
spec 18661 51 18662
subst 18992 18995 18993 19000 19001
subst 18992 18993 18822 18994 19002
s 8880
= 1 18991
+ 8880 0
s 19006
+ 18629 0
s 19008
= 19009 208
add0 8880
law 19011
refl 19007
law 19013
subst 19010 19006 8880 19012 19014
addS 8880 0
law 19016
subst 18992 19007 19004 19015 19017
refl 18990
law 19019
subst 19005 18990 19004 19018 19020
= 18440 208
= 18439 1
* 319 1
* 7295 5
= 19025 1
+ 55 7547
+ 248 427
= 19028 8903
refl 19027
law 19030
subst 19029 55 1 8256 19031
spec 7348 1 8942
subst 19026 19027 8880 19032 19033
= 18439 64
refl 18984
law 19036
subst 19035 208 319 8263 19037
subst 19023 19024 8880 19034 19038
refl 18985
law 19040
subst 19022 18984 8880 19039 19041
subst 18989 19004 18990 19021 19042
subst 18989 18990 18822 19003 19043
refl 18986
law 19045
subst 18988 18985 18822 19044 19046
* 1 18440
= 18441 19048
s 208
= 8775 1
+ 319 51
+ 7295 51
= 19053 1
+ 51 7383
+ 51 8238
= 19056 319
refl 19055
law 19058
subst 19057 7383 319 8237 19059
spec 7298 51 8888
subst 19054 19055 7293 19060 19061
s 319
= 1 19053
+ 319 0
s 19065
+ 7295 0
s 19067
= 19068 208
add0 319
law 19070
refl 19066
law 19072
subst 19069 19065 319 19071 19073
addS 319 0
law 19075
subst 19054 19066 19063 19074 19076
refl 19052
law 19078
subst 19064 19052 19063 19077 19079
= 8775 208
refl 19050
law 19082
subst 19081 208 319 8263 19083
subst 19051 19063 19052 19080 19084
subst 19051 19052 7293 19062 19085
* 19050 18985
refl 19087
law 19088
subst 19049 19050 7293 19086 19089
subst 18442 18986 18823 19047 19090
subst 18442 18823 18450 18983 19091
subst 18442 18450 18452 18821 19092
subst 18438 208 5 6794 19093
mp 18432 18433 19094
intro 19095
mp 18429 2050 19096
intro 19097
gen 19098
mp 211 6787 19099
intro 19100
dne 19101
intro 19102
gen 19103
mp 435 18423 19104
intro 19105
spec 213 1 2050
mp 207 19107 4910
intro 19108
gen 19109
mp 426 19106 19110
intro 19111
imp 413 89
all 19113
= 14002 17
imp 19115 89
all 19116
imp 19117 89
imp 19118 89
imp 703 19119
imp 19120 89
imp 19121 89
all 19122
imp 19123 89
* 208 5
spec 403 19125 2050
spec 19124 17 19126
imp 711 89
all 19128
imp 19129 89
spec 19128 1 2050
imp 14009 711
* 468 1
+ 19133 5
= 19134 599
imp 19135 89
all 19136
imp 19137 89
imp 19138 89
imp 11806 19139
imp 19140 89
imp 19141 11815
all 19142
= 406 606
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
imp 272 19148
imp 19149 89
= 606 274
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
imp 272 19155
imp 19156 89
imp 19150 19157
all 19158
all 19159
spec 417 127 2050
spec 19160 17 19161
spec 19143 5 19162
spec 19132 1 19163
mp 413 19164 2050
mp 281 19131 19165
intro 19166
mp 19130 2050 19167
intro 19168
gen 19169
mp 19114 19127 19170
intro 19171
dne 19172
gen 19173
gen 19174
gen 19175
mp 424 19112 19176
intro 19177
mp 412 2050 14148
intro 19179
dne 19180
mp 272 2050 19181
mp 410 2050 2050
intro 19183
intro 19184
mp 412 2050 19185
intro 19186
dne 19187
spec 551 1 2050
= 1 14161
subst 19190 406 142 2050 14169
subst 4612 406 274 14170 19191
mp 275 19189 19192
intro 19193
mp 553 2050 19194
intro 19195
gen 19196
mp 409 19188 19197
intro 19198
dne 19199
mp 278 19182 19200
intro 19201
intro 19202
gen 19203
gen 19204
gen 19205
gen 19206
mp 418 19178 19207
intro 19208
= 392 183
imp 19210 89
all 19211
imp 19212 89
imp 19213 89
imp 390 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 402 19219
all 19220
= 6799 0
imp 19222 89
all 19223
imp 19224 89
imp 19225 89
imp 6798 19226
imp 19227 89
imp 19228 89
all 19229
imp 19230 89
ind 402
+ 58 0
= 19233 0
imp 19234 89
all 19235
imp 19236 89
imp 19237 89
imp 323 19238
imp 19239 89
spec 19229 0 2050
mp 323 2050 17710
* 208 0
+ 19243 0
= 19244 0
spec 19235 0 2050
* 6 0
+ 19247 0
= 19248 1
mul0 208
law 19250
add0 19243
law 19252
subst 19249 19243 0 19251 19253
mp 19245 19246 19254
intro 19255
mp 19237 19242 19256
intro 19257
mp 19240 19241 19258
intro 19259
mp 19231 19232 19260
+ 658 5
= 19262 386
imp 19263 89
all 19264
imp 19265 89
imp 19266 89
imp 3662 19267
imp 19268 89
imp 19269 89
all 19270
imp 19271 89
mp 396 2050 2050
intro 19273
intro 19274
mp 398 2050 19275
intro 19276
dne 19277
+ 14201 5
= 19279 648
imp 19280 89
all 19281
imp 19282 89
imp 19283 89
imp 6825 19284
imp 19285 89
imp 19286 89
all 19287
imp 19288 89
= 6 386
imp 19290 89
= 8709 648
imp 19292 89
all 19293
imp 19294 89
+ 658 183
= 19296 386
imp 19297 89
all 19298
imp 19299 89
imp 19300 89
imp 19295 19301
imp 19302 89
spec 19287 6 2050
imp 17736 89
imp 19305 8805
imp 3678 19306
spec 225 6 2050
spec 19307 386 19308
mp 13357 19309 2050
mp 19291 19310 2050
mp 19295 2050 19311
+ 391 6
= 19313 183
spec 19298 1 2050
+ 655 183
= 19316 1
s 392
s 14191
= 19319 208
refl 19318
law 19321
subst 19320 392 17 2050 19322
addS 391 5
law 19324
subst 19317 19318 183 19323 19325
mp 19314 19315 19326
intro 19327
mp 19300 19312 19328
intro 19329
mp 19303 19304 19330
intro 19331
mp 19289 2050 19332
intro 19333
+ 658 0
= 19335 386
imp 19336 89
all 19337
imp 19338 89
imp 19339 89
imp 4549 19340
imp 19341 89
spec 19287 0 2050
spec 323 127 2050
mp 4549 2050 19344
* 386 208
+ 19346 0
= 19347 183
spec 19337 208 2050
+ 14608 0
= 19350 1
+ 391 386
= 14455 1
+ 64 1
+ 64 183
= 19354 19355
= 1 648
= 1 183
refl 6
law 19359
subst 19358 6 386 2050 19360
refl 386
law 19362
subst 19357 386 6 19361 19363
+ 58 6
refl 19365
law 19366
subst 19356 6 386 19364 19367
subst 19353 19313 183 19326 19368
mulS 386 1
law 19370
add0 19346
law 19372
subst 19351 19346 19352 19371 19373
subst 19351 19352 183 19369 19374
mp 19348 19349 19375
intro 19376
mp 19339 19345 19377
intro 19378
mp 19342 19343 19379
intro 19380
mp 19289 2050 19381
intro 19382
mp 19291 19334 19383
intro 19384
dne 19385
mp 19289 2050 19386
intro 19387
gen 19388
mp 395 19278 19389
intro 19390
dne 19391
intro 19392
mp 398 2050 14347
intro 19394
dne 19395
mp 390 19393 19396
mp 19272 2050 19397
intro 19398
gen 19399
mp 401 2050 19400
intro 19401
dne 19402
intro 19403
gen 19404
mp 19221 19261 19405
gen 19406
mp 404 19209 19407
intro 19408
imp 8810 371
imp 332 19410
all 19411
imp 19412 375
imp 19413 89
imp 19414 89
imp 332 19415
imp 19416 89
imp 19417 89
all 19418
imp 19419 89
imp 383 19420
all 19421
imp 1545 371
imp 332 19423
all 19424
imp 19425 215
imp 19426 89
imp 19427 89
imp 332 19428
imp 19429 89
imp 19430 89
all 19431
imp 19432 89
ind 383
= 59 183
imp 19435 89
all 19436
imp 19437 89
imp 1545 19438
imp 332 19439
all 19440
imp 117 89
imp 19441 19442
imp 19443 89
imp 19444 89
imp 323 19445
imp 19446 89
spec 19431 208 2050
= 319 0
imp 19449 89
all 19450
imp 19451 89
spec 196 0 2050
spec 4558 1 4559
spec 4557 0 19454
mp 332 19455 2050
mp 1545 19456 2050
mp 19452 19453 19457
intro 19458
dne 19459
intro 19460
intro 19461
gen 19462
mp 19441 2050 19463
mp 117 19464 13984
intro 19465
mp 19444 19242 19466
intro 19467
mp 19447 19448 19468
intro 19469
mp 19433 19434 19470
= 8 648
imp 19472 89
all 19473
imp 19474 89
imp 19475 371
imp 332 19476
all 19477
imp 19478 7862
imp 19479 89
imp 19480 89
imp 332 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
* 5 183
= 319 19487
imp 19488 89
all 19489
imp 19490 89
* 17 386
= 59 19492
imp 19493 89
all 19494
imp 19495 89
imp 8810 19496
imp 332 19497
all 19498
= 128 19487
imp 19500 89
all 19501
imp 19502 89
imp 19503 89
imp 19499 19504
imp 19505 89
imp 19506 89
imp 19491 19507
imp 19508 89
spec 19484 8952 2050
spec 339 1 2050
spec 338 6 19511
mp 332 19512 2050
spec 323 5 2050
mp 4930 19513 19514
mp 19491 2050 19515
imp 19358 89
spec 2858 183 2860
imp 451 503
imp 332 19519
spec 19520 1 2050
mp 332 19521 2050
spec 354 17 3663
spec 224 183 9110
mp 8810 19524 2050
mp 19517 19525 2050
mp 390 19523 19526
mp 367 19522 19527
mp 371 19518 19528
mp 19496 2050 19529
intro 19530
= 64 19487
spec 19494 5 2050
= 2750 19492
subst 1284 1 183 2050 2338
* 1 386
= 391 19536
spec 66 183 2050
spec 19537 5 19538
subst 19534 183 1 19535 19539
mp 19532 19533 19540
intro 19541
mp 19496 2050 19542
intro 19543
mp 19517 19531 19544
intro 19545
dne 19546
intro 19547
intro 19548
gen 19549
mp 19499 2050 19550
= 8 19487
imp 19552 89
all 19553
imp 19554 89
spec 9183 1 9184
spec 14842 8952 19556
mp 136 19557 2050
spec 362 1 2050
spec 361 6 19559
mp 4930 19560 19514
mp 19555 19558 19561
mp 19503 19551 19562
intro 19563
mp 19506 19516 19564
intro 19565
mp 19509 19510 19566
intro 19567
intro 19568
mp 136 2050 2050
intro 19570
intro 19571
mp 376 2050 19572
intro 19573
dne 19574
mp 136 19569 19575
intro 19576
mp 374 2050 2050
intro 19578
intro 19579
mp 376 2050 19580
intro 19581
dne 19582
mp 374 19577 19583
intro 19584
mp 377 2050 2050
intro 19586
intro 19587
mp 379 2050 19588
intro 19589
dne 19590
mp 377 19585 19591
intro 19592
mp 379 2050 13323
intro 19594
dne 19595
mp 332 19593 19596
intro 19597
mp 380 19598 2050
mp 19486 2050 19599
intro 19600
gen 19601
mp 382 2050 19602
intro 19603
dne 19604
intro 19605
gen 19606
mp 19422 19471 19607
gen 19608
mp 385 19409 19609
intro 19610
+ 2873 1
= 19612 69
imp 19613 89
all 19614
imp 19615 89
= 25 2873
imp 19617 89
all 19618
imp 19619 89
= 128 16136
imp 19621 89
all 19622
imp 19623 89
+ 16136 1
= 19625 5
imp 19626 89
all 19627
imp 19628 89
imp 19629 136
imp 19624 19630
spec 14843 8901 14844
spec 19631 59 19632
= 5 8901
spec 14699 8901 14700
= 1 2873
refl 8901
law 19637
subst 19636 8901 5 7750 19638
mp 19634 19635 19639
mp 19620 19633 19640
= 19625 163
imp 19642 89
all 19643
imp 19644 89
imp 332 19645
imp 3547 19646
= 162 1691
imp 19648 89
all 19649
imp 19650 89
imp 123 19651
imp 7928 19652
all 19653
spec 7856 5 7857
spec 19654 51 19655
spec 19647 1 19656
mp 3543 19657 3569
mp 332 19658 2050
mp 19616 19641 19659
intro 19660
gen 19661
gen 19662
mp 363 19611 19663
intro 19664
+ 10357 1
= 19666 8238
imp 19667 89
all 19668
imp 19669 89
= 6306 18
imp 19671 89
all 19672
imp 19673 89
imp 19674 14840
all 19675
spec 181 5 2050
spec 19676 1 19677
spec 179 51 19678
= 184 8238
imp 19680 89
all 19681
imp 19682 89
= 19666 183
imp 19684 89
all 19685
imp 19686 89
+ 8575 1
= 19688 386
imp 19689 89
all 19690
imp 19691 89
= 19688 5
imp 19693 89
all 19694
imp 19695 89
imp 3678 19696
imp 19692 19697
+ 8577 1
= 19699 17
imp 19700 89
all 19701
imp 19702 89
= 19699 5
imp 19704 89
all 19705
imp 19706 89
imp 123 19707
imp 19703 19708
all 19709
spec 140 8238 2050
spec 19710 6 19711
spec 19698 7383 19712
= 8238 6
imp 17739 19696
spec 125 8238 2050
spec 19715 6 19716
subst 19358 6 7295 17750 19360
subst 17739 7295 6 19718 17737
mp 19714 19717 19719
mp 19687 19713 19720
= 7 8238
imp 19722 89
all 19723
imp 19724 89
spec 7668 7383 7673
mp 188 19726 2050
= 208 7383
spec 8231 7383 8232
subst 8239 7383 319 8237 8253
subst 8230 319 7383 19730 8263
mp 19728 19729 19731
mp 19725 19727 19732
mp 19683 19721 19733
mp 19670 19679 19734
intro 19735
gen 19736
gen 19737
mp 356 19665 19738
intro 19739
= 1693 436
imp 19741 89
all 19742
imp 19743 89
* 127 64
= 19745 69
spec 19742 64 2050
* 142 2838
= 19748 1
* 341 5
* 1691 17
= 19751 2750
refl 19750
law 19753
subst 19752 341 17 2050 19754
= 1 19751
spec 3474 5 3475
subst 19756 19750 19745 19757 19754
subst 19749 19750 69 19755 19758
mp 19746 19747 19759
intro 19760
mp 19744 2050 19761
intro 19762
gen 19763
mp 344 2050 19764
intro 19765
dne 19766
intro 19767
gen 19768
gen 19769
gen 19770
mp 353 19740 19771
intro 19772
+ 1339 1
= 19774 69
imp 19775 89
all 19776
imp 19777 89
= 19774 5
imp 19779 89
all 19780
imp 19781 89
imp 19782 332
imp 1343 19783
spec 4558 1339 4559
spec 19784 59 19785
= 51 1339
imp 2325 332
spec 125 51 2050
spec 19788 1339 19789
mp 19787 19790 9072
mp 1343 19786 19791
= 19774 163
imp 19793 89
all 19794
imp 19795 89
imp 332 19796
imp 580 19797
= 14898 1691
imp 19799 89
all 19800
imp 19801 89
imp 123 19802
imp 447 19803
all 19804
spec 14913 5 14914
spec 19805 51 19806
spec 19798 1 19807
mp 328 19808 2050
mp 332 19809 2050
mp 19778 19792 19810
intro 19811
intro 19812
gen 19813
gen 19814
mp 340 19773 19815
intro 19816
gen 4936
mp 324 19817 19818
intro 19819
= 51 255
imp 19821 89
all 19822
imp 19823 89
imp 19824 89
imp 253 19825
imp 19826 89
= 51 274
imp 19828 89
all 19829
imp 19830 89
imp 19831 89
imp 272 19832
imp 19833 89
s 2533
+ 19835 1
= 19836 288
imp 19837 89
all 19838
imp 19839 89
+ 293 2533
= 51 19841
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
imp 19840 19846
imp 19847 89
imp 19834 19848
imp 266 19849
all 19850
all 19851
imp 19827 89
imp 19852 19853
imp 19854 89
imp 19855 89
imp 19827 19856
imp 19857 89
imp 19858 89
all 19859
imp 19860 89
spec 315 51 2050
s 1339
= 247 19863
imp 19864 89
all 19865
imp 19866 89
* 1 19863
+ 19868 51
= 51 19869
imp 19870 89
all 19871
imp 19872 89
imp 19873 89
imp 19867 19874
imp 19875 89
* 183 51
s 19877
= 7 19878
imp 19879 89
all 19880
imp 19881 89
* 1 19878
+ 19883 5
= 51 19884
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
imp 19882 19889
imp 19890 89
+ 8415 1
* 286 51
s 19893
= 19892 19894
imp 19895 89
all 19896
imp 19897 89
* 1 19894
+ 19899 3063
= 51 19900
imp 19901 89
all 19902
imp 19903 89
imp 19904 89
imp 19898 19905
imp 19906 89
imp 19891 19907
imp 266 19908
all 19909
all 19910
imp 19876 89
imp 19911 19912
imp 19913 89
imp 19914 89
imp 19876 19915
imp 19916 89
spec 19859 51 2050
= 7244 19863
spec 19865 0 2050
= 1 19863
= 19863 1
= 19863 208
refl 19863
law 19924
subst 19923 1339 51 7313 19925
subst 19922 246 7248 7264 19926
subst 19921 19863 7248 19927 19925
subst 7247 7248 19863 19928 7276
mp 19919 19920 19929
intro 19930
mp 19867 2050 19931
* 0 19863
+ 19933 51
= 51 19934
spec 19871 0 2050
= 1 19934
= 19934 1
+ 0 51
spec 3 51 2050
= 19934 7383
= 19933 1
* 0 7248
spec 49 7248 2050
= 19933 48
refl 19933
law 19946
subst 19945 19863 7248 19927 19947
subst 19942 19943 0 19944 19948
refl 19934
law 19950
subst 19941 19933 0 19949 19951
subst 19938 19939 51 19940 19952
subst 19937 19934 51 19953 19951
mp 19935 19936 19954
intro 19955
mp 19873 19932 19956
intro 19957
mp 19876 2050 19958
mp 19911 2050 13408
mp 19876 19960 19958
intro 19961
mp 19914 19959 19962
intro 19963
mp 19917 19918 19964
intro 19965
mp 19861 19862 19966
intro 19967
gen 19968
mp 318 19820 19969
intro 19970
= 236 235
= 235 3321
imp 19973 3734
imp 7831 19974
= 3321 236
imp 19976 1802
imp 14840 19977
all 19978
spec 241 5 2050
spec 19979 17 19980
spec 19975 1 19981
mp 462 19982 7866
* 127 6
= 1 19984
refl 235
law 19986
subst 19985 235 236 2050 19987
mp 19972 19983 19988
subst 1488 5 17 19989 3287
mp 37 2050 19990
intro 19991
= 3321 235
imp 19993 10905
imp 147 19994
* 142 208
= 19996 236
imp 19997 4355
imp 6325 19998
all 19999
spec 241 17 2050
spec 20000 5 20001
spec 19995 1 20002
mp 132 20003 2050
mp 237 20004 2050
mp 37 2050 20005
intro 20006
mp 7861 19992 20007
intro 20008
dne 20009
intro 20010
gen 20011
gen 20012
gen 20013
mp 245 19971 20014
intro 20015
= 8952 0
= 142 143
= 1 8581
refl 4078
law 20020
subst 20019 4078 127 4080 20021
subst 20018 0 1 4908 20022
subst 6419 128 17 2050 20023
intro 20024
= 19354 0
= 15974 0
imp 20027 206
spec 233 64 2050
spec 20028 1 20029
+ 2838 5
= 20031 1
= 1 19487
mulS 1 5
law 20034
refl 8952
law 20036
subst 20033 8952 19354 20035 20037
subst 20032 8952 0 2050 20038
mp 20026 20030 20039
mp 206 20025 20040
intro 20041
+ 19984 8952
+ 19984 0
= 20043 20044
+ 1 19487
= 20046 7271
= 19487 0
imp 20047 20048
+ 1 19492
= 20050 13
= 19492 5
imp 20051 20052
all 20053
spec 46 8952 2050
spec 20054 0 20055
spec 20049 19984 20056
* 142 183
+ 20058 19487
= 20059 1
* 128 6
* 6181 183
= 20062 1
* 17 6
* 127 183
= 20065 1
+ 20058 0
= 1 20067
add0 19984
law 20069
refl 20044
law 20071
subst 20068 20044 19984 20070 20072
= 1 20058
refl 19984
law 20075
subst 20074 19984 20064 2050 20076
subst 20066 19984 20044 20073 20077
* 1 183
= 20062 20079
refl 20061
law 20081
subst 20080 128 17 2050 20082
subst 20063 20064 20044 20078 20083
+ 3063 127
+ 64 20085
+ 1 20086
= 1 20062
* 5833 7295
+ 5 142
* 20090 10338
= 20091 1
+ 1 64
+ 20093 20085
+ 17977 1
+ 5 15974
= 20095 20096
spec 22 64 15307
spec 20097 20085 20098
* 1 7295
* 127 7295
+ 20100 20101
* 5 10338
* 142 10338
+ 20103 20104
= 20105 1
+ 20093 20101
+ 17977 20104
= 20108 20095
= 20104 1
+ 127 3063
spec 5420 3063 5421
+ 16136 163
+ 2905 161
= 20114 1
+ 127 163
+ 142 161
= 20117 143
refl 20116
law 20119
subst 20118 163 3063 3368 20120
= 20114 8560
spec 53 127 2050
refl 20113
law 20124
subst 20122 16136 127 20123 20125
subst 20115 20116 20111 20121 20126
* 142 319
+ 2905 1693
= 20128 20129
spec 18044 51 18045
spec 20130 5 20131
subst 20110 20113 20111 20127 20132
subst 20110 20111 20085 20112 20133
refl 20107
law 20135
subst 20109 20101 20085 20134 20136
+ 1 20104
= 20105 20138
= 20103 1
+ 52 64
+ 8901 2838
+ 1 2838
= 20142 20143
refl 20141
law 20145
subst 20144 52 1 8905 20146
spec 8911 5 8913
subst 20140 20141 20093 20147 20148
refl 20102
law 20150
subst 20139 20100 20093 20149 20151
subst 20106 20107 20094 20137 20152
* 20090 1
+ 59 1693
= 20154 20155
spec 79 127 15428
spec 20156 7295 20157
subst 20092 20102 20094 20153 20158
subst 20092 20094 20087 20099 20159
* 5833 6
* 20090 183
= 20162 20154
refl 20161
law 20164
subst 20163 6 7295 17750 20165
spec 5420 1 5421
subst 20080 128 5833 20167 20082
subst 20063 20161 20089 20166 20168
subst 20063 20089 20087 20160 20169
subst 20088 20061 20087 20170 20082
+ 20085 20093
+ 1923 142
+ 20173 17977
= 20174 1
+ 64 127
+ 1 20176
+ 3063 20177
+ 2838 142
+ 5 20179
+ 1923 20180
= 20181 1
+ 3063 20176
+ 1 20183
+ 1923 20179
+ 5 20185
= 20186 8
+ 1923 15974
+ 2838 8404
= 20188 20189
spec 18150 64 18151
spec 20190 127 20191
refl 20184
law 20193
subst 20187 20183 20086 20192 20194
spec 18150 1 18151
spec 17205 20176 20196
subst 20182 20184 20087 20195 20197
+ 127 20093
+ 3063 20199
+ 142 17977
+ 1923 20201
= 20202 8404
= 20201 1
+ 127 64
+ 1 20205
+ 142 2838
+ 5 20207
= 20208 8
spec 5420 64 5421
refl 20206
law 20211
subst 20209 20205 20176 20210 20212
spec 10388 64 15749
subst 20204 20206 20177 20213 20214
refl 20200
law 20216
subst 20203 20199 20177 20215 20217
+ 20173 1
+ 1923 143
= 20219 20220
+ 884 5
+ 20222 1
= 20223 18146
all 20224
spec 23 3063 2050
spec 20225 127 20226
spec 20221 20093 20227
subst 20175 20200 20178 20218 20228
subst 20175 20178 20087 20198 20229
+ 20085 8952
+ 20173 19487
= 20232 20219
= 19487 1
= 19487 59
subst 20235 6 7295 17750 20037
subst 20234 20100 20093 20149 20236
refl 20231
law 20238
subst 20233 8952 20093 20237 20239
= 20059 20046
= 20058 1
= 20058 1693
subst 20243 6 7295 17750 20076
subst 20242 20101 20085 20134 20244
refl 20043
law 20246
subst 20241 19984 20085 20245 20247
subst 20060 20231 20172 20240 20248
subst 20060 20172 20087 20230 20249
subst 20060 20087 20061 20171 20250
subst 20060 20061 20044 20084 20251
mp 20045 20057 20252
mp 20017 20042 20253
mp 10905 2050 20254
intro 20255
gen 20256
mp 131 2050 20257
intro 20258
dne 20259
intro 20260
intro 20261
gen 20262
gen 20263
gen 20264
mp 242 20016 20265
intro 20266
+ 5 208
= 20268 0
= 208 0
imp 20269 20270
imp 232 20271
all 20272
= 7271 0
imp 20274 4886
ind 232
mp 20275 20276 4902
= 9 0
nz 8
law 20279
s 18
= 20281 1
+ 17 6
= 1 20283
addS 5 1
law 20285
refl 20268
law 20287
subst 20284 20268 9 20286 20288
subst 20282 20268 0 2050 20289
mp 20278 20280 20290
intro 20291
dne 20292
intro 20293
intro 20294
gen 20295
mp 20273 20277 20296
gen 20297
mp 234 20267 20298
intro 20299
spec 7671 1 7672
spec 3680 5 20301
spec 12310 1 12311
mp 123 20303 2050
mp 202 20304 2050
mp 201 20302 20305
mp 219 20306 2050
mp 8142 8143 20307
intro 20308
dne 20309
intro 20310
intro 20311
gen 20312
gen 20313
mp 230 20300 20314
intro 20315
mp 207 19107 2050
spec 1419 1 2050
+ 648 5
= 20319 1
= 1 148
refl 150
law 20322
subst 20321 150 17 2050 20323
subst 1573 17 150 20324 4944
= 20319 143
+ 51 5833
+ 127 208
+ 142 6
= 1 20329
= 20329 1
+ 142 7295
= 20332 1
+ 51 6181
= 20334 319
refl 10384
law 20336
subst 20335 128 5833 20167 20337
+ 142 319
+ 51 143
= 20339 20340
spec 15741 51 15742
spec 20341 1 20342
subst 20333 10384 20327 20338 20343
= 20329 143
refl 20328
law 20346
subst 20345 208 319 8263 20347
subst 20331 10383 20327 20344 20348
subst 20330 20328 20327 20349 20347
+ 8546 1
+ 8548 5
= 20352 1
+ 8548 1
= 20354 20340
spec 7299 127 7300
spec 20355 1 20356
subst 20353 10384 20327 20338 20357
= 20319 13
refl 752
law 20360
subst 20359 386 8546 8593 20361
subst 20320 20351 20327 20358 20362
subst 20320 20327 20328 20350 20363
subst 20326 208 5 6794 20364
subst 20320 150 17 20325 20365
mp 3671 20318 20366
intro 20367
mp 1421 2050 20368
intro 20369
gen 20370
mp 211 20317 20371
intro 20372
dne 20373
mp 3674 2050 20374
intro 20375
= 127 128
subst 20377 0 1 4908 10129
subst 4333 25 5 2050 20378
mp 37 2050 20379
intro 20380
dne 20381
mp 3674 2050 20382
intro 20383
mp 207 20376 20384
intro 20385
dne 20386
mp 3674 2050 20387
intro 20388
gen 20389
mp 122 2050 20390
intro 20391
dne 20392
intro 20393
intro 20394
gen 20395
gen 20396
mp 226 20316 20397
intro 20398
= 8 183
imp 20400 89
all 20401
imp 20402 89
imp 1347 20403
all 20404
imp 221 20405
all 20406
imp 112 89
imp 20408 1545
all 20409
ind 221
mp 112 2050 4839
intro 20412
dne 20413
intro 20414
gen 20415
mp 20410 20411 20416
spec 190 1 2050
spec 189 17 20418
spec 7863 1 2050
imp 722 4581
spec 190 17 2050
spec 20421 1 20422
mp 136 20423 2050
subst 4553 208 5 6794 20424
mp 3674 2050 20425
intro 20426
mp 375 20420 20427
mp 367 20419 20428
subst 19475 208 5 6794 20429
mp 3578 2050 20430
intro 20431
gen 20432
mp 211 20317 20433
intro 20434
dne 20435
mp 20403 2050 20436
intro 20437
spec 112 6 2050
subst 8810 0 1 4908 20439
mp 20403 2050 20440
intro 20441
mp 207 20438 20442
intro 20443
dne 20444
intro 20445
gen 20446
intro 20447
gen 20448
mp 20407 20417 20449
mp 222 20399 20450
intro 20451
imp 20270 89
= 6 208
imp 20454 89
all 20455
imp 20456 89
imp 20453 20457
imp 213 20458
all 20459
imp 4886 89
= 0 208
imp 20462 89
all 20463
imp 20464 89
imp 20461 20465
ind 213
mp 4886 2050 3706
intro 20468
dne 20469
intro 20470
mp 20466 20467 20471
= 208 208
spec 20455 1 2050
refl 208
law 20475
mp 20473 20474 20476
intro 20477
intro 20478
intro 20479
gen 20480
mp 20460 20472 20481
mp 214 20452 20482
intro 20483
mp 201 20302 2050
spec 125 1 2050
spec 124 5 20486
subst 1488 5 1 2050 3287
mp 1284 20487 20488
mp 219 20485 20489
mp 8142 8143 20490
intro 20491
intro 20492
gen 20493
gen 20494
mp 205 20484 20495
intro 20496
nz 1
law 20498
= 20268 5336
+ 1 6
= 20501 7271
= 6 0
imp 20502 20503
+ 1 183
= 20505 13
= 183 5
imp 20506 20507
all 20508
spec 46 208 2050
spec 20509 0 20510
spec 20504 5 20511
= 20283 1
= 1 10123
refl 5336
law 20515
subst 20514 5336 5 5338 20516
subst 17721 5 5336 20517 2050
+ 17 7295
= 20519 1
+ 17 319
= 20521 17730
spec 15585 51 15586
spec 20522 1 20523
subst 20520 7297 17718 17728 20524
= 20283 25
subst 20526 208 319 8263 20288
subst 20513 16730 17718 20525 20527
subst 20513 17718 7 17755 20528
subst 20513 7 5336 20518 20529
mp 20500 20512 20530
mp 20270 20499 20531
mp 89 2050 20532
intro 20533
gen 20534
mp 194 2050 20535
intro 20536
dne 20537
intro 20538
gen 20539
mp 197 20497 20540
intro 20541
spec 4618 1 2050
+ 386 5
= 20544 208
= 1 150
refl 25
law 20547
subst 20546 25 5 2050 20548
subst 1488 5 25 20549 3287
= 20544 1
+ 51 42
s 25
s 150
= 1 20554
= 20554 1
+ 42 51
+ 5798 51
= 20558 1
+ 1 10338
spec 16731 17 16733
+ 1 10357
+ 5 8575
= 20563 8
refl 20562
law 20565
subst 20564 10357 10338 10358 20566
+ 5798 1
= 20568 15583
spec 22 17 15307
spec 20569 51 20570
subst 20559 20562 20560 20567 20571
subst 20559 20560 20552 20561 20572
s 42
= 1 20558
+ 42 0
s 20576
+ 5798 0
s 20578
= 20579 208
add0 42
law 20581
refl 20577
law 20583
subst 20580 20576 42 20582 20584
addS 42 0
law 20586
subst 20559 20577 20574 20585 20587
refl 20557
law 20589
subst 20575 20557 20574 20588 20590
= 20554 208
refl 20553
law 20593
subst 20592 25 42 5836 20594
subst 20556 20574 20557 20591 20595
subst 20556 20557 20552 20573 20596
subst 20555 20553 20552 20597 20594
+ 8546 5
= 20599 1
+ 51 150
= 20601 319
refl 17730
law 20603
subst 20602 25 42 5836 20604
= 20351 10384
spec 7299 17 7300
spec 20606 1 20607
subst 20600 17730 20552 20605 20608
= 20544 13
refl 184
law 20611
subst 20610 183 10338 10372 20612
subst 20551 17729 20552 20609 20613
subst 20551 20552 20553 20598 20614
subst 20545 25 5 20550 20615
mp 185 20543 20616
intro 20617
mp 4620 2050 20618
intro 20619
gen 20620
mp 122 2050 20621
intro 20622
dne 20623
intro 20624
gen 20625
gen 20626
mp 191 20542 20627
intro 20628
spec 145 1 2050
+ 128 5
= 20631 18
= 6306 128
= 6181 127
imp 20633 20634
= 12855 8
= 12854 5
imp 20636 20637
all 20638
spec 40 128 2050
spec 20639 17 20640
spec 20635 5 20641
+ 6181 17
= 20643 1
+ 1 5798
+ 148 5
= 1 20646
= 20646 1
+ 6100 5
= 20649 1
+ 5 5833
spec 32 127 15601
+ 17 6181
= 20653 25
refl 15583
law 20655
subst 20654 128 5833 20167 20656
+ 6100 1
+ 17 143
= 20658 20659
spec 15265 127 15266
spec 20660 1 20661
subst 20650 15583 20651 20657 20662
subst 20650 20651 20645 20652 20663
= 20646 13
refl 174
law 20666
subst 20665 150 5798 6125 20667
subst 20648 20568 20645 20664 20668
subst 20647 174 20645 20669 20667
+ 5833 5
+ 20090 17
= 20672 1
+ 1 150
+ 5 148
= 20675 8
refl 20674
law 20677
subst 20676 150 5798 6125 20678
+ 20090 1
= 20680 10387
spec 22 127 15307
spec 20681 5 20682
subst 20673 20674 20645 20679 20683
= 20643 42
refl 20631
law 20686
subst 20685 128 5833 20167 20687
subst 20644 20671 20645 20684 20688
subst 20644 20645 174 20670 20689
subst 20644 174 18 2050 20690
mp 20632 20642 20691
mp 129 20630 20692
intro 20693
mp 147 2050 20694
intro 20695
gen 20696
mp 177 2050 20697
intro 20698
dne 20699
intro 20700
gen 20701
gen 20702
gen 20703
mp 182 20629 20704
intro 20705
= 8487 161
imp 20707 89
all 20708
imp 20709 89
= 8499 1149
imp 20711 89
all 20712
imp 20713 89
+ 3063 1693
+ 1149 20715
= 20716 161
spec 20712 20715 2050
+ 1923 64
+ 8352 20719
= 20720 1069
= 1 15155
refl 562
law 20723
subst 20722 562 142 2050 20724
subst 2547 142 562 20725 4745
* 15155 5
+ 1923 20727
+ 8352 20728
* 15155 1
= 20729 20730
= 1 6181
refl 128
law 20733
subst 20732 128 17 2050 20734
subst 1573 17 128 20735 4944
= 20729 1
+ 3063 884
+ 2510 20738
+ 64 20739
* 562 128
* 15155 6181
= 1 20742
= 20742 1
+ 5 282
* 20745 5833
+ 17 599
* 20747 20090
= 20748 1
+ 64 3063
+ 2510 884
+ 20750 20751
+ 2838 1923
+ 949 3031
+ 20753 20754
= 20755 1
+ 3063 20751
+ 64 20757
+ 1923 20754
+ 2838 20759
= 20760 15974
+ 1923 15235
+ 949 8404
= 20762 20763
spec 18150 2510 18151
spec 20764 884 20765
refl 20758
law 20767
subst 20761 20757 20739 20766 20768
+ 20753 1
= 20770 20189
spec 16083 3063 16084
spec 20771 20751 20772
subst 20756 20758 20740 20769 20773
* 5 5833
* 282 5833
+ 20775 20776
* 17 20090
* 599 20090
+ 20778 20779
= 20780 1
+ 20750 20776
+ 20753 20779
= 20783 20770
= 20779 1
+ 1660 1149
+ 3181 8352
= 20787 1
+ 2510 1149
+ 949 8352
= 20790 15235
spec 15810 127 15811
refl 20789
law 20793
subst 20791 1149 884 20792 20794
+ 1 8352
= 20787 20796
refl 20786
law 20798
subst 20797 1660 2510 15812 20799
subst 20788 20789 20751 20795 20800
* 599 8
+ 3181 2569
= 20802 20803
spec 6601 1 6602
spec 20804 127 20805
subst 20785 20786 20751 20801 20806
refl 20782
law 20808
subst 20784 20776 20751 20807 20809
+ 1 20779
= 20780 20811
= 20778 1
+ 59 3063
+ 69 1923
= 20815 8405
refl 20814
law 20817
subst 20816 59 64 2753 20818
spec 15372 1 15373
spec 72 127 20820
subst 20813 20814 20750 20819 20821
refl 20777
law 20823
subst 20812 20775 20750 20822 20824
subst 20781 20782 20752 20810 20825
* 20747 1
+ 70 2569
= 20827 20828
* 150 1
+ 341 59
= 20830 20831
all 20832
spec 80 5 2050
spec 20833 282 20834
spec 20829 5833 20835
subst 20749 20777 20752 20826 20836
subst 20749 20752 20740 20774 20837
* 20745 128
* 20747 6181
= 20840 20827
refl 20839
law 20842
subst 20841 128 5833 20167 20843
* 1 6181
= 20742 20845
spec 5905 5 5906
refl 20741
law 20848
subst 20846 562 20745 20847 20849
subst 20744 20839 20746 20844 20850
subst 20744 20746 20740 20838 20851
subst 20743 20741 20740 20852 20849
+ 2510 3063
+ 64 20854
+ 884 20855
+ 949 1923
+ 2838 20857
+ 3031 20858
= 20859 1
+ 884 20854
+ 64 20861
+ 3031 20857
+ 2838 20863
= 20864 15974
= 20863 1
+ 884 3063
+ 2510 20867
+ 3031 1923
+ 949 20869
= 20870 15235
+ 3031 1
+ 1 3031
= 20872 20873
spec 15 884 2050
spec 20874 3063 20875
refl 20868
law 20877
subst 20871 20867 20738 20876 20878
+ 3031 15235
+ 949 20872
= 20880 20881
+ 3130 8
+ 3130 1
+ 5 20884
= 20883 20885
all 20886
spec 34 884 2050
spec 20887 2510 20888
spec 20882 3063 20889
subst 20866 20868 20739 20879 20890
refl 20862
law 20892
subst 20865 20861 20739 20891 20893
+ 3031 15974
+ 2838 20872
= 20895 20896
spec 20887 64 20888
spec 20897 20854 20898
subst 20860 20862 20740 20894 20899
* 562 1
+ 3063 20901
+ 884 20902
+ 3031 20728
= 20904 20872
= 20728 1
+ 64 2510
+ 3063 20907
+ 2838 949
+ 1923 20909
= 20910 1
+ 3063 2510
+ 64 20912
+ 1923 949
+ 2838 20914
= 20915 15974
spec 8406 2510 8407
refl 20913
law 20918
subst 20916 20912 20854 20917 20919
spec 20190 2510 20191
subst 20911 20913 20855 20920 20921
= 20728 8404
= 20727 1
* 20745 1
* 20747 5
= 20926 1
+ 59 1660
+ 69 3181
= 20929 1
+ 64 1660
+ 2838 3181
= 20932 15974
refl 20931
law 20934
subst 20933 1660 2510 15812 20935
= 20929 6570
refl 20928
law 20938
subst 20937 59 64 2753 20939
subst 20930 20931 20907 20936 20940
spec 20829 1 20835
subst 20927 20928 20907 20941 20942
= 20727 64
refl 20901
law 20945
subst 20944 562 20745 20847 20946
subst 20924 20925 20907 20943 20947
refl 20902
law 20949
subst 20923 20901 20907 20948 20950
subst 20906 20908 20855 20922 20951
refl 20903
law 20953
subst 20905 20902 20855 20952 20954
+ 1 20728
= 20729 20956
+ 1149 20902
refl 20958
law 20959
subst 20957 1149 884 20792 20960
subst 20737 20903 20856 20955 20961
subst 20737 20856 20740 20900 20962
subst 20737 20740 20741 20853 20963
subst 20731 128 17 20736 20964
subst 20721 562 142 20726 20965
mp 20717 20718 20966
intro 20967
mp 20714 2050 20968
intro 20969
gen 20970
mp 131 2050 20971
intro 20972
dne 20973
mp 20710 2050 20974
intro 20975
gen 20976
mp 146 2050 20977
intro 20978
dne 20979
intro 20980
intro 20981
gen 20982
gen 20983
gen 20984
gen 20985
mp 173 20706 20986
intro 20987
+ 10331 1
= 20989 148
imp 20990 89
all 20991
imp 20992 89
+ 1152 1
= 20994 10331
imp 20995 89
all 20996
imp 20997 89
+ 10331 8
= 20999 148
spec 20996 8 2050
+ 1152 18
= 21002 5833
+ 15155 1
= 21002 21004
= 21002 1
+ 5 10379
+ 1 21007
+ 562 128
+ 15155 6181
= 1 21010
= 21010 1
+ 20745 5833
+ 20747 20090
= 21014 1
+ 1 10379
+ 5 21016
spec 32 10379 15601
+ 282 5833
+ 5 21019
+ 599 20090
+ 17 21021
= 21022 25
= 21021 1
+ 1 10331
+ 5 1152
= 21026 8
spec 5905 127 5906
refl 21025
law 21029
subst 21027 10331 10379 21028 21030
+ 606 8
+ 5 6034
= 21032 21033
all 21034
spec 34 282 2050
spec 21035 1 21036
spec 5789 127 21037
subst 21024 21025 21016 21031 21038
refl 21020
law 21040
subst 21023 21019 21016 21039 21041
+ 20747 1
+ 17 4603
= 21043 21044
spec 15265 282 15266
spec 21045 5833 21046
subst 21015 21020 21017 21042 21047
subst 21015 21017 21008 21018 21048
+ 20745 128
+ 20747 6181
= 21051 21043
refl 21050
law 21053
subst 21052 128 5833 20167 21054
+ 1 6181
= 21010 21056
refl 21009
law 21058
subst 21057 562 20745 20847 21059
subst 21012 21050 21013 21055 21060
subst 21012 21013 21008 21049 21061
subst 21011 21009 21008 21062 21059
+ 10379 13
+ 142 599
+ 21065 6245
= 21066 1
+ 1 20745
+ 127 21068
+ 5 20747
+ 142 21070
= 21071 1
+ 127 20745
+ 1 21073
+ 142 20747
+ 5 21075
= 21076 8
+ 142 25
= 21078 20659
spec 15741 5 15742
spec 21079 282 21080
refl 21074
law 21082
subst 21077 21073 21007 21081 21083
spec 10388 20745 15749
subst 21072 21074 21008 21084 21085
+ 282 13
+ 127 21087
+ 599 6245
+ 142 21089
= 21090 143
= 21089 1
+ 1 562
+ 5 15155
= 21094 8
refl 21093
law 21096
subst 21095 562 20745 20847 21097
spec 5789 5 21037
subst 21092 21093 21068 21098 21099
refl 21088
law 21101
subst 21091 21087 21068 21100 21102
+ 21065 1
+ 142 4603
= 21104 21105
= 6317 15738
all 21107
spec 23 127 2050
spec 21108 282 21109
spec 21106 13 21110
subst 21067 21088 21069 21103 21111
subst 21067 21069 21008 21086 21112
+ 10379 8
+ 21065 18
= 21115 21104
refl 21114
law 21117
subst 21116 8 13 6267 21118
+ 1 18
= 21002 21120
refl 20999
law 21122
subst 21121 10331 10379 21028 21123
subst 21006 21114 21064 21119 21124
subst 21006 21064 21008 21113 21125
subst 21006 21008 21009 21063 21126
subst 21005 128 17 20736 21127
subst 21003 562 142 20726 21128
mp 21000 21001 21129
intro 21130
mp 20998 2050 21131
intro 21132
gen 21133
mp 131 2050 21134
intro 21135
dne 21136
mp 20993 2050 21137
intro 21138
gen 21139
mp 146 2050 21140
intro 21141
dne 21142
intro 21143
intro 21144
gen 21145
gen 21146
gen 21147
gen 21148
mp 160 20988 21149
intro 21150
= 10386 17
spec 4600 8 2050
+ 282 18
= 21154 1
= 21154 13
= 1 12854
subst 21157 6181 127 2050 12984
refl 127
law 21159
subst 2712 127 6181 21158 21160
+ 1 20090
+ 12854 5
= 1 21163
= 21163 1
+ 13159 5
= 21166 1
+ 5 4731
spec 32 142 15601
+ 17 562
= 21170 25
spec 5543 1 5544
refl 10387
law 21173
subst 21171 143 4731 21172 21174
+ 13159 1
+ 17 4598
= 21176 21177
spec 15265 142 15266
spec 21178 1 21179
subst 21167 10387 21168 21175 21180
subst 21167 21168 21162 21169 21181
= 21163 13
spec 5543 5 5544
refl 6306
law 21185
subst 21183 6181 20090 21184 21186
subst 21165 20680 21162 21182 21187
subst 21164 6306 21162 21188 21186
+ 142 13
+ 282 6245
= 21191 1
+ 5 12854
= 21193 8
refl 21056
law 21195
subst 21194 6181 20090 21184 21196
spec 5790 1 5791
spec 15740 5 21198
subst 21192 21056 21162 21197 21199
= 21154 4598
refl 10386
law 21202
subst 21201 8 13 6267 21203
subst 21155 21190 21162 21200 21204
subst 21155 21162 6306 21189 21205
subst 21156 6181 127 21161 21206
subst 21155 128 17 20736 21207
mp 21152 21153 21208
intro 21209
mp 4602 2050 21210
intro 21211
gen 21212
mp 131 2050 21213
intro 21214
dne 21215
mp 14840 2050 21216
intro 21217
gen 21218
mp 131 2050 21219
intro 21220
dne 21221
intro 21222
intro 21223
gen 21224
gen 21225
gen 21226
mp 141 21151 21227
intro 21228
= 5336 1
spec 121 0 2050
= 10123 1
subst 21232 5 1 2050 5338
mp 21230 21231 21233
intro 21234
intro 21235
gen 21236
gen 21237
mp 126 21229 21238
intro 21239
= 7383 208
spec 115 51 2050
= 1 6
subst 21243 208 319 8263 20476
subst 8240 319 208 21244 8237
mp 21241 21242 21245
intro 21246
gen 21247
mp 118 21240 21248
intro 21249
spec 110 1 2050
mp 3 21251 4282
intro 21252
gen 21253
mp 113 21250 21254
intro 21255
= 7271 1
spec 105 0 2050
mp 21257 21258 8245
intro 21259
gen 21260
mp 108 21256 21261
intro 21262
* 1 0
= 21264 0
spec 100 0 2050
mul0 1
law 21267
mp 21265 21266 21268
intro 21269
gen 21270
mp 103 21263 21271
intro 21272
spec 95 1 2050
mp 56 21274 8256
intro 21275
gen 21276
mp 98 21273 21277
intro 21278
spec 90 51 2050
mp 53 21280 8905
intro 21281
gen 21282
mp 93 21279 21283
intro 21284
* 69 208
* 17 236
= 21286 21287
imp 84 21288
all 21289
* 59 0
* 5 21264
= 21291 21292
ind 84
* 69 0
= 21295 1
= 4067 70
= 1 4888
refl 21264
law 21299
subst 21298 21264 0 21268 21300
refl 4888
law 21302
subst 21297 0 21264 21301 21303
= 1 4067
mul0 5
law 21306
subst 21305 4888 0 21307 21303
subst 3697 4888 21292 21304 21308
mul0 59
law 21310
subst 21296 0 21292 21309 21311
mp 21293 21294 21312
* 436 6
= 21314 1
+ 82 69
* 436 5
+ 21317 436
= 21318 1
+ 83 69
+ 18365 436
= 21321 1
+ 59 5
* 17 21323
+ 69 17
* 127 21325
= 21326 341
= 1 20064
mulS 5 1
law 21329
refl 236
law 21331
subst 21328 236 21323 21330 21332
refl 21324
law 21334
subst 21327 21323 236 21333 21335
= 1 21326
* 127 1558
+ 18365 341
= 21338 21339
spec 16148 59 16149
spec 21340 5 21341
subst 21337 21324 21320 21342 21335
subst 21322 21324 21287 21336 21343
= 21318 17534
refl 21316
law 21346
subst 21345 82 83 2050 21347
subst 21319 21320 21287 21344 21348
mulS 69 1
law 21350
subst 21315 21316 21287 21349 21351
intro 21352
gen 21353
mp 21290 21313 21354
gen 21355
gen 21356
mp 87 21285 21357
intro 21358
* 6277 5
= 21360 1
* 1 18
* 5 6277
= 21363 1
+ 2750 64
+ 3063 2838
= 21366 1
+ 70 64
+ 163 2838
= 21369 4027
spec 66 1 2050
spec 65 5 21371
refl 21368
law 21373
subst 21370 64 59 21372 21374
= 21366 20143
spec 65 17 21371
refl 21365
law 21378
subst 21376 2750 70 21377 21379
subst 21367 21368 77 21375 21380
* 5 128
+ 3063 59
= 21382 21383
spec 73 17 8912
spec 21384 5 21385
subst 21364 21365 77 21381 21386
* 6277 1
* 1 6277
= 21388 21389
spec 66 18 2050
spec 21390 1 21391
subst 21361 21362 77 21387 21392
gen 21393
gen 21394
gen 21395
mp 81 21359 21396
intro 21397
* 17 20268
+ 69 235
= 21399 21400
imp 72 21401
all 21402
* 5 7271
+ 59 4888
= 21404 21405
ind 72
* 17 5336
= 21408 1
= 69 1
+ 59 0
+ 69 0
= 21412 1558
refl 21411
law 21414
subst 21413 0 4888 21308 21415
= 1 21412
add0 59
law 21418
subst 21417 21411 59 21419 21415
subst 21410 21411 21405 21416 21420
= 21408 70
refl 21404
law 21423
subst 21422 7271 1 8245 21424
subst 21409 59 21405 21421 21425
mp 21406 21407 21426
* 127 20283
= 21428 1
* 17 9
* 127 20281
= 21431 1
+ 68 17
* 127 18
+ 21434 127
= 21435 1
+ 71 17
+ 436 163
+ 21438 127
= 21439 1
+ 70 17
+ 69 21441
+ 163 127
+ 436 21443
= 21444 1756
mulS 17 1
law 21446
subst 19985 235 21441 21447 19987
refl 21442
law 21449
subst 21445 21441 235 21448 21450
+ 21438 1
+ 436 4027
= 21452 21453
+ 4336 1
+ 1787 8
= 21455 21456
all 21457
spec 23 69 2050
spec 21458 70 21459
spec 21454 17 21460
subst 21440 21442 21400 21451 21461
= 21435 5833
refl 21433
law 21464
subst 21463 68 71 2050 21465
subst 21436 21437 21400 21462 21466
mulS 17 8
law 21468
subst 21432 21433 21400 21467 21469
= 21428 341
refl 21399
law 21472
subst 21471 20268 9 20286 21473
subst 21429 21430 21400 21470 21474
intro 21475
gen 21476
mp 21403 21427 21477
gen 21478
gen 21479
mp 75 21398 21480
intro 21481
= 236 19125
imp 65 21483
all 21484
= 21264 48
ind 65
= 4888 1
subst 9230 48 0 9229 9232
subst 21488 0 48 21489 21268
mp 21486 21487 21490
= 20064 1
= 21325 1
+ 64 5
* 6 17
= 1 21495
spec 62 1 2050
spec 61 5 21497
refl 19125
law 21499
subst 21496 19125 21494 21498 21500
= 21325 42
refl 21323
law 21503
subst 21502 59 64 2050 21504
subst 21493 21494 19125 21501 21505
subst 21492 21323 19125 21506 21330
intro 21507
gen 21508
mp 21485 21491 21509
gen 21510
mp 67 21482 21511
intro 21512
* 6 208
+ 236 208
= 21514 21515
imp 61 21516
all 21517
+ 21264 0
= 19243 21519
ind 61
= 19247 1
+ 4888 0
= 1 21523
add0 21264
law 21525
refl 21519
law 21527
subst 21524 21519 21264 21526 21528
subst 3697 21264 21519 21529 21301
subst 21522 0 21519 21530 19251
mp 21520 21521 21531
* 183 6
= 21533 1
+ 4633 183
= 21535 1
+ 60 6
+ 69 5
+ 21538 183
= 21539 1
+ 60 5
s 21541
+ 21538 17
s 21543
= 21544 1
+ 21323 1
s 21546
+ 21325 5
s 21548
= 21549 1
+ 21323 208
+ 21325 6
= 21552 20501
refl 21551
law 21554
subst 21553 21323 236 21333 21555
= 1 21552
addS 21323 1
law 21558
subst 21557 21551 21547 21559 21555
subst 21550 21551 21515 21556 21560
= 21544 208
+ 21538 1
+ 1558 5
= 21563 21564
+ 532 1
+ 1756 5
= 21566 21567
all 21568
spec 29 59 2050
spec 21569 1 21570
spec 21565 5 21571
refl 21542
law 21573
subst 21562 21541 21546 21572 21574
subst 21545 21547 21515 21561 21575
addS 60 5
law 21577
subst 21540 21542 21515 21576 21578
= 21535 20505
subst 21580 58 60 2050 19367
subst 21536 21537 21515 21579 21581
mulS 6 1
law 21583
subst 21534 19365 21515 21582 21584
intro 21585
gen 21586
mp 21518 21532 21587
gen 21588
mp 63 21513 21589
intro 21590
* 51 208
= 21592 208
imp 56 21593
all 21594
* 51 0
= 21596 0
ind 56
mul0 51
law 21599
mp 21597 21598 21600
* 51 6
= 21602 1
+ 55 51
+ 248 51
= 21605 1
+ 55 0
s 21607
+ 248 0
s 21609
= 21610 1
subst 8255 55 1 2050 8258
= 21610 208
add0 55
law 21614
refl 21608
law 21616
subst 21613 21607 55 21615 21617
subst 21611 8226 208 21612 21618
addS 55 0
law 21620
subst 21606 21608 208 21619 21621
mulS 51 1
law 21623
subst 21603 21604 208 21622 21624
intro 21625
gen 21626
mp 21595 21601 21627
mp 57 21591 21628
intro 21629
= 8901 1
+ 21264 1
+ 4888 5
= 21633 1
= 21633 13
refl 21632
law 21636
subst 21635 21264 0 21268 21637
subst 21634 2 1 4282 21638
mulS 1 0
law 21640
subst 21631 21632 1 21639 21641
gen 21642
mp 54 21630 21643
intro 21644
* 0 208
= 21646 0
imp 49 21647
all 21648
= 1333 0
ind 49
mp 21650 21651 9058
* 0 6
= 21653 1
+ 48 0
+ 4285 0
= 21656 1
add0 48
law 21658
subst 21657 48 0 2050 21659
mulS 0 1
law 21661
subst 21654 21655 0 21660 21662
intro 21663
gen 21664
mp 21649 21652 21665
mp 50 21645 21666
intro 21667
= 128 25
imp 21669 10905
= 143 8
imp 21671 4355
all 21672
spec 40 17 2050
spec 21673 5 21674
spec 21670 1 21675
= 150 1
= 5798 1
spec 14 5 8236
subst 21678 13 8 21679 2050
subst 21677 42 8 21680 5836
mp 36 21676 21681
intro 21682
gen 21683
gen 21684
gen 21685
mp 47 21668 21686
intro 21687
+ 17 208
= 21689 20268
imp 21690 37
imp 38 21691
all 21692
= 5336 7271
imp 21694 119
ind 38
subst 21232 7271 1 8245 2050
subst 1803 5336 1 21697 20517
intro 21698
mp 21695 21696 21699
= 20553 9
inj 25 8
law 21702
+ 127 6
= 21704 1
subst 21705 20268 9 20286 2050
= 1 21704
addS 17 1
law 21708
refl 21689
law 21710
subst 21707 21689 20553 21709 21711
subst 20556 21689 9 21706 21712
mp 21701 21703 21713
mp 36 2050 21714
intro 21715
intro 21716
gen 21717
mp 21693 21700 21718
gen 21719
gen 21720
mp 41 21688 21721
intro 21722
+ 127 18
= 21724 1
+ 6277 5
= 21726 1
+ 6245 1
+ 6371 1
= 21729 16001
spec 15265 17 15266
spec 21730 1 21731
= 21726 13
spec 5834 5 5835
refl 19
law 21735
subst 21733 18 6245 21734 21736
subst 21727 21728 31 21732 21737
= 1 21726
+ 6277 1
= 21740 16000
spec 10405 5 10406
spec 21741 1 21742
subst 21739 19 20 21743 21736
subst 21725 19 31 21738 21744
gen 21745
gen 21746
gen 21747
mp 35 21723 21748
intro 21749
+ 17 13
+ 150 17
= 1 21752
spec 10405 1 10406
spec 15264 5 21754
refl 26
law 21756
subst 21753 26 21751 21755 21757
= 21724 128
refl 20
law 21760
subst 21759 8 13 6267 21761
subst 21725 21751 26 21758 21762
subst 21727 20 26 21763 21743
gen 21764
gen 21765
gen 21766
mp 30 21750 21767
intro 21768
+ 18 208
+ 17 20268
= 21770 21771
imp 21 21772
all 21773
+ 8 0
+ 5 7271
= 21775 21776
ind 21
+ 18 0
= 21779 1
= 18 25
= 1 5336
refl 7271
law 21783
subst 21782 7271 1 8245 21784
refl 8
law 21786
subst 21781 1 7271 21785 21787
add0 8
law 21789
subst 21780 8 21776 21788 21790
mp 21777 21778 21791
+ 6277 6
= 21793 1
s 19
s 21726
= 21796 1
s 20
s 21724
= 21799 1
+ 17 9
+ 127 20281
= 21802 128
refl 21801
law 21804
subst 21803 9 20268 20289 21805
= 1 21802
addS 17 8
law 21808
subst 21807 21801 21798 21809 21805
subst 21800 21801 21771 21806 21810
= 21796 208
refl 21795
law 21813
subst 21812 19 20 2050 21814
subst 21797 21798 21771 21811 21815
addS 18 1
law 21817
subst 21794 21795 21771 21816 21818
intro 21819
gen 21820
mp 21774 21792 21821
gen 21822
gen 21823
mp 24 21769 21824
intro 21825
= 20268 17713
imp 14 21827
all 21828
= 7271 2
ind 14
= 1 6307
refl 2
law 21833
subst 21832 2 1 4282 21834
subst 21230 1 2 21835 8245
mp 21830 21831 21836
s 13
= 1 17716
spec 11 1 2050
spec 10 5 21840
subst 21839 17713 21838 21841 17760
= 20281 208
refl 9
law 21844
subst 21843 8 13 2050 21845
subst 20282 21838 17713 21842 21846
subst 20513 9 17713 21847 20286
intro 21848
gen 21849
mp 21829 21837 21850
gen 21851
mp 16 21826 21852
intro 21853
+ 6 208
s 20268
= 21855 21856
imp 10 21857
all 21858
+ 208 0
= 21860 8241
ind 10
+ 6 0
= 21863 1
subst 20454 1 7271 21785 20476
add0 208
law 21866
subst 21864 208 8241 21865 21867
mp 21861 21862 21868
+ 183 6
= 21870 1
s 7
s 17719
= 21873 1
s 9
s 20281
= 21876 208
refl 21875
law 21878
subst 21877 9 20268 20289 21879
= 21873 208
refl 21872
law 21882
subst 21881 7 9 2050 21883
subst 21874 21875 21856 21880 21884
addS 6 1
law 21886
subst 21871 21872 21856 21885 21887
intro 21888
gen 21889
mp 21859 21869 21890
gen 21891
mp 12 21854 21892
intro 21893
+ 0 208
= 21895 208
imp 3 21896
all 21897
= 9053 0
ind 3
mp 21899 21900 9055
+ 0 6
= 21902 1
s 2
s 6307
= 21905 208
refl 21904
law 21907
subst 21906 2 1 2050 21908
addS 0 1
law 21910
subst 21903 21904 208 21909 21911
intro 21912
gen 21913
mp 21898 21901 21914
mp 4 21894 21915"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 16
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 8
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 11
theorem result15 : part15.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part15.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part9.rest 16 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 8 result14
    (link Peanis.Theory.pa target part14.rest 11 result15 bodyOk))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0))))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n4 * n5) = n3) → False)) → False) → (n4 = (Nat.succ 0)))))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → (((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n2)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n2))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n3)))))))) → (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → ((∃ n5 : Nat, ((n4 * n5) = n3)) → (n4 = (Nat.succ 0))))))))))))) :=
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
