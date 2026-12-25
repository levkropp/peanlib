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
* 1 11
s 27
= 4 28
imp 29 7
all 30
imp 31 7
v n2
* 3 28
+ 34 1
= 33 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 32 40
imp 41 7
s 33
+ 43 3
v n6
= 44 45
imp 46 7
all 47
imp 48 7
s 11
+ 50 3
* 43 5
s 52
= 51 53
imp 54 7
all 55
imp 56 7
* 3 53
+ 58 11
= 13 59
imp 60 7
all 61
imp 62 7
imp 63 7
imp 57 64
imp 65 7
v n7
* 11 67
s 68
+ 69 3
s 43
* 71 5
s 72
= 70 73
imp 74 7
all 75
imp 76 7
* 3 73
+ 78 68
= 13 79
imp 80 7
all 81
imp 82 7
imp 83 7
imp 77 84
imp 85 7
imp 66 86
imp 49 87
all 88
all 89
s 5
+ 91 3
s 13
* 93 11
s 94
= 92 95
imp 96 7
all 97
imp 98 7
* 3 95
+ 100 5
= 33 101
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
imp 42 112
imp 113 7
imp 114 7
all 115
imp 116 7
imp 117 7
all 118
imp 119 7
* 13 3
= 121 11
imp 122 7
all 123
imp 124 7
imp 120 125
all 126
* 5 3
= 128 33
imp 129 7
all 130
imp 131 7
imp 127 132
imp 26 133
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
= 247 5
imp 949 89
all 950
imp 951 89
imp 946 89
= 1 5
imp 953 954
imp 371 955
all 956
imp 957 89
imp 952 958
imp 959 89
imp 945 89
imp 960 961
all 962
* 5 599
s 964
+ 965 1
= 966 288
imp 967 89
all 968
imp 969 89
+ 293 964
= 142 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 970 976
imp 977 89
imp 281 978
imp 266 979
all 980
all 981
= 752 249
imp 983 89
all 984
imp 985 89
+ 254 127
= 17 987
imp 988 89
all 989
imp 990 89
imp 991 89
imp 986 992
imp 993 89
imp 994 89
imp 982 995
imp 996 89
imp 997 89
imp 262 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
imp 1006 946
all 1007
all 1008
= 752 889
imp 1010 89
all 1011
imp 1012 89
+ 894 127
= 17 1014
imp 1015 89
all 1016
imp 1017 89
imp 1018 89
imp 1013 1019
imp 1020 89
imp 1021 89
imp 883 1022
imp 1023 89
imp 1024 89
imp 262 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
all 1031
imp 1032 89
= 184 606
imp 1034 89
all 1035
imp 1036 89
* 5 777
s 1038
+ 1039 1
= 1040 288
imp 1041 89
all 1042
imp 1043 89
+ 293 1038
= 142 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1044 1050
imp 1051 89
imp 281 1052
imp 1037 1053
all 1054
all 1055
* 650 5
s 1057
= 752 1058
imp 1059 89
all 1060
imp 1061 89
* 1 1058
+ 1063 127
= 17 1064
imp 1065 89
all 1066
imp 1067 89
imp 1068 89
imp 1062 1069
imp 1070 89
imp 1071 89
imp 1056 1072
imp 1073 89
imp 1074 89
imp 262 1075
imp 1076 89
imp 1077 89
all 1078
imp 1079 89
imp 1080 89
all 1081
imp 1082 89
* 1 127
= 5 1084
imp 1085 89
imp 1083 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1033 1091
all 1092
all 1093
all 1094
imp 231 89
all 1096
imp 1097 89
imp 1098 206
all 1099
imp 371 371
imp 102 1101
all 1102
imp 1103 89
imp 92 1104
imp 1105 89
imp 1106 89
imp 102 1107
imp 1108 89
all 1109
+ 69 1
= 1111 127
imp 1112 89
imp 510 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 332 1121
all 1122
all 1123
= 17 0
= 1 127
imp 1125 1126
+ 341 5
= 1128 142
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 510 1133
imp 1134 89
imp 580 1135
imp 1136 89
imp 1127 1137
imp 1138 89
imp 1115 1139
all 1140
all 1141
all 1142
all 1143
= 5 0
= 1 17
imp 1145 1146
+ 70 5
= 1148 127
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
imp 466 1153
imp 1154 89
imp 328 1155
imp 1156 89
imp 1147 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
all 1162
all 1163
imp 503 371
imp 584 1165
all 1166
imp 1167 89
imp 371 1168
imp 1169 89
imp 1170 89
imp 503 1171
imp 1172 89
imp 584 371
imp 503 1174
all 1175
imp 1176 89
imp 503 1177
imp 1178 89
imp 1179 89
imp 371 1180
imp 1181 89
imp 1173 1182
all 1183
all 1184
all 1185
= 341 18
imp 1187 89
all 1188
imp 1189 89
= 341 5
imp 1191 89
all 1192
imp 1193 89
imp 1190 1194
imp 345 1195
all 1196
all 1197
all 1198
imp 1190 345
imp 1194 1200
all 1201
all 1202
all 1203
+ 17 163
+ 0 341
= 1205 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 927
all 1214
all 1215
* 282 5
+ 142 1217
* 282 1
+ 127 1219
= 1218 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
+ 127 1217
+ 17 1219
= 1228 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
= 1218 1229
imp 1237 89
all 1238
imp 1239 89
imp 1240 89
all 1241
imp 1242 89
imp 1236 1243
imp 1227 1244
all 1245
all 1246
all 1247
all 1248
* 142 5
+ 127 1250
* 142 1
+ 17 1252
= 1251 1253
imp 1254 89
all 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
+ 17 1250
+ 127 1252
= 1261 1262
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1260 1269
all 1270
all 1271
all 1272
= 1252 127
imp 1274 89
all 1275
imp 1276 89
imp 1260 1236
imp 1277 1278
all 1279
all 1280
all 1281
all 1282
imp 927 1213
all 1284
all 1285
imp 455 371
imp 584 1287
all 1288
imp 1289 89
imp 584 1290
imp 1291 89
imp 1292 89
imp 503 1293
imp 1294 89
imp 503 1287
all 1296
imp 1297 89
imp 584 1298
imp 1299 89
imp 1300 89
imp 371 1301
imp 1302 89
imp 1295 1303
imp 1227 1304
all 1305
all 1306
all 1307
all 1308
imp 1125 1145
= 7 142
imp 1311 89
all 1312
imp 1313 89
+ 436 1
= 1315 142
imp 1316 89
imp 1314 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 580 1322
imp 1323 89
imp 1310 1324
imp 1325 89
imp 1115 1326
all 1327
all 1328
all 1329
all 1330
imp 1145 206
imp 328 1118
imp 1333 89
imp 1332 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
all 1339
all 1340
= 752 282
imp 1342 89
all 1343
imp 1344 89
* 142 127
+ 1346 17
= 1347 282
imp 1348 89
imp 1345 1349
imp 1350 89
= 7 282
imp 1352 89
all 1353
imp 1354 89
+ 1250 1
= 1356 282
imp 1357 89
imp 1355 1358
imp 1359 89
= 127 5
= 17 1
imp 1362 89
imp 1361 1363
imp 1364 89
imp 1360 1365
imp 1351 1366
all 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 1139 1115
imp 1326 1374
imp 580 1375
all 1376
all 1377
all 1378
all 1379
imp 1139 1112
imp 1326 1381
all 1382
all 1383
all 1384
all 1385
+ 142 341
= 1205 1387
imp 1388 89
all 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1159 1394
all 1395
all 1396
all 1397
= 127 0
= 5 17
imp 1399 1400
= 184 142
imp 1402 89
all 1403
imp 1404 89
+ 1252 17
= 1406 127
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 447 1413
imp 1414 89
imp 1401 1415
imp 1416 89
imp 455 1174
all 1418
imp 1419 89
imp 503 1420
imp 1421 89
imp 1422 89
imp 584 1423
imp 1424 89
imp 1303 1425
imp 1417 1426
all 1427
all 1428
all 1429
all 1430
imp 1173 89
all 1432
imp 1433 89
imp 462 1434
all 1435
all 1436
all 1437
all 1434
all 1439
imp 927 1194
imp 345 1441
all 1442
all 1443
all 1444
* 436 1
= 1446 163
imp 1447 89
all 1448
imp 1449 89
imp 927 1450
all 1451
all 1452
all 1453
imp 1125 89
imp 1450 927
imp 1455 1456
all 1457
all 1458
all 1459
= 341 282
imp 1461 89
all 1462
imp 1463 89
= 341 142
imp 1465 89
all 1466
imp 1467 89
= 59 599
imp 1469 89
all 1470
imp 1471 89
imp 455 584
imp 1472 1473
all 1474
imp 1475 89
imp 1468 1476
imp 1477 89
imp 1478 89
imp 1464 1479
imp 1480 89
* 17 282
= 59 1482
imp 1483 89
all 1484
imp 1485 89
* 17 142
= 59 1487
imp 1488 89
all 1489
imp 1490 89
* 17 127
= 59 1492
imp 1493 89
all 1494
imp 1495 89
imp 1491 1496
imp 1486 1497
imp 1481 1498
all 1499
all 1500
all 1501
all 1502
all 1503
imp 119 927
all 1505
all 1506
imp 371 946
imp 503 1508
all 1509
= 55 17
imp 1511 89
all 1512
imp 1513 89
imp 371 945
imp 503 1515
all 1516
imp 1517 89
imp 97 1518
imp 1519 89
imp 1520 89
imp 1514 1521
imp 1522 89
imp 1510 1523
all 1524
all 1525
imp 503 946
imp 371 1527
all 1528
= 59 436
imp 1530 89
all 1531
imp 1532 89
imp 1533 503
imp 503 1533
imp 1535 89
imp 1534 1536
imp 1537 89
imp 1529 1538
all 1539
all 1540
all 1541
imp 584 946
imp 371 1543
all 1544
imp 1533 371
imp 371 1533
imp 1547 89
imp 1546 1548
imp 1549 89
imp 1545 1550
all 1551
all 1552
all 1553
= 247 127
imp 1555 89
all 1556
imp 1557 89
imp 953 1126
imp 584 1559
all 1560
imp 1561 89
imp 1558 1562
imp 1563 89
imp 345 89
imp 1565 1194
imp 349 1566
imp 1566 349
imp 1568 89
imp 1567 1569
imp 1570 89
imp 1564 1571
all 1572
all 1573
all 1574
= 247 17
imp 1576 89
all 1577
imp 1578 89
imp 953 1146
imp 503 1580
all 1581
imp 1582 89
imp 1579 1583
imp 1584 89
= 1252 5
imp 1586 89
all 1587
imp 1588 89
imp 1589 1277
imp 875 1590
all 1591
all 1592
imp 1585 1593
all 1594
all 1595
imp 770 1053
all 1597
all 1598
imp 1599 864
imp 1600 89
imp 1601 89
imp 262 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
hyp
spec 922 5 1614
spec 1613 1 1615
= 1219 5
imp 1617 89
all 1618
imp 1619 89
= 1219 142
imp 1621 89
all 1622
imp 1623 89
imp 1620 1624
imp 1083 1625
* 5 810
s 1627
+ 1628 1
= 1629 288
imp 1630 89
all 1631
imp 1632 89
+ 293 1627
= 142 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 281 1641
imp 770 1642
all 1643
all 1644
imp 1645 864
imp 1646 89
imp 1647 89
imp 262 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
* 599 1
= 1657 5
imp 1658 89
all 1659
imp 1660 89
= 1657 282
imp 1662 89
all 1663
imp 1664 89
imp 1661 1665
imp 1656 1666
all 1667
= 247 142
imp 1669 89
all 1670
imp 1671 89
= 1 142
imp 953 1673
imp 455 1674
all 1675
imp 1676 89
imp 1672 1677
imp 1678 89
= 247 282
imp 1680 89
all 1681
imp 1682 89
= 1 282
imp 953 1684
imp 1472 1685
all 1686
imp 1687 89
imp 1683 1688
imp 1689 89
* 606 1
= 1691 5
imp 1692 89
all 1693
imp 1694 89
= 1691 127
imp 1696 89
all 1697
imp 1698 89
imp 1695 1699
imp 875 1700
all 1701
all 1702
imp 1690 1703
spec 1595 127 1614
spec 1704 17 1705
mp 1679 1706 1614
spec 1668 5 1707
spec 1626 1 1708
mp 875 1709 1614
imp 1083 1620
spec 1711 1 1614
mp 875 1712 1614
mp 1589 1710 1713
mp 1277 1614 1714
intro 1715
gen 1716
mp 920 1616 1717
intro 1718
dne 1719
intro 1720
intro 1721
gen 1722
gen 1723
gen 1724
intro 1725
imp 1033 1590
all 1727
imp 1592 1728
all 1729
imp 1194 345
imp 1006 1731
all 1732
ind 1592
= 341 51
imp 1735 89
all 1736
imp 1737 89
spec 962 17 1614
mp 1564 1739 1614
imp 266 860
all 1741
all 1742
imp 1743 995
imp 1744 89
imp 1745 89
imp 262 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 946
spec 1008 5 1614
spec 1755 1 1756
mp 1006 1757 1614
subst 1589 1 51 1758 1614
mp 1738 1740 1759
intro 1760
dne 1761
intro 1762
intro 1763
gen 1764
mp 1733 1734 1765
s 606
= 184 1767
imp 1768 89
all 1769
imp 1770 89
imp 1771 1053
all 1772
all 1773
s 650
* 1775 5
s 1776
= 752 1777
imp 1778 89
all 1779
imp 1780 89
* 1 1777
+ 1782 127
= 17 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
imp 1781 1788
imp 1789 89
imp 1790 89
imp 1774 1791
imp 1792 89
imp 1793 89
imp 262 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
= 184 777
imp 1803 89
all 1804
imp 1805 89
imp 1806 1642
all 1807
all 1808
* 876 5
s 1810
= 752 1811
imp 1812 89
all 1813
imp 1814 89
* 1 1811
+ 1816 127
= 17 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1815 1822
imp 1823 89
imp 1824 89
imp 1809 1825
imp 1826 89
imp 1827 89
imp 262 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
* 1 142
= 5 1837
imp 1838 89
imp 1836 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1802 1844
imp 880 1642
all 1846
all 1847
imp 1848 1022
imp 1849 89
imp 1850 89
imp 262 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
v n10
* 5 1860
s 1861
+ 1862 1
= 1863 288
imp 1864 89
all 1865
imp 1866 89
+ 293 1861
= 142 1868
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
imp 1867 1873
imp 1874 89
imp 281 1875
imp 1037 1876
all 1877
all 1878
imp 1879 1072
imp 1880 89
imp 1881 89
imp 262 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
* 1 282
= 5 1891
imp 1892 89
imp 1890 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1859 1898
all 1899
spec 1094 17 1614
spec 1900 5 1901
spec 1845 1 1902
mp 1033 1903 1614
imp 1620 89
* 5 142
= 1219 1906
imp 1907 89
all 1908
imp 1909 89
imp 1905 1624
imp 1910 1911
imp 1911 1910
imp 1913 89
imp 1912 1914
= 247 599
imp 1916 89
all 1917
imp 1918 89
= 59 606
imp 1920 89
all 1921
imp 1922 89
= 1 599
imp 953 1924
imp 1923 1925
all 1926
imp 1927 89
imp 1919 1928
imp 1929 89
= 1657 69
imp 1931 89
all 1932
imp 1933 89
= 1657 17
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1939 1661
imp 1934 1940
imp 1940 1934
imp 1942 89
imp 1941 1943
imp 1944 89
imp 1930 1945
= 247 606
imp 1947 89
all 1948
imp 1949 89
= 59 777
imp 1951 89
all 1952
imp 1953 89
= 1 606
imp 953 1955
imp 1954 1956
all 1957
imp 1958 89
imp 1950 1959
imp 1960 89
= 1691 69
imp 1962 89
all 1963
imp 1964 89
= 1691 17
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1970 1695
imp 1965 1971
imp 1971 1965
imp 1973 89
imp 1972 1974
imp 1975 89
imp 1961 1976
all 1977
spec 1574 142 1614
spec 1978 1 1979
spec 1946 127 1980
mp 1690 1981 1614
mp 1912 1614 1614
intro 1983
intro 1984
mp 1915 1982 1985
intro 1986
dne 1987
subst 1661 5 1084 1614 1614
mp 1910 1988 1989
mp 1905 1990 1614
mp 1624 1614 1991
intro 1992
imp 1836 1666
spec 1994 1 1614
mp 1083 1995 1614
mp 1620 1996 1614
mp 1624 1614 1997
intro 1998
mp 1905 1993 1999
intro 2000
dne 2001
intro 2002
mp 1085 1614 1614
intro 2004
intro 2005
mp 1087 1614 2006
intro 2007
dne 2008
mp 1085 2003 2009
intro 2010
mp 1083 1614 1614
intro 2012
intro 2013
mp 1087 1614 2014
intro 2015
dne 2016
mp 1083 2011 2017
intro 2018
mp 1088 2019 1614
mp 1624 1614 2020
intro 2021
gen 2022
mp 1090 1904 2023
intro 2024
dne 2025
intro 2026
intro 2027
gen 2028
intro 2029
gen 2030
mp 1730 1766 2031
intro 2032
gen 2033
gen 2034
mp 1596 1726 2035
intro 2036
imp 349 1194
imp 1194 349
imp 2039 89
imp 2038 2040
imp 584 1527
all 2042
imp 455 946
imp 371 2044
all 2045
= 59 161
imp 2047 89
all 2048
imp 2049 89
imp 2050 371
imp 371 2050
imp 2052 89
imp 2051 2053
imp 2054 89
imp 2046 2055
all 2056
spec 1553 5 1614
spec 2057 1 2058
spec 1551 17 2059
mp 1676 1614 1614
intro 2061
intro 2062
mp 1678 1614 2063
intro 2064
dne 2065
spec 1675 1 2066
mp 584 2067 1614
mp 953 2068 1614
subst 584 1 127 2069 1614
mp 1277 1614 2070
intro 2071
dne 2072
intro 2073
intro 2074
gen 2075
mp 2043 2060 2076
mp 2038 1614 1614
intro 2078
intro 2079
mp 2041 2077 2080
intro 2081
dne 2082
mp 349 2083 1614
intro 2084
intro 2085
mp 1567 1614 2086
= 1 69
* 1 17
= 70 2089
spec 66 5 1614
spec 2090 1 2091
refl 59
law 2093
subst 2088 59 64 2092 2094
= 1252 17
imp 2096 89
all 2097
imp 2098 89
= 1252 69
imp 2100 89
all 2101
imp 2102 89
imp 2099 2103
= 1219 17
imp 2105 89
all 2106
imp 2107 89
= 1219 69
imp 2109 89
all 2110
imp 2111 89
imp 2108 2112
all 2113
spec 352 17 1614
spec 2114 1 2115
spec 2104 5 2116
mp 1565 1614 1614
mp 1194 2117 2118
subst 1589 64 59 2095 2119
mp 349 1614 2120
intro 2121
= 1252 163
imp 2123 89
all 2124
imp 2125 89
imp 1277 2126
spec 2114 5 2115
spec 2127 1 2128
mp 345 2129 1614
mp 349 1614 2130
intro 2131
mp 1565 2122 2132
intro 2133
dne 2134
intro 2135
mp 1568 2087 2136
intro 2137
intro 2138
gen 2139
gen 2140
gen 2141
mp 1575 2037 2142
intro 2143
imp 1496 371
imp 371 1496
imp 2146 89
imp 2145 2147
* 127 142
= 59 2149
imp 2150 89
all 2151
imp 2152 89
imp 2153 503
imp 503 2153
imp 2155 89
imp 2154 2156
imp 2157 89
imp 2046 2158
imp 2050 584
imp 584 2050
imp 2161 89
imp 2160 2162
imp 2163 89
imp 1529 2164
all 2165
spec 1541 5 1614
spec 2166 17 2167
spec 2159 1 2168
mp 1545 2169 1614
mp 2145 1614 1614
intro 2171
intro 2172
mp 2148 2170 2173
intro 2174
dne 2175
* 5 17
= 341 1084
spec 66 17 1614
spec 2178 5 2179
subst 927 69 2177 2180 1614
mp 1496 2176 2181
intro 2182
mp 1546 1614 2183
= 1 436
refl 69
law 2186
subst 2185 69 2177 2180 2187
= 70 127
imp 2189 89
all 2190
imp 2191 89
= 70 163
imp 2193 89
all 2194
imp 2195 89
imp 2192 2196
spec 352 1 1614
spec 351 5 2198
spec 2197 17 2199
mp 371 2200 1614
subst 927 2177 69 2188 2201
intro 2202
mp 1547 2184 2203
intro 2204
intro 2205
gen 2206
gen 2207
gen 2208
mp 1554 2144 2209
intro 2210
* 17 51
spec 53 17 1614
= 59 163
imp 2214 89
all 2215
imp 2216 89
imp 503 945
imp 371 2218
all 2219
imp 2220 89
imp 1514 2221
imp 2222 89
imp 2223 89
imp 97 2224
imp 2225 89
= 55 127
imp 2227 89
all 2228
imp 2229 89
imp 584 945
imp 503 2231
all 2232
imp 2233 89
imp 2230 2234
imp 2235 89
imp 2236 89
imp 1514 2237
imp 2238 89
= 59 1346
imp 2240 89
all 2241
imp 2242 89
* 142 51
= 59 2244
imp 2245 89
all 2246
imp 2247 89
imp 2243 2248
imp 2050 2249
imp 2239 2250
= 55 142
imp 2252 89
all 2253
imp 2254 89
imp 455 945
imp 584 2256
all 2257
imp 2258 89
imp 2255 2259
imp 2260 89
imp 2261 89
imp 2230 2262
imp 2263 89
= 59 2212
imp 2265 89
all 2266
imp 2267 89
imp 1491 2268
imp 1496 2269
imp 2264 2270
all 2271
imp 1472 584
imp 455 2273
all 2274
imp 2275 89
imp 1464 2276
imp 2277 89
imp 2278 89
imp 1468 2279
imp 2280 89
imp 1486 1496
imp 1491 2282
imp 2281 2283
all 2284
all 2285
spec 1503 1 1614
spec 1502 5 2287
spec 2286 51 2288
spec 2272 17 2289
spec 2251 1 2290
spec 1525 1 1614
spec 1524 5 2292
mp 1529 2293 1614
mp 2226 2291 2294
= 2089 70
spec 2215 17 1614
= 1 163
spec 2178 1 2179
refl 70
law 2300
subst 2298 70 2089 2299 2301
mp 2296 2297 2302
intro 2303
mp 2217 2295 2304
mp 1533 2305 1614
subst 927 2212 17 2213 2306
intro 2307
mp 1534 1614 2308
= 70 142
imp 2310 89
all 2311
imp 2312 89
= 70 1250
imp 2314 89
all 2315
imp 2316 89
imp 2313 2317
spec 351 17 2198
spec 2318 5 2319
mp 503 2320 1614
intro 2321
mp 1535 2309 2322
intro 2323
intro 2324
gen 2325
gen 2326
gen 2327
mp 1542 2211 2328
intro 2329
spec 97 5 1614
mp 1514 1614 2331
spec 97 1 1614
mp 97 1614 2333
spec 1506 1 1614
spec 1505 51 2335
spec 2042 1 1614
mp 503 2337 1614
mp 371 2338 1614
mp 946 2336 2339
intro 2340
intro 2341
gen 2342
mp 1517 2334 2343
intro 2344
mp 1520 2332 2345
intro 2346
intro 2347
gen 2348
gen 2349
mp 1526 2330 2350
intro 2351
spec 92 5 1614
subst 1194 5 1 1614 2353
intro 2354
gen 2355
gen 2356
mp 1507 2352 2357
intro 2358
imp 1145 89
* 127 599
= 59 2361
imp 2362 89
all 2363
imp 2364 89
= 59 884
imp 2366 89
all 2367
imp 2368 89
* 142 606
= 59 2370
imp 2371 89
all 2372
imp 2373 89
* 142 599
= 59 2375
imp 2376 89
all 2377
imp 2378 89
imp 2379 371
imp 2374 2380
all 2381
imp 2382 89
imp 2369 2383
imp 2384 89
imp 2385 89
imp 2365 2386
imp 2387 89
imp 2388 89
all 2389
* 282 777
= 59 2391
imp 2392 89
all 2393
imp 2394 89
imp 2395 1165
all 2396
imp 2397 89
imp 371 2398
imp 2399 89
imp 2400 89
imp 2374 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
* 5 127
spec 1439 1906 1614
spec 2406 2407 2408
= 70 2149
imp 2410 89
all 2411
imp 2412 89
= 341 884
imp 2414 89
all 2415
imp 2416 89
= 341 2361
imp 2418 89
all 2419
imp 2420 89
mp 2385 1614 1614
intro 2422
intro 2423
mp 2387 1614 2424
intro 2425
dne 2426
mp 2382 1614 1614
intro 2428
intro 2429
mp 2384 2427 2430
intro 2431
dne 2432
spec 2381 17 2433
= 1482 1482
spec 2419 282 1614
refl 1482
law 2437
mp 2435 2436 2438
intro 2439
mp 2421 2434 2440
= 1487 1487
spec 2415 142 1614
refl 1487
law 2444
mp 2442 2443 2445
intro 2446
mp 2417 2441 2447
* 142 282
= 341 2449
imp 2450 89
all 2451
imp 2452 89
= 70 2449
imp 2454 89
all 2455
imp 2456 89
imp 1194 1589
imp 1277 2458
imp 927 1620
imp 2108 2460
all 2461
spec 1444 17 1614
spec 2462 5 2463
spec 2459 2149 2464
= 341 2375
imp 2466 89
all 2467
imp 2468 89
= 341 2370
imp 2470 89
all 2471
imp 2472 89
* 282 606
= 59 2474
imp 2475 89
all 2476
imp 2477 89
imp 2478 503
imp 2395 2479
= 70 2375
imp 2481 89
all 2482
imp 2483 89
all 2480
imp 2485 89
imp 2484 2486
= 70 2370
imp 2488 89
all 2489
imp 2490 89
imp 2487 89
imp 2492 89
imp 2491 2493
mp 2492 1614 1614
intro 2495
intro 2496
mp 2494 1614 2497
intro 2498
dne 2499
mp 2485 1614 1614
intro 2501
intro 2502
mp 2487 2500 2503
intro 2504
dne 2505
spec 2480 17 2506
mp 2473 2507 1614
mp 2469 2508 1614
mp 345 2465 2509
* 282 599
= 59 2511
imp 2512 89
all 2513
imp 2514 89
* 282 17
* 2516 1
= 2517 1217
imp 2518 89
all 2519
imp 2520 89
imp 927 2521
* 599 17
* 2523 1
* 599 5
= 2524 2525
imp 2526 89
all 2527
imp 2528 89
imp 927 2529
all 2530
spec 1453 127 1614
spec 2531 1 2532
spec 2522 142 2533
imp 1923 1472
imp 1954 2535
= 1219 599
imp 2537 89
all 2538
imp 2539 89
all 2536
imp 2541 89
imp 2540 2542
= 1219 606
imp 2544 89
all 2545
imp 2546 89
imp 2543 89
imp 2548 89
imp 2547 2549
mp 2548 1614 1614
intro 2551
intro 2552
mp 2550 1614 2553
intro 2554
dne 2555
mp 2541 1614 1614
intro 2557
intro 2558
mp 2543 2556 2559
intro 2560
dne 2561
spec 2536 1 2562
* 1250 1
= 2564 2370
imp 2565 89
all 2566
imp 2567 89
imp 1399 89
= 142 0
imp 2570 89
imp 2521 927
imp 2571 2572
= 282 0
imp 2574 89
imp 2529 927
imp 2575 2576
all 2577
spec 1459 127 1614
spec 2578 1 2579
spec 2573 599 2580
mp 2569 2581 1614
= 1 1250
refl 341
law 2584
subst 2583 341 5 1614 2585
mp 2491 1614 1614
intro 2587
intro 2588
mp 2494 1614 2589
intro 2590
dne 2591
subst 2395 5 341 2586 2592
mp 2568 2582 2593
mp 1923 2563 2594
= 2564 2375
imp 2596 89
all 2597
imp 2598 89
spec 2573 282 2580
mp 2569 2600 1614
mp 2484 1614 1614
intro 2602
intro 2603
mp 2487 2500 2604
intro 2605
dne 2606
subst 2478 5 341 2586 2607
mp 2599 2601 2608
mp 1472 2595 2609
mp 455 2534 2610
subst 2515 341 5 1614 2611
mp 2457 2510 2612
mp 2453 1614 2613
intro 2614
gen 2615
mp 1193 2448 2616
intro 2617
dne 2618
mp 2413 1614 2619
intro 2620
gen 2621
mp 2390 2409 2622
intro 2623
dne 2624
mp 1496 1614 2625
intro 2626
= 1 1492
= 1084 0
refl 5
law 2630
subst 1146 5 0 1614 2631
spec 49 17 1614
subst 2629 0 5 2632 2633
refl 2177
law 2635
subst 2628 2177 0 2634 2636
spec 102 1 1614
subst 927 0 2177 2637 2638
mp 1496 1614 2639
intro 2640
mp 2360 2627 2641
intro 2642
dne 2643
intro 2644
intro 2645
intro 2646
gen 2647
gen 2648
gen 2649
gen 2650
gen 2651
mp 1504 2359 2652
intro 2653
spec 343 1 1614
= 142 208
imp 2656 89
all 2657
spec 213 127 1614
mp 2569 2659 1614
= 163 17
* 163 208
= 2662 235
* 161 208
* 127 208
= 2664 2665
= 161 127
imp 2666 2667
* 282 127
* 2669 208
= 2670 236
= 2669 5
imp 2671 2672
all 2673
spec 244 163 1614
spec 2674 17 2675
spec 2668 1 2676
* 161 1
= 2678 341
* 161 282
= 2680 1
* 1346 5
* 282 142
* 2683 17
= 2684 1
= 1219 1891
spec 66 142 1614
spec 2686 17 2687
subst 2685 161 1487 2688 1614
* 5 2149
= 1 2684
* 2149 5
* 2449 17
= 2693 1
* 127 1906
* 142 1482
= 2696 1
* 2407 142
* 1487 1
* 17 1252
= 2699 2700
* 163 1
* 127 59
= 2702 2703
all 2704
spec 86 5 1614
spec 2705 127 2706
spec 2701 142 2707
* 163 142
= 2680 1891
= 1252 1837
spec 66 127 1614
spec 2711 5 2712
refl 2709
law 2714
subst 2710 163 2407 2713 2715
= 1 2680
* 142 70
= 2678 2718
* 1217 1
* 282 59
= 2720 2721
all 2722
spec 86 127 1614
spec 2723 5 2724
spec 2719 142 2725
subst 2717 2709 2695 2726 2715
subst 2697 2709 2698 2716 2727
subst 2697 2698 2690 2708 2728
* 127 1250
* 142 2516
= 2731 1252
spec 2686 5 2687
refl 2730
law 2734
subst 2732 1250 1906 2733 2735
* 2449 1
* 142 1219
= 2737 2738
spec 2723 142 2724
spec 2739 5 2740
subst 2694 2730 2695 2736 2741
subst 2694 2695 2690 2729 2742
= 2684 2089
spec 2686 127 2687
refl 2682
law 2746
subst 2744 1346 2149 2745 2747
subst 2685 2692 2690 2743 2748
subst 2691 2682 2690 2749 2747
subst 2681 2698 2690 2708 2716
subst 2681 2690 2682 2750 2751
subst 2681 2682 1487 2689 2752
subst 2679 142 208 1614 2753
mp 2663 2677 2754
mp 2661 1614 2755
intro 2756
gen 2757
mp 2658 2660 2758
intro 2759
dne 2760
mp 924 2655 2761
intro 2762
mp 345 1614 2763
intro 2764
gen 2765
mp 1449 1614 2766
intro 2767
dne 2768
intro 2769
intro 2770
gen 2771
gen 2772
gen 2773
mp 1460 2654 2774
intro 2775
* 1346 1
= 2777 161
imp 2778 89
all 2779
imp 2780 89
spec 2779 1 1614
= 2682 1
* 127 70
* 142 163
= 2785 1252
refl 2784
law 2787
subst 2786 70 5 1614 2788
* 1 1492
= 1 2785
= 2785 1
* 127 2089
* 142 2407
= 2794 1
* 1 436
* 5 1346
= 2797 59
spec 2711 17 2712
refl 2796
law 2800
subst 2798 436 1492 2799 2801
* 1084 17
* 1906 1
* 5 1252
= 2804 2805
spec 86 1 1614
spec 85 127 2807
spec 2806 17 2808
* 341 17
* 1250 127
= 2811 1084
spec 2711 1 2712
refl 2810
law 2814
subst 2812 341 1084 2813 2815
= 1 2811
* 142 59
= 2564 2818
spec 2723 1 2724
spec 2819 17 2820
subst 2817 2810 2793 2821 2815
subst 2795 2810 2803 2816 2822
subst 2795 2803 2796 2809 2823
subst 2795 2796 2790 2802 2824
subst 2786 70 2089 2299 2788
subst 2792 2793 2790 2825 2826
subst 2791 2784 2790 2827 2788
* 1492 1
= 2692 1
* 17 1084
= 2695 1
* 2089 127
* 2407 1
* 5 341
= 2834 2835
spec 85 17 2807
spec 2836 127 2837
* 70 127
= 2709 1837
refl 2839
law 2841
subst 2840 70 2089 2299 2842
= 1 2709
all 2819
spec 86 17 1614
spec 2845 1 2846
spec 2704 127 2847
subst 2844 2839 2831 2848 2842
subst 2832 2839 2833 2843 2849
subst 2832 2833 2790 2838 2850
* 17 341
= 2730 341
refl 2852
law 2854
subst 2853 341 1084 2813 2855
* 2149 1
* 127 1252
= 2857 2858
spec 2845 127 2846
spec 2859 1 2860
subst 2830 2852 2831 2856 2861
subst 2830 2831 2790 2851 2862
= 2682 64
refl 1446
law 2865
subst 2864 436 1492 2799 2866
subst 2783 2829 2790 2863 2867
subst 2783 2790 2784 2828 2868
subst 2783 2784 163 2789 2869
mp 1447 2782 2870
intro 2871
mp 2781 1614 2872
intro 2873
gen 2874
mp 926 1614 2875
intro 2876
dne 2877
intro 2878
gen 2879
gen 2880
gen 2881
mp 1454 2776 2882
intro 2883
= 1219 127
imp 2885 89
all 2886
imp 2887 89
= 2818 17
spec 2886 59 1614
* 282 69
= 2891 1
* 2516 5
= 2893 1
= 2893 64
refl 2564
law 2896
subst 2895 1250 127 1614 2897
subst 2894 341 17 1614 2898
= 1 2893
* 282 70
= 2517 2901
* 2525 1
* 599 59
= 2903 2904
all 2905
spec 86 142 1614
spec 2906 5 2907
spec 2902 1 2908
subst 2900 2564 2818 2909 2897
subst 2892 2564 17 2899 2910
mp 2889 2890 2911
intro 2912
mp 2888 1614 2913
intro 2914
gen 2915
mp 344 1614 2916
intro 2917
dne 2918
mp 2099 1614 2919
intro 2920
gen 2921
mp 344 1614 2922
intro 2923
dne 2924
intro 2925
intro 2926
gen 2927
gen 2928
gen 2929
mp 1445 2884 2930
intro 2931
= 25 17
imp 2933 89
all 2934
imp 2935 89
= 128 127
imp 2937 89
all 2938
imp 2939 89
imp 455 1165
all 2941
imp 2942 89
imp 371 2943
imp 2944 89
imp 2945 89
imp 584 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2940 2951
= 25 142
imp 2953 89
all 2954
imp 2955 89
imp 2956 1434
all 2957
spec 1437 5 1614
spec 2958 5 2959
spec 2952 1 2960
spec 107 5 1614
mp 2936 2961 2962
gen 2963
gen 2964
mp 1440 2932 2965
intro 2966
= 25 386
imp 2968 89
all 2969
imp 2970 89
imp 2971 1434
all 2972
all 2973
imp 1437 2974
all 2975
= 25 0
imp 2977 89
all 2978
imp 2979 89
imp 2980 1434
all 2981
all 2982
ind 1437
imp 503 1101
all 2985
imp 2986 89
imp 92 2987
imp 2988 89
imp 2989 89
imp 371 2990
imp 2991 89
spec 1432 1 1614
= 70 17
imp 2994 89
all 2995
imp 2996 89
imp 503 503
imp 371 2998
all 2999
imp 3000 89
imp 2997 3001
imp 3002 89
imp 3003 89
imp 927 3004
imp 3005 89
spec 1099 5 1614
mp 2980 3007 1614
subst 1146 5 0 3008 2631
spec 1109 1 1614
subst 3006 0 5 3009 3010
mp 2992 2993 3011
intro 3012
intro 3013
gen 3014
gen 3015
mp 2983 2984 3016
imp 1125 954
= 1128 17
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 510 3023
imp 3024 89
imp 580 3025
imp 3026 89
imp 3018 3027
imp 3028 89
imp 3029 89
all 3030
spec 1163 1 1614
spec 1162 5 3032
imp 1425 89
all 3034
imp 3035 89
imp 1303 89
all 3037
= 25 282
imp 3039 89
all 3040
imp 3041 89
imp 3042 1434
= 25 599
imp 3044 89
all 3045
imp 3046 89
imp 3047 1434
all 3048
spec 3049 1 1614
spec 3043 17 3050
= 7 648
imp 3052 89
all 3053
imp 3054 89
spec 355 1 1614
spec 354 127 3056
= 128 648
imp 3058 89
all 3059
imp 3060 89
imp 722 201
imp 1405 3062
= 752 17
imp 3064 89
all 3065
imp 3066 89
= 752 5
imp 3068 89
all 3069
imp 3070 89
imp 123 3071
imp 3067 3072
all 3073
spec 140 208 1614
spec 3074 17 3075
spec 3063 386 3076
mp 3026 1614 1614
intro 3078
intro 3079
mp 3028 1614 3080
intro 3081
dne 3082
= 0 17
imp 3084 89
= 2 127
imp 3086 89
all 3087
imp 3088 89
= 0 1
imp 3090 89
imp 3091 332
imp 112 3092
spec 225 0 1614
spec 3093 17 3094
spec 112 17 1614
mp 3089 3095 3096
refl 0
law 3098
subst 206 0 17 1614 3099
mp 1125 1614 3100
intro 3101
mp 3085 3097 3102
mp 580 3083 3103
mp 510 1614 1614
intro 3105
intro 3106
mp 3024 3104 3107
intro 3108
dne 3109
mp 510 3077 3110
mp 3061 3111 1614
mp 3055 3057 3112
mp 451 3051 3113
imp 1472 1287
all 3115
imp 3116 89
imp 584 3117
imp 3118 89
imp 3119 89
imp 455 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
spec 3123 1 1614
= 17 127
imp 2570 3127
= 319 282
imp 3129 89
all 3130
imp 3131 89
+ 1219 127
= 3133 142
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 1345 3138
imp 3139 89
imp 3132 3140
imp 3141 89
imp 3128 3142
imp 3143 89
imp 1472 371
imp 584 3145
all 3146
imp 3147 89
imp 455 3148
imp 3149 89
imp 3150 89
imp 503 3151
imp 3152 89
imp 3153 3122
imp 3144 3154
= 5 142
imp 2574 3156
= 319 599
imp 3158 89
all 3159
imp 3160 89
+ 1657 17
= 3162 282
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 770 3167
imp 3168 89
imp 3161 3169
imp 3170 89
imp 3157 3171
imp 3172 89
imp 1923 371
imp 503 3174
all 3175
imp 3176 89
imp 1472 3177
imp 3178 89
imp 3179 89
imp 371 3180
imp 3181 89
imp 1923 3145
all 3183
imp 3184 89
imp 455 3185
imp 3186 89
imp 3187 89
imp 1472 3188
imp 3189 89
imp 3182 3190
imp 3173 3191
all 3192
= 599 0
imp 3194 1400
= 319 606
imp 3196 89
all 3197
imp 3198 89
+ 1691 17
= 3200 127
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 1037 3205
imp 3206 89
imp 3199 3207
imp 3208 89
imp 3195 3209
imp 3210 89
imp 1954 371
imp 503 3212
all 3213
imp 3214 89
imp 1923 3215
imp 3216 89
imp 3217 89
imp 371 3218
imp 3219 89
imp 1954 1174
all 3221
imp 3222 89
imp 503 3223
imp 3224 89
imp 3225 89
imp 1923 3226
imp 3227 89
imp 3220 3228
imp 3211 3229
all 3230
all 3231
spec 1430 127 1614
spec 3232 17 3233
spec 3193 5 3234
spec 3155 1 3235
mp 1417 3236 1614
mp 1303 3237 1614
mp 1425 3126 3238
intro 3239
mp 3125 1614 3240
intro 3241
gen 3242
mp 3038 3114 3243
intro 3244
dne 3245
mp 3036 1614 3246
intro 3247
gen 3248
mp 3031 3033 3249
intro 3250
dne 3251
mp 1434 1614 3252
intro 3253
subst 3006 0 5 2632 3010
mp 2992 2993 3255
intro 3256
mp 1434 1614 3257
intro 3258
mp 2360 3254 3259
intro 3260
dne 3261
intro 3262
gen 3263
gen 3264
intro 3265
gen 3266
mp 2976 3017 3267
mp 1438 2967 3268
intro 3269
imp 455 3145
all 3271
imp 3272 89
imp 455 3273
imp 3274 89
imp 3275 89
imp 584 3276
imp 3277 89
imp 3278 3122
imp 1472 1165
all 3280
imp 3281 89
imp 371 3282
imp 3283 89
imp 3284 89
imp 455 3285
imp 3286 89
imp 503 3145
all 3288
imp 3289 89
imp 455 3290
imp 3291 89
imp 3292 89
imp 371 3293
imp 3294 89
imp 3287 3295
all 3296
spec 1185 17 1614
spec 3297 127 3298
spec 3279 1 3299
+ 142 1219
= 1228 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
+ 142 2525
+ 282 1657
= 3309 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3153 3278
imp 3317 3318
* 606 5
+ 282 3320
+ 127 1691
= 3321 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 455 3174
all 3330
imp 3331 89
imp 1472 3332
imp 3333 89
imp 3334 89
imp 584 3335
imp 3336 89
imp 3337 3182
imp 3329 3338
all 3339
* 777 5
+ 142 3341
* 777 1
+ 127 3343
= 3342 3344
imp 3345 89
all 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 584 3212
all 3352
imp 3353 89
imp 1923 3354
imp 3355 89
imp 3356 89
imp 503 3357
imp 3358 89
imp 3359 3220
imp 3351 3360
all 3361
all 3362
spec 1308 127 1614
spec 3363 5 3364
spec 3340 17 3365
spec 3319 1 3366
imp 2570 1126
+ 1219 5
= 3369 142
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
imp 1355 3374
imp 3375 89
imp 3132 3376
imp 3377 89
imp 3368 3378
imp 3379 89
+ 17 2525
= 3381 3310
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3380 3388
imp 1145 1673
= 1148 282
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
imp 466 3395
imp 3396 89
imp 328 3397
imp 3398 89
imp 3390 3399
imp 3400 89
+ 599 341
= 1205 3402
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3401 3409
all 3410
spec 1397 17 1614
spec 3411 127 3412
spec 3389 5 3413
mp 1417 3414 1614
mp 3308 3367 3415
mp 1303 3416 1614
mp 1295 3300 3417
intro 3418
intro 3419
gen 3420
gen 3421
gen 3422
gen 3423
mp 1431 3270 3424
intro 3425
imp 1125 206
+ 163 1
= 3428 142
imp 3429 89
imp 1314 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 580 3435
imp 3436 89
imp 3427 3437
imp 3438 89
imp 3439 89
all 3440
= 1111 282
imp 3442 89
imp 510 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 328 3448
imp 3449 89
imp 1332 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
spec 1340 17 1614
spec 3455 5 3456
+ 282 1252
= 1251 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
all 3463
imp 3464 89
spec 3463 1 1614
+ 5 70
* 17 0
+ 127 3468
= 3467 3469
spec 1389 0 1614
= 1205 1
+ 163 17
= 3473 1
* 127 0
+ 142 3475
= 1 3476
= 3476 1
+ 127 0
add0 127
law 3480
= 3476 143
mul0 17
law 3483
refl 3469
law 3485
subst 3482 3468 0 3484 3486
subst 3478 3479 127 3481 3487
subst 3477 3469 127 3488 3486
= 5 127
imp 1125 3490
+ 341 17
= 3492 142
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 827 3497
imp 3498 89
imp 580 3499
imp 3500 89
imp 3491 3501
imp 3502 89
imp 1399 1145
= 162 282
imp 3505 89
imp 1355 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 447 3511
imp 3512 89
imp 3504 3513
imp 3514 89
imp 1399 1673
+ 1252 5
= 3517 282
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 1314 3522
imp 3523 89
imp 447 3524
imp 3525 89
imp 3516 3526
imp 3527 89
imp 3528 3429
imp 3515 3529
imp 2570 1145
= 7 599
imp 3532 89
all 3533
imp 3534 89
+ 2516 1
= 3536 599
imp 3537 89
imp 3535 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3132 3543
imp 3544 89
imp 3531 3545
imp 3546 89
imp 2570 1684
= 3369 599
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 1355 3553
imp 3554 89
imp 3132 3555
imp 3556 89
imp 3548 3557
imp 3558 89
imp 3559 1357
imp 3547 3560
all 3561
= 1315 606
imp 3563 89
imp 1314 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 580 3569
imp 3570 89
imp 1310 3571
imp 3572 89
imp 1125 1924
= 1128 606
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
imp 510 3579
imp 3580 89
imp 580 3581
imp 3582 89
imp 3574 3583
imp 3584 89
= 1111 599
imp 3585 3586
imp 3573 3587
all 3588
all 3589
spec 1385 127 1614
spec 3590 17 3591
spec 3562 1 3592
spec 3530 5 3593
mp 3439 3594 1614
mp 3503 3595 1614
subst 3474 127 3469 3489 3596
+ 2089 5
= 1 3473
= 3473 42
refl 1148
law 3601
subst 3600 70 2089 2299 3602
subst 3599 1148 3598 3603 3602
+ 5 2089
= 25 42
spec 15 5 1614
spec 3606 2089 3607
= 1205 25
refl 3467
law 3610
subst 3609 70 2089 2299 3611
subst 3472 3605 3598 3608 3612
subst 3472 3598 1148 3604 3613
subst 3472 1148 3469 3597 3614
mp 3470 3471 3615
intro 3616
mp 1391 3466 3617
intro 3618
mp 3465 1614 3619
intro 3620
gen 3621
mp 3441 3457 3622
intro 3623
dne 3624
intro 3625
gen 3626
gen 3627
gen 3628
mp 1398 3426 3629
intro 3630
imp 1399 1125
+ 1346 1
= 3633 282
imp 3634 89
imp 1355 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 447 3640
imp 3641 89
imp 3632 3642
imp 3643 89
imp 3528 1319
imp 3644 3645
imp 447 3646
imp 3559 1360
imp 3547 3648
imp 3132 3649
all 3650
imp 3586 89
imp 510 3652
imp 3653 89
imp 3585 3654
imp 3573 3655
imp 580 3656
all 3657
all 3658
spec 1379 127 1614
spec 3659 17 3660
spec 3651 5 3661
spec 3647 1 3662
mp 580 3663 3103
mp 1326 3664 1614
mp 1139 3665 1614
mp 1112 1614 1614
intro 3667
intro 3668
mp 1114 3666 3669
intro 3670
dne 3671
mp 1112 1614 3672
intro 3673
= 532 1
mp 1127 1614 1614
intro 3676
intro 3677
mp 1138 1614 3678
intro 3679
dne 3680
mp 1125 3681 1614
spec 3 1 1614
= 532 13
= 436 1
* 0 5
spec 49 5 1614
= 436 2089
subst 3688 17 0 1614 2187
subst 3685 3686 0 3687 3689
refl 1111
law 3691
subst 3684 69 0 3690 3692
subst 3675 2 1 3683 3693
subst 3675 1 127 3682 3694
mp 1112 1614 3695
intro 3696
mp 1455 3674 3697
intro 3698
dne 3699
intro 3700
intro 3701
gen 3702
gen 3703
gen 3704
gen 3705
mp 1386 3631 3706
intro 3707
mp 1323 1614 1614
intro 3709
intro 3710
mp 1325 1614 3711
intro 3712
dne 3713
mp 580 3714 1614
= 532 142
imp 3716 89
imp 1405 3717
imp 3718 89
= 1406 282
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 1405 3724
imp 3725 89
imp 1345 3721
imp 3727 89
+ 2683 1
= 3729 599
imp 3730 89
imp 3535 3731
imp 3732 89
= 127 1
imp 1400 89
imp 3734 3735
+ 1346 5
= 3737 282
imp 3738 89
imp 598 3739
imp 3740 89
= 752 599
imp 3742 89
all 3743
imp 3744 89
+ 2683 17
= 3746 599
imp 3747 89
imp 3745 3748
imp 3749 89
+ 1217 1
= 3751 599
imp 3752 89
imp 3535 3753
imp 3754 89
= 142 5
imp 3756 1363
imp 3757 89
imp 3755 3758
imp 3750 3759
= 649 606
imp 3761 89
all 3762
imp 3763 89
* 599 282
+ 3765 127
= 3766 606
imp 3767 89
imp 3764 3768
imp 3769 89
= 7 606
imp 3771 89
all 3772
imp 3773 89
+ 2525 1
= 3775 606
imp 3776 89
imp 3774 3777
imp 3778 89
= 282 5
imp 3734 89
imp 3780 3781
imp 3782 89
imp 3779 3783
imp 3770 3784
all 3785
= 752 777
imp 3787 89
all 3788
imp 3789 89
* 606 599
+ 3791 17
= 3792 777
imp 3793 89
imp 3790 3794
imp 3795 89
= 7 777
imp 3797 89
all 3798
imp 3799 89
+ 3320 1
= 3801 777
imp 3802 89
imp 3800 3803
imp 3804 89
= 599 5
imp 3806 1363
imp 3807 89
imp 3805 3808
imp 3796 3809
all 3810
all 3811
= 752 810
imp 3813 89
all 3814
imp 3815 89
* 777 127
+ 3817 17
= 3818 810
imp 3819 89
imp 3816 3820
imp 3821 89
= 7 810
imp 3823 89
all 3824
imp 3825 89
+ 3341 1
= 3827 810
imp 3828 89
imp 3826 3829
imp 3830 89
imp 3831 1365
imp 3822 3832
all 3833
all 3834
all 3835
= 1347 1860
imp 3837 89
imp 1345 3838
imp 3839 89
= 1356 1860
imp 3841 89
imp 1355 3842
imp 3843 89
imp 3844 1365
imp 3840 3845
all 3846
all 3847
all 3848
all 3849
spec 1372 282 1614
spec 3850 142 3851
spec 3836 127 3852
spec 3812 5 3853
spec 3786 1 3854
spec 3760 17 3855
mp 3741 3856 1614
mp 3728 3857 1614
mp 1400 1614 1614
intro 3859
intro 3860
mp 3736 3858 3861
intro 3862
dne 3863
subst 3733 5 17 3864 1614
intro 3865
mp 1345 1614 1614
mp 3720 3867 1614
intro 3868
mp 3728 3866 3869
mp 1351 1614 3870
intro 3871
gen 3872
mp 3722 1614 3873
intro 3874
dne 3875
intro 3876
mp 3723 1614 1614
intro 3878
intro 3879
mp 3725 1614 3880
intro 3881
dne 3882
mp 3723 3877 3883
intro 3884
mp 1405 1614 1614
intro 3886
intro 3887
mp 3725 1614 3888
intro 3889
dne 3890
mp 1405 3885 3891
intro 3892
imp 1399 3156
imp 447 3726
imp 3895 89
imp 3894 3896
mp 3895 1614 1614
intro 3898
intro 3899
mp 3897 1614 3900
intro 3901
dne 3902
mp 447 3903 1614
mp 3726 3893 3904
intro 3905
mp 1316 1614 1614
intro 3907
intro 3908
mp 1318 1614 3909
intro 3910
dne 3911
mp 1316 3906 3912
intro 3913
mp 1314 1614 1614
intro 3915
intro 3916
mp 1318 1614 3917
intro 3918
dne 3919
mp 1314 3914 3920
intro 3921
mp 1319 3922 1614
mp 3719 1614 3923
intro 3924
gen 3925
mp 1321 3715 3926
intro 3927
dne 3928
intro 3929
intro 3930
intro 3931
gen 3932
gen 3933
gen 3934
gen 3935
mp 1380 3708 3936
intro 3937
= 282 208
imp 3939 89
all 3940
spec 425 142 1614
= 319 386
imp 3943 89
all 3944
imp 3945 89
= 319 648
imp 3947 89
all 3948
imp 3949 89
= 649 5
imp 3951 89
all 3952
imp 3953 89
imp 3954 332
imp 3950 3955
imp 123 332
imp 328 3957
all 3958
spec 140 51 1614
spec 3959 183 3960
spec 3956 142 3961
imp 112 323
spec 190 0 1614
spec 3963 17 3964
mp 3089 3965 3096
mp 3946 3962 3966
intro 3867
intro 3968
mp 1350 1614 3969
intro 3970
dne 3971
mp 1345 3967 3972
mp 3132 3942 3973
= 142 17
imp 1361 89
imp 3975 3976
imp 3977 89
= 649 6
imp 3979 89
all 3980
imp 3981 89
* 208 142
+ 3983 127
= 3984 599
imp 3985 89
imp 3982 3986
imp 3987 89
* 208 17
+ 3989 5
= 3990 599
imp 3991 89
imp 188 3992
imp 3993 89
= 128 282
imp 3995 89
all 3996
imp 3997 89
+ 282 1
= 3999 127
imp 4000 89
all 4001
imp 4002 89
+ 599 1
= 4004 5
imp 4005 89
all 4006
imp 4007 89
= 8 599
imp 4009 89
all 4010
imp 4011 89
= 282 1
imp 4012 4013
imp 4008 4014
spec 229 142 1614
spec 4015 17 4016
= 752 183
imp 4018 89
all 4019
imp 4020 89
* 6 127
+ 4022 17
= 4023 606
+ 58 142
= 4025 606
imp 4026 451
imp 4024 4027
imp 4021 4028
= 649 386
imp 4030 89
all 4031
imp 4032 89
* 183 5
+ 4034 127
= 4035 777
* 183 1
+ 4037 282
= 4038 777
imp 4039 219
imp 4036 4040
imp 4033 4041
all 4042
+ 650 1
= 4044 648
imp 4045 89
all 4046
imp 4047 89
* 386 5
+ 4049 142
= 4050 810
= 674 810
imp 4052 219
imp 4051 4053
imp 4048 4054
all 4055
all 4056
= 656 1860
= 659 1860
imp 4059 219
imp 4058 4060
imp 654 4061
all 4062
all 4063
all 4064
v n11
= 656 4066
= 659 4066
imp 4068 219
imp 4067 4069
imp 654 4070
all 4071
all 4072
all 4073
all 4074
spec 668 599 1614
spec 4075 1 4076
spec 4065 5 4077
spec 4057 127 4078
spec 4043 17 4079
spec 4029 142 4080
mp 188 4081 1614
mp 3991 4082 1614
mp 3985 4083 1614
mp 4003 4017 4084
= 4044 183
imp 4086 89
all 4087
imp 4088 89
* 6 282
+ 4090 142
= 4091 606
+ 58 17
= 4093 606
imp 4094 4012
imp 4092 4095
imp 4089 4096
+ 876 1
= 4098 386
imp 4099 89
all 4100
imp 4101 89
+ 4034 282
= 4103 777
+ 4037 127
= 4105 777
imp 4106 219
imp 4104 4107
imp 4102 4108
all 4109
+ 1767 1
= 4111 648
imp 4112 89
all 4113
imp 4114 89
+ 4049 599
= 4116 810
imp 4117 4053
imp 4115 4118
all 4119
all 4120
spec 4065 127 4077
spec 4121 5 4122
spec 4110 142 4123
spec 4097 17 4124
mp 3982 4125 1614
mp 3985 4126 1614
mp 3991 4127 1614
mp 3998 4085 4128
mp 3975 1614 4129
+ 3983 5
= 3984 4131
+ 1 142
= 4133 42
imp 4134 3975
+ 1 282
= 4136 13
imp 4137 3780
all 4138
spec 46 127 1614
spec 4139 5 4140
spec 4135 3983 4141
= 4091 1
= 606 1
= 4023 4093
refl 142
law 4146
subst 1684 142 17 4129 4147
refl 3990
law 4149
subst 4145 17 142 4148 4150
= 1 4023
subst 4152 3990 599 1614 4150
subst 4144 3990 4131 4151 4153
subst 4143 599 4131 4154 1614
mp 4132 4142 4155
mp 1361 4130 4156
intro 4157
intro 4158
mp 3991 1614 1614
intro 4160
intro 4161
mp 3993 1614 4162
intro 4163
dne 4164
mp 3991 4159 4165
intro 4166
mp 188 1614 1614
intro 4168
intro 4169
mp 3993 1614 4170
intro 4171
dne 4172
mp 188 4167 4173
intro 4174
+ 1084 17
= 4176 606
imp 4177 89
imp 3071 4178
imp 4179 89
subst 4180 282 208 1614 1614
mp 3994 4175 4181
intro 4182
mp 3985 1614 1614
intro 4184
intro 4185
mp 3987 1614 4186
intro 4187
dne 4188
mp 3985 4183 4189
intro 4190
mp 3982 1614 1614
intro 4192
intro 4193
mp 3987 1614 4194
intro 4195
dne 4196
mp 3982 4191 4197
intro 4198
= 4044 5
imp 4200 89
all 4201
imp 4202 89
+ 1891 142
= 4204 606
imp 4205 89
imp 4203 4206
imp 4207 89
subst 4208 282 208 1614 1614
mp 3988 4199 4209
mp 3978 1614 4210
intro 4211
gen 4212
mp 3941 3974 4213
intro 4214
dne 4215
intro 4216
intro 4217
gen 4218
gen 4219
gen 4220
gen 4221
gen 4222
gen 4223
mp 1373 3938 4224
intro 4225
= 1111 142
imp 4227 89
imp 510 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 332 4236
spec 1123 5 1614
spec 4237 1 4238
spec 3093 1 3094
spec 112 1 1614
mp 112 4240 4241
subst 206 0 1 1614 3099
mp 206 1614 4243
intro 4244
mp 3091 4242 4245
mp 332 4239 4246
imp 3441 89
imp 1399 206
imp 1360 89
all 4250
imp 4251 89
imp 447 4252
imp 4253 89
imp 4249 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
spec 4257 5 1614
imp 1319 3644
imp 1360 3547
all 4262
imp 3654 3573
all 4264
all 4265
spec 1330 127 1614
spec 4266 17 4267
spec 4263 5 4268
spec 4261 1 4269
mp 1115 4270 1614
mp 1326 4260 4271
intro 4272
mp 4259 1614 4273
intro 4274
gen 4275
mp 1117 1614 4276
intro 4277
dne 4278
mp 4248 1614 4279
intro 4280
gen 4281
mp 1120 4247 4282
intro 4283
dne 4284
mp 1339 1614 4285
intro 4286
= 0 0
imp 206 4288
* 5 0
+ 4290 1
= 4291 17
imp 4292 89
imp 466 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 332 4298
imp 4299 89
imp 4289 4300
imp 4301 89
spec 1337 0 1614
intro 3099
mp 4289 1614 4304
imp 332 3091
spec 204 0 1614
spec 4306 1 4307
mp 332 4308 1614
refl 1
law 4310
subst 954 1 0 1614 4311
mp 3090 4309 4312
intro 4313
dne 4314
intro 4315
mp 4299 4305 4316
intro 4317
mp 4302 4303 4318
intro 4319
mp 1339 1614 4320
intro 4321
mp 207 4287 4322
intro 4323
dne 4324
gen 4325
gen 4326
mp 1341 4226 4327
intro 4328
spec 4306 17 4307
= 319 183
imp 4331 89
all 4332
imp 4333 89
imp 201 332
imp 4334 4335
spec 3959 208 3960
spec 4336 17 4337
spec 3963 1 3964
mp 112 4339 4241
mp 323 4338 4340
mp 1114 1614 3107
intro 4342
dne 4343
mp 510 4341 4344
mp 580 4330 4345
refl 17
law 4347
subst 1126 17 0 1614 4348
mp 3084 4346 4349
intro 4350
dne 4351
intro 4352
mp 1310 1614 4353
spec 1320 1 1614
mp 1115 4355 1614
intro 4356
intro 4357
mp 1323 4354 4358
intro 4359
intro 4360
gen 4361
gen 4362
gen 4363
gen 4364
mp 1331 4329 4365
intro 4366
+ 127 69
+ 0 70
= 4368 4369
imp 4370 89
all 4371
imp 4372 89
imp 4373 89
all 4374
imp 4375 89
spec 1215 1 1614
spec 1214 5 4377
+ 142 69
= 4379 4369
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
+ 142 70
= 4368 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
+ 142 163
+ 282 341
= 4395 4396
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
+ 282 163
+ 17 341
= 4404 4405
imp 4406 89
all 4407
imp 4408 89
imp 4409 89
all 4410
imp 4411 89
= 4395 4405
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4412 4419
imp 4403 4420
+ 282 1250
= 4422 1262
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
= 4422 1253
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 1260 4436
imp 4429 4437
all 4438
spec 1248 1 1614
spec 1247 5 4440
spec 4439 17 4441
spec 4421 0 4442
+ 127 70
= 4379 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
= 1205 4396
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
all 4456
imp 4457 89
imp 4412 4458
spec 1272 1 1614
spec 1271 17 4460
spec 4459 5 4461
= 70 282
imp 4463 89
all 4464
imp 4465 89
+ 282 2525
+ 17 1657
= 4467 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
imp 4475 4412
imp 4466 4476
= 341 599
imp 4478 89
all 4479
imp 4480 89
+ 127 3320
+ 17 1691
= 4482 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
all 4488
imp 4489 89
imp 4490 1260
imp 4481 4491
all 4492
spec 1282 1 1614
spec 1281 127 4494
spec 4493 17 4495
spec 4477 5 4496
mp 1292 1614 1614
intro 4498
intro 4499
mp 1294 1614 4500
intro 4501
dne 4502
mp 584 1614 1614
intro 4504
intro 4505
mp 1291 4503 4506
intro 4507
dne 4508
mp 584 4497 4509
mp 1227 4510 1614
mp 4451 4462 4511
mp 4394 4443 4512
spec 1285 1 1614
spec 1284 17 4514
mp 503 1614 1614
intro 4516
intro 4517
mp 1294 1614 4518
intro 4519
dne 4520
mp 503 4515 4521
mp 4386 4513 4522
mp 4376 4378 4523
mp 371 1614 4524
mp 584 1614 4509
imp 1472 503
imp 455 4527
all 4528
imp 4529 89
imp 4466 4530
imp 4531 89
imp 4532 89
imp 2313 4533
mp 4532 1614 1614
intro 4535
intro 4536
mp 4534 1614 4537
intro 4538
dne 4539
mp 4529 1614 1614
intro 4541
intro 4542
mp 4531 4540 4543
intro 4544
dne 4545
spec 4528 1 4546
+ 282 69
= 4548 4369
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
spec 1214 127 4377
= 4548 4387
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
+ 599 163
= 4564 4396
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
= 4564 4405
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4412 4578
imp 4571 4579
+ 606 1250
= 4581 1262
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
= 4581 1253
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 1260 4595
imp 4588 4596
all 4597
spec 1247 127 4440
spec 4598 17 4599
spec 4580 0 4600
+ 282 70
= 4379 4602
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
spec 4459 127 4461
= 70 599
imp 4611 89
all 4612
imp 4613 89
= 3321 4483
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 4412
imp 4614 4622
= 341 606
imp 4624 89
all 4625
imp 4626 89
+ 127 3341
+ 17 3343
= 4628 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 1260
imp 4627 4637
all 4638
spec 1281 142 4494
spec 4639 17 4640
spec 4623 127 4641
mp 455 4642 1614
+ 142 1657
= 4467 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
+ 599 3320
= 4652 4483
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
+ 17 3320
+ 599 1691
= 4660 4661
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4659 4668
+ 17 3341
= 4670 3344
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4636 4677
all 4678
spec 1272 142 1614
spec 4679 127 4680
spec 4669 17 4681
mp 4651 4682 1614
mp 3317 4643 4683
mp 4609 4610 4684
mp 4563 4601 4685
mp 503 4515 1614
mp 4386 4686 4687
mp 4555 4556 4688
mp 584 4547 4689
mp 455 4690 1614
intro 4691
intro 4692
gen 4693
mp 1297 4526 4694
intro 4695
mp 1300 4525 4696
intro 4697
intro 4698
intro 4699
gen 4700
gen 4701
gen 4702
gen 4703
mp 1309 4367 4704
intro 4705
+ 0 1252
= 1251 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
+ 17 3475
= 4715 1206
imp 4716 89
all 4717
imp 4718 89
spec 4712 0 1614
+ 5 3468
= 4721 4369
spec 4717 1 1614
= 4715 1
= 163 1
+ 0 163
= 1 4726
= 4726 1
+ 0 2089
spec 3 2089 1614
= 4726 2
refl 4369
law 4732
subst 4731 70 2089 2299 4733
subst 4728 4729 2089 4730 4734
subst 4727 4369 2089 4735 4733
subst 4725 2089 4369 4736 2299
subst 2298 70 5 1614 2301
subst 1362 70 4369 4737 4738
+ 5 0
add0 5
law 4741
= 4715 25
refl 4721
law 4744
subst 4743 3468 0 3484 4745
subst 4724 4740 5 4742 4746
subst 4724 5 4369 4739 4747
mp 4722 4723 4748
intro 4749
mp 4719 4720 4750
intro 4751
mp 4714 1614 4752
intro 4753
gen 4754
mp 926 1614 4755
intro 4756
dne 4757
intro 4758
gen 4759
gen 4760
mp 1286 4706 4761
intro 4762
+ 127 1657
= 3309 4764
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
+ 142 1691
= 3321 4772
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
+ 599 3341
+ 282 3343
= 4780 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
* 606 436
+ 282 4789
= 4790 4772
imp 4791 89
all 4792
imp 4793 89
spec 4786 69 1614
* 599 69
+ 142 4796
* 599 70
+ 127 4798
= 4797 4799
spec 4792 70 1614
= 4790 1
* 2523 5
+ 142 4803
* 606 127
* 4805 17
+ 282 4806
= 4807 1
+ 282 2523
= 4809 1
= 3309 1
+ 127 2524
* 4805 5
+ 142 4813
= 4814 1
* 17 599
* 1 4816
+ 4817 127
* 606 163
+ 142 4819
= 1 4820
= 4820 1
+ 127 4817
= 143 4133
spec 15 127 1614
spec 4824 4817 4825
= 4820 143
= 4819 1
* 599 2089
* 606 2407
= 4830 1
* 1 2523
* 5 4805
= 4833 59
* 1 606
= 1691 4835
spec 66 599 1614
spec 4836 17 4837
refl 4832
law 4839
subst 4834 2523 4816 4838 4840
* 1 599
* 4842 17
* 845 1
* 5 1691
= 4844 4845
spec 85 599 2807
spec 4846 17 4847
* 1657 17
* 3320 127
= 4850 1084
spec 4836 1 4837
refl 4849
law 4853
subst 4851 1657 4842 4852 4854
= 1 4850
* 3320 1
* 606 59
= 4857 4858
* 3341 1
* 777 59
= 4860 4861
all 4862
spec 86 599 1614
spec 4863 1 4864
spec 4859 17 4865
subst 4856 4849 4829 4866 4854
subst 4831 4849 4843 4855 4867
subst 4831 4843 4832 4848 4868
subst 4831 4832 4817 4841 4869
= 4819 1691
refl 4798
law 4872
subst 4871 70 2089 2299 4873
subst 4828 4829 4817 4870 4874
refl 4799
law 4876
subst 4827 4798 4817 4875 4877
subst 4822 4823 4818 4826 4878
subst 4821 4799 4818 4879 4877
= 4814 143
= 4813 1
* 4816 1
* 127 606
* 4884 5
= 4885 1
* 17 4842
* 127 845
= 4888 1
* 2089 599
spec 2836 599 2837
* 70 599
* 163 606
= 4893 4835
refl 4892
law 4895
subst 4894 70 2089 2299 4896
= 1 4893
spec 2704 599 2847
subst 4898 4892 4887 4899 4896
subst 4889 4892 4890 4897 4900
subst 4889 4890 4817 4891 4901
* 17 1657
* 127 3320
= 4904 341
refl 4903
law 4906
subst 4905 1657 4842 4852 4907
* 4884 1
* 127 1691
= 4909 4910
spec 2845 599 2846
spec 4911 1 4912
subst 4886 4903 4887 4908 4913
subst 4886 4887 4817 4902 4914
= 4813 64
refl 2524
law 4917
subst 4916 2523 4816 4838 4918
subst 4882 4883 4817 4915 4919
refl 4812
law 4921
subst 4881 2524 4817 4920 4922
subst 4815 4823 4818 4826 4923
subst 4815 4818 4799 4880 4924
+ 142 64
= 3309 4926
= 1 4805
refl 2523
law 4929
subst 4928 2523 282 1614 4930
refl 1220
law 4932
subst 4927 282 2523 4931 4933
subst 4811 4812 4799 4925 4934
subst 4810 1220 4799 4935 1614
+ 282 2089
= 4807 4937
refl 4804
law 4939
subst 4938 2523 282 1614 4940
subst 4808 1218 4799 4936 4941
* 5 4816
+ 4943 142
= 1 4807
+ 142 4943
= 3999 4136
spec 15 142 1614
spec 4947 4943 4948
= 4807 3999
= 4806 1
* 4816 5
* 4884 17
= 4953 1
* 17 964
* 17 606
* 127 4956
= 4957 1
* 2177 599
= 2829 2852
spec 2705 17 2706
spec 4960 599 4961
* 69 599
* 436 606
= 4964 4835
refl 4963
law 4966
subst 4965 69 2177 2180 4967
= 1 4964
= 1446 2784
spec 2845 5 2846
spec 4970 599 4971
subst 4969 4963 4955 4972 4967
subst 4958 4963 4959 4968 4973
subst 4958 4959 4943 4962 4974
* 17 2525
* 606 17
* 127 4977
= 4978 341
spec 4836 5 4837
refl 4976
law 4981
subst 4979 2525 964 4980 4982
spec 4911 5 4912
subst 4954 4976 4955 4983 4984
subst 4954 4955 4943 4975 4985
= 4806 2089
refl 4803
law 4988
subst 4987 2523 4816 4838 4989
subst 4951 4952 4943 4986 4990
subst 4950 4803 4943 4991 4940
subst 4808 4946 4944 4949 4992
subst 4945 4804 4944 4993 4940
= 4790 3999
= 4789 1
* 599 2177
* 606 1492
= 4998 1
* 5 2523
* 17 4805
= 5001 70
refl 5000
law 5003
subst 5002 2523 4816 4838 5004
* 964 17
* 4956 1
* 17 1691
= 5007 5008
spec 2705 599 2706
spec 5009 17 5010
* 2525 17
* 4977 127
= 5013 1084
refl 5012
law 5015
subst 5014 2525 964 4980 5016
= 1 5013
* 4977 1
* 606 70
= 5019 5020
spec 4863 5 4864
spec 5021 17 5022
subst 5018 5012 4997 5023 5016
subst 4999 5012 5006 5017 5024
subst 4999 5006 5000 5011 5025
subst 4999 5000 4943 5005 5026
= 4789 1691
refl 4796
law 5029
subst 5028 69 2177 2180 5030
subst 4996 4997 4943 5027 5031
refl 4797
law 5033
subst 4995 4796 4943 5032 5034
subst 4802 4946 4944 4949 5035
subst 4802 4944 4804 4994 5036
subst 4802 4804 4799 4942 5037
mp 4800 4801 5038
intro 5039
mp 4794 4795 5040
intro 5041
mp 4788 1614 5042
intro 5043
gen 5044
mp 1223 1614 5045
intro 5046
dne 5047
mp 4779 1614 5048
intro 5049
gen 5050
mp 1226 1614 5051
intro 5052
dne 5053
mp 4771 1614 5054
intro 5055
gen 5056
mp 1276 1614 5057
intro 5058
dne 5059
intro 5060
intro 5061
gen 5062
gen 5063
gen 5064
gen 5065
mp 1283 4763 5066
intro 5067
spec 3315 1 1614
= 1253 1251
spec 3303 5 1614
+ 142 2516
= 1 5072
refl 1251
law 5074
subst 5073 1251 1253 1614 5075
mp 5070 5071 5076
intro 5077
mp 3305 5069 5078
intro 5079
mp 3317 1614 5080
intro 5081
gen 5082
mp 1256 1614 5083
intro 5084
dne 5085
mp 3308 1614 5086
intro 5087
gen 5088
mp 1259 1614 5089
intro 5090
dne 5091
intro 5092
gen 5093
gen 5094
gen 5095
mp 1273 5068 5096
intro 5097
= 4467 4764
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
= 4652 4772
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
+ 606 3341
= 5113 4781
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
* 810 5
+ 777 5121
* 810 1
+ 599 5123
= 5122 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
* 777 148
+ 606 5132
= 5133 4781
imp 5134 89
all 5135
imp 5136 89
spec 5129 150 1614
* 606 150
+ 599 5139
* 606 25
+ 142 5141
= 5140 5142
spec 5135 25 1614
= 5133 1
+ 599 4805
+ 5146 3320
* 777 142
+ 606 5148
* 777 17
+ 5149 5150
= 5151 1
+ 282 4977
+ 5153 3320
+ 599 3817
+ 5155 5150
= 5156 1
+ 3321 4977
+ 599 5150
+ 5159 3817
= 5160 1
+ 4772 4977
+ 282 3341
+ 5163 3817
= 5164 1
+ 4956 142
+ 4835 5166
* 777 150
+ 282 5168
= 1 5169
= 5169 1
+ 4835 4956
+ 142 5172
* 127 777
+ 1038 5174
+ 282 5175
= 5176 1
+ 142 4956
+ 4835 5178
+ 282 5174
+ 1038 5180
+ 1038 1
= 5181 5182
spec 4947 4956 4948
refl 5179
law 5185
subst 5183 5178 5166 5184 5186
+ 282 5182
+ 1038 3999
= 5188 5189
+ 599 8
+ 5 4004
= 5191 5192
all 5193
spec 34 142 1614
spec 5194 4835 5195
spec 5190 4956 5196
subst 5177 5179 5167 5187 5197
= 5169 3999
= 5168 1
* 606 42
+ 5 127
* 777 5202
= 5203 1
+ 1691 4977
+ 3341 3817
= 5206 1
+ 4835 4977
+ 1038 3817
= 5209 5182
* 1 777
= 3343 5211
spec 66 606 1614
spec 5212 17 5213
refl 5208
law 5215
subst 5210 4977 4956 5214 5216
+ 1 3817
= 5206 5218
spec 5212 1 5213
refl 5205
law 5221
subst 5219 1691 4835 5220 5222
subst 5207 5208 5172 5217 5223
* 777 8
+ 3341 3343
= 5225 5226
* 810 8
+ 5121 5123
= 5228 5229
all 5230
spec 74 606 1614
spec 5231 1 5232
spec 5227 17 5233
subst 5204 5205 5172 5224 5234
= 5168 3343
+ 1 127
= 128 5237
spec 15 17 1614
spec 5238 1 5239
refl 5141
law 5241
subst 5236 25 42 5240 5242
subst 5200 5201 5172 5235 5243
refl 5142
law 5245
subst 5199 5141 5172 5244 5246
subst 5171 5173 5167 5198 5247
subst 5170 5142 5167 5248 5246
+ 4835 142
+ 5250 4956
+ 1038 282
+ 5252 5174
= 5253 1
+ 5252 1
= 5255 5189
* 17 810
+ 5257 5
+ 5258 1
+ 5257 8
= 5259 5260
all 5261
spec 23 4835 1614
spec 5262 142 5263
spec 5256 4956 5264
subst 5254 5179 5167 5187 5265
+ 5250 4977
+ 5252 3817
= 5268 5255
refl 5267
law 5270
subst 5269 4977 4956 5214 5271
= 5164 5218
= 5163 1
+ 142 4835
spec 4947 4835 4948
= 5163 3999
refl 4772
law 5278
subst 5277 1691 4835 5220 5279
subst 5274 5275 5250 5276 5280
refl 5162
law 5282
subst 5273 4772 5250 5281 5283
subst 5165 5267 5251 5272 5284
subst 5165 5251 5167 5266 5285
subst 5165 5167 5142 5249 5286
= 5160 5218
refl 5158
law 5289
subst 5288 3321 4772 1614 5290
subst 5161 5162 5142 5287 5291
+ 4956 282
+ 845 5293
= 1 5160
+ 845 282
+ 5296 4956
* 17 777
+ 5298 599
+ 5299 5174
= 5300 1
+ 282 4956
+ 845 5302
+ 599 5174
+ 5298 5304
+ 5298 1
= 5305 5306
+ 1 599
= 4004 5308
spec 15 282 1614
spec 5309 4956 5310
refl 5303
law 5312
subst 5307 5302 5293 5311 5313
+ 5299 1
+ 5298 4004
= 5315 5316
* 127 810
+ 5318 5
+ 5319 1
+ 5318 8
= 5320 5321
all 5322
spec 23 845 1614
spec 5323 282 5324
spec 5317 4956 5325
subst 5301 5303 5294 5314 5326
+ 5296 4977
+ 5299 3817
= 5329 5315
refl 5328
law 5331
subst 5330 4977 4956 5214 5332
= 5159 1
+ 282 845
spec 5309 845 5310
= 5159 4004
spec 5212 5 5213
refl 3321
law 5339
subst 5337 3320 845 5338 5340
subst 5334 5335 5296 5336 5341
subst 5288 3321 5296 5342 5290
subst 5161 5328 5297 5333 5343
subst 5161 5297 5294 5327 5344
subst 5295 5158 5294 5345 5290
+ 5293 845
+ 5174 599
+ 5348 5298
= 5349 1
+ 4956 5296
+ 5174 5306
+ 5174 1
+ 5298 5353
= 5352 5354
* 142 810
+ 5356 8
+ 5356 1
+ 5 5358
= 5357 5359
all 5360
spec 34 4956 1614
spec 5361 845 5362
spec 5355 282 5363
+ 4956 5335
+ 599 5298
+ 5174 5366
= 5367 5353
refl 5365
law 5369
subst 5368 5335 5296 5336 5370
+ 5348 1
+ 5174 4004
= 5372 5373
+ 5356 5
+ 5375 1
= 5376 5357
all 5377
spec 23 4956 1614
spec 5378 282 5379
spec 5374 845 5380
subst 5350 5365 5351 5371 5381
subst 5350 5351 5294 5364 5382
+ 5293 3320
+ 5348 5150
= 5385 5372
refl 5384
law 5387
subst 5386 3320 845 5338 5388
+ 1 5150
= 5156 5390
= 5155 1
= 5155 4004
refl 5153
law 5394
subst 5393 4977 4956 5214 5395
subst 5392 5302 5293 5311 5396
refl 5154
law 5398
subst 5391 5153 5293 5397 5399
subst 5157 5384 5347 5389 5400
subst 5157 5347 5294 5383 5401
subst 5157 5294 5158 5346 5402
subst 5157 5158 5142 5292 5403
= 5151 5390
refl 5147
law 5406
subst 5405 5146 5153 1614 5407
subst 5152 5154 5142 5404 5408
+ 4884 599
+ 845 5410
= 1 5151
+ 5410 845
* 142 777
+ 5414 606
+ 5415 5298
= 5416 1
+ 845 599
+ 4884 5418
+ 5414 5306
+ 5414 1
+ 5298 5421
= 5420 5422
* 282 810
+ 5424 8
+ 5424 1
+ 5 5426
= 5425 5427
all 5428
spec 34 4884 1614
spec 5429 845 5430
spec 5423 599 5431
+ 599 845
+ 4884 5433
+ 606 5298
+ 5414 5435
= 5436 5421
+ 606 1
+ 1 606
= 5438 5439
spec 15 599 1614
spec 5440 845 5441
refl 5434
law 5443
subst 5437 5433 5418 5442 5444
+ 5415 1
+ 5414 5438
= 5446 5447
+ 5424 5
+ 5449 1
= 5450 5425
all 5451
spec 23 4884 1614
spec 5452 599 5453
spec 5448 845 5454
subst 5417 5434 5419 5445 5455
subst 5417 5419 5411 5432 5456
+ 5410 3320
+ 5415 5150
= 5459 5446
refl 5458
law 5461
subst 5460 3320 845 5338 5462
= 5149 1
+ 599 4884
spec 5440 4884 5441
= 5149 5438
spec 5212 127 5213
refl 5146
law 5469
subst 5467 4805 4884 5468 5470
subst 5464 5465 5410 5466 5471
subst 5405 5146 5410 5472 5407
subst 5152 5458 5413 5463 5473
subst 5152 5413 5411 5457 5474
subst 5412 5147 5411 5475 5407
+ 845 4884
+ 599 5477
+ 5298 5414
+ 606 5479
= 5480 1
+ 845 5465
+ 606 5414
+ 5298 5483
= 5484 5306
refl 5482
law 5486
subst 5485 5465 5410 5466 5487
+ 606 5306
+ 5298 5438
= 5489 5490
+ 777 8
+ 777 1
+ 5 5493
= 5492 5494
all 5495
spec 34 599 1614
spec 5496 845 5497
spec 5491 4884 5498
subst 5481 5482 5411 5488 5499
= 5133 5438
= 5132 1
* 606 5202
+ 17 142
* 777 5504
= 5505 1
+ 3320 4805
+ 5150 5148
= 5508 1
+ 845 4805
+ 5298 5148
= 5511 5306
refl 5510
law 5513
subst 5512 4805 4884 5468 5514
+ 1 5148
= 5508 5516
refl 5507
law 5518
subst 5517 3320 845 5338 5519
subst 5509 5510 5477 5515 5520
* 777 25
+ 5150 3343
= 5522 5523
spec 5231 5 5232
spec 5524 127 5525
subst 5506 5507 5477 5521 5526
= 5132 3343
spec 4824 5 4825
refl 5139
law 5530
subst 5528 150 5202 5529 5531
subst 5502 5503 5477 5527 5532
refl 5140
law 5534
subst 5501 5139 5477 5533 5535
subst 5145 5478 5411 5500 5536
subst 5145 5411 5147 5476 5537
subst 5145 5147 5142 5409 5538
mp 5143 5144 5539
intro 5540
mp 5137 5138 5541
intro 5542
mp 5131 1614 5543
intro 5544
gen 5545
mp 4775 1614 5546
intro 5547
dne 5548
mp 5120 1614 5549
intro 5550
gen 5551
mp 4778 1614 5552
intro 5553
dne 5554
mp 5112 1614 5555
intro 5556
gen 5557
mp 1223 1614 5558
intro 5559
dne 5560
mp 5105 1614 5561
intro 5562
gen 5563
mp 1226 1614 5564
intro 5565
dne 5566
intro 5567
intro 5568
gen 5569
gen 5570
gen 5571
gen 5572
mp 1249 5098 5573
intro 5574
+ 127 161
= 1252 5576
imp 5577 89
all 5578
imp 5579 89
= 1252 161
imp 5581 89
all 5582
imp 5583 89
+ 142 5
= 1219 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 1624
imp 1620 5590
= 1657 18
imp 5592 89
all 5593
imp 5594 89
imp 5595 1938
imp 1661 5596
all 5597
spec 1203 127 1614
spec 5598 17 5599
spec 5591 163 5600
= 163 163
spec 5582 5 1614
refl 163
law 5604
mp 5602 5603 5605
intro 5606
mp 5584 5601 5607
= 341 1205
spec 5578 1 1614
= 1250 1
= 1 5576
refl 1205
law 5613
subst 5612 1205 1206 1614 5614
+ 0 1250
= 1 5616
= 5616 1
+ 0 1084
spec 3 1084 1614
= 5616 2
refl 1206
law 5622
subst 5621 341 1084 2813 5623
subst 5618 5619 1084 5620 5624
subst 5617 1206 1084 5625 5623
subst 5611 1084 1206 5626 2813
subst 5611 1206 1205 5615 5627
mp 5609 5610 5628
intro 5629
mp 5580 5608 5630
mp 1277 1614 5631
intro 5632
gen 5633
mp 1209 1614 5634
intro 5635
dne 5636
mp 345 1614 5637
intro 5638
gen 5639
mp 1212 1614 5640
intro 5641
dne 5642
intro 5643
gen 5644
gen 5645
mp 1216 5575 5646
intro 5647
+ 5 17
= 341 5649
imp 5650 89
all 5651
imp 5652 89
= 1252 18
imp 5654 89
all 5655
imp 5656 89
imp 5657 1589
imp 2099 5658
= 1219 18
imp 5660 89
all 5661
imp 5662 89
imp 5663 1620
imp 2108 5664
all 5665
spec 1198 17 1614
spec 5666 1 5667
spec 5659 5 5668
mp 1194 5669 1614
spec 3606 1 3607
subst 1589 8 13 5671 1614
mp 5653 5670 5672
intro 5673
intro 5674
gen 5675
gen 5676
gen 5677
mp 1204 5648 5678
intro 5679
+ 127 17
= 1252 5681
imp 5682 89
all 5683
+ 142 127
+ 5685 1
= 5686 142
imp 5687 89
all 5688
imp 5689 89
spec 102 142 1614
subst 1661 0 17 4349 5691
intro 5692
= 128 0
imp 5694 89
all 5695
imp 5696 89
spec 1099 17 1614
+ 127 142
+ 5699 1
+ 0 142
= 5700 5701
imp 5702 89
all 5703
imp 5704 89
+ 5585 1
+ 0 5
= 5706 5707
imp 5708 89
all 5709
imp 5710 89
= 143 0
imp 5712 89
all 5713
imp 5714 89
imp 5711 5715
+ 562 1
= 5717 18
imp 5718 89
all 5719
imp 5720 89
= 3999 17
imp 5722 89
all 5723
imp 5724 89
imp 5721 5725
all 5726
spec 181 17 1614
spec 5727 0 5728
spec 5716 127 5729
= 5686 5701
imp 5731 89
all 5732
imp 5733 89
= 5700 5685
imp 5735 89
all 5736
imp 5737 89
+ 142 282
+ 5739 1
+ 282 142
= 5740 5741
imp 5742 89
all 5743
imp 5744 89
+ 5741 1
= 5746 5
imp 5747 89
all 5748
imp 5749 89
= 5740 5
imp 5751 89
all 5752
imp 5753 89
imp 5750 5754
imp 5745 5755
+ 0 127
+ 282 599
+ 5758 1
= 5759 17
imp 5760 89
all 5761
imp 5762 89
= 5759 5
imp 5764 89
all 5765
imp 5766 89
imp 123 5767
imp 5763 5768
all 5769
+ 17 127
spec 140 5771 1614
spec 5770 5681 5772
spec 5756 5757 5773
= 5771 5681
= 5699 1
imp 5776 5754
spec 125 5771 1614
spec 5777 5681 5778
= 1 5685
spec 4824 17 4825
refl 5681
law 5782
subst 5780 5681 5771 5781 5783
mp 5775 5779 5784
mp 5738 5774 5785
= 143 5701
imp 5787 89
all 5788
imp 5789 89
= 5746 282
imp 5791 89
all 5792
imp 5793 89
= 3999 5
imp 5795 89
all 5796
imp 5797 89
imp 5798 5750
imp 5794 5799
+ 599 282
+ 5801 1
= 5802 17
imp 5803 89
all 5804
imp 5805 89
= 5802 5
imp 5807 89
all 5808
imp 5809 89
imp 123 5810
imp 5806 5811
all 5812
spec 140 5681 1614
spec 5813 127 5814
spec 5800 5757 5815
mp 5690 5816 1614
= 127 5757
= 142 1
imp 5819 5798
spec 125 127 1614
spec 5820 5757 5821
= 1 5701
spec 3 127 1614
refl 5757
law 5825
subst 5823 5757 127 5824 5826
mp 5818 5822 5827
mp 5790 5817 5828
mp 5734 5786 5829
mp 5705 5730 5830
mp 5697 5698 5831
mp 1125 5693 5832
intro 5833
= 3751 142
imp 5835 89
all 5836
imp 5837 89
= 5686 1217
imp 5839 89
all 5840
imp 5841 89
= 5746 2523
imp 5843 89
all 5844
imp 5845 89
+ 2523 1
= 5847 5
imp 5848 89
all 5849
imp 5850 89
imp 5851 5750
imp 5846 5852
spec 5813 1252 5814
spec 5853 127 5854
= 5681 1252
= 5685 1
imp 5857 5750
spec 125 5681 1614
spec 5858 1252 5859
= 1 1217
refl 1252
law 5862
subst 5861 1252 5681 1614 5863
mp 5856 5860 5864
mp 5842 5855 5865
= 3536 142
imp 5867 89
all 5868
imp 5869 89
= 3751 2516
imp 5871 89
all 5872
imp 5873 89
* 599 127
= 5847 5875
imp 5876 89
all 5877
imp 5878 89
+ 5875 1
= 5880 5
imp 5881 89
all 5882
imp 5883 89
imp 5884 5851
imp 5879 5885
+ 4805 1
= 5887 17
imp 5888 89
all 5889
imp 5890 89
= 5887 5
imp 5892 89
all 5893
imp 5894 89
imp 123 5895
imp 5891 5896
all 5897
spec 140 1252 1614
spec 5898 1250 5899
spec 5886 127 5900
= 3999 282
imp 5902 89
all 5903
imp 5904 89
= 4004 599
imp 5906 89
all 5907
imp 5908 89
= 5847 2525
imp 5910 89
all 5911
imp 5912 89
imp 123 5913
imp 5909 5914
= 5438 606
imp 5916 89
all 5917
imp 5918 89
+ 4977 1
= 5920 3320
imp 5921 89
all 5922
imp 5923 89
imp 123 5924
imp 5919 5925
all 5926
= 5493 127
imp 5928 89
all 5929
imp 5930 89
+ 5150 1
= 5932 163
imp 5933 89
all 5934
imp 5935 89
imp 123 5936
imp 5931 5937
all 5938
all 5939
spec 172 142 1614
spec 5940 142 5941
spec 5927 1 5942
spec 5915 5 5943
spec 107 142 1614
mp 5905 5944 5945
imp 375 367
spec 221 5 1614
spec 5947 1 5948
mp 215 5949 1614
mp 219 5946 5950
mp 5874 5901 5951
= 1250 127
= 2516 1
imp 5954 5884
spec 125 1250 1614
spec 5955 127 5956
mp 5953 5957 1614
mp 5870 5952 5958
mp 5838 5866 5959
mp 5690 5834 5960
mp 2888 1614 5961
intro 5962
= 1657 142
imp 5964 89
all 5965
imp 5966 89
spec 5965 1 1614
= 3301 5685
+ 1 2525
= 5970 4133
= 2525 142
imp 5971 5972
+ 1 4977
= 5974 13
= 4977 5
imp 5975 5976
all 5977
spec 46 1219 1614
spec 5978 127 5979
spec 5973 142 5980
= 4467 1
+ 2516 1219
+ 5875 2525
= 5984 1
* 282 25
* 599 150
= 5987 1
= 5987 1657
refl 5986
law 5990
subst 5989 25 5 1614 5991
subst 5988 1217 5685 1614 5992
= 1 5987
* 599 128
+ 5875 1657
= 5995 5996
* 606 8
+ 3320 1691
= 5998 5999
all 6000
spec 74 282 1614
spec 6001 17 6002
spec 5997 1 6003
subst 5994 5986 5983 6004 5991
subst 5985 5986 5685 5993 6005
= 4467 5970
= 1 5875
refl 2516
law 6009
subst 6008 2516 142 1614 6010
refl 3301
law 6012
subst 6007 142 2516 6011 6013
subst 5982 5983 5685 6006 6014
mp 5969 5981 6015
mp 2885 5968 6016
intro 6017
mp 5967 1614 6018
intro 6019
gen 6020
mp 122 1614 6021
intro 6022
dne 6023
mp 2888 1614 6024
intro 6025
mp 215 5963 6026
intro 6027
dne 6028
mp 2888 1614 6029
intro 6030
gen 6031
mp 5684 1614 6032
intro 6033
dne 6034
mp 2099 1614 6035
intro 6036
gen 6037
mp 344 1614 6038
intro 6039
dne 6040
intro 6041
intro 6042
gen 6043
gen 6044
gen 6045
mp 1199 5680 6046
intro 6047
mp 1170 1614 1614
intro 6049
intro 6050
mp 1172 1614 6051
intro 6052
dne 6053
mp 371 1614 1614
intro 6055
intro 6056
mp 1169 6054 6057
intro 6058
dne 6059
mp 371 1614 6060
mp 1172 1614 4518
intro 6062
dne 6063
mp 503 1614 6064
imp 584 503
imp 455 6066
all 6067
imp 6068 89
imp 2192 6069
imp 6070 89
imp 6071 89
imp 2313 6072
mp 6071 1614 1614
intro 6074
intro 6075
mp 6073 1614 6076
intro 6077
dne 6078
mp 6068 1614 1614
intro 6080
intro 6081
mp 6070 6079 6082
intro 6083
dne 6084
spec 6067 1 6085
mp 584 6086 1614
mp 503 6087 1614
intro 6088
intro 6089
gen 6090
mp 1176 6065 6091
intro 6092
mp 1179 6061 6093
intro 6094
intro 6095
gen 6096
gen 6097
gen 6098
mp 1186 6048 6099
intro 6100
imp 1139 89
all 6102
imp 6103 89
imp 3528 89
all 6105
imp 6106 89
spec 6105 1 1614
imp 1319 3528
imp 1360 3559
all 6110
imp 3654 3585
all 6112
all 6113
spec 1143 127 1614
spec 6114 17 6115
spec 6111 5 6116
spec 6109 1 6117
mp 1115 6118 1614
mp 1139 6108 6119
intro 6120
mp 6107 1614 6121
intro 6122
gen 6123
mp 1117 1614 6124
intro 6125
dne 6126
mp 6104 1614 6127
intro 6128
gen 6129
mp 1120 4247 6130
intro 6131
dne 6132
mp 1162 1614 6133
intro 6134
= 5 5
imp 206 6136
+ 59 17
= 6138 17
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 201 6143
imp 6144 89
imp 332 6145
imp 6146 89
imp 6137 6147
imp 6148 89
spec 1160 5 1614
intro 2631
mp 6137 1614 6151
mp 6146 6152 4316
intro 6153
mp 6149 6150 6154
intro 6155
mp 1162 1614 6156
intro 6157
mp 207 6135 6158
intro 6159
dne 6160
gen 6161
gen 6162
mp 1164 6101 6163
intro 6164
mp 1127 1614 4353
mp 510 1614 4344
spec 1130 5 1614
mp 1114 1614 3669
intro 6169
dne 6170
mp 1112 6168 6171
intro 6172
mp 1132 6167 6173
intro 6174
intro 6175
mp 1136 6166 6176
intro 6177
intro 6178
gen 6179
gen 6180
gen 6181
gen 6182
mp 1144 6165 6183
intro 6184
spec 425 1 1614
mp 332 6186 1614
imp 3435 89
all 6188
imp 6189 89
imp 3448 89
all 6191
imp 6192 89
subst 1146 5 208 1614 2631
= 7 183
imp 6195 89
all 6196
imp 6197 89
+ 4037 5
= 6199 142
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
imp 6198 6204
imp 6205 89
imp 6206 89
all 6207
spec 403 1 1614
spec 402 17 6209
+ 4049 1
= 6211 282
imp 6212 89
imp 3055 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
all 6219
imp 6220 89
= 7 650
imp 6222 89
all 6223
imp 6224 89
+ 655 1
= 6226 599
imp 6227 89
imp 6225 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
spec 6234 1 1614
imp 673 6201
imp 6238 89
spec 6216 5 1614
mp 673 1614 1614
mp 6200 6241 1614
intro 6242
mp 6239 6240 6243
intro 6244
mp 6218 6237 6245
intro 6246
mp 6236 1614 6247
intro 6248
gen 6249
mp 6202 1614 6250
intro 6251
dne 6252
intro 6253
mp 6203 1614 1614
intro 6255
intro 6256
mp 6205 1614 6257
intro 6258
dne 6259
mp 6203 6254 6260
intro 6261
mp 6198 1614 1614
intro 6263
intro 6264
mp 6205 1614 6265
intro 6266
dne 6267
mp 6198 6262 6268
intro 6269
mp 6206 6270 1614
mp 6221 1614 6271
intro 6272
gen 6273
mp 6208 6210 6274
intro 6275
dne 6276
subst 6193 208 5 6194 6277
mp 6190 1614 6278
intro 6279
gen 6280
mp 211 6187 6281
intro 6282
dne 6283
intro 6284
gen 6285
gen 6286
mp 1124 6185 6287
intro 6288
mp 102 1614 2638
spec 92 1 1614
mp 92 1614 6291
intro 1614
intro 6293
gen 6294
mp 1103 6292 6295
intro 6296
mp 1106 6290 6297
intro 6298
gen 6299
mp 1110 6289 6300
intro 6301
spec 229 1 1614
spec 228 0 6303
mp 1098 6304 1614
mp 112 6305 4241
intro 6306
gen 6307
mp 1100 6302 6308
intro 6309
= 17 1837
imp 6311 89
imp 1836 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
= 184 810
imp 6318 89
all 6319
imp 6320 89
imp 6321 1876
all 6322
all 6323
* 1767 5
s 6325
= 752 6326
imp 6327 89
all 6328
imp 6329 89
* 1 6326
+ 6331 127
= 17 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6330 6337
imp 6338 89
imp 6339 89
imp 6324 6340
imp 6341 89
imp 6342 89
imp 262 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
= 127 1891
imp 6352 89
imp 6351 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
* 650 17
s 6359
= 7 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 5
= 127 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
imp 6373 89
all 6374
= 282 274
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 272 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
all 6385
spec 423 5 1614
spec 6386 1 6387
spec 421 127 6388
= 184 1860
imp 6390 89
all 6391
imp 6392 89
* 5 4066
s 6394
+ 6395 1
= 6396 288
imp 6397 89
all 6398
imp 6399 89
+ 293 6394
= 142 6401
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
imp 6400 6406
imp 6407 89
imp 281 6408
imp 6393 6409
all 6410
all 6411
s 777
* 6413 5
s 6414
= 752 6415
imp 6416 89
all 6417
imp 6418 89
* 1 6415
+ 6420 127
= 17 6421
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 6419 6426
imp 6427 89
imp 6428 89
imp 6412 6429
imp 6430 89
imp 6431 89
imp 262 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
= 142 4842
imp 6441 89
imp 6440 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
spec 6445 1 1614
= 142 255
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 253 6453
imp 6454 89
= 599 274
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 272 6460
imp 6461 89
= 599 1634
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 1633 6467
imp 6468 89
imp 6462 6469
imp 1806 6470
all 6471
all 6472
= 184 1811
imp 6474 89
all 6475
imp 6476 89
+ 1816 17
= 142 6478
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 6485 89
imp 6473 6486
imp 6487 89
imp 6488 89
imp 6455 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
spec 6349 17 1614
* 51 17
s 6496
= 247 6497
imp 6498 89
all 6499
imp 6500 89
* 1 6497
+ 6502 51
= 127 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6501 6508
imp 6509 89
* 286 142
s 6511
= 1040 6512
imp 6513 89
all 6514
imp 6515 89
* 1 6512
+ 6517 1038
= 282 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
imp 834 6525
imp 1037 6526
all 6527
all 6528
imp 6529 6374
imp 6530 89
imp 6531 89
imp 6510 6532
imp 6533 89
spec 6492 5 1614
mp 6510 1614 1614
= 752 6413
imp 6537 89
all 6538
imp 6539 89
= 7 471
imp 6541 89
all 6542
imp 6543 89
* 1 471
+ 6545 5
= 599 6546
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
imp 6544 6551
imp 6552 89
s 386
* 6554 282
s 6555
= 1629 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 1627
= 599 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
imp 6553 6569
imp 6540 6570
s 810
= 184 6572
imp 6573 89
all 6574
imp 6575 89
* 286 599
s 6577
= 1863 6578
imp 6579 89
all 6580
imp 6581 89
* 1 6578
+ 6583 1861
= 606 6584
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 6582 6589
imp 6590 89
imp 615 6591
imp 6576 6592
all 6593
spec 6594 5 1614
spec 6571 1 6595
= 5438 1767
imp 6597 89
all 6598
imp 6599 89
= 5493 5
imp 6601 89
all 6602
imp 6603 89
imp 6604 3071
imp 3790 6605
= 649 17
imp 6607 89
all 6608
imp 6609 89
imp 123 3954
imp 6610 6611
all 6612
spec 140 6 1614
spec 6613 599 6614
spec 6606 876 6615
mp 1037 6616 1614
spec 117 599 1614
mp 6600 6617 6618
mp 1771 6596 6619
mp 834 6620 1614
intro 6621
intro 6622
gen 6623
gen 6624
mp 6529 1614 6625
mp 6373 6626 1614
intro 6627
mp 6531 6536 6628
intro 6629
mp 6534 6535 6630
intro 6631
mp 6494 6495 6632
intro 6633
mp 6351 1614 6634
* 1775 17
s 6636
= 966 6637
imp 6638 89
all 6639
imp 6640 89
* 1 6637
+ 6642 964
= 127 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6641 6648
imp 6649 89
= 649 6637
imp 6651 89
all 6652
imp 6653 89
+ 6642 142
= 127 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 6654 6660
imp 6661 89
s 876
* 6663 127
s 6664
= 4044 6665
imp 6666 89
all 6667
imp 6668 89
* 1 6665
+ 6670 282
= 142 6671
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 6669 6676
imp 6677 89
= 7 6665
imp 6679 89
all 6680
imp 6681 89
+ 6670 5
= 142 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
imp 6690 5819
imp 6678 6691
s 1767
* 6693 142
s 6694
= 184 6695
imp 6696 89
all 6697
imp 6698 89
* 1 6695
+ 6700 17
= 282 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6699 6706
imp 6707 89
= 7 6695
imp 6709 89
all 6710
imp 6711 89
+ 6700 5
= 282 6713
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
imp 6712 6718
imp 6719 89
imp 6720 119
imp 6708 6721
all 6722
= 184 471
imp 6724 89
all 6725
imp 6726 89
+ 6545 17
= 599 6728
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
imp 6727 6733
imp 6734 89
imp 6553 119
imp 6735 6736
all 6737
all 6738
= 606 549
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
imp 547 6744
imp 6745 89
= 606 704
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 703 6751
imp 6752 89
imp 6753 119
imp 6746 6754
all 6755
all 6756
all 6757
spec 717 17 1614
spec 6758 5 6759
spec 6739 648 6760
spec 6723 127 6761
spec 6692 1891 6762
mp 6662 6763 1614
= 4044 650
imp 6765 89
all 6766
imp 6767 89
= 4098 876
imp 6769 89
all 6770
imp 6771 89
* 876 127
s 6773
= 7 6774
imp 6775 89
all 6776
imp 6777 89
* 1 6774
+ 6779 5
= 142 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6778 6785
imp 6786 89
= 847 6665
imp 6788 89
all 6789
imp 6790 89
+ 6670 845
= 142 6792
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
imp 6791 6797
imp 6798 89
imp 6787 6799
imp 6772 6800
imp 1771 6526
all 6802
spec 6803 142 1614
spec 6801 1 6804
spec 107 648 1614
mp 6768 6805 6806
mp 6373 6807 1614
mp 6650 6764 6808
mp 6352 6635 6809
intro 6810
mp 6355 6448 6811
intro 6812
mp 6447 1614 6813
intro 6814
gen 6815
mp 6375 6389 6816
intro 6817
dne 6818
intro 6819
mp 1021 1614 1614
intro 6821
intro 6822
mp 1023 1614 6823
intro 6824
dne 6825
mp 1021 6820 6826
intro 6827
mp 883 1614 1614
intro 6829
intro 6830
mp 1023 1614 6831
intro 6832
dne 6833
mp 883 6828 6834
intro 6835
mp 1024 1614 1614
intro 6837
intro 6838
mp 1026 1614 6839
intro 6840
dne 6841
mp 1024 6836 6842
intro 6843
mp 262 1614 1614
intro 6845
intro 6846
mp 1026 1614 6847
intro 6848
dne 6849
mp 262 6844 6850
intro 6851
mp 1027 6852 1614
mp 6358 1614 6853
intro 6854
gen 6855
mp 1029 1614 6856
intro 6857
dne 6858
mp 6317 1614 6859
intro 6860
gen 6861
mp 1032 1614 6862
intro 6863
dne 6864
intro 6865
gen 6866
gen 6867
gen 6868
mp 1095 6310 6869
intro 6870
= 5 51
= 17 51
= 649 6497
imp 6874 89
all 6875
imp 6876 89
+ 6502 142
= 127 6878
imp 6879 89
all 6880
imp 6881 89
imp 6882 89
imp 6877 6883
imp 6884 89
= 7 6497
imp 6886 89
all 6887
imp 6888 89
+ 6502 5
= 127 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6889 6895
imp 6896 89
imp 6897 3734
imp 6885 6898
* 51 127
s 6900
= 184 6901
imp 6902 89
all 6903
imp 6904 89
* 1 6901
+ 6906 17
= 142 6907
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
imp 6905 6912
imp 6913 89
= 7 6901
imp 6915 89
all 6916
imp 6917 89
+ 6906 5
= 142 6919
imp 6920 89
all 6921
imp 6922 89
imp 6923 89
imp 6918 6924
imp 6925 89
imp 6926 119
imp 6914 6927
all 6928
= 599 549
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 547 6934
imp 6935 89
= 599 704
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 703 6941
imp 6942 89
imp 6943 119
imp 6936 6944
all 6945
all 6946
all 6947
spec 717 5 1614
spec 6948 1 6949
spec 715 0 6950
spec 6929 17 6951
spec 6899 51 6952
mp 994 6953 1614
mp 262 6954 1614
intro 6955
mp 994 1614 1614
intro 6957
intro 6958
mp 996 1614 6959
intro 6960
dne 6961
mp 994 6956 6962
intro 6963
mp 982 1614 1614
intro 6965
intro 6966
mp 996 1614 6967
intro 6968
dne 6969
mp 982 6964 6970
intro 6971
mp 997 1614 1614
intro 6973
intro 6974
mp 999 1614 6975
intro 6976
dne 6977
mp 997 6972 6978
intro 6979
mp 999 1614 6847
intro 6981
dne 6982
mp 262 6980 6983
intro 6984
mp 1000 6985 1614
mp 6873 1614 6986
intro 6987
gen 6988
mp 1002 1614 6989
intro 6990
dne 6991
mp 6872 1614 6992
intro 6993
gen 6994
mp 1005 1614 6995
intro 6996
dne 6997
intro 6998
gen 6999
gen 7000
mp 1009 6871 7001
intro 7002
= 51 1
imp 7004 89
imp 952 7005
spec 204 51 1614
spec 7006 1 7007
mp 952 1614 1614
intro 7009
intro 7010
mp 959 1614 7011
intro 7012
dne 7013
mp 952 7008 7014
subst 954 1 51 1614 4311
mp 7004 7015 7016
intro 7017
spec 947 1 1614
mp 945 7019 1614
mp 946 7018 7020
intro 7021
intro 7022
gen 7023
mp 963 7003 7024
intro 7025
spec 940 1 1614
spec 939 51 7027
mp 945 7028 1614
mp 97 7029 2333
intro 7030
gen 7031
mp 948 7026 7032
intro 7033
imp 367 1362
imp 136 7035
spec 229 5 1614
spec 7036 1 7037
imp 207 136
imp 1194 7039
spec 930 5 1614
spec 7040 1 7041
mp 927 7042 1614
mp 207 7043 1614
mp 123 7038 7044
spec 930 1 1614
spec 929 5 7046
mp 371 7047 1614
mp 2360 7048 1614
mp 219 7045 7049
mp 119 1614 7050
intro 7051
subst 119 0 5 2632 1614
intro 7053
= 48 17
imp 7055 89
all 7056
imp 7057 89
spec 936 5 1614
subst 503 1 0 1614 1614
mp 7058 7059 7060
mp 1145 7054 7061
subst 954 1 5 7062 4311
mp 119 1614 7063
intro 7064
mp 207 7052 7065
intro 7066
dne 7067
mp 119 1614 7068
intro 7069
subst 1362 0 1 4312 1614
intro 7071
spec 936 1 1614
subst 371 5 0 1614 1614
mp 935 7073 7074
mp 206 7072 7075
mp 119 1614 7076
intro 7077
mp 2360 7070 7078
intro 7079
dne 7080
intro 7081
intro 7082
gen 7083
gen 7084
mp 941 7034 7085
intro 7086
spec 49 1 1614
= 1 3686
refl 48
law 7090
subst 7089 48 5 1614 7091
subst 1362 48 0 7088 7092
mp 1145 1614 7093
intro 7094
gen 7095
mp 934 1614 7096
intro 7097
dne 7098
intro 7099
gen 7100
mp 937 7087 7101
intro 7102
= 3428 17
imp 7104 89
all 7105
imp 7106 89
= 128 163
imp 7108 89
all 7109
imp 7110 89
= 143 161
imp 7112 89
all 7113
imp 7114 89
= 162 5
imp 7116 89
all 7117
imp 7118 89
imp 7119 722
imp 7115 7120
imp 123 5798
imp 5725 7122
all 7123
spec 140 17 1614
spec 7124 70 7125
spec 7121 5 7126
= 143 1250
imp 7128 89
all 7129
imp 7130 89
imp 332 7131
spec 362 17 1614
spec 7132 1 7133
mp 332 7134 4246
mp 7111 7127 7135
imp 4725 7119
spec 125 70 1614
spec 7137 5 7138
mp 924 7139 1614
mp 7107 7136 7140
intro 7141
= 163 341
subst 7143 1 0 1614 2301
subst 4725 3468 0 3484 7144
subst 1362 70 0 7145 4738
mp 1145 1614 7146
intro 7147
mp 207 7142 7148
mp 132 1614 7149
intro 7150
gen 7151
mp 926 1614 7152
intro 7153
dne 7154
intro 7155
intro 7156
gen 7157
gen 7158
mp 931 7103 7159
intro 7160
imp 1033 89
all 7162
imp 7163 89
imp 921 7164
all 7165
imp 1006 89
all 7167
imp 7168 89
ind 921
spec 7167 51 1614
spec 317 1 1614
mp 317 7171 7172
intro 7173
mp 7169 7170 7174
imp 1802 89
all 7176
imp 7177 89
spec 7176 2089 1614
s 2361
+ 7180 1
= 7181 1777
imp 7182 89
all 7183
imp 7184 89
+ 1782 2361
= 17 7186
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 7185 7191
imp 7192 89
imp 7193 89
imp 1774 7194
imp 7195 89
imp 7196 89
imp 262 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 1083 7205
s 4884
+ 7207 1
= 7208 889
imp 7209 89
all 7210
imp 7211 89
+ 894 4884
= 17 7213
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
imp 7212 7218
imp 7219 89
imp 7220 89
imp 1848 7221
imp 7222 89
imp 7223 89
imp 262 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 1656 7232
all 7233
spec 917 17 1614
spec 7234 5 7235
spec 7206 1 7236
mp 875 7237 1614
mp 914 7179 7238
intro 7239
mp 7178 1614 7240
intro 7241
gen 7242
mp 920 1614 7243
intro 7244
dne 7245
intro 7246
gen 7247
mp 7166 7175 7248
gen 7249
mp 923 7161 7250
intro 7251
s 2375
+ 7253 1
= 7254 1777
imp 7255 89
all 7256
imp 7257 89
+ 1782 2375
= 17 7259
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 89
imp 1774 7267
imp 7268 89
imp 7269 89
imp 262 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
= 184 6413
imp 7279 89
all 7280
imp 7281 89
imp 7282 1642
all 7283
all 7284
s 2474
+ 7286 1
* 6663 5
s 7288
= 7287 7289
imp 7290 89
all 7291
imp 7292 89
* 1 7289
+ 7294 2474
= 17 7295
imp 7296 89
all 7297
imp 7298 89
imp 7299 89
imp 7293 7300
imp 7301 89
imp 7302 89
imp 7285 7303
imp 7304 89
imp 7305 89
imp 262 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
= 7 468
imp 7315 89
all 7316
imp 7317 89
* 1 468
+ 7319 5
= 599 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
imp 7327 281
imp 7282 7328
all 7329
all 7330
imp 7331 89
imp 7302 7332
imp 7333 89
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
all 7338
* 6693 5
s 7340
= 752 7341
imp 7342 89
all 7343
imp 7344 89
* 1 7341
+ 7346 127
= 17 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7345 7352
imp 7353 89
imp 615 281
imp 6576 7355
all 7356
all 7357
imp 7358 89
imp 7354 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
= 810 779
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 776 7372
imp 7373 89
imp 7374 281
imp 770 7375
all 7376
all 7377
imp 7378 89
imp 766 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
all 7385
imp 7386 89
all 7387
all 7388
spec 802 5 1614
spec 7389 1 7390
spec 800 386 7391
spec 7367 1487 7392
imp 6576 1876
all 7394
all 7395
* 599 777
s 7397
+ 7398 1
= 7399 7341
imp 7400 89
all 7401
imp 7402 89
+ 7346 7397
= 17 7404
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 7403 7409
imp 7410 89
imp 7411 89
imp 7396 7412
imp 7413 89
imp 7414 89
imp 262 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
s 1860
= 184 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 6409
all 7429
all 7430
* 606 810
s 7432
+ 7433 1
s 6413
* 7435 5
s 7436
= 7434 7437
imp 7438 89
all 7439
imp 7440 89
* 1 7437
+ 7442 7432
= 17 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7441 7448
imp 7449 89
imp 7450 89
imp 7431 7451
imp 7452 89
imp 7453 89
imp 262 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
= 127 255
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
imp 253 7467
imp 7468 89
= 282 1868
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 1867 7474
imp 7475 89
imp 6382 7476
imp 6576 7477
all 7478
all 7479
= 127 7404
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
imp 7403 7485
imp 7486 89
imp 7487 89
imp 7480 7488
imp 7489 89
imp 7490 89
imp 7469 7491
imp 7492 89
imp 7493 89
all 7494
imp 7495 89
spec 7460 5 1614
spec 7494 1 1614
= 247 6901
imp 7499 89
all 7500
imp 7501 89
+ 6906 51
= 142 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7502 7508
imp 7509 89
= 319 876
imp 7511 89
all 7512
imp 7513 89
= 319 1767
imp 7515 89
all 7516
imp 7517 89
* 51 142
s 7519
= 7 7520
imp 7521 89
all 7522
imp 7523 89
* 1 7520
+ 7525 5
= 282 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7524 7531
imp 7532 89
imp 7533 6897
imp 7518 7534
spec 7330 0 1614
spec 7535 51 7536
spec 323 282 1614
mp 7514 7537 7538
mp 7510 7539 1614
mp 262 1614 7540
= 5 606
imp 7542 89
* 286 282
s 7544
= 1629 7545
imp 7546 89
all 7547
imp 7548 89
* 1 7545
+ 7550 1627
= 599 7551
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 7549 7556
imp 7557 89
+ 286 1
= 7559 6413
imp 7560 89
all 7561
imp 7562 89
+ 6554 1
= 7564 6572
imp 7565 89
all 7566
imp 7567 89
* 6554 599
s 7569
= 7 7570
imp 7571 89
all 7572
imp 7573 89
* 1 7570
+ 7575 5
= 606 7576
imp 7577 89
all 7578
imp 7579 89
imp 7580 89
imp 7574 7581
imp 7582 89
* 6554 142
s 7584
= 7 7585
imp 7586 89
all 7587
imp 7588 89
* 1 7585
+ 7590 5
= 282 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7589 7596
imp 7597 89
imp 7583 7598
imp 7568 7599
imp 786 7327
imp 7428 7601
all 7602
spec 7603 6 1614
spec 7600 5211 7604
= 7564 6
imp 7606 89
all 7607
imp 7608 89
imp 3071 7609
spec 190 6 1614
spec 7610 606 7611
mp 1806 7612 1614
mp 7563 7605 7613
* 386 599
s 7615
= 7 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 5
= 606 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
= 1863 7570
imp 7630 89
all 7631
imp 7632 89
+ 7575 1861
= 606 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7633 7639
imp 7640 89
imp 7629 7641
imp 3816 7642
* 286 606
s 7644
= 6396 7645
imp 7646 89
all 7647
imp 7648 89
* 1 7645
+ 7650 6394
= 777 7651
imp 7652 89
all 7653
imp 7654 89
imp 7655 89
imp 7649 7656
imp 7657 89
imp 786 7658
imp 6393 7659
all 7660
spec 7661 5 1614
spec 7643 1 7662
mp 1806 7663 1614
all 7603
s 4066
= 184 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 820
all 7671
all 7672
= 752 6572
imp 7674 89
all 7675
imp 7676 89
imp 711 7629
imp 7677 7678
imp 7673 7679
v n12
s 7681
= 184 7682
imp 7683 89
all 7684
imp 7685 89
* 183 810
s 7687
= 7 7688
imp 7689 89
all 7690
imp 7691 89
* 1 7688
+ 7693 5
= 1860 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7692 7699
imp 7700 89
imp 7701 786
imp 7686 7702
all 7703
all 7704
imp 7327 786
imp 7428 7706
imp 7705 7707
all 7708
* 183 1860
s 7710
= 7 7711
imp 7712 89
all 7713
imp 7714 89
* 1 7711
+ 7716 5
= 4066 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7715 7722
imp 7723 89
imp 7724 819
imp 598 7725
all 7726
all 7727
imp 615 819
imp 827 7729
imp 7728 7730
all 7731
all 7732
* 183 4066
s 7734
= 7 7735
imp 7736 89
all 7737
imp 7738 89
* 1 7735
+ 7740 5
= 7681 7741
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
imp 7739 7746
imp 7747 89
= 1860 608
imp 7749 89
all 7750
imp 7751 89
imp 7752 89
imp 605 7753
imp 7754 89
imp 7748 7755
imp 598 7756
all 7757
all 7758
= 777 730
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 728 7764
imp 7765 89
imp 7766 7701
imp 827 7767
imp 7759 7768
all 7769
all 7770
all 7771
* 183 7681
s 7773
= 7 7774
imp 7775 89
all 7776
imp 7777 89
v n13
* 1 7774
+ 7780 5
= 7779 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7778 7786
imp 7787 89
imp 7788 615
imp 598 7789
all 7790
all 7791
imp 834 7724
imp 827 7793
imp 7792 7794
all 7795
all 7796
all 7797
all 7798
v n14
= 7800 812
imp 7801 89
all 7802
imp 7803 89
imp 7804 89
imp 809 7805
imp 7806 89
imp 7807 615
imp 598 7808
all 7809
all 7810
= 7681 608
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 605 7816
imp 7817 89
imp 834 7818
imp 827 7819
imp 7811 7820
all 7821
all 7822
all 7823
all 7824
all 7825
spec 843 282 1614
spec 7826 142 7827
spec 7799 127 7828
spec 7772 17 7829
spec 7733 1767 7830
spec 7709 5 7831
spec 7680 1 7832
mp 7665 7833 1614
mp 7282 7834 1614
mp 281 7835 1614
mp 7327 7664 7836
mp 7558 7614 7837
intro 7838
= 25 777
imp 7840 89
all 7841
imp 7842 89
imp 1363 3071
imp 136 7844
spec 225 5 1614
spec 7845 606 7846
= 752 6
imp 7848 89
all 7849
imp 7850 89
imp 7851 136
spec 355 5 1614
spec 7852 606 7853
mp 7282 7854 1614
mp 7843 7847 7855
mp 7543 7856 1614
mp 1806 7839 7857
mp 1641 1614 7858
intro 7859
* 17 1860
s 7861
+ 7862 1
s 6
* 7864 142
s 7865
= 7863 7866
imp 7867 89
all 7868
imp 7869 89
* 1 7866
+ 7871 7861
= 282 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7870 7877
imp 7878 89
subst 1146 5 606 1614 2631
s 6572
* 7881 142
s 7882
= 1863 7883
imp 7884 89
all 7885
imp 7886 89
* 1 7883
+ 7888 1861
= 282 7889
imp 7890 89
all 7891
imp 7892 89
imp 7893 89
imp 7887 7894
imp 7895 89
* 6413 127
s 7897
= 7 7898
imp 7899 89
all 7900
imp 7901 89
* 1 7898
+ 7903 5
= 142 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7902 7909
imp 7910 89
= 4111 7898
imp 7912 89
all 7913
imp 7914 89
+ 7903 606
= 142 7916
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
imp 7915 7921
imp 7922 89
+ 6413 1
* 6572 142
s 7925
= 7924 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 777
= 282 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
= 7 7926
imp 7940 89
all 7941
imp 7942 89
+ 7931 5
= 282 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7943 7949
imp 7950 89
imp 7951 4144
imp 7939 7952
* 7424 282
s 7954
= 184 7955
imp 7956 89
all 7957
imp 7958 89
* 1 7955
+ 7960 17
= 599 7961
imp 7962 89
all 7963
imp 7964 89
imp 7965 89
imp 7959 7966
imp 7967 89
= 7 7955
imp 7969 89
all 7970
imp 7971 89
+ 7960 5
= 599 7973
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 7972 7978
imp 7979 89
imp 7980 119
imp 7968 7981
all 7982
= 184 7616
imp 7984 89
all 7985
imp 7986 89
+ 7621 17
= 606 7988
imp 7989 89
all 7990
imp 7991 89
imp 7992 89
imp 7987 7993
imp 7994 89
imp 7629 119
imp 7995 7996
all 7997
all 7998
= 777 549
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 547 8004
imp 8005 89
= 777 704
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 703 8011
imp 8012 89
imp 8013 119
imp 8006 8014
all 8015
all 8016
all 8017
spec 717 127 1614
spec 8018 17 8019
spec 7999 606 8020
spec 7983 599 8021
spec 7953 1 8022
* 6413 282
s 8024
= 4111 8025
imp 8026 89
all 8027
imp 8028 89
* 1 8025
+ 8030 606
= 599 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8029 8036
imp 8037 89
= 7924 6413
imp 8039 89
all 8040
imp 8041 89
+ 6572 1
= 8043 6572
imp 8044 89
all 8045
imp 8046 89
* 6572 599
s 8048
= 7 8049
imp 8050 89
all 8051
imp 8052 89
* 1 8049
+ 8054 5
= 606 8055
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 8053 8060
imp 8061 89
imp 8062 7951
imp 8047 8063
spec 7603 606 1614
spec 8064 599 8065
spec 107 1767 1614
mp 8042 8066 8067
mp 8038 8068 1614
mp 7923 8023 8069
= 184 512
imp 8071 89
all 8072
imp 8073 89
* 1 512
+ 8075 17
= 282 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
imp 8074 8081
imp 8082 89
subst 8083 5 606 1614 1614
mp 7911 8070 8084
subst 7896 599 1 8085 1614
subst 7879 606 5 7880 8086
mp 1641 1614 8087
intro 8088
mp 7543 7860 8089
intro 8090
dne 8091
intro 8092
intro 8093
gen 8094
gen 8095
mp 7285 1614 8096
mp 7302 8097 1614
intro 8098
mp 7305 7541 8099
intro 8100
mp 7308 7498 8101
intro 8102
mp 7496 7497 8103
intro 8104
intro 8105
mp 7331 1614 1614
intro 8107
intro 8108
mp 7333 1614 8109
intro 8110
dne 8111
mp 7331 8106 8112
intro 8113
mp 7302 1614 1614
intro 8115
intro 8116
mp 7333 1614 8117
intro 8118
dne 8119
mp 7302 8114 8120
intro 8121
mp 7334 8122 1614
mp 7462 1614 8123
intro 8124
gen 8125
mp 7336 1614 8126
intro 8127
dne 8128
mp 7423 1614 8129
intro 8130
gen 8131
mp 7339 7393 8132
intro 8133
dne 8134
intro 8135
mp 766 1614 1614
intro 8137
intro 8138
mp 865 1614 8139
intro 8140
dne 8141
mp 766 8136 8142
intro 8143
mp 863 1614 1614
intro 8145
intro 8146
mp 865 1614 8147
intro 8148
dne 8149
mp 863 8144 8150
intro 8151
mp 866 1614 1614
intro 8153
intro 8154
mp 868 1614 8155
intro 8156
dne 8157
mp 866 8152 8158
intro 8159
mp 868 1614 6847
intro 8161
dne 8162
mp 262 8160 8163
intro 8164
mp 869 8165 1614
mp 7314 1614 8166
intro 8167
gen 8168
mp 871 1614 8169
intro 8170
dne 8171
mp 7278 1614 8172
intro 8173
gen 8174
mp 874 1614 8175
intro 8176
dne 8177
intro 8178
gen 8179
gen 8180
gen 8181
mp 918 7252 8182
intro 8183
* 386 606
s 8185
= 7 8186
imp 8187 89
all 8188
imp 8189 89
* 1 8186
+ 8191 5
= 777 8192
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
imp 8190 8197
imp 8198 89
imp 8199 89
all 8200
imp 819 89
all 8202
imp 8203 89
= 1860 274
imp 8205 89
all 8206
imp 8207 89
imp 8208 89
imp 272 8209
imp 8210 89
imp 8211 89
all 8212
imp 8213 89
all 8214
spec 423 599 1614
spec 8215 282 8216
spec 8204 5 8217
= 184 8186
imp 8219 89
all 8220
imp 8221 89
+ 8191 17
= 777 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
* 648 777
s 8231
= 7 8232
imp 8233 89
all 8234
imp 8235 89
* 1 8232
+ 8237 5
= 810 8238
imp 8239 89
all 8240
imp 8241 89
imp 8242 89
imp 8236 8243
imp 8244 89
* 648 599
s 8246
= 184 8247
imp 8248 89
all 8249
imp 8250 89
* 1 8247
+ 8252 17
= 606 8253
imp 8254 89
all 8255
imp 8256 89
imp 8257 89
imp 8251 8258
imp 8259 89
= 7 8247
imp 8261 89
all 8262
imp 8263 89
+ 8252 5
= 606 8265
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 8264 8270
imp 8271 89
imp 8272 119
imp 8260 8273
* 650 606
s 8275
= 184 8276
imp 8277 89
all 8278
imp 8279 89
* 1 8276
+ 8281 17
= 777 8282
imp 8283 89
all 8284
imp 8285 89
imp 8286 89
imp 8280 8287
imp 8288 89
= 7 8276
imp 8290 89
all 8291
imp 8292 89
+ 8281 5
= 777 8294
imp 8295 89
all 8296
imp 8297 89
imp 8298 89
imp 8293 8299
imp 8300 89
imp 8301 119
imp 8289 8302
all 8303
* 386 777
s 8305
= 184 8306
imp 8307 89
all 8308
imp 8309 89
* 1 8306
+ 8311 17
= 810 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8310 8317
imp 8318 89
= 7 8306
imp 8320 89
all 8321
imp 8322 89
+ 8311 5
= 810 8324
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 8323 8329
imp 8330 89
imp 8331 119
imp 8319 8332
all 8333
all 8334
= 1860 549
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 547 8340
imp 8341 89
= 1860 704
imp 8343 89
all 8344
imp 8345 89
imp 8346 89
imp 703 8347
imp 8348 89
imp 8349 119
imp 8342 8350
all 8351
all 8352
all 8353
spec 717 282 1614
spec 8354 142 8355
spec 8335 17 8356
spec 8304 1 8357
spec 8274 5 8358
= 752 142
imp 8360 89
all 8361
imp 8362 89
= 649 282
imp 8364 89
all 8365
imp 8366 89
imp 8245 8272
imp 8367 8368
imp 770 7702
all 8370
spec 8371 17 1614
spec 8369 1 8372
mp 8363 8373 1614
mp 8199 8374 1614
mp 6553 8359 8375
mp 6735 8376 1614
subst 8245 1 5 8377 1614
mp 8230 1614 8378
intro 8379
gen 8380
mp 8201 8218 8381
intro 8382
dne 8383
intro 8384
intro 8385
intro 8386
gen 8387
gen 8388
gen 8389
gen 8390
gen 8391
gen 8392
gen 8393
mp 844 8184 8394
intro 8395
imp 451 371
imp 332 8397
all 8398
+ 282 17
+ 8400 1
= 8401 5
imp 8402 89
all 8403
imp 8404 89
imp 8405 89
imp 8399 8406
imp 8407 89
imp 8408 89
imp 332 8409
imp 8410 89
imp 8411 89
all 8412
+ 599 127
+ 8414 1
= 8415 5
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 374 8420
imp 8421 89
imp 8422 89
imp 332 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
spec 384 128 1614
spec 8428 5 8429
= 649 1058
imp 8431 89
all 8432
imp 8433 89
+ 1063 142
= 17 8435
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
imp 8434 8440
imp 8441 89
imp 819 281
imp 1037 8443
all 8444
all 8445
imp 8446 89
imp 8442 8447
imp 8448 89
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
all 8453
imp 8454 89
imp 786 737
imp 770 8456
all 8457
all 8458
imp 8459 89
all 8460
= 8 282
imp 8462 89
all 8463
imp 8464 89
imp 8465 371
imp 332 8466
all 8467
imp 819 737
imp 1037 8469
all 8470
all 8471
imp 8472 89
all 8473
imp 8474 89
imp 4008 8475
imp 8468 8476
imp 332 8477
= 5438 5
imp 8479 89
all 8480
imp 8481 89
imp 7701 737
imp 598 8483
all 8484
all 8485
imp 8486 89
all 8487
imp 8488 89
imp 8482 8489
imp 374 8490
imp 332 8491
all 8492
= 4066 608
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 605 8498
imp 8499 89
imp 8500 737
imp 598 8501
all 8502
all 8503
imp 8504 89
all 8505
imp 8506 89
imp 6604 8507
imp 374 8508
imp 332 8509
all 8510
all 8511
spec 750 142 1614
spec 8512 127 8513
spec 8493 17 8514
spec 8478 1 8515
mp 332 8516 1614
mp 8399 8517 1614
= 3999 8400
imp 8519 89
all 8520
imp 8521 89
= 4004 8414
imp 8523 89
all 8524
imp 8525 89
imp 8419 4008
imp 8526 8527
= 5438 17
imp 8529 89
all 8530
imp 8531 89
imp 123 8482
imp 8532 8533
all 8534
spec 140 142 1614
spec 8535 5585 8536
spec 8528 1 8537
= 5585 5585
spec 8520 5 1614
refl 5585
law 8541
mp 8539 8540 8542
intro 8543
mp 8522 8538 8544
mp 8405 8545 1614
mp 5798 8518 8546
= 4044 1811
imp 8548 89
all 8549
imp 8550 89
+ 1816 282
= 17 8552
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 8551 8557
imp 8558 89
imp 7701 281
imp 1806 8560
all 8561
all 8562
imp 8563 89
imp 8559 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
* 650 127
s 8573
= 649 8574
imp 8575 89
all 8576
imp 8577 89
* 1 8574
+ 8579 142
= 5 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8578 8585
imp 8586 89
= 142 7320
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 7318 8592
imp 8593 89
= 127 7320
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 7318 8599
imp 8600 89
imp 8594 8601
imp 1037 8602
all 8603
all 8604
imp 8605 89
imp 8587 8606
imp 8607 89
imp 8608 89
all 8609
imp 8465 503
imp 332 8611
all 8612
imp 4012 584
imp 332 8614
all 8615
* 876 142
s 8617
= 184 8618
imp 8619 89
all 8620
imp 8621 89
* 1 8618
+ 8623 17
= 5 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8622 8629
imp 8630 89
= 282 608
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 605 8636
imp 8637 89
imp 8638 622
imp 1806 8639
all 8640
all 8641
imp 8642 89
imp 8631 8643
imp 8644 89
imp 8645 89
all 8646
imp 8647 89
imp 367 8648
imp 8616 8649
imp 580 8650
imp 367 455
imp 332 8652
all 8653
= 5 6728
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
imp 6727 8659
imp 8660 89
= 599 779
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 776 8666
imp 8667 89
= 127 779
imp 8669 89
all 8670
imp 8671 89
imp 8672 89
imp 776 8673
imp 8674 89
imp 8668 8675
imp 598 8676
all 8677
all 8678
imp 8679 89
imp 8661 8680
imp 8681 89
imp 8682 89
all 8683
imp 8684 89
imp 451 8685
imp 8654 8686
imp 447 8687
all 8688
spec 638 1 1614
spec 637 5 8690
spec 8689 127 8691
spec 8651 17 8692
mp 328 8693 1614
mp 8613 8694 1614
= 8415 17
imp 8696 89
all 8697
imp 8698 89
= 128 8414
imp 8700 89
all 8701
imp 8702 89
+ 606 142
= 143 8704
imp 8705 89
all 8706
imp 8707 89
+ 8704 1
= 8709 5
imp 8710 89
all 8711
imp 8712 89
imp 8713 722
imp 8708 8714
spec 7124 8400 7125
spec 8715 5 8716
+ 17 282
= 8718 8400
spec 8701 282 1614
spec 5238 282 5239
mp 8719 8720 8721
intro 8722
mp 8703 8717 8723
mp 8699 8724 1614
mp 132 8695 8725
= 4098 6326
imp 8727 89
all 8728
imp 8729 89
+ 6331 599
= 17 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8730 8736
imp 8737 89
imp 7724 281
imp 6321 8739
all 8740
all 8741
imp 8742 89
imp 8738 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8748 89
all 8749
imp 8750 89
spec 8749 1 1614
imp 819 8601
imp 1037 8753
all 8754
all 8755
imp 8756 89
imp 8587 8757
imp 8758 89
spec 8567 17 1614
mp 8587 1614 1614
= 282 7622
imp 8762 89
all 8763
imp 8764 89
imp 8765 89
imp 7620 8766
imp 8767 89
= 142 7622
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 7620 8773
imp 8774 89
imp 8768 8775
imp 3790 8776
= 282 779
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 776 8782
imp 8783 89
imp 8668 8784
imp 6321 8785
all 8786
spec 8787 5 1614
spec 8777 1 8788
mp 1037 8789 1614
* 386 810
s 8791
= 7 8792
imp 8793 89
all 8794
imp 8795 89
* 1 8792
+ 8797 5
= 1860 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8796 8803
imp 8804 89
imp 8805 8768
imp 3790 8806
imp 7724 8668
imp 6321 8808
all 8809
spec 8810 5 1614
spec 8807 1 8811
mp 1037 8812 1614
mp 819 8813 1614
mp 8594 8790 8814
intro 8815
intro 8816
gen 8817
gen 8818
mp 8756 8761 8819
intro 8820
mp 8759 8760 8821
intro 8822
mp 8569 8752 8823
intro 8824
intro 8825
mp 8605 1614 1614
intro 8827
intro 8828
mp 8607 1614 8829
intro 8830
dne 8831
mp 8605 8826 8832
intro 8833
intro 8761
intro 8835
mp 8607 1614 8836
intro 8837
dne 8838
mp 8587 8834 8839
intro 8840
mp 8608 8841 1614
mp 8751 1614 8842
intro 8843
gen 8844
mp 8610 8726 8845
intro 8846
dne 8847
mp 8572 1614 8848
intro 8849
gen 8850
mp 8461 8547 8851
intro 8852
dne 8853
intro 8854
mp 8405 1614 1614
intro 8856
intro 8857
mp 8407 1614 8858
intro 8859
dne 8860
mp 8405 8855 8861
intro 8862
mp 8399 1614 1614
intro 8864
intro 8865
mp 8407 1614 8866
intro 8867
dne 8868
mp 8399 8863 8869
intro 8870
mp 8408 1614 1614
intro 8872
intro 8873
mp 8410 1614 8874
intro 8875
dne 8876
mp 8408 8871 8877
intro 8878
mp 332 1614 1614
intro 8880
intro 8881
mp 8410 1614 8882
intro 8883
dne 8884
mp 332 8879 8885
intro 8886
mp 8411 8887 1614
mp 8455 1614 8888
intro 8889
gen 8890
mp 8413 8430 8891
intro 8892
dne 8893
gen 8894
gen 8895
gen 8896
gen 8897
mp 803 8396 8898
intro 8899
imp 786 8601
imp 1405 8901
all 8902
all 8903
imp 8904 89
all 8905
imp 8906 89
imp 367 8907
all 8908
spec 8908 5 1614
mp 2936 8910 2962
intro 8911
= 184 648
imp 8913 89
all 8914
imp 8915 89
imp 8916 8901
all 8917
all 8918
imp 8919 89
all 8920
imp 8921 89
imp 510 8922
imp 8908 8923
all 8924
= 2 17
imp 8926 89
all 8927
imp 8928 89
imp 266 738
all 8930
all 8931
imp 8932 89
all 8933
imp 8934 89
imp 8929 8935
ind 8908
= 0 274
imp 8938 89
all 8939
imp 8940 89
imp 8941 89
imp 272 8942
imp 8943 89
imp 7327 8944
imp 266 8945
all 8946
all 8947
spec 8933 0 1614
= 184 17
imp 8950 89
all 8951
imp 8952 89
spec 196 5 1614
= 752 0
imp 8955 89
all 8956
imp 8957 89
imp 112 3071
imp 8958 8959
spec 6613 0 6614
spec 8960 5 8961
mp 266 8962 1614
spec 112 5 1614
mp 8929 8963 8964
mp 8953 8954 8965
intro 8966
dne 8967
intro 8968
intro 8969
gen 8970
gen 8971
mp 8948 8949 8972
intro 8973
intro 8974
mp 8936 8937 8975
mp 367 1614 1614
= 184 650
imp 8978 89
all 8979
imp 8980 89
imp 819 622
imp 8981 8982
all 8983
all 8984
imp 8985 89
all 8986
imp 8987 89
imp 7629 89
all 8989
imp 786 89
all 8991
imp 8992 89
= 810 274
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 272 8998
imp 8999 89
imp 9000 89
all 9001
imp 9002 89
all 9003
spec 423 282 1614
spec 9004 142 9005
spec 8993 5 9006
imp 7701 8675
imp 880 9008
all 9009
all 9010
imp 9011 89
all 9012
imp 9013 89
* 648 282
s 9015
= 184 9016
imp 9017 89
all 9018
imp 9019 89
* 1 9016
+ 9021 17
= 5 9022
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 9020 9027
imp 9028 89
imp 8784 8675
imp 770 9030
all 9031
all 9032
imp 9033 89
imp 9029 9034
imp 9035 89
imp 9036 89
all 9037
imp 8465 1472
imp 332 9039
all 9040
* 650 599
s 9042
= 184 9043
imp 9044 89
all 9045
imp 9046 89
* 1 9043
+ 9048 17
= 5 9049
imp 9050 89
all 9051
imp 9052 89
imp 9053 89
imp 9047 9054
imp 9055 89
= 599 812
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 809 9061
imp 9062 89
= 127 812
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 809 9068
imp 9069 89
imp 9063 9070
imp 1037 9071
all 9072
all 9073
imp 9074 89
imp 9056 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 8465 9080
imp 9041 9081
imp 3132 9082
imp 367 1923
imp 332 9084
all 9085
= 5 8223
imp 9087 89
all 9088
imp 9089 89
imp 9090 89
imp 8222 9091
imp 9092 89
= 606 7694
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 7692 9098
imp 9099 89
= 127 7694
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 7692 9105
imp 9106 89
imp 9100 9107
imp 598 9108
all 9109
all 9110
imp 9111 89
imp 9093 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
imp 4012 9117
imp 9086 9118
imp 3161 9119
all 9120
= 777 608
imp 9122 89
all 9123
imp 9124 89
imp 9125 89
imp 605 9126
imp 9127 89
imp 9128 622
imp 598 9129
all 9130
all 9131
imp 9132 89
imp 594 9133
imp 9134 89
imp 9135 89
all 9136
imp 9137 89
imp 367 9138
imp 587 9139
imp 580 9140
all 9141
all 9142
spec 638 5 1614
spec 9143 127 9144
spec 9121 17 9145
spec 9083 1 9146
mp 447 9147 1614
= 8 606
imp 9149 89
all 9150
imp 9151 89
imp 9152 1472
imp 332 9153
spec 9154 1 1614
mp 332 9155 1614
= 143 599
imp 9157 89
all 9158
imp 9159 89
imp 5798 123
imp 3042 9161
spec 140 1 1614
spec 139 127 9163
spec 9162 282 9164
mp 451 9165 1614
mp 9160 9166 1614
mp 4012 9156 9167
intro 9168
intro 9169
gen 9170
mp 458 9148 9171
= 5438 142
imp 9173 89
all 9174
imp 9175 89
imp 6604 123
imp 7843 9177
spec 139 599 9163
spec 9178 127 9179
* 648 606
s 9181
= 7 9182
imp 9183 89
all 9184
imp 9185 89
* 1 9182
+ 9187 5
= 777 9188
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 9186 9193
imp 9194 89
= 8 777
imp 9196 89
all 9197
imp 9198 89
imp 9195 9199
= 8 810
imp 9201 89
all 9202
imp 9203 89
imp 819 9204
all 9205
= 8 1860
imp 9207 89
all 9208
imp 9209 89
imp 8211 9210
all 9211
all 9212
spec 643 599 1614
spec 9213 282 9214
spec 9206 17 9215
spec 9200 1 9216
mp 7629 9217 1614
mp 9152 9180 9218
mp 9176 9219 1614
mp 451 9172 9220
imp 7724 9070
imp 1771 9222
all 9223
all 9224
imp 9225 89
all 9226
imp 9227 89
spec 9226 1 1614
= 5 282
imp 9230 89
= 752 606
imp 9232 89
all 9233
imp 9234 89
= 599 8324
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
imp 8323 9240
imp 9241 89
= 142 8324
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 8323 9247
imp 9248 89
imp 9242 9249
imp 9235 9250
= 282 7694
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
imp 7692 9256
imp 9257 89
imp 9100 9258
imp 1806 9259
all 9260
spec 9261 5 1614
spec 9251 1 9262
mp 770 9263 1614
* 386 1860
s 9265
= 7 9266
imp 9267 89
all 9268
imp 9269 89
* 1 9266
+ 9271 5
= 4066 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9270 9277
imp 9278 89
imp 9279 9242
imp 9235 9280
imp 7748 9100
imp 1806 9282
all 9283
spec 9284 5 1614
spec 9281 1 9285
mp 770 9286 1614
mp 7701 9287 1614
mp 8784 9264 9288
intro 9289
spec 7845 282 7846
spec 7852 282 7853
mp 880 9292 1614
mp 3047 9291 9293
mp 9231 9294 1614
mp 770 9290 9295
mp 8675 1614 9296
intro 9297
* 6 777
s 9299
= 184 9300
imp 9301 89
all 9302
imp 9303 89
* 1 9300
+ 9305 17
= 142 9306
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
imp 9304 9311
imp 9312 89
subst 1146 5 282 1614 2631
* 876 810
s 9315
= 7 9316
imp 9317 89
all 9318
imp 9319 89
* 1 9316
+ 9321 5
= 1860 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9320 9327
imp 9328 89
* 1767 777
s 9330
= 7 9331
imp 9332 89
all 9333
imp 9334 89
* 1 9331
+ 9336 5
= 142 9337
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9335 9342
imp 9343 89
= 649 9316
imp 9345 89
all 9346
imp 9347 89
+ 9321 142
= 1860 9349
imp 9350 89
all 9351
imp 9352 89
imp 9353 89
imp 9348 9354
imp 9355 89
* 1767 1860
s 9357
= 4044 9358
imp 9359 89
all 9360
imp 9361 89
* 1 9358
+ 9363 282
= 4066 9364
imp 9365 89
all 9366
imp 9367 89
imp 9368 89
imp 9362 9369
imp 9370 89
= 7 9358
imp 9372 89
all 9373
imp 9374 89
+ 9363 5
= 4066 9376
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
imp 9375 9381
imp 9382 89
imp 9383 5819
imp 9371 9384
* 6413 4066
s 9386
= 184 9387
imp 9388 89
all 9389
imp 9390 89
* 1 9387
+ 9392 17
= 7681 9393
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 9391 9398
imp 9399 89
= 7 9387
imp 9401 89
all 9402
imp 9403 89
+ 9392 5
= 7681 9405
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9404 9410
imp 9411 89
imp 9412 119
imp 9400 9413
all 9414
* 386 7681
s 9416
= 184 9417
imp 9418 89
all 9419
imp 9420 89
* 1 9417
+ 9422 17
= 7779 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9421 9428
imp 9429 89
= 7 9417
imp 9431 89
all 9432
imp 9433 89
+ 9422 5
= 7779 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9434 9440
imp 9441 89
imp 9442 119
imp 9430 9443
all 9444
all 9445
= 7800 549
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
imp 547 9451
imp 9452 89
= 7800 704
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
imp 703 9458
imp 9459 89
imp 9460 119
imp 9453 9461
all 9462
all 9463
all 9464
spec 717 810 1614
spec 9465 777 9466
spec 9446 282 9467
spec 9415 127 9468
spec 9385 1 9469
mp 9356 9470 1614
mp 9329 9471 1614
subst 9344 127 1 9472 1614
intro 9473
* 6 1860
s 9475
= 184 9476
imp 9477 89
all 9478
imp 9479 89
* 1 9476
+ 9481 17
= 4066 9482
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
imp 9480 9487
imp 9488 89
refl 282
law 9490
subst 1924 282 5 9314 9491
subst 9489 5 282 9492 1614
mp 9329 9474 9493
subst 9313 282 5 9314 9494
mp 8675 1614 9495
intro 9496
mp 9231 9298 9497
intro 9498
dne 9499
intro 9500
intro 9501
gen 9502
gen 9503
mp 9011 9229 9504
intro 9505
intro 9506
mp 9033 1614 1614
intro 9508
intro 9509
mp 9035 1614 9510
intro 9511
dne 9512
mp 9033 9507 9513
intro 9514
mp 9029 1614 1614
intro 9516
intro 9517
mp 9035 1614 9518
intro 9519
dne 9520
mp 9029 9515 9521
intro 9522
mp 9036 9523 1614
mp 9228 1614 9524
intro 9525
gen 9526
mp 9038 9221 9527
intro 9528
dne 9529
mp 9014 1614 9530
intro 9531
gen 9532
mp 8990 9007 9533
intro 9534
dne 9535
mp 8988 1614 9536
intro 9537
gen 9538
mp 8906 8977 9539
intro 9540
dne 9541
intro 9542
= 25 183
imp 9544 89
all 9545
imp 9546 89
imp 201 123
imp 9547 9548
spec 139 208 9163
spec 9549 17 9550
spec 117 1 1614
mp 117 9551 9552
mp 510 9553 1614
mp 367 9543 9554
intro 9555
intro 9556
gen 9557
mp 8925 8976 9558
mp 8909 8912 9559
intro 9560
intro 9561
intro 9562
gen 9563
gen 9564
gen 9565
gen 9566
mp 751 8900 9567
intro 9568
+ 557 5
= 9570 282
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 703 9575
imp 9576 89
+ 557 17
= 9578 282
imp 9579 89
all 9580
imp 9581 89
imp 9582 89
imp 547 9583
imp 9584 89
= 752 9016
imp 9586 89
all 9587
imp 9588 89
* 9016 1
+ 9590 127
= 9591 599
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
imp 9589 9596
imp 9597 89
= 7 9016
imp 9599 89
all 9600
imp 9601 89
+ 9590 5
= 9603 599
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9602 9608
imp 9609 89
imp 9610 1362
imp 9598 9611
* 9043 1
+ 9613 17
= 9614 606
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 9047 9619
imp 9620 89
= 7 9043
imp 9622 89
all 9623
imp 9624 89
+ 9613 5
= 9626 606
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 9625 9631
imp 9632 89
imp 9633 119
imp 9621 9634
all 9635
= 674 777
imp 9637 89
all 9638
imp 9639 89
imp 9640 89
imp 673 9641
imp 9642 89
= 392 777
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 390 9648
imp 9649 89
imp 9650 119
imp 9643 9651
all 9652
all 9653
spec 693 142 1614
spec 9654 267 9655
spec 9636 5 9656
spec 9612 1 9657
+ 9021 5
= 599 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9602 9664
imp 9665 89
imp 9666 9610
* 601 1
+ 9668 5
= 9669 606
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 605 9674
imp 9675 89
imp 615 9676
all 9677
= 777 274
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 272 9683
imp 9684 89
= 406 777
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 272 9690
imp 9691 89
imp 9685 9692
all 9693
all 9694
spec 698 142 1614
spec 9695 127 9696
spec 9678 17 9697
spec 9667 5 9698
mp 556 9699 1614
mp 9585 9658 9700
spec 9667 1 9698
mp 711 9702 1614
mp 9577 9701 9703
intro 9704
intro 9705
gen 9706
gen 9707
gen 9708
gen 9709
gen 9710
mp 718 9569 9711
intro 9712
mp 272 1614 1614
intro 9714
intro 9715
mp 280 1614 9716
intro 9717
dne 9718
mp 272 1614 9719
mp 278 1614 1614
intro 9721
intro 9722
mp 280 1614 9723
intro 9724
dne 9725
spec 9580 1 1614
* 515 5
+ 9728 17
= 9729 1
subst 1684 142 274 1614 4147
= 9729 42
= 557 548
spec 66 268 1614
spec 9733 1 9734
refl 406
law 9736
subst 9732 405 273 9735 9737
subst 9730 274 142 9731 9738
mp 407 9727 9739
intro 9740
mp 9582 1614 9741
intro 9742
gen 9743
mp 277 9726 9744
intro 9745
dne 9746
mp 410 9720 9747
intro 9748
intro 9749
gen 9750
gen 9751
gen 9752
gen 9753
mp 699 9713 9754
intro 9755
imp 660 89
all 9757
= 127 17
+ 655 17
= 656 9760
= 4133 5237
= 142 127
imp 9762 9763
spec 4139 17 4140
spec 9764 655 9765
+ 6359 142
= 9767 1
= 599 1
* 650 1
+ 9770 127
+ 6359 127
= 9771 9772
= 752 650
imp 9774 89
all 9775
imp 9776 89
= 649 876
imp 9778 89
all 9779
imp 9780 89
+ 1057 127
= 9782 599
+ 9770 142
= 9784 599
imp 9785 219
imp 9783 9786
imp 9781 9787
= 4044 1767
imp 9789 89
all 9790
imp 9791 89
+ 1810 142
= 9793 606
* 876 1
+ 9795 282
= 9796 606
imp 9797 219
imp 9794 9798
imp 9792 9799
all 9800
= 4098 6413
imp 9802 89
all 9803
imp 9804 89
+ 6325 282
= 9806 777
* 1767 1
+ 9808 17
= 9809 777
imp 9810 219
imp 9807 9811
imp 9805 9812
all 9813
all 9814
= 649 6572
imp 9816 89
all 9817
imp 9818 89
+ 6414 127
= 9820 810
* 6413 1
+ 9822 17
= 9823 810
imp 9824 219
imp 9821 9825
imp 9819 9826
all 9827
all 9828
all 9829
all 4065
spec 668 282 1614
spec 9831 142 9832
spec 9830 17 9833
spec 9815 127 9834
spec 9801 1 9835
spec 9788 5 9836
mp 9777 9837 1614
mp 660 9838 1614
mp 657 9839 1614
mp 123 7038 9840
= 4044 876
imp 9842 89
all 9843
imp 9844 89
= 9767 599
= 9771 599
imp 9847 367
imp 9846 9848
imp 9845 9849
= 4098 1767
imp 9851 89
all 9852
imp 9853 89
+ 1810 282
= 9855 606
+ 9795 142
= 9857 606
imp 9858 219
imp 9856 9859
imp 9854 9860
all 9861
= 4111 6413
imp 9863 89
all 9864
imp 9865 89
+ 6325 599
= 9867 777
imp 9868 9811
imp 9866 9869
all 9870
all 9871
spec 9830 127 9833
spec 9872 17 9873
spec 9862 5 9874
spec 9850 1 9875
mp 654 9876 1614
mp 657 9877 1614
mp 660 9878 1614
mp 219 9841 9879
subst 1146 5 1 9880 2631
subst 954 1 5 9881 4311
refl 9760
law 9883
subst 9773 5 1 9882 9884
= 1 9782
refl 659
law 9887
subst 9886 659 282 1614 9888
subst 9769 659 9760 9885 9889
subst 9768 282 9760 9890 1614
mp 9761 9766 9891
mp 9759 1614 9892
intro 9893
gen 9894
mp 9758 1614 9895
intro 9896
dne 9897
mp 37 1614 9898
intro 9899
gen 9900
mp 677 1614 9901
intro 9902
dne 9903
intro 9904
mp 685 1614 1614
intro 9906
intro 9907
mp 687 1614 9908
intro 9909
dne 9910
mp 685 9905 9911
intro 9912
mp 390 1614 1614
intro 9914
intro 9915
mp 687 1614 9916
intro 9917
dne 9918
mp 390 9913 9919
intro 9920
mp 688 9921 1614
intro 9922
mp 678 1614 1614
intro 9924
intro 9925
mp 680 1614 9926
intro 9927
dne 9928
mp 678 9923 9929
intro 9930
intro 6241
intro 9932
mp 680 1614 9933
intro 9934
dne 9935
mp 673 9931 9936
intro 9937
mp 681 9938 1614
intro 9939
intro 9940
gen 9941
gen 9942
gen 9943
gen 9944
mp 694 9756 9945
intro 9946
s 9767
+ 9948 1
= 9949 9767
imp 9950 89
all 9951
imp 9952 89
spec 196 656 1614
+ 9782 1
= 9955 9767
imp 9956 89
all 9957
imp 9958 89
= 9949 9782
imp 9960 89
all 9961
imp 9962 89
+ 6773 282
s 9964
+ 9965 1
* 876 17
+ 9967 142
= 9966 9968
imp 9969 89
all 9970
imp 9971 89
+ 9968 1
= 9973 5
imp 9974 89
all 9975
imp 9976 89
= 9966 5
imp 9978 89
all 9979
imp 9980 89
imp 9977 9981
imp 9972 9982
* 1767 142
+ 9984 599
s 9985
+ 9986 1
= 9987 17
imp 9988 89
all 9989
imp 9990 89
= 9987 5
imp 9992 89
all 9993
imp 9994 89
imp 123 9995
imp 9991 9996
all 9997
s 656
spec 140 9999 1614
spec 9998 659 10000
spec 9983 656 10001
+ 6359 650
+ 10003 1
= 10004 9782
imp 10005 89
all 10006
imp 10007 89
= 9949 10003
imp 10009 89
all 10010
imp 10011 89
+ 6773 876
= 9966 10013
imp 10014 89
all 10015
imp 10016 89
+ 10013 1
= 10018 5
imp 10019 89
all 10020
imp 10021 89
imp 10022 9981
imp 10017 10023
+ 655 648
spec 9998 10025 10000
spec 10024 659 10026
+ 6359 648
+ 10028 1
= 10029 10003
imp 10030 89
all 10031
imp 10032 89
= 9949 10028
imp 10034 89
all 10035
imp 10036 89
+ 6773 650
= 9966 10038
imp 10039 89
all 10040
imp 10041 89
+ 10038 1
= 10043 5
imp 10044 89
all 10045
imp 10046 89
imp 10047 9981
imp 10042 10048
+ 655 386
spec 9998 10050 10000
spec 10049 10025 10051
= 9999 10050
= 9948 1
imp 10054 9981
spec 125 9999 1614
spec 10055 10050 10056
= 1 10028
addS 655 127
law 10059
refl 10050
law 10061
subst 10058 10050 9999 10060 10062
mp 10053 10057 10063
mp 10037 10052 10064
+ 6359 1
= 10066 6359
imp 10067 89
all 10068
imp 10069 89
+ 6773 1
= 10071 6773
imp 10072 89
all 10073
imp 10074 89
+ 6773 5
= 10043 10076
imp 10077 89
all 10078
imp 10079 89
imp 4203 10080
imp 10075 10081
+ 9984 1
= 10083 9984
imp 10084 89
all 10085
imp 10086 89
+ 9984 17
+ 10088 1
+ 9984 5
= 10089 10090
imp 10091 89
all 10092
imp 10093 89
imp 123 10094
imp 10087 10095
all 10096
+ 8024 1
= 10098 127
imp 10099 89
all 10100
imp 10101 89
+ 8024 17
+ 10103 1
= 10104 150
imp 10105 89
all 10106
imp 10107 89
imp 123 10108
imp 10102 10109
all 10110
all 10111
spec 159 655 1614
spec 10112 655 10113
spec 10097 386 10114
spec 10082 648 10115
spec 107 655 1614
mp 10070 10116 10117
mp 654 10118 1614
mp 10033 10065 10119
mp 10012 10027 10120
+ 1057 1
= 10122 9782
imp 10123 89
all 10124
imp 10125 89
= 10004 1057
imp 10127 89
all 10128
imp 10129 89
= 10018 9967
imp 10131 89
all 10132
imp 10133 89
+ 9967 1
= 10135 5
imp 10136 89
all 10137
imp 10138 89
imp 10139 10022
imp 10134 10140
+ 9984 1767
+ 10142 1
= 10143 17
imp 10144 89
all 10145
imp 10146 89
= 10143 5
imp 10148 89
all 10149
imp 10150 89
imp 123 10151
imp 10147 10152
all 10153
spec 140 10025 1614
spec 10154 658 10155
spec 10141 659 10156
* 650 183
+ 10158 1
= 10159 1057
imp 10160 89
all 10161
imp 10162 89
= 10004 10158
imp 10164 89
all 10165
imp 10166 89
* 876 386
= 10018 10168
imp 10169 89
all 10170
imp 10171 89
+ 10168 1
= 10173 5
imp 10174 89
all 10175
imp 10176 89
imp 10177 10022
imp 10172 10178
* 648 6
spec 10154 10180 10155
spec 10179 658 10181
= 10025 10180
= 10003 1
imp 10184 10022
spec 125 10025 1614
spec 10185 10180 10186
= 1 10158
mulS 648 5
law 10189
refl 10180
law 10191
subst 10188 10180 10025 10190 10192
mp 10183 10187 10193
mp 10167 10182 10194
= 10173 1810
imp 10196 89
all 10197
imp 10198 89
imp 3071 10199
imp 6772 10200
= 4111 1767
imp 10202 89
all 10203
imp 10204 89
* 1767 17
+ 10206 1
= 10207 6325
imp 10208 89
all 10209
imp 10210 89
imp 123 10211
imp 10205 10212
all 10213
= 7924 127
imp 10215 89
all 10216
imp 10217 89
* 6413 17
+ 10219 1
= 10220 163
imp 10221 89
all 10222
imp 10223 89
imp 123 10224
imp 10218 10225
all 10226
all 10227
spec 172 648 1614
spec 10228 648 10229
spec 10214 6 10230
spec 10201 1 10231
mp 6768 10232 6806
mp 201 10233 1614
mp 10163 10195 10234
mp 10130 10157 10235
= 659 659
spec 10124 17 1614
mp 10237 10238 9888
intro 10239
mp 10126 10236 10240
mp 10008 10121 10241
mp 9963 10002 10242
= 659 656
= 9782 1
imp 10245 9977
spec 125 659 1614
spec 10246 656 10247
= 1 9767
refl 656
law 10250
subst 10249 656 282 1614 10251
subst 10245 282 656 10252 1614
mp 10244 10248 10253
mp 9959 10243 10254
mp 9953 9954 10255
intro 10256
imp 219 89
spec 646 1 1614
spec 645 5 10259
mp 10258 10260 1614
mp 201 10257 10261
intro 10262
dne 10263
intro 10264
intro 10265
intro 10266
gen 10267
gen 10268
gen 10269
gen 10270
gen 10271
gen 10272
mp 669 9947 10273
intro 10274
imp 954 89
spec 225 1 1614
spec 224 5 10277
mp 219 10278 5950
imp 1362 136
spec 125 5 1614
spec 10280 1 10281
subst 954 1 5 1614 4311
mp 119 10282 10283
mp 123 1614 10284
intro 10285
mp 10276 10279 10286
intro 10287
gen 10288
gen 10289
mp 647 10275 10290
intro 10291
+ 5 273
= 10293 142
spec 3040 273 1614
* 5 515
+ 17 10296
= 10297 1
spec 3606 273 3607
subst 10298 274 142 9731 10299
mp 10294 10295 10300
intro 10301
mp 3042 1614 10302
intro 10303
gen 10304
mp 277 9726 10305
intro 10306
dne 10307
intro 10308
gen 10309
gen 10310
gen 10311
gen 10312
mp 644 10292 10313
intro 10314
s 4090
* 10316 1
* 9016 17
s 10318
= 10317 10319
imp 10320 89
all 10321
imp 10322 89
imp 1314 10323
all 10324
imp 10325 89
all 10326
imp 219 455
imp 332 10328
all 10329
* 6 599
s 10331
* 10332 1
* 7616 17
s 10334
= 10333 10335
imp 10336 89
all 10337
imp 10338 89
imp 510 10339
all 10340
imp 10341 89
all 10342
imp 10343 89
imp 10330 10344
imp 447 10345
spec 529 17 1614
spec 10346 5 10347
mp 580 10348 1614
mp 587 10349 1614
+ 9021 127
= 5 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 9589 10356
imp 10357 89
imp 786 8675
imp 770 10359
all 10360
all 10361
imp 10362 89
imp 10358 10363
imp 10364 89
imp 10365 89
all 10366
imp 10367 89
s 9728
* 514 282
+ 10370 17
* 10369 10371
+ 282 10372
= 10373 549
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 547 10378
imp 10379 89
* 9043 127
s 10381
* 9042 606
+ 10383 142
* 10382 10384
+ 606 10385
= 10386 608
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 605 10391
imp 10392 89
imp 615 10393
imp 598 10394
all 10395
all 10396
imp 10397 89
imp 10380 10398
imp 10399 89
s 405
* 267 142
+ 10402 5
* 10401 10403
+ 142 10404
spec 10366 10405 1614
= 25 514
imp 10407 89
all 10408
imp 10409 89
imp 136 7851
spec 190 5 1614
spec 10411 267 10412
= 143 514
imp 10414 89
all 10415
imp 10416 89
imp 5798 136
imp 3998 10418
= 143 17
imp 10420 89
all 10421
imp 10422 89
imp 123 722
imp 10423 10424
all 10425
spec 140 5 1614
spec 10426 127 10427
spec 10419 267 10428
mp 2956 10429 1614
+ 7519 1
= 10431 514
imp 10432 89
all 10433
imp 10434 89
= 143 7519
imp 10436 89
all 10437
imp 10438 89
* 51 282
= 3999 10440
imp 10441 89
all 10442
imp 10443 89
+ 10440 1
= 10445 5
imp 10446 89
all 10447
imp 10448 89
imp 10449 5798
imp 10444 10450
= 4004 17
imp 10452 89
all 10453
imp 10454 89
imp 123 4008
imp 10455 10456
all 10457
spec 140 127 1614
spec 10458 6900 10459
spec 10451 267 10460
= 127 6900
spec 5820 6900 5821
= 1 7519
spec 56 127 1614
refl 6900
law 10466
subst 10464 6900 127 10465 10467
mp 10462 10463 10468
mp 10439 10461 10469
= 143 142
imp 10471 89
all 10472
imp 10473 89
= 10445 655
imp 10475 89
all 10476
imp 10477 89
imp 5798 10478
imp 3950 10479
= 319 650
imp 10481 89
all 10482
imp 10483 89
+ 6496 1
= 10485 1057
imp 10486 89
all 10487
imp 10488 89
imp 123 10489
imp 10484 10490
all 10491
= 10485 163
imp 10493 89
all 10494
imp 10495 89
imp 123 10496
imp 580 10497
all 10498
all 10499
spec 172 51 1614
spec 10500 183 10501
spec 10492 127 10502
spec 10480 127 10503
spec 323 17 1614
mp 3946 10504 10505
spec 107 127 1614
mp 10474 10506 10507
mp 10435 10470 10508
mp 10417 10430 10509
mp 10410 10413 10510
mp 547 1614 10511
* 1 10403
+ 10513 142
* 10514 268
+ 10515 5
= 10405 10516
spec 10375 10514 1614
s 557
* 10519 10371
+ 282 10520
* 1 10371
+ 10522 282
* 10523 515
+ 10524 17
= 10521 10525
s 9590
* 9015 599
+ 10528 5
* 10527 10529
+ 599 10530
* 1 10529
+ 10532 599
* 10533 9016
+ 10534 5
= 10531 10535
all 10536
s 9613
* 9042 17
+ 10539 5
* 10538 10540
+ 17 10541
* 1 10540
+ 10543 17
* 10544 9043
+ 10545 5
= 10542 10546
all 10547
all 10548
spec 542 267 1614
spec 10549 142 10550
spec 10537 5 10551
spec 10526 1 10552
mp 10517 10518 10553
intro 10554
mp 10377 10512 10555
intro 10556
mp 10380 1614 10557
= 9668 10385
imp 10559 89
all 10560
imp 10561 89
* 8186 1
= 10563 5
imp 10564 89
all 10565
imp 10566 89
+ 777 5
= 10568 8223
imp 10569 89
all 10570
imp 10571 89
imp 10572 89
imp 8222 10573
imp 10574 89
imp 10567 10575
imp 8230 10576
+ 10528 127
* 10319 10578
= 184 8232
imp 10580 89
all 10581
imp 10582 89
+ 8237 17
= 810 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10583 10589
imp 10590 89
* 8232 1
= 10592 5
imp 10593 89
all 10594
imp 10595 89
+ 810 5
= 10597 10584
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 10583 10602
imp 10603 89
imp 10596 10604
imp 10591 10605
all 10606
= 184 8792
imp 10608 89
all 10609
imp 10610 89
+ 8797 17
= 1860 10612
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 10611 10617
imp 10618 89
* 8792 1
= 10620 5
imp 10621 89
all 10622
imp 10623 89
+ 1860 5
= 10625 10612
imp 10626 89
all 10627
imp 10628 89
imp 10629 89
imp 10611 10630
imp 10631 89
imp 10624 10632
imp 10619 10633
all 10634
all 10635
= 4066 549
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 547 10641
imp 10642 89
+ 4066 5
= 10644 549
imp 10645 89
all 10646
imp 10647 89
imp 10648 89
imp 547 10649
imp 10650 89
imp 561 10651
imp 10643 10652
all 10653
all 10654
all 10655
spec 575 599 1614
spec 10656 282 10657
spec 10636 5 10658
spec 10607 1 10659
spec 10577 10579 10660
mp 615 10661 1614
= 9668 10382
imp 10663 89
all 10664
imp 10665 89
* 876 606
s 10667
* 10668 142
s 10669
= 10563 10670
imp 10671 89
all 10672
imp 10673 89
* 10670 5
= 10563 10675
imp 10676 89
all 10677
imp 10678 89
imp 10674 10679
= 10592 17
imp 10681 89
all 10682
imp 10683 89
= 10592 69
imp 10685 89
all 10686
imp 10687 89
imp 10684 10688
all 10689
spec 352 10316 1614
spec 10690 10319 10691
spec 10680 10578 10692
* 6 606
s 10694
* 10695 1
= 10696 10670
imp 10697 89
all 10698
imp 10699 89
imp 3535 10700
spec 10701 5 1614
mp 598 10702 1614
mp 10666 10693 10703
mp 10562 10662 10704
intro 10705
intro 10706
gen 10707
gen 10708
mp 10397 10558 10709
intro 10710
mp 10400 10406 10711
intro 10712
mp 10368 1614 10713
intro 10714
gen 10715
mp 10327 10350 10716
intro 10717
dne 10718
intro 10719
intro 10720
intro 10721
gen 10722
gen 10723
gen 10724
gen 10725
mp 639 10315 10726
intro 10727
mp 547 1614 1614
intro 10729
intro 10730
mp 555 1614 10731
intro 10732
dne 10733
mp 547 1614 10734
mp 553 1614 1614
intro 10736
intro 10737
mp 555 1614 10738
intro 10739
dne 10740
+ 599 17
= 10742 10351
imp 10743 89
all 10744
imp 10745 89
= 9590 17
imp 10747 89
all 10748
+ 606 127
+ 9048 142
= 10750 10751
imp 10752 89
all 10753
imp 10754 89
* 8 9016
+ 10756 127
= 10742 10757
spec 10753 8 1614
* 18 9043
+ 10760 142
= 5237 10761
* 5 9016
+ 10763 127
refl 599
law 10765
subst 1955 599 10764 1614 10766
* 17 9043
+ 10768 142
+ 10769 1
= 10770 10761
* 9043 5
= 1 10772
refl 9590
law 10774
subst 10773 9590 17 1614 10775
subst 1126 17 9590 10776 4348
+ 10769 10772
= 10778 1
* 1 2449
* 5 2449
+ 283 127
+ 10781 10782
+ 5 10783
+ 1891 10784
+ 10780 10785
+ 1 10786
= 1 10761
= 10761 1
+ 10781 283
+ 5 10790
+ 1891 10791
+ 10780 10792
+ 1 10793
+ 10794 127
* 5 2511
* 17 2511
+ 10797 4816
+ 17 10798
+ 964 10799
+ 10796 10800
+ 5 10801
+ 10802 142
= 10803 1
+ 10793 127
+ 1 10805
+ 10801 142
+ 5 10807
= 10808 8
= 10807 1
+ 10792 127
+ 10780 10811
+ 10800 142
+ 10796 10813
+ 10796 1
= 10814 10815
= 10813 1
+ 10791 127
+ 1891 10818
+ 10799 142
+ 964 10820
+ 964 1
= 10821 10822
= 10820 1
+ 10790 127
+ 5 10825
+ 10798 142
+ 17 10827
= 10828 25
+ 10798 1
+ 4816 1
+ 10797 10831
= 10830 10832
* 599 606
* 127 10834
+ 10835 5
+ 10836 1
+ 10835 8
= 10837 10838
all 10839
spec 23 10781 1614
spec 10840 283 10841
spec 10833 127 10842
refl 10826
law 10844
subst 10829 10825 10783 10843 10845
+ 10799 1
+ 17 10830
= 10847 10848
+ 127 8
= 174 10850
all 10851
spec 23 5 1614
spec 10852 10790 10853
spec 10849 127 10854
subst 10824 10826 10784 10846 10855
refl 10819
law 10857
subst 10823 10818 10784 10856 10858
+ 10800 1
+ 964 10847
= 10860 10861
+ 4956 5
+ 10863 1
+ 4956 8
= 10864 10865
all 10866
spec 23 1891 1614
spec 10867 10791 10868
spec 10862 127 10869
subst 10817 10819 10785 10859 10870
refl 10812
law 10872
subst 10816 10811 10785 10871 10873
+ 10801 1
+ 10796 10860
= 10875 10876
* 17 10834
+ 10878 5
+ 10879 1
+ 10878 8
= 10880 10881
all 10882
spec 23 10780 1614
spec 10883 10792 10884
spec 10877 127 10885
subst 10810 10812 10786 10874 10886
refl 10806
law 10888
subst 10809 10805 10786 10887 10889
+ 10802 1
+ 5 10875
= 10891 10892
spec 23 1 1614
spec 22 10793 10894
spec 10893 127 10895
subst 10804 10806 10787 10890 10896
= 10761 4133
= 10760 1
+ 2449 282
+ 51 10900
* 13 10901
+ 2511 599
+ 51 10903
* 5649 10904
= 10905 1
+ 10780 1891
+ 1 10907
+ 10908 10791
+ 10796 964
+ 5 10910
+ 10911 10799
= 10912 1
+ 10907 10791
+ 1 10914
+ 10910 10799
+ 5 10916
= 10917 8
+ 10910 1
+ 10796 10822
= 10919 10920
spec 10883 1891 10884
spec 10921 10791 10922
refl 10915
law 10924
subst 10918 10914 10793 10923 10925
+ 10911 1
+ 5 10919
= 10927 10928
spec 22 10907 10894
spec 10929 10791 10930
subst 10913 10915 10794 10926 10931
* 1 10901
* 5 10901
+ 10933 10934
* 5 10904
* 17 10904
+ 10936 10937
= 10938 1
+ 10908 10934
+ 10911 10937
= 10941 10927
= 10937 1
* 5 51
* 5 10900
+ 10944 10945
* 17 10903
+ 2212 10947
= 10948 1
+ 5 10945
+ 17 10947
= 10951 25
+ 2511 1
* 17 10953
+ 10797 70
= 10954 10955
* 127 8
+ 163 341
= 10957 10958
all 10959
spec 74 5 1614
spec 10960 2449 10961
spec 10956 282 10962
refl 10950
law 10964
subst 10952 10945 10790 10963 10965
+ 1 10947
= 10948 10967
spec 53 5 1614
refl 10946
law 10970
subst 10968 10944 5 10969 10971
subst 10949 10950 10791 10966 10972
* 17 319
+ 2212 70
= 10974 10975
spec 10960 51 10961
spec 10976 10900 10977
subst 10943 10946 10791 10973 10978
refl 10940
law 10980
subst 10942 10934 10791 10979 10981
+ 1 10937
= 10938 10983
= 10936 1
* 1 10900
+ 52 10986
* 5 10903
+ 10944 10988
= 10989 1
+ 1 10986
+ 5 10988
= 10992 8
* 5 10953
+ 10796 59
= 10994 10995
spec 74 1 1614
spec 73 2449 10997
spec 10996 282 10998
refl 10991
law 11000
subst 10993 10986 10907 10999 11001
+ 1 10988
= 10989 11003
spec 53 1 1614
refl 10987
law 11006
subst 11004 52 1 11005 11007
subst 10990 10991 10908 11002 11008
* 5 319
+ 10944 59
= 11010 11011
spec 73 51 10997
spec 11012 10900 11013
subst 10985 10987 10908 11009 11014
refl 10935
law 11016
subst 10984 10933 10908 11015 11017
subst 10939 10940 10909 10982 11018
* 5649 1
+ 59 70
= 11020 11021
spec 80 1 1614
spec 79 5 11023
spec 11022 10901 11024
subst 10906 10935 10909 11019 11025
subst 10906 10909 10794 10932 11026
* 13 9016
* 5649 9043
= 11029 11020
= 9043 1
+ 10900 51
+ 10903 51
= 11033 1
+ 51 282
+ 2449 11035
+ 2511 319
+ 51 10953
= 11037 11038
+ 10834 8
+ 10834 1
+ 5 11041
= 11040 11042
all 11043
spec 34 2449 1614
spec 11044 51 11045
spec 11039 282 11046
+ 282 51
+ 2449 11048
+ 599 51
+ 2511 11050
= 11051 10953
spec 5309 51 5310
refl 11049
law 11054
subst 11052 11048 11035 11053 11055
+ 10903 1
+ 2511 4004
= 11057 11058
+ 10834 5
+ 11060 1
= 11061 11040
all 11062
spec 23 2449 1614
spec 11063 282 11064
spec 11059 51 11065
subst 11034 11049 11036 11056 11066
subst 11034 11036 10901 11047 11067
s 10900
= 1 11033
+ 10900 0
s 11071
+ 10903 0
s 11073
= 11074 208
add0 10900
law 11076
refl 11072
law 11078
subst 11075 11071 10900 11077 11079
addS 10900 0
law 11081
subst 11034 11072 11069 11080 11082
refl 11032
law 11084
subst 11070 11032 11069 11083 11085
= 9043 208
= 9042 1
+ 51 142
* 11089 282
* 11035 599
= 11091 1
+ 282 2449
spec 5309 2449 5310
+ 10440 2449
* 51 599
+ 11096 2511
+ 1 2511
= 11097 11098
spec 56 282 1614
refl 11095
law 11101
subst 11099 10440 282 11100 11102
* 11035 1
+ 55 1219
= 11104 11105
+ 51 5
* 11107 1
+ 55 59
= 11108 11109
all 11110
spec 80 51 1614
spec 11111 142 11112
spec 11106 282 11113
subst 11092 11095 11093 11103 11114
subst 11092 11093 10900 11094 11115
= 9042 4842
= 650 1
+ 142 51
spec 4947 51 4948
= 1 11048
= 11048 1
+ 142 0
s 11123
+ 282 0
s 11125
= 11126 208
add0 142
law 11128
refl 11124
law 11130
subst 11127 11123 142 11129 11131
addS 142 0
law 11133
subst 11122 11124 648 11132 11134
refl 11119
law 11136
subst 11121 11119 648 11135 11137
subst 11118 11119 11089 11120 11138
refl 9015
law 11140
subst 11117 648 11089 11139 11141
subst 11088 11090 10900 11116 11142
refl 9016
law 11144
subst 11087 9015 10900 11143 11145
subst 11031 11069 11032 11086 11146
subst 11031 11032 10901 11068 11147
refl 11028
law 11149
subst 11030 9016 10901 11148 11150
= 10760 9048
refl 10756
law 11153
subst 11152 8 13 5671 11154
subst 10899 11028 10902 11151 11155
subst 10899 10902 10794 11027 11156
refl 10757
law 11158
subst 10898 10756 10794 11157 11159
subst 10789 10795 10787 10897 11160
subst 10788 10757 10787 11161 11159
+ 10784 10908
+ 4816 142
+ 10797 11164
+ 17 11165
+ 11166 10911
= 11167 1
+ 1891 10783
+ 10780 11169
+ 1 11170
+ 5 11171
+ 964 11165
+ 10796 11173
+ 5 11174
+ 17 11175
= 11176 1
+ 5 11170
+ 1 11178
+ 17 11174
+ 5 11180
= 11181 8
= 11180 1
+ 5 11169
+ 10780 11184
+ 17 11173
+ 10796 11186
= 11187 10815
+ 17 10822
+ 964 25
= 11189 11190
+ 5 128
= 10850 11192
all 11193
spec 34 5 1614
spec 11194 1891 11195
spec 11191 10783 11196
refl 11185
law 11198
subst 11188 11184 10785 11197 11199
+ 17 10815
+ 10796 25
= 11201 11202
spec 11194 10780 11195
spec 11203 11169 11204
subst 11183 11185 10786 11200 11205
refl 11179
law 11207
subst 11182 11178 10786 11206 11208
spec 11194 1 11195
spec 32 11170 11210
subst 11177 11179 10787 11209 11211
+ 10783 10908
+ 5 11213
+ 11165 10911
+ 17 11215
= 11216 25
= 11215 1
+ 1891 10782
+ 10780 11219
+ 1 11220
+ 10781 11221
+ 964 11164
+ 10796 11223
+ 5 11224
+ 10797 11225
= 11226 1
+ 10781 11220
+ 1 11228
+ 10797 11224
+ 5 11230
= 11231 8
= 11230 1
+ 10781 11219
+ 10780 11234
+ 10797 11223
+ 10796 11236
= 11237 10815
+ 10797 10822
+ 10797 1
+ 964 11240
= 11239 11241
+ 10835 1
+ 5 11243
= 10838 11244
all 11245
spec 34 10781 1614
spec 11246 1891 11247
spec 11242 10782 11248
refl 11235
law 11250
subst 11238 11234 11169 11249 11251
+ 10797 10815
+ 10796 11240
= 11253 11254
spec 11246 10780 11247
spec 11255 11219 11256
subst 11233 11235 11170 11252 11257
refl 11229
law 11259
subst 11232 11228 11170 11258 11260
+ 10797 8
+ 5 11240
= 11262 11263
spec 11246 1 11247
spec 11264 11220 11265
subst 11227 11229 11171 11261 11266
+ 10782 10908
+ 10781 11268
+ 11164 10911
+ 10797 11270
= 11271 11240
= 11270 1
+ 1891 127
+ 10780 11274
+ 1 11275
+ 283 11276
+ 964 142
+ 10796 11278
+ 5 11279
+ 4816 11280
= 11281 1
+ 283 11275
+ 1 11283
+ 4816 11279
+ 5 11285
= 11286 8
= 11285 1
+ 283 11274
+ 10780 11289
+ 4816 11278
+ 10796 11291
= 11292 10815
+ 4816 10822
+ 964 10831
= 11294 11295
+ 4884 8
+ 4884 1
+ 5 11298
= 11297 11299
all 11300
spec 34 283 1614
spec 11301 1891 11302
spec 11296 127 11303
refl 11290
law 11305
subst 11293 11289 11219 11304 11306
+ 4816 10815
+ 10796 10831
= 11308 11309
spec 11301 10780 11302
spec 11310 11274 11311
subst 11288 11290 11220 11307 11312
refl 11284
law 11314
subst 11287 11283 11220 11313 11315
+ 4816 8
+ 5 10831
= 11317 11318
spec 11301 1 11302
spec 11319 11275 11320
subst 11282 11284 11221 11316 11321
+ 127 10908
+ 283 11323
+ 142 10911
+ 4816 11325
= 11326 10831
= 11325 1
+ 127 10907
+ 1 11329
+ 142 10910
+ 5 11331
= 11332 8
= 11331 1
+ 127 1891
+ 10780 11335
+ 142 964
+ 10796 11337
= 11338 10815
spec 4824 1891 4825
refl 11336
law 11341
subst 11339 11335 11274 11340 11342
+ 142 10815
+ 10796 143
= 11344 11345
+ 282 8
+ 5 3999
= 11347 11348
all 11349
spec 34 127 1614
spec 11350 10780 11351
spec 11346 1891 11352
subst 11334 11336 11275 11343 11353
refl 11330
law 11355
subst 11333 11329 11275 11354 11356
+ 142 8
+ 5 143
= 11358 11359
spec 11350 1 11351
spec 11360 10907 11361
subst 11328 11330 11276 11357 11362
refl 11324
law 11364
subst 11327 11323 11276 11363 11365
+ 11164 1
+ 4816 143
= 11367 11368
+ 4884 5
+ 11370 1
= 11371 11297
all 11372
spec 23 283 1614
spec 11373 127 11374
spec 11369 10908 11375
subst 11273 11324 11277 11366 11376
subst 11273 11277 11221 11322 11377
refl 11269
law 11379
subst 11272 11268 11221 11378 11380
+ 11165 1
+ 10797 11367
= 11382 11383
spec 10840 10782 10841
spec 11384 10908 11385
subst 11218 11269 11222 11381 11386
subst 11218 11222 11171 11267 11387
refl 11214
law 11389
subst 11217 11213 11171 11388 11390
+ 11166 1
+ 17 11382
= 11392 11393
spec 10852 10783 10853
spec 11394 10908 11395
subst 11168 11214 11172 11391 11396
subst 11168 11172 10787 11212 11397
+ 10784 9590
+ 11166 10772
= 11400 11392
= 10772 1
* 10901 1
* 10904 5
= 11404 1
* 10900 1
+ 55 11406
* 10903 5
+ 248 11408
= 11409 1
+ 1 11406
+ 5 11408
= 11412 8
= 11408 1
+ 2737 1219
* 2511 5
+ 11416 2525
= 11417 1
+ 10780 1219
+ 10796 2525
= 11420 10815
= 1657 4842
spec 66 282 1614
spec 11422 1 11423
refl 11419
law 11425
subst 11421 1219 1891 11424 11426
= 11417 5970
= 11416 1
* 142 1891
* 282 964
= 11431 1
* 1837 282
* 283 1
* 5 1219
= 11434 11435
spec 85 142 2807
spec 11436 282 11437
* 1252 282
* 1217 599
= 11440 4842
spec 2686 1 2687
refl 11439
law 11443
subst 11441 1252 1837 11442 11444
= 1 11440
spec 2906 1 2907
spec 2722 282 11447
subst 11446 11439 11430 11448 11444
subst 11432 11439 11433 11445 11449
subst 11432 11433 10780 11438 11450
* 282 2525
= 11452 1219
refl 2738
law 11454
subst 11453 1219 1891 11424 11455
* 2511 1
* 282 1657
= 11457 11458
spec 2906 282 2907
spec 11459 1 11460
subst 11429 2738 11430 11456 11461
subst 11429 11430 10780 11451 11462
refl 11415
law 11464
subst 11428 2737 10780 11463 11465
subst 11418 11419 10907 11427 11466
* 10903 1
+ 11457 1657
= 11468 11469
* 11060 1
* 10834 1
+ 11472 59
= 11471 11473
all 11474
spec 80 2449 1614
spec 11475 282 11476
spec 11470 1 11477
subst 11414 11415 10907 11467 11478
refl 11411
law 11480
subst 11413 11406 10907 11479 11481
+ 1 11408
= 11409 11483
spec 56 1 1614
refl 11407
law 11486
subst 11484 55 1 11485 11487
subst 11410 11411 10908 11482 11488
* 10904 1
+ 55 11468
= 11490 11491
spec 11111 10900 11112
spec 11492 1 11493
subst 11405 11407 10908 11489 11494
= 10772 64
subst 11496 9016 10901 11148 10775
subst 11402 11403 10908 11495 11497
refl 11399
law 11499
subst 11401 9590 10908 11498 11500
+ 1 10772
= 10778 11502
= 10769 1
= 10769 4133
= 10768 1
= 10768 70
refl 10763
law 11508
subst 11507 9016 10901 11148 11509
subst 11506 10934 10791 10979 11510
refl 10764
law 11512
subst 11505 10763 10791 11511 11513
subst 11504 10818 10784 10856 11514
+ 10764 9590
refl 11516
law 11517
subst 11503 10764 10784 11515 11518
subst 10779 11399 11163 11501 11519
subst 10779 11163 10787 11398 11520
subst 10779 10787 10757 11162 11521
subst 10771 9590 17 10777 11522
subst 10762 10764 599 10767 11523
mp 10758 10759 11524
intro 11525
mp 10755 1614 11526
intro 11527
gen 11528
mp 10749 1614 11529
intro 11530
dne 11531
mp 10746 1614 11532
intro 11533
gen 11534
mp 552 10741 11535
intro 11536
dne 11537
mp 566 10735 11538
intro 11539
intro 11540
intro 11541
gen 11542
gen 11543
gen 11544
gen 11545
gen 11546
mp 576 10728 11547
intro 11548
* 753 1347
+ 127 11550
= 11551 1
* 1 2407
* 127 127
* 17 11554
* 1 11555
+ 17 1492
+ 5 11557
+ 11556 11558
+ 2790 11559
+ 11553 11560
+ 64 11561
* 5 1347
+ 11563 127
* 11564 648
+ 11565 17
= 1 11566
= 11566 1
+ 11556 11557
+ 2790 11569
+ 11553 11570
+ 64 11571
+ 11572 5
* 5 1487
* 142 142
* 127 11575
* 5 11576
+ 127 2149
+ 11577 11578
+ 2690 11579
+ 11574 11580
+ 2177 11581
+ 11582 17
= 11583 1
+ 11571 5
+ 64 11585
+ 11581 17
+ 2177 11587
+ 2177 1
= 11588 11589
= 11587 1
+ 11570 5
+ 11553 11592
+ 11580 17
+ 11574 11594
+ 11574 1
= 11595 11596
= 11594 1
+ 11569 5
+ 2790 11599
+ 11579 17
+ 2690 11601
+ 2690 1
= 11602 11603
= 11601 1
+ 11557 5
+ 11556 11606
+ 11578 17
+ 11577 11608
+ 11577 1
= 11609 11610
= 11608 1
+ 5 1492
+ 17 11613
+ 127 25
+ 17 128
= 11615 11616
all 11360
spec 34 17 1614
spec 11618 5 11619
spec 11617 1492 11620
+ 1492 5
+ 17 11622
+ 2149 17
+ 127 11624
= 11625 128
+ 2149 1
+ 1 2149
= 11627 11628
spec 15 1492 1614
spec 11629 5 11630
refl 11623
law 11632
subst 11626 11622 11613 11631 11633
+ 11578 1
+ 127 11627
= 11635 11636
= 5706 11358
all 11638
spec 23 17 1614
spec 11639 1492 11640
spec 11637 5 11641
subst 11612 11623 11614 11634 11642
subst 11612 11614 11558 11621 11643
refl 11607
law 11645
subst 11611 11606 11558 11644 11646
+ 11579 1
+ 11577 11635
= 11648 11649
* 282 282
* 142 11651
* 17 11652
+ 11653 5
+ 11654 1
+ 11653 8
= 11655 11656
all 11657
spec 23 11556 1614
spec 11658 11557 11659
spec 11650 5 11660
subst 11605 11607 11559 11647 11661
refl 11600
law 11663
subst 11604 11599 11559 11662 11664
+ 11580 1
+ 2690 11648
= 11666 11667
* 17 2449
+ 11669 5
+ 11670 1
+ 11669 8
= 11671 11672
all 11673
spec 23 2790 1614
spec 11674 11569 11675
spec 11668 5 11676
subst 11598 11600 11560 11665 11677
refl 11593
law 11679
subst 11597 11592 11560 11678 11680
+ 11581 1
+ 11574 11666
= 11682 11683
* 17 884
+ 11685 5
+ 11686 1
+ 11685 8
= 11687 11688
all 11689
spec 23 11553 1614
spec 11690 11570 11691
spec 11684 5 11692
subst 11591 11593 11561 11681 11693
refl 11586
law 11695
subst 11590 11585 11561 11694 11696
+ 11582 1
+ 2177 11682
= 11698 11699
+ 11622 1
+ 1492 8
= 11701 11702
all 11703
spec 23 64 1614
spec 11704 11571 11705
spec 11700 5 11706
subst 11584 11586 11562 11697 11707
= 11566 42
= 11565 1
+ 2790 17
+ 64 11711
+ 51 127
* 11712 11713
+ 2690 127
+ 2177 11715
* 11716 11089
= 11717 1
+ 64 11553
+ 11719 11570
+ 2177 11574
+ 11721 1
+ 2177 11596
= 11722 11723
spec 11704 11553 11705
spec 11724 11570 11725
* 64 11713
* 11711 11713
+ 11727 11728
* 2177 11089
* 11715 11089
+ 11730 11731
= 11732 1
+ 11719 11728
+ 11721 11731
= 11735 11722
= 11731 1
+ 2790 11556
+ 11738 11557
+ 2690 11577
+ 11740 1
+ 2690 11610
= 11741 11742
spec 11674 11556 11675
spec 11743 11557 11744
* 2790 11713
* 17 11713
+ 11746 11747
* 2690 11089
* 127 11089
+ 11749 11750
= 11751 1
+ 11738 11747
+ 11740 11750
= 11754 11741
= 11750 1
+ 2212 1492
* 127 51
+ 11758 2149
= 11759 11628
refl 11757
law 11761
subst 11760 2212 17 2213 11762
* 127 319
+ 11758 341
= 11764 11765
* 142 8
+ 1250 1252
= 11767 11768
all 11769
spec 74 17 1614
spec 11770 51 11771
spec 11766 127 11772
subst 11756 11757 11557 11763 11773
refl 11753
law 11775
subst 11755 11747 11557 11774 11776
+ 1 11750
= 11751 11778
= 11749 1
* 2790 51
* 2790 127
+ 11781 11782
* 2690 51
* 2690 142
+ 11784 11785
= 11786 1
+ 2790 11782
+ 2690 11785
= 11789 11603
= 11785 1
* 1492 127
* 1 11792
* 2149 142
* 5 11794
= 11795 59
spec 2859 127 2860
refl 11793
law 11798
subst 11796 11792 11555 11797 11799
* 2690 1
* 5 2857
= 11801 11802
spec 85 1492 2807
spec 11803 127 11804
subst 11791 11793 11556 11800 11805
refl 11788
law 11807
subst 11790 11782 11556 11806 11808
+ 1 11785
= 11786 11810
spec 53 2790 1614
refl 11783
law 11813
subst 11811 11781 2790 11812 11814
subst 11787 11788 11738 11809 11815
* 2690 319
+ 11784 11801
= 11817 11818
* 11669 8
* 11669 5
* 11669 1
+ 11821 11822
= 11820 11823
all 11824
spec 74 2790 1614
spec 11825 51 11826
spec 11819 127 11827
subst 11780 11783 11738 11816 11828
refl 11748
law 11830
subst 11779 11746 11738 11829 11831
subst 11752 11753 11739 11777 11832
* 11715 1
+ 11801 341
= 11834 11835
* 11670 1
+ 11822 59
= 11837 11838
all 11839
spec 80 2790 1614
spec 11840 17 11841
spec 11836 11713 11842
subst 11737 11748 11739 11833 11843
subst 11737 11739 11570 11745 11844
refl 11734
law 11846
subst 11736 11728 11570 11845 11847
+ 1 11731
= 11732 11849
= 11730 1
* 64 51
* 64 127
+ 11852 11853
* 2177 51
* 2177 142
+ 11855 11856
= 11857 1
+ 64 11853
+ 2177 11856
= 11860 11589
* 2177 1
* 5 70
= 11862 11863
spec 85 5 2807
spec 11864 127 11865
refl 11859
law 11867
subst 11861 11853 11553 11866 11868
+ 1 11856
= 11857 11870
spec 53 64 1614
refl 11854
law 11873
subst 11871 11852 64 11872 11874
subst 11858 11859 11719 11869 11875
* 2177 319
+ 11855 11862
= 11877 11878
* 1492 8
* 1492 5
+ 11881 2829
= 11880 11882
all 11883
spec 74 64 1614
spec 11884 51 11885
spec 11879 127 11886
subst 11851 11854 11719 11876 11887
refl 11729
law 11889
subst 11850 11727 11719 11888 11890
subst 11733 11734 11720 11848 11891
* 11716 1
+ 11862 11834
= 11893 11894
* 11622 1
+ 2829 59
= 11896 11897
all 11898
spec 80 64 1614
spec 11899 11711 11900
spec 11895 11713 11901
subst 11718 11729 11720 11892 11902
subst 11718 11720 11572 11726 11903
* 11712 386
* 11716 648
= 11906 11893
= 648 1
+ 127 51
spec 4824 51 4825
= 1 11119
= 11119 1
s 3479
= 11124 208
refl 11913
law 11915
subst 11914 3479 127 3481 11916
addS 127 0
law 11918
subst 11912 11913 386 11917 11919
refl 11909
law 11921
subst 11911 11909 386 11920 11922
subst 11908 11909 11713 11910 11923
refl 11905
law 11925
subst 11907 386 11713 11924 11926
* 1 648
= 11565 11928
= 11564 1
+ 64 2790
+ 11931 17
+ 2177 2690
+ 11933 1
+ 2177 11603
= 11934 11935
spec 11704 2790 11705
spec 11936 17 11937
= 11564 5237
= 11563 1
* 1 11613
* 5 25
+ 2177 59
= 11942 11943
spec 73 5 10997
spec 11944 1492 11945
= 11563 59
= 1347 1
= 1347 42
refl 532
law 11950
subst 11949 436 1492 2799 11951
subst 11948 11622 11613 11631 11952
refl 535
law 11954
subst 11947 532 11613 11953 11955
subst 11940 11941 11931 11946 11956
refl 536
law 11958
subst 11939 535 11931 11957 11959
subst 11930 11932 11712 11938 11960
refl 537
law 11962
subst 11929 536 11712 11961 11963
subst 11710 11905 11714 11927 11964
subst 11710 11714 11572 11904 11965
refl 538
law 11967
subst 11709 537 11572 11966 11968
subst 11568 11573 11562 11708 11969
subst 11567 538 11562 11970 11968
+ 11556 11613
+ 2790 11972
+ 11553 11973
+ 64 11974
+ 17 11975
+ 17 2149
+ 11577 11977
+ 2690 11978
+ 11574 11979
+ 2177 11980
+ 127 11981
= 11982 1
+ 17 11974
+ 64 11984
+ 127 11980
+ 2177 11986
= 11987 11589
= 11986 1
+ 17 11973
+ 11553 11990
+ 127 11979
+ 11574 11992
= 11993 11596
= 11992 1
+ 17 11972
+ 2790 11996
+ 127 11978
+ 2690 11998
= 11999 11603
= 11998 1
+ 11556 11614
+ 127 11977
+ 11577 12003
= 12004 11610
refl 12002
law 12006
subst 12005 11614 11558 11621 12007
+ 127 11610
+ 11577 128
= 12009 12010
spec 11618 11556 11619
spec 12011 11613 12012
subst 12001 12002 11559 12008 12013
refl 11997
law 12015
subst 12000 11996 11559 12014 12016
+ 127 11603
+ 2690 128
= 12018 12019
spec 11618 2790 11619
spec 12020 11972 12021
subst 11995 11997 11560 12017 12022
refl 11991
law 12024
subst 11994 11990 11560 12023 12025
+ 127 11596
+ 11574 128
= 12027 12028
spec 11618 11553 11619
spec 12029 11973 12030
subst 11989 11991 11561 12026 12031
refl 11985
law 12033
subst 11988 11984 11561 12032 12034
+ 127 11589
+ 2177 128
= 12036 12037
spec 11618 64 11619
spec 12038 11974 12039
subst 11983 11985 11562 12035 12040
= 11551 128
= 11550 1
+ 1 1084
+ 51 12044
* 12045 11613
+ 5 1906
+ 51 12047
* 12048 11977
= 12049 1
+ 11553 11738
+ 64 12051
+ 11613 12052
+ 11574 11740
+ 2177 12054
+ 11977 12055
= 12056 1
+ 11556 1492
+ 2790 12058
+ 11553 12059
+ 64 12060
+ 5 12061
+ 11577 2149
+ 2690 12063
+ 11574 12064
+ 2177 12065
+ 17 12066
= 12067 1
+ 5 12060
+ 64 12069
+ 17 12065
+ 2177 12071
= 12072 11589
= 12071 1
+ 5 12059
+ 11553 12075
+ 17 12064
+ 11574 12077
= 12078 11596
= 12077 1
+ 5 12058
+ 2790 12081
+ 17 12063
+ 2690 12083
= 12084 11603
+ 17 11610
+ 11577 25
= 12086 12087
spec 11194 11556 11195
spec 12088 1492 12089
refl 12082
law 12091
subst 12085 12081 11972 12090 12092
+ 17 11603
+ 2690 25
= 12094 12095
spec 11194 2790 11195
spec 12096 12058 12097
subst 12080 12082 11973 12093 12098
refl 12076
law 12100
subst 12079 12075 11973 12099 12101
+ 17 11596
+ 11574 25
= 12103 12104
spec 11194 11553 11195
spec 12105 12059 12106
subst 12074 12076 11974 12102 12107
refl 12070
law 12109
subst 12073 12069 11974 12108 12110
+ 17 11589
+ 2177 25
= 12112 12113
spec 11194 64 11195
spec 12114 12060 12115
subst 12068 12070 11975 12111 12116
+ 1492 12052
+ 5 12118
+ 2149 12055
+ 17 12120
= 12121 25
= 12120 1
+ 1492 12051
+ 64 12124
+ 2149 12054
+ 2177 12126
= 12127 11589
= 12126 1
+ 1492 11738
+ 11553 12130
+ 2149 11740
+ 11574 12132
= 12133 11596
= 12132 1
+ 1492 11556
+ 2790 12136
+ 2149 11577
+ 2690 12138
= 12139 11603
spec 11629 11556 11630
refl 12137
law 12142
subst 12140 12136 12058 12141 12143
+ 2149 11603
+ 2690 11627
= 12145 12146
+ 2449 8
+ 2449 1
+ 5 12149
= 12148 12150
all 12151
spec 34 1492 1614
spec 12152 2790 12153
spec 12147 11556 12154
subst 12135 12137 12059 12144 12155
refl 12131
law 12157
subst 12134 12130 12059 12156 12158
+ 2149 11596
+ 11574 11627
= 12160 12161
spec 12152 11553 12153
spec 12162 11738 12163
subst 12129 12131 12060 12159 12164
refl 12125
law 12166
subst 12128 12124 12060 12165 12167
+ 2149 11589
+ 2177 11627
= 12169 12170
spec 12152 64 12153
spec 12171 12051 12172
subst 12123 12125 12061 12168 12173
refl 12119
law 12175
subst 12122 12118 12061 12174 12176
+ 11977 1
+ 17 11627
= 12178 12179
spec 10852 1492 10853
spec 12180 12052 12181
subst 12057 12119 12062 12177 12182
subst 12057 12062 11975 12117 12183
* 51 11613
* 12044 11613
+ 12185 12186
* 51 11977
* 12047 11977
+ 12188 12189
= 12190 1
+ 11613 12186
+ 11977 12189
= 12193 12178
= 12189 1
+ 11553 11556
+ 11931 12196
+ 11574 11577
+ 11933 12198
= 12199 1
+ 2790 12196
+ 64 12201
+ 2690 12198
+ 2177 12203
= 12204 11589
+ 2690 11596
+ 11574 11603
= 12206 12207
+ 11669 1
+ 5 12209
= 11672 12210
all 12211
spec 34 2790 1614
spec 12212 11553 12213
spec 12208 11556 12214
refl 12202
law 12216
subst 12205 12201 12051 12215 12217
spec 11936 12196 11937
subst 12200 12202 12052 12218 12219
* 1084 11613
+ 11941 12221
* 5 11977
* 1906 11977
+ 12223 12224
= 12225 1
+ 11931 12221
+ 11933 12224
= 12228 11934
= 12224 1
* 1084 5
* 1084 1492
+ 12231 12232
* 1906 17
* 1906 2149
+ 12234 12235
= 12236 1
+ 11553 12232
+ 11574 12235
= 12239 11596
= 12235 1
* 127 1492
* 1 12242
* 142 2149
* 5 12244
= 12245 59
= 12244 1
* 436 127
* 1346 142
= 12249 1837
refl 12248
law 12251
subst 12250 436 1492 2799 12252
= 1 12249
* 142 341
= 2777 12255
spec 2723 17 2724
spec 12256 127 12257
subst 12254 12248 12242 12258 12252
subst 12247 12248 11792 12253 12259
subst 12247 11792 11555 11797 12260
refl 12243
law 12262
subst 12246 12242 11555 12261 12263
spec 2806 1492 2808
subst 12241 12243 11556 12264 12265
refl 12238
law 12267
subst 12240 12232 11556 12266 12268
+ 1 12235
= 12236 12270
= 12234 1
* 1 163
* 5 161
= 12274 59
refl 12273
law 12276
subst 12275 163 2407 2713 12277
spec 2806 5 2808
subst 12272 12273 11553 12278 12279
refl 12233
law 12281
subst 12271 12231 11553 12280 12282
subst 12237 12238 12196 12269 12283
* 1906 25
+ 12234 2804
= 12285 12286
* 1482 8
* 1482 5
* 1482 1
+ 12289 12290
= 12288 12291
all 12292
spec 74 1084 1614
spec 12293 5 12294
spec 12287 1492 12295
subst 12230 12233 12196 12284 12296
refl 12227
law 12298
subst 12229 12221 12196 12297 12299
+ 1 12224
= 12225 12301
refl 12222
law 12303
subst 12302 11941 11931 11946 12304
subst 12226 12227 12197 12300 12305
* 12047 1
+ 59 2804
= 12307 12308
spec 79 1084 11023
spec 12309 11613 12310
subst 12195 12222 12197 12306 12311
subst 12195 12197 12052 12220 12312
refl 12192
law 12314
subst 12194 12186 12052 12313 12315
+ 1 12189
= 12190 12317
= 12188 1
* 51 1492
+ 248 12320
* 51 2149
+ 6496 12322
= 12323 1
+ 5 12320
+ 17 12322
= 12326 25
spec 56 1492 1614
refl 12325
law 12329
subst 12327 12320 1492 12328 12330
+ 1 12322
= 12323 12332
spec 56 5 1614
refl 12321
law 12335
subst 12333 248 5 12334 12336
subst 12324 12325 11613 12331 12337
* 51 25
+ 6496 55
= 12339 12340
* 51 8
+ 248 55
= 12342 12343
all 12344
spec 74 51 1614
spec 12345 5 12346
spec 12341 1492 12347
subst 12319 12321 11613 12338 12348
refl 12187
law 12350
subst 12318 12185 11613 12349 12351
subst 12191 12192 12053 12316 12352
* 12048 1
+ 55 12307
= 12354 12355
spec 11111 12044 11112
spec 12356 11613 12357
subst 12050 12187 12053 12353 12358
subst 12050 12053 11975 12184 12359
* 12045 532
* 12048 1347
= 12362 12354
refl 12361
law 12364
subst 12363 532 11613 11953 12365
* 1 1347
= 11550 12367
= 753 1
+ 12044 51
+ 12047 51
= 12371 1
+ 51 1084
+ 1 12373
+ 5 319
+ 51 8
= 12375 12376
spec 34 1 1614
spec 33 51 12378
spec 12377 1084 12379
+ 1084 51
+ 1 12381
+ 1906 51
+ 5 12383
= 12384 8
+ 1906 1
+ 1 1906
= 12386 12387
spec 15 1084 1614
spec 12388 51 12389
refl 12382
law 12391
subst 12385 12381 12373 12390 12392
+ 12047 1
+ 5 12386
= 12394 12395
spec 22 1084 10894
spec 12396 51 12397
subst 12372 12382 12374 12393 12398
subst 12372 12374 12045 12380 12399
s 12044
= 1 12371
+ 12044 0
s 12403
+ 12047 0
s 12405
= 12406 208
add0 12044
law 12408
refl 12404
law 12410
subst 12407 12403 12044 12409 12411
addS 12044 0
law 12413
subst 12372 12404 12401 12412 12414
refl 12370
law 12416
subst 12402 12370 12401 12415 12417
= 753 208
= 655 1
* 11713 1
* 11089 5
= 12422 1
+ 55 341
+ 248 1250
= 12425 1
+ 1 341
+ 5 1250
= 12428 8
refl 12427
law 12430
subst 12429 341 1084 2813 12431
+ 1 1250
= 12425 12433
refl 12424
law 12435
subst 12434 55 1 11485 12436
subst 12426 12427 12044 12432 12437
* 11089 1
+ 55 1252
= 12439 12440
spec 11111 127 11112
spec 12441 1 12442
subst 12423 12424 12044 12438 12443
= 655 64
refl 391
law 12446
subst 12445 386 11713 11924 12447
subst 12420 12421 12044 12444 12448
refl 531
law 12450
subst 12419 391 12044 12449 12451
subst 12369 12401 12370 12418 12452
subst 12369 12370 12045 12400 12453
refl 533
law 12455
subst 12368 531 12045 12454 12456
subst 12043 12361 12046 12366 12457
subst 12043 12046 11975 12360 12458
refl 534
law 12460
subst 12042 533 11975 12459 12461
subst 11552 11976 11562 12041 12462
subst 11552 11562 538 11971 12463
gen 12464
gen 12465
gen 12466
gen 12467
mp 543 11549 12468
intro 12469
imp 510 10323
all 12471
imp 12472 89
all 12473
imp 12474 89
imp 219 12475
all 12476
spec 12476 1 1614
spec 107 1 1614
mp 107 12478 12479
intro 12480
imp 390 10323
all 12482
imp 12483 89
all 12484
imp 12485 89
imp 466 12486
imp 12476 12487
all 12488
= 7 0
imp 12490 89
all 12491
imp 12492 89
imp 12493 521
all 12494
imp 12495 89
all 12496
imp 12497 89
imp 112 12498
ind 12476
s 4022
* 12501 1
* 268 0
s 12503
= 12502 12504
imp 12505 89
all 12506
imp 12507 89
imp 12493 12508
all 12509
spec 12496 0 1614
spec 196 1 1614
imp 112 201
imp 266 12513
spec 3074 0 3075
spec 12514 1 12515
mp 12493 12516 1614
mp 112 12517 4241
mp 195 12512 12518
intro 12519
dne 12520
intro 12521
gen 12522
mp 12510 12511 12523
intro 12524
intro 12525
mp 12499 12500 12526
spec 9549 5 9550
mp 117 12528 9552
mp 466 12529 1614
mp 219 1614 12530
* 9043 17
s 12532
= 10333 12533
imp 12534 89
all 12535
imp 12536 89
imp 3055 12537
all 12538
imp 12539 89
all 12540
imp 12541 89
* 471 5
= 12543 10527
imp 12544 89
all 12545
imp 12546 89
imp 12547 89
all 12548
* 601 5
= 12550 10538
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
all 12555
imp 12556 89
imp 1314 12557
imp 10474 12558
imp 9041 12559
imp 3132 12560
imp 4012 1923
imp 332 12562
all 12563
* 772 5
s 10563
= 12565 12566
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
all 12571
imp 12572 89
imp 466 12573
imp 3042 12574
imp 12564 12575
imp 3161 12576
all 12577
imp 451 1954
imp 332 12579
all 12580
* 805 5
* 8306 1
s 12583
= 12582 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 466 12591
imp 462 12592
imp 12581 12593
imp 3199 12594
all 12595
all 12596
spec 487 127 1614
spec 12597 17 12598
spec 12578 17 12599
spec 12561 5 12600
mp 447 12601 1614
mp 458 12602 1614
spec 107 17 1614
mp 2940 12603 12604
mp 827 12605 1614
* 10668 17
s 12607
= 10696 12608
imp 12609 89
all 12610
imp 12611 89
imp 6225 12612
all 12613
imp 12614 89
all 12615
imp 12616 89
= 7 876
imp 12618 89
all 12619
imp 12620 89
* 9300 1
* 9331 17
s 12623
= 12622 12624
imp 12625 89
all 12626
imp 12627 89
imp 12621 12628
all 12629
imp 12630 89
all 12631
imp 12632 89
* 142 12608
+ 12634 17
* 10668 12635
s 12636
= 10696 12637
imp 12638 89
all 12639
imp 12640 89
imp 6225 12641
all 12642
* 17 10527
+ 12644 1
spec 12631 12645 1614
* 805 1
= 12647 5
imp 12648 89
all 12649
imp 12650 89
s 10772
* 10382 12652
* 127 12652
+ 12654 5
* 9043 12655
s 12656
= 1 12637
* 10668 1
s 12659
* 142 12660
+ 12661 1
* 10668 12662
s 12663
* 10670 12660
= 12664 12665
* 9331 1
s 12667
* 5 12668
+ 12669 1
* 9331 12670
s 12671
* 9331 5
s 12673
* 12674 12668
= 12672 12675
all 12676
spec 498 9043 1614
spec 12677 127 12678
spec 12666 5 12679
refl 12657
law 12681
subst 12658 12657 12653 12680 12682
imp 1673 89
* 10670 12608
= 10696 12685
imp 12686 89
all 12687
imp 12688 89
* 9331 282
s 12690
= 12647 12691
imp 12692 89
all 12693
imp 12694 89
* 12691 5
= 12647 12696
imp 12697 89
all 12698
imp 12699 89
imp 12695 12700
= 10620 17
imp 12702 89
all 12703
imp 12704 89
= 10620 69
imp 12706 89
all 12707
imp 12708 89
imp 12705 12709
all 12710
* 208 599
s 12712
spec 352 12713 1614
spec 12711 10382 12714
spec 12701 12652 12715
= 12622 12691
imp 12717 89
all 12718
imp 12719 89
imp 3535 12720
spec 12721 1 1614
spec 224 142 10277
spec 354 142 3056
mp 6225 12724 1614
mp 8465 12723 12725
mp 12684 12726 1614
mp 1355 12722 12727
mp 10700 12716 12728
mp 12689 1614 12729
intro 12730
* 9331 127
s 12732
* 12691 12733
= 12622 12734
imp 12735 89
all 12736
imp 12737 89
subst 954 1 142 1614 4311
* 876 777
s 12740
* 12741 1
= 12742 5
imp 12743 89
all 12744
imp 12745 89
* 12652 10382
= 1 12685
* 10670 1
* 1 10670
= 12749 12750
spec 66 10382 1614
spec 12751 12652 12752
refl 12653
law 12754
subst 12748 12653 12747 12753 12755
* 8276 1
= 12757 12608
imp 12758 89
all 12759
imp 12760 89
= 12742 12733
imp 12762 89
all 12763
imp 12764 89
* 12733 5
= 12742 12766
imp 12767 89
all 12768
imp 12769 89
imp 12765 12770
* 1767 810
s 12772
* 12773 1
= 12774 17
imp 12775 89
all 12776
imp 12777 89
= 12774 69
imp 12779 89
all 12780
imp 12781 89
imp 12778 12782
all 12783
spec 352 8247 1614
spec 12784 12652 12785
spec 12771 10382 12786
* 8247 17
= 12788 12652
spec 12759 17 1614
mp 12789 12790 1614
intro 12791
mp 12761 12787 12792
subst 12746 12747 12653 12756 12793
subst 12738 142 1 12739 12794
mp 12689 1614 12795
intro 12796
mp 12684 12731 12797
intro 12798
dne 12799
subst 12651 12653 12657 12683 12800
intro 12801
gen 12802
mp 12643 12646 12803
intro 12804
mp 12633 1614 12805
intro 12806
gen 12807
mp 12546 1614 12808
intro 12809
dne 12810
mp 12617 1614 12811
intro 12812
gen 12813
mp 12549 12606 12814
intro 12815
dne 12816
mp 12542 1614 12817
intro 12818
gen 12819
mp 12474 12531 12820
intro 12821
dne 12822
intro 12823
intro 12824
gen 12825
mp 12489 12527 12826
mp 12477 12481 12827
intro 12828
intro 12829
gen 12830
gen 12831
mp 530 12470 12832
intro 12833
s 163
* 17 12835
+ 12836 5
* 127 12837
s 12838
= 12839 1
* 17 17
* 5 12841
* 1 12842
+ 2089 2177
+ 12843 12844
+ 51 12845
s 436
* 12847 12835
= 1 12848
= 12848 1
+ 51 2177
+ 51 2089
* 12851 12852
+ 51 1492
+ 51 2407
* 12854 12855
= 12856 1
+ 12843 2177
+ 12852 12858
* 5 11555
+ 12860 1492
+ 12855 12861
= 12862 1
+ 2089 12858
+ 51 12864
+ 2407 12861
+ 51 12866
= 12867 319
+ 12860 1
+ 2407 12869
+ 2407 1
+ 12860 12871
= 12870 12872
+ 1487 8
+ 1487 1
+ 5 12875
= 12874 12876
all 12877
spec 34 2089 1614
spec 12878 12843 12879
spec 12873 2177 12880
refl 12865
law 12882
subst 12868 12864 12845 12881 12883
+ 12855 1
+ 51 12871
= 12885 12886
+ 11107 1
= 12888 12376
all 12889
spec 23 51 1614
spec 12890 2089 12891
spec 12887 12858 12892
subst 12863 12865 12846 12884 12893
* 51 12852
* 2177 12852
+ 12895 12896
* 51 12855
* 1492 12855
+ 12898 12899
= 12900 1
+ 12852 12896
+ 12855 12899
= 12903 12885
= 12899 1
+ 2177 12843
+ 1492 1
+ 1 1492
= 12907 12908
spec 15 2177 1614
spec 12909 12843 12910
* 2177 2089
+ 11855 12912
* 1492 51
* 1492 2407
+ 12914 12915
= 12916 1
+ 2177 12912
+ 1492 12915
= 12919 12907
= 12915 1
* 1 12841
* 5 12922
* 5 11554
* 17 12924
= 12925 1
* 64 12841
spec 11864 12841 11865
* 59 12841
* 69 11554
* 1 11554
= 12930 12931
refl 12929
law 12933
subst 12932 59 64 2092 12934
= 1 12930
spec 2705 1 2706
spec 84 12841 12937
subst 12936 12929 12923 12938 12934
subst 12926 12929 12927 12935 12939
subst 12926 12927 12843 12928 12940
* 17 2089
* 5 12942
* 127 2407
* 17 12944
= 12945 70
= 12944 1
* 2089 17
spec 2836 17 2837
* 70 17
* 163 127
= 12951 1084
refl 12950
law 12953
subst 12952 70 2089 2299 12954
= 1 12951
spec 2704 17 2847
subst 12956 12950 12942 12957 12954
subst 12947 12950 12948 12955 12958
subst 12947 12948 12922 12949 12959
refl 12943
law 12961
subst 12946 12942 12922 12960 12962
spec 4960 2089 4961
subst 12921 12943 12923 12963 12964
subst 12921 12923 12843 12941 12965
refl 12918
law 12967
subst 12920 12912 12843 12966 12968
+ 1 12915
= 12916 12970
spec 53 2177 1614
refl 12913
law 12973
subst 12971 11855 2177 12972 12974
subst 12917 12918 12906 12969 12975
* 1492 319
+ 12914 2829
= 12977 12978
* 2149 8
+ 2692 2857
= 12980 12981
all 12982
spec 74 2177 1614
spec 12983 51 12984
spec 12979 2089 12985
subst 12905 12913 12906 12976 12986
subst 12905 12906 12858 12911 12987
refl 12902
law 12989
subst 12904 12896 12858 12988 12990
+ 1 12899
= 12900 12992
= 12898 1
* 51 51
* 51 2089
+ 12995 12996
* 51 2407
+ 12995 12998
= 12999 1
+ 51 12996
+ 51 12998
= 13002 319
spec 56 2089 1614
refl 13001
law 13005
subst 13003 12996 2089 13004 13006
+ 1 12998
= 12999 13008
spec 56 51 1614
refl 12997
law 13011
subst 13009 12995 51 13010 13012
subst 13000 13001 12852 13007 13013
* 51 319
+ 12995 55
= 13015 13016
spec 12345 51 12346
spec 13017 2089 13018
subst 12994 12997 12852 13014 13019
refl 12897
law 13021
subst 12993 12895 12852 13020 13022
subst 12901 12902 12859 12991 13023
* 12854 1
+ 55 2829
= 13025 13026
spec 11111 2177 11112
spec 13027 12852 13028
subst 12857 12897 12859 13024 13029
subst 12857 12859 12846 12894 13030
* 12851 489
* 12854 12835
= 13033 13025
= 12835 1
+ 2089 51
+ 1 2407
= 12871 13037
spec 15 2089 1614
spec 13038 51 13039
s 2089
+ 2407 51
= 1 13042
= 13042 1
+ 2089 0
s 13045
+ 2407 0
s 13047
= 13048 208
add0 2089
law 13050
refl 13046
law 13052
subst 13049 13045 2089 13051 13053
addS 2089 0
law 13055
subst 13044 13046 13041 13054 13056
refl 13036
law 13058
subst 13043 13036 13041 13057 13059
= 12835 208
refl 489
law 13062
subst 13061 70 2089 2299 13063
subst 13035 13041 13036 13060 13064
subst 13035 13036 12852 13040 13065
refl 13032
law 13067
subst 13034 489 12852 13066 13068
* 1 12835
= 12848 13070
= 12847 1
+ 2177 51
spec 12909 51 12910
s 2177
+ 1492 51
= 1 13076
= 13076 1
+ 2177 0
s 13079
+ 1492 0
s 13081
= 13082 208
add0 2177
law 13084
refl 13080
law 13086
subst 13083 13079 2177 13085 13087
addS 2177 0
law 13089
subst 13078 13080 13075 13088 13090
refl 13073
law 13092
subst 13077 13073 13075 13091 13093
= 12847 208
refl 494
law 13096
subst 13095 69 2177 2180 13097
subst 13072 13075 13073 13094 13098
subst 13072 13073 12851 13074 13099
refl 495
law 13101
subst 13071 494 12851 13100 13102
subst 12850 13032 12853 13069 13103
subst 12850 12853 12846 13031 13104
subst 12849 495 12846 13105 13102
+ 12845 51
+ 2407 1492
+ 12860 13108
+ 13109 51
= 13110 1
+ 51 12844
+ 12843 13112
+ 12860 319
+ 51 12869
= 13114 13115
* 17 11576
+ 13117 8
+ 13117 1
+ 5 13119
= 13118 13120
all 13121
spec 34 12843 1614
spec 13122 51 13123
spec 13116 12844 13124
+ 12844 51
+ 12843 13126
+ 13108 51
+ 12860 13128
= 13129 12869
= 13128 1
+ 2089 12851
+ 2407 319
= 13133 12886
spec 12878 51 12879
spec 13134 2177 13135
+ 2089 13073
+ 2407 13076
= 13138 12871
refl 13137
law 13140
subst 13139 13073 12851 13074 13141
+ 13108 1
+ 2407 12907
= 13143 13144
+ 1487 5
+ 13146 1
= 13147 12874
all 13148
spec 23 2089 1614
spec 13149 2177 13150
spec 13145 51 13151
subst 13131 13137 13132 13142 13152
subst 13131 13132 13112 13136 13153
refl 13127
law 13155
subst 13130 13126 13112 13154 13156
+ 13109 1
+ 12860 13143
= 13158 13159
+ 13117 5
+ 13161 1
= 13162 13118
all 13163
spec 23 12843 1614
spec 13164 12844 13165
spec 13160 51 13166
subst 13111 13127 13113 13157 13167
subst 13111 13113 12846 13125 13168
s 12845
= 1 13110
+ 12845 0
s 13172
+ 13109 0
s 13174
= 13175 208
add0 12845
law 13177
refl 13173
law 13179
subst 13176 13172 12845 13178 13180
addS 12845 0
law 13182
subst 13111 13173 13170 13181 13183
refl 13107
law 13185
subst 13171 13107 13170 13184 13186
= 12839 208
= 12838 1
* 1 2177
+ 13190 5
+ 1 13191
* 17 13192
* 5 1492
+ 13194 17
+ 5 13195
* 127 13196
= 13197 1
* 17 13191
+ 70 13199
* 127 13195
+ 163 13201
= 13202 1
+ 2089 13199
+ 2407 13201
= 13205 12871
= 13201 1
* 17 13190
+ 13208 69
* 127 13194
+ 13210 436
= 13211 1
+ 12843 69
+ 12860 436
= 13214 12869
refl 13213
law 13216
subst 13215 69 2177 2180 13217
+ 1 436
= 13211 13219
= 13210 1
* 17 2177
* 1 13222
* 5 12242
= 13224 59
= 12242 1
* 2177 17
spec 4960 17 4961
* 69 17
= 12248 1084
refl 13229
law 13231
subst 13230 69 2177 2180 13232
= 1 12248
spec 4970 17 4971
subst 13234 13229 13222 13235 13232
subst 13226 13229 13227 13233 13236
subst 13226 13227 12842 13228 13237
refl 13223
law 13239
subst 13225 13222 12842 13238 13240
* 2089 2177
spec 2836 2177 2837
* 70 2177
* 163 1492
= 13245 2790
refl 13244
law 13247
subst 13246 70 2089 2299 13248
= 1 13245
spec 2704 2177 2847
subst 13250 13244 13208 13251 13248
subst 13221 13244 13242 13249 13252
subst 13221 13242 13223 13243 13253
subst 13221 13223 12843 13241 13254
refl 13209
law 13256
subst 13220 13208 12843 13255 13257
subst 13212 13213 12858 13218 13258
+ 13194 1
* 127 13260
+ 13210 341
= 13261 13262
spec 11770 13190 11771
spec 13263 5 13264
subst 13207 13209 12858 13259 13265
refl 13204
law 13267
subst 13206 13199 12858 13266 13268
+ 1 13201
= 13202 13270
refl 13200
law 13272
subst 13271 70 2089 2299 13273
subst 13203 13204 12864 13269 13274
spec 11770 1 11771
spec 10959 13191 13276
subst 13198 13200 12864 13275 13277
subst 13198 12864 12845 12881 13278
= 12838 341
= 12837 1
+ 13191 1
+ 13195 5
= 13283 1
+ 13190 13
+ 13194 8
+ 5 13260
= 13286 13287
* 17 2149
+ 13289 8
+ 13289 1
+ 5 13291
= 13290 13292
all 13293
spec 34 13190 1614
spec 13294 1 13295
spec 13288 5 13296
+ 13190 8
+ 13194 18
= 13299 13260
refl 13298
law 13301
subst 13300 8 13 5671 13302
+ 13195 1
+ 13194 25
= 13304 13305
+ 13289 5
+ 13307 1
= 13308 13290
all 13309
spec 23 13190 1614
spec 13310 5 13311
spec 13306 1 13312
subst 13284 13298 13285 13303 13313
subst 13284 13285 13192 13297 13314
= 12837 13
= 12836 1
* 5 12852
* 17 12855
= 13319 1
+ 5 13190
spec 3606 13190 3607
* 5 2089
+ 10944 13323
* 17 2407
+ 2212 13325
= 13326 1
+ 5 13323
+ 17 13325
= 13329 25
= 13325 1
* 64 17
spec 11864 17 11865
* 59 17
* 69 127
= 13335 1084
refl 13334
law 13337
subst 13336 59 64 2092 13338
= 1 13335
spec 84 17 12937
subst 13340 13334 13323 13341 13338
subst 13331 13334 13332 13339 13342
subst 13331 13332 13190 13333 13343
refl 13328
law 13345
subst 13330 13323 13190 13344 13346
+ 1 13325
= 13326 13348
refl 13324
law 13350
subst 13349 10944 5 10969 13351
subst 13327 13328 13321 13347 13352
spec 10976 2089 10977
subst 13320 13324 13321 13353 13354
subst 13320 13321 13191 13322 13355
= 12836 70
refl 490
law 13358
subst 13357 489 12852 13066 13359
subst 13317 13318 13191 13356 13360
refl 491
law 13362
subst 13316 490 13191 13361 13363
subst 13281 13282 13192 13315 13364
refl 492
law 13366
subst 13280 491 13192 13365 13367
subst 13189 13193 12845 13279 13368
refl 493
law 13370
subst 13188 492 12845 13369 13371
subst 12840 13170 13107 13187 13372
subst 12840 13107 12846 13169 13373
subst 12840 12846 495 13106 13374
gen 13375
gen 13376
gen 13377
mp 499 12834 13378
intro 13379
* 7616 5
* 8247 1
s 13382
= 13381 13383
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
all 13388
imp 13389 89
= 58 282
imp 13391 89
all 13392
spec 9040 208 1614
spec 323 1 1614
mp 323 13394 13395
= 128 142
imp 13397 89
all 13398
imp 13399 89
spec 3063 127 3076
+ 208 5
= 13402 17
spec 508 5 1614
+ 6 17
= 13405 1
+ 51 13
+ 183 5
= 1 13408
= 13408 1
+ 51 17
+ 13411 5
= 13412 1
+ 51 18
= 13414 319
refl 12376
law 13416
subst 13415 8 13 5671 13417
+ 13411 1
+ 51 25
= 13419 13420
spec 12890 5 12891
spec 13421 1 13422
subst 13413 12376 13407 13418 13423
= 13408 13
= 183 1
+ 5 51
spec 3606 51 3607
+ 17 51
= 1 13429
= 13429 1
s 4740
+ 17 0
s 13433
= 13434 208
refl 13432
law 13436
subst 13435 4740 5 4742 13437
addS 5 0
law 13439
subst 13431 13432 6 13438 13440
refl 13427
law 13442
subst 13430 13427 6 13441 13443
subst 13426 13427 11107 13428 13444
refl 7
law 13446
subst 13425 6 11107 13445 13447
subst 13410 12888 13407 13424 13448
subst 13409 7 13407 13449 13447
+ 319 5
spec 12890 1 12891
spec 12889 5 13452
= 13405 42
= 6 1
+ 1 51
spec 15 1 1614
spec 14 51 13457
= 1 13427
= 13427 1
+ 1 0
s 13461
= 13432 208
add0 1
law 13464
refl 13462
law 13466
subst 13463 13461 1 13465 13467
addS 1 0
law 13469
subst 13460 13462 208 13468 13470
refl 13456
law 13472
subst 13459 13456 208 13471 13473
subst 13455 13456 319 13458 13474
refl 13402
law 13476
subst 13454 208 319 13475 13477
subst 13406 13451 13407 13453 13478
subst 13406 13407 7 13450 13479
subst 13406 7 17 1614 13480
mp 13403 13404 13481
intro 13482
mp 510 13401 13483
mp 13400 13484 1614
mp 1314 13396 13485
* 9182 5
s 12757
= 13487 13488
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
all 13493
imp 13494 89
* 7616 1
* 7615 7615
* 7615 13497
s 13498
= 13496 13499
imp 13500 89
all 13501
= 319 7615
imp 13503 89
all 13504
imp 13505 89
spec 434 467 1614
= 319 655
imp 13508 89
all 13509
imp 13510 89
imp 332 13511
imp 3950 13512
spec 339 183 1614
spec 13513 282 13514
mp 3946 13515 10505
mp 3161 13516 1614
mp 13506 13507 13517
* 650 777
s 13519
* 13520 5
s 12742
= 13521 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
all 13527
imp 13528 89
* 648 17
* 648 9181
* 13530 13531
+ 13532 5
* 9182 13533
= 13534 13488
imp 13535 89
all 13536
imp 13537 89
* 386 7615
* 4049 13539
+ 13540 1
spec 13527 13541 1614
* 7616 13541
* 8247 13540
s 13544
= 13543 13545
spec 13536 13540 1614
= 13534 1
* 7616 13540
+ 13549 13496
* 9182 13532
+ 13551 13487
= 13552 1
+ 13549 13499
* 9181 9181
* 9181 13555
s 13556
+ 13551 13557
= 13558 1
* 600 13540
s 13560
+ 13549 13561
* 8185 13532
s 13563
+ 13551 13564
= 13565 1
+ 7616 600
* 13567 13540
s 13568
+ 9182 8185
* 13570 13532
s 13571
* 1 13532
s 13573
= 13572 13574
= 1 8276
= 8276 1
+ 386 183
* 13578 599
s 13579
+ 648 386
* 13581 606
s 13582
= 13583 1
+ 7615 600
s 13585
= 1 13570
+ 9182 1
+ 9181 1
s 13589
= 13588 13590
spec 11 7615 1614
spec 13591 600 13592
refl 13567
law 13594
subst 13587 13567 13586 13593 13595
= 13583 208
* 13581 1
+ 658 391
= 13598 13599
+ 650 5
* 13601 1
+ 9770 59
= 13602 13603
all 13604
spec 80 386 1614
spec 13605 183 13606
spec 13600 599 13607
refl 13580
law 13609
subst 13597 13579 13585 13608 13610
subst 13584 13586 13567 13596 13611
s 4835
= 8276 13613
+ 386 17
s 13615
= 1 13581
addS 386 17
law 13618
refl 13578
law 13620
subst 13617 13578 13616 13619 13621
= 650 208
+ 648 127
= 1 13624
refl 13615
law 13626
subst 13625 13615 142 1614 13627
refl 648
law 13629
subst 13623 142 13615 13628 13630
subst 11118 13616 13578 13622 13631
refl 8247
law 13633
subst 13614 648 13578 13632 13634
subst 13577 13580 13567 13612 13635
subst 13576 8247 13567 13636 13634
refl 13569
law 13638
subst 13575 13567 8247 13637 13639
+ 13549 13560
s 13641
+ 13551 13563
s 13643
= 13644 208
= 1 13571
* 13570 1
* 9182 1
* 8185 1
+ 13648 13649
= 13647 13650
+ 13520 5
* 13652 1
* 13520 1
+ 13654 59
= 13653 13655
all 13656
spec 80 7616 1614
spec 13657 600 13658
spec 13651 13540 13659
refl 13568
law 13661
subst 13646 13568 13641 13660 13662
refl 13642
law 13664
subst 13645 13641 13568 13663 13665
addS 13549 13560
law 13667
subst 13566 13642 13569 13666 13668
subst 13566 13569 13545 13640 13669
+ 13551 208
= 13558 13671
= 1 13563
= 13563 1
* 183 4049
* 599 13539
* 13675 13676
* 606 13531
* 1 13678
= 13679 13556
* 386 13530
= 1 13681
= 13681 1
* 386 4034
* 386 17
* 648 13685
= 13686 658
refl 13684
law 13688
subst 13687 4034 599 1614 13689
+ 13194 2407
+ 2177 13691
+ 5 13692
= 1 13686
= 13686 1
+ 5 2177
* 11713 13696
* 11089 11557
= 13698 1
+ 13696 13691
+ 11557 1
+ 17 12907
= 13701 13702
spec 10852 2177 10853
spec 13703 13691 13704
* 51 13696
* 127 13696
+ 13706 13707
* 51 11557
* 142 11557
+ 13709 13710
= 13711 1
+ 13696 13707
+ 11557 13710
= 13714 13701
= 13710 1
+ 2407 13194
+ 1 1487
= 12875 13718
spec 15 2407 1614
spec 13719 13194 13720
* 127 2177
+ 163 13722
* 142 1492
+ 161 13724
= 13725 1
+ 2407 13722
+ 1487 13724
= 13728 12875
= 13724 1
* 5 436
* 17 1346
= 13732 70
refl 13731
law 13734
subst 13733 436 1492 2799 13735
* 2407 17
spec 2701 17 2707
* 163 17
* 161 127
= 13740 1084
refl 13739
law 13742
subst 13741 163 2407 2713 13743
= 1 13740
spec 2719 17 2725
subst 13745 13739 13722 13746 13743
subst 13730 13739 13737 13744 13747
subst 13730 13737 13731 13738 13748
subst 13730 13731 13194 13736 13749
refl 13727
law 13751
subst 13729 13722 13194 13750 13752
+ 1 13724
= 13725 13754
refl 13723
law 13756
subst 13755 163 2407 2713 13757
subst 13726 13727 13717 13753 13758
* 142 25
+ 161 1252
= 13760 13761
* 282 8
+ 1217 1219
= 13763 13764
all 13765
spec 74 127 1614
spec 13766 5 13767
spec 13762 2177 13768
subst 13716 13723 13717 13759 13769
subst 13716 13717 13691 13721 13770
refl 13713
law 13772
subst 13715 13707 13691 13771 13773
+ 1 13710
= 13711 13775
= 13709 1
* 51 2177
+ 248 13778
+ 6496 12320
= 13780 1
+ 5 13778
+ 17 12320
= 13783 25
spec 56 2177 1614
refl 13782
law 13786
subst 13784 13778 2177 13785 13787
+ 1 12320
= 13780 13789
refl 13779
law 13791
subst 13790 248 5 12334 13792
subst 13781 13782 13696 13788 13793
spec 12341 2177 12347
subst 13777 13779 13696 13794 13795
refl 13708
law 13797
subst 13776 13706 13696 13796 13798
subst 13712 13713 13700 13774 13799
spec 12441 13696 12442
subst 13699 13708 13700 13800 13801
subst 13699 13700 13693 13705 13802
* 11713 4034
* 11089 13685
= 13805 12439
= 13685 1
* 13411 5
* 11713 17
= 13809 1
+ 248 69
+ 6496 436
= 13812 1
+ 5 69
+ 17 436
= 13815 25
refl 13814
law 13817
subst 13816 69 2177 2180 13818
= 13812 13219
refl 13811
law 13821
subst 13820 248 5 12334 13822
subst 13813 13814 13696 13819 13823
= 12421 12424
spec 11111 17 11112
spec 13825 5 13826
subst 13810 13811 13696 13824 13827
= 13685 2089
= 386 1
spec 5238 51 5239
= 1 11909
= 11909 1
= 11913 208
add0 17
law 13835
refl 13434
law 13837
subst 13834 13433 17 13836 13838
addS 17 0
law 13840
subst 13833 13434 183 13839 13841
refl 13429
law 13843
subst 13832 13429 183 13842 13844
subst 13830 13429 13411 13831 13845
refl 4034
law 13847
subst 13829 183 13411 13846 13848
subst 13807 13808 13696 13828 13849
refl 13804
law 13851
subst 13806 4034 13696 13850 13852
* 1 13685
= 13686 13854
subst 13855 386 11713 11924 13689
subst 13695 13804 13697 13853 13856
subst 13695 13697 13693 13803 13857
subst 13694 13684 13693 13858 13689
+ 5 2407
* 13411 13860
+ 17 1487
* 11713 13862
= 13863 1
+ 2177 13194
+ 13860 13865
+ 1492 13289
+ 13862 13867
= 13868 1
+ 2407 13865
+ 5 13870
+ 1487 13867
+ 17 13872
= 13873 25
= 13872 1
+ 2177 13717
+ 1487 13289
+ 1492 13877
= 13878 12907
refl 13876
law 13880
subst 13879 13717 13691 13721 13881
+ 1487 12907
+ 1492 12875
= 13883 13884
+ 884 8
+ 884 1
+ 5 13887
= 13886 13888
all 13889
spec 34 2407 1614
spec 13890 2177 13891
spec 13885 13194 13892
subst 13875 13876 13692 13882 13893
refl 13871
law 13895
subst 13874 13870 13692 13894 13896
+ 13862 1
+ 17 12875
= 13898 13899
spec 10852 2407 10853
spec 13900 13865 13901
subst 13869 13871 13693 13897 13902
* 51 13860
* 17 13860
+ 13904 13905
* 51 13862
* 127 13862
+ 13907 13908
= 13909 1
+ 13860 13905
+ 13862 13908
= 13912 13898
= 13908 1
+ 69 13325
* 127 1487
+ 436 13916
= 13917 1
+ 2177 13325
+ 1492 13916
= 13920 12907
= 13916 1
* 2177 127
spec 4960 127 4961
* 436 142
= 13925 1837
refl 13335
law 13927
subst 13926 69 2177 2180 13928
= 1 13925
spec 4970 127 4971
subst 13930 13335 13325 13931 13928
subst 13922 13335 13923 13929 13932
subst 13922 13923 13194 13924 13933
refl 13919
law 13935
subst 13921 13325 13194 13934 13936
+ 1 13916
= 13917 13938
refl 13915
law 13940
subst 13939 69 2177 2180 13941
subst 13918 13919 13865 13937 13942
* 127 25
+ 436 341
= 13944 13945
spec 11770 5 11771
spec 13946 2407 13947
subst 13914 13915 13865 13943 13948
refl 13911
law 13950
subst 13913 13905 13865 13949 13951
+ 1 13908
= 13909 13953
= 13907 1
+ 248 12998
* 51 1487
+ 6496 13957
= 13958 1
+ 5 12998
+ 17 13957
= 13961 25
spec 56 2407 1614
refl 13960
law 13964
subst 13962 12998 2407 13963 13965
+ 1 13957
= 13958 13967
refl 13956
law 13969
subst 13968 248 5 12334 13970
subst 13959 13960 13860 13966 13971
spec 12341 2407 12347
subst 13955 13956 13860 13972 13973
refl 13906
law 13975
subst 13954 13904 13860 13974 13976
subst 13910 13911 13866 13952 13977
spec 13825 13860 13826
subst 13864 13906 13866 13978 13979
subst 13864 13866 13693 13903 13980
* 13411 4049
* 11713 13530
= 13983 12421
= 13530 1
* 11713 5
* 11089 17
= 13987 1
+ 248 163
+ 6496 161
= 13990 1
+ 5 163
+ 17 161
= 13993 25
refl 13992
law 13995
subst 13994 163 2407 2713 13996
+ 1 161
= 13990 13998
refl 13989
law 14000
subst 13999 248 5 12334 14001
subst 13991 13992 13860 13997 14002
spec 12441 5 12442
subst 13988 13989 13860 14003 14004
= 13530 2089
refl 4049
law 14007
subst 14006 386 11713 11924 14008
subst 13985 13986 13860 14005 14009
refl 13982
law 14011
subst 13984 4049 13860 14010 14012
* 1 13530
= 13681 14014
refl 13675
law 14016
subst 14015 183 13411 13846 14017
subst 13683 13982 13861 14013 14018
subst 13683 13861 13693 13981 14019
subst 13683 13693 13684 13859 14020
subst 13683 13684 7615 13690 14021
subst 13682 13675 7615 14022 14017
* 9181 1
= 14024 13556
= 1 13678
= 13678 1
* 599 386
* 14028 7615
* 606 648
* 14030 9181
* 1 9181
= 14031 14032
spec 4836 386 4837
refl 14029
law 14035
subst 14033 14028 7615 14034 14036
= 1 14031
* 14030 1
* 606 658
= 14039 14040
spec 4863 386 4864
spec 14041 7615 14042
subst 14038 14029 13676 14043 14036
subst 14027 14029 13497 14037 14044
refl 13676
law 14046
subst 14026 13676 13497 14045 14047
refl 13498
law 14049
subst 14025 13497 13676 14048 14050
subst 13680 7615 13675 14023 14051
* 13530 1
* 8185 14053
* 13681 1691
= 14054 14055
* 8231 59
* 655 3343
= 14057 14058
all 14059
* 6359 59
* 1057 70
= 14061 14062
all 14063
all 14064
spec 442 183 1614
spec 14065 599 14066
spec 14060 4049 14067
spec 14056 13539 14068
subst 13674 13677 13498 14052 14069
refl 13560
law 14071
subst 13673 13560 13498 14070 14072
refl 13554
law 14074
subst 13672 13498 13560 14073 14075
subst 13559 13562 13545 13670 14076
+ 13551 1
= 13552 14078
refl 13550
law 14080
subst 14079 13496 13499 1614 14081
subst 13553 13554 13545 14077 14082
+ 13532 1
* 9182 14084
+ 13551 13648
= 14085 14086
* 13520 8
+ 13521 13654
= 14088 14089
all 14090
spec 74 7616 1614
spec 14091 13540 14092
spec 14087 1 14093
subst 13548 13550 13545 14083 14094
mp 13546 13547 14095
intro 14096
mp 13538 13542 14097
intro 14098
mp 13529 1614 14099
intro 14100
gen 14101
mp 13502 13518 14102
intro 14103
dne 14104
mp 13495 1614 14105
intro 14106
gen 14107
mp 13393 13486 14108
intro 14109
dne 14110
mp 13390 1614 14111
intro 14112
gen 14113
mp 465 1614 14114
intro 14115
dne 14116
intro 14117
intro 14118
intro 14119
intro 14120
gen 14121
gen 14122
gen 14123
gen 14124
mp 488 13380 14125
intro 14126
* 1346 69
= 14128 1
* 127 83
* 127 69
* 142 14131
= 14132 1
* 127 11863
* 161 163
= 1 14135
spec 2719 70 2725
refl 438
law 14138
subst 14136 438 14134 14137 14139
= 14132 1252
= 14131 1
* 17 163
= 1 14143
= 14143 1
= 14143 70
refl 11863
law 14147
subst 14146 70 2089 2299 14148
subst 14145 13323 13190 13344 14149
subst 14144 11863 13190 14150 14148
* 17 64
= 13722 1
* 1 69
= 13731 59
refl 14154
law 14156
subst 14155 69 2177 2180 14157
* 2089 5
spec 2836 5 2837
* 70 5
= 13739 2089
refl 14161
law 14163
subst 14162 70 2089 2299 14164
= 1 13739
spec 2704 5 2847
subst 14166 14161 14152 14167 14164
subst 14153 14161 14159 14165 14168
subst 14153 14159 14154 14160 14169
subst 14153 14154 13190 14158 14170
= 14131 341
refl 83
law 14173
subst 14172 59 64 2092 14174
subst 14142 14152 13190 14171 14175
subst 14142 13190 11863 14151 14176
refl 14130
law 14178
subst 14141 83 11863 14177 14179
subst 14133 14134 438 14140 14180
spec 12256 59 12257
subst 14129 14130 438 14181 14182
gen 14183
gen 14184
gen 14185
gen 14186
mp 443 14127 14187
intro 14188
* 17 12841
s 14190
= 4037 14191
imp 14192 89
all 14193
imp 14194 89
s 59
* 6 14196
= 14197 429
spec 14193 14196 1614
s 64
* 208 14200
* 1 1
* 1 14202
s 14203
= 14201 14204
* 6 5
s 14206
* 7864 14207
= 14208 1
+ 14202 14203
+ 14202 14210
+ 14202 14211
+ 1 14212
+ 1 14213
+ 1 14214
+ 51 14215
+ 51 14216
* 208 208
* 208 14218
s 14219
* 6 6
* 6 14221
s 14222
= 1 14223
= 14223 1
+ 14216 51
+ 427 428
+ 427 14227
+ 427 14228
+ 5 14229
+ 5 14230
+ 5 14231
+ 51 14232
+ 14233 51
= 14234 1
+ 14215 51
+ 51 14236
+ 14232 51
+ 51 14238
= 14239 319
= 14238 1
+ 51 14214
+ 1 14242
spec 12377 14214 12379
+ 14214 51
+ 1 14245
+ 14231 51
+ 5 14247
= 14248 8
= 14247 1
+ 51 14213
+ 1 14251
spec 12377 14213 12379
+ 14213 51
+ 1 14254
+ 14230 51
+ 5 14256
= 14257 8
= 14256 1
+ 51 14212
+ 1 14260
spec 12377 14212 12379
+ 14212 51
+ 1 14263
+ 14229 51
+ 5 14265
= 14266 8
= 14265 1
+ 51 14211
+ 14202 14269
+ 427 319
+ 427 1
+ 51 14272
= 14271 14273
+ 12841 8
+ 12841 1
+ 5 14276
= 14275 14277
all 14278
spec 34 14202 1614
spec 14279 51 14280
spec 14274 14211 14281
+ 14211 51
+ 14202 14283
+ 14228 51
+ 427 14285
= 14286 14272
= 14285 1
+ 51 14210
+ 14202 14289
spec 14274 14210 14281
+ 14210 51
+ 14202 14292
+ 14227 51
+ 427 14294
= 14295 14272
= 14294 1
+ 51 14203
+ 14202 14298
spec 14274 14203 14281
+ 14203 51
+ 14202 14301
+ 428 51
+ 427 14303
= 14304 14272
+ 428 1
+ 1 428
= 14306 14307
spec 15 14203 1614
spec 14308 51 14309
refl 14302
law 14311
subst 14305 14301 14298 14310 14312
+ 14227 1
+ 427 14306
= 14314 14315
+ 12841 5
+ 14317 1
= 14318 14275
all 14319
spec 23 14202 1614
spec 14320 14203 14321
spec 14316 51 14322
subst 14297 14302 14299 14313 14323
subst 14297 14299 14289 14300 14324
refl 14293
law 14326
subst 14296 14292 14289 14325 14327
+ 14228 1
+ 427 14314
= 14329 14330
spec 14320 14210 14321
spec 14331 51 14332
subst 14288 14293 14290 14328 14333
subst 14288 14290 14269 14291 14334
refl 14284
law 14336
subst 14287 14283 14269 14335 14337
+ 14229 1
+ 427 14329
= 14339 14340
spec 14320 14211 14321
spec 14341 51 14342
subst 14268 14284 14270 14338 14343
subst 14268 14270 14260 14282 14344
refl 14264
law 14346
subst 14267 14263 14260 14345 14347
+ 14230 1
+ 5 14339
= 14349 14350
spec 22 14212 10894
spec 14351 51 14352
subst 14259 14264 14261 14348 14353
subst 14259 14261 14251 14262 14354
refl 14255
law 14356
subst 14258 14254 14251 14355 14357
+ 14231 1
+ 5 14349
= 14359 14360
spec 22 14213 10894
spec 14361 51 14362
subst 14250 14255 14252 14358 14363
subst 14250 14252 14242 14253 14364
refl 14246
law 14366
subst 14249 14245 14242 14365 14367
+ 14232 1
+ 5 14359
= 14369 14370
spec 22 14214 10894
spec 14371 51 14372
subst 14241 14246 14243 14368 14373
subst 14241 14243 14216 14244 14374
refl 14237
law 14376
subst 14240 14236 14216 14375 14377
+ 14233 1
+ 51 14369
= 14379 14380
spec 12890 14215 12891
spec 14381 51 14382
subst 14235 14237 14217 14378 14383
s 14216
= 1 14234
+ 14216 0
s 14387
+ 14233 0
s 14389
= 14390 208
add0 14216
law 14392
refl 14388
law 14394
subst 14391 14387 14216 14393 14395
addS 14216 0
law 14397
subst 14235 14388 14385 14396 14398
refl 14226
law 14400
subst 14386 14226 14385 14399 14401
= 14223 208
= 14222 1
+ 1 14202
+ 1 14405
+ 51 14406
* 319 14407
+ 5 427
+ 5 14409
+ 51 14410
* 11107 14411
= 14412 1
+ 1 14211
+ 14407 14414
+ 5 14228
+ 14411 14416
= 14417 1
+ 14406 14414
+ 51 14419
+ 14410 14416
+ 51 14421
= 14422 319
= 14421 1
+ 14405 14414
+ 1 14425
+ 14409 14416
+ 5 14427
= 14428 8
= 14427 1
+ 14202 14414
+ 1 14431
+ 427 14416
+ 5 14433
= 14434 8
+ 427 8
+ 5 14272
= 14436 14437
spec 14279 1 14280
spec 14438 14211 14439
refl 14432
law 14441
subst 14435 14431 14213 14440 14442
+ 14409 1
= 14444 14437
spec 22 14202 10894
spec 14445 14414 14446
subst 14430 14432 14214 14443 14447
refl 14426
law 14449
subst 14429 14425 14214 14448 14450
+ 14410 1
+ 5 14444
= 14452 14453
spec 22 14405 10894
spec 14454 14414 14455
subst 14424 14426 14215 14451 14456
refl 14420
law 14458
subst 14423 14419 14215 14457 14459
+ 14411 1
+ 51 14452
= 14461 14462
spec 12890 14406 12891
spec 14463 14414 14464
subst 14418 14420 14216 14460 14465
* 51 14407
* 1 14407
+ 14467 14468
* 51 14411
* 5 14411
+ 14470 14471
= 14472 1
+ 14407 14468
+ 14411 14471
= 14475 14461
= 14471 1
* 1 14406
+ 52 14478
* 5 14410
+ 10944 14480
= 14481 1
+ 1 14478
+ 5 14480
= 14484 8
= 14480 1
* 1 14405
+ 14202 14487
* 5 14409
+ 427 14489
= 14490 14272
* 5 8
+ 427 59
= 14492 14493
spec 73 1 10997
spec 14494 14202 14495
refl 14488
law 14497
subst 14491 14487 14210 14496 14498
spec 14494 14405 14495
subst 14486 14488 14211 14499 14500
refl 14483
law 14502
subst 14485 14478 14211 14501 14503
+ 1 14480
= 14481 14505
refl 14479
law 14507
subst 14506 52 1 11005 14508
subst 14482 14483 14414 14504 14509
spec 11012 14406 11013
subst 14477 14479 14414 14510 14511
refl 14474
law 14513
subst 14476 14468 14414 14512 14514
+ 1 14471
= 14472 14516
= 14470 1
* 51 14406
+ 12995 14519
* 51 14410
+ 12995 14521
= 14522 1
+ 51 14519
+ 51 14521
= 14525 319
= 14521 1
* 51 14405
+ 55 14528
* 51 14409
+ 248 14530
= 14531 1
+ 1 14528
+ 5 14530
= 14534 8
= 14530 1
* 51 14202
+ 55 14537
* 51 427
+ 248 14539
= 14540 1
+ 1 14537
+ 5 14539
= 14543 8
spec 56 14202 1614
refl 14542
law 14546
subst 14544 14537 14202 14545 14547
+ 1 14539
= 14540 14549
refl 14538
law 14551
subst 14550 55 1 11485 14552
subst 14541 14542 14405 14548 14553
spec 12345 1 12346
spec 12344 14202 14555
subst 14536 14538 14405 14554 14556
refl 14533
law 14558
subst 14535 14528 14405 14557 14559
+ 1 14530
= 14531 14561
refl 14529
law 14563
subst 14562 55 1 11485 14564
subst 14532 14533 14406 14560 14565
spec 12344 14405 14555
subst 14527 14529 14406 14566 14567
refl 14524
law 14569
subst 14526 14519 14406 14568 14570
+ 1 14521
= 14522 14572
refl 14520
law 14574
subst 14573 12995 51 13010 14575
subst 14523 14524 14407 14571 14576
spec 13017 14406 13018
subst 14518 14520 14407 14577 14578
refl 14469
law 14580
subst 14517 14467 14407 14579 14581
subst 14473 14474 14415 14515 14582
spec 11111 1 11112
spec 11110 14407 14584
subst 14413 14469 14415 14583 14585
subst 14413 14415 14216 14466 14586
* 319 14218
* 11107 14221
= 14589 11108
= 14221 1
* 319 319
* 11107 11107
= 14593 1
+ 319 14405
spec 12889 14405 13452
* 1 319
+ 13015 14597
* 51 11107
* 5 11107
+ 14599 14600
= 14601 1
+ 319 14597
+ 11107 14600
= 14604 12888
= 14600 1
+ 52 14202
+ 10944 427
+ 1 427
= 14608 14609
refl 14607
law 14611
subst 14610 52 1 11005 14612
spec 11012 1 11013
subst 14606 14607 14405 14613 14614
refl 14603
law 14616
subst 14605 14597 14405 14615 14617
+ 1 14600
= 14601 14619
= 14599 1
+ 12995 248
= 14622 1
+ 51 55
+ 51 248
= 14625 319
refl 14624
law 14627
subst 14626 55 1 11485 14628
+ 1 248
= 14622 14630
refl 13016
law 14632
subst 14631 12995 51 13010 14633
subst 14623 14624 319 14629 14634
spec 13017 1 13018
subst 14621 13016 319 14635 14636
refl 14598
law 14638
subst 14620 13015 319 14637 14639
subst 14602 14603 14595 14618 14640
spec 11110 319 14584
subst 14594 14598 14595 14641 14642
subst 14594 14595 14407 14596 14643
* 319 208
* 11107 6
= 14646 11108
refl 14645
law 14648
subst 14647 208 319 13475 14649
* 1 6
= 14221 14651
refl 14218
law 14653
subst 14652 208 319 13475 14654
subst 14591 14645 14592 14650 14655
subst 14591 14592 14407 14644 14656
refl 14588
law 14658
subst 14590 14218 14407 14657 14659
* 1 14221
= 14222 14661
refl 14219
law 14663
subst 14662 208 319 13475 14664
subst 14404 14588 14408 14660 14665
subst 14404 14408 14216 14587 14666
refl 14220
law 14668
subst 14403 14219 14216 14667 14669
subst 14225 14385 14226 14402 14670
subst 14225 14226 14217 14384 14671
subst 14224 14220 14217 14672 14669
+ 51 319
+ 51 14405
* 14674 14675
+ 51 11107
+ 51 14409
* 14677 14678
= 14679 1
+ 1 14414
+ 51 14681
+ 14675 14682
+ 5 14416
+ 51 14684
+ 14678 14685
= 14686 1
+ 14405 14682
+ 51 14688
+ 14409 14685
+ 51 14690
= 14691 319
= 14690 1
+ 14202 14682
+ 1 14694
+ 427 14685
+ 5 14696
= 14697 8
= 14696 1
+ 14202 14681
+ 51 14700
+ 427 14684
+ 51 14702
= 14703 319
= 14702 1
spec 14438 14414 14439
subst 14705 14432 14214 14443 14706
refl 14701
law 14708
subst 14704 14700 14214 14707 14709
spec 14274 14681 14281
subst 14699 14701 14242 14710 14711
refl 14695
law 14713
subst 14698 14694 14242 14712 14714
spec 14445 14682 14446
subst 14693 14695 14243 14715 14716
subst 14693 14243 14216 14244 14717
refl 14689
law 14719
subst 14692 14688 14216 14718 14720
+ 14678 1
+ 51 14444
= 14722 14723
spec 12890 14405 12891
spec 14724 14682 14725
subst 14687 14689 14217 14721 14726
* 51 14675
* 319 14675
+ 14728 14729
* 51 14678
* 11107 14678
+ 14731 14732
= 14733 1
+ 14675 14729
+ 14678 14732
= 14736 14722
= 14732 1
+ 1 14210
+ 14675 14739
+ 5 14227
+ 14678 14741
= 14742 1
+ 14405 14739
+ 51 14744
+ 14409 14741
+ 51 14746
= 14747 319
= 14746 1
+ 14202 14739
+ 1 14750
+ 427 14741
+ 5 14752
= 14753 8
spec 14438 14210 14439
refl 14751
law 14756
subst 14754 14750 14414 14755 14757
spec 14445 14739 14446
subst 14749 14751 14681 14758 14759
refl 14745
law 14761
subst 14748 14744 14681 14760 14762
spec 14724 14739 14725
subst 14743 14745 14682 14763 14764
* 1 14675
+ 14728 14766
* 5 14678
+ 14731 14768
= 14769 1
+ 14675 14766
+ 14678 14768
= 14772 14722
= 14768 1
+ 52 14487
+ 10944 14489
= 14776 1
+ 1 14487
+ 5 14489
= 14779 8
refl 14778
law 14781
subst 14780 14487 14210 14496 14782
+ 1 14489
= 14776 14784
refl 14775
law 14786
subst 14785 52 1 11005 14787
subst 14777 14778 14739 14783 14788
spec 11012 14405 11013
subst 14774 14775 14739 14789 14790
refl 14771
law 14792
subst 14773 14766 14739 14791 14793
+ 1 14768
= 14769 14795
= 14731 1
+ 12995 14528
+ 12995 14530
= 14799 1
+ 51 14528
+ 51 14530
= 14802 319
refl 14801
law 14804
subst 14803 14528 14405 14557 14805
= 14799 14561
refl 14798
law 14808
subst 14807 12995 51 13010 14809
subst 14800 14801 14675 14806 14810
spec 13017 14405 13018
subst 14797 14798 14675 14811 14812
refl 14767
law 14814
subst 14796 14728 14675 14813 14815
subst 14770 14771 14740 14794 14816
spec 11110 14675 14584
subst 14738 14767 14740 14817 14818
subst 14738 14740 14682 14765 14819
refl 14735
law 14821
subst 14737 14729 14682 14820 14822
+ 1 14732
= 14733 14824
refl 14730
law 14826
subst 14825 14728 14675 14813 14827
subst 14734 14735 14683 14823 14828
* 14677 1
+ 55 11108
= 14830 14831
spec 11111 319 11112
spec 14832 14675 14833
subst 14680 14730 14683 14829 14834
subst 14680 14683 14217 14727 14835
* 208 1
s 14837
* 14674 14838
* 14677 14207
= 14840 14830
= 14207 1
+ 14405 51
+ 14409 51
= 14844 1
+ 51 14202
+ 1 14846
spec 12377 14202 12379
+ 14202 51
+ 1 14849
+ 427 51
+ 5 14851
= 14852 8
= 14272 14609
spec 15 14202 1614
spec 14854 51 14855
refl 14850
law 14857
subst 14853 14849 14846 14856 14858
spec 14445 51 14446
subst 14845 14850 14847 14859 14860
subst 14845 14847 14675 14848 14861
s 14405
= 1 14844
+ 14405 0
s 14865
+ 14409 0
s 14867
= 14868 208
add0 14405
law 14870
refl 14866
law 14872
subst 14869 14865 14405 14871 14873
addS 14405 0
law 14875
subst 14845 14866 14863 14874 14876
refl 14843
law 14878
subst 14864 14843 14863 14877 14879
= 14207 208
= 14206 1
* 319 1
* 11107 5
= 14884 1
+ 55 14202
+ 248 427
= 14887 14609
refl 14886
law 14889
subst 14888 55 1 11485 14890
spec 11110 1 14584
subst 14885 14886 14405 14891 14892
= 14206 64
refl 14837
law 14895
subst 14894 208 319 13475 14896
subst 14882 14883 14405 14893 14897
refl 14838
law 14899
subst 14881 14837 14405 14898 14900
subst 14842 14863 14843 14880 14901
subst 14842 14843 14675 14862 14902
refl 14839
law 14904
subst 14841 14838 14675 14903 14905
* 1 14207
= 14208 14907
s 208
= 7864 1
+ 319 51
+ 11107 51
= 14912 1
+ 51 13456
+ 51 13427
= 14915 319
refl 14914
law 14917
subst 14916 13456 319 13458 14918
spec 12889 51 13452
subst 14913 14914 14674 14919 14920
s 319
= 1 14912
+ 319 0
s 14924
+ 11107 0
s 14926
= 14927 208
add0 319
law 14929
refl 14925
law 14931
subst 14928 14924 319 14930 14932
addS 319 0
law 14934
subst 14913 14925 14922 14933 14935
refl 14911
law 14937
subst 14923 14911 14922 14936 14938
= 7864 208
refl 14909
law 14941
subst 14940 208 319 13475 14942
subst 14910 14922 14911 14939 14943
subst 14910 14911 14674 14921 14944
* 14909 14838
refl 14946
law 14947
subst 14908 14909 14674 14945 14948
subst 14209 14839 14676 14906 14949
subst 14209 14676 14217 14836 14950
subst 14209 14217 14220 14673 14951
subst 14205 208 5 6194 14952
mp 14198 14199 14953
intro 14954
mp 14195 1614 14955
intro 14956
gen 14957
mp 211 6187 14958
intro 14959
dne 14960
intro 14961
gen 14962
mp 435 14189 14963
intro 14964
spec 213 1 1614
mp 207 14966 4314
intro 14967
gen 14968
mp 426 14965 14969
intro 14970
imp 413 89
all 14972
= 9570 17
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
imp 703 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
* 208 5
spec 403 14984 1614
spec 14983 17 14985
imp 711 89
all 14987
imp 14988 89
spec 14987 1 1614
imp 9577 711
* 468 1
+ 14992 5
= 14993 599
imp 14994 89
all 14995
imp 14996 89
imp 14997 89
imp 7318 14998
imp 14999 89
imp 15000 7327
all 15001
= 406 606
imp 15003 89
all 15004
imp 15005 89
imp 15006 89
imp 272 15007
imp 15008 89
= 606 274
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 272 15014
imp 15015 89
imp 15009 15016
all 15017
all 15018
spec 417 127 1614
spec 15019 17 15020
spec 15002 5 15021
spec 14991 1 15022
mp 413 15023 1614
mp 281 14990 15024
intro 15025
mp 14989 1614 15026
intro 15027
gen 15028
mp 14973 14986 15029
intro 15030
dne 15031
gen 15032
gen 15033
gen 15034
mp 424 14971 15035
intro 15036
mp 412 1614 9716
intro 15038
dne 15039
mp 272 1614 15040
mp 410 1614 1614
intro 15042
intro 15043
mp 412 1614 15044
intro 15045
dne 15046
spec 551 1 1614
= 1 9729
subst 15049 406 142 1614 9737
subst 4013 406 274 9738 15050
mp 275 15048 15051
intro 15052
mp 553 1614 15053
intro 15054
gen 15055
mp 409 15047 15056
intro 15057
dne 15058
mp 278 15041 15059
intro 15060
intro 15061
gen 15062
gen 15063
gen 15064
gen 15065
mp 418 15037 15066
intro 15067
= 392 183
imp 15069 89
all 15070
imp 15071 89
imp 15072 89
imp 390 15073
imp 15074 89
imp 15075 89
all 15076
imp 15077 89
imp 402 15078
all 15079
= 6199 0
imp 15081 89
all 15082
imp 15083 89
imp 15084 89
imp 6198 15085
imp 15086 89
imp 15087 89
all 15088
imp 15089 89
ind 402
+ 58 0
= 15092 0
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 323 15097
imp 15098 89
spec 15088 0 1614
mp 323 1614 13395
* 208 0
+ 15102 0
= 15103 0
spec 15094 0 1614
* 6 0
+ 15106 0
= 15107 1
mul0 208
law 15109
add0 15102
law 15111
subst 15108 15102 0 15110 15112
mp 15104 15105 15113
intro 15114
mp 15096 15101 15115
intro 15116
mp 15099 15100 15117
intro 15118
mp 15090 15091 15119
+ 658 5
= 15121 386
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 3055 15126
imp 15127 89
imp 15128 89
all 15129
imp 15130 89
mp 396 1614 1614
intro 15132
intro 15133
mp 398 1614 15134
intro 15135
dne 15136
+ 9770 5
= 15138 648
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 6225 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
= 6 386
imp 15149 89
= 7559 648
imp 15151 89
all 15152
imp 15153 89
+ 658 183
= 15155 386
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
imp 15154 15160
imp 15161 89
spec 15146 6 1614
imp 13426 89
= 7564 5
imp 15165 89
all 15166
imp 15167 89
imp 15164 15168
imp 3071 15169
spec 225 6 1614
spec 15170 386 15171
mp 8916 15172 1614
mp 15150 15173 1614
mp 15154 1614 15174
+ 391 6
= 15176 183
spec 15157 1 1614
+ 655 183
= 15179 1
s 392
s 9760
= 15182 208
refl 15181
law 15184
subst 15183 392 17 1614 15185
addS 391 5
law 15187
subst 15180 15181 183 15186 15188
mp 15177 15178 15189
intro 15190
mp 15159 15175 15191
intro 15192
mp 15162 15163 15193
intro 15194
mp 15148 1614 15195
intro 15196
+ 658 0
= 15198 386
imp 15199 89
all 15200
imp 15201 89
imp 15202 89
imp 3950 15203
imp 15204 89
spec 15146 0 1614
spec 323 127 1614
mp 3950 1614 15207
* 386 208
+ 15209 0
= 15210 183
spec 15200 208 1614
+ 10180 0
= 15213 1
+ 391 386
= 10025 1
+ 64 1
+ 64 183
= 15217 15218
= 1 648
= 1 183
refl 6
law 15222
subst 15221 6 386 1614 15223
refl 386
law 15225
subst 15220 386 6 15224 15226
+ 58 6
refl 15228
law 15229
subst 15219 6 386 15227 15230
subst 15216 15176 183 15189 15231
mulS 386 1
law 15233
add0 15209
law 15235
subst 15214 15209 15215 15234 15236
subst 15214 15215 183 15232 15237
mp 15211 15212 15238
intro 15239
mp 15202 15208 15240
intro 15241
mp 15205 15206 15242
intro 15243
mp 15148 1614 15244
intro 15245
mp 15150 15197 15246
intro 15247
dne 15248
mp 15148 1614 15249
intro 15250
gen 15251
mp 395 15137 15252
intro 15253
dne 15254
intro 15255
mp 398 1614 9916
intro 15257
dne 15258
mp 390 15256 15259
mp 15131 1614 15260
intro 15261
gen 15262
mp 401 1614 15263
intro 15264
dne 15265
intro 15266
gen 15267
mp 15080 15120 15268
gen 15269
mp 404 15068 15270
intro 15271
= 8 386
imp 15273 89
all 15274
imp 15275 89
imp 15276 371
imp 332 15277
all 15278
imp 15279 375
imp 15280 89
imp 15281 89
imp 332 15282
imp 15283 89
imp 15284 89
all 15285
imp 15286 89
imp 383 15287
all 15288
imp 1098 371
imp 332 15290
all 15291
imp 15292 215
imp 15293 89
imp 15294 89
imp 332 15295
imp 15296 89
imp 15297 89
all 15298
imp 15299 89
ind 383
= 59 183
imp 15302 89
all 15303
imp 15304 89
imp 1098 15305
imp 332 15306
all 15307
imp 117 89
imp 15308 15309
imp 15310 89
imp 15311 89
imp 323 15312
imp 15313 89
spec 15298 208 1614
= 319 0
imp 15316 89
all 15317
imp 15318 89
spec 196 0 1614
spec 3959 1 3960
spec 3958 0 15321
mp 332 15322 1614
mp 1098 15323 1614
mp 15319 15320 15324
intro 15325
dne 15326
intro 15327
intro 15328
gen 15329
mp 15308 1614 15330
mp 117 15331 9552
intro 15332
mp 15311 15101 15333
intro 15334
mp 15314 15315 15335
intro 15336
mp 15300 15301 15337
= 8 648
imp 15339 89
all 15340
imp 15341 89
imp 15342 371
imp 332 15343
all 15344
imp 722 89
imp 15345 15346
imp 15347 89
imp 15348 89
imp 332 15349
imp 15350 89
imp 15351 89
all 15352
imp 15353 89
* 5 183
= 319 15355
imp 15356 89
all 15357
imp 15358 89
* 17 386
= 59 15360
imp 15361 89
all 15362
imp 15363 89
imp 15276 15364
imp 332 15365
all 15366
= 128 15355
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
imp 15367 15372
imp 15373 89
imp 15374 89
imp 15359 15375
imp 15376 89
spec 15352 14651 1614
spec 339 1 1614
spec 338 6 15379
mp 332 15380 1614
spec 323 5 1614
mp 4334 15381 15382
mp 15359 1614 15383
imp 15221 89
spec 2197 183 2199
imp 451 503
imp 332 15387
spec 15388 1 1614
mp 332 15389 1614
spec 354 17 3056
spec 224 183 10277
mp 15276 15392 1614
mp 15385 15393 1614
mp 390 15391 15394
mp 367 15390 15395
mp 371 15386 15396
mp 15364 1614 15397
intro 15398
= 64 15355
spec 15362 5 1614
= 2089 15360
subst 954 1 183 1614 4311
* 1 386
= 391 15404
spec 66 183 1614
spec 15405 5 15406
subst 15402 183 1 15403 15407
mp 15400 15401 15408
intro 15409
mp 15364 1614 15410
intro 15411
mp 15385 15399 15412
intro 15413
dne 15414
intro 15415
intro 15416
gen 15417
mp 15367 1614 15418
= 8 15355
imp 15420 89
all 15421
imp 15422 89
spec 7124 1 7125
spec 10425 14651 15424
mp 136 15425 1614
spec 362 1 1614
spec 361 6 15427
mp 4334 15428 15382
mp 15423 15426 15429
mp 15371 15419 15430
intro 15431
mp 15374 15384 15432
intro 15433
mp 15377 15378 15434
intro 15435
intro 15436
mp 136 1614 1614
intro 15438
intro 15439
mp 376 1614 15440
intro 15441
dne 15442
mp 136 15437 15443
intro 15444
mp 374 1614 1614
intro 15446
intro 15447
mp 376 1614 15448
intro 15449
dne 15450
mp 374 15445 15451
intro 15452
mp 377 1614 1614
intro 15454
intro 15455
mp 379 1614 15456
intro 15457
dne 15458
mp 377 15453 15459
intro 15460
mp 379 1614 8882
intro 15462
dne 15463
mp 332 15461 15464
intro 15465
mp 380 15466 1614
mp 15354 1614 15467
intro 15468
gen 15469
mp 382 1614 15470
intro 15471
dne 15472
intro 15473
gen 15474
mp 15289 15338 15475
gen 15476
mp 385 15272 15477
intro 15478
+ 2212 1
= 15480 69
imp 15481 89
all 15482
imp 15483 89
= 25 2212
imp 15485 89
all 15486
imp 15487 89
= 128 11758
imp 15489 89
all 15490
imp 15491 89
+ 11758 1
= 15493 5
imp 15494 89
all 15495
imp 15496 89
imp 15497 136
imp 15492 15498
spec 10426 10944 10427
spec 15499 59 15500
= 5 10944
spec 10280 10944 10281
= 1 2212
refl 10944
law 15505
subst 15504 10944 5 10969 15506
mp 15502 15503 15507
mp 15488 15501 15508
= 15493 163
imp 15510 89
all 15511
imp 15512 89
imp 332 15513
imp 2940 15514
= 162 1250
imp 15516 89
all 15517
imp 15518 89
imp 123 15519
imp 10474 15520
all 15521
= 3536 163
imp 15523 89
all 15524
imp 15525 89
imp 123 15526
imp 4003 15527
all 15528
all 15529
spec 172 5 1614
spec 15530 5 15531
spec 15522 51 15532
spec 15515 1 15533
mp 2936 15534 2962
mp 332 15535 1614
mp 15484 15509 15536
intro 15537
gen 15538
gen 15539
mp 363 15479 15540
intro 15541
+ 13429 1
= 15543 13427
imp 15544 89
all 15545
imp 15546 89
= 5706 18
imp 15548 89
all 15549
imp 15550 89
imp 15551 10423
all 15552
spec 181 5 1614
spec 15553 1 15554
spec 179 51 15555
= 184 13427
imp 15557 89
all 15558
imp 15559 89
= 15543 183
imp 15561 89
all 15562
imp 15563 89
+ 11909 1
= 15565 386
imp 15566 89
all 15567
imp 15568 89
= 15565 5
imp 15570 89
all 15571
imp 15572 89
imp 3071 15573
imp 15569 15574
+ 11119 1
= 15576 17
imp 15577 89
all 15578
imp 15579 89
= 15576 5
imp 15581 89
all 15582
imp 15583 89
imp 123 15584
imp 15580 15585
all 15586
spec 140 13427 1614
spec 15587 6 15588
spec 15575 13456 15589
= 13427 6
imp 13431 15573
spec 125 13427 1614
spec 15592 6 15593
subst 15221 6 11107 13445 15223
subst 13431 11107 6 15595 13428
mp 15591 15594 15596
mp 15564 15590 15597
= 7 13427
imp 15599 89
all 15600
imp 15601 89
imp 201 3071
imp 4021 15603
spec 6613 208 6614
spec 15604 13456 15605
mp 188 15606 1614
= 208 13456
imp 13455 201
spec 125 208 1614
spec 15609 13456 15610
subst 13459 13456 319 13458 13473
subst 13455 319 13456 15612 13475
mp 15608 15611 15613
mp 15602 15607 15614
mp 15560 15598 15615
mp 15547 15556 15616
intro 15617
gen 15618
gen 15619
mp 356 15542 15620
intro 15621
= 1252 436
imp 15623 89
all 15624
imp 15625 89
* 127 64
= 15627 69
spec 15624 64 1614
* 142 2177
= 15630 1
* 341 5
* 1250 17
= 15633 2089
refl 15632
law 15635
subst 15634 341 17 1614 15636
= 1 15633
spec 2819 5 2820
subst 15638 15632 15627 15639 15636
subst 15631 15632 69 15637 15640
mp 15628 15629 15641
intro 15642
mp 15626 1614 15643
intro 15644
gen 15645
mp 344 1614 15646
intro 15647
dne 15648
intro 15649
gen 15650
gen 15651
gen 15652
mp 353 15622 15653
intro 15654
+ 12995 1
= 15656 69
imp 15657 89
all 15658
imp 15659 89
= 319 12995
imp 15661 89
all 15662
imp 15663 89
= 15656 5
imp 15665 89
all 15666
imp 15667 89
imp 15668 332
imp 15664 15669
spec 3959 12995 3960
spec 15670 59 15671
= 51 12995
imp 7004 332
spec 125 51 1614
spec 15674 12995 15675
= 1 12995
refl 12995
law 15678
subst 15677 12995 51 13010 15679
mp 15673 15676 15680
mp 15664 15672 15681
= 15656 163
imp 15683 89
all 15684
imp 15685 89
imp 332 15686
imp 580 15687
= 10485 1250
imp 15689 89
all 15690
imp 15691 89
imp 123 15692
imp 447 15693
all 15694
spec 10500 5 10501
spec 15695 51 15696
spec 15688 1 15697
mp 328 15698 1614
mp 332 15699 1614
mp 15660 15682 15700
intro 15701
intro 15702
gen 15703
gen 15704
mp 340 15655 15705
intro 15706
gen 4340
mp 324 15707 15708
intro 15709
= 51 255
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 253 15715
imp 15716 89
= 51 274
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 272 15722
imp 15723 89
s 1906
+ 15725 1
= 15726 288
imp 15727 89
all 15728
imp 15729 89
+ 293 1906
= 51 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 15730 15736
imp 15737 89
imp 15724 15738
imp 266 15739
all 15740
all 15741
imp 15717 89
imp 15742 15743
imp 15744 89
imp 15745 89
imp 15717 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
spec 315 51 1614
s 12995
= 247 15753
imp 15754 89
all 15755
imp 15756 89
* 1 15753
+ 15758 51
= 51 15759
imp 15760 89
all 15761
imp 15762 89
imp 15763 89
imp 15757 15764
imp 15765 89
* 183 51
s 15767
= 7 15768
imp 15769 89
all 15770
imp 15771 89
* 1 15768
+ 15773 5
= 51 15774
imp 15775 89
all 15776
imp 15777 89
imp 15778 89
imp 15772 15779
imp 15780 89
s 2407
+ 15782 1
* 286 51
s 15784
= 15783 15785
imp 15786 89
all 15787
imp 15788 89
* 1 15785
+ 15790 2407
= 51 15791
imp 15792 89
all 15793
imp 15794 89
imp 15795 89
imp 15789 15796
imp 15797 89
imp 15781 15798
imp 266 15799
all 15800
all 15801
imp 15766 89
imp 15802 15803
imp 15804 89
imp 15805 89
imp 15766 15806
imp 15807 89
spec 15749 51 1614
+ 246 0
= 15810 15753
spec 15755 0 1614
= 15810 1
+ 51 51
= 1 15753
= 15753 1
= 1 15814
= 15814 1
+ 51 0
s 15819
= 15820 208
add0 51
law 15822
refl 15820
law 15824
subst 15821 15819 51 15823 15825
addS 51 0
law 15827
subst 15818 15820 246 15826 15828
refl 15814
law 15830
subst 15817 15814 246 15829 15831
= 15753 208
refl 15753
law 15834
subst 15833 12995 51 13010 15835
subst 15816 246 15814 15832 15836
subst 15815 15753 15814 15837 15835
+ 15814 0
add0 15814
law 15840
= 15810 13461
refl 15810
law 15843
subst 15842 246 15814 15832 15844
subst 15813 15839 15814 15841 15845
subst 15813 15814 15753 15838 15846
mp 15811 15812 15847
intro 15848
mp 15757 1614 15849
* 0 15753
+ 15851 51
= 51 15852
spec 15761 0 1614
= 1 15852
= 15852 1
+ 0 51
spec 3 51 1614
= 15852 13456
= 15851 1
* 0 15814
spec 49 15814 1614
= 15851 48
refl 15851
law 15864
subst 15863 15753 15814 15837 15865
subst 15860 15861 0 15862 15866
refl 15852
law 15868
subst 15859 15851 0 15867 15869
subst 15856 15857 51 15858 15870
subst 15855 15852 51 15871 15869
mp 15853 15854 15872
intro 15873
mp 15763 15850 15874
intro 15875
mp 15766 1614 15876
mp 15802 1614 8972
mp 15766 15878 15876
intro 15879
mp 15805 15877 15880
intro 15881
mp 15808 15809 15882
intro 15883
mp 15751 15752 15884
intro 15885
gen 15886
mp 318 15710 15887
intro 15888
imp 132 89
= 236 235
= 235 2665
imp 15892 3127
imp 13400 15893
= 2665 236
imp 15895 1361
imp 10423 15896
all 15897
spec 241 5 1614
spec 15898 17 15899
spec 15894 1 15900
imp 15346 451
spec 221 17 1614
spec 15902 5 15903
mp 15890 15904 1614
mp 462 15901 15905
* 127 6
= 1 15907
refl 235
law 15909
subst 15908 235 236 1614 15910
mp 15891 15906 15911
subst 1146 5 17 15912 2631
mp 37 1614 15913
intro 15914
= 2665 235
imp 15916 9759
imp 147 15917
* 142 208
= 15919 236
imp 15920 3756
imp 5725 15921
all 15922
spec 241 17 1614
spec 15923 5 15924
spec 15918 1 15925
mp 132 15926 1614
mp 237 15927 1614
mp 37 1614 15928
intro 15929
mp 15890 15915 15930
intro 15931
dne 15932
intro 15933
gen 15934
gen 15935
gen 15936
mp 245 15889 15937
intro 15938
= 14651 0
= 142 143
= 1 11123
refl 3479
law 15943
subst 15942 3479 127 3481 15944
subst 15941 0 1 4312 15945
subst 5819 128 17 1614 15946
intro 15947
= 15217 0
= 11589 0
imp 15950 206
spec 233 64 1614
spec 15951 1 15952
+ 2177 5
= 15954 1
= 1 15355
mulS 1 5
law 15957
refl 14651
law 15959
subst 15956 14651 15217 15958 15960
subst 15955 14651 0 1614 15961
mp 15949 15953 15962
mp 206 15948 15963
intro 15964
+ 15907 14651
+ 15907 0
= 15966 15967
+ 1 15355
= 15969 13461
= 15355 0
imp 15970 15971
+ 1 15360
= 15973 13
= 15360 5
imp 15974 15975
all 15976
spec 46 14651 1614
spec 15977 0 15978
spec 15972 15907 15979
* 142 183
+ 15981 15355
= 15982 1
* 128 6
* 5585 183
= 15985 1
* 17 6
* 127 183
= 15988 1
+ 15981 0
= 1 15990
add0 15907
law 15992
refl 15967
law 15994
subst 15991 15967 15907 15993 15995
= 1 15981
refl 15907
law 15998
subst 15997 15907 15987 1614 15999
subst 15989 15907 15967 15996 16000
* 1 183
= 15985 16002
refl 15984
law 16004
subst 16003 128 17 1614 16005
subst 15986 15987 15967 16001 16006
+ 2407 127
+ 64 16008
+ 1 16009
= 1 15985
* 5237 11107
+ 5 142
* 16013 13411
= 16014 1
+ 1 64
+ 16016 16008
+ 13696 1
+ 5 11589
= 16018 16019
spec 22 64 10894
spec 16020 16008 16021
* 1 11107
* 127 11107
+ 16023 16024
* 5 13411
* 142 13411
+ 16026 16027
= 16028 1
+ 16016 16024
+ 13696 16027
= 16031 16018
= 16027 1
+ 127 2407
spec 4824 2407 4825
+ 11758 163
+ 2244 161
= 16037 1
+ 127 163
+ 142 161
= 16040 143
refl 16039
law 16042
subst 16041 163 2407 2713 16043
= 16037 13998
spec 53 127 1614
refl 16036
law 16047
subst 16045 11758 127 16046 16048
subst 16038 16039 16034 16044 16049
* 142 319
+ 2244 1252
= 16051 16052
spec 13766 51 13767
spec 16053 5 16054
subst 16033 16036 16034 16050 16055
subst 16033 16034 16008 16035 16056
refl 16030
law 16058
subst 16032 16024 16008 16057 16059
+ 1 16027
= 16028 16061
= 16026 1
+ 52 64
+ 10944 2177
+ 1 2177
= 16065 16066
refl 16064
law 16068
subst 16067 52 1 11005 16069
spec 11012 5 11013
subst 16063 16064 16016 16070 16071
refl 16025
law 16073
subst 16062 16023 16016 16072 16074
subst 16029 16030 16017 16060 16075
* 16013 1
+ 59 1252
= 16077 16078
spec 79 127 11023
spec 16079 11107 16080
subst 16015 16025 16017 16076 16081
subst 16015 16017 16010 16022 16082
* 5237 6
* 16013 183
= 16085 16077
refl 16084
law 16087
subst 16086 6 11107 13445 16088
spec 4824 1 4825
subst 16003 128 5237 16090 16005
subst 15986 16084 16012 16089 16091
subst 15986 16012 16010 16083 16092
subst 16011 15984 16010 16093 16005
+ 16008 16016
+ 1487 142
+ 16096 13696
= 16097 1
+ 64 127
+ 1 16099
+ 2407 16100
+ 2177 142
+ 5 16102
+ 1487 16103
= 16104 1
+ 2407 16099
+ 1 16106
+ 1487 16102
+ 5 16108
= 16109 8
+ 1487 11589
+ 2177 12875
= 16111 16112
spec 13890 64 13891
spec 16113 127 16114
refl 16107
law 16116
subst 16110 16106 16009 16115 16117
spec 13890 1 13891
spec 12877 16099 16119
subst 16105 16107 16010 16118 16120
+ 127 16016
+ 2407 16122
+ 142 13696
+ 1487 16124
= 16125 12875
= 16124 1
+ 127 64
+ 1 16128
+ 142 2177
+ 5 16130
= 16131 8
spec 4824 64 4825
refl 16129
law 16134
subst 16132 16128 16099 16133 16135
spec 11360 64 11361
subst 16127 16129 16100 16136 16137
refl 16123
law 16139
subst 16126 16122 16100 16138 16140
+ 16096 1
+ 1487 143
= 16142 16143
+ 884 5
+ 16145 1
= 16146 13886
all 16147
spec 23 2407 1614
spec 16148 127 16149
spec 16144 16016 16150
subst 16098 16123 16101 16141 16151
subst 16098 16101 16010 16121 16152
+ 16008 14651
+ 16096 15355
= 16155 16142
= 15355 1
= 15355 59
subst 16158 6 11107 13445 15960
subst 16157 16023 16016 16072 16159
refl 16154
law 16161
subst 16156 14651 16016 16160 16162
= 15982 15969
= 15981 1
= 15981 1252
subst 16166 6 11107 13445 15999
subst 16165 16024 16008 16057 16167
refl 15966
law 16169
subst 16164 15907 16008 16168 16170
subst 15983 16154 16095 16163 16171
subst 15983 16095 16010 16153 16172
subst 15983 16010 15984 16094 16173
subst 15983 15984 15967 16007 16174
mp 15968 15980 16175
mp 15940 15965 16176
mp 9759 1614 16177
intro 16178
gen 16179
mp 131 1614 16180
intro 16181
dne 16182
intro 16183
intro 16184
gen 16185
gen 16186
gen 16187
mp 242 15939 16188
intro 16189
+ 5 208
= 16191 0
= 208 0
imp 16192 16193
imp 232 16194
all 16195
= 13461 0
imp 16197 4288
ind 232
mp 16198 16199 4304
= 9 0
nz 8
law 16202
s 18
= 16204 1
+ 17 6
= 1 16206
addS 5 1
law 16208
refl 16191
law 16210
subst 16207 16191 9 16209 16211
subst 16205 16191 0 1614 16212
mp 16201 16203 16213
intro 16214
dne 16215
intro 16216
intro 16217
gen 16218
mp 16196 16200 16219
gen 16220
mp 234 16190 16221
intro 16222
spec 6613 1 6614
spec 3073 5 16224
spec 7845 1 7846
mp 123 16226 1614
mp 202 16227 1614
mp 201 16225 16228
mp 219 16229 1614
mp 8953 8954 16230
intro 16231
dne 16232
intro 16233
intro 16234
gen 16235
gen 16236
mp 230 16223 16237
intro 16238
mp 207 14966 1614
= 649 127
imp 16241 89
all 16242
imp 16243 89
spec 16242 1 1614
+ 648 5
= 16246 1
= 1 148
refl 150
law 16249
subst 16248 150 17 1614 16250
subst 1126 17 150 16251 4348
= 16246 143
+ 51 5237
+ 127 208
+ 142 6
= 1 16256
= 16256 1
+ 127 319
+ 142 11107
= 16260 1
+ 51 128
+ 51 5585
= 16263 319
refl 16262
law 16265
subst 16264 128 5237 16090 16266
+ 142 319
+ 51 143
= 16268 16269
spec 11350 51 11351
spec 16270 1 16271
subst 16261 16262 16254 16267 16272
= 16256 143
refl 16255
law 16275
subst 16274 208 319 13475 16276
subst 16258 16259 16254 16273 16277
subst 16257 16255 16254 16278 16276
+ 11713 1
+ 11089 5
= 16281 1
+ 11089 1
= 16283 16269
spec 12890 127 12891
spec 16284 1 16285
subst 16282 16262 16254 16267 16286
= 16246 13
refl 752
law 16289
subst 16288 386 11713 11924 16290
subst 16247 16280 16254 16287 16291
subst 16247 16254 16255 16279 16292
subst 16253 208 5 6194 16293
subst 16247 150 17 16252 16294
mp 3064 16245 16295
intro 16296
mp 16244 1614 16297
intro 16298
gen 16299
mp 211 16240 16300
intro 16301
dne 16302
mp 3067 1614 16303
intro 16304
= 127 128
= 1 3479
refl 13433
law 16308
subst 16307 13433 17 13836 16309
subst 16306 0 1 4312 16310
subst 3734 25 5 1614 16311
mp 37 1614 16312
intro 16313
dne 16314
mp 3067 1614 16315
intro 16316
mp 207 16305 16317
intro 16318
dne 16319
mp 3067 1614 16320
intro 16321
gen 16322
mp 122 1614 16323
intro 16324
dne 16325
intro 16326
intro 16327
gen 16328
gen 16329
mp 226 16239 16330
intro 16331
imp 201 89
= 8 183
imp 16334 89
all 16335
imp 16336 89
imp 16333 16337
all 16338
imp 221 16339
all 16340
imp 112 89
imp 16342 1098
all 16343
ind 221
mp 112 1614 4241
intro 16346
dne 16347
intro 16348
gen 16349
mp 16344 16345 16350
spec 190 1 1614
spec 189 17 16352
spec 15902 1 1614
imp 722 3982
spec 190 17 1614
spec 16355 1 16356
mp 136 16357 1614
subst 3954 208 5 6194 16358
mp 3067 1614 16359
intro 16360
mp 375 16354 16361
mp 367 16353 16362
subst 15342 208 5 6194 16363
mp 2971 1614 16364
intro 16365
gen 16366
mp 211 16240 16367
intro 16368
dne 16369
mp 16337 1614 16370
intro 16371
spec 112 6 1614
subst 15276 0 1 4312 16373
mp 16337 1614 16374
intro 16375
mp 207 16372 16376
intro 16377
dne 16378
intro 16379
gen 16380
intro 16381
gen 16382
mp 16341 16351 16383
mp 222 16332 16384
intro 16385
imp 16193 89
= 6 208
imp 16388 89
all 16389
imp 16390 89
imp 16387 16391
imp 213 16392
all 16393
imp 4288 89
= 0 208
imp 16396 89
all 16397
imp 16398 89
imp 16395 16399
ind 213
mp 4288 1614 3099
intro 16402
dne 16403
intro 16404
mp 16400 16401 16405
= 208 208
spec 16389 1 1614
refl 208
law 16409
mp 16407 16408 16410
intro 16411
intro 16412
intro 16413
gen 16414
mp 16394 16406 16415
mp 214 16386 16416
intro 16417
mp 201 16225 1614
spec 125 1 1614
spec 124 5 16420
subst 1146 5 1 1614 2631
mp 954 16421 16422
mp 219 16419 16423
mp 8953 8954 16424
intro 16425
intro 16426
gen 16427
gen 16428
mp 205 16418 16429
intro 16430
nz 1
law 16432
= 16191 4740
+ 1 6
= 16435 13461
= 6 0
imp 16436 16437
+ 1 183
= 16439 13
= 183 5
imp 16440 16441
all 16442
spec 46 208 1614
spec 16443 0 16444
spec 16438 5 16445
= 16206 1
= 1 13433
refl 4740
law 16449
subst 16448 4740 5 4742 16450
subst 13410 5 4740 16451 1614
+ 17 11107
= 16453 1
+ 17 319
= 16455 13420
spec 11194 51 11195
spec 16456 1 16457
subst 16454 12376 13407 13418 16458
= 16206 25
subst 16460 208 319 13475 16211
subst 16447 12375 13407 16459 16461
subst 16447 13407 7 13450 16462
subst 16447 7 4740 16452 16463
mp 16434 16446 16464
mp 16193 16433 16465
mp 89 1614 16466
intro 16467
gen 16468
mp 194 1614 16469
intro 16470
dne 16471
intro 16472
gen 16473
mp 197 16431 16474
intro 16475
spec 4019 1 1614
+ 386 5
= 16478 208
= 1 150
refl 25
law 16481
subst 16480 25 5 1614 16482
subst 1146 5 25 16483 2631
= 16478 1
+ 51 42
s 25
s 150
= 1 16488
= 16488 1
+ 42 51
+ 5202 51
= 16492 1
+ 1 13411
spec 12377 17 12379
+ 1 13429
+ 5 11909
= 16497 8
refl 16496
law 16499
subst 16498 13429 13411 13831 16500
+ 5202 1
= 16502 11192
spec 22 17 10894
spec 16503 51 16504
subst 16493 16496 16494 16501 16505
subst 16493 16494 16486 16495 16506
s 42
= 1 16492
+ 42 0
s 16510
+ 5202 0
s 16512
= 16513 208
add0 42
law 16515
refl 16511
law 16517
subst 16514 16510 42 16516 16518
addS 42 0
law 16520
subst 16493 16511 16508 16519 16521
refl 16491
law 16523
subst 16509 16491 16508 16522 16524
= 16488 208
refl 16487
law 16527
subst 16526 25 42 5240 16528
subst 16490 16508 16491 16525 16529
subst 16490 16491 16486 16507 16530
subst 16489 16487 16486 16531 16528
+ 11713 5
= 16533 1
+ 51 150
= 16535 319
refl 13420
law 16537
subst 16536 25 42 5240 16538
= 16280 16262
spec 12890 17 12891
spec 16540 1 16541
subst 16534 13420 16486 16539 16542
= 16478 13
refl 184
law 16545
subst 16544 183 13411 13846 16546
subst 16485 13419 16486 16543 16547
subst 16485 16486 16487 16532 16548
subst 16479 25 5 16484 16549
mp 185 16477 16550
intro 16551
mp 4021 1614 16552
intro 16553
gen 16554
mp 122 1614 16555
intro 16556
dne 16557
intro 16558
gen 16559
gen 16560
mp 191 16476 16561
intro 16562
spec 145 1 1614
+ 128 5
= 16565 18
= 5706 128
= 5585 127
imp 16567 16568
= 8401 8
= 8400 5
imp 16570 16571
all 16572
spec 40 128 1614
spec 16573 17 16574
spec 16569 5 16575
+ 5585 17
= 16577 1
+ 1 5202
+ 148 5
= 1 16580
= 16580 1
+ 5504 5
= 16583 1
+ 5 5237
spec 32 127 11210
+ 17 5585
= 16587 25
refl 11192
law 16589
subst 16588 128 5237 16090 16590
+ 5504 1
+ 17 143
= 16592 16593
spec 10852 127 10853
spec 16594 1 16595
subst 16584 11192 16585 16591 16596
subst 16584 16585 16579 16586 16597
= 16580 13
refl 174
law 16600
subst 16599 150 5202 5529 16601
subst 16582 16502 16579 16598 16602
subst 16581 174 16579 16603 16601
+ 5237 5
+ 16013 17
= 16606 1
+ 1 150
+ 5 148
= 16609 8
refl 16608
law 16611
subst 16610 150 5202 5529 16612
+ 16013 1
= 16614 11359
spec 22 127 10894
spec 16615 5 16616
subst 16607 16608 16579 16613 16617
= 16577 42
refl 16565
law 16620
subst 16619 128 5237 16090 16621
subst 16578 16605 16579 16618 16622
subst 16578 16579 174 16604 16623
subst 16578 174 18 1614 16624
mp 16566 16576 16625
mp 129 16564 16626
intro 16627
mp 147 1614 16628
intro 16629
gen 16630
mp 177 1614 16631
intro 16632
dne 16633
intro 16634
gen 16635
gen 16636
gen 16637
mp 182 16563 16638
intro 16639
+ 2669 1
= 16641 161
imp 16642 89
all 16643
imp 16644 89
* 599 142
+ 16646 1
= 16647 2669
imp 16648 89
all 16649
imp 16650 89
+ 2407 1252
+ 2669 16652
= 16653 161
spec 16649 16652 1614
+ 1487 64
+ 16646 16656
= 16657 1084
= 1 10742
refl 562
law 16660
subst 16659 562 142 1614 16661
subst 1684 142 562 16662 4147
* 10742 5
+ 1487 16664
+ 16646 16665
* 10742 1
= 16666 16667
= 1 5585
refl 128
law 16670
subst 16669 128 17 1614 16671
subst 1126 17 128 16672 4348
= 16666 1
+ 2407 884
+ 1891 16675
+ 64 16676
* 562 128
* 10742 5585
= 1 16679
= 16679 1
+ 5 282
* 16682 5237
+ 17 599
* 16684 16013
= 16685 1
+ 64 2407
+ 1891 884
+ 16687 16688
+ 2177 1487
+ 964 2375
+ 16690 16691
= 16692 1
+ 2407 16688
+ 64 16694
+ 1487 16691
+ 2177 16696
= 16697 11589
+ 1487 10822
+ 964 12875
= 16699 16700
spec 13890 1891 13891
spec 16701 884 16702
refl 16695
law 16704
subst 16698 16694 16676 16703 16705
+ 16690 1
= 16707 16112
spec 11704 2407 11705
spec 16708 16688 16709
subst 16693 16695 16677 16706 16710
* 5 5237
* 282 5237
+ 16712 16713
* 17 16013
* 599 16013
+ 16715 16716
= 16717 1
+ 16687 16713
+ 16690 16716
= 16720 16707
= 16716 1
+ 1219 2669
+ 2525 16646
= 16724 1
+ 1891 2669
+ 964 16646
= 16727 10822
spec 11422 127 11423
refl 16726
law 16730
subst 16728 2669 884 16729 16731
+ 1 16646
= 16724 16733
refl 16723
law 16735
subst 16734 1219 1891 11424 16736
subst 16725 16726 16688 16732 16737
* 599 8
+ 2525 1657
= 16739 16740
spec 6001 1 6002
spec 16741 127 16742
subst 16722 16723 16688 16738 16743
refl 16719
law 16745
subst 16721 16713 16688 16744 16746
+ 1 16716
= 16717 16748
= 16715 1
+ 59 2407
+ 69 1487
= 16752 13718
refl 16751
law 16754
subst 16753 59 64 2092 16755
spec 10960 1 10961
spec 72 127 16757
subst 16750 16751 16687 16756 16758
refl 16714
law 16760
subst 16749 16712 16687 16759 16761
subst 16718 16719 16689 16747 16762
* 16684 1
+ 70 1657
= 16764 16765
* 150 1
+ 341 59
= 16767 16768
all 16769
spec 80 5 1614
spec 16770 282 16771
spec 16766 5237 16772
subst 16686 16714 16689 16763 16773
subst 16686 16689 16677 16711 16774
* 16682 128
* 16684 5585
= 16777 16764
refl 16776
law 16779
subst 16778 128 5237 16090 16780
* 1 5585
= 16679 16782
spec 5309 5 5310
refl 16678
law 16785
subst 16783 562 16682 16784 16786
subst 16681 16776 16683 16781 16787
subst 16681 16683 16677 16775 16788
subst 16680 16678 16677 16789 16786
+ 1891 2407
+ 64 16791
+ 884 16792
+ 964 1487
+ 2177 16794
+ 2375 16795
= 16796 1
+ 884 16791
+ 64 16798
+ 2375 16794
+ 2177 16800
= 16801 11589
= 16800 1
+ 884 2407
+ 1891 16804
+ 2375 1487
+ 964 16806
= 16807 10822
+ 2375 1
+ 1 2375
= 16809 16810
spec 15 884 1614
spec 16811 2407 16812
refl 16805
law 16814
subst 16808 16804 16675 16813 16815
+ 2375 10822
+ 964 16809
= 16817 16818
+ 2474 8
+ 2474 1
+ 5 16821
= 16820 16822
all 16823
spec 34 884 1614
spec 16824 1891 16825
spec 16819 2407 16826
subst 16803 16805 16676 16816 16827
refl 16799
law 16829
subst 16802 16798 16676 16828 16830
+ 2375 11589
+ 2177 16809
= 16832 16833
spec 16824 64 16825
spec 16834 16791 16835
subst 16797 16799 16677 16831 16836
* 562 1
+ 2407 16838
+ 884 16839
+ 2375 16665
= 16841 16809
= 16665 1
+ 64 1891
+ 2407 16844
+ 2177 964
+ 1487 16846
= 16847 1
+ 2407 1891
+ 64 16849
+ 1487 964
+ 2177 16851
= 16852 11589
spec 13719 1891 13720
refl 16850
law 16855
subst 16853 16849 16791 16854 16856
spec 16113 1891 16114
subst 16848 16850 16792 16857 16858
= 16665 12875
= 16664 1
* 16682 1
* 16684 5
= 16863 1
+ 59 1219
+ 69 2525
= 16866 1
+ 64 1219
+ 2177 2525
= 16869 11589
refl 16868
law 16871
subst 16870 1219 1891 11424 16872
= 16866 5970
refl 16865
law 16875
subst 16874 59 64 2092 16876
subst 16867 16868 16844 16873 16877
spec 16766 1 16772
subst 16864 16865 16844 16878 16879
= 16664 64
refl 16838
law 16882
subst 16881 562 16682 16784 16883
subst 16861 16862 16844 16880 16884
refl 16839
law 16886
subst 16860 16838 16844 16885 16887
subst 16843 16845 16792 16859 16888
refl 16840
law 16890
subst 16842 16839 16792 16889 16891
+ 1 16665
= 16666 16893
+ 2669 16839
refl 16895
law 16896
subst 16894 2669 884 16729 16897
subst 16674 16840 16793 16892 16898
subst 16674 16793 16677 16837 16899
subst 16674 16677 16678 16790 16900
subst 16668 128 17 16673 16901
subst 16658 562 142 16663 16902
mp 16654 16655 16903
intro 16904
mp 16651 1614 16905
intro 16906
gen 16907
mp 131 1614 16908
intro 16909
dne 16910
mp 16645 1614 16911
intro 16912
gen 16913
mp 146 1614 16914
intro 16915
dne 16916
intro 16917
intro 16918
gen 16919
gen 16920
gen 16921
gen 16922
mp 173 16640 16923
intro 16924
+ 282 127
+ 16926 1
= 16927 148
imp 16928 89
all 16929
imp 16930 89
+ 599 142
+ 16932 1
= 16933 16926
imp 16934 89
all 16935
imp 16936 89
+ 16926 8
= 16938 148
spec 16935 8 1614
+ 16932 18
= 16941 5237
+ 10742 1
= 16941 16943
= 16941 1
+ 127 282
+ 5 16946
+ 1 16947
+ 562 128
+ 10742 5585
= 1 16950
= 16950 1
+ 16682 5237
+ 16684 16013
= 16954 1
+ 1 16946
+ 5 16956
spec 32 16946 11210
+ 282 5237
+ 5 16959
+ 599 16013
+ 17 16961
= 16962 25
= 16961 1
+ 1 16926
+ 5 16932
= 16966 8
spec 5309 127 5310
refl 16965
law 16969
subst 16967 16926 16946 16968 16970
+ 606 8
+ 5 5438
= 16972 16973
all 16974
spec 34 282 1614
spec 16975 1 16976
spec 5193 127 16977
subst 16964 16965 16956 16971 16978
refl 16960
law 16980
subst 16963 16959 16956 16979 16981
+ 16684 1
+ 17 4004
= 16983 16984
spec 10852 282 10853
spec 16985 5237 16986
subst 16955 16960 16957 16982 16987
subst 16955 16957 16948 16958 16988
+ 16682 128
+ 16684 5585
= 16991 16983
refl 16990
law 16993
subst 16992 128 5237 16090 16994
+ 1 5585
= 16950 16996
refl 16949
law 16998
subst 16997 562 16682 16784 16999
subst 16952 16990 16953 16995 17000
subst 16952 16953 16948 16989 17001
subst 16951 16949 16948 17002 16999
+ 16946 13
+ 142 599
+ 17005 5649
= 17006 1
+ 1 16682
+ 127 17008
+ 5 16684
+ 142 17010
= 17011 1
+ 127 16682
+ 1 17013
+ 142 16684
+ 5 17015
= 17016 8
+ 142 25
= 17018 16593
spec 11350 5 11351
spec 17019 282 17020
refl 17014
law 17022
subst 17017 17013 16947 17021 17023
spec 11360 16682 11361
subst 17012 17014 16948 17024 17025
+ 282 13
+ 127 17027
+ 599 5649
+ 142 17029
= 17030 143
= 17029 1
+ 1 562
+ 5 10742
= 17034 8
refl 17033
law 17036
subst 17035 562 16682 16784 17037
spec 5193 5 16977
subst 17032 17033 17008 17038 17039
refl 17028
law 17041
subst 17031 17027 17008 17040 17042
+ 17005 1
+ 142 4004
= 17044 17045
= 5717 11347
all 17047
spec 23 127 1614
spec 17048 282 17049
spec 17046 13 17050
subst 17007 17028 17009 17043 17051
subst 17007 17009 16948 17026 17052
+ 16946 8
+ 17005 18
= 17055 17044
refl 17054
law 17057
subst 17056 8 13 5671 17058
+ 1 18
= 16941 17060
refl 16938
law 17062
subst 17061 16926 16946 16968 17063
subst 16945 17054 17004 17059 17064
subst 16945 17004 16948 17053 17065
subst 16945 16948 16949 17003 17066
subst 16944 128 17 16673 17067
subst 16942 562 142 16663 17068
mp 16939 16940 17069
intro 17070
mp 16937 1614 17071
intro 17072
gen 17073
mp 131 1614 17074
intro 17075
dne 17076
mp 16931 1614 17077
intro 17078
gen 17079
mp 146 1614 17080
intro 17081
dne 17082
intro 17083
intro 17084
gen 17085
gen 17086
gen 17087
gen 17088
mp 160 16925 17089
intro 17090
= 11358 17
spec 4001 8 1614
+ 282 18
= 17094 1
= 17094 13
= 1 8400
subst 17097 5585 127 1614 8542
refl 127
law 17099
subst 1673 127 5585 17098 17100
+ 1 16013
+ 8400 5
= 1 17103
= 17103 1
+ 8718 5
= 17106 1
+ 5 4133
spec 32 142 11210
+ 17 562
= 17110 25
spec 4947 1 4948
refl 11359
law 17113
subst 17111 143 4133 17112 17114
+ 8718 1
+ 17 3999
= 17116 17117
spec 10852 142 10853
spec 17118 1 17119
subst 17107 11359 17108 17115 17120
subst 17107 17108 17102 17109 17121
= 17103 13
spec 4947 5 4948
refl 5706
law 17125
subst 17123 5585 16013 17124 17126
subst 17105 16614 17102 17122 17127
subst 17104 5706 17102 17128 17126
+ 142 13
+ 282 5649
= 17131 1
+ 5 8400
= 17133 8
refl 16996
law 17135
subst 17134 5585 16013 17124 17136
spec 5194 1 5195
spec 11349 5 17138
subst 17132 16996 17102 17137 17139
= 17094 3999
refl 11358
law 17142
subst 17141 8 13 5671 17143
subst 17095 17130 17102 17140 17144
subst 17095 17102 5706 17129 17145
subst 17096 5585 127 17101 17146
subst 17095 128 17 16673 17147
mp 17092 17093 17148
intro 17149
mp 4003 1614 17150
intro 17151
gen 17152
mp 131 1614 17153
intro 17154
dne 17155
mp 10423 1614 17156
intro 17157
gen 17158
mp 131 1614 17159
intro 17160
dne 17161
intro 17162
intro 17163
gen 17164
gen 17165
gen 17166
mp 141 17091 17167
intro 17168
= 4740 1
spec 121 0 1614
= 13433 1
subst 17172 5 1 1614 4742
mp 17170 17171 17173
intro 17174
intro 17175
gen 17176
gen 17177
mp 126 17169 17178
intro 17179
= 13456 208
spec 115 51 1614
= 1 6
subst 17183 208 319 13475 16410
subst 13460 319 208 17184 13458
mp 17181 17182 17185
intro 17186
gen 17187
mp 118 17180 17188
intro 17189
spec 110 1 1614
mp 3 17191 3683
intro 17192
gen 17193
mp 113 17190 17194
intro 17195
= 13461 1
spec 105 0 1614
mp 17197 17198 13465
intro 17199
gen 17200
mp 108 17196 17201
intro 17202
* 1 0
= 17204 0
spec 100 0 1614
mul0 1
law 17207
mp 17205 17206 17208
intro 17209
gen 17210
mp 103 17203 17211
intro 17212
spec 95 1 1614
mp 56 17214 11485
intro 17215
gen 17216
mp 98 17213 17217
intro 17218
spec 90 51 1614
mp 53 17220 11005
intro 17221
gen 17222
mp 93 17219 17223
intro 17224
* 69 208
* 17 236
= 17226 17227
imp 84 17228
all 17229
* 59 0
* 5 17204
= 17231 17232
ind 84
* 69 0
= 17235 1
= 3468 70
= 1 4290
refl 17204
law 17239
subst 17238 17204 0 17208 17240
refl 4290
law 17242
subst 17237 0 17204 17241 17243
= 1 3468
mul0 5
law 17246
subst 17245 4290 0 17247 17243
subst 3090 4290 17232 17244 17248
mul0 59
law 17250
subst 17236 0 17232 17249 17251
mp 17233 17234 17252
* 436 6
= 17254 1
+ 82 69
* 436 5
+ 17257 436
= 17258 1
+ 83 69
+ 14131 436
= 17261 1
+ 59 5
* 17 17263
+ 69 17
* 127 17265
= 17266 341
= 1 15987
mulS 5 1
law 17269
refl 236
law 17271
subst 17268 236 17263 17270 17272
refl 17264
law 17274
subst 17267 17263 236 17273 17275
= 1 17266
* 127 1111
+ 14131 341
= 17278 17279
spec 11770 59 11771
spec 17280 5 17281
subst 17277 17264 17260 17282 17275
subst 17262 17264 17227 17276 17283
= 17258 13219
refl 17256
law 17286
subst 17285 82 83 1614 17287
subst 17259 17260 17227 17284 17288
mulS 69 1
law 17290
subst 17255 17256 17227 17289 17291
intro 17292
gen 17293
mp 17230 17253 17294
gen 17295
gen 17296
mp 87 17225 17297
intro 17298
* 5681 5
= 17300 1
* 1 18
* 5 5681
= 17303 1
+ 2089 64
+ 2407 2177
= 17306 1
+ 70 64
+ 163 2177
= 17309 3428
spec 66 1 1614
spec 65 5 17311
refl 17308
law 17313
subst 17310 64 59 17312 17314
= 17306 16066
spec 65 17 17311
refl 17305
law 17318
subst 17316 2089 70 17317 17319
subst 17307 17308 77 17315 17320
* 5 128
+ 2407 59
= 17322 17323
spec 73 17 10997
spec 17324 5 17325
subst 17304 17305 77 17321 17326
* 5681 1
* 1 5681
= 17328 17329
spec 66 18 1614
spec 17330 1 17331
subst 17301 17302 77 17327 17332
gen 17333
gen 17334
gen 17335
mp 81 17299 17336
intro 17337
* 17 16191
+ 69 235
= 17339 17340
imp 72 17341
all 17342
* 5 13461
+ 59 4290
= 17344 17345
ind 72
* 17 4740
= 17348 1
= 69 1
+ 59 0
+ 69 0
= 17352 1111
refl 17351
law 17354
subst 17353 0 4290 17248 17355
= 1 17352
add0 59
law 17358
subst 17357 17351 59 17359 17355
subst 17350 17351 17345 17356 17360
= 17348 70
refl 17344
law 17363
subst 17362 13461 1 13465 17364
subst 17349 59 17345 17361 17365
mp 17346 17347 17366
* 127 16206
= 17368 1
* 17 9
* 127 16204
= 17371 1
+ 68 17
* 127 18
+ 17374 127
= 17375 1
+ 71 17
+ 436 163
+ 17378 127
= 17379 1
+ 70 17
+ 69 17381
+ 163 127
+ 436 17383
= 17384 1315
mulS 17 1
law 17386
subst 15908 235 17381 17387 15910
refl 17382
law 17389
subst 17385 17381 235 17388 17390
+ 17378 1
+ 436 3428
= 17392 17393
+ 3737 1
+ 1346 8
= 17395 17396
all 17397
spec 23 69 1614
spec 17398 70 17399
spec 17394 17 17400
subst 17380 17382 17340 17391 17401
= 17375 5237
refl 17373
law 17404
subst 17403 68 71 1614 17405
subst 17376 17377 17340 17402 17406
mulS 17 8
law 17408
subst 17372 17373 17340 17407 17409
= 17368 341
refl 17339
law 17412
subst 17411 16191 9 16209 17413
subst 17369 17370 17340 17410 17414
intro 17415
gen 17416
mp 17343 17367 17417
gen 17418
gen 17419
mp 75 17338 17420
intro 17421
= 236 14984
imp 65 17423
all 17424
= 17204 48
ind 65
= 4290 1
subst 7089 48 0 7088 7091
subst 17428 0 48 17429 17208
mp 17426 17427 17430
= 15987 1
= 17265 1
+ 64 5
* 6 17
= 1 17435
spec 62 1 1614
spec 61 5 17437
refl 14984
law 17439
subst 17436 14984 17434 17438 17440
= 17265 42
refl 17263
law 17443
subst 17442 59 64 1614 17444
subst 17433 17434 14984 17441 17445
subst 17432 17263 14984 17446 17270
intro 17447
gen 17448
mp 17425 17431 17449
gen 17450
mp 67 17422 17451
intro 17452
* 6 208
+ 236 208
= 17454 17455
imp 61 17456
all 17457
+ 17204 0
= 15102 17459
ind 61
= 15106 1
+ 4290 0
= 1 17463
add0 17204
law 17465
refl 17459
law 17467
subst 17464 17459 17204 17466 17468
subst 3090 17204 17459 17469 17241
subst 17462 0 17459 17470 15110
mp 17460 17461 17471
* 183 6
= 17473 1
+ 4034 183
= 17475 1
+ 60 6
+ 69 5
+ 17478 183
= 17479 1
+ 60 5
s 17481
+ 17478 17
s 17483
= 17484 1
+ 17263 1
s 17486
+ 17265 5
s 17488
= 17489 1
+ 17263 208
+ 17265 6
= 17492 16435
refl 17491
law 17494
subst 17493 17263 236 17273 17495
= 1 17492
addS 17263 1
law 17498
subst 17497 17491 17487 17499 17495
subst 17490 17491 17455 17496 17500
= 17484 208
+ 17478 1
+ 1111 5
= 17503 17504
+ 532 1
+ 1315 5
= 17506 17507
all 17508
spec 29 59 1614
spec 17509 1 17510
spec 17505 5 17511
refl 17482
law 17513
subst 17502 17481 17486 17512 17514
subst 17485 17487 17455 17501 17515
addS 60 5
law 17517
subst 17480 17482 17455 17516 17518
= 17475 16439
subst 17520 58 60 1614 15230
subst 17476 17477 17455 17519 17521
mulS 6 1
law 17523
subst 17474 15228 17455 17522 17524
intro 17525
gen 17526
mp 17458 17472 17527
gen 17528
mp 63 17453 17529
intro 17530
* 51 208
= 17532 208
imp 56 17533
all 17534
* 51 0
= 17536 0
ind 56
mul0 51
law 17539
mp 17537 17538 17540
* 51 6
= 17542 1
+ 55 51
+ 248 51
= 17545 1
+ 55 0
s 17547
+ 248 0
s 17549
= 17550 1
s 55
= 249 208
refl 17552
law 17554
subst 17553 55 1 1614 17555
= 17550 208
add0 55
law 17558
refl 17548
law 17560
subst 17557 17547 55 17559 17561
subst 17551 17552 208 17556 17562
addS 55 0
law 17564
subst 17546 17548 208 17563 17565
mulS 51 1
law 17567
subst 17543 17544 208 17566 17568
intro 17569
gen 17570
mp 17535 17541 17571
mp 57 17531 17572
intro 17573
= 10944 1
+ 17204 1
+ 4290 5
= 17577 1
= 17577 13
refl 17576
law 17580
subst 17579 17204 0 17208 17581
subst 17578 2 1 3683 17582
mulS 1 0
law 17584
subst 17575 17576 1 17583 17585
gen 17586
mp 54 17574 17587
intro 17588
* 0 208
= 17590 0
imp 49 17591
all 17592
* 0 0
= 17594 0
ind 49
mul0 0
law 17597
mp 17595 17596 17598
* 0 6
= 17600 1
+ 48 0
+ 3686 0
= 17603 1
add0 48
law 17605
subst 17604 48 0 1614 17606
mulS 0 1
law 17608
subst 17601 17602 0 17607 17609
intro 17610
gen 17611
mp 17593 17599 17612
mp 50 17589 17613
intro 17614
= 128 25
imp 17616 9759
= 143 8
imp 17618 3756
all 17619
spec 40 17 1614
spec 17620 5 17621
spec 17617 1 17622
= 150 1
= 5202 1
spec 14 5 13457
subst 17625 13 8 17626 1614
subst 17624 42 8 17627 5240
mp 36 17623 17628
intro 17629
gen 17630
gen 17631
gen 17632
mp 47 17615 17633
intro 17634
+ 17 208
= 17636 16191
imp 17637 37
imp 38 17638
all 17639
= 4740 13461
imp 17641 119
ind 38
subst 17172 13461 1 13465 1614
subst 1362 4740 1 17644 16451
intro 17645
mp 17642 17643 17646
= 16487 9
inj 25 8
law 17649
+ 127 6
= 17651 1
subst 17652 16191 9 16209 1614
= 1 17651
addS 17 1
law 17655
refl 17636
law 17657
subst 17654 17636 16487 17656 17658
subst 16490 17636 9 17653 17659
mp 17648 17650 17660
mp 36 1614 17661
intro 17662
intro 17663
gen 17664
mp 17640 17647 17665
gen 17666
gen 17667
mp 41 17635 17668
intro 17669
+ 127 18
= 17671 1
+ 5681 5
= 17673 1
+ 5649 1
+ 5771 1
= 17676 11616
spec 10852 17 10853
spec 17677 1 17678
= 17673 13
spec 5238 5 5239
refl 19
law 17682
subst 17680 18 5649 17681 17683
subst 17674 17675 31 17679 17684
= 1 17673
+ 5681 1
= 17687 11615
spec 11639 5 11640
spec 17688 1 17689
subst 17686 19 20 17690 17683
subst 17672 19 31 17685 17691
gen 17692
gen 17693
gen 17694
mp 35 17670 17695
intro 17696
+ 17 13
+ 150 17
= 1 17699
spec 11639 1 11640
spec 10851 5 17701
refl 26
law 17703
subst 17700 26 17698 17702 17704
= 17671 128
refl 20
law 17707
subst 17706 8 13 5671 17708
subst 17672 17698 26 17705 17709
subst 17674 20 26 17710 17690
gen 17711
gen 17712
gen 17713
mp 30 17697 17714
intro 17715
+ 18 208
+ 17 16191
= 17717 17718
imp 21 17719
all 17720
+ 8 0
+ 5 13461
= 17722 17723
ind 21
+ 18 0
= 17726 1
= 18 25
= 1 4740
refl 13461
law 17730
subst 17729 13461 1 13465 17731
refl 8
law 17733
subst 17728 1 13461 17732 17734
add0 8
law 17736
subst 17727 8 17723 17735 17737
mp 17724 17725 17738
+ 5681 6
= 17740 1
s 19
s 17673
= 17743 1
s 20
s 17671
= 17746 1
+ 17 9
+ 127 16204
= 17749 128
refl 17748
law 17751
subst 17750 9 16191 16212 17752
= 1 17749
addS 17 8
law 17755
subst 17754 17748 17745 17756 17752
subst 17747 17748 17718 17753 17757
= 17743 208
refl 17742
law 17760
subst 17759 19 20 1614 17761
subst 17744 17745 17718 17758 17762
addS 18 1
law 17764
subst 17741 17742 17718 17763 17765
intro 17766
gen 17767
mp 17721 17739 17768
gen 17769
gen 17770
mp 24 17716 17771
intro 17772
= 16191 13402
imp 14 17774
all 17775
= 13461 2
ind 14
= 1 5707
refl 2
law 17780
subst 17779 2 1 3683 17781
subst 17170 1 2 17782 13465
mp 17777 17778 17783
s 13
= 1 13405
spec 11 1 1614
spec 10 5 17787
subst 17786 13402 17785 17788 13477
= 16204 208
refl 9
law 17791
subst 17790 8 13 1614 17792
subst 16205 17785 13402 17789 17793
subst 16447 9 13402 17794 16209
intro 17795
gen 17796
mp 17776 17784 17797
gen 17798
mp 16 17773 17799
intro 17800
+ 6 208
s 16191
= 17802 17803
imp 10 17804
all 17805
+ 208 0
= 17807 13462
ind 10
+ 6 0
= 17810 1
subst 16388 1 13461 17732 16410
add0 208
law 17813
subst 17811 208 13462 17812 17814
mp 17808 17809 17815
+ 183 6
= 17817 1
s 7
s 13408
= 17820 1
s 9
s 16204
= 17823 208
refl 17822
law 17825
subst 17824 9 16191 16212 17826
= 17820 208
refl 17819
law 17829
subst 17828 7 9 1614 17830
subst 17821 17822 17803 17827 17831
addS 6 1
law 17833
subst 17818 17819 17803 17832 17834
intro 17835
gen 17836
mp 17806 17816 17837
gen 17838
mp 12 17801 17839
intro 17840
+ 0 208
= 17842 208
imp 3 17843
all 17844
+ 0 0
= 17846 0
ind 3
add0 0
law 17849
mp 17847 17848 17850
+ 0 6
= 17852 1
s 2
s 5707
= 17855 208
refl 17854
law 17857
subst 17856 2 1 1614 17858
addS 0 1
law 17860
subst 17853 17854 208 17859 17861
intro 17862
gen 17863
mp 17845 17851 17864
mp 4 17841 17865"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 12
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 11
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 12 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 6 result11
    (link Peanis.Theory.pa target part11.rest 11 result12
    (link Peanis.Theory.pa target part12.rest 5 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0)))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))) → ((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → (((n3 = (Nat.succ 0)) → False) → (n3 = n0))))) → ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n1)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n1))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n0 * n4) = n3)))) → (∃ n3 : Nat, ((n0 * n3) = n1))))))) :=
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
