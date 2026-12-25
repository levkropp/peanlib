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
* 1 11
s 43
= 4 44
imp 45 7
all 46
imp 47 7
v n2
* 3 44
+ 50 1
= 49 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 48 56
imp 57 7
s 49
+ 59 3
v n8
+ 61 1
= 60 62
imp 63 7
all 64
imp 65 7
s 11
+ 67 3
* 59 27
s 69
= 68 70
imp 71 7
all 72
imp 73 7
* 3 70
+ 75 11
= 5 76
imp 77 7
all 78
imp 79 7
imp 80 7
imp 74 81
imp 82 7
v n10
* 11 84
s 85
+ 86 3
s 59
* 88 27
s 89
= 87 90
imp 91 7
all 92
imp 93 7
* 3 90
+ 95 85
= 5 96
imp 97 7
all 98
imp 99 7
imp 100 7
imp 94 101
imp 102 7
imp 83 103
imp 66 104
all 105
all 106
s 5
+ 108 3
v n6
+ 110 1
s 111
* 112 11
s 113
= 109 114
imp 115 7
all 116
imp 117 7
* 3 114
+ 119 5
= 49 120
imp 121 7
all 122
imp 123 7
imp 124 7
imp 118 125
imp 126 7
imp 127 7
imp 107 128
imp 129 7
imp 130 7
imp 58 131
imp 132 7
imp 133 7
all 134
imp 135 7
imp 136 7
all 137
imp 138 7
v n7
+ 140 1
= 60 141
imp 142 7
all 143
imp 144 7
v n9
* 11 146
s 147
+ 148 3
= 149 90
imp 150 7
all 151
imp 152 7
+ 95 147
= 5 154
imp 155 7
all 156
imp 157 7
imp 158 7
imp 153 159
imp 160 7
imp 83 161
imp 145 162
all 163
all 164
s 27
+ 166 3
+ 13 1
s 168
* 169 11
s 170
= 167 171
imp 172 7
all 173
imp 174 7
* 3 171
+ 176 27
= 49 177
imp 178 7
all 179
imp 180 7
imp 181 7
imp 175 182
imp 183 7
imp 184 7
imp 165 185
imp 186 7
imp 187 7
imp 58 188
imp 189 7
imp 190 7
all 191
imp 192 7
imp 193 7
all 194
imp 195 7
= 11 3
imp 196 197
imp 139 198
all 199
all 200
= 27 49
imp 197 7
imp 202 203
imp 204 7
imp 201 205
imp 42 206
imp 26 207
all 208
all 209
all 210
all 211"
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
= 247 142
imp 1865 89
all 1866
imp 1867 89
= 1 142
imp 1263 1869
imp 455 1870
all 1871
imp 1872 89
imp 1868 1873
imp 1874 89
imp 1363 89
v n10
* 5 1877
s 1878
+ 1879 1
= 1880 288
imp 1881 89
all 1882
imp 1883 89
+ 293 1878
= 142 1885
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
imp 1884 1890
imp 1891 89
imp 281 1892
imp 1167 1893
all 1894
all 1895
imp 1896 1186
imp 1897 89
imp 1898 89
imp 262 1899
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1211 119
imp 1907 1908
all 1909
all 1910
imp 1855 202
imp 1912 89
imp 1911 1913
imp 207 1914
imp 1876 1915
imp 1780 1916
imp 1875 1917
all 1918
all 1919
all 1920
all 1921
+ 5 51
+ 1 51
= 1923 1924
imp 1925 89
imp 1855 1926
imp 1927 89
hyp
mp 1855 1929 1929
= 128 8
imp 1931 1578
all 1932
spec 40 5 1929
spec 1933 1 1934
spec 38 51 1935
mp 1925 1936 1929
mp 119 1930 1937
intro 1938
intro 1939
mp 1925 1929 1929
intro 1941
intro 1942
mp 1927 1929 1943
intro 1944
dne 1945
mp 1925 1940 1946
intro 1947
intro 1930
intro 1949
mp 1927 1929 1950
intro 1951
dne 1952
mp 1855 1948 1953
intro 1954
+ 777 51
= 184 1956
imp 1957 89
all 1958
imp 1959 89
imp 1960 1893
all 1961
all 1962
+ 599 51
s 1964
* 1965 5
s 1966
= 649 1967
imp 1968 89
all 1969
imp 1970 89
* 1 1967
+ 1972 142
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1971 1978
imp 1979 89
imp 1980 89
imp 1963 1981
imp 1982 89
imp 1983 89
imp 262 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
+ 606 51
= 184 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 1102
all 1998
all 1999
+ 282 51
s 2001
* 2002 5
s 2003
= 752 2004
imp 2005 89
all 2006
imp 2007 89
* 1 2004
+ 2009 127
= 17 2010
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
imp 2008 2015
imp 2016 89
imp 2017 89
imp 2000 2018
imp 2019 89
imp 2020 89
imp 262 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 119
imp 1992 2030
all 2031
all 2032
= 1924 0
imp 2034 89
= 1923 0
imp 2036 89
= 1 282
imp 1263 2038
imp 1689 2039
all 2040
imp 2041 89
imp 1845 2042
imp 2043 89
+ 17 51
= 2045 0
imp 2046 89
+ 810 51
= 184 2048
imp 2049 89
all 2050
imp 2051 89
v n11
* 5 2053
s 2054
+ 2055 1
= 2056 288
imp 2057 89
all 2058
imp 2059 89
+ 293 2054
= 142 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2060 2066
imp 2067 89
imp 281 2068
imp 2052 2069
all 2070
all 2071
s 1993
* 2073 5
s 2074
= 649 2075
imp 2076 89
all 2077
imp 2078 89
* 1 2075
+ 2080 142
= 17 2081
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 2079 2086
imp 2087 89
imp 2088 89
imp 2072 2089
imp 2090 89
imp 2091 89
imp 262 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 998 1893
all 2101
all 2102
imp 2103 1033
imp 2104 89
imp 2105 89
imp 262 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 119
imp 2100 2115
all 2116
all 2117
= 142 127
= 2045 1
imp 2120 89
imp 2119 2121
imp 2122 89
imp 2118 2123
imp 207 2124
imp 2047 2125
imp 1875 2126
imp 2044 2127
= 247 599
imp 2129 89
all 2130
imp 2131 89
= 59 606
imp 2133 89
all 2134
imp 2135 89
= 1 599
imp 1263 2137
imp 2136 2138
all 2139
imp 2140 89
imp 2132 2141
imp 2142 89
v n12
* 5 2144
s 2145
+ 2146 1
= 2147 288
imp 2148 89
all 2149
imp 2150 89
+ 293 2145
= 142 2152
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2151 2157
imp 2158 89
imp 281 2159
imp 1167 2160
all 2161
all 2162
imp 2163 1186
imp 2164 89
imp 2165 89
imp 262 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 998 2069
all 2175
all 2176
imp 2177 1033
imp 2178 89
imp 2179 89
imp 262 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 119
imp 2174 2189
all 2190
all 2191
= 282 142
imp 2193 202
imp 2194 89
imp 2192 2195
imp 207 2196
imp 1876 2197
imp 2044 2198
imp 2143 2199
all 2200
= 247 606
imp 2202 89
all 2203
imp 2204 89
= 59 777
imp 2206 89
all 2207
imp 2208 89
= 1 606
imp 1263 2210
imp 2209 2211
all 2212
imp 2213 89
imp 2205 2214
imp 2215 89
v n13
* 5 2217
s 2218
+ 2219 1
= 2220 288
imp 2221 89
all 2222
imp 2223 89
+ 293 2218
= 142 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 281 2232
imp 1167 2233
all 2234
all 2235
imp 2236 1186
imp 2237 89
imp 2238 89
imp 262 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 1908
all 2248
all 2249
= 599 17
imp 2251 202
imp 2252 89
imp 2250 2253
imp 207 2254
imp 1876 2255
imp 1780 2256
imp 2216 2257
all 2258
all 2259
spec 1921 127 1929
spec 2260 17 2261
spec 2201 1923 2262
spec 2128 1924 2263
mp 1875 2264 1929
mp 1780 2265 1929
= 6 0
nz 5
law 2268
= 183 1
+ 51 5
= 1 2045
= 25 42
spec 15 5 1929
spec 2273 51 2274
refl 1923
law 2276
subst 2272 1923 2271 2275 2277
+ 5 0
s 2279
+ 17 0
s 2281
= 2282 208
add0 5
law 2284
refl 2280
law 2286
subst 2283 2279 5 2285 2287
addS 5 0
law 2289
subst 2120 2280 6 2288 2290
subst 2272 1923 6 2291 2277
subst 2270 1923 2271 2275 2292
subst 2270 2271 1923 2278 2293
subst 2270 1923 0 1929 2294
mp 2267 2269 2295
intro 2296
mp 2037 2266 2297
= 208 0
nz 1
law 2300
= 6 1
= 1 1923
spec 15 1 1929
spec 14 51 2304
refl 1924
law 2306
subst 2303 1924 319 2305 2307
= 1923 1
+ 1 0
s 2310
= 2280 208
add0 1
law 2313
refl 2311
law 2315
subst 2312 2310 1 2314 2316
addS 1 0
law 2318
subst 2309 2311 208 2317 2319
subst 2303 1924 208 2320 2307
subst 2302 1924 319 2305 2321
subst 2302 319 1924 2308 2322
subst 2302 1924 0 1929 2323
mp 2299 2301 2324
intro 2325
mp 2035 2298 2326
mp 2033 2327 1929
mp 1928 1955 2328
intro 2329
intro 2330
intro 2331
gen 2332
gen 2333
gen 2334
gen 2335
intro 2336
imp 1211 89
all 2338
imp 770 1893
all 2340
all 2341
imp 2342 864
imp 2343 89
imp 2344 89
imp 262 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
spec 922 127 1929
spec 2356 5 2357
imp 37 89
imp 2119 2359
imp 2360 89
imp 1855 89
imp 2193 2362
imp 2363 89
mp 2193 1929 1929
= 184 810
imp 2366 89
all 2367
imp 2368 89
imp 2369 2069
all 2370
all 2371
+ 650 1
s 606
* 2374 5
s 2375
= 2373 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 282
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
imp 2389 89
imp 2372 2390
imp 2391 89
imp 2392 89
imp 262 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 1167 2069
all 2402
all 2403
= 752 1172
imp 2405 89
all 2406
imp 2407 89
+ 1177 127
= 17 2409
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2408 2414
imp 2415 89
imp 2416 89
imp 2404 2417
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
imp 1579 2119
imp 2428 2429
imp 2401 2430
imp 2205 2431
= 247 777
imp 2433 89
all 2434
imp 2435 89
= 184 1877
imp 2437 89
all 2438
imp 2439 89
imp 2440 2160
all 2441
all 2442
s 777
* 2444 5
s 2445
= 649 2446
imp 2447 89
all 2448
imp 2449 89
* 1 2446
+ 2451 142
= 17 2452
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
imp 2450 2457
imp 2458 89
imp 2459 89
imp 2443 2460
imp 2461 89
imp 2462 89
imp 262 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2369 2160
all 2472
all 2473
= 752 2376
imp 2475 89
all 2476
imp 2477 89
+ 2381 127
= 17 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2478 2484
imp 2485 89
imp 2486 89
imp 2474 2487
imp 2488 89
imp 2489 89
imp 262 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 119 2193
imp 2498 2499
imp 2471 2500
imp 2436 2501
all 2502
= 247 810
imp 2504 89
all 2505
imp 2506 89
= 184 2053
imp 2508 89
all 2509
imp 2510 89
imp 2511 2233
all 2512
all 2513
s 810
* 2515 5
s 2516
= 649 2517
imp 2518 89
all 2519
imp 2520 89
* 1 2517
+ 2522 142
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2521 2528
imp 2529 89
imp 2530 89
imp 2514 2531
imp 2532 89
imp 2533 89
imp 262 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 998 2233
all 2543
all 2544
imp 2545 1033
imp 2546 89
imp 2547 89
imp 262 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 119 2251
imp 2556 2557
imp 2542 2558
imp 2507 2559
all 2560
all 2561
= 247 1877
imp 2563 89
all 2564
imp 2565 89
v n14
* 5 2567
s 2568
+ 2569 1
= 2570 288
imp 2571 89
all 2572
imp 2573 89
+ 293 2568
= 142 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2574 2580
imp 2581 89
imp 281 2582
imp 1167 2583
all 2584
all 2585
imp 2586 1186
imp 2587 89
imp 2588 89
imp 262 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 998 2583
all 2598
all 2599
imp 2600 1033
imp 2601 89
imp 2602 89
imp 262 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
all 2609
imp 2610 89
imp 2611 1856
imp 2597 2612
imp 2566 2613
all 2614
all 2615
all 2616
spec 1863 282 1929
spec 2617 127 2618
spec 2562 17 2619
spec 2503 5 2620
spec 2432 1 2621
mp 2132 1929 1929
intro 2623
intro 2624
mp 2142 1929 2625
intro 2626
dne 2627
mp 2132 2622 2628
mp 1907 2629 1929
imp 1167 302
all 2631
all 2632
imp 2633 1186
imp 2634 89
imp 2635 89
imp 262 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
refl 282
law 2645
subst 2137 282 142 1929 2646
subst 2644 142 282 2647 1929
mp 2114 2630 2648
imp 1896 2417
imp 2650 89
imp 2651 89
imp 262 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 1579
imp 2401 2661
imp 2372 2487
imp 2663 89
imp 2664 89
imp 262 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 119
imp 2471 2674
all 2675
spec 2676 5 1929
spec 2662 1 2677
mp 1907 2678 1929
mp 1211 2679 1929
mp 119 2649 2680
mp 1855 2365 2681
intro 2682
intro 2683
* 599 1
= 2685 5
imp 2686 89
all 2687
imp 2688 89
= 2685 282
imp 2690 89
all 2691
imp 2692 89
imp 2693 2193
imp 2193 2693
imp 2695 89
imp 2694 2696
* 606 1
= 2698 5
imp 2699 89
all 2700
imp 2701 89
= 599 1
imp 2702 2703
imp 2703 2702
imp 2705 89
imp 2704 2706
imp 2707 89
imp 1281 2708
imp 2216 2709
spec 1289 282 1929
spec 2710 142 2711
mp 2143 2712 1929
mp 2044 2713 1929
mp 2694 1929 1929
intro 2715
intro 2716
mp 2697 2714 2717
intro 2718
dne 2719
= 2698 599
imp 2721 89
all 2722
imp 2723 89
imp 2702 2724
imp 2660 2725
imp 770 2069
all 2727
all 2728
imp 2729 864
imp 2730 89
imp 2731 89
imp 262 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
all 2738
imp 2739 89
* 777 1
= 2741 5
imp 2742 89
all 2743
imp 2744 89
= 2741 606
imp 2746 89
all 2747
imp 2748 89
imp 2745 2749
imp 2740 2750
all 2751
* 810 1
= 2753 5
imp 2754 89
all 2755
imp 2756 89
= 2753 127
imp 2758 89
all 2759
imp 2760 89
imp 2757 2761
imp 875 2762
all 2763
all 2764
imp 2216 2765
spec 1801 282 1929
spec 2766 142 2767
mp 2143 2768 1929
spec 2752 17 2769
spec 2726 1 2770
mp 1211 2771 1929
mp 2689 2772 1929
mp 2693 2720 2773
intro 2774
imp 1227 1893
all 2776
all 2777
+ 2444 1
= 2779 1232
imp 2780 89
all 2781
imp 2782 89
+ 1237 777
= 17 2784
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2783 2789
imp 2790 89
imp 2791 89
imp 2778 2792
imp 2793 89
imp 2794 89
imp 262 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 1227 2069
all 2804
all 2805
+ 2515 1
= 2807 1232
imp 2808 89
all 2809
imp 2810 89
+ 1237 810
= 17 2812
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 2811 2817
imp 2818 89
imp 2819 89
imp 2806 2820
imp 2821 89
imp 2822 89
imp 262 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 2673 2702
imp 2831 2832
imp 1832 2833
= 319 599
imp 2835 89
all 2836
imp 2837 89
imp 1227 2160
all 2839
all 2840
= 649 1232
imp 2842 89
all 2843
imp 2844 89
+ 1237 142
= 17 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2845 2851
imp 2852 89
imp 2853 89
imp 2841 2854
imp 2855 89
imp 2856 89
imp 262 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
= 752 2446
imp 2866 89
all 2867
imp 2868 89
+ 2451 127
= 17 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2869 2875
imp 2876 89
imp 2877 89
imp 2443 2878
imp 2879 89
imp 2880 89
imp 262 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 1215
imp 2865 2890
imp 2838 2891
all 2892
imp 1227 2233
all 2894
all 2895
imp 2896 2854
imp 2897 89
imp 2898 89
imp 262 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2556 1215
imp 2907 2908
imp 580 2909
all 2910
all 2911
imp 2611 1215
imp 2597 2913
imp 147 2914
all 2915
all 2916
all 2917
spec 1222 282 1929
spec 2918 51 2919
spec 2912 127 2920
spec 2893 282 2921
spec 2834 5 2922
= 0 127
imp 2924 89
= 2 142
imp 2926 89
all 2927
imp 2928 89
= 0 1
imp 2930 89
imp 2931 332
imp 112 2932
spec 225 0 1929
spec 2933 127 2934
spec 112 127 1929
mp 2929 2935 2936
refl 0
law 2938
subst 206 0 127 1929 2939
mp 1616 1929 2940
intro 2941
mp 2925 2937 2942
mp 447 2923 2943
spec 1257 282 1929
mp 2803 2944 2945
mp 1907 2946 1929
subst 2702 5 1 2680 2947
mp 2689 2775 2948
mp 2193 2684 2949
mp 2364 1929 2950
intro 2951
gen 2952
mp 2339 2358 2953
intro 2954
dne 2955
mp 2361 1929 2956
intro 2957
gen 2958
mp 2339 2358 2959
intro 2960
dne 2961
intro 2962
intro 2963
intro 2964
intro 2965
intro 2966
gen 2967
gen 2968
gen 2969
gen 2970
mp 1922 2337 2971
intro 2972
= 128 142
imp 2974 89
all 2975
imp 2976 89
+ 282 1
= 2978 5
imp 2979 89
all 2980
imp 2981 89
= 8 282
imp 2983 89
all 2984
imp 2985 89
= 142 1
imp 2986 2987
imp 2982 2988
spec 229 127 1929
spec 2989 17 2990
= 752 142
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
= 649 5
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 3001 451
spec 1805 17 1929
spec 3002 127 3003
spec 196 1 1929
imp 136 201
imp 827 3006
= 752 17
imp 3008 89
all 3009
imp 3010 89
= 752 5
imp 3012 89
all 3013
imp 3014 89
imp 123 3015
imp 3011 3016
all 3017
spec 140 208 1929
spec 3018 5 3019
spec 3007 1 3020
= 649 282
imp 3022 89
all 3023
imp 3024 89
imp 2369 1893
all 3026
all 3027
imp 3028 2487
imp 3029 89
imp 3030 89
imp 262 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 201
imp 1907 3040
imp 3025 3041
imp 2132 3042
= 2373 599
imp 3044 89
all 3045
imp 3046 89
= 649 2376
imp 3048 89
all 3049
imp 3050 89
+ 2381 142
= 17 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3051 3057
imp 3058 89
imp 3059 89
imp 2372 3060
imp 3061 89
imp 3062 89
imp 262 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 2440 2069
all 3072
all 3073
imp 3074 2878
imp 3075 89
imp 3076 89
imp 262 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 201
imp 3071 3086
imp 3047 3087
imp 2205 3088
all 3089
+ 876 1
= 3091 127
imp 3092 89
all 3093
imp 3094 89
imp 998 2160
all 3096
all 3097
imp 3098 1033
imp 3099 89
imp 3100 89
imp 262 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 3106 89
all 3107
imp 3108 89
imp 3109 201
imp 2471 3110
imp 3095 3111
imp 2436 3112
all 3113
all 3114
imp 2556 201
imp 2247 3116
imp 1810 3117
imp 2507 3118
all 3119
all 3120
all 3121
spec 1853 142 1929
spec 3122 17 3123
spec 3115 127 3124
spec 3090 1 3125
spec 3043 5 3126
mp 1845 3127 1929
mp 2995 3128 1929
mp 1211 3129 1929
mp 1197 3130 1929
mp 466 3021 3131
imp 1579 136
spec 125 5 1929
spec 3133 1 3134
mp 119 3135 1929
mp 123 3132 3136
mp 195 3005 3137
intro 3138
mp 2996 3004 3139
mp 147 2991 3140
imp 1810 89
= 2373 5
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3147 2986
spec 1805 127 1929
spec 3148 17 3149
= 184 17
imp 3151 89
all 3152
imp 3153 89
spec 196 5 1929
= 649 17
imp 3156 89
all 3157
imp 3158 89
imp 123 3000
imp 3159 3160
all 3161
spec 140 6 1929
spec 3162 1 3163
spec 3017 5 3164
= 2373 142
imp 3166 89
all 3167
imp 3168 89
imp 3028 2390
imp 3170 89
imp 3171 89
imp 262 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 2660 3015
imp 3180 3181
imp 3169 3182
imp 2132 3183
= 3091 282
imp 3185 89
all 3186
imp 3187 89
imp 3074 2460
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
imp 2673 201
imp 3199 3200
imp 3188 3201
imp 2205 3202
all 3203
+ 2374 1
= 3205 127
imp 3206 89
all 3207
imp 3208 89
imp 2511 2160
all 3210
all 3211
imp 3212 2531
imp 3213 89
imp 3214 89
imp 262 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3223 3110
imp 3209 3224
imp 2436 3225
all 3226
all 3227
spec 3122 127 3123
spec 3228 17 3229
spec 3204 5 3230
spec 3184 1 3231
mp 1845 3232 1929
mp 1810 3233 1929
mp 1197 3234 1929
mp 1211 3235 1929
mp 201 3165 3236
spec 125 1 1929
spec 124 5 3238
refl 5
law 3240
subst 1264 5 1 1929 3241
mp 1275 3239 3242
mp 219 3237 3243
mp 3154 3155 3244
intro 3245
mp 3142 3150 3246
mp 2977 3141 3247
intro 3248
intro 3249
intro 3250
intro 3251
gen 3252
gen 3253
gen 3254
gen 3255
gen 3256
mp 1864 2973 3257
intro 3258
+ 1699 1
= 3260 5
imp 3261 89
all 3262
imp 3263 89
= 184 1699
imp 3265 89
all 3266
imp 3267 89
* 127 599
= 752 3269
imp 3270 89
all 3271
imp 3272 89
+ 3269 1
= 3274 5
imp 3275 89
all 3276
imp 3277 89
imp 3278 3015
imp 3273 3279
* 5 142
spec 3162 3281 3163
spec 3280 1 3282
* 51 17
s 3284
+ 3285 1
= 3286 1699
imp 3287 89
all 3288
imp 3289 89
= 184 3285
imp 3291 89
all 3292
imp 3293 89
* 51 127
s 3295
= 752 3296
imp 3297 89
all 3298
imp 3299 89
+ 3296 1
= 3301 5
imp 3302 89
all 3303
imp 3304 89
imp 3305 3015
imp 3300 3306
spec 3162 249 3163
spec 3307 3281 3308
= 6 249
imp 2270 3015
spec 125 6 1929
spec 3311 249 3312
= 1 3285
= 3285 1
= 3285 208
spec 56 5 1929
refl 249
law 3318
subst 3316 248 5 3317 3319
subst 3315 6 1923 2292 3320
subst 3315 1923 2271 2275 3321
subst 3314 249 2271 3322 3319
subst 2270 2271 249 3323 2293
mp 3310 3313 3324
mp 3294 3309 3325
* 282 17
+ 3327 1
= 3328 1699
imp 3329 89
all 3330
imp 3331 89
= 3286 3327
imp 3333 89
all 3334
imp 3335 89
* 599 127
= 3301 3337
imp 3338 89
all 3339
imp 3340 89
+ 3337 1
= 3342 5
imp 3343 89
all 3344
imp 3345 89
imp 3346 3305
imp 3341 3347
* 51 142
s 3349
+ 3350 1
= 3351 17
imp 3352 89
all 3353
imp 3354 89
= 3351 5
imp 3356 89
all 3357
imp 3358 89
imp 123 3359
imp 3355 3360
all 3361
spec 140 249 1929
spec 3362 1467 3363
spec 3348 3281 3364
= 25 17
imp 3366 89
all 3367
imp 3368 89
* 599 5
= 3301 3370
imp 3371 89
all 3372
imp 3373 89
imp 136 3374
imp 580 3375
imp 2132 3376
* 606 5
= 3286 3378
imp 3379 89
all 3380
imp 3381 89
imp 123 3382
imp 328 3383
imp 2205 3384
all 3385
= 3286 163
imp 3387 89
all 3388
imp 3389 89
imp 123 3390
imp 328 3391
imp 1774 3392
all 3393
all 3394
spec 1822 51 1929
spec 3395 142 3396
spec 3386 5 3397
spec 3377 5 3398
mp 1845 3399 1929
imp 3039 332
imp 2740 332
all 3402
spec 1827 142 1929
= 319 246
imp 3405 89
all 3406
imp 3407 89
imp 1274 332
imp 3408 3409
imp 123 332
imp 328 3411
all 3412
spec 140 51 1929
spec 3413 246 3414
spec 3410 142 3415
spec 117 51 1929
mp 3408 3416 3417
mp 1845 3418 1929
mp 1832 3404 3419
spec 3403 127 3420
spec 3401 5 3421
mp 1197 3422 1929
mp 328 3400 3423
spec 107 5 1929
mp 3369 3424 3425
mp 3336 3365 3426
= 1467 3281
= 3327 1
imp 3429 3346
spec 125 1467 1929
spec 3430 3281 3431
* 1 282
= 1436 3433
spec 66 142 1929
spec 3434 5 3435
mp 3428 3432 3436
mp 3332 3427 3437
mp 3290 3326 3438
mp 3268 3283 3439
= 184 2444
imp 3441 89
all 3442
imp 3443 89
imp 3444 1102
all 3445
all 3446
* 142 606
s 3448
+ 3449 1
s 876
* 3451 5
s 3452
= 3450 3453
imp 3454 89
all 3455
imp 3456 89
* 1 3453
+ 3458 3448
= 17 3459
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
imp 3457 3464
imp 3465 89
imp 3466 89
imp 3447 3467
imp 3468 89
imp 3469 89
imp 262 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
= 184 2515
imp 3479 89
all 3480
imp 3481 89
imp 3482 1893
all 3483
all 3484
* 282 777
s 3486
+ 3487 1
s 2374
* 3489 5
s 3490
= 3488 3491
imp 3492 89
all 3493
imp 3494 89
* 1 3491
+ 3496 3486
= 17 3497
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
imp 3495 3502
imp 3503 89
imp 3504 89
imp 3485 3505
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
imp 2660 3278
imp 3516 3517
imp 3169 3518
imp 2838 3519
= 319 606
imp 3521 89
all 3522
imp 3523 89
s 1877
= 184 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 2069
all 3530
all 3531
s 2444
* 3533 5
s 3534
= 649 3535
imp 3536 89
all 3537
imp 3538 89
* 1 3535
+ 3540 142
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3539 3546
imp 3547 89
imp 3548 89
imp 3532 3549
imp 3550 89
imp 3551 89
imp 262 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 2673 123
imp 3560 3561
imp 3188 3562
imp 3524 3563
all 3564
= 319 777
imp 3566 89
all 3567
imp 3568 89
s 2053
= 184 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 2160
all 3575
all 3576
s 2515
* 3578 5
s 3579
= 649 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 142
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
imp 3593 89
imp 3577 3594
imp 3595 89
imp 3596 89
imp 262 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3109 123
imp 3605 3606
imp 3209 3607
imp 3569 3608
all 3609
all 3610
= 319 810
imp 3612 89
all 3613
imp 3614 89
imp 2556 123
imp 2247 3616
imp 147 3617
imp 3615 3618
all 3619
all 3620
all 3621
spec 1840 142 1929
spec 3622 386 3623
spec 3611 17 3624
spec 3565 3281 3625
spec 3520 1 3626
mp 1832 3627 3419
mp 1810 3628 1929
* 127 777
s 3630
+ 3631 1
= 3632 3491
imp 3633 89
all 3634
imp 3635 89
+ 3496 3630
= 17 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3636 3642
imp 3643 89
imp 3644 89
imp 3485 3645
imp 3646 89
imp 3647 89
imp 262 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3039 3656
imp 880 2069
all 3658
all 3659
* 127 810
s 3661
+ 3662 1
= 3663 889
imp 3664 89
all 3665
imp 3666 89
+ 894 3661
= 17 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3667 3673
imp 3674 89
imp 3675 89
imp 3660 3676
imp 3677 89
imp 3678 89
imp 262 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 2740 3687
all 3688
spec 917 142 1929
spec 3689 127 3690
spec 3657 5 3691
mp 1197 3692 1929
mp 3478 3629 3693
mp 1211 3694 1929
mp 3264 3440 3695
intro 3696
intro 3697
intro 3698
intro 3699
gen 3700
gen 3701
gen 3702
gen 3703
gen 3704
mp 1854 3259 3705
intro 3706
imp 207 136
imp 1411 3708
spec 1293 5 1929
spec 3709 1 3710
= 2978 142
imp 3712 89
all 3713
imp 3714 89
imp 2660 1411
imp 3180 3716
imp 3715 3717
+ 599 1
= 3719 282
imp 3720 89
all 3721
imp 3722 89
imp 2673 1215
imp 3199 3724
imp 3723 3725
all 3726
+ 606 1
= 3728 127
imp 3729 89
all 3730
imp 3731 89
imp 3109 1215
imp 3223 3733
imp 3732 3734
all 3735
all 3736
imp 2247 2908
imp 147 3738
all 3739
all 3740
all 3741
spec 1222 142 1929
spec 3742 127 3743
spec 3737 17 3744
spec 3727 5 3745
spec 3718 1 3746
mp 147 3747 1929
mp 1197 3748 1929
mp 1211 3749 1929
mp 1215 3711 3750
imp 332 2931
spec 204 0 1929
spec 3752 1 3753
imp 2660 332
mp 1832 3404 1929
spec 3403 17 3756
spec 3755 1 3757
mp 1211 3758 1929
mp 332 3754 3759
refl 1
law 3761
subst 1275 1 0 1929 3762
mp 2930 3760 3763
intro 3764
mp 207 3751 3765
intro 3766
intro 3767
intro 3768
intro 3769
gen 3770
gen 3771
gen 3772
gen 3773
gen 3774
mp 1841 3707 3775
intro 3776
imp 994 332
all 3778
imp 1825 3779
all 3780
imp 966 332
all 3782
ind 1825
imp 266 860
all 3785
all 3786
imp 3787 955
imp 3788 89
imp 3789 89
imp 262 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 967
spec 969 5 1929
spec 3799 1 3800
mp 966 3801 1929
subst 1275 1 51 3802 3762
spec 107 51 1929
subst 332 51 1 3803 3804
intro 3805
gen 3806
mp 3783 3784 3807
= 184 2374
imp 3809 89
all 3810
imp 3811 89
imp 3812 1014
all 3813
all 3814
s 650
* 3816 5
s 3817
= 752 3818
imp 3819 89
all 3820
imp 3821 89
* 1 3818
+ 3823 127
= 17 3824
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
imp 3822 3829
imp 3830 89
imp 3831 89
imp 3815 3832
imp 3833 89
imp 3834 89
imp 262 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 1170 2417
imp 3844 89
imp 3845 89
imp 262 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
* 1 142
= 5 3855
imp 3856 89
imp 3854 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3843 3862
imp 880 1102
all 3864
all 3865
imp 3866 983
imp 3867 89
imp 3868 89
imp 262 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
= 5 3433
imp 3878 89
imp 2114 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3877 3884
all 3885
spec 1055 17 1929
spec 3886 5 3887
spec 3863 1 3888
mp 994 3889 1929
mp 1046 1929 1929
intro 3891
intro 3892
mp 1048 1929 3893
intro 3894
dne 3895
subst 1264 5 1045 3896 3241
spec 339 1 1929
spec 338 127 3898
imp 3854 332
spec 3900 1 1929
mp 1044 1929 1929
intro 3902
intro 3903
mp 1048 1929 3904
intro 3905
dne 3906
mp 1044 3901 3907
mp 332 3899 3908
mp 447 3909 1929
subst 332 1045 5 3897 3910
mp 328 1929 3911
intro 3912
gen 3913
mp 1051 3890 3914
intro 3915
dne 3916
intro 3917
gen 3918
intro 3919
gen 3920
mp 3781 3808 3921
intro 3922
gen 3923
mp 1828 3777 3924
intro 3925
* 648 17
+ 3927 1
= 3928 163
imp 3929 89
all 3930
imp 3931 89
= 1812 3927
imp 3933 89
all 3934
imp 3935 89
* 650 127
= 1127 3937
imp 3938 89
all 3939
imp 3940 89
+ 3937 1
= 3942 5
imp 3943 89
all 3944
imp 3945 89
= 1127 5
imp 3947 89
all 3948
imp 3949 89
imp 3946 3950
imp 3941 3951
* 599 142
s 3953
+ 3954 1
= 3955 17
imp 3956 89
all 3957
imp 3958 89
= 3955 5
imp 3960 89
all 3961
imp 3962 89
imp 123 3963
imp 3959 3964
all 3965
* 386 5
s 163
spec 140 3968 1929
spec 3966 3967 3969
spec 3952 70 3970
+ 161 51
+ 3972 1
= 3973 3927
imp 3974 89
all 3975
imp 3976 89
= 1812 3972
imp 3978 89
all 3979
imp 3980 89
+ 1125 51
= 1127 3982
imp 3983 89
all 3984
imp 3985 89
+ 3982 1
= 3987 5
imp 3988 89
all 3989
imp 3990 89
imp 3991 3950
imp 3986 3992
+ 163 51
spec 3966 3994 3969
spec 3993 3967 3995
= 3968 3994
= 1811 1
imp 3998 3950
spec 125 3968 1929
spec 3999 3994 4000
* 5 127
+ 51 4002
= 1 3972
= 3972 1
+ 4002 51
+ 1704 1
+ 1 1704
= 4007 4008
spec 15 4002 1929
spec 4009 51 4010
= 3972 1924
= 1469 3855
spec 66 127 1929
spec 4013 5 4014
refl 3994
law 4016
subst 4012 163 4002 4015 4017
subst 4005 4006 4003 4011 4018
subst 4004 3994 4003 4019 4017
s 4002
+ 1704 51
= 1 4022
= 4022 1
+ 4002 0
s 4025
+ 1704 0
s 4027
= 4028 208
add0 4002
law 4030
refl 4026
law 4032
subst 4029 4025 4002 4031 4033
addS 4002 0
law 4035
subst 4024 4026 4021 4034 4036
refl 4006
law 4038
subst 4023 4006 4021 4037 4039
= 1811 208
refl 3968
law 4042
subst 4041 163 4002 4015 4043
subst 3998 4021 4006 4040 4044
subst 3998 4006 4003 4011 4045
subst 3998 4003 3994 4020 4046
mp 3997 4001 4047
mp 3981 3996 4048
+ 161 17
+ 4050 1
= 4051 3927
imp 4052 89
all 4053
imp 4054 89
= 3973 4050
imp 4056 89
all 4057
imp 4058 89
+ 1125 127
= 3987 4060
imp 4061 89
all 4062
imp 4063 89
+ 4060 1
= 4065 5
imp 4066 89
all 4067
imp 4068 89
imp 4069 3991
imp 4064 4070
+ 3953 51
+ 4072 1
= 4073 17
imp 4074 89
all 4075
imp 4076 89
= 4073 5
imp 4078 89
all 4079
imp 4080 89
imp 123 4081
imp 4077 4082
all 4083
+ 163 5
spec 140 3994 1929
spec 4084 4085 4086
spec 4071 3967 4087
= 162 161
imp 4089 89
all 4090
imp 4091 89
+ 1125 1
= 4093 1125
imp 4094 89
all 4095
imp 4096 89
+ 1125 5
= 3987 4098
imp 4099 89
all 4100
imp 4101 89
imp 332 4102
imp 4097 4103
+ 3953 1
= 4105 3953
imp 4106 89
all 4107
imp 4108 89
+ 3953 17
+ 4110 1
+ 3953 5
= 4111 4112
imp 4113 89
all 4114
imp 4115 89
imp 123 4116
imp 4109 4117
all 4118
* 606 282
+ 4120 1
= 4121 127
imp 4122 89
all 4123
imp 4124 89
+ 4120 17
+ 4126 1
= 4127 150
imp 4128 89
all 4129
imp 4130 89
imp 123 4131
imp 4125 4132
all 4133
all 4134
spec 159 163 1929
spec 4135 163 4136
spec 4119 51 4137
spec 4104 5 4138
spec 107 163 1929
mp 4092 4139 4140
mp 328 4141 1929
mp 4059 4088 4142
= 4085 3967
= 4050 1
imp 4145 4069
spec 125 4085 1929
spec 4146 3967 4147
+ 5 4002
= 1 3927
= 3927 1
+ 51 127
* 4152 5
+ 51 142
* 4154 17
= 4155 1
+ 248 163
+ 3284 161
= 4158 1
+ 5 163
+ 17 161
= 4161 25
refl 4160
law 4163
subst 4162 163 4002 4015 4164
+ 1 161
= 4158 4166
refl 4157
law 4168
subst 4167 248 5 3317 4169
subst 4159 4160 4149 4165 4170
* 4154 1
+ 55 1469
= 4172 4173
* 2271 1
+ 55 59
= 4175 4176
all 4177
spec 80 51 1929
spec 4178 127 4179
spec 4174 5 4180
subst 4156 4157 4149 4171 4181
* 1 17
= 3927 4183
= 648 1
+ 127 51
+ 1 142
= 143 4187
spec 15 127 1929
spec 4188 51 4189
+ 142 51
= 1 4191
= 4191 1
+ 127 0
s 4194
+ 142 0
s 4196
= 4197 208
add0 127
law 4199
refl 4195
law 4201
subst 4198 4194 127 4200 4202
addS 127 0
law 4204
subst 4193 4195 386 4203 4205
refl 4186
law 4207
subst 4192 4186 386 4206 4208
subst 4185 4186 4152 4190 4209
refl 3967
law 4211
subst 4184 386 4152 4210 4212
subst 4151 4153 4149 4182 4213
subst 4150 3967 4149 4214 4212
+ 4002 5
spec 4009 5 4010
= 4050 42
refl 4085
law 4219
subst 4218 163 4002 4015 4220
subst 4145 4216 4149 4217 4221
subst 4145 4149 3967 4215 4222
mp 4144 4148 4223
mp 4055 4143 4224
mp 3977 4049 4225
mp 3936 3971 4226
= 3942 1467
imp 4228 89
all 4229
imp 4230 89
imp 136 4231
imp 3169 4232
* 876 17
+ 4234 1
= 4235 1434
imp 4236 89
all 4237
imp 4238 89
imp 123 4239
imp 3188 4240
all 4241
* 2374 17
+ 4243 1
= 4244 163
imp 4245 89
all 4246
imp 4247 89
imp 123 4248
imp 3209 4249
all 4250
all 4251
spec 172 386 1929
spec 4252 17 4253
spec 4242 5 4254
spec 4233 1 4255
mp 1810 4256 1929
mp 123 4257 1929
mp 3932 4227 4258
intro 4259
intro 4260
intro 4261
gen 4262
gen 4263
gen 4264
gen 4265
mp 1823 3926 4266
intro 4267
imp 219 89
spec 646 1 1929
spec 645 5 4270
mp 4269 4271 1929
mp 201 1929 4272
intro 4273
dne 4274
intro 4275
gen 4276
gen 4277
mp 1806 4268 4278
intro 4279
imp 994 1796
all 4281
imp 1798 4282
all 4283
imp 1411 345
imp 966 4285
all 4286
ind 1798
= 341 51
imp 4289 89
all 4290
imp 4291 89
spec 1312 17 1929
mp 1780 4293 1929
subst 1795 1 51 3802 1929
mp 4292 4294 4295
intro 4296
dne 4297
intro 4298
intro 4299
gen 4300
mp 4287 4288 4301
= 1436 142
imp 4303 89
all 4304
imp 4305 89
= 1436 5
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
= 1436 3281
imp 4312 89
all 4313
imp 4314 89
imp 4311 4306
imp 4315 4316
imp 4316 4315
imp 4318 89
imp 4317 4319
= 2685 69
imp 4321 89
all 4322
imp 4323 89
= 2685 17
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
imp 4329 2689
imp 4324 4330
imp 4330 4324
imp 4332 89
imp 4331 4333
imp 4334 89
imp 2143 4335
= 2698 69
imp 4337 89
all 4338
imp 4339 89
= 2698 17
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4345 2702
imp 4340 4346
imp 4346 4340
imp 4348 89
imp 4347 4349
imp 4350 89
imp 2216 4351
all 4352
spec 1790 142 1929
spec 4353 1 4354
spec 4336 127 4355
mp 2044 4356 1929
mp 4317 1929 1929
intro 4358
intro 4359
mp 4320 4357 4360
intro 4361
dne 4362
subst 2689 5 1045 1929 1929
mp 4315 4363 4364
mp 4311 4365 1929
mp 4306 1929 4366
intro 4367
imp 2689 2693
imp 3854 4369
spec 4370 1 1929
mp 1044 4371 1929
mp 4310 4372 1929
mp 4306 1929 4373
intro 4374
mp 4311 4368 4375
intro 4376
dne 4377
intro 4378
mp 1046 4379 3896
intro 4380
mp 1044 4381 3907
intro 4382
mp 1049 4383 1929
mp 4306 1929 4384
intro 4385
gen 4386
mp 1051 3890 4387
intro 4388
dne 4389
intro 4390
intro 4391
gen 4392
intro 4393
gen 4394
mp 4284 4302 4395
intro 4396
gen 4397
gen 4398
mp 1802 4280 4399
intro 4400
imp 349 1411
imp 1411 349
imp 4403 89
imp 4402 4404
imp 584 1743
all 4406
imp 455 967
imp 371 4408
all 4409
= 59 161
imp 4411 89
all 4412
imp 4413 89
imp 4414 371
imp 371 4414
imp 4416 89
imp 4415 4417
imp 4418 89
imp 4410 4419
all 4420
spec 1769 5 1929
spec 4421 1 4422
spec 1767 17 4423
mp 1872 1929 1929
intro 4425
intro 4426
mp 1874 1929 4427
intro 4428
dne 4429
spec 1871 1 4430
mp 584 4431 1929
mp 1263 4432 1929
subst 584 1 127 4433 1929
mp 1494 1929 4434
intro 4435
dne 4436
intro 4437
intro 4438
gen 4439
mp 4407 4424 4440
mp 4402 1929 1929
intro 4442
intro 4443
mp 4405 4441 4444
intro 4445
dne 4446
mp 349 4447 1929
intro 4448
intro 4449
mp 1783 1929 4450
= 1 69
= 70 4183
spec 66 5 1929
spec 4453 1 4454
refl 59
law 4456
subst 4452 59 64 4455 4457
= 1469 17
imp 4459 89
all 4460
imp 4461 89
= 1469 69
imp 4463 89
all 4464
imp 4465 89
imp 4462 4466
= 1436 17
imp 4468 89
all 4469
imp 4470 89
= 1436 69
imp 4472 89
all 4473
imp 4474 89
imp 4471 4475
all 4476
spec 352 17 1929
spec 4477 1 4478
spec 4467 5 4479
mp 1781 1929 1929
mp 1411 4480 4481
subst 1795 64 59 4458 4482
mp 349 1929 4483
intro 4484
= 1469 163
imp 4486 89
all 4487
imp 4488 89
imp 1494 4489
spec 4477 5 4478
spec 4490 1 4491
mp 345 4492 1929
mp 349 1929 4493
intro 4494
mp 1781 4485 4495
intro 4496
dne 4497
intro 4498
mp 1784 4451 4499
intro 4500
intro 4501
gen 4502
gen 4503
gen 4504
mp 1791 4401 4505
intro 4506
imp 1713 371
imp 371 1713
imp 4509 89
imp 4508 4510
* 127 142
= 59 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 503
imp 503 4516
imp 4518 89
imp 4517 4519
imp 4520 89
imp 4410 4521
imp 4414 584
imp 584 4414
imp 4524 89
imp 4523 4525
imp 4526 89
imp 1745 4527
all 4528
spec 1757 5 1929
spec 4529 17 4530
spec 4522 1 4531
mp 1761 4532 1929
mp 4508 1929 1929
intro 4534
intro 4535
mp 4511 4533 4536
intro 4537
dne 4538
* 5 17
= 341 1045
spec 66 17 1929
spec 4541 5 4542
subst 1215 69 4540 4543 1929
mp 1713 4539 4544
intro 4545
mp 1762 1929 4546
= 1 436
refl 69
law 4549
subst 4548 69 4540 4543 4550
= 70 127
imp 4552 89
all 4553
imp 4554 89
= 70 163
imp 4556 89
all 4557
imp 4558 89
imp 4555 4559
spec 352 1 1929
spec 351 5 4561
spec 4560 17 4562
mp 371 4563 1929
subst 1215 4540 69 4551 4564
intro 4565
mp 1763 4547 4566
intro 4567
intro 4568
gen 4569
gen 4570
gen 4571
mp 1770 4507 4572
intro 4573
* 17 51
spec 53 17 1929
= 59 163
imp 4577 89
all 4578
imp 4579 89
imp 503 1308
imp 371 4581
all 4582
imp 4583 89
imp 1730 4584
imp 4585 89
imp 4586 89
imp 97 4587
imp 4588 89
= 55 127
imp 4590 89
all 4591
imp 4592 89
imp 584 1308
imp 503 4594
all 4595
imp 4596 89
imp 4593 4597
imp 4598 89
imp 4599 89
imp 1730 4600
imp 4601 89
= 59 1563
imp 4603 89
all 4604
imp 4605 89
* 142 51
= 59 4607
imp 4608 89
all 4609
imp 4610 89
imp 4606 4611
imp 4414 4612
imp 4602 4613
= 55 142
imp 4615 89
all 4616
imp 4617 89
imp 455 1308
imp 584 4619
all 4620
imp 4621 89
imp 4618 4622
imp 4623 89
imp 4624 89
imp 4593 4625
imp 4626 89
= 59 4575
imp 4628 89
all 4629
imp 4630 89
imp 1708 4631
imp 1713 4632
imp 4627 4633
all 4634
imp 1689 584
imp 455 4636
all 4637
imp 4638 89
imp 1681 4639
imp 4640 89
imp 4641 89
imp 1685 4642
imp 4643 89
imp 1703 1713
imp 1708 4645
imp 4644 4646
all 4647
all 4648
spec 1720 1 1929
spec 1719 5 4650
spec 4649 51 4651
spec 4635 17 4652
spec 4614 1 4653
spec 1741 1 1929
spec 1740 5 4655
mp 1745 4656 1929
mp 4589 4654 4657
= 4183 70
spec 4578 17 1929
= 1 163
spec 4541 1 4542
refl 70
law 4663
subst 4661 70 4183 4662 4664
mp 4659 4660 4665
intro 4666
mp 4580 4658 4667
mp 1749 4668 1929
subst 1215 4575 17 4576 4669
intro 4670
mp 1750 1929 4671
= 70 142
imp 4673 89
all 4674
imp 4675 89
= 70 1467
imp 4677 89
all 4678
imp 4679 89
imp 4676 4680
spec 351 17 4561
spec 4681 5 4682
mp 503 4683 1929
intro 4684
mp 1751 4672 4685
intro 4686
intro 4687
gen 4688
gen 4689
gen 4690
mp 1758 4574 4691
intro 4692
spec 97 5 1929
mp 1730 1929 4694
spec 97 1 1929
mp 97 1929 4696
spec 1722 1 1929
spec 1283 51 4698
spec 4406 1 1929
mp 503 4700 1929
mp 371 4701 1929
mp 967 4699 4702
intro 4703
intro 4704
gen 4705
mp 1733 4697 4706
intro 4707
mp 1736 4695 4708
intro 4709
intro 4710
gen 4711
gen 4712
mp 1742 4693 4713
intro 4714
spec 92 5 1929
subst 1411 5 1 1929 4716
intro 4717
gen 4718
gen 4719
mp 1723 4715 4720
intro 4721
= 59 3269
imp 4723 89
all 4724
imp 4725 89
= 59 884
imp 4727 89
all 4728
imp 4729 89
= 59 3448
imp 4731 89
all 4732
imp 4733 89
* 142 599
= 59 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 371
imp 4734 4740
all 4741
imp 4742 89
imp 4730 4743
imp 4744 89
imp 4745 89
imp 4726 4746
imp 4747 89
imp 4748 89
all 4749
= 59 3486
imp 4751 89
all 4752
imp 4753 89
imp 4754 1382
all 4755
imp 4756 89
imp 371 4757
imp 4758 89
imp 4759 89
imp 4734 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
spec 1656 3281 1929
spec 4765 4002 4766
= 70 4512
imp 4768 89
all 4769
imp 4770 89
= 341 884
imp 4772 89
all 4773
imp 4774 89
= 341 3269
imp 4776 89
all 4777
imp 4778 89
mp 4745 1929 1929
intro 4780
intro 4781
mp 4747 1929 4782
intro 4783
dne 4784
mp 4742 1929 1929
intro 4786
intro 4787
mp 4744 4785 4788
intro 4789
dne 4790
spec 4741 17 4791
= 1699 1699
spec 4777 282 1929
refl 1699
law 4795
mp 4793 4794 4796
intro 4797
mp 4779 4792 4798
= 1704 1704
spec 4773 142 1929
refl 1704
law 4802
mp 4800 4801 4803
intro 4804
mp 4775 4799 4805
* 142 282
= 341 4807
imp 4808 89
all 4809
imp 4810 89
= 70 4807
imp 4812 89
all 4813
imp 4814 89
imp 1411 1795
imp 1494 4816
imp 1215 4310
imp 4471 4818
all 4819
spec 1661 17 1929
spec 4820 5 4821
spec 4817 4512 4822
= 341 4735
imp 4824 89
all 4825
imp 4826 89
= 341 3448
imp 4828 89
all 4829
imp 4830 89
* 282 606
= 59 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 503
imp 4754 4837
= 70 4735
imp 4839 89
all 4840
imp 4841 89
all 4838
imp 4843 89
imp 4842 4844
= 70 3448
imp 4846 89
all 4847
imp 4848 89
imp 4845 89
imp 4850 89
imp 4849 4851
mp 4850 1929 1929
intro 4853
intro 4854
mp 4852 1929 4855
intro 4856
dne 4857
mp 4843 1929 1929
intro 4859
intro 4860
mp 4845 4858 4861
intro 4862
dne 4863
spec 4838 17 4864
mp 4831 4865 1929
mp 4827 4866 1929
mp 345 4823 4867
* 282 599
= 59 4869
imp 4870 89
all 4871
imp 4872 89
* 3327 1
= 4874 1434
imp 4875 89
all 4876
imp 4877 89
imp 1215 4878
* 599 17
* 4880 1
= 4881 3370
imp 4882 89
all 4883
imp 4884 89
imp 1215 4885
all 4886
spec 1670 127 1929
spec 4887 1 4888
spec 4879 142 4889
imp 2136 1689
imp 2209 4891
= 1436 599
imp 4893 89
all 4894
imp 4895 89
all 4892
imp 4897 89
imp 4896 4898
= 1436 606
imp 4900 89
all 4901
imp 4902 89
imp 4899 89
imp 4904 89
imp 4903 4905
mp 4904 1929 1929
intro 4907
intro 4908
mp 4906 1929 4909
intro 4910
dne 4911
mp 4897 1929 1929
intro 4913
intro 4914
mp 4899 4912 4915
intro 4916
dne 4917
spec 4892 1 4918
* 1467 1
= 4920 3448
imp 4921 89
all 4922
imp 4923 89
imp 1616 89
= 142 0
imp 4926 89
imp 4878 1215
imp 4927 4928
= 282 0
imp 4930 89
imp 4885 1215
imp 4931 4932
all 4933
spec 1676 127 1929
spec 4934 1 4935
spec 4929 599 4936
mp 4925 4937 1929
= 1 1467
refl 341
law 4940
subst 4939 341 5 1929 4941
mp 4849 1929 1929
intro 4943
intro 4944
mp 4852 1929 4945
intro 4946
dne 4947
subst 4754 5 341 4942 4948
mp 4924 4938 4949
mp 2136 4919 4950
= 4920 4735
imp 4952 89
all 4953
imp 4954 89
spec 4929 282 4936
mp 4925 4956 1929
mp 4842 1929 1929
intro 4958
intro 4959
mp 4845 4858 4960
intro 4961
dne 4962
subst 4836 5 341 4942 4963
mp 4955 4957 4964
mp 1689 4951 4965
mp 455 4890 4966
subst 4873 341 5 1929 4967
mp 4815 4868 4968
mp 4811 1929 4969
intro 4970
gen 4971
mp 1410 4806 4972
intro 4973
dne 4974
mp 4771 1929 4975
intro 4976
gen 4977
mp 4750 4767 4978
intro 4979
dne 4980
mp 1713 1929 4981
intro 4982
= 1 1709
= 1045 0
subst 1264 5 0 1929 3241
spec 49 17 1929
subst 4985 0 5 4986 4987
refl 4540
law 4989
subst 4984 4540 0 4988 4990
spec 102 1 1929
subst 1215 0 4540 4991 4992
mp 1713 1929 4993
intro 4994
mp 1876 4983 4995
intro 4996
dne 4997
intro 4998
intro 4999
intro 5000
gen 5001
gen 5002
gen 5003
gen 5004
gen 5005
mp 1721 4722 5006
intro 5007
spec 343 1 1929
= 142 208
imp 5010 89
all 5011
spec 213 127 1929
mp 4925 5013 1929
= 163 17
* 163 208
= 5016 235
* 161 208
* 127 208
= 5018 5019
= 161 127
imp 5020 5021
* 1125 208
= 5023 236
= 1125 5
imp 5024 5025
all 5026
spec 244 163 1929
spec 5027 17 5028
spec 5022 1 5029
* 161 1
= 5031 341
* 161 282
= 5033 1
* 1563 5
* 282 142
* 5036 17
= 5037 1
spec 3434 17 3435
subst 5038 161 1704 5039 1929
* 5 4512
= 1 5037
* 4512 5
* 4807 17
= 5044 1
* 127 3281
* 142 1699
= 5047 1
* 4002 142
* 1704 1
* 17 1469
= 5050 5051
* 163 1
* 127 59
= 5053 5054
all 5055
spec 86 5 1929
spec 5056 127 5057
spec 5052 142 5058
* 163 142
= 5033 3433
refl 5060
law 5062
subst 5061 163 4002 4015 5063
= 1 5033
* 142 70
= 5031 5066
* 1434 1
* 282 59
= 5068 5069
all 5070
spec 86 127 1929
spec 5071 5 5072
spec 5067 142 5073
subst 5065 5060 5046 5074 5063
subst 5048 5060 5049 5064 5075
subst 5048 5049 5041 5059 5076
* 127 1467
* 142 3327
= 5079 1469
refl 5078
law 5081
subst 5080 1467 3281 3436 5082
* 4807 1
* 142 1436
= 5084 5085
spec 5071 142 5072
spec 5086 5 5087
subst 5045 5078 5046 5083 5088
subst 5045 5046 5041 5077 5089
= 5037 4183
spec 3434 127 3435
refl 5035
law 5093
subst 5091 1563 4512 5092 5094
subst 5038 5043 5041 5090 5095
subst 5042 5035 5041 5096 5094
subst 5034 5049 5041 5059 5064
subst 5034 5041 5035 5097 5098
subst 5034 5035 1704 5040 5099
subst 5032 142 208 1929 5100
mp 5017 5030 5101
mp 5015 1929 5102
intro 5103
gen 5104
mp 5012 5014 5105
intro 5106
dne 5107
mp 1212 5009 5108
intro 5109
mp 345 1929 5110
intro 5111
gen 5112
mp 1666 1929 5113
intro 5114
dne 5115
intro 5116
intro 5117
gen 5118
gen 5119
gen 5120
mp 1677 5008 5121
intro 5122
* 1563 1
= 5124 161
imp 5125 89
all 5126
imp 5127 89
spec 5126 1 1929
= 5035 1
* 127 70
* 142 163
= 5132 1469
refl 5131
law 5134
subst 5133 70 5 1929 5135
* 1 1709
= 1 5132
= 5132 1
* 127 4183
* 142 4002
= 5141 1
* 1 436
* 5 1563
= 5144 59
spec 4013 17 4014
refl 5143
law 5147
subst 5145 436 1709 5146 5148
* 1045 17
* 3281 1
* 5 1469
= 5151 5152
spec 86 1 1929
spec 85 127 5154
spec 5153 17 5155
* 341 17
* 1467 127
= 5158 1045
spec 4013 1 4014
refl 5157
law 5161
subst 5159 341 1045 5160 5162
= 1 5158
* 142 59
= 4920 5165
spec 5071 1 5072
spec 5166 17 5167
subst 5164 5157 5140 5168 5162
subst 5142 5157 5150 5163 5169
subst 5142 5150 5143 5156 5170
subst 5142 5143 5137 5149 5171
subst 5133 70 4183 4662 5135
subst 5139 5140 5137 5172 5173
subst 5138 5131 5137 5174 5135
* 1709 1
= 5043 1
* 17 1045
= 5046 1
* 4183 127
* 4002 1
* 5 341
= 5181 5182
spec 85 17 5154
spec 5183 127 5184
* 70 127
= 5060 3855
refl 5186
law 5188
subst 5187 70 4183 4662 5189
= 1 5060
all 5166
spec 86 17 1929
spec 5192 1 5193
spec 5055 127 5194
subst 5191 5186 5178 5195 5189
subst 5179 5186 5180 5190 5196
subst 5179 5180 5137 5185 5197
* 17 341
= 5078 341
refl 5199
law 5201
subst 5200 341 1045 5160 5202
* 4512 1
* 127 1469
= 5204 5205
spec 5192 127 5193
spec 5206 1 5207
subst 5177 5199 5178 5203 5208
subst 5177 5178 5137 5198 5209
= 5035 64
refl 1663
law 5212
subst 5211 436 1709 5146 5213
subst 5130 5176 5137 5210 5214
subst 5130 5137 5131 5175 5215
subst 5130 5131 163 5136 5216
mp 1664 5129 5217
intro 5218
mp 5128 1929 5219
intro 5220
gen 5221
mp 1214 1929 5222
intro 5223
dne 5224
intro 5225
gen 5226
gen 5227
gen 5228
mp 1671 5123 5229
intro 5230
= 1436 127
imp 5232 89
all 5233
imp 5234 89
= 5165 17
spec 5233 59 1929
* 282 69
= 5238 1
* 3327 5
= 5240 1
= 5240 64
refl 4920
law 5243
subst 5242 1467 127 1929 5244
subst 5241 341 17 1929 5245
= 1 5240
* 282 70
= 4874 5248
* 3370 1
* 599 59
= 5250 5251
all 5252
spec 86 142 1929
spec 5253 5 5254
spec 5249 1 5255
subst 5247 4920 5165 5256 5244
subst 5239 4920 17 5246 5257
mp 5236 5237 5258
intro 5259
mp 5235 1929 5260
intro 5261
gen 5262
mp 344 1929 5263
intro 5264
dne 5265
mp 4462 1929 5266
intro 5267
gen 5268
mp 344 1929 5269
intro 5270
dne 5271
intro 5272
intro 5273
gen 5274
gen 5275
gen 5276
mp 1662 5231 5277
intro 5278
= 128 127
imp 5280 89
all 5281
imp 5282 89
imp 455 1382
all 5284
imp 5285 89
imp 371 5286
imp 5287 89
imp 5288 89
imp 584 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5283 5294
= 25 142
imp 5296 89
all 5297
imp 5298 89
imp 5299 1651
all 5300
spec 1654 5 1929
spec 5301 5 5302
spec 5295 1 5303
mp 3369 5304 3425
gen 5305
gen 5306
mp 1657 5279 5307
intro 5308
= 25 386
imp 5310 89
all 5311
imp 5312 89
imp 5313 1651
all 5314
all 5315
imp 1654 5316
all 5317
= 25 0
imp 5319 89
all 5320
imp 5321 89
imp 5322 1651
all 5323
all 5324
ind 1654
imp 503 1319
all 5327
imp 5328 89
imp 92 5329
imp 5330 89
imp 5331 89
imp 371 5332
imp 5333 89
spec 1649 1 1929
= 70 17
imp 5336 89
all 5337
imp 5338 89
imp 503 503
imp 371 5340
all 5341
imp 5342 89
imp 5339 5343
imp 5344 89
imp 5345 89
imp 1215 5346
imp 5347 89
spec 1317 5 1929
mp 5322 5349 1929
subst 1264 5 0 5350 3241
spec 1327 1 1929
subst 5348 0 5 5351 5352
mp 5334 5335 5353
intro 5354
intro 5355
gen 5356
gen 5357
mp 5325 5326 5358
imp 1343 1275
= 1346 17
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 510 5365
imp 5366 89
imp 580 5367
imp 5368 89
imp 5360 5369
imp 5370 89
imp 5371 89
all 5372
spec 1380 1 1929
spec 1379 5 5374
imp 1642 89
all 5376
imp 5377 89
imp 1520 89
all 5379
= 25 282
imp 5381 89
all 5382
imp 5383 89
imp 5384 1651
= 25 599
imp 5386 89
all 5387
imp 5388 89
imp 5389 1651
all 5390
spec 5391 1 1929
spec 5385 17 5392
= 7 648
imp 5394 89
all 5395
imp 5396 89
spec 355 1 1929
spec 354 127 5398
= 128 648
imp 5400 89
all 5401
imp 5402 89
imp 722 201
imp 1622 5404
spec 3018 17 3019
spec 5405 386 5406
mp 5368 1929 1929
intro 5408
intro 5409
mp 5370 1929 5410
intro 5411
dne 5412
= 0 17
imp 5414 89
= 2 127
imp 5416 89
all 5417
imp 5418 89
spec 2933 17 2934
spec 112 17 1929
mp 5419 5420 5421
subst 206 0 17 1929 2939
mp 1343 1929 5423
intro 5424
mp 5415 5422 5425
mp 580 5413 5426
mp 510 1929 1929
intro 5428
intro 5429
mp 5366 5427 5430
intro 5431
dne 5432
mp 510 5407 5433
mp 5403 5434 1929
mp 5397 5399 5435
mp 451 5393 5436
imp 1689 1504
all 5438
imp 5439 89
imp 584 5440
imp 5441 89
imp 5442 89
imp 455 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
spec 5446 1 1929
= 17 127
imp 4926 5450
+ 1436 127
= 5452 142
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 1562 5457
imp 5458 89
imp 1832 5459
imp 5460 89
imp 5451 5461
imp 5462 89
imp 1689 371
imp 584 5464
all 5465
imp 5466 89
imp 455 5467
imp 5468 89
imp 5469 89
imp 503 5470
imp 5471 89
imp 5472 5445
imp 5463 5473
= 5 142
imp 4930 5475
+ 2685 17
= 5477 282
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 770 5482
imp 5483 89
imp 2838 5484
imp 5485 89
imp 5476 5486
imp 5487 89
imp 2136 371
imp 503 5489
all 5490
imp 5491 89
imp 1689 5492
imp 5493 89
imp 5494 89
imp 371 5495
imp 5496 89
imp 2136 5464
all 5498
imp 5499 89
imp 455 5500
imp 5501 89
imp 5502 89
imp 1689 5503
imp 5504 89
imp 5497 5505
imp 5488 5506
all 5507
= 599 0
imp 5509 1617
+ 2698 17
= 5511 127
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 998 5516
imp 5517 89
imp 3524 5518
imp 5519 89
imp 5510 5520
imp 5521 89
imp 2209 371
imp 503 5523
all 5524
imp 5525 89
imp 2136 5526
imp 5527 89
imp 5528 89
imp 371 5529
imp 5530 89
imp 2209 1391
all 5532
imp 5533 89
imp 503 5534
imp 5535 89
imp 5536 89
imp 2136 5537
imp 5538 89
imp 5531 5539
imp 5522 5540
all 5541
all 5542
spec 1647 127 1929
spec 5543 17 5544
spec 5508 5 5545
spec 5474 1 5546
mp 1634 5547 1929
mp 1520 5548 1929
mp 1642 5449 5549
intro 5550
mp 5448 1929 5551
intro 5552
gen 5553
mp 5380 5437 5554
intro 5555
dne 5556
mp 5378 1929 5557
intro 5558
gen 5559
mp 5373 5375 5560
intro 5561
dne 5562
mp 1651 1929 5563
intro 5564
subst 5348 0 5 4986 5352
mp 5334 5335 5566
intro 5567
mp 1651 1929 5568
intro 5569
mp 1876 5565 5570
intro 5571
dne 5572
intro 5573
gen 5574
gen 5575
intro 5576
gen 5577
mp 5318 5359 5578
mp 1655 5309 5579
intro 5580
imp 455 5464
all 5582
imp 5583 89
imp 455 5584
imp 5585 89
imp 5586 89
imp 584 5587
imp 5588 89
imp 5589 5445
imp 1689 1382
all 5591
imp 5592 89
imp 371 5593
imp 5594 89
imp 5595 89
imp 455 5596
imp 5597 89
imp 503 5464
all 5599
imp 5600 89
imp 455 5601
imp 5602 89
imp 5603 89
imp 371 5604
imp 5605 89
imp 5598 5606
all 5607
spec 1402 17 1929
spec 5608 127 5609
spec 5590 1 5610
+ 142 1436
= 1445 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
+ 142 3370
+ 282 2685
= 5620 5621
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5472 5589
imp 5628 5629
+ 282 3378
+ 127 2698
= 5631 5632
imp 5633 89
all 5634
imp 5635 89
imp 5636 89
all 5637
imp 5638 89
imp 455 5489
all 5640
imp 5641 89
imp 1689 5642
imp 5643 89
imp 5644 89
imp 584 5645
imp 5646 89
imp 5647 5497
imp 5639 5648
all 5649
* 777 5
+ 142 5651
+ 127 2741
= 5652 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 584 5523
all 5661
imp 5662 89
imp 2136 5663
imp 5664 89
imp 5665 89
imp 503 5666
imp 5667 89
imp 5668 5531
imp 5660 5669
all 5670
all 5671
spec 1525 127 1929
spec 5672 5 5673
spec 5650 17 5674
spec 5630 1 5675
imp 4926 1344
+ 1436 5
= 5678 142
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 1572 5683
imp 5684 89
imp 1832 5685
imp 5686 89
imp 5677 5687
imp 5688 89
+ 17 3370
= 5690 5621
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5689 5697
imp 1363 1869
= 1365 282
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 466 5704
imp 5705 89
imp 328 5706
imp 5707 89
imp 5699 5708
imp 5709 89
+ 599 341
= 1422 5711
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5710 5718
all 5719
spec 1614 17 1929
spec 5720 127 5721
spec 5698 5 5722
mp 1634 5723 1929
mp 5619 5676 5724
mp 1520 5725 1929
mp 1512 5611 5726
intro 5727
intro 5728
gen 5729
gen 5730
gen 5731
gen 5732
mp 1648 5581 5733
intro 5734
imp 1343 206
+ 163 1
= 5737 142
imp 5738 89
imp 1531 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 580 5744
imp 5745 89
imp 5736 5746
imp 5747 89
imp 5748 89
all 5749
= 1329 282
imp 5751 89
imp 510 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 328 5757
imp 5758 89
imp 1549 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
spec 1557 17 1929
spec 5764 5 5765
+ 282 1469
= 1468 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
spec 5772 1 1929
+ 5 70
* 17 0
+ 127 5777
= 5776 5778
spec 1606 0 1929
= 1422 1
+ 163 17
= 5782 1
* 127 0
+ 142 5784
= 1 5785
= 5785 1
= 5785 143
mul0 17
law 5789
refl 5778
law 5791
subst 5788 5777 0 5790 5792
subst 5787 4194 127 4200 5793
subst 5786 5778 127 5794 5792
= 5 127
imp 1343 5796
+ 341 17
= 5798 142
imp 5799 89
all 5800
imp 5801 89
imp 5802 89
imp 827 5803
imp 5804 89
imp 580 5805
imp 5806 89
imp 5797 5807
imp 5808 89
imp 1616 1363
= 162 282
imp 5811 89
imp 1572 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 447 5817
imp 5818 89
imp 5810 5819
imp 5820 89
imp 1616 1869
+ 1469 5
= 5823 282
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 1531 5828
imp 5829 89
imp 447 5830
imp 5831 89
imp 5822 5832
imp 5833 89
imp 5834 5738
imp 5821 5835
imp 4926 1363
= 7 599
imp 5838 89
all 5839
imp 5840 89
= 3328 599
imp 5842 89
imp 5841 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 1832 5848
imp 5849 89
imp 5837 5850
imp 5851 89
imp 4926 2038
= 5678 599
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 1572 5858
imp 5859 89
imp 1832 5860
imp 5861 89
imp 5853 5862
imp 5863 89
imp 5864 1574
imp 5852 5865
all 5866
= 1532 606
imp 5868 89
imp 1531 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 580 5874
imp 5875 89
imp 1527 5876
imp 5877 89
imp 1343 2137
= 1346 606
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 510 5884
imp 5885 89
imp 580 5886
imp 5887 89
imp 5879 5888
imp 5889 89
= 1329 599
imp 5890 5891
imp 5878 5892
all 5893
all 5894
spec 1602 127 1929
spec 5895 17 5896
spec 5867 1 5897
spec 5836 5 5898
mp 5748 5899 1929
mp 5809 5900 1929
subst 5783 127 5778 5795 5901
+ 4183 5
= 1 5782
= 5782 42
refl 1365
law 5906
subst 5905 70 4183 4662 5907
subst 5904 1365 5903 5908 5907
+ 5 4183
spec 2273 4183 2274
= 1422 25
refl 5776
law 5913
subst 5912 70 4183 4662 5914
subst 5781 5910 5903 5911 5915
subst 5781 5903 1365 5909 5916
subst 5781 1365 5778 5902 5917
mp 5779 5780 5918
intro 5919
mp 1608 5775 5920
intro 5921
mp 5774 1929 5922
intro 5923
gen 5924
mp 5750 5766 5925
intro 5926
dne 5927
intro 5928
gen 5929
gen 5930
gen 5931
mp 1615 5735 5932
intro 5933
imp 1616 1343
+ 1563 1
= 5936 282
imp 5937 89
imp 1572 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 447 5943
imp 5944 89
imp 5935 5945
imp 5946 89
imp 5834 1536
imp 5947 5948
imp 447 5949
imp 5864 1577
imp 5852 5951
imp 1832 5952
all 5953
imp 5891 89
imp 510 5955
imp 5956 89
imp 5890 5957
imp 5878 5958
imp 580 5959
all 5960
all 5961
spec 1596 127 1929
spec 5962 17 5963
spec 5954 5 5964
spec 5950 1 5965
mp 580 5966 5426
mp 1543 5967 1929
mp 1357 5968 1929
mp 1330 1929 1929
intro 5970
intro 5971
mp 1332 5969 5972
intro 5973
dne 5974
mp 1330 1929 5975
intro 5976
= 532 1
mp 1345 1929 1929
intro 5979
intro 5980
mp 1356 1929 5981
intro 5982
dne 5983
mp 1343 5984 1929
spec 3 1 1929
= 532 13
= 436 1
* 0 5
spec 49 5 1929
= 436 4183
subst 5991 17 0 1929 4550
subst 5988 5989 0 5990 5992
refl 1329
law 5994
subst 5987 69 0 5993 5995
subst 5978 2 1 5986 5996
subst 5978 1 127 5985 5997
mp 1330 1929 5998
intro 5999
mp 1672 5977 6000
intro 6001
dne 6002
intro 6003
intro 6004
gen 6005
gen 6006
gen 6007
gen 6008
mp 1603 5934 6009
intro 6010
mp 1540 1929 1929
intro 6012
intro 6013
mp 1542 1929 6014
intro 6015
dne 6016
mp 580 6017 1929
= 532 142
imp 6019 89
imp 1622 6020
imp 6021 89
= 1623 282
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 1622 6027
imp 6028 89
imp 1562 6024
imp 6030 89
+ 5036 1
= 6032 599
imp 6033 89
imp 5841 6034
imp 6035 89
= 127 1
imp 1617 89
imp 6037 6038
+ 1563 5
= 6040 282
imp 6041 89
imp 598 6042
imp 6043 89
= 752 599
imp 6045 89
all 6046
imp 6047 89
+ 5036 17
= 6049 599
imp 6050 89
imp 6048 6051
imp 6052 89
+ 1434 1
= 6054 599
imp 6055 89
imp 5841 6056
imp 6057 89
= 142 5
imp 6059 1580
imp 6060 89
imp 6058 6061
imp 6053 6062
= 649 606
imp 6064 89
all 6065
imp 6066 89
* 599 282
+ 6068 127
= 6069 606
imp 6070 89
imp 6067 6071
imp 6072 89
= 7 606
imp 6074 89
all 6075
imp 6076 89
+ 3370 1
= 6078 606
imp 6079 89
imp 6077 6080
imp 6081 89
= 282 5
imp 6037 89
imp 6083 6084
imp 6085 89
imp 6082 6086
imp 6073 6087
all 6088
= 752 777
imp 6090 89
all 6091
imp 6092 89
* 606 599
+ 6094 17
= 6095 777
imp 6096 89
imp 6093 6097
imp 6098 89
= 7 777
imp 6100 89
all 6101
imp 6102 89
+ 3378 1
= 6104 777
imp 6105 89
imp 6103 6106
imp 6107 89
= 599 5
imp 6109 1580
imp 6110 89
imp 6108 6111
imp 6099 6112
all 6113
all 6114
= 752 810
imp 6116 89
all 6117
imp 6118 89
* 777 127
+ 6120 17
= 6121 810
imp 6122 89
imp 6119 6123
imp 6124 89
= 7 810
imp 6126 89
all 6127
imp 6128 89
+ 5651 1
= 6130 810
imp 6131 89
imp 6129 6132
imp 6133 89
imp 6134 1582
imp 6125 6135
all 6136
all 6137
all 6138
= 1564 1877
imp 6140 89
imp 1562 6141
imp 6142 89
= 1573 1877
imp 6144 89
imp 1572 6145
imp 6146 89
imp 6147 1582
imp 6143 6148
all 6149
all 6150
all 6151
all 6152
spec 1589 282 1929
spec 6153 142 6154
spec 6139 127 6155
spec 6115 5 6156
spec 6089 1 6157
spec 6063 17 6158
mp 6044 6159 1929
mp 6031 6160 1929
mp 1617 1929 1929
intro 6162
intro 6163
mp 6039 6161 6164
intro 6165
dne 6166
subst 6036 5 17 6167 1929
intro 6168
mp 1562 1929 1929
mp 6023 6170 1929
intro 6171
mp 6031 6169 6172
mp 1568 1929 6173
intro 6174
gen 6175
mp 6025 1929 6176
intro 6177
dne 6178
intro 6179
mp 6026 1929 1929
intro 6181
intro 6182
mp 6028 1929 6183
intro 6184
dne 6185
mp 6026 6180 6186
intro 6187
mp 1622 1929 1929
intro 6189
intro 6190
mp 6028 1929 6191
intro 6192
dne 6193
mp 1622 6188 6194
intro 6195
imp 1616 5475
imp 447 6029
imp 6198 89
imp 6197 6199
mp 6198 1929 1929
intro 6201
intro 6202
mp 6200 1929 6203
intro 6204
dne 6205
mp 447 6206 1929
mp 6029 6196 6207
intro 6208
mp 1533 1929 1929
intro 6210
intro 6211
mp 1535 1929 6212
intro 6213
dne 6214
mp 1533 6209 6215
intro 6216
mp 1531 1929 1929
intro 6218
intro 6219
mp 1535 1929 6220
intro 6221
dne 6222
mp 1531 6217 6223
intro 6224
mp 1536 6225 1929
mp 6022 1929 6226
intro 6227
gen 6228
mp 1538 6018 6229
intro 6230
dne 6231
intro 6232
intro 6233
intro 6234
gen 6235
gen 6236
gen 6237
gen 6238
mp 1597 6011 6239
intro 6240
= 282 208
imp 6242 89
all 6243
spec 425 142 1929
= 319 386
imp 6246 89
all 6247
imp 6248 89
= 319 648
imp 6250 89
all 6251
imp 6252 89
imp 3000 332
imp 6253 6254
spec 3413 183 3414
spec 6255 142 6256
imp 112 323
spec 190 0 1929
spec 6258 17 6259
mp 5419 6260 5421
mp 6249 6257 6261
intro 6170
intro 6263
mp 1567 1929 6264
intro 6265
dne 6266
mp 1562 6262 6267
mp 1832 6245 6268
= 142 17
imp 1578 89
imp 6270 6271
imp 6272 89
= 649 6
imp 6274 89
all 6275
imp 6276 89
* 208 142
+ 6278 127
= 6279 599
imp 6280 89
imp 6277 6281
imp 6282 89
* 208 17
+ 6284 5
= 6285 599
imp 6286 89
imp 188 6287
imp 6288 89
= 128 282
imp 6290 89
all 6291
imp 6292 89
= 2978 127
imp 6294 89
all 6295
imp 6296 89
= 3719 5
imp 6298 89
all 6299
imp 6300 89
= 8 599
imp 6302 89
all 6303
imp 6304 89
= 282 1
imp 6305 6306
imp 6301 6307
spec 229 142 1929
spec 6308 17 6309
= 752 183
imp 6311 89
all 6312
imp 6313 89
* 6 127
+ 6315 17
= 6316 606
+ 58 142
= 6318 606
imp 6319 451
imp 6317 6320
imp 6314 6321
= 649 386
imp 6323 89
all 6324
imp 6325 89
* 183 5
+ 6327 127
= 6328 777
* 183 1
+ 6330 282
= 6331 777
imp 6332 219
imp 6329 6333
imp 6326 6334
all 6335
= 2373 648
imp 6337 89
all 6338
imp 6339 89
+ 3967 142
= 6341 810
= 674 810
imp 6343 219
imp 6342 6344
imp 6340 6345
all 6346
all 6347
= 656 1877
= 659 1877
imp 6350 219
imp 6349 6351
imp 654 6352
all 6353
all 6354
all 6355
= 656 2053
= 659 2053
imp 6358 219
imp 6357 6359
imp 654 6360
all 6361
all 6362
all 6363
all 6364
spec 668 599 1929
spec 6365 1 6366
spec 6356 5 6367
spec 6348 127 6368
spec 6336 17 6369
spec 6322 142 6370
mp 188 6371 1929
mp 6286 6372 1929
mp 6280 6373 1929
mp 6297 6310 6374
= 2373 183
imp 6376 89
all 6377
imp 6378 89
* 6 282
+ 6380 142
= 6381 606
+ 58 17
= 6383 606
imp 6384 6305
imp 6382 6385
imp 6379 6386
= 3091 386
imp 6388 89
all 6389
imp 6390 89
+ 6327 282
= 6392 777
+ 6330 127
= 6394 777
imp 6395 219
imp 6393 6396
imp 6391 6397
all 6398
= 3205 648
imp 6400 89
all 6401
imp 6402 89
+ 3967 599
= 6404 810
imp 6405 6344
imp 6403 6406
all 6407
all 6408
spec 6356 127 6367
spec 6409 5 6410
spec 6399 142 6411
spec 6387 17 6412
mp 6277 6413 1929
mp 6280 6414 1929
mp 6286 6415 1929
mp 6293 6375 6416
mp 6270 1929 6417
+ 6278 5
= 6279 6419
= 4187 42
imp 6421 6270
+ 1 282
= 6423 13
imp 6424 6083
all 6425
spec 46 127 1929
spec 6426 5 6427
spec 6422 6278 6428
= 6381 1
= 606 1
= 6316 6383
refl 142
law 6433
subst 2038 142 17 6417 6434
refl 6285
law 6436
subst 6432 17 142 6435 6437
= 1 6316
subst 6439 6285 599 1929 6437
subst 6431 6285 6419 6438 6440
subst 6430 599 6419 6441 1929
mp 6420 6429 6442
mp 1578 6418 6443
intro 6444
intro 6445
mp 6286 1929 1929
intro 6447
intro 6448
mp 6288 1929 6449
intro 6450
dne 6451
mp 6286 6446 6452
intro 6453
mp 188 1929 1929
intro 6455
intro 6456
mp 6288 1929 6457
intro 6458
dne 6459
mp 188 6454 6460
intro 6461
+ 1045 17
= 6463 606
imp 6464 89
imp 3015 6465
imp 6466 89
subst 6467 282 208 1929 1929
mp 6289 6462 6468
intro 6469
mp 6280 1929 1929
intro 6471
intro 6472
mp 6282 1929 6473
intro 6474
dne 6475
mp 6280 6470 6476
intro 6477
mp 6277 1929 1929
intro 6479
intro 6480
mp 6282 1929 6481
intro 6482
dne 6483
mp 6277 6478 6484
intro 6485
+ 3433 142
= 6487 606
imp 6488 89
imp 3146 6489
imp 6490 89
subst 6491 282 208 1929 1929
mp 6283 6486 6492
mp 6273 1929 6493
intro 6494
gen 6495
mp 6244 6269 6496
intro 6497
dne 6498
intro 6499
intro 6500
gen 6501
gen 6502
gen 6503
gen 6504
gen 6505
gen 6506
mp 1590 6241 6507
intro 6508
= 1329 142
imp 6510 89
imp 510 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 332 6519
spec 1341 5 1929
spec 6520 1 6521
spec 2933 1 2934
spec 112 1 1929
mp 112 6523 6524
subst 206 0 1 1929 2939
mp 206 1929 6526
intro 6527
mp 2931 6525 6528
mp 332 6522 6529
imp 5750 89
imp 1616 206
imp 1577 89
all 6533
imp 6534 89
imp 447 6535
imp 6536 89
imp 6532 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
spec 6540 5 1929
imp 1536 5947
imp 1577 5852
all 6545
imp 5957 5878
all 6547
all 6548
spec 1547 127 1929
spec 6549 17 6550
spec 6546 5 6551
spec 6544 1 6552
mp 1333 6553 1929
mp 1543 6543 6554
intro 6555
mp 6542 1929 6556
intro 6557
gen 6558
mp 1335 1929 6559
intro 6560
dne 6561
mp 6531 1929 6562
intro 6563
gen 6564
mp 1338 6530 6565
intro 6566
dne 6567
mp 1556 1929 6568
intro 6569
= 0 0
imp 206 6571
* 5 0
+ 6573 1
= 6574 17
imp 6575 89
imp 466 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 332 6581
imp 6582 89
imp 6572 6583
imp 6584 89
spec 1554 0 1929
intro 2939
mp 6572 1929 6587
mp 332 3754 1929
mp 2930 6589 3763
intro 6590
dne 6591
intro 6592
mp 6582 6588 6593
intro 6594
mp 6585 6586 6595
intro 6596
mp 1556 1929 6597
intro 6598
mp 207 6570 6599
intro 6600
dne 6601
gen 6602
gen 6603
mp 1558 6509 6604
intro 6605
spec 3752 17 3753
= 319 183
imp 6608 89
all 6609
imp 6610 89
imp 201 332
imp 6611 6612
spec 3413 208 3414
spec 6613 17 6614
spec 6258 1 6259
mp 112 6616 6524
mp 323 6615 6617
mp 1332 1929 5430
intro 6619
dne 6620
mp 510 6618 6621
mp 580 6607 6622
refl 17
law 6624
subst 1344 17 0 1929 6625
mp 5414 6623 6626
intro 6627
dne 6628
intro 6629
mp 1527 1929 6630
spec 1537 1 1929
mp 1333 6632 1929
intro 6633
intro 6634
mp 1540 6631 6635
intro 6636
intro 6637
gen 6638
gen 6639
gen 6640
gen 6641
mp 1548 6606 6642
intro 6643
+ 127 69
+ 0 70
= 6645 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
spec 1432 1 1929
spec 1431 5 6654
+ 142 69
= 6656 6646
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
+ 142 70
= 6645 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
+ 142 163
+ 282 341
= 6672 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
+ 282 163
+ 17 341
= 6681 6682
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
= 6672 6682
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6689 6696
imp 6680 6697
+ 282 1467
= 6699 1479
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
= 6699 1470
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 1477 6713
imp 6706 6714
all 6715
spec 1465 1 1929
spec 1464 5 6717
spec 6716 17 6718
spec 6698 0 6719
+ 127 70
= 6656 6721
imp 6722 89
all 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
= 1422 6673
imp 6729 89
all 6730
imp 6731 89
imp 6732 89
all 6733
imp 6734 89
imp 6689 6735
spec 1489 1 1929
spec 1488 17 6737
spec 6736 5 6738
= 70 282
imp 6740 89
all 6741
imp 6742 89
+ 282 3370
+ 17 2685
= 6744 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
imp 6752 6689
imp 6743 6753
= 341 599
imp 6755 89
all 6756
imp 6757 89
+ 127 3378
+ 17 2698
= 6759 6760
imp 6761 89
all 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
imp 6767 1477
imp 6758 6768
all 6769
spec 1499 1 1929
spec 1498 127 6771
spec 6770 17 6772
spec 6754 5 6773
mp 1509 1929 1929
intro 6775
intro 6776
mp 1511 1929 6777
intro 6778
dne 6779
mp 584 1929 1929
intro 6781
intro 6782
mp 1508 6780 6783
intro 6784
dne 6785
mp 584 6774 6786
mp 1444 6787 1929
mp 6728 6739 6788
mp 6671 6720 6789
spec 1502 1 1929
spec 1501 17 6791
mp 503 1929 1929
intro 6793
intro 6794
mp 1511 1929 6795
intro 6796
dne 6797
mp 503 6792 6798
mp 6663 6790 6799
mp 6653 6655 6800
mp 371 1929 6801
mp 584 1929 6786
imp 1689 503
imp 455 6804
all 6805
imp 6806 89
imp 6743 6807
imp 6808 89
imp 6809 89
imp 4676 6810
mp 6809 1929 1929
intro 6812
intro 6813
mp 6811 1929 6814
intro 6815
dne 6816
mp 6806 1929 1929
intro 6818
intro 6819
mp 6808 6817 6820
intro 6821
dne 6822
spec 6805 1 6823
+ 282 69
= 6825 6646
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
spec 1431 127 6654
= 6825 6664
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
+ 599 163
= 6841 6673
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
= 6841 6682
imp 6849 89
all 6850
imp 6851 89
imp 6852 89
all 6853
imp 6854 89
imp 6689 6855
imp 6848 6856
+ 606 1467
= 6858 1479
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
= 6858 1470
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 1477 6872
imp 6865 6873
all 6874
spec 1464 127 6717
spec 6875 17 6876
spec 6857 0 6877
+ 282 70
= 6656 6879
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
spec 6736 127 6738
= 70 599
imp 6888 89
all 6889
imp 6890 89
= 5631 6760
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 6898 6689
imp 6891 6899
= 341 606
imp 6901 89
all 6902
imp 6903 89
+ 127 5651
+ 17 2741
= 6905 6906
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 1477
imp 6904 6914
all 6915
spec 1498 142 6771
spec 6916 17 6917
spec 6900 127 6918
mp 455 6919 1929
+ 142 2685
= 6744 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
+ 599 3378
= 6929 6760
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
+ 17 3378
+ 599 2698
= 6937 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6936 6945
+ 17 5651
= 6947 5653
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6913 6954
all 6955
spec 1489 142 1929
spec 6956 127 6957
spec 6946 17 6958
mp 6928 6959 1929
mp 5628 6920 6960
mp 6886 6887 6961
mp 6840 6878 6962
mp 503 6792 1929
mp 6663 6963 6964
mp 6832 6833 6965
mp 584 6824 6966
mp 455 6967 1929
intro 6968
intro 6969
gen 6970
mp 1514 6803 6971
intro 6972
mp 1517 6802 6973
intro 6974
intro 6975
intro 6976
gen 6977
gen 6978
gen 6979
gen 6980
mp 1526 6644 6981
intro 6982
+ 0 1469
= 1468 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
+ 17 5784
= 6992 1423
imp 6993 89
all 6994
imp 6995 89
spec 6989 0 1929
+ 5 5777
= 6998 6646
spec 6994 1 1929
= 6992 1
= 163 1
+ 0 163
= 1 7003
= 7003 1
+ 0 4183
spec 3 4183 1929
= 7003 2
refl 6646
law 7009
subst 7008 70 4183 4662 7010
subst 7005 7006 4183 7007 7011
subst 7004 6646 4183 7012 7010
subst 7002 4183 6646 7013 4662
subst 4661 70 5 1929 4664
subst 1579 70 6646 7014 7015
= 6992 25
refl 6998
law 7018
subst 7017 5777 0 5790 7019
subst 7001 2279 5 2285 7020
subst 7001 5 6646 7016 7021
mp 6999 7000 7022
intro 7023
mp 6996 6997 7024
intro 7025
mp 6991 1929 7026
intro 7027
gen 7028
mp 1214 1929 7029
intro 7030
dne 7031
intro 7032
gen 7033
gen 7034
mp 1503 6983 7035
intro 7036
+ 127 2685
= 5620 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
+ 142 2698
= 5631 7046
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
+ 599 5651
+ 282 2741
= 7054 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
* 606 436
+ 282 7063
= 7064 7046
imp 7065 89
all 7066
imp 7067 89
spec 7060 69 1929
* 599 69
+ 142 7070
* 599 70
+ 127 7072
= 7071 7073
spec 7066 70 1929
= 7064 1
* 4880 5
+ 142 7077
* 606 127
* 7079 17
+ 282 7080
= 7081 1
+ 282 4880
= 7083 1
= 5620 1
+ 127 4881
* 7079 5
+ 142 7087
= 7088 1
* 17 599
* 1 7090
+ 7091 127
* 606 163
+ 142 7093
= 1 7094
= 7094 1
+ 127 7091
spec 4188 7091 4189
= 7094 143
= 7093 1
* 599 4183
* 606 4002
= 7102 1
* 1 4880
* 5 7079
= 7105 59
* 1 606
= 2698 7107
spec 66 599 1929
spec 7108 17 7109
refl 7104
law 7111
subst 7106 4880 7090 7110 7112
* 1 599
* 7114 17
* 845 1
* 5 2698
= 7116 7117
spec 85 599 5154
spec 7118 17 7119
* 2685 17
* 3378 127
= 7122 1045
spec 7108 1 7109
refl 7121
law 7125
subst 7123 2685 7114 7124 7126
= 1 7122
* 3378 1
* 606 59
= 7129 7130
* 5651 1
* 777 59
= 7132 7133
all 7134
spec 86 599 1929
spec 7135 1 7136
spec 7131 17 7137
subst 7128 7121 7101 7138 7126
subst 7103 7121 7115 7127 7139
subst 7103 7115 7104 7120 7140
subst 7103 7104 7091 7113 7141
= 7093 2698
refl 7072
law 7144
subst 7143 70 4183 4662 7145
subst 7100 7101 7091 7142 7146
refl 7073
law 7148
subst 7099 7072 7091 7147 7149
subst 7096 7097 7092 7098 7150
subst 7095 7073 7092 7151 7149
= 7088 143
= 7087 1
* 7090 1
* 127 606
* 7156 5
= 7157 1
* 17 7114
* 127 845
= 7160 1
* 4183 599
spec 5183 599 5184
* 70 599
* 163 606
= 7165 7107
refl 7164
law 7167
subst 7166 70 4183 4662 7168
= 1 7165
spec 5055 599 5194
subst 7170 7164 7159 7171 7168
subst 7161 7164 7162 7169 7172
subst 7161 7162 7091 7163 7173
* 17 2685
* 127 3378
= 7176 341
refl 7175
law 7178
subst 7177 2685 7114 7124 7179
* 7156 1
* 127 2698
= 7181 7182
spec 5192 599 5193
spec 7183 1 7184
subst 7158 7175 7159 7180 7185
subst 7158 7159 7091 7174 7186
= 7087 64
refl 4881
law 7189
subst 7188 4880 7090 7110 7190
subst 7154 7155 7091 7187 7191
refl 7086
law 7193
subst 7153 4881 7091 7192 7194
subst 7089 7097 7092 7098 7195
subst 7089 7092 7073 7152 7196
+ 142 64
= 5620 7198
= 1 7079
refl 4880
law 7201
subst 7200 4880 282 1929 7202
refl 1437
law 7204
subst 7199 282 4880 7203 7205
subst 7085 7086 7073 7197 7206
subst 7084 1437 7073 7207 1929
+ 282 4183
= 7081 7209
refl 7078
law 7211
subst 7210 4880 282 1929 7212
subst 7082 1435 7073 7208 7213
* 5 7090
+ 7215 142
= 1 7081
+ 142 7215
= 2978 6423
spec 15 142 1929
spec 7219 7215 7220
= 7081 2978
= 7080 1
* 7090 5
* 7156 17
= 7225 1
* 17 924
* 17 606
* 127 7228
= 7229 1
* 4540 599
= 5176 5199
spec 5056 17 5057
spec 7232 599 7233
* 69 599
* 436 606
= 7236 7107
refl 7235
law 7238
subst 7237 69 4540 4543 7239
= 1 7236
= 1663 5131
spec 5192 5 5193
spec 7242 599 7243
subst 7241 7235 7227 7244 7239
subst 7230 7235 7231 7240 7245
subst 7230 7231 7215 7234 7246
* 17 3370
* 606 17
* 127 7249
= 7250 341
spec 7108 5 7109
refl 7248
law 7253
subst 7251 3370 924 7252 7254
spec 7183 5 7184
subst 7226 7248 7227 7255 7256
subst 7226 7227 7215 7247 7257
= 7080 4183
refl 7077
law 7260
subst 7259 4880 7090 7110 7261
subst 7223 7224 7215 7258 7262
subst 7222 7077 7215 7263 7212
subst 7082 7218 7216 7221 7264
subst 7217 7078 7216 7265 7212
= 7064 2978
= 7063 1
* 599 4540
* 606 1709
= 7270 1
* 5 4880
* 17 7079
= 7273 70
refl 7272
law 7275
subst 7274 4880 7090 7110 7276
* 924 17
* 7228 1
* 17 2698
= 7279 7280
spec 5056 599 5057
spec 7281 17 7282
* 3370 17
* 7249 127
= 7285 1045
refl 7284
law 7287
subst 7286 3370 924 7252 7288
= 1 7285
* 7249 1
* 606 70
= 7291 7292
spec 7135 5 7136
spec 7293 17 7294
subst 7290 7284 7269 7295 7288
subst 7271 7284 7278 7289 7296
subst 7271 7278 7272 7283 7297
subst 7271 7272 7215 7277 7298
= 7063 2698
refl 7070
law 7301
subst 7300 69 4540 4543 7302
subst 7268 7269 7215 7299 7303
refl 7071
law 7305
subst 7267 7070 7215 7304 7306
subst 7076 7218 7216 7221 7307
subst 7076 7216 7078 7266 7308
subst 7076 7078 7073 7214 7309
mp 7074 7075 7310
intro 7311
mp 7068 7069 7312
intro 7313
mp 7062 1929 7314
intro 7315
gen 7316
mp 1440 1929 7317
intro 7318
dne 7319
mp 7053 1929 7320
intro 7321
gen 7322
mp 1443 1929 7323
intro 7324
dne 7325
mp 7045 1929 7326
intro 7327
gen 7328
mp 1493 1929 7329
intro 7330
dne 7331
intro 7332
intro 7333
gen 7334
gen 7335
gen 7336
gen 7337
mp 1500 7037 7338
intro 7339
spec 5626 1 1929
= 1470 1468
spec 5614 5 1929
+ 142 3327
= 1 7344
refl 1468
law 7346
subst 7345 1468 1470 1929 7347
mp 7342 7343 7348
intro 7349
mp 5616 7341 7350
intro 7351
mp 5628 1929 7352
intro 7353
gen 7354
mp 1473 1929 7355
intro 7356
dne 7357
mp 5619 1929 7358
intro 7359
gen 7360
mp 1476 1929 7361
intro 7362
dne 7363
intro 7364
gen 7365
gen 7366
gen 7367
mp 1490 7340 7368
intro 7369
= 6744 7038
imp 7371 89
all 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
= 6929 7046
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
+ 606 5651
= 7385 7055
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
* 810 5
+ 777 7393
+ 599 2753
= 7394 7395
imp 7396 89
all 7397
imp 7398 89
imp 7399 89
all 7400
imp 7401 89
* 777 148
+ 606 7403
= 7404 7055
imp 7405 89
all 7406
imp 7407 89
spec 7400 150 1929
* 606 150
+ 599 7410
* 606 25
+ 142 7412
= 7411 7413
spec 7406 25 1929
= 7404 1
+ 599 7079
+ 7417 3378
* 777 142
+ 606 7419
* 777 17
+ 7420 7421
= 7422 1
+ 282 7249
+ 7424 3378
+ 599 6120
+ 7426 7421
= 7427 1
+ 5631 7249
+ 599 7421
+ 7430 6120
= 7431 1
+ 7046 7249
+ 282 5651
+ 7434 6120
= 7435 1
+ 7228 142
+ 7107 7437
* 777 150
+ 282 7439
= 1 7440
= 7440 1
+ 7107 7228
+ 142 7443
+ 999 3630
+ 282 7445
= 7446 1
+ 142 7228
+ 7107 7448
+ 282 3630
+ 999 7450
+ 999 1
= 7451 7452
spec 7219 7228 7220
refl 7449
law 7455
subst 7453 7448 7437 7454 7456
+ 282 7452
+ 999 2978
= 7458 7459
+ 599 8
+ 5 3719
= 7461 7462
all 7463
spec 34 142 1929
spec 7464 7107 7465
spec 7460 7228 7466
subst 7447 7449 7438 7457 7467
= 7440 2978
= 7439 1
* 606 42
+ 5 127
* 777 7472
= 7473 1
+ 2698 7249
+ 5651 6120
= 7476 1
+ 7107 7249
+ 999 6120
= 7479 7452
* 1 777
= 2741 7481
spec 66 606 1929
spec 7482 17 7483
refl 7478
law 7485
subst 7480 7249 7228 7484 7486
+ 1 6120
= 7476 7488
spec 7482 1 7483
refl 7475
law 7491
subst 7489 2698 7107 7490 7492
subst 7477 7478 7443 7487 7493
* 777 8
+ 5651 2741
= 7495 7496
* 810 8
+ 7393 2753
= 7498 7499
all 7500
spec 74 606 1929
spec 7501 1 7502
spec 7497 17 7503
subst 7474 7475 7443 7494 7504
= 7439 2741
+ 1 127
= 128 7507
spec 15 17 1929
spec 7508 1 7509
refl 7412
law 7511
subst 7506 25 42 7510 7512
subst 7470 7471 7443 7505 7513
refl 7413
law 7515
subst 7469 7412 7443 7514 7516
subst 7442 7444 7438 7468 7517
subst 7441 7413 7438 7518 7516
+ 7107 142
+ 7520 7228
+ 999 282
+ 7522 3630
= 7523 1
+ 7522 1
= 7525 7459
* 17 810
+ 7527 5
+ 7528 1
+ 7527 8
= 7529 7530
all 7531
spec 23 7107 1929
spec 7532 142 7533
spec 7526 7228 7534
subst 7524 7449 7438 7457 7535
+ 7520 7249
+ 7522 6120
= 7538 7525
refl 7537
law 7540
subst 7539 7249 7228 7484 7541
= 7435 7488
= 7434 1
+ 142 7107
spec 7219 7107 7220
= 7434 2978
refl 7046
law 7548
subst 7547 2698 7107 7490 7549
subst 7544 7545 7520 7546 7550
refl 7433
law 7552
subst 7543 7046 7520 7551 7553
subst 7436 7537 7521 7542 7554
subst 7436 7521 7438 7536 7555
subst 7436 7438 7413 7519 7556
= 7431 7488
refl 7429
law 7559
subst 7558 5631 7046 1929 7560
subst 7432 7433 7413 7557 7561
+ 7228 282
+ 845 7563
= 1 7431
+ 845 282
+ 7566 7228
* 17 777
+ 7568 599
+ 7569 3630
= 7570 1
+ 282 7228
+ 845 7572
+ 599 3630
+ 7568 7574
+ 7568 1
= 7575 7576
+ 1 599
= 3719 7578
spec 15 282 1929
spec 7579 7228 7580
refl 7573
law 7582
subst 7577 7572 7563 7581 7583
+ 7569 1
+ 7568 3719
= 7585 7586
+ 3661 5
+ 7588 1
+ 3661 8
= 7589 7590
all 7591
spec 23 845 1929
spec 7592 282 7593
spec 7587 7228 7594
subst 7571 7573 7564 7584 7595
+ 7566 7249
+ 7569 6120
= 7598 7585
refl 7597
law 7600
subst 7599 7249 7228 7484 7601
= 7430 1
+ 282 845
spec 7579 845 7580
= 7430 3719
spec 7482 5 7483
refl 5631
law 7608
subst 7606 3378 845 7607 7609
subst 7603 7604 7566 7605 7610
subst 7558 5631 7566 7611 7560
subst 7432 7597 7567 7602 7612
subst 7432 7567 7564 7596 7613
subst 7565 7429 7564 7614 7560
+ 7563 845
+ 3630 599
+ 7617 7568
= 7618 1
+ 7228 7566
+ 3630 7576
+ 3630 1
+ 7568 7622
= 7621 7623
* 142 810
+ 7625 8
+ 7625 1
+ 5 7627
= 7626 7628
all 7629
spec 34 7228 1929
spec 7630 845 7631
spec 7624 282 7632
+ 7228 7604
+ 599 7568
+ 3630 7635
= 7636 7622
refl 7634
law 7638
subst 7637 7604 7566 7605 7639
+ 7617 1
+ 3630 3719
= 7641 7642
+ 7625 5
+ 7644 1
= 7645 7626
all 7646
spec 23 7228 1929
spec 7647 282 7648
spec 7643 845 7649
subst 7619 7634 7620 7640 7650
subst 7619 7620 7564 7633 7651
+ 7563 3378
+ 7617 7421
= 7654 7641
refl 7653
law 7656
subst 7655 3378 845 7607 7657
+ 1 7421
= 7427 7659
= 7426 1
= 7426 3719
refl 7424
law 7663
subst 7662 7249 7228 7484 7664
subst 7661 7572 7563 7581 7665
refl 7425
law 7667
subst 7660 7424 7563 7666 7668
subst 7428 7653 7616 7658 7669
subst 7428 7616 7564 7652 7670
subst 7428 7564 7429 7615 7671
subst 7428 7429 7413 7562 7672
= 7422 7659
refl 7418
law 7675
subst 7674 7417 7424 1929 7676
subst 7423 7425 7413 7673 7677
+ 7156 599
+ 845 7679
= 1 7422
+ 7679 845
* 142 777
+ 7683 606
+ 7684 7568
= 7685 1
+ 845 599
+ 7156 7687
+ 7683 7576
+ 7683 1
+ 7568 7690
= 7689 7691
* 282 810
+ 7693 8
+ 7693 1
+ 5 7695
= 7694 7696
all 7697
spec 34 7156 1929
spec 7698 845 7699
spec 7692 599 7700
+ 599 845
+ 7156 7702
+ 606 7568
+ 7683 7704
= 7705 7690
+ 1 606
= 3728 7707
spec 15 599 1929
spec 7708 845 7709
refl 7703
law 7711
subst 7706 7702 7687 7710 7712
+ 7684 1
+ 7683 3728
= 7714 7715
+ 7693 5
+ 7717 1
= 7718 7694
all 7719
spec 23 7156 1929
spec 7720 599 7721
spec 7716 845 7722
subst 7686 7703 7688 7713 7723
subst 7686 7688 7680 7701 7724
+ 7679 3378
+ 7684 7421
= 7727 7714
refl 7726
law 7729
subst 7728 3378 845 7607 7730
= 7420 1
+ 599 7156
spec 7708 7156 7709
= 7420 3728
spec 7482 127 7483
refl 7417
law 7737
subst 7735 7079 7156 7736 7738
subst 7732 7733 7679 7734 7739
subst 7674 7417 7679 7740 7676
subst 7423 7726 7682 7731 7741
subst 7423 7682 7680 7725 7742
subst 7681 7418 7680 7743 7676
+ 845 7156
+ 599 7745
+ 7568 7683
+ 606 7747
= 7748 1
+ 845 7733
+ 606 7683
+ 7568 7751
= 7752 7576
refl 7750
law 7754
subst 7753 7733 7679 7734 7755
+ 606 7576
+ 7568 3728
= 7757 7758
+ 777 8
+ 777 1
+ 5 7761
= 7760 7762
all 7763
spec 34 599 1929
spec 7764 845 7765
spec 7759 7156 7766
subst 7749 7750 7680 7756 7767
= 7404 3728
= 7403 1
* 606 7472
+ 17 142
* 777 7772
= 7773 1
+ 3378 7079
+ 7421 7419
= 7776 1
+ 845 7079
+ 7568 7419
= 7779 7576
refl 7778
law 7781
subst 7780 7079 7156 7736 7782
+ 1 7419
= 7776 7784
refl 7775
law 7786
subst 7785 3378 845 7607 7787
subst 7777 7778 7745 7783 7788
* 777 25
+ 7421 2741
= 7790 7791
spec 7501 5 7502
spec 7792 127 7793
subst 7774 7775 7745 7789 7794
= 7403 2741
spec 4188 5 4189
refl 7410
law 7798
subst 7796 150 7472 7797 7799
subst 7770 7771 7745 7795 7800
refl 7411
law 7802
subst 7769 7410 7745 7801 7803
subst 7416 7746 7680 7768 7804
subst 7416 7680 7418 7744 7805
subst 7416 7418 7413 7678 7806
mp 7414 7415 7807
intro 7808
mp 7408 7409 7809
intro 7810
mp 7402 1929 7811
intro 7812
gen 7813
mp 7049 1929 7814
intro 7815
dne 7816
mp 7392 1929 7817
intro 7818
gen 7819
mp 7052 1929 7820
intro 7821
dne 7822
mp 7384 1929 7823
intro 7824
gen 7825
mp 1440 1929 7826
intro 7827
dne 7828
mp 7377 1929 7829
intro 7830
gen 7831
mp 1443 1929 7832
intro 7833
dne 7834
intro 7835
intro 7836
gen 7837
gen 7838
gen 7839
gen 7840
mp 1466 7370 7841
intro 7842
+ 127 161
= 1469 7844
imp 7845 89
all 7846
imp 7847 89
= 1469 161
imp 7849 89
all 7850
imp 7851 89
+ 142 5
= 1436 7853
imp 7854 89
all 7855
imp 7856 89
imp 7857 4306
imp 4310 7858
= 2685 18
imp 7860 89
all 7861
imp 7862 89
imp 7863 4328
imp 2689 7864
all 7865
spec 1420 127 1929
spec 7866 17 7867
spec 7859 163 7868
= 163 163
spec 7850 5 1929
refl 163
law 7872
mp 7870 7871 7873
intro 7874
mp 7852 7869 7875
= 341 1422
spec 7846 1 1929
= 1467 1
= 1 7844
refl 1422
law 7881
subst 7880 1422 1423 1929 7882
+ 0 1467
= 1 7884
= 7884 1
+ 0 1045
spec 3 1045 1929
= 7884 2
refl 1423
law 7890
subst 7889 341 1045 5160 7891
subst 7886 7887 1045 7888 7892
subst 7885 1423 1045 7893 7891
subst 7879 1045 1423 7894 5160
subst 7879 1423 1422 7883 7895
mp 7877 7878 7896
intro 7897
mp 7848 7876 7898
mp 1494 1929 7899
intro 7900
gen 7901
mp 1426 1929 7902
intro 7903
dne 7904
mp 345 1929 7905
intro 7906
gen 7907
mp 1429 1929 7908
intro 7909
dne 7910
intro 7911
gen 7912
gen 7913
mp 1433 7843 7914
intro 7915
+ 5 17
= 341 7917
imp 7918 89
all 7919
imp 7920 89
= 1469 18
imp 7922 89
all 7923
imp 7924 89
imp 7925 1795
imp 4462 7926
= 1436 18
imp 7928 89
all 7929
imp 7930 89
imp 7931 4310
imp 4471 7932
all 7933
spec 1415 17 1929
spec 7934 1 7935
spec 7927 5 7936
mp 1411 7937 1929
spec 2273 1 2274
subst 1795 8 13 7939 1929
mp 7921 7938 7940
intro 7941
intro 7942
gen 7943
gen 7944
gen 7945
mp 1421 7916 7946
intro 7947
+ 127 17
= 1469 7949
imp 7950 89
all 7951
+ 142 127
+ 7953 1
= 7954 142
imp 7955 89
all 7956
imp 7957 89
spec 102 142 1929
subst 2689 0 17 6626 7959
intro 7960
= 128 0
imp 7962 89
all 7963
imp 7964 89
spec 1317 17 1929
+ 127 142
+ 7967 1
+ 0 142
= 7968 7969
imp 7970 89
all 7971
imp 7972 89
+ 7853 1
+ 0 5
= 7974 7975
imp 7976 89
all 7977
imp 7978 89
= 143 0
imp 7980 89
all 7981
imp 7982 89
imp 7979 7983
+ 562 1
= 7985 18
imp 7986 89
all 7987
imp 7988 89
= 2978 17
imp 7990 89
all 7991
imp 7992 89
imp 7989 7993
all 7994
spec 181 17 1929
spec 7995 0 7996
spec 7984 127 7997
= 7954 7969
imp 7999 89
all 8000
imp 8001 89
= 7968 7953
imp 8003 89
all 8004
imp 8005 89
+ 142 282
+ 8007 1
+ 282 142
= 8008 8009
imp 8010 89
all 8011
imp 8012 89
+ 8009 1
= 8014 5
imp 8015 89
all 8016
imp 8017 89
= 8008 5
imp 8019 89
all 8020
imp 8021 89
imp 8018 8022
imp 8013 8023
+ 0 127
+ 282 599
+ 8026 1
= 8027 17
imp 8028 89
all 8029
imp 8030 89
= 8027 5
imp 8032 89
all 8033
imp 8034 89
imp 123 8035
imp 8031 8036
all 8037
+ 17 127
spec 140 8039 1929
spec 8038 7949 8040
spec 8024 8025 8041
= 8039 7949
= 7967 1
imp 8044 8022
spec 125 8039 1929
spec 8045 7949 8046
= 1 7953
spec 4188 17 4189
refl 7949
law 8050
subst 8048 7949 8039 8049 8051
mp 8043 8047 8052
mp 8006 8042 8053
= 143 7969
imp 8055 89
all 8056
imp 8057 89
= 8014 282
imp 8059 89
all 8060
imp 8061 89
imp 2982 8018
imp 8062 8063
+ 599 282
+ 8065 1
= 8066 17
imp 8067 89
all 8068
imp 8069 89
= 8066 5
imp 8071 89
all 8072
imp 8073 89
imp 123 8074
imp 8070 8075
all 8076
spec 140 7949 1929
spec 8077 127 8078
spec 8064 8025 8079
mp 7958 8080 1929
= 127 8025
imp 2987 2982
spec 125 127 1929
spec 8083 8025 8084
= 1 7969
spec 3 127 1929
refl 8025
law 8088
subst 8086 8025 127 8087 8089
mp 8082 8085 8090
mp 8058 8081 8091
mp 8002 8054 8092
mp 7973 7998 8093
mp 7965 7966 8094
mp 1343 7961 8095
intro 8096
= 6054 142
imp 8098 89
all 8099
imp 8100 89
= 7954 1434
imp 8102 89
all 8103
imp 8104 89
= 8014 4880
imp 8106 89
all 8107
imp 8108 89
+ 4880 1
= 8110 5
imp 8111 89
all 8112
imp 8113 89
imp 8114 8018
imp 8109 8115
spec 8077 1469 8078
spec 8116 127 8117
= 7949 1469
= 7953 1
imp 8120 8018
spec 125 7949 1929
spec 8121 1469 8122
= 1 1434
refl 1469
law 8125
subst 8124 1469 7949 1929 8126
mp 8119 8123 8127
mp 8105 8118 8128
= 3328 142
imp 8130 89
all 8131
imp 8132 89
= 6054 3327
imp 8134 89
all 8135
imp 8136 89
= 8110 3337
imp 8138 89
all 8139
imp 8140 89
imp 3346 8114
imp 8141 8142
+ 7079 1
= 8144 17
imp 8145 89
all 8146
imp 8147 89
= 8144 5
imp 8149 89
all 8150
imp 8151 89
imp 123 8152
imp 8148 8153
all 8154
spec 140 1469 1929
spec 8155 1467 8156
spec 8143 127 8157
= 2978 282
imp 8159 89
all 8160
imp 8161 89
= 3719 599
imp 8163 89
all 8164
imp 8165 89
= 8110 3370
imp 8167 89
all 8168
imp 8169 89
imp 123 8170
imp 8166 8171
= 3728 606
imp 8173 89
all 8174
imp 8175 89
+ 7249 1
= 8177 3378
imp 8178 89
all 8179
imp 8180 89
imp 123 8181
imp 8176 8182
all 8183
= 7761 127
imp 8185 89
all 8186
imp 8187 89
+ 7421 1
= 8189 163
imp 8190 89
all 8191
imp 8192 89
imp 123 8193
imp 8188 8194
all 8195
all 8196
spec 172 142 1929
spec 8197 142 8198
spec 8184 1 8199
spec 8172 5 8200
spec 107 142 1929
mp 8162 8201 8202
imp 375 367
spec 221 5 1929
spec 8204 1 8205
mp 215 8206 1929
mp 219 8203 8207
mp 8137 8158 8208
= 1467 127
spec 3430 127 3431
mp 8210 8211 1929
mp 8133 8209 8212
mp 8101 8129 8213
mp 7958 8097 8214
mp 5235 1929 8215
intro 8216
= 2685 142
imp 8218 89
all 8219
imp 8220 89
spec 8219 1 1929
= 5612 7953
+ 1 3370
= 8224 4187
= 3370 142
imp 8225 8226
+ 1 7249
= 8228 13
= 7249 5
imp 8229 8230
all 8231
spec 46 1436 1929
spec 8232 127 8233
spec 8227 142 8234
= 6744 1
+ 3327 1436
+ 3337 3370
= 8238 1
* 282 25
* 599 150
= 8241 1
= 8241 2685
refl 8240
law 8244
subst 8243 25 5 1929 8245
subst 8242 1434 7953 1929 8246
= 1 8241
* 599 128
+ 3337 2685
= 8249 8250
* 606 8
+ 3378 2698
= 8252 8253
all 8254
spec 74 282 1929
spec 8255 17 8256
spec 8251 1 8257
subst 8248 8240 8237 8258 8245
subst 8239 8240 7953 8247 8259
= 6744 8224
= 1 3337
refl 3327
law 8263
subst 8262 3327 142 1929 8264
refl 5612
law 8266
subst 8261 142 3327 8265 8267
subst 8236 8237 7953 8260 8268
mp 8223 8235 8269
mp 5232 8222 8270
intro 8271
mp 8221 1929 8272
intro 8273
gen 8274
mp 122 1929 8275
intro 8276
dne 8277
mp 5235 1929 8278
intro 8279
mp 215 8217 8280
intro 8281
dne 8282
mp 5235 1929 8283
intro 8284
gen 8285
mp 7952 1929 8286
intro 8287
dne 8288
mp 4462 1929 8289
intro 8290
gen 8291
mp 344 1929 8292
intro 8293
dne 8294
intro 8295
intro 8296
gen 8297
gen 8298
gen 8299
mp 1416 7948 8300
intro 8301
mp 1387 1929 1929
intro 8303
intro 8304
mp 1389 1929 8305
intro 8306
dne 8307
mp 371 1929 1929
intro 8309
intro 8310
mp 1386 8308 8311
intro 8312
dne 8313
mp 371 1929 8314
mp 1389 1929 6795
intro 8316
dne 8317
mp 503 1929 8318
imp 584 503
imp 455 8320
all 8321
imp 8322 89
imp 4555 8323
imp 8324 89
imp 8325 89
imp 4676 8326
mp 8325 1929 1929
intro 8328
intro 8329
mp 8327 1929 8330
intro 8331
dne 8332
mp 8322 1929 1929
intro 8334
intro 8335
mp 8324 8333 8336
intro 8337
dne 8338
spec 8321 1 8339
mp 584 8340 1929
mp 503 8341 1929
intro 8342
intro 8343
gen 8344
mp 1393 8319 8345
intro 8346
mp 1396 8315 8347
intro 8348
intro 8349
gen 8350
gen 8351
gen 8352
mp 1403 8302 8353
intro 8354
imp 1357 89
all 8356
imp 8357 89
imp 5834 89
all 8359
imp 8360 89
spec 8359 1 1929
imp 1536 5834
imp 1577 5864
all 8364
imp 5957 5890
all 8366
all 8367
spec 1361 127 1929
spec 8368 17 8369
spec 8365 5 8370
spec 8363 1 8371
mp 1333 8372 1929
mp 1357 8362 8373
intro 8374
mp 8361 1929 8375
intro 8376
gen 8377
mp 1335 1929 8378
intro 8379
dne 8380
mp 8358 1929 8381
intro 8382
gen 8383
mp 1338 6530 8384
intro 8385
dne 8386
mp 1379 1929 8387
intro 8388
= 5 5
imp 206 8390
+ 59 17
= 8392 17
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 201 8397
imp 8398 89
imp 332 8399
imp 8400 89
imp 8391 8401
imp 8402 89
spec 1377 5 1929
intro 3241
mp 8391 1929 8405
mp 8400 8406 6593
intro 8407
mp 8403 8404 8408
intro 8409
mp 1379 1929 8410
intro 8411
mp 207 8389 8412
intro 8413
dne 8414
gen 8415
gen 8416
mp 1381 8355 8417
intro 8418
mp 1345 1929 6630
mp 510 1929 6621
spec 1348 5 1929
mp 1332 1929 5972
intro 8423
dne 8424
mp 1330 8422 8425
intro 8426
mp 1350 8421 8427
intro 8428
intro 8429
mp 1354 8420 8430
intro 8431
intro 8432
gen 8433
gen 8434
gen 8435
gen 8436
mp 1362 8419 8437
intro 8438
spec 425 1 1929
mp 332 8440 1929
imp 5744 89
all 8442
imp 8443 89
imp 5757 89
all 8445
imp 8446 89
subst 1264 5 208 1929 3241
= 7 183
imp 8449 89
all 8450
imp 8451 89
+ 6330 5
= 8453 142
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8452 8458
imp 8459 89
imp 8460 89
all 8461
spec 403 1 1929
spec 402 17 8463
+ 3967 1
= 8465 282
imp 8466 89
imp 5397 8467
imp 8468 89
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
= 7 650
imp 8476 89
all 8477
imp 8478 89
+ 655 1
= 8480 599
imp 8481 89
imp 8479 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
spec 8488 1 1929
imp 673 8455
imp 8492 89
spec 8470 5 1929
mp 673 1929 1929
mp 8454 8495 1929
intro 8496
mp 8493 8494 8497
intro 8498
mp 8472 8491 8499
intro 8500
mp 8490 1929 8501
intro 8502
gen 8503
mp 8456 1929 8504
intro 8505
dne 8506
intro 8507
mp 8457 1929 1929
intro 8509
intro 8510
mp 8459 1929 8511
intro 8512
dne 8513
mp 8457 8508 8514
intro 8515
mp 8452 1929 1929
intro 8517
intro 8518
mp 8459 1929 8519
intro 8520
dne 8521
mp 8452 8516 8522
intro 8523
mp 8460 8524 1929
mp 8475 1929 8525
intro 8526
gen 8527
mp 8462 8464 8528
intro 8529
dne 8530
subst 8447 208 5 8448 8531
mp 8444 1929 8532
intro 8533
gen 8534
mp 211 8441 8535
intro 8536
dne 8537
intro 8538
gen 8539
gen 8540
mp 1342 8439 8541
intro 8542
mp 102 1929 4992
spec 92 1 1929
mp 92 1929 8545
intro 1929
intro 8547
gen 8548
mp 1321 8546 8549
intro 8550
mp 1324 8544 8551
intro 8552
gen 8553
mp 1328 8543 8554
intro 8555
spec 229 1 1929
spec 228 0 8557
mp 1316 8558 1929
mp 112 8559 6524
intro 8560
gen 8561
mp 1318 8556 8562
intro 8563
= 51 1
imp 8565 89
imp 1274 8566
spec 204 51 1929
spec 8567 1 8568
mp 1274 1929 1929
intro 8570
intro 8571
mp 1280 1929 8572
intro 8573
dne 8574
mp 1274 8569 8575
subst 1275 1 51 1929 3762
mp 8565 8576 8577
intro 8578
spec 1309 1 1929
mp 1308 8580 1929
mp 967 8579 8581
intro 8582
intro 8583
gen 8584
mp 1313 8564 8585
intro 8586
spec 1303 1 1929
spec 1302 51 8588
mp 1308 8589 1929
mp 97 8590 4696
intro 8591
gen 8592
mp 1310 8587 8593
intro 8594
imp 367 1579
imp 136 8596
spec 229 5 1929
spec 8597 1 8598
mp 1215 3711 1929
mp 207 8600 1929
mp 123 8599 8601
spec 1293 1 1929
spec 1292 5 8603
mp 371 8604 1929
mp 1876 8605 1929
mp 219 8602 8606
mp 119 1929 8607
intro 8608
subst 119 0 5 4986 1929
intro 8610
= 48 17
imp 8612 89
all 8613
imp 8614 89
spec 1299 5 1929
subst 503 1 0 1929 1929
mp 8615 8616 8617
mp 1363 8611 8618
subst 1275 1 5 8619 3762
mp 119 1929 8620
intro 8621
mp 207 8609 8622
intro 8623
dne 8624
mp 119 1929 8625
intro 8626
subst 1579 0 1 3763 1929
intro 8628
spec 1299 1 1929
subst 371 5 0 1929 1929
mp 1298 8630 8631
mp 206 8629 8632
mp 119 1929 8633
intro 8634
mp 1876 8627 8635
intro 8636
dne 8637
intro 8638
intro 8639
gen 8640
gen 8641
mp 1304 8595 8642
intro 8643
spec 49 1 1929
= 1 5989
refl 48
law 8647
subst 8646 48 5 1929 8648
subst 1579 48 0 8645 8649
mp 1363 1929 8650
intro 8651
gen 8652
mp 1297 1929 8653
intro 8654
dne 8655
intro 8656
gen 8657
mp 1300 8644 8658
intro 8659
= 5737 17
imp 8661 89
all 8662
imp 8663 89
= 128 163
imp 8665 89
all 8666
imp 8667 89
= 143 161
imp 8669 89
all 8670
imp 8671 89
= 162 5
imp 8673 89
all 8674
imp 8675 89
imp 8676 722
imp 8672 8677
imp 123 2982
imp 7993 8679
all 8680
spec 140 17 1929
spec 8681 70 8682
spec 8678 5 8683
= 143 1467
imp 8685 89
all 8686
imp 8687 89
imp 332 8688
spec 362 17 1929
spec 8689 1 8690
mp 332 8691 6529
mp 8668 8684 8692
imp 7002 8676
spec 125 70 1929
spec 8694 5 8695
mp 1212 8696 1929
mp 8664 8693 8697
intro 8698
= 163 341
subst 8700 1 0 1929 4664
subst 7002 5777 0 5790 8701
subst 1579 70 0 8702 7015
mp 1363 1929 8703
intro 8704
mp 207 8699 8705
mp 132 1929 8706
intro 8707
gen 8708
mp 1214 1929 8709
intro 8710
dne 8711
intro 8712
intro 8713
gen 8714
gen 8715
mp 1294 8660 8716
intro 8717
= 5 51
imp 8719 89
mp 1278 1929 1929
intro 8721
intro 8722
mp 1280 1929 8723
intro 8724
dne 8725
spec 1277 5 8726
mp 1215 8727 1929
= 51 5
spec 8567 5 8568
mp 1262 1929 1929
intro 8731
intro 8732
mp 1269 1929 8733
intro 8734
dne 8735
mp 1262 8730 8736
subst 1264 5 51 1929 3241
mp 8729 8737 8738
intro 8739
mp 8720 8728 8740
intro 8741
mp 1282 1929 8742
mp 1283 8743 4718
intro 8744
intro 8745
intro 8746
gen 8747
gen 8748
mp 1290 8718 8749
intro 8750
imp 1227 939
all 8752
all 8753
imp 8754 1246
imp 8755 89
imp 8756 89
imp 262 8757
imp 8758 89
imp 8759 89
all 8760
imp 8761 89
imp 8762 89
all 8763
imp 8764 89
spec 56 1 1929
s 4512
+ 8767 1
= 8768 1232
imp 8769 89
all 8770
imp 8771 89
+ 1237 4512
= 17 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8772 8778
imp 8779 89
imp 8780 89
imp 8754 8781
imp 8782 89
imp 8783 89
imp 262 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 966 8792
spec 917 1 1929
spec 916 0 8794
spec 8793 51 8795
spec 317 1 1929
mp 317 8796 8797
subst 8765 55 1 8766 8798
gen 8799
mp 1258 8751 8800
intro 8801
imp 2740 89
all 8803
imp 770 2160
all 8805
all 8806
imp 8807 864
imp 8808 89
imp 8809 89
imp 262 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
all 8819
imp 8820 89
spec 922 282 1929
spec 8821 1 8822
s 3337
+ 8824 1
= 8825 2376
imp 8826 89
all 8827
imp 8828 89
+ 2381 3337
= 17 8830
imp 8831 89
all 8832
imp 8833 89
imp 8834 89
imp 8829 8835
imp 8836 89
imp 8837 89
imp 2372 8838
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
* 606 142
s 8850
+ 8851 1
= 8852 2446
imp 8853 89
all 8854
imp 8855 89
+ 2451 8850
= 17 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 89
imp 2443 8865
imp 8866 89
imp 8867 89
imp 262 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 2889 7879
imp 8876 8877
= 752 2517
imp 8879 89
all 8880
imp 8881 89
+ 2522 127
= 17 8883
imp 8884 89
all 8885
imp 8886 89
imp 8887 89
imp 8882 8888
imp 8889 89
imp 8890 89
imp 2514 8891
imp 8892 89
imp 8893 89
imp 262 8894
imp 8895 89
imp 8896 89
all 8897
imp 8898 89
imp 8899 89
all 8900
imp 8901 89
imp 8902 119
imp 2542 8903
all 8904
imp 2600 1069
imp 8906 89
imp 8907 89
imp 262 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 8913 89
all 8914
imp 8915 89
imp 2611 119
imp 8916 8917
all 8918
all 8919
spec 1085 599 1929
spec 8920 142 8921
spec 8905 341 8922
spec 8878 17 8923
imp 598 2160
all 8925
all 8926
s 3967
= 8852 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 8850
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
imp 8941 89
imp 8927 8942
imp 8943 89
imp 8944 89
imp 262 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
+ 2053 606
= 184 8954
imp 8955 89
all 8956
imp 8957 89
imp 8958 2160
all 8959
all 8960
s 7079
+ 8962 1
+ 810 282
s 8964
* 8965 5
s 8966
= 8963 8967
imp 8968 89
all 8969
imp 8970 89
* 1 8967
+ 8972 7079
= 17 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8971 8978
imp 8979 89
imp 8980 89
imp 8961 8981
imp 8982 89
imp 8983 89
imp 262 8984
imp 8985 89
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
all 8990
imp 8991 89
imp 3109 8992
imp 770 2233
all 8994
all 8995
imp 8996 864
imp 8997 89
imp 8998 89
imp 262 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
+ 2144 599
= 184 9008
imp 9009 89
all 9010
imp 9011 89
imp 9012 2233
all 9013
all 9014
s 6120
+ 9016 1
+ 1877 142
s 9018
* 9019 5
s 9020
= 9017 9021
imp 9022 89
all 9023
imp 9024 89
* 1 9021
+ 9026 6120
= 17 9027
imp 9028 89
all 9029
imp 9030 89
imp 9031 89
imp 9025 9032
imp 9033 89
imp 9034 89
imp 9015 9035
imp 9036 89
imp 9037 89
imp 262 9038
imp 9039 89
imp 9040 89
all 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9007 9046
all 9047
= 3091 2446
imp 9049 89
all 9050
imp 9051 89
+ 2451 599
= 17 9053
imp 9054 89
all 9055
imp 9056 89
imp 9057 89
imp 9052 9058
imp 9059 89
imp 9060 89
imp 3074 9061
imp 9062 89
imp 9063 89
imp 262 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9069 89
all 9070
imp 9071 89
imp 3212 8891
imp 9073 89
imp 9074 89
imp 262 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 770 2583
all 9084
all 9085
imp 9086 864
imp 9087 89
imp 9088 89
imp 262 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
+ 2217 599
= 184 9098
imp 9099 89
all 9100
imp 9101 89
imp 9102 2583
all 9103
all 9104
+ 2053 142
s 9106
* 9107 5
s 9108
= 1127 9109
imp 9110 89
all 9111
imp 9112 89
* 1 9109
+ 9114 1125
= 17 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9113 9120
imp 9121 89
imp 9122 89
imp 9105 9123
imp 9124 89
imp 9125 89
imp 262 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9097 9134
all 9135
all 9136
imp 9083 9137
v n15
* 5 9139
s 9140
+ 9141 1
= 9142 288
imp 9143 89
all 9144
imp 9145 89
+ 293 9140
= 142 9147
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 9146 9152
imp 9153 89
imp 281 9154
imp 770 9155
all 9156
all 9157
imp 9158 864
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
imp 1121 9155
all 9170
all 9171
imp 9172 1145
imp 9173 89
imp 9174 89
imp 262 9175
imp 9176 89
imp 9177 89
all 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9169 9183
all 9184
all 9185
imp 9007 9186
all 9187
spec 1162 599 1929
spec 9188 282 9189
spec 9138 127 9190
mp 9072 9191 1929
spec 9048 5 9192
spec 8993 1 9193
mp 2740 9194 1929
subst 8953 562 142 1929 9195
mp 8849 8924 9196
mp 2401 9197 1929
= 341 341
= 1469 1467
imp 9200 89
spec 9201 1 1929
mp 9199 9202 4941
intro 9203
subst 4310 341 17 9198 9204
mp 1494 1929 9205
intro 9206
gen 9207
mp 8804 8823 9208
intro 9209
dne 9210
mp 345 1929 9211
intro 9212
gen 9213
mp 146 1929 9214
intro 9215
dne 9216
intro 9217
intro 9218
intro 9219
gen 9220
gen 9221
gen 9222
gen 9223
gen 9224
mp 1223 8802 9225
intro 9226
+ 777 876
= 184 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 1102
all 9233
all 9234
+ 599 648
s 9236
* 9237 5
s 9238
= 1127 9239
imp 9240 89
all 9241
imp 9242 89
* 1 9239
+ 9244 1125
= 17 9245
imp 9246 89
all 9247
imp 9248 89
imp 9249 89
imp 9243 9250
imp 9251 89
imp 9252 89
imp 9235 9253
imp 9254 89
imp 9255 89
imp 262 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
imp 3877 9264
all 9265
imp 1158 9266
all 9267
imp 266 1014
all 9269
all 9270
imp 9271 955
imp 9272 89
imp 9273 89
imp 262 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
all 9280
imp 9281 89
+ 606 0
= 184 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 1014
all 9288
all 9289
s 1563
+ 9291 1
+ 282 0
s 9293
* 9294 5
s 9295
= 9292 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 1563
= 17 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
imp 9309 89
imp 9290 9310
imp 9311 89
imp 9312 89
imp 262 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
all 9319
imp 9320 89
imp 9282 9321
all 9322
ind 1158
+ 777 0
= 184 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 1102
all 9330
all 9331
+ 599 0
s 9333
* 9334 5
s 9335
= 752 9336
imp 9337 89
all 9338
imp 9339 89
* 1 9336
+ 9341 127
= 17 9342
imp 9343 89
all 9344
imp 9345 89
imp 9346 89
imp 9340 9347
imp 9348 89
imp 9349 89
imp 9332 9350
imp 9351 89
imp 9352 89
imp 262 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
all 9359
imp 9360 89
imp 266 1102
all 9362
all 9363
imp 9364 955
imp 9365 89
imp 9366 89
imp 262 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 967
spec 969 127 1929
spec 9376 1 9377
mp 9282 9378 1929
subst 1275 1 51 9379 3762
spec 53 5 1929
subst 5336 51 1 9380 9381
subst 4452 59 5 9382 4457
imp 598 1102
all 9384
all 9385
= 2373 8928
imp 9387 89
all 9388
imp 9389 89
+ 8933 282
= 17 9391
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9390 9396
imp 9397 89
imp 9398 89
imp 9386 9399
imp 9400 89
imp 9401 89
imp 262 9402
imp 9403 89
imp 9404 89
all 9405
imp 9406 89
imp 9407 89
all 9408
imp 9409 89
= 1 4194
add0 17
law 9412
refl 2281
law 9414
subst 9411 2281 17 9413 9415
subst 9410 17 2281 9416 1929
subst 9361 5 59 9383 9417
intro 9418
gen 9419
mp 9323 9324 9420
imp 3812 1893
all 9422
all 9423
imp 9424 3832
imp 9425 89
imp 9426 89
imp 262 9427
imp 9428 89
imp 9429 89
all 9430
imp 9431 89
imp 9432 89
all 9433
imp 9434 89
= 5 7114
imp 9436 89
imp 2428 9437
imp 9438 89
imp 9439 89
all 9440
imp 9441 89
imp 9435 9442
imp 3660 983
imp 9444 89
imp 9445 89
imp 262 9446
imp 9447 89
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
= 5 7107
imp 9455 89
imp 3109 9456
imp 9457 89
imp 9458 89
all 9459
imp 9460 89
imp 9454 9461
all 9462
spec 1055 142 1929
spec 9463 5 9464
spec 9443 1 9465
mp 3877 9466 1929
+ 810 2374
= 184 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 1893
all 9473
all 9474
+ 606 650
s 9476
* 9477 5
s 9478
= 3955 9479
imp 9480 89
all 9481
imp 9482 89
* 1 9479
+ 9484 3953
= 17 9485
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
imp 9483 9490
imp 9491 89
imp 9492 89
imp 9475 9493
imp 9494 89
imp 9495 89
imp 262 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 9501 89
all 9502
imp 9503 89
+ 1877 2444
= 184 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 2069
all 9510
all 9511
s 9228
* 9513 5
s 9514
= 752 9515
imp 9516 89
all 9517
imp 9518 89
* 1 9515
+ 9520 127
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
* 341 282
* 1467 599
= 9542 1
* 127 3433
* 142 924
= 9545 1469
subst 1264 5 3433 1929 3241
refl 9544
law 9548
subst 9546 3433 5 9547 9549
* 1 884
= 1 9545
= 9545 1
* 1045 282
spec 5153 282 5155
= 9542 7114
refl 9541
law 9557
subst 9556 341 1045 5160 9558
= 1 9542
spec 5166 282 5167
subst 9560 9541 9544 9561 9558
subst 9553 9541 9554 9559 9562
subst 9553 9554 9551 9555 9563
subst 9552 9544 9551 9564 9549
subst 9543 9554 9551 9555 9559
subst 9543 9551 9544 9565 9566
subst 9543 9544 163 9550 9567
imp 598 2069
all 9569
all 9570
* 8850 810
s 9572
+ 9573 1
= 9574 8928
imp 9575 89
all 9576
imp 9577 89
+ 8933 9572
= 17 9579
imp 9580 89
all 9581
imp 9582 89
imp 9583 89
imp 9578 9584
imp 9585 89
imp 9586 89
imp 9571 9587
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
s 148
+ 142 183
+ 282 127
s 9601
= 9602 1
+ 51 7772
+ 282 386
= 1 9605
= 9605 1
+ 51 17
+ 142 9608
+ 282 4152
= 9610 1
+ 51 148
+ 51 9601
= 9613 319
spec 7219 17 7220
refl 9612
law 9616
subst 9614 148 7772 9615 9617
+ 282 319
+ 51 2978
= 9619 9620
spec 7464 51 7465
spec 9621 17 9622
subst 9611 9612 9604 9618 9623
= 9605 2978
= 386 1
spec 7508 51 7509
= 1 4186
= 4186 1
= 4195 208
refl 2282
law 9631
subst 9630 2281 17 9413 9632
addS 17 0
law 9634
subst 9629 2282 183 9633 9635
refl 2045
law 9637
subst 9628 2045 183 9636 9638
subst 9626 2045 9608 9627 9639
refl 9600
law 9641
subst 9625 183 9608 9640 9642
subst 9607 9609 9604 9624 9643
subst 9606 9600 9604 9644 9642
+ 7772 51
+ 127 282
+ 9647 51
= 9648 1
+ 17 4154
+ 127 319
+ 51 128
= 9651 9652
+ 142 8
+ 5 143
= 9654 9655
all 9656
spec 34 17 1929
spec 9657 51 9658
spec 9653 142 9659
+ 17 4191
+ 127 2001
= 9662 128
spec 7219 51 7220
refl 9661
law 9665
subst 9663 4191 4154 9664 9666
+ 9647 1
+ 127 2978
= 9668 9669
= 7974 9654
all 9671
spec 23 17 1929
spec 9672 142 9673
spec 9670 51 9674
subst 9649 9661 9650 9667 9675
subst 9649 9650 9604 9660 9676
s 7772
= 1 9648
+ 7772 0
s 9680
+ 9647 0
s 9682
= 9683 208
add0 7772
law 9685
refl 9681
law 9687
subst 9684 9680 7772 9686 9688
addS 7772 0
law 9690
subst 9649 9681 9678 9689 9691
refl 9646
law 9693
subst 9679 9646 9678 9692 9694
= 9602 208
refl 9599
law 9697
subst 9696 148 7772 9615 9698
subst 9603 9678 9646 9695 9699
subst 9603 9646 9604 9677 9700
subst 9603 9604 9600 9645 9701
+ 810 606
= 184 9703
imp 9704 89
all 9705
imp 9706 89
imp 9707 1893
all 9708
all 9709
+ 606 282
s 9711
* 9712 5
s 9713
= 8825 9714
imp 9715 89
all 9716
imp 9717 89
* 1 9714
+ 9719 3337
= 17 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9718 9725
imp 9726 89
imp 9727 89
imp 9710 9728
imp 9729 89
imp 9730 89
imp 262 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
+ 1877 777
= 184 9740
imp 9741 89
all 9742
imp 9743 89
imp 9744 2069
all 9745
all 9746
s 1117
* 9748 5
s 9749
= 752 9750
imp 9751 89
all 9752
imp 9753 89
* 1 9750
+ 9755 127
= 17 9756
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
imp 9754 9761
imp 9762 89
imp 9763 89
imp 9747 9764
imp 9765 89
imp 9766 89
imp 262 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
s 9740
= 184 9776
imp 9777 89
all 9778
imp 9779 89
imp 9780 2069
all 9781
all 9782
s 9748
* 9784 5
s 9785
= 3663 9786
imp 9787 89
all 9788
imp 9789 89
* 1 9786
+ 9791 3661
= 17 9792
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 9790 9797
imp 9798 89
imp 9799 89
imp 9783 9800
imp 9801 89
imp 9802 89
imp 262 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9775 9811
imp 880 2160
all 9813
all 9814
* 127 1877
s 9816
+ 9817 1
= 9818 889
imp 9819 89
all 9820
imp 9821 89
+ 894 9816
= 17 9823
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
imp 9822 9828
imp 9829 89
imp 9830 89
imp 9815 9831
imp 9832 89
imp 9833 89
imp 262 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
all 9840
imp 9841 89
imp 8818 9842
all 9843
spec 917 282 1929
spec 9844 148 9845
spec 9812 341 9846
= 8963 9750
imp 9848 89
all 9849
imp 9850 89
+ 9755 7079
= 17 9852
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
imp 9851 9857
imp 9858 89
imp 9859 89
imp 9747 9860
imp 9861 89
imp 9862 89
imp 262 9863
imp 9864 89
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 2428 9871
spec 9872 1 1929
mp 2114 9873 1929
mp 9739 9847 9874
subst 9598 9599 9600 9702 9875
subst 9540 9541 163 9568 9876
intro 9877
mp 3878 1929 1929
intro 9879
intro 9880
mp 3880 1929 9881
intro 9882
dne 9883
mp 3878 9878 9884
intro 9885
mp 2114 1929 1929
intro 9887
intro 9888
mp 3880 1929 9889
intro 9890
dne 9891
mp 2114 9886 9892
intro 9893
mp 3881 9894 1929
mp 9504 1929 9895
intro 9896
gen 9897
mp 3883 9467 9898
intro 9899
dne 9900
intro 9901
gen 9902
intro 9903
gen 9904
mp 9268 9421 9905
intro 9906
gen 9907
gen 9908
gen 9909
mp 1163 9227 9910
intro 9911
= 649 3818
imp 9913 89
all 9914
imp 9915 89
+ 3823 142
= 17 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9916 9922
imp 9923 89
imp 9924 89
imp 3815 9925
imp 9926 89
imp 9927 89
imp 262 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
imp 3843 119
imp 9936 9937
all 9938
all 9939
imp 1084 9940
all 9941
= 649 249
imp 9943 89
all 9944
imp 9945 89
+ 254 142
= 17 9947
imp 9948 89
all 9949
imp 9950 89
imp 9951 89
imp 9946 9952
imp 9953 89
imp 9954 89
imp 3787 9955
imp 9956 89
imp 9957 89
imp 262 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 3798 119
imp 9966 9967
all 9968
all 9969
ind 1084
imp 9282 967
spec 969 17 1929
spec 9972 1 9973
mp 3798 9974 1929
subst 1275 1 51 9975 3762
spec 9972 5 9973
mp 9966 9977 1929
subst 1579 51 1 9976 9978
intro 9979
intro 9980
gen 9981
gen 9982
mp 9970 9971 9983
= 17 3855
imp 9985 89
imp 3854 9986
imp 9987 89
imp 9988 89
all 9989
= 752 3453
imp 9991 89
all 9992
imp 9993 89
+ 3458 127
= 17 9995
imp 9996 89
all 9997
imp 9998 89
imp 9999 89
imp 9994 10000
imp 10001 89
imp 10002 89
imp 3447 10003
imp 10004 89
imp 10005 89
imp 262 10006
imp 10007 89
imp 10008 89
all 10009
imp 10010 89
imp 10011 89
all 10012
imp 10013 89
imp 3039 3879
imp 10015 89
imp 10016 89
all 10017
imp 10018 89
imp 10014 10019
imp 880 1893
all 10021
all 10022
imp 10023 983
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
imp 2188 9437
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10034 10039
all 10040
spec 1055 127 1929
spec 10041 17 10042
spec 10020 5 10043
mp 9936 10044 1929
= 17 3433
imp 10046 89
imp 3039 10047
imp 10048 89
imp 10049 89
all 10050
= 649 3453
imp 10052 89
all 10053
imp 10054 89
+ 3458 142
= 17 10056
imp 10057 89
all 10058
imp 10059 89
imp 10060 89
imp 10055 10061
imp 10062 89
imp 10063 89
imp 3447 10064
imp 10065 89
imp 10066 89
imp 262 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
all 10073
imp 10074 89
= 752 3491
imp 10076 89
all 10077
imp 10078 89
+ 3496 127
= 17 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10079 10085
imp 10086 89
imp 10087 89
imp 3485 10088
imp 10089 89
imp 10090 89
imp 262 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
imp 3085 9437
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10099 10104
spec 9463 127 9464
spec 10105 5 10106
mp 10075 10107 1929
= 7090 1
mp 10046 1929 1929
intro 10110
intro 10111
mp 10048 1929 10112
intro 10113
dne 10114
subst 1344 17 3433 10115 6625
= 7090 7114
imp 3028 3060
imp 10118 89
imp 10119 89
imp 262 10120
imp 10121 89
imp 10122 89
all 10123
imp 10124 89
imp 10125 89
all 10126
imp 10127 89
= 2373 2446
imp 10129 89
all 10130
imp 10131 89
+ 2451 282
= 17 10133
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
imp 10132 10138
imp 10139 89
imp 10140 89
imp 3074 10141
imp 10142 89
imp 10143 89
imp 262 10144
imp 10145 89
imp 10146 89
all 10147
imp 10148 89
imp 10149 89
all 10150
imp 10151 89
imp 3085 1579
imp 10152 10153
imp 9083 119
imp 3223 10155
all 10156
spec 10157 5 1929
spec 10154 1 10158
= 127 283
imp 10160 89
imp 10128 10161
mp 10128 1929 1929
intro 10163
intro 10164
mp 10162 1929 10165
intro 10166
dne 10167
mp 10128 10159 10168
mp 3039 1929 1929
intro 10170
intro 10171
mp 10048 1929 10172
intro 10173
dne 10174
mp 3039 10169 10175
refl 283
law 10177
subst 10117 5 1 10176 10178
subst 10109 3433 17 10116 10179
mp 10160 1929 1929
intro 10181
intro 10182
mp 10162 1929 10183
intro 10184
dne 10185
subst 2987 283 17 10180 10186
mp 1855 1929 10187
intro 10188
gen 10189
mp 10051 10108 10190
intro 10191
dne 10192
mp 37 1929 10193
intro 10194
gen 10195
mp 9990 10045 10196
intro 10197
dne 10198
intro 10199
intro 10200
gen 10201
gen 10202
intro 10203
gen 10204
mp 9942 9984 10205
gen 10206
mp 1086 9912 10207
intro 10208
imp 9990 89
= 127 3433
imp 10211 89
imp 3039 10212
imp 10213 89
imp 10214 89
all 10215
imp 10216 89
* 650 17
s 10218
= 7 10219
imp 10220 89
all 10221
imp 10222 89
* 1 10219
+ 10224 5
= 127 10225
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
imp 10223 10230
imp 10231 89
imp 10232 89
all 10233
= 282 274
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 272 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
all 10244
spec 423 5 1929
spec 10245 1 10246
spec 421 127 10247
= 142 7114
imp 10249 89
imp 3085 10250
imp 10251 89
imp 10252 89
all 10253
imp 10254 89
spec 10253 1 1929
= 142 255
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
imp 253 10261
imp 10262 89
= 599 274
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
imp 272 10268
imp 10269 89
= 599 1094
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 1093 10275
imp 10276 89
imp 10270 10277
imp 1167 10278
all 10279
all 10280
= 184 1172
imp 10282 89
all 10283
imp 10284 89
+ 1177 17
= 142 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10285 10291
imp 10292 89
imp 10293 89
imp 10281 10294
imp 10295 89
imp 10296 89
imp 10263 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
spec 3037 17 1929
= 247 3285
imp 10304 89
all 10305
imp 10306 89
* 1 3285
+ 10308 51
= 127 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10307 10314
imp 10315 89
* 286 142
s 10317
= 1001 10318
imp 10319 89
all 10320
imp 10321 89
* 1 10318
+ 10323 999
= 282 10324
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
imp 10322 10329
imp 10330 89
imp 834 10331
imp 998 10332
all 10333
all 10334
imp 10335 10233
imp 10336 89
imp 10337 89
imp 10316 10338
imp 10339 89
spec 10300 5 1929
mp 10316 1929 1929
= 752 2444
imp 10343 89
all 10344
imp 10345 89
= 7 471
imp 10347 89
all 10348
imp 10349 89
* 1 471
+ 10351 5
= 599 10352
imp 10353 89
all 10354
imp 10355 89
imp 10356 89
imp 10350 10357
imp 10358 89
s 386
* 10360 282
s 10361
= 1089 10362
imp 10363 89
all 10364
imp 10365 89
* 1 10362
+ 10367 1087
= 599 10368
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
imp 10366 10373
imp 10374 89
imp 10359 10375
imp 10346 10376
* 286 599
s 10378
= 1880 10379
imp 10380 89
all 10381
imp 10382 89
* 1 10379
+ 10384 1878
= 606 10385
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 10383 10390
imp 10391 89
imp 615 10392
imp 3482 10393
all 10394
spec 10395 5 1929
spec 10377 1 10396
= 3728 2374
imp 10398 89
all 10399
imp 10400 89
= 7761 5
imp 10402 89
all 10403
imp 10404 89
imp 10405 3015
imp 6093 10406
spec 3162 599 3163
spec 10407 876 10408
mp 998 10409 1929
spec 117 599 1929
mp 10401 10410 10411
mp 3812 10397 10412
mp 834 10413 1929
intro 10414
intro 10415
gen 10416
gen 10417
mp 10335 1929 10418
mp 10232 10419 1929
intro 10420
mp 10337 10342 10421
intro 10422
mp 10340 10341 10423
intro 10424
mp 10302 10303 10425
intro 10426
mp 3039 1929 10427
* 3816 17
s 10429
= 926 10430
imp 10431 89
all 10432
imp 10433 89
* 1 10430
+ 10435 924
= 127 10436
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
imp 10434 10441
imp 10442 89
= 649 10430
imp 10444 89
all 10445
imp 10446 89
+ 10435 142
= 127 10448
imp 10449 89
all 10450
imp 10451 89
imp 10452 89
imp 10447 10453
imp 10454 89
* 3451 127
s 10456
= 2373 10457
imp 10458 89
all 10459
imp 10460 89
* 1 10457
+ 10462 282
= 142 10463
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
imp 10461 10468
imp 10469 89
= 7 10457
imp 10471 89
all 10472
imp 10473 89
+ 10462 5
= 142 10475
imp 10476 89
all 10477
imp 10478 89
imp 10479 89
imp 10474 10480
imp 10481 89
imp 10482 2987
imp 10470 10483
* 3489 142
s 10485
= 184 10486
imp 10487 89
all 10488
imp 10489 89
* 1 10486
+ 10491 17
= 282 10492
imp 10493 89
all 10494
imp 10495 89
imp 10496 89
imp 10490 10497
imp 10498 89
= 7 10486
imp 10500 89
all 10501
imp 10502 89
+ 10491 5
= 282 10504
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 10503 10509
imp 10510 89
imp 10511 119
imp 10499 10512
all 10513
= 184 471
imp 10515 89
all 10516
imp 10517 89
+ 10351 17
= 599 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10518 10524
imp 10525 89
imp 10359 119
imp 10526 10527
all 10528
all 10529
= 606 549
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 547 10535
imp 10536 89
= 606 704
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 703 10542
imp 10543 89
imp 10544 119
imp 10537 10545
all 10546
all 10547
all 10548
spec 717 17 1929
spec 10549 5 10550
spec 10530 648 10551
spec 10514 127 10552
spec 10484 3433 10553
mp 10455 10554 1929
= 2373 650
imp 10556 89
all 10557
imp 10558 89
= 3091 876
imp 10560 89
all 10561
imp 10562 89
* 876 127
s 10564
= 7 10565
imp 10566 89
all 10567
imp 10568 89
* 1 10565
+ 10570 5
= 142 10571
imp 10572 89
all 10573
imp 10574 89
imp 10575 89
imp 10569 10576
imp 10577 89
= 847 10457
imp 10579 89
all 10580
imp 10581 89
+ 10462 845
= 142 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10582 10588
imp 10589 89
imp 10578 10590
imp 10563 10591
imp 3812 10332
all 10593
spec 10594 142 1929
spec 10592 1 10595
spec 107 648 1929
mp 10559 10596 10597
mp 10232 10598 1929
mp 10443 10555 10599
mp 10211 10428 10600
intro 10601
mp 10214 10256 10602
intro 10603
mp 10255 1929 10604
intro 10605
gen 10606
mp 10234 10248 10607
intro 10608
dne 10609
intro 10610
mp 982 1929 1929
intro 10612
intro 10613
mp 984 1929 10614
intro 10615
dne 10616
mp 982 10611 10617
intro 10618
mp 883 1929 1929
intro 10620
intro 10621
mp 984 1929 10622
intro 10623
dne 10624
mp 883 10619 10625
intro 10626
mp 985 1929 1929
intro 10628
intro 10629
mp 987 1929 10630
intro 10631
dne 10632
mp 985 10627 10633
intro 10634
mp 262 1929 1929
intro 10636
intro 10637
mp 987 1929 10638
intro 10639
dne 10640
mp 262 10635 10641
intro 10642
mp 988 10643 1929
mp 10217 1929 10644
intro 10645
gen 10646
mp 990 1929 10647
intro 10648
dne 10649
mp 10210 1929 10650
intro 10651
gen 10652
mp 993 1929 10653
intro 10654
dne 10655
intro 10656
gen 10657
gen 10658
gen 10659
mp 1056 10209 10660
intro 10661
= 17 51
= 649 3285
imp 10664 89
all 10665
imp 10666 89
+ 10308 142
= 127 10668
imp 10669 89
all 10670
imp 10671 89
imp 10672 89
imp 10667 10673
imp 10674 89
= 7 3285
imp 10676 89
all 10677
imp 10678 89
+ 10308 5
= 127 10680
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 10679 10685
imp 10686 89
imp 10687 6037
imp 10675 10688
= 184 3296
imp 10690 89
all 10691
imp 10692 89
* 1 3296
+ 10694 17
= 142 10695
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 10693 10700
imp 10701 89
= 7 3296
imp 10703 89
all 10704
imp 10705 89
+ 10694 5
= 142 10707
imp 10708 89
all 10709
imp 10710 89
imp 10711 89
imp 10706 10712
imp 10713 89
imp 10714 119
imp 10702 10715
all 10716
= 599 549
imp 10718 89
all 10719
imp 10720 89
imp 10721 89
imp 547 10722
imp 10723 89
= 599 704
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 703 10729
imp 10730 89
imp 10731 119
imp 10724 10732
all 10733
all 10734
all 10735
spec 717 5 1929
spec 10736 1 10737
spec 715 0 10738
spec 10717 17 10739
spec 10689 51 10740
mp 954 10741 1929
mp 262 10742 1929
intro 10743
mp 954 1929 1929
intro 10745
intro 10746
mp 956 1929 10747
intro 10748
dne 10749
mp 954 10744 10750
intro 10751
mp 942 1929 1929
intro 10753
intro 10754
mp 956 1929 10755
intro 10756
dne 10757
mp 942 10752 10758
intro 10759
mp 957 1929 1929
intro 10761
intro 10762
mp 959 1929 10763
intro 10764
dne 10765
mp 957 10760 10766
intro 10767
mp 959 1929 10638
intro 10769
dne 10770
mp 262 10768 10771
intro 10772
mp 960 10773 1929
mp 10663 1929 10774
intro 10775
gen 10776
mp 962 1929 10777
intro 10778
dne 10779
mp 8719 1929 10780
intro 10781
gen 10782
mp 965 1929 10783
intro 10784
dne 10785
intro 10786
gen 10787
gen 10788
mp 970 10662 10789
intro 10790
imp 994 89
all 10792
imp 10793 89
imp 921 10794
all 10795
imp 966 89
all 10797
imp 10798 89
ind 921
spec 10797 51 1929
mp 317 10801 8797
intro 10802
mp 10799 10800 10803
imp 3843 89
all 10805
imp 10806 89
spec 10805 4183 1929
s 3269
+ 10809 1
= 10810 3818
imp 10811 89
all 10812
imp 10813 89
+ 3823 3269
= 17 10815
imp 10816 89
all 10817
imp 10818 89
imp 10819 89
imp 10814 10820
imp 10821 89
imp 10822 89
imp 3815 10823
imp 10824 89
imp 10825 89
imp 262 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
imp 10831 89
all 10832
imp 10833 89
imp 1044 10834
s 7156
+ 10836 1
= 10837 889
imp 10838 89
all 10839
imp 10840 89
+ 894 7156
= 17 10842
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
imp 10841 10847
imp 10848 89
imp 10849 89
imp 3866 10850
imp 10851 89
imp 10852 89
imp 262 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
all 10859
imp 10860 89
imp 1116 10861
all 10862
spec 917 17 1929
spec 10863 5 10864
spec 10835 1 10865
mp 875 10866 1929
mp 914 10808 10867
intro 10868
mp 10807 1929 10869
intro 10870
gen 10871
mp 920 1929 10872
intro 10873
dne 10874
intro 10875
gen 10876
mp 10796 10804 10877
gen 10878
mp 923 10791 10879
intro 10880
s 4735
+ 10882 1
= 10883 3818
imp 10884 89
all 10885
imp 10886 89
+ 3823 4735
= 17 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
imp 10895 89
imp 3815 10896
imp 10897 89
imp 10898 89
imp 262 10899
imp 10900 89
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
all 10905
imp 10906 89
s 4832
+ 10908 1
= 10909 3453
imp 10910 89
all 10911
imp 10912 89
+ 3458 4832
= 17 10914
imp 10915 89
all 10916
imp 10917 89
imp 10918 89
imp 10913 10919
imp 10920 89
imp 10921 89
imp 3447 10922
imp 10923 89
imp 10924 89
imp 262 10925
imp 10926 89
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
= 7 468
imp 10934 89
all 10935
imp 10936 89
* 1 468
+ 10938 5
= 599 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10937 10944
imp 10945 89
imp 10946 281
imp 3444 10947
all 10948
all 10949
imp 10950 89
imp 10921 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 615 281
imp 3482 10959
all 10960
all 10961
imp 10962 89
imp 10087 10963
imp 10964 89
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
all 10969
imp 10970 89
= 810 779
imp 10972 89
all 10973
imp 10974 89
imp 10975 89
imp 776 10976
imp 10977 89
imp 10978 281
imp 770 10979
all 10980
all 10981
imp 10982 89
imp 766 10983
imp 10984 89
imp 10985 89
all 10986
imp 10987 89
imp 10988 89
all 10989
imp 10990 89
all 10991
all 10992
spec 802 5 1929
spec 10993 1 10994
spec 800 386 10995
spec 10971 1704 10996
* 599 777
s 10998
+ 10999 1
= 11000 3491
imp 11001 89
all 11002
imp 11003 89
+ 3496 10998
= 17 11005
imp 11006 89
all 11007
imp 11008 89
imp 11009 89
imp 11004 11010
imp 11011 89
imp 11012 89
imp 3485 11013
imp 11014 89
imp 11015 89
imp 262 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
* 606 810
s 11025
+ 11026 1
= 11027 3535
imp 11028 89
all 11029
imp 11030 89
+ 3540 11025
= 17 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 11031 11037
imp 11038 89
imp 11039 89
imp 3532 11040
imp 11041 89
imp 11042 89
imp 262 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
= 127 255
imp 11052 89
all 11053
imp 11054 89
imp 11055 89
imp 253 11056
imp 11057 89
= 282 1885
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
imp 1884 11063
imp 11064 89
imp 10241 11065
imp 3482 11066
all 11067
all 11068
= 127 11005
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11004 11074
imp 11075 89
imp 11076 89
imp 11069 11077
imp 11078 89
imp 11079 89
imp 11058 11080
imp 11081 89
imp 11082 89
all 11083
imp 11084 89
spec 11049 5 1929
spec 11083 1 1929
= 247 3296
imp 11088 89
all 11089
imp 11090 89
+ 10694 51
= 142 11092
imp 11093 89
all 11094
imp 11095 89
imp 11096 89
imp 11091 11097
imp 11098 89
= 319 876
imp 11100 89
all 11101
imp 11102 89
= 319 2374
imp 11104 89
all 11105
imp 11106 89
= 7 3350
imp 11108 89
all 11109
imp 11110 89
* 1 3350
+ 11112 5
= 282 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11111 11118
imp 11119 89
imp 11120 10687
imp 11107 11121
spec 10949 0 1929
spec 11122 51 11123
spec 323 282 1929
mp 11103 11124 11125
mp 11099 11126 1929
mp 262 1929 11127
= 5 606
imp 11129 89
* 286 282
s 11131
= 1089 11132
imp 11133 89
all 11134
imp 11135 89
* 1 11132
+ 11137 1087
= 599 11138
imp 11139 89
all 11140
imp 11141 89
imp 11142 89
imp 11136 11143
imp 11144 89
+ 286 1
= 11146 2444
imp 11147 89
all 11148
imp 11149 89
+ 10360 1
= 11151 2515
imp 11152 89
all 11153
imp 11154 89
* 10360 599
s 11156
= 7 11157
imp 11158 89
all 11159
imp 11160 89
* 1 11157
+ 11162 5
= 606 11163
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11161 11168
imp 11169 89
* 10360 142
s 11171
= 7 11172
imp 11173 89
all 11174
imp 11175 89
* 1 11172
+ 11177 5
= 282 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11176 11183
imp 11184 89
imp 11170 11185
imp 11155 11186
imp 786 10946
imp 3529 11188
all 11189
spec 11190 6 1929
spec 11187 7481 11191
= 11151 6
imp 11193 89
all 11194
imp 11195 89
imp 3015 11196
spec 190 6 1929
spec 11197 606 11198
mp 1167 11199 1929
mp 11150 11192 11200
* 386 599
s 11202
= 7 11203
imp 11204 89
all 11205
imp 11206 89
* 1 11203
+ 11208 5
= 606 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11207 11214
imp 11215 89
= 1880 11157
imp 11217 89
all 11218
imp 11219 89
+ 11162 1878
= 606 11221
imp 11222 89
all 11223
imp 11224 89
imp 11225 89
imp 11220 11226
imp 11227 89
imp 11216 11228
imp 6119 11229
* 286 606
s 11231
= 2056 11232
imp 11233 89
all 11234
imp 11235 89
* 1 11232
+ 11237 2054
= 777 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11236 11243
imp 11244 89
imp 786 11245
imp 2440 11246
all 11247
spec 11248 5 1929
spec 11230 1 11249
mp 1167 11250 1929
all 11190
imp 3574 820
all 11253
all 11254
= 752 2515
imp 11256 89
all 11257
imp 11258 89
imp 711 11216
imp 11259 11260
imp 11255 11261
s 2144
= 184 11263
imp 11264 89
all 11265
imp 11266 89
* 183 810
s 11268
= 7 11269
imp 11270 89
all 11271
imp 11272 89
* 1 11269
+ 11274 5
= 1877 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11273 11280
imp 11281 89
imp 11282 786
imp 11267 11283
all 11284
all 11285
imp 10946 786
imp 3529 11287
imp 11286 11288
all 11289
* 183 1877
s 11291
= 7 11292
imp 11293 89
all 11294
imp 11295 89
* 1 11292
+ 11297 5
= 2053 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11296 11303
imp 11304 89
imp 11305 819
imp 598 11306
all 11307
all 11308
imp 615 819
imp 827 11310
imp 11309 11311
all 11312
all 11313
* 183 2053
s 11315
= 7 11316
imp 11317 89
all 11318
imp 11319 89
* 1 11316
+ 11321 5
= 2144 11322
imp 11323 89
all 11324
imp 11325 89
imp 11326 89
imp 11320 11327
imp 11328 89
= 1877 608
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 605 11334
imp 11335 89
imp 11329 11336
imp 598 11337
all 11338
all 11339
= 777 730
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 728 11345
imp 11346 89
imp 11347 11282
imp 827 11348
imp 11340 11349
all 11350
all 11351
all 11352
* 183 2144
s 11354
= 7 11355
imp 11356 89
all 11357
imp 11358 89
* 1 11355
+ 11360 5
= 2217 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11359 11366
imp 11367 89
imp 11368 615
imp 598 11369
all 11370
all 11371
imp 834 11305
imp 827 11373
imp 11372 11374
all 11375
all 11376
all 11377
all 11378
= 2567 812
imp 11380 89
all 11381
imp 11382 89
imp 11383 89
imp 809 11384
imp 11385 89
imp 11386 615
imp 598 11387
all 11388
all 11389
= 2144 608
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 605 11395
imp 11396 89
imp 834 11397
imp 827 11398
imp 11390 11399
all 11400
all 11401
all 11402
all 11403
all 11404
spec 843 282 1929
spec 11405 142 11406
spec 11379 127 11407
spec 11353 17 11408
spec 11314 2374 11409
spec 11290 5 11410
spec 11262 1 11411
mp 11252 11412 1929
mp 3444 11413 1929
mp 281 11414 1929
mp 10946 11251 11415
mp 11145 11201 11416
intro 11417
= 25 777
imp 11419 89
all 11420
imp 11421 89
imp 1580 3015
imp 136 11423
spec 225 5 1929
spec 11424 606 11425
= 752 6
imp 11427 89
all 11428
imp 11429 89
imp 11430 136
spec 355 5 1929
spec 11431 606 11432
mp 3444 11433 1929
mp 11422 11426 11434
mp 11130 11435 1929
mp 1167 11418 11436
mp 1101 1929 11437
intro 11438
* 17 1877
s 11440
+ 11441 1
s 6
* 11443 142
s 11444
= 11442 11445
imp 11446 89
all 11447
imp 11448 89
* 1 11445
+ 11450 11440
= 282 11451
imp 11452 89
all 11453
imp 11454 89
imp 11455 89
imp 11449 11456
imp 11457 89
subst 1264 5 606 1929 3241
* 3578 142
s 11460
= 1880 11461
imp 11462 89
all 11463
imp 11464 89
* 1 11461
+ 11466 1878
= 282 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
imp 11465 11472
imp 11473 89
* 2444 127
s 11475
= 7 11476
imp 11477 89
all 11478
imp 11479 89
* 1 11476
+ 11481 5
= 142 11482
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 11480 11487
imp 11488 89
= 3205 11476
imp 11490 89
all 11491
imp 11492 89
+ 11481 606
= 142 11494
imp 11495 89
all 11496
imp 11497 89
imp 11498 89
imp 11493 11499
imp 11500 89
* 2515 142
s 11502
= 2779 11503
imp 11504 89
all 11505
imp 11506 89
* 1 11503
+ 11508 777
= 282 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11507 11514
imp 11515 89
= 7 11503
imp 11517 89
all 11518
imp 11519 89
+ 11508 5
= 282 11521
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 11520 11526
imp 11527 89
imp 11528 6431
imp 11516 11529
* 3525 282
s 11531
= 184 11532
imp 11533 89
all 11534
imp 11535 89
* 1 11532
+ 11537 17
= 599 11538
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
imp 11536 11543
imp 11544 89
= 7 11532
imp 11546 89
all 11547
imp 11548 89
+ 11537 5
= 599 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11549 11555
imp 11556 89
imp 11557 119
imp 11545 11558
all 11559
= 184 11203
imp 11561 89
all 11562
imp 11563 89
+ 11208 17
= 606 11565
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
imp 11564 11570
imp 11571 89
imp 11216 119
imp 11572 11573
all 11574
all 11575
= 777 549
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
imp 547 11581
imp 11582 89
= 777 704
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 703 11588
imp 11589 89
imp 11590 119
imp 11583 11591
all 11592
all 11593
all 11594
spec 717 127 1929
spec 11595 17 11596
spec 11576 606 11597
spec 11560 599 11598
spec 11530 1 11599
* 2444 282
s 11601
= 3205 11602
imp 11603 89
all 11604
imp 11605 89
* 1 11602
+ 11607 606
= 599 11608
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
imp 11606 11613
imp 11614 89
= 2779 2444
imp 11616 89
all 11617
imp 11618 89
= 2807 2515
imp 11620 89
all 11621
imp 11622 89
* 2515 599
s 11624
= 7 11625
imp 11626 89
all 11627
imp 11628 89
* 1 11625
+ 11630 5
= 606 11631
imp 11632 89
all 11633
imp 11634 89
imp 11635 89
imp 11629 11636
imp 11637 89
imp 11638 11528
imp 11623 11639
spec 11190 606 1929
spec 11640 599 11641
spec 107 2374 1929
mp 11619 11642 11643
mp 11615 11644 1929
mp 11501 11600 11645
= 184 512
imp 11647 89
all 11648
imp 11649 89
* 1 512
+ 11651 17
= 282 11652
imp 11653 89
all 11654
imp 11655 89
imp 11656 89
imp 11650 11657
imp 11658 89
subst 11659 5 606 1929 1929
mp 11489 11646 11660
subst 11474 599 1 11661 1929
subst 11458 606 5 11459 11662
mp 1101 1929 11663
intro 11664
mp 11130 11439 11665
intro 11666
dne 11667
intro 11668
intro 11669
gen 11670
gen 11671
mp 3447 1929 11672
mp 10921 11673 1929
intro 11674
mp 10924 11128 11675
intro 11676
mp 10927 11087 11677
intro 11678
mp 11085 11086 11679
intro 11680
intro 11681
mp 10950 1929 1929
intro 11683
intro 11684
mp 10952 1929 11685
intro 11686
dne 11687
mp 10950 11682 11688
intro 11689
mp 10921 1929 1929
intro 11691
intro 11692
mp 10952 1929 11693
intro 11694
dne 11695
mp 10921 11690 11696
intro 11697
mp 10953 11698 1929
mp 11051 1929 11699
intro 11700
gen 11701
mp 10955 1929 11702
intro 11703
dne 11704
mp 11024 1929 11705
intro 11706
gen 11707
mp 10958 10997 11708
intro 11709
dne 11710
intro 11711
mp 766 1929 1929
intro 11713
intro 11714
mp 865 1929 11715
intro 11716
dne 11717
mp 766 11712 11718
intro 11719
mp 863 1929 1929
intro 11721
intro 11722
mp 865 1929 11723
intro 11724
dne 11725
mp 863 11720 11726
intro 11727
mp 866 1929 1929
intro 11729
intro 11730
mp 868 1929 11731
intro 11732
dne 11733
mp 866 11728 11734
intro 11735
mp 868 1929 10638
intro 11737
dne 11738
mp 262 11736 11739
intro 11740
mp 869 11741 1929
mp 10933 1929 11742
intro 11743
gen 11744
mp 871 1929 11745
intro 11746
dne 11747
mp 10907 1929 11748
intro 11749
gen 11750
mp 874 1929 11751
intro 11752
dne 11753
intro 11754
gen 11755
gen 11756
gen 11757
mp 918 10881 11758
intro 11759
* 386 606
s 11761
= 7 11762
imp 11763 89
all 11764
imp 11765 89
* 1 11762
+ 11767 5
= 777 11768
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
imp 11766 11773
imp 11774 89
imp 11775 89
all 11776
imp 819 89
all 11778
imp 11779 89
= 1877 274
imp 11781 89
all 11782
imp 11783 89
imp 11784 89
imp 272 11785
imp 11786 89
imp 11787 89
all 11788
imp 11789 89
all 11790
spec 423 599 1929
spec 11791 282 11792
spec 11780 5 11793
= 184 11762
imp 11795 89
all 11796
imp 11797 89
+ 11767 17
= 777 11799
imp 11800 89
all 11801
imp 11802 89
imp 11803 89
imp 11798 11804
imp 11805 89
* 648 777
s 11807
= 7 11808
imp 11809 89
all 11810
imp 11811 89
* 1 11808
+ 11813 5
= 810 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11812 11819
imp 11820 89
* 648 599
s 11822
= 184 11823
imp 11824 89
all 11825
imp 11826 89
* 1 11823
+ 11828 17
= 606 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11827 11834
imp 11835 89
= 7 11823
imp 11837 89
all 11838
imp 11839 89
+ 11828 5
= 606 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11840 11846
imp 11847 89
imp 11848 119
imp 11836 11849
* 650 606
s 11851
= 184 11852
imp 11853 89
all 11854
imp 11855 89
* 1 11852
+ 11857 17
= 777 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11856 11863
imp 11864 89
= 7 11852
imp 11866 89
all 11867
imp 11868 89
+ 11857 5
= 777 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11869 11875
imp 11876 89
imp 11877 119
imp 11865 11878
all 11879
* 386 777
s 11881
= 184 11882
imp 11883 89
all 11884
imp 11885 89
* 1 11882
+ 11887 17
= 810 11888
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
imp 11886 11893
imp 11894 89
= 7 11882
imp 11896 89
all 11897
imp 11898 89
+ 11887 5
= 810 11900
imp 11901 89
all 11902
imp 11903 89
imp 11904 89
imp 11899 11905
imp 11906 89
imp 11907 119
imp 11895 11908
all 11909
all 11910
= 1877 549
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
imp 547 11916
imp 11917 89
= 1877 704
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
imp 703 11923
imp 11924 89
imp 11925 119
imp 11918 11926
all 11927
all 11928
all 11929
spec 717 282 1929
spec 11930 142 11931
spec 11911 17 11932
spec 11880 1 11933
spec 11850 5 11934
imp 11821 11848
imp 3025 11936
imp 770 11283
all 11938
spec 11939 17 1929
spec 11937 1 11940
mp 2995 11941 1929
mp 11775 11942 1929
mp 10359 11935 11943
mp 10526 11944 1929
subst 11821 1 5 11945 1929
mp 11806 1929 11946
intro 11947
gen 11948
mp 11777 11794 11949
intro 11950
dne 11951
intro 11952
intro 11953
intro 11954
gen 11955
gen 11956
gen 11957
gen 11958
gen 11959
gen 11960
gen 11961
mp 844 11760 11962
intro 11963
imp 451 371
imp 332 11965
all 11966
+ 282 17
+ 11968 1
= 11969 5
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
imp 11976 89
imp 332 11977
imp 11978 89
imp 11979 89
all 11980
+ 599 127
+ 11982 1
= 11983 5
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 374 11988
imp 11989 89
imp 11990 89
imp 332 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
spec 384 128 1929
spec 11996 5 11997
imp 819 281
imp 998 11999
all 12000
all 12001
imp 12002 89
imp 1068 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 786 737
imp 770 12012
all 12013
all 12014
imp 12015 89
all 12016
imp 2986 371
imp 332 12018
all 12019
imp 819 737
imp 998 12021
all 12022
all 12023
imp 12024 89
all 12025
imp 12026 89
imp 6301 12027
imp 12020 12028
imp 332 12029
= 3728 5
imp 12031 89
all 12032
imp 12033 89
imp 11282 737
imp 598 12035
all 12036
all 12037
imp 12038 89
all 12039
imp 12040 89
imp 12034 12041
imp 374 12042
imp 332 12043
all 12044
= 2053 608
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 605 12050
imp 12051 89
imp 12052 737
imp 598 12053
all 12054
all 12055
imp 12056 89
all 12057
imp 12058 89
imp 10405 12059
imp 374 12060
imp 332 12061
all 12062
all 12063
spec 750 142 1929
spec 12064 127 12065
spec 12045 17 12066
spec 12030 1 12067
mp 332 12068 1929
mp 11967 12069 1929
= 2978 11968
imp 12071 89
all 12072
imp 12073 89
= 3719 11982
imp 12075 89
all 12076
imp 12077 89
imp 11987 6301
imp 12078 12079
= 3728 17
imp 12081 89
all 12082
imp 12083 89
imp 123 12034
imp 12084 12085
all 12086
spec 140 142 1929
spec 12087 7853 12088
spec 12080 1 12089
= 7853 7853
spec 12072 5 1929
refl 7853
law 12093
mp 12091 12092 12094
intro 12095
mp 12074 12090 12096
mp 11973 12097 1929
mp 2982 12070 12098
= 2373 1172
imp 12100 89
all 12101
imp 12102 89
+ 1177 282
= 17 12104
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 12103 12109
imp 12110 89
imp 11282 281
imp 1167 12112
all 12113
all 12114
imp 12115 89
imp 12111 12116
imp 12117 89
imp 12118 89
all 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
s 3937
= 649 12125
imp 12126 89
all 12127
imp 12128 89
* 1 12125
+ 12130 142
= 5 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12129 12136
imp 12137 89
= 142 10939
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 10937 12143
imp 12144 89
= 127 10939
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 10937 12150
imp 12151 89
imp 12145 12152
imp 998 12153
all 12154
all 12155
imp 12156 89
imp 12138 12157
imp 12158 89
imp 12159 89
all 12160
imp 2986 503
imp 332 12162
all 12163
imp 6305 584
imp 332 12165
all 12166
* 876 142
s 12168
= 184 12169
imp 12170 89
all 12171
imp 12172 89
* 1 12169
+ 12174 17
= 5 12175
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 12173 12180
imp 12181 89
= 282 608
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 605 12187
imp 12188 89
imp 12189 622
imp 1167 12190
all 12191
all 12192
imp 12193 89
imp 12182 12194
imp 12195 89
imp 12196 89
all 12197
imp 12198 89
imp 367 12199
imp 12167 12200
imp 580 12201
imp 367 455
imp 332 12203
all 12204
= 5 10519
imp 12206 89
all 12207
imp 12208 89
imp 12209 89
imp 10518 12210
imp 12211 89
= 599 779
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 776 12217
imp 12218 89
= 127 779
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 776 12224
imp 12225 89
imp 12219 12226
imp 598 12227
all 12228
all 12229
imp 12230 89
imp 12212 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
imp 451 12236
imp 12205 12237
imp 447 12238
all 12239
spec 638 1 1929
spec 637 5 12241
spec 12240 127 12242
spec 12202 17 12243
mp 328 12244 1929
mp 12164 12245 1929
= 11983 17
imp 12247 89
all 12248
imp 12249 89
= 128 11982
imp 12251 89
all 12252
imp 12253 89
+ 606 142
= 143 12255
imp 12256 89
all 12257
imp 12258 89
+ 12255 1
= 12260 5
imp 12261 89
all 12262
imp 12263 89
imp 12264 722
imp 12259 12265
spec 8681 11968 8682
spec 12266 5 12267
+ 17 282
= 12269 11968
spec 12252 282 1929
spec 7508 282 7509
mp 12270 12271 12272
intro 12273
mp 12254 12268 12274
mp 12250 12275 1929
mp 132 12246 12276
= 3091 2376
imp 12278 89
all 12279
imp 12280 89
+ 2381 599
= 17 12282
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 12281 12287
imp 12288 89
imp 11305 281
imp 2369 12290
all 12291
all 12292
imp 12293 89
imp 12289 12294
imp 12295 89
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
all 12300
imp 12301 89
spec 12300 1 1929
imp 819 12152
imp 998 12304
all 12305
all 12306
imp 12307 89
imp 12138 12308
imp 12309 89
spec 12119 17 1929
mp 12138 1929 1929
= 282 11209
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 11207 12317
imp 12318 89
= 142 11209
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 11207 12324
imp 12325 89
imp 12319 12326
imp 6093 12327
= 282 779
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 776 12333
imp 12334 89
imp 12219 12335
imp 2369 12336
all 12337
spec 12338 5 1929
spec 12328 1 12339
mp 998 12340 1929
* 386 810
s 12342
= 7 12343
imp 12344 89
all 12345
imp 12346 89
* 1 12343
+ 12348 5
= 1877 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12347 12354
imp 12355 89
imp 12356 12319
imp 6093 12357
imp 11305 12219
imp 2369 12359
all 12360
spec 12361 5 1929
spec 12358 1 12362
mp 998 12363 1929
mp 819 12364 1929
mp 12145 12341 12365
intro 12366
intro 12367
gen 12368
gen 12369
mp 12307 12312 12370
intro 12371
mp 12310 12311 12372
intro 12373
mp 12121 12303 12374
intro 12375
intro 12376
mp 12156 1929 1929
intro 12378
intro 12379
mp 12158 1929 12380
intro 12381
dne 12382
mp 12156 12377 12383
intro 12384
intro 12312
intro 12386
mp 12158 1929 12387
intro 12388
dne 12389
mp 12138 12385 12390
intro 12391
mp 12159 12392 1929
mp 12302 1929 12393
intro 12394
gen 12395
mp 12161 12277 12396
intro 12397
dne 12398
mp 12124 1929 12399
intro 12400
gen 12401
mp 12017 12099 12402
intro 12403
dne 12404
intro 12405
mp 11973 1929 1929
intro 12407
intro 12408
mp 11975 1929 12409
intro 12410
dne 12411
mp 11973 12406 12412
intro 12413
mp 11967 1929 1929
intro 12415
intro 12416
mp 11975 1929 12417
intro 12418
dne 12419
mp 11967 12414 12420
intro 12421
mp 11976 1929 1929
intro 12423
intro 12424
mp 11978 1929 12425
intro 12426
dne 12427
mp 11976 12422 12428
intro 12429
mp 332 1929 1929
intro 12431
intro 12432
mp 11978 1929 12433
intro 12434
dne 12435
mp 332 12430 12436
intro 12437
mp 11979 12438 1929
mp 12011 1929 12439
intro 12440
gen 12441
mp 11981 11998 12442
intro 12443
dne 12444
gen 12445
gen 12446
gen 12447
gen 12448
mp 803 11964 12449
intro 12450
imp 786 12152
imp 1622 12452
all 12453
all 12454
imp 12455 89
all 12456
imp 12457 89
imp 367 12458
all 12459
spec 12459 5 1929
mp 3369 12461 3425
intro 12462
= 184 648
imp 12464 89
all 12465
imp 12466 89
imp 12467 12452
all 12468
all 12469
imp 12470 89
all 12471
imp 12472 89
imp 510 12473
imp 12459 12474
all 12475
= 2 17
imp 12477 89
all 12478
imp 12479 89
imp 266 738
all 12481
all 12482
imp 12483 89
all 12484
imp 12485 89
imp 12480 12486
ind 12459
= 0 274
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 272 12493
imp 12494 89
imp 10946 12495
imp 266 12496
all 12497
all 12498
spec 12484 0 1929
= 752 0
imp 12501 89
all 12502
imp 12503 89
imp 112 3015
imp 12504 12505
spec 3162 0 3163
spec 12506 5 12507
mp 266 12508 1929
spec 112 5 1929
mp 12480 12509 12510
mp 3154 3155 12511
intro 12512
dne 12513
intro 12514
intro 12515
gen 12516
gen 12517
mp 12499 12500 12518
intro 12519
intro 12520
mp 12487 12488 12521
mp 367 1929 1929
= 184 650
imp 12524 89
all 12525
imp 12526 89
imp 819 622
imp 12527 12528
all 12529
all 12530
imp 12531 89
all 12532
imp 12533 89
imp 11216 89
all 12535
imp 786 89
all 12537
imp 12538 89
= 810 274
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 272 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
all 12549
spec 423 282 1929
spec 12550 142 12551
spec 12539 5 12552
imp 11282 12226
imp 880 12554
all 12555
all 12556
imp 12557 89
all 12558
imp 12559 89
* 648 282
s 12561
= 184 12562
imp 12563 89
all 12564
imp 12565 89
* 1 12562
+ 12567 17
= 5 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 12566 12573
imp 12574 89
imp 12335 12226
imp 770 12576
all 12577
all 12578
imp 12579 89
imp 12575 12580
imp 12581 89
imp 12582 89
all 12583
imp 2986 1689
imp 332 12585
all 12586
* 650 599
s 12588
= 184 12589
imp 12590 89
all 12591
imp 12592 89
* 1 12589
+ 12594 17
= 5 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12593 12600
imp 12601 89
= 599 812
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 809 12607
imp 12608 89
= 127 812
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
imp 809 12614
imp 12615 89
imp 12609 12616
imp 998 12617
all 12618
all 12619
imp 12620 89
imp 12602 12621
imp 12622 89
imp 12623 89
all 12624
imp 12625 89
imp 2986 12626
imp 12587 12627
imp 1832 12628
imp 367 2136
imp 332 12630
all 12631
= 5 11799
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 11798 12637
imp 12638 89
= 606 11275
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
imp 11273 12644
imp 12645 89
= 127 11275
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 11273 12651
imp 12652 89
imp 12646 12653
imp 598 12654
all 12655
all 12656
imp 12657 89
imp 12639 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
imp 6305 12663
imp 12632 12664
imp 2838 12665
all 12666
= 777 608
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 605 12672
imp 12673 89
imp 12674 622
imp 598 12675
all 12676
all 12677
imp 12678 89
imp 594 12679
imp 12680 89
imp 12681 89
all 12682
imp 12683 89
imp 367 12684
imp 587 12685
imp 580 12686
all 12687
all 12688
spec 638 5 1929
spec 12689 127 12690
spec 12667 17 12691
spec 12629 1 12692
mp 447 12693 1929
= 8 606
imp 12695 89
all 12696
imp 12697 89
imp 12698 1689
imp 332 12699
spec 12700 1 1929
mp 332 12701 1929
= 143 599
imp 12703 89
all 12704
imp 12705 89
imp 2982 123
imp 5384 12707
spec 140 1 1929
spec 139 127 12709
spec 12708 282 12710
mp 451 12711 1929
mp 12706 12712 1929
mp 6305 12702 12713
intro 12714
intro 12715
gen 12716
mp 458 12694 12717
= 3728 142
imp 12719 89
all 12720
imp 12721 89
imp 10405 123
imp 11422 12723
spec 139 599 12709
spec 12724 127 12725
* 648 606
s 12727
= 7 12728
imp 12729 89
all 12730
imp 12731 89
* 1 12728
+ 12733 5
= 777 12734
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 12732 12739
imp 12740 89
= 8 777
imp 12742 89
all 12743
imp 12744 89
imp 12741 12745
= 8 810
imp 12747 89
all 12748
imp 12749 89
imp 819 12750
all 12751
= 8 1877
imp 12753 89
all 12754
imp 12755 89
imp 11787 12756
all 12757
all 12758
spec 643 599 1929
spec 12759 282 12760
spec 12752 17 12761
spec 12746 1 12762
mp 11216 12763 1929
mp 12698 12726 12764
mp 12722 12765 1929
mp 451 12718 12766
imp 11305 12616
imp 3812 12768
all 12769
all 12770
imp 12771 89
all 12772
imp 12773 89
spec 12772 1 1929
= 5 282
imp 12776 89
= 752 606
imp 12778 89
all 12779
imp 12780 89
= 599 11900
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
imp 11899 12786
imp 12787 89
= 142 11900
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 11899 12793
imp 12794 89
imp 12788 12795
imp 12781 12796
= 282 11275
imp 12798 89
all 12799
imp 12800 89
imp 12801 89
imp 11273 12802
imp 12803 89
imp 12646 12804
imp 1167 12805
all 12806
spec 12807 5 1929
spec 12797 1 12808
mp 770 12809 1929
* 386 1877
s 12811
= 7 12812
imp 12813 89
all 12814
imp 12815 89
* 1 12812
+ 12817 5
= 2053 12818
imp 12819 89
all 12820
imp 12821 89
imp 12822 89
imp 12816 12823
imp 12824 89
imp 12825 12788
imp 12781 12826
imp 11329 12646
imp 1167 12828
all 12829
spec 12830 5 1929
spec 12827 1 12831
mp 770 12832 1929
mp 11282 12833 1929
mp 12335 12810 12834
intro 12835
spec 11424 282 11425
spec 11431 282 11432
mp 880 12838 1929
mp 5389 12837 12839
mp 12777 12840 1929
mp 770 12836 12841
mp 12226 1929 12842
intro 12843
* 6 777
s 12845
= 184 12846
imp 12847 89
all 12848
imp 12849 89
* 1 12846
+ 12851 17
= 142 12852
imp 12853 89
all 12854
imp 12855 89
imp 12856 89
imp 12850 12857
imp 12858 89
subst 1264 5 282 1929 3241
* 876 810
s 12861
= 7 12862
imp 12863 89
all 12864
imp 12865 89
* 1 12862
+ 12867 5
= 1877 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12866 12873
imp 12874 89
* 2374 777
s 12876
= 7 12877
imp 12878 89
all 12879
imp 12880 89
* 1 12877
+ 12882 5
= 142 12883
imp 12884 89
all 12885
imp 12886 89
imp 12887 89
imp 12881 12888
imp 12889 89
= 649 12862
imp 12891 89
all 12892
imp 12893 89
+ 12867 142
= 1877 12895
imp 12896 89
all 12897
imp 12898 89
imp 12899 89
imp 12894 12900
imp 12901 89
* 2374 1877
s 12903
= 2373 12904
imp 12905 89
all 12906
imp 12907 89
* 1 12904
+ 12909 282
= 2053 12910
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 12908 12915
imp 12916 89
= 7 12904
imp 12918 89
all 12919
imp 12920 89
+ 12909 5
= 2053 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12921 12927
imp 12928 89
imp 12929 2987
imp 12917 12930
* 2444 2053
s 12932
= 184 12933
imp 12934 89
all 12935
imp 12936 89
* 1 12933
+ 12938 17
= 2144 12939
imp 12940 89
all 12941
imp 12942 89
imp 12943 89
imp 12937 12944
imp 12945 89
= 7 12933
imp 12947 89
all 12948
imp 12949 89
+ 12938 5
= 2144 12951
imp 12952 89
all 12953
imp 12954 89
imp 12955 89
imp 12950 12956
imp 12957 89
imp 12958 119
imp 12946 12959
all 12960
* 386 2144
s 12962
= 184 12963
imp 12964 89
all 12965
imp 12966 89
* 1 12963
+ 12968 17
= 2217 12969
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 12967 12974
imp 12975 89
= 7 12963
imp 12977 89
all 12978
imp 12979 89
+ 12968 5
= 2217 12981
imp 12982 89
all 12983
imp 12984 89
imp 12985 89
imp 12980 12986
imp 12987 89
imp 12988 119
imp 12976 12989
all 12990
all 12991
= 2567 549
imp 12993 89
all 12994
imp 12995 89
imp 12996 89
imp 547 12997
imp 12998 89
= 2567 704
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 703 13004
imp 13005 89
imp 13006 119
imp 12999 13007
all 13008
all 13009
all 13010
spec 717 810 1929
spec 13011 777 13012
spec 12992 282 13013
spec 12961 127 13014
spec 12931 1 13015
mp 12902 13016 1929
mp 12875 13017 1929
subst 12890 127 1 13018 1929
intro 13019
* 6 1877
s 13021
= 184 13022
imp 13023 89
all 13024
imp 13025 89
* 1 13022
+ 13027 17
= 2053 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 13026 13033
imp 13034 89
subst 2137 282 5 12860 2646
subst 13035 5 282 13036 1929
mp 12875 13020 13037
subst 12859 282 5 12860 13038
mp 12226 1929 13039
intro 13040
mp 12777 12844 13041
intro 13042
dne 13043
intro 13044
intro 13045
gen 13046
gen 13047
mp 12557 12775 13048
intro 13049
intro 13050
mp 12579 1929 1929
intro 13052
intro 13053
mp 12581 1929 13054
intro 13055
dne 13056
mp 12579 13051 13057
intro 13058
mp 12575 1929 1929
intro 13060
intro 13061
mp 12581 1929 13062
intro 13063
dne 13064
mp 12575 13059 13065
intro 13066
mp 12582 13067 1929
mp 12774 1929 13068
intro 13069
gen 13070
mp 12584 12767 13071
intro 13072
dne 13073
mp 12560 1929 13074
intro 13075
gen 13076
mp 12536 12553 13077
intro 13078
dne 13079
mp 12534 1929 13080
intro 13081
gen 13082
mp 12457 12523 13083
intro 13084
dne 13085
intro 13086
= 25 183
imp 13088 89
all 13089
imp 13090 89
imp 201 123
imp 13091 13092
spec 139 208 12709
spec 13093 17 13094
spec 117 1 1929
mp 117 13095 13096
mp 510 13097 1929
mp 367 13087 13098
intro 13099
intro 13100
gen 13101
mp 12476 12522 13102
mp 12460 12463 13103
intro 13104
intro 13105
intro 13106
gen 13107
gen 13108
gen 13109
gen 13110
mp 751 12451 13111
intro 13112
+ 557 5
= 13114 282
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 703 13119
imp 13120 89
+ 557 17
= 13122 282
imp 13123 89
all 13124
imp 13125 89
imp 13126 89
imp 547 13127
imp 13128 89
= 752 12562
imp 13130 89
all 13131
imp 13132 89
* 12562 1
+ 13134 127
= 13135 599
imp 13136 89
all 13137
imp 13138 89
imp 13139 89
imp 13133 13140
imp 13141 89
= 7 12562
imp 13143 89
all 13144
imp 13145 89
+ 13134 5
= 13147 599
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13146 13152
imp 13153 89
imp 13154 1579
imp 13142 13155
* 12589 1
+ 13157 17
= 13158 606
imp 13159 89
all 13160
imp 13161 89
imp 13162 89
imp 12593 13163
imp 13164 89
= 7 12589
imp 13166 89
all 13167
imp 13168 89
+ 13157 5
= 13170 606
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 13169 13175
imp 13176 89
imp 13177 119
imp 13165 13178
all 13179
= 674 777
imp 13181 89
all 13182
imp 13183 89
imp 13184 89
imp 673 13185
imp 13186 89
= 392 777
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 390 13192
imp 13193 89
imp 13194 119
imp 13187 13195
all 13196
all 13197
spec 693 142 1929
spec 13198 267 13199
spec 13180 5 13200
spec 13156 1 13201
+ 12567 5
= 599 13203
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
imp 13146 13208
imp 13209 89
imp 13210 13154
* 601 1
+ 13212 5
= 13213 606
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 605 13218
imp 13219 89
imp 615 13220
all 13221
= 777 274
imp 13223 89
all 13224
imp 13225 89
imp 13226 89
imp 272 13227
imp 13228 89
= 406 777
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 272 13234
imp 13235 89
imp 13229 13236
all 13237
all 13238
spec 698 142 1929
spec 13239 127 13240
spec 13222 17 13241
spec 13211 5 13242
mp 556 13243 1929
mp 13129 13202 13244
spec 13211 1 13242
mp 711 13246 1929
mp 13121 13245 13247
intro 13248
intro 13249
gen 13250
gen 13251
gen 13252
gen 13253
gen 13254
mp 718 13113 13255
intro 13256
mp 272 1929 1929
intro 13258
intro 13259
mp 280 1929 13260
intro 13261
dne 13262
mp 272 1929 13263
mp 278 1929 1929
intro 13265
intro 13266
mp 280 1929 13267
intro 13268
dne 13269
spec 13124 1 1929
* 515 5
+ 13272 17
= 13273 1
subst 2038 142 274 1929 6434
= 13273 42
= 557 548
spec 66 268 1929
spec 13277 1 13278
refl 406
law 13280
subst 13276 405 273 13279 13281
subst 13274 274 142 13275 13282
mp 407 13271 13283
intro 13284
mp 13126 1929 13285
intro 13286
gen 13287
mp 277 13270 13288
intro 13289
dne 13290
mp 410 13264 13291
intro 13292
intro 13293
gen 13294
gen 13295
gen 13296
gen 13297
mp 699 13257 13298
intro 13299
imp 660 89
all 13301
+ 655 17
= 656 13303
= 4187 7507
imp 13305 2119
spec 6426 17 6427
spec 13306 655 13307
+ 10218 142
= 13309 1
* 650 1
+ 13311 127
+ 10218 127
= 13312 13313
= 752 650
imp 13315 89
all 13316
imp 13317 89
= 649 876
imp 13319 89
all 13320
imp 13321 89
+ 1018 127
= 13323 599
+ 13311 142
= 13325 599
imp 13326 219
imp 13324 13327
imp 13322 13328
= 2373 2374
imp 13330 89
all 13331
imp 13332 89
+ 1171 142
= 13334 606
* 876 1
+ 13336 282
= 13337 606
imp 13338 219
imp 13335 13339
imp 13333 13340
all 13341
= 3091 2444
imp 13343 89
all 13344
imp 13345 89
+ 2375 282
= 13347 777
* 2374 1
+ 13349 17
= 13350 777
imp 13351 219
imp 13348 13352
imp 13346 13353
all 13354
all 13355
= 649 2515
imp 13357 89
all 13358
imp 13359 89
+ 2445 127
= 13361 810
* 2444 1
+ 13363 17
= 13364 810
imp 13365 219
imp 13362 13366
imp 13360 13367
all 13368
all 13369
all 13370
all 6356
spec 668 282 1929
spec 13372 142 13373
spec 13371 17 13374
spec 13356 127 13375
spec 13342 1 13376
spec 13329 5 13377
mp 13318 13378 1929
mp 660 13379 1929
mp 657 13380 1929
mp 123 8599 13381
= 2373 876
imp 13383 89
all 13384
imp 13385 89
= 13309 599
= 13312 599
imp 13388 367
imp 13387 13389
imp 13386 13390
= 3091 2374
imp 13392 89
all 13393
imp 13394 89
+ 1171 282
= 13396 606
+ 13336 142
= 13398 606
imp 13399 219
imp 13397 13400
imp 13395 13401
all 13402
= 3205 2444
imp 13404 89
all 13405
imp 13406 89
+ 2375 599
= 13408 777
imp 13409 13352
imp 13407 13410
all 13411
all 13412
spec 13371 127 13374
spec 13413 17 13414
spec 13403 5 13415
spec 13391 1 13416
mp 654 13417 1929
mp 657 13418 1929
mp 660 13419 1929
mp 219 13382 13420
subst 1264 5 1 13421 3241
subst 1275 1 5 13422 3762
refl 13303
law 13424
subst 13314 5 1 13423 13425
= 1 13323
refl 659
law 13428
subst 13427 659 282 1929 13429
subst 2703 659 13303 13426 13430
subst 13310 282 13303 13431 1929
mp 13304 13308 13432
mp 1855 1929 13433
intro 13434
gen 13435
mp 13302 1929 13436
intro 13437
dne 13438
mp 37 1929 13439
intro 13440
gen 13441
mp 677 1929 13442
intro 13443
dne 13444
intro 13445
mp 685 1929 1929
intro 13447
intro 13448
mp 687 1929 13449
intro 13450
dne 13451
mp 685 13446 13452
intro 13453
mp 390 1929 1929
intro 13455
intro 13456
mp 687 1929 13457
intro 13458
dne 13459
mp 390 13454 13460
intro 13461
mp 688 13462 1929
intro 13463
mp 678 1929 1929
intro 13465
intro 13466
mp 680 1929 13467
intro 13468
dne 13469
mp 678 13464 13470
intro 13471
intro 8495
intro 13473
mp 680 1929 13474
intro 13475
dne 13476
mp 673 13472 13477
intro 13478
mp 681 13479 1929
intro 13480
intro 13481
gen 13482
gen 13483
gen 13484
gen 13485
mp 694 13300 13486
intro 13487
s 13309
+ 13489 1
= 13490 13309
imp 13491 89
all 13492
imp 13493 89
spec 196 656 1929
+ 13323 1
= 13496 13309
imp 13497 89
all 13498
imp 13499 89
= 13490 13323
imp 13501 89
all 13502
imp 13503 89
+ 10564 282
s 13505
+ 13506 1
+ 4234 142
= 13507 13508
imp 13509 89
all 13510
imp 13511 89
+ 13508 1
= 13513 5
imp 13514 89
all 13515
imp 13516 89
= 13507 5
imp 13518 89
all 13519
imp 13520 89
imp 13517 13521
imp 13512 13522
* 2374 142
+ 13524 599
s 13525
+ 13526 1
= 13527 17
imp 13528 89
all 13529
imp 13530 89
= 13527 5
imp 13532 89
all 13533
imp 13534 89
imp 123 13535
imp 13531 13536
all 13537
s 656
spec 140 13539 1929
spec 13538 659 13540
spec 13523 656 13541
+ 10218 650
+ 13543 1
= 13544 13323
imp 13545 89
all 13546
imp 13547 89
= 13490 13543
imp 13549 89
all 13550
imp 13551 89
+ 10564 876
= 13507 13553
imp 13554 89
all 13555
imp 13556 89
+ 13553 1
= 13558 5
imp 13559 89
all 13560
imp 13561 89
imp 13562 13521
imp 13557 13563
+ 655 648
spec 13538 13565 13540
spec 13564 659 13566
+ 10218 648
+ 13568 1
= 13569 13543
imp 13570 89
all 13571
imp 13572 89
= 13490 13568
imp 13574 89
all 13575
imp 13576 89
+ 10564 650
= 13507 13578
imp 13579 89
all 13580
imp 13581 89
+ 13578 1
= 13583 5
imp 13584 89
all 13585
imp 13586 89
imp 13587 13521
imp 13582 13588
+ 655 386
spec 13538 13590 13540
spec 13589 13565 13591
= 13539 13590
= 13489 1
imp 13594 13521
spec 125 13539 1929
spec 13595 13590 13596
= 1 13568
addS 655 127
law 13599
refl 13590
law 13601
subst 13598 13590 13539 13600 13602
mp 13593 13597 13603
mp 13577 13592 13604
+ 10218 1
= 13606 10218
imp 13607 89
all 13608
imp 13609 89
+ 10564 1
= 13611 10564
imp 13612 89
all 13613
imp 13614 89
+ 10564 5
= 13583 13616
imp 13617 89
all 13618
imp 13619 89
imp 3146 13620
imp 13615 13621
+ 13524 1
= 13623 13524
imp 13624 89
all 13625
imp 13626 89
+ 13524 17
+ 13628 1
+ 13524 5
= 13629 13630
imp 13631 89
all 13632
imp 13633 89
imp 123 13634
imp 13627 13635
all 13636
+ 11601 1
= 13638 127
imp 13639 89
all 13640
imp 13641 89
+ 11601 17
+ 13643 1
= 13644 150
imp 13645 89
all 13646
imp 13647 89
imp 123 13648
imp 13642 13649
all 13650
all 13651
spec 159 655 1929
spec 13652 655 13653
spec 13637 386 13654
spec 13622 648 13655
spec 107 655 1929
mp 13610 13656 13657
mp 654 13658 1929
mp 13573 13605 13659
mp 13552 13567 13660
+ 1018 1
= 13662 13323
imp 13663 89
all 13664
imp 13665 89
= 13544 1018
imp 13667 89
all 13668
imp 13669 89
= 13558 4234
imp 13671 89
all 13672
imp 13673 89
= 4235 5
imp 13675 89
all 13676
imp 13677 89
imp 13678 13562
imp 13674 13679
+ 13524 2374
+ 13681 1
= 13682 17
imp 13683 89
all 13684
imp 13685 89
= 13682 5
imp 13687 89
all 13688
imp 13689 89
imp 123 13690
imp 13686 13691
all 13692
spec 140 13565 1929
spec 13693 658 13694
spec 13680 659 13695
* 650 183
+ 13697 1
= 13698 1018
imp 13699 89
all 13700
imp 13701 89
= 13544 13697
imp 13703 89
all 13704
imp 13705 89
* 876 386
= 13558 13707
imp 13708 89
all 13709
imp 13710 89
+ 13707 1
= 13712 5
imp 13713 89
all 13714
imp 13715 89
imp 13716 13562
imp 13711 13717
* 648 6
spec 13693 13719 13694
spec 13718 658 13720
= 13565 13719
= 13543 1
imp 13723 13562
spec 125 13565 1929
spec 13724 13719 13725
= 1 13697
mulS 648 5
law 13728
refl 13719
law 13730
subst 13727 13719 13565 13729 13731
mp 13722 13726 13732
mp 13706 13721 13733
= 13712 1171
imp 13735 89
all 13736
imp 13737 89
imp 3015 13738
imp 10563 13739
= 3205 2374
imp 13741 89
all 13742
imp 13743 89
= 4244 2375
imp 13745 89
all 13746
imp 13747 89
imp 123 13748
imp 13744 13749
all 13750
= 2779 127
imp 13752 89
all 13753
imp 13754 89
* 2444 17
+ 13756 1
= 13757 163
imp 13758 89
all 13759
imp 13760 89
imp 123 13761
imp 13755 13762
all 13763
all 13764
spec 172 648 1929
spec 13765 648 13766
spec 13751 6 13767
spec 13740 1 13768
mp 10559 13769 10597
mp 201 13770 1929
mp 13702 13734 13771
mp 13670 13696 13772
= 659 659
spec 13664 17 1929
mp 13774 13775 13429
intro 13776
mp 13666 13773 13777
mp 13548 13661 13778
mp 13504 13542 13779
= 659 656
= 13323 1
imp 13782 13517
spec 125 659 1929
spec 13783 656 13784
= 1 13309
refl 656
law 13787
subst 13786 656 282 1929 13788
subst 13782 282 656 13789 1929
mp 13781 13785 13790
mp 13500 13780 13791
mp 13494 13495 13792
intro 13793
mp 201 13794 4272
intro 13795
dne 13796
intro 13797
intro 13798
intro 13799
gen 13800
gen 13801
gen 13802
gen 13803
gen 13804
gen 13805
mp 669 13488 13806
intro 13807
imp 1275 89
spec 225 1 1929
spec 224 5 13810
mp 219 13811 8207
subst 1275 1 5 1929 3762
mp 119 3135 13813
mp 123 1929 13814
intro 13815
mp 13809 13812 13816
intro 13817
gen 13818
gen 13819
mp 647 13808 13820
intro 13821
+ 5 273
= 13823 142
spec 5382 273 1929
* 5 515
+ 17 13826
= 13827 1
spec 2273 273 2274
subst 13828 274 142 13275 13829
mp 13824 13825 13830
intro 13831
mp 5384 1929 13832
intro 13833
gen 13834
mp 277 13270 13835
intro 13836
dne 13837
intro 13838
gen 13839
gen 13840
gen 13841
gen 13842
mp 644 13822 13843
intro 13844
s 6380
* 13846 1
* 12562 17
s 13848
= 13847 13849
imp 13850 89
all 13851
imp 13852 89
imp 1531 13853
all 13854
imp 13855 89
all 13856
imp 219 455
imp 332 13858
all 13859
* 6 599
s 13861
* 13862 1
* 11203 17
s 13864
= 13863 13865
imp 13866 89
all 13867
imp 13868 89
imp 510 13869
all 13870
imp 13871 89
all 13872
imp 13873 89
imp 13860 13874
imp 447 13875
spec 529 17 1929
spec 13876 5 13877
mp 580 13878 1929
mp 587 13879 1929
+ 12567 127
= 5 13881
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 13133 13886
imp 13887 89
imp 786 12226
imp 770 13889
all 13890
all 13891
imp 13892 89
imp 13888 13893
imp 13894 89
imp 13895 89
all 13896
imp 13897 89
s 13272
* 514 282
+ 13900 17
* 13899 13901
+ 282 13902
= 13903 549
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
imp 547 13908
imp 13909 89
* 12589 127
s 13911
* 12588 606
+ 13913 142
* 13912 13914
+ 606 13915
= 13916 608
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
imp 605 13921
imp 13922 89
imp 615 13923
imp 598 13924
all 13925
all 13926
imp 13927 89
imp 13910 13928
imp 13929 89
s 405
* 267 142
+ 13932 5
* 13931 13933
+ 142 13934
spec 13896 13935 1929
= 25 514
imp 13937 89
all 13938
imp 13939 89
imp 136 11430
spec 190 5 1929
spec 13941 267 13942
= 143 514
imp 13944 89
all 13945
imp 13946 89
imp 2982 136
imp 6293 13948
= 143 17
imp 13950 89
all 13951
imp 13952 89
imp 123 722
imp 13953 13954
all 13955
spec 140 5 1929
spec 13956 127 13957
spec 13949 267 13958
mp 5299 13959 1929
+ 3349 1
= 13961 514
imp 13962 89
all 13963
imp 13964 89
= 143 3349
imp 13966 89
all 13967
imp 13968 89
* 51 282
= 2978 13970
imp 13971 89
all 13972
imp 13973 89
+ 13970 1
= 13975 5
imp 13976 89
all 13977
imp 13978 89
imp 13979 2982
imp 13974 13980
= 3719 17
imp 13982 89
all 13983
imp 13984 89
imp 123 6301
imp 13985 13986
all 13987
spec 140 127 1929
spec 13988 3295 13989
spec 13981 267 13990
= 127 3295
spec 8083 3295 8084
= 1 3349
spec 56 127 1929
refl 3295
law 13996
subst 13994 3295 127 13995 13997
mp 13992 13993 13998
mp 13969 13991 13999
= 143 142
imp 14001 89
all 14002
imp 14003 89
= 13975 655
imp 14005 89
all 14006
imp 14007 89
imp 2982 14008
imp 6253 14009
= 319 650
imp 14011 89
all 14012
imp 14013 89
+ 3284 1
= 14015 1018
imp 14016 89
all 14017
imp 14018 89
imp 123 14019
imp 14014 14020
all 14021
= 14015 163
imp 14023 89
all 14024
imp 14025 89
imp 123 14026
imp 580 14027
all 14028
all 14029
spec 172 51 1929
spec 14030 183 14031
spec 14022 127 14032
spec 14010 127 14033
spec 323 17 1929
mp 6249 14034 14035
spec 107 127 1929
mp 14004 14036 14037
mp 13965 14000 14038
mp 13947 13960 14039
mp 13940 13943 14040
mp 547 1929 14041
* 1 13933
+ 14043 142
* 14044 268
+ 14045 5
= 13935 14046
spec 13905 14044 1929
s 557
* 14049 13901
+ 282 14050
* 1 13901
+ 14052 282
* 14053 515
+ 14054 17
= 14051 14055
s 13134
* 12561 599
+ 14058 5
* 14057 14059
+ 599 14060
* 1 14059
+ 14062 599
* 14063 12562
+ 14064 5
= 14061 14065
all 14066
s 13157
* 12588 17
+ 14069 5
* 14068 14070
+ 17 14071
* 1 14070
+ 14073 17
* 14074 12589
+ 14075 5
= 14072 14076
all 14077
all 14078
spec 542 267 1929
spec 14079 142 14080
spec 14067 5 14081
spec 14056 1 14082
mp 14047 14048 14083
intro 14084
mp 13907 14042 14085
intro 14086
mp 13910 1929 14087
= 13212 13915
imp 14089 89
all 14090
imp 14091 89
* 11762 1
= 14093 5
imp 14094 89
all 14095
imp 14096 89
+ 777 5
= 14098 11799
imp 14099 89
all 14100
imp 14101 89
imp 14102 89
imp 11798 14103
imp 14104 89
imp 14097 14105
imp 11806 14106
+ 14058 127
* 13849 14108
= 184 11808
imp 14110 89
all 14111
imp 14112 89
+ 11813 17
= 810 14114
imp 14115 89
all 14116
imp 14117 89
imp 14118 89
imp 14113 14119
imp 14120 89
* 11808 1
= 14122 5
imp 14123 89
all 14124
imp 14125 89
+ 810 5
= 14127 14114
imp 14128 89
all 14129
imp 14130 89
imp 14131 89
imp 14113 14132
imp 14133 89
imp 14126 14134
imp 14121 14135
all 14136
= 184 12343
imp 14138 89
all 14139
imp 14140 89
+ 12348 17
= 1877 14142
imp 14143 89
all 14144
imp 14145 89
imp 14146 89
imp 14141 14147
imp 14148 89
* 12343 1
= 14150 5
imp 14151 89
all 14152
imp 14153 89
+ 1877 5
= 14155 14142
imp 14156 89
all 14157
imp 14158 89
imp 14159 89
imp 14141 14160
imp 14161 89
imp 14154 14162
imp 14149 14163
all 14164
all 14165
= 2053 549
imp 14167 89
all 14168
imp 14169 89
imp 14170 89
imp 547 14171
imp 14172 89
+ 2053 5
= 14174 549
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 547 14179
imp 14180 89
imp 561 14181
imp 14173 14182
all 14183
all 14184
all 14185
spec 575 599 1929
spec 14186 282 14187
spec 14166 5 14188
spec 14137 1 14189
spec 14107 14109 14190
mp 615 14191 1929
= 13212 13912
imp 14193 89
all 14194
imp 14195 89
* 876 606
s 14197
* 14198 142
s 14199
= 14093 14200
imp 14201 89
all 14202
imp 14203 89
* 14200 5
= 14093 14205
imp 14206 89
all 14207
imp 14208 89
imp 14204 14209
= 14122 17
imp 14211 89
all 14212
imp 14213 89
= 14122 69
imp 14215 89
all 14216
imp 14217 89
imp 14214 14218
all 14219
spec 352 13846 1929
spec 14220 13849 14221
spec 14210 14108 14222
* 6 606
s 14224
* 14225 1
= 14226 14200
imp 14227 89
all 14228
imp 14229 89
imp 5841 14230
spec 14231 5 1929
mp 598 14232 1929
mp 14196 14223 14233
mp 14092 14192 14234
intro 14235
intro 14236
gen 14237
gen 14238
mp 13927 14088 14239
intro 14240
mp 13930 13936 14241
intro 14242
mp 13898 1929 14243
intro 14244
gen 14245
mp 13857 13880 14246
intro 14247
dne 14248
intro 14249
intro 14250
intro 14251
gen 14252
gen 14253
gen 14254
gen 14255
mp 639 13845 14256
intro 14257
mp 547 1929 1929
intro 14259
intro 14260
mp 555 1929 14261
intro 14262
dne 14263
mp 547 1929 14264
mp 553 1929 1929
intro 14266
intro 14267
mp 555 1929 14268
intro 14269
dne 14270
+ 599 17
= 14272 13881
imp 14273 89
all 14274
imp 14275 89
= 13134 17
imp 14277 89
all 14278
+ 606 127
+ 12594 142
= 14280 14281
imp 14282 89
all 14283
imp 14284 89
* 8 12562
+ 14286 127
= 14272 14287
spec 14283 8 1929
* 18 12589
+ 14290 142
= 7507 14291
* 5 12562
+ 14293 127
refl 599
law 14295
subst 2210 599 14294 1929 14296
* 17 12589
+ 14298 142
+ 14299 1
= 14300 14291
* 12589 5
= 1 14302
refl 13134
law 14304
subst 14303 13134 17 1929 14305
subst 1344 17 13134 14306 6625
+ 14299 14302
= 14308 1
* 1 4807
* 5 4807
+ 283 127
+ 14311 14312
+ 5 14313
+ 3433 14314
+ 14310 14315
+ 1 14316
= 1 14291
= 14291 1
+ 14311 283
+ 5 14320
+ 3433 14321
+ 14310 14322
+ 1 14323
+ 14324 127
* 5 4869
* 17 4869
+ 14327 7090
+ 17 14328
+ 924 14329
+ 14326 14330
+ 5 14331
+ 14332 142
= 14333 1
+ 14323 127
+ 1 14335
+ 14331 142
+ 5 14337
= 14338 8
= 14337 1
+ 14322 127
+ 14310 14341
+ 14330 142
+ 14326 14343
+ 14326 1
= 14344 14345
= 14343 1
+ 14321 127
+ 3433 14348
+ 14329 142
+ 924 14350
+ 924 1
= 14351 14352
= 14350 1
+ 14320 127
+ 5 14355
+ 14328 142
+ 17 14357
= 14358 25
+ 14328 1
+ 7090 1
+ 14327 14361
= 14360 14362
* 599 606
* 127 14364
+ 14365 5
+ 14366 1
+ 14365 8
= 14367 14368
all 14369
spec 23 14311 1929
spec 14370 283 14371
spec 14363 127 14372
refl 14356
law 14374
subst 14359 14355 14313 14373 14375
+ 14329 1
+ 17 14360
= 14377 14378
+ 127 8
= 174 14380
all 14381
spec 23 5 1929
spec 14382 14320 14383
spec 14379 127 14384
subst 14354 14356 14314 14376 14385
refl 14349
law 14387
subst 14353 14348 14314 14386 14388
+ 14330 1
+ 924 14377
= 14390 14391
+ 7228 5
+ 14393 1
+ 7228 8
= 14394 14395
all 14396
spec 23 3433 1929
spec 14397 14321 14398
spec 14392 127 14399
subst 14347 14349 14315 14389 14400
refl 14342
law 14402
subst 14346 14341 14315 14401 14403
+ 14331 1
+ 14326 14390
= 14405 14406
* 17 14364
+ 14408 5
+ 14409 1
+ 14408 8
= 14410 14411
all 14412
spec 23 14310 1929
spec 14413 14322 14414
spec 14407 127 14415
subst 14340 14342 14316 14404 14416
refl 14336
law 14418
subst 14339 14335 14316 14417 14419
+ 14332 1
+ 5 14405
= 14421 14422
spec 23 1 1929
spec 22 14323 14424
spec 14423 127 14425
subst 14334 14336 14317 14420 14426
= 14291 4187
= 14290 1
+ 4807 282
+ 51 14430
* 13 14431
+ 4869 599
+ 51 14433
* 7917 14434
= 14435 1
+ 14310 3433
+ 1 14437
+ 14438 14321
+ 14326 924
+ 5 14440
+ 14441 14329
= 14442 1
+ 14437 14321
+ 1 14444
+ 14440 14329
+ 5 14446
= 14447 8
+ 14440 1
+ 14326 14352
= 14449 14450
spec 14413 3433 14414
spec 14451 14321 14452
refl 14445
law 14454
subst 14448 14444 14323 14453 14455
+ 14441 1
+ 5 14449
= 14457 14458
spec 22 14437 14424
spec 14459 14321 14460
subst 14443 14445 14324 14456 14461
* 1 14431
* 5 14431
+ 14463 14464
* 5 14434
* 17 14434
+ 14466 14467
= 14468 1
+ 14438 14464
+ 14441 14467
= 14471 14457
= 14467 1
* 5 51
* 5 14430
+ 14474 14475
* 17 14433
+ 4575 14477
= 14478 1
+ 5 14475
+ 17 14477
= 14481 25
+ 4869 1
* 17 14483
+ 14327 70
= 14484 14485
* 127 8
+ 163 341
= 14487 14488
all 14489
spec 74 5 1929
spec 14490 4807 14491
spec 14486 282 14492
refl 14480
law 14494
subst 14482 14475 14320 14493 14495
+ 1 14477
= 14478 14497
refl 14476
law 14499
subst 14498 14474 5 9381 14500
subst 14479 14480 14321 14496 14501
* 17 319
+ 4575 70
= 14503 14504
spec 14490 51 14491
spec 14505 14430 14506
subst 14473 14476 14321 14502 14507
refl 14470
law 14509
subst 14472 14464 14321 14508 14510
+ 1 14467
= 14468 14512
= 14466 1
* 1 14430
+ 52 14515
* 5 14433
+ 14474 14517
= 14518 1
+ 1 14515
+ 5 14517
= 14521 8
* 5 14483
+ 14326 59
= 14523 14524
spec 74 1 1929
spec 73 4807 14526
spec 14525 282 14527
refl 14520
law 14529
subst 14522 14515 14437 14528 14530
+ 1 14517
= 14518 14532
spec 53 1 1929
refl 14516
law 14535
subst 14533 52 1 14534 14536
subst 14519 14520 14438 14531 14537
* 5 319
+ 14474 59
= 14539 14540
spec 73 51 14526
spec 14541 14430 14542
subst 14514 14516 14438 14538 14543
refl 14465
law 14545
subst 14513 14463 14438 14544 14546
subst 14469 14470 14439 14511 14547
* 7917 1
+ 59 70
= 14549 14550
spec 80 1 1929
spec 79 5 14552
spec 14551 14431 14553
subst 14436 14465 14439 14548 14554
subst 14436 14439 14324 14462 14555
* 13 12562
* 7917 12589
= 14558 14549
= 12589 1
+ 14430 51
+ 14433 51
= 14562 1
+ 51 282
+ 4807 14564
+ 4869 319
+ 51 14483
= 14566 14567
+ 14364 8
+ 14364 1
+ 5 14570
= 14569 14571
all 14572
spec 34 4807 1929
spec 14573 51 14574
spec 14568 282 14575
+ 4807 2001
+ 4869 1964
= 14578 14483
spec 7579 51 7580
refl 14577
law 14581
subst 14579 2001 14564 14580 14582
+ 14433 1
+ 4869 3719
= 14584 14585
+ 14364 5
+ 14587 1
= 14588 14569
all 14589
spec 23 4807 1929
spec 14590 282 14591
spec 14586 51 14592
subst 14563 14577 14565 14583 14593
subst 14563 14565 14431 14576 14594
s 14430
= 1 14562
+ 14430 0
s 14598
+ 14433 0
s 14600
= 14601 208
add0 14430
law 14603
refl 14599
law 14605
subst 14602 14598 14430 14604 14606
addS 14430 0
law 14608
subst 14563 14599 14596 14607 14609
refl 14561
law 14611
subst 14597 14561 14596 14610 14612
= 12589 208
= 12588 1
* 4154 282
* 14564 599
= 14617 1
+ 282 4807
spec 7579 4807 7580
+ 13970 4807
* 51 599
+ 14622 4869
+ 1 4869
= 14623 14624
spec 56 282 1929
refl 14621
law 14627
subst 14625 13970 282 14626 14628
* 14564 1
+ 55 1436
= 14630 14631
spec 4178 142 4179
spec 14632 282 14633
subst 14618 14621 14619 14629 14634
subst 14618 14619 14430 14620 14635
= 12588 7114
= 650 1
= 1 2001
= 2001 1
= 9294 208
add0 142
law 14642
refl 4197
law 14644
subst 14641 4196 142 14643 14645
addS 142 0
law 14647
subst 14640 4197 648 14646 14648
refl 4191
law 14650
subst 14639 4191 648 14649 14651
subst 14638 4191 4154 9664 14652
refl 12561
law 14654
subst 14637 648 4154 14653 14655
subst 14615 14616 14430 14636 14656
refl 12562
law 14658
subst 14614 12561 14430 14657 14659
subst 14560 14596 14561 14613 14660
subst 14560 14561 14431 14595 14661
refl 14557
law 14663
subst 14559 12562 14431 14662 14664
= 14290 12594
refl 14286
law 14667
subst 14666 8 13 7939 14668
subst 14429 14557 14432 14665 14669
subst 14429 14432 14324 14556 14670
refl 14287
law 14672
subst 14428 14286 14324 14671 14673
subst 14319 14325 14317 14427 14674
subst 14318 14287 14317 14675 14673
+ 14314 14438
+ 7090 142
+ 14327 14678
+ 17 14679
+ 14680 14441
= 14681 1
+ 3433 14313
+ 14310 14683
+ 1 14684
+ 5 14685
+ 924 14679
+ 14326 14687
+ 5 14688
+ 17 14689
= 14690 1
+ 5 14684
+ 1 14692
+ 17 14688
+ 5 14694
= 14695 8
= 14694 1
+ 5 14683
+ 14310 14698
+ 17 14687
+ 14326 14700
= 14701 14345
+ 17 14352
+ 924 25
= 14703 14704
+ 5 128
= 14380 14706
all 14707
spec 34 5 1929
spec 14708 3433 14709
spec 14705 14313 14710
refl 14699
law 14712
subst 14702 14698 14315 14711 14713
+ 17 14345
+ 14326 25
= 14715 14716
spec 14708 14310 14709
spec 14717 14683 14718
subst 14697 14699 14316 14714 14719
refl 14693
law 14721
subst 14696 14692 14316 14720 14722
spec 14708 1 14709
spec 32 14684 14724
subst 14691 14693 14317 14723 14725
+ 14313 14438
+ 5 14727
+ 14679 14441
+ 17 14729
= 14730 25
= 14729 1
+ 3433 14312
+ 14310 14733
+ 1 14734
+ 14311 14735
+ 924 14678
+ 14326 14737
+ 5 14738
+ 14327 14739
= 14740 1
+ 14311 14734
+ 1 14742
+ 14327 14738
+ 5 14744
= 14745 8
= 14744 1
+ 14311 14733
+ 14310 14748
+ 14327 14737
+ 14326 14750
= 14751 14345
+ 14327 14352
+ 14327 1
+ 924 14754
= 14753 14755
+ 14365 1
+ 5 14757
= 14368 14758
all 14759
spec 34 14311 1929
spec 14760 3433 14761
spec 14756 14312 14762
refl 14749
law 14764
subst 14752 14748 14683 14763 14765
+ 14327 14345
+ 14326 14754
= 14767 14768
spec 14760 14310 14761
spec 14769 14733 14770
subst 14747 14749 14684 14766 14771
refl 14743
law 14773
subst 14746 14742 14684 14772 14774
+ 14327 8
+ 5 14754
= 14776 14777
spec 14760 1 14761
spec 14778 14734 14779
subst 14741 14743 14685 14775 14780
+ 14312 14438
+ 14311 14782
+ 14678 14441
+ 14327 14784
= 14785 14754
= 14784 1
+ 3433 127
+ 14310 14788
+ 1 14789
+ 283 14790
+ 924 142
+ 14326 14792
+ 5 14793
+ 7090 14794
= 14795 1
+ 283 14789
+ 1 14797
+ 7090 14793
+ 5 14799
= 14800 8
= 14799 1
+ 283 14788
+ 14310 14803
+ 7090 14792
+ 14326 14805
= 14806 14345
+ 7090 14352
+ 924 14361
= 14808 14809
+ 7156 8
+ 7156 1
+ 5 14812
= 14811 14813
all 14814
spec 34 283 1929
spec 14815 3433 14816
spec 14810 127 14817
refl 14804
law 14819
subst 14807 14803 14733 14818 14820
+ 7090 14345
+ 14326 14361
= 14822 14823
spec 14815 14310 14816
spec 14824 14788 14825
subst 14802 14804 14734 14821 14826
refl 14798
law 14828
subst 14801 14797 14734 14827 14829
+ 7090 8
+ 5 14361
= 14831 14832
spec 14815 1 14816
spec 14833 14789 14834
subst 14796 14798 14735 14830 14835
+ 127 14438
+ 283 14837
+ 142 14441
+ 7090 14839
= 14840 14361
= 14839 1
+ 127 14437
+ 1 14843
+ 142 14440
+ 5 14845
= 14846 8
= 14845 1
+ 127 3433
+ 14310 14849
+ 142 924
+ 14326 14851
= 14852 14345
spec 4188 3433 4189
refl 14850
law 14855
subst 14853 14849 14788 14854 14856
+ 142 14345
+ 14326 143
= 14858 14859
+ 282 8
+ 5 2978
= 14861 14862
all 14863
spec 34 127 1929
spec 14864 14310 14865
spec 14860 3433 14866
subst 14848 14850 14789 14857 14867
refl 14844
law 14869
subst 14847 14843 14789 14868 14870
spec 14864 1 14865
spec 9656 14437 14872
subst 14842 14844 14790 14871 14873
refl 14838
law 14875
subst 14841 14837 14790 14874 14876
+ 14678 1
+ 7090 143
= 14878 14879
+ 7156 5
+ 14881 1
= 14882 14811
all 14883
spec 23 283 1929
spec 14884 127 14885
spec 14880 14438 14886
subst 14787 14838 14791 14877 14887
subst 14787 14791 14735 14836 14888
refl 14783
law 14890
subst 14786 14782 14735 14889 14891
+ 14679 1
+ 14327 14878
= 14893 14894
spec 14370 14312 14371
spec 14895 14438 14896
subst 14732 14783 14736 14892 14897
subst 14732 14736 14685 14781 14898
refl 14728
law 14900
subst 14731 14727 14685 14899 14901
+ 14680 1
+ 17 14893
= 14903 14904
spec 14382 14313 14383
spec 14905 14438 14906
subst 14682 14728 14686 14902 14907
subst 14682 14686 14317 14726 14908
+ 14314 13134
+ 14680 14302
= 14911 14903
= 14302 1
* 14431 1
* 14434 5
= 14915 1
* 14430 1
+ 55 14917
* 14433 5
+ 248 14919
= 14920 1
+ 1 14917
+ 5 14919
= 14923 8
= 14919 1
+ 5084 1436
* 4869 5
+ 14927 3370
= 14928 1
+ 14310 1436
+ 14326 3370
= 14931 14345
= 2685 7114
spec 66 282 1929
spec 14933 1 14934
refl 14930
law 14936
subst 14932 1436 3433 14935 14937
= 14928 8224
= 14927 1
* 142 3433
* 282 924
= 14942 1
* 3855 282
* 283 1
* 5 1436
= 14945 14946
spec 85 142 5154
spec 14947 282 14948
* 1469 282
* 1434 599
= 14951 7114
spec 3434 1 3435
refl 14950
law 14954
subst 14952 1469 3855 14953 14955
= 1 14951
spec 5253 1 5254
spec 5070 282 14958
subst 14957 14950 14941 14959 14955
subst 14943 14950 14944 14956 14960
subst 14943 14944 14310 14949 14961
* 282 3370
= 14963 1436
refl 5085
law 14965
subst 14964 1436 3433 14935 14966
* 4869 1
* 282 2685
= 14968 14969
spec 5253 282 5254
spec 14970 1 14971
subst 14940 5085 14941 14967 14972
subst 14940 14941 14310 14962 14973
refl 14926
law 14975
subst 14939 5084 14310 14974 14976
subst 14929 14930 14437 14938 14977
* 14433 1
+ 14968 2685
= 14979 14980
* 14587 1
* 14364 1
+ 14983 59
= 14982 14984
all 14985
spec 80 4807 1929
spec 14986 282 14987
spec 14981 1 14988
subst 14925 14926 14437 14978 14989
refl 14922
law 14991
subst 14924 14917 14437 14990 14992
+ 1 14919
= 14920 14994
refl 14918
law 14996
subst 14995 55 1 8766 14997
subst 14921 14922 14438 14993 14998
* 14434 1
+ 55 14979
= 15000 15001
spec 4178 14430 4179
spec 15002 1 15003
subst 14916 14918 14438 14999 15004
= 14302 64
subst 15006 12562 14431 14662 14305
subst 14913 14914 14438 15005 15007
refl 14910
law 15009
subst 14912 13134 14438 15008 15010
+ 1 14302
= 14308 15012
= 14299 1
= 14299 4187
= 14298 1
= 14298 70
refl 14293
law 15018
subst 15017 12562 14431 14662 15019
subst 15016 14464 14321 14508 15020
refl 14294
law 15022
subst 15015 14293 14321 15021 15023
subst 15014 14348 14314 14386 15024
+ 14294 13134
refl 15026
law 15027
subst 15013 14294 14314 15025 15028
subst 14309 14910 14677 15011 15029
subst 14309 14677 14317 14909 15030
subst 14309 14317 14287 14676 15031
subst 14301 13134 17 14307 15032
subst 14292 14294 599 14297 15033
mp 14288 14289 15034
intro 15035
mp 14285 1929 15036
intro 15037
gen 15038
mp 14279 1929 15039
intro 15040
dne 15041
mp 14276 1929 15042
intro 15043
gen 15044
mp 552 14271 15045
intro 15046
dne 15047
mp 566 14265 15048
intro 15049
intro 15050
intro 15051
gen 15052
gen 15053
gen 15054
gen 15055
gen 15056
mp 576 14258 15057
intro 15058
* 753 1564
+ 127 15060
= 15061 1
* 1 4002
* 127 127
* 17 15064
* 1 15065
+ 17 1709
+ 5 15067
+ 15066 15068
+ 5137 15069
+ 15063 15070
+ 64 15071
* 5 1564
+ 15073 127
* 15074 648
+ 15075 17
= 1 15076
= 15076 1
+ 15066 15067
+ 5137 15079
+ 15063 15080
+ 64 15081
+ 15082 5
* 5 1704
* 142 142
* 127 15085
* 5 15086
+ 127 4512
+ 15087 15088
+ 5041 15089
+ 15084 15090
+ 4540 15091
+ 15092 17
= 15093 1
+ 15081 5
+ 64 15095
+ 15091 17
+ 4540 15097
+ 4540 1
= 15098 15099
= 15097 1
+ 15080 5
+ 15063 15102
+ 15090 17
+ 15084 15104
+ 15084 1
= 15105 15106
= 15104 1
+ 15079 5
+ 5137 15109
+ 15089 17
+ 5041 15111
+ 5041 1
= 15112 15113
= 15111 1
+ 15067 5
+ 15066 15116
+ 15088 17
+ 15087 15118
+ 15087 1
= 15119 15120
= 15118 1
+ 5 1709
+ 17 15123
+ 127 25
+ 17 128
= 15125 15126
spec 9657 5 9658
spec 15127 1709 15128
+ 1709 5
+ 17 15130
+ 4512 17
+ 127 15132
= 15133 128
+ 4512 1
+ 1 4512
= 15135 15136
spec 15 1709 1929
spec 15137 5 15138
refl 15131
law 15140
subst 15134 15130 15123 15139 15141
+ 15088 1
+ 127 15135
= 15143 15144
spec 9672 1709 9673
spec 15145 5 15146
subst 15122 15131 15124 15142 15147
subst 15122 15124 15068 15129 15148
refl 15117
law 15150
subst 15121 15116 15068 15149 15151
+ 15089 1
+ 15087 15143
= 15153 15154
* 282 282
* 142 15156
* 17 15157
+ 15158 5
+ 15159 1
+ 15158 8
= 15160 15161
all 15162
spec 23 15066 1929
spec 15163 15067 15164
spec 15155 5 15165
subst 15115 15117 15069 15152 15166
refl 15110
law 15168
subst 15114 15109 15069 15167 15169
+ 15090 1
+ 5041 15153
= 15171 15172
* 17 4807
+ 15174 5
+ 15175 1
+ 15174 8
= 15176 15177
all 15178
spec 23 5137 1929
spec 15179 15079 15180
spec 15173 5 15181
subst 15108 15110 15070 15170 15182
refl 15103
law 15184
subst 15107 15102 15070 15183 15185
+ 15091 1
+ 15084 15171
= 15187 15188
* 17 884
+ 15190 5
+ 15191 1
+ 15190 8
= 15192 15193
all 15194
spec 23 15063 1929
spec 15195 15080 15196
spec 15189 5 15197
subst 15101 15103 15071 15186 15198
refl 15096
law 15200
subst 15100 15095 15071 15199 15201
+ 15092 1
+ 4540 15187
= 15203 15204
+ 15130 1
+ 1709 8
= 15206 15207
all 15208
spec 23 64 1929
spec 15209 15081 15210
spec 15205 5 15211
subst 15094 15096 15072 15202 15212
= 15076 42
= 15075 1
+ 5137 17
+ 64 15216
* 15217 4152
+ 5041 127
+ 4540 15219
* 15220 4154
= 15221 1
+ 64 15063
+ 15223 15080
+ 4540 15084
+ 15225 1
+ 4540 15106
= 15226 15227
spec 15209 15063 15210
spec 15228 15080 15229
* 64 4152
* 15216 4152
+ 15231 15232
* 4540 4154
* 15219 4154
+ 15234 15235
= 15236 1
+ 15223 15232
+ 15225 15235
= 15239 15226
= 15235 1
+ 5137 15066
+ 15242 15067
+ 5041 15087
+ 15244 1
+ 5041 15120
= 15245 15246
spec 15179 15066 15180
spec 15247 15067 15248
* 5137 4152
* 17 4152
+ 15250 15251
* 5041 4154
* 127 4154
+ 15253 15254
= 15255 1
+ 15242 15251
+ 15244 15254
= 15258 15245
= 15254 1
+ 4575 1709
* 127 51
+ 15262 4512
= 15263 15136
refl 15261
law 15265
subst 15264 4575 17 4576 15266
* 127 319
+ 15262 341
= 15268 15269
* 142 8
+ 1467 1469
= 15271 15272
all 15273
spec 74 17 1929
spec 15274 51 15275
spec 15270 127 15276
subst 15260 15261 15067 15267 15277
refl 15257
law 15279
subst 15259 15251 15067 15278 15280
+ 1 15254
= 15255 15282
= 15253 1
* 5137 51
* 5137 127
+ 15285 15286
* 5041 51
* 5041 142
+ 15288 15289
= 15290 1
+ 5137 15286
+ 5041 15289
= 15293 15113
= 15289 1
* 1709 127
* 1 15296
* 4512 142
* 5 15298
= 15299 59
spec 5206 127 5207
refl 15297
law 15302
subst 15300 15296 15065 15301 15303
* 5041 1
* 5 5204
= 15305 15306
spec 85 1709 5154
spec 15307 127 15308
subst 15295 15297 15066 15304 15309
refl 15292
law 15311
subst 15294 15286 15066 15310 15312
+ 1 15289
= 15290 15314
spec 53 5137 1929
refl 15287
law 15317
subst 15315 15285 5137 15316 15318
subst 15291 15292 15242 15313 15319
* 5041 319
+ 15288 15305
= 15321 15322
* 15174 8
* 15174 5
* 15174 1
+ 15325 15326
= 15324 15327
all 15328
spec 74 5137 1929
spec 15329 51 15330
spec 15323 127 15331
subst 15284 15287 15242 15320 15332
refl 15252
law 15334
subst 15283 15250 15242 15333 15335
subst 15256 15257 15243 15281 15336
* 15219 1
+ 15305 341
= 15338 15339
* 15175 1
+ 15326 59
= 15341 15342
all 15343
spec 80 5137 1929
spec 15344 17 15345
spec 15340 4152 15346
subst 15241 15252 15243 15337 15347
subst 15241 15243 15080 15249 15348
refl 15238
law 15350
subst 15240 15232 15080 15349 15351
+ 1 15235
= 15236 15353
= 15234 1
* 64 51
* 64 127
+ 15356 15357
* 4540 51
* 4540 142
+ 15359 15360
= 15361 1
+ 64 15357
+ 4540 15360
= 15364 15099
* 4540 1
* 5 70
= 15366 15367
spec 85 5 5154
spec 15368 127 15369
refl 15363
law 15371
subst 15365 15357 15063 15370 15372
+ 1 15360
= 15361 15374
spec 53 64 1929
refl 15358
law 15377
subst 15375 15356 64 15376 15378
subst 15362 15363 15223 15373 15379
* 4540 319
+ 15359 15366
= 15381 15382
* 1709 8
* 1709 5
+ 15385 5176
= 15384 15386
all 15387
spec 74 64 1929
spec 15388 51 15389
spec 15383 127 15390
subst 15355 15358 15223 15380 15391
refl 15233
law 15393
subst 15354 15231 15223 15392 15394
subst 15237 15238 15224 15352 15395
* 15220 1
+ 15366 15338
= 15397 15398
* 15130 1
+ 5176 59
= 15400 15401
all 15402
spec 80 64 1929
spec 15403 15216 15404
spec 15399 4152 15405
subst 15222 15233 15224 15396 15406
subst 15222 15224 15082 15230 15407
* 15217 386
* 15220 648
= 15410 15397
refl 15409
law 15412
subst 15411 386 4152 4210 15413
* 1 648
= 15075 15415
= 15074 1
+ 64 5137
+ 15418 17
+ 4540 5041
+ 15420 1
+ 4540 15113
= 15421 15422
spec 15209 5137 15210
spec 15423 17 15424
= 15074 7507
= 15073 1
* 1 15123
* 5 25
+ 4540 59
= 15429 15430
spec 73 5 14526
spec 15431 1709 15432
= 15073 59
= 1564 1
= 1564 42
refl 532
law 15437
subst 15436 436 1709 5146 15438
subst 15435 15130 15123 15139 15439
refl 535
law 15441
subst 15434 532 15123 15440 15442
subst 15427 15428 15418 15433 15443
refl 536
law 15445
subst 15426 535 15418 15444 15446
subst 15417 15419 15217 15425 15447
refl 537
law 15449
subst 15416 536 15217 15448 15450
subst 15215 15409 15218 15414 15451
subst 15215 15218 15082 15408 15452
refl 538
law 15454
subst 15214 537 15082 15453 15455
subst 15078 15083 15072 15213 15456
subst 15077 538 15072 15457 15455
+ 15066 15123
+ 5137 15459
+ 15063 15460
+ 64 15461
+ 17 15462
+ 17 4512
+ 15087 15464
+ 5041 15465
+ 15084 15466
+ 4540 15467
+ 127 15468
= 15469 1
+ 17 15461
+ 64 15471
+ 127 15467
+ 4540 15473
= 15474 15099
= 15473 1
+ 17 15460
+ 15063 15477
+ 127 15466
+ 15084 15479
= 15480 15106
= 15479 1
+ 17 15459
+ 5137 15483
+ 127 15465
+ 5041 15485
= 15486 15113
= 15485 1
+ 15066 15124
+ 127 15464
+ 15087 15490
= 15491 15120
refl 15489
law 15493
subst 15492 15124 15068 15129 15494
+ 127 15120
+ 15087 128
= 15496 15497
spec 9657 15066 9658
spec 15498 15123 15499
subst 15488 15489 15069 15495 15500
refl 15484
law 15502
subst 15487 15483 15069 15501 15503
+ 127 15113
+ 5041 128
= 15505 15506
spec 9657 5137 9658
spec 15507 15459 15508
subst 15482 15484 15070 15504 15509
refl 15478
law 15511
subst 15481 15477 15070 15510 15512
+ 127 15106
+ 15084 128
= 15514 15515
spec 9657 15063 9658
spec 15516 15460 15517
subst 15476 15478 15071 15513 15518
refl 15472
law 15520
subst 15475 15471 15071 15519 15521
+ 127 15099
+ 4540 128
= 15523 15524
spec 9657 64 9658
spec 15525 15461 15526
subst 15470 15472 15072 15522 15527
= 15061 128
= 15060 1
+ 1 1045
+ 51 15531
* 15532 15123
+ 5 3281
+ 51 15534
* 15535 15464
= 15536 1
+ 15063 15242
+ 64 15538
+ 15123 15539
+ 15084 15244
+ 4540 15541
+ 15464 15542
= 15543 1
+ 15066 1709
+ 5137 15545
+ 15063 15546
+ 64 15547
+ 5 15548
+ 15087 4512
+ 5041 15550
+ 15084 15551
+ 4540 15552
+ 17 15553
= 15554 1
+ 5 15547
+ 64 15556
+ 17 15552
+ 4540 15558
= 15559 15099
= 15558 1
+ 5 15546
+ 15063 15562
+ 17 15551
+ 15084 15564
= 15565 15106
= 15564 1
+ 5 15545
+ 5137 15568
+ 17 15550
+ 5041 15570
= 15571 15113
+ 17 15120
+ 15087 25
= 15573 15574
spec 14708 15066 14709
spec 15575 1709 15576
refl 15569
law 15578
subst 15572 15568 15459 15577 15579
+ 17 15113
+ 5041 25
= 15581 15582
spec 14708 5137 14709
spec 15583 15545 15584
subst 15567 15569 15460 15580 15585
refl 15563
law 15587
subst 15566 15562 15460 15586 15588
+ 17 15106
+ 15084 25
= 15590 15591
spec 14708 15063 14709
spec 15592 15546 15593
subst 15561 15563 15461 15589 15594
refl 15557
law 15596
subst 15560 15556 15461 15595 15597
+ 17 15099
+ 4540 25
= 15599 15600
spec 14708 64 14709
spec 15601 15547 15602
subst 15555 15557 15462 15598 15603
+ 1709 15539
+ 5 15605
+ 4512 15542
+ 17 15607
= 15608 25
= 15607 1
+ 1709 15538
+ 64 15611
+ 4512 15541
+ 4540 15613
= 15614 15099
= 15613 1
+ 1709 15242
+ 15063 15617
+ 4512 15244
+ 15084 15619
= 15620 15106
= 15619 1
+ 1709 15066
+ 5137 15623
+ 4512 15087
+ 5041 15625
= 15626 15113
spec 15137 15066 15138
refl 15624
law 15629
subst 15627 15623 15545 15628 15630
+ 4512 15113
+ 5041 15135
= 15632 15633
+ 4807 8
+ 4807 1
+ 5 15636
= 15635 15637
all 15638
spec 34 1709 1929
spec 15639 5137 15640
spec 15634 15066 15641
subst 15622 15624 15546 15631 15642
refl 15618
law 15644
subst 15621 15617 15546 15643 15645
+ 4512 15106
+ 15084 15135
= 15647 15648
spec 15639 15063 15640
spec 15649 15242 15650
subst 15616 15618 15547 15646 15651
refl 15612
law 15653
subst 15615 15611 15547 15652 15654
+ 4512 15099
+ 4540 15135
= 15656 15657
spec 15639 64 15640
spec 15658 15538 15659
subst 15610 15612 15548 15655 15660
refl 15606
law 15662
subst 15609 15605 15548 15661 15663
+ 15464 1
+ 17 15135
= 15665 15666
spec 14382 1709 14383
spec 15667 15539 15668
subst 15544 15606 15549 15664 15669
subst 15544 15549 15462 15604 15670
* 51 15123
* 15531 15123
+ 15672 15673
* 51 15464
* 15534 15464
+ 15675 15676
= 15677 1
+ 15123 15673
+ 15464 15676
= 15680 15665
= 15676 1
+ 15063 15066
+ 15418 15683
+ 15084 15087
+ 15420 15685
= 15686 1
+ 5137 15683
+ 64 15688
+ 5041 15685
+ 4540 15690
= 15691 15099
+ 5041 15106
+ 15084 15113
= 15693 15694
+ 15174 1
+ 5 15696
= 15177 15697
all 15698
spec 34 5137 1929
spec 15699 15063 15700
spec 15695 15066 15701
refl 15689
law 15703
subst 15692 15688 15538 15702 15704
spec 15423 15683 15424
subst 15687 15689 15539 15705 15706
* 1045 15123
+ 15428 15708
* 5 15464
* 3281 15464
+ 15710 15711
= 15712 1
+ 15418 15708
+ 15420 15711
= 15715 15421
= 15711 1
* 1045 5
* 1045 1709
+ 15718 15719
* 3281 17
* 3281 4512
+ 15721 15722
= 15723 1
+ 15063 15719
+ 15084 15722
= 15726 15106
= 15722 1
* 127 1709
* 1 15729
* 142 4512
* 5 15731
= 15732 59
= 15731 1
* 436 127
* 1563 142
= 15736 3855
refl 15735
law 15738
subst 15737 436 1709 5146 15739
= 1 15736
* 142 341
= 5124 15742
spec 5071 17 5072
spec 15743 127 15744
subst 15741 15735 15729 15745 15739
subst 15734 15735 15296 15740 15746
subst 15734 15296 15065 15301 15747
refl 15730
law 15749
subst 15733 15729 15065 15748 15750
spec 5153 1709 5155
subst 15728 15730 15066 15751 15752
refl 15725
law 15754
subst 15727 15719 15066 15753 15755
+ 1 15722
= 15723 15757
= 15721 1
* 1 163
* 5 161
= 15761 59
refl 15760
law 15763
subst 15762 163 4002 4015 15764
spec 5153 5 5155
subst 15759 15760 15063 15765 15766
refl 15720
law 15768
subst 15758 15718 15063 15767 15769
subst 15724 15725 15683 15756 15770
* 3281 25
+ 15721 5151
= 15772 15773
* 1699 8
* 1699 5
* 1699 1
+ 15776 15777
= 15775 15778
all 15779
spec 74 1045 1929
spec 15780 5 15781
spec 15774 1709 15782
subst 15717 15720 15683 15771 15783
refl 15714
law 15785
subst 15716 15708 15683 15784 15786
+ 1 15711
= 15712 15788
refl 15709
law 15790
subst 15789 15428 15418 15433 15791
subst 15713 15714 15684 15787 15792
* 15534 1
+ 59 5151
= 15794 15795
spec 79 1045 14552
spec 15796 15123 15797
subst 15682 15709 15684 15793 15798
subst 15682 15684 15539 15707 15799
refl 15679
law 15801
subst 15681 15673 15539 15800 15802
+ 1 15676
= 15677 15804
= 15675 1
* 51 1709
+ 248 15807
* 51 4512
+ 3284 15809
= 15810 1
+ 5 15807
+ 17 15809
= 15813 25
spec 56 1709 1929
refl 15812
law 15816
subst 15814 15807 1709 15815 15817
+ 1 15809
= 15810 15819
refl 15808
law 15821
subst 15820 248 5 3317 15822
subst 15811 15812 15123 15818 15823
* 51 25
+ 3284 55
= 15825 15826
* 51 8
+ 248 55
= 15828 15829
all 15830
spec 74 51 1929
spec 15831 5 15832
spec 15827 1709 15833
subst 15806 15808 15123 15824 15834
refl 15674
law 15836
subst 15805 15672 15123 15835 15837
subst 15678 15679 15540 15803 15838
* 15535 1
+ 55 15794
= 15840 15841
spec 4178 15531 4179
spec 15842 15123 15843
subst 15537 15674 15540 15839 15844
subst 15537 15540 15462 15671 15845
* 15532 532
* 15535 1564
= 15848 15840
refl 15847
law 15850
subst 15849 532 15123 15440 15851
* 1 1564
= 15060 15853
= 753 1
+ 15531 51
+ 15534 51
= 15857 1
+ 51 1045
+ 1 15859
+ 5 319
+ 51 8
= 15861 15862
spec 34 1 1929
spec 33 51 15864
spec 15863 1045 15865
+ 1045 51
+ 1 15867
+ 3281 51
+ 5 15869
= 15870 8
+ 3281 1
+ 1 3281
= 15872 15873
spec 15 1045 1929
spec 15874 51 15875
refl 15868
law 15877
subst 15871 15867 15859 15876 15878
+ 15534 1
+ 5 15872
= 15880 15881
spec 22 1045 14424
spec 15882 51 15883
subst 15858 15868 15860 15879 15884
subst 15858 15860 15532 15866 15885
s 15531
= 1 15857
+ 15531 0
s 15889
+ 15534 0
s 15891
= 15892 208
add0 15531
law 15894
refl 15890
law 15896
subst 15893 15889 15531 15895 15897
addS 15531 0
law 15899
subst 15858 15890 15887 15898 15900
refl 15856
law 15902
subst 15888 15856 15887 15901 15903
= 753 208
= 655 1
* 4152 1
* 4154 5
= 15908 1
+ 55 341
+ 248 1467
= 15911 1
+ 1 341
+ 5 1467
= 15914 8
refl 15913
law 15916
subst 15915 341 1045 5160 15917
+ 1 1467
= 15911 15919
refl 15910
law 15921
subst 15920 55 1 8766 15922
subst 15912 15913 15531 15918 15923
spec 4174 1 4180
subst 15909 15910 15531 15924 15925
= 655 64
refl 391
law 15928
subst 15927 386 4152 4210 15929
subst 15906 15907 15531 15926 15930
refl 531
law 15932
subst 15905 391 15531 15931 15933
subst 15855 15887 15856 15904 15934
subst 15855 15856 15532 15886 15935
refl 533
law 15937
subst 15854 531 15532 15936 15938
subst 15530 15847 15533 15852 15939
subst 15530 15533 15462 15846 15940
refl 534
law 15942
subst 15529 533 15462 15941 15943
subst 15062 15463 15072 15528 15944
subst 15062 15072 538 15458 15945
gen 15946
gen 15947
gen 15948
gen 15949
mp 543 15059 15950
intro 15951
imp 510 13853
all 15953
imp 15954 89
all 15955
imp 15956 89
imp 219 15957
all 15958
spec 15958 1 1929
spec 107 1 1929
mp 107 15960 15961
intro 15962
imp 390 13853
all 15964
imp 15965 89
all 15966
imp 15967 89
imp 466 15968
imp 15958 15969
all 15970
= 7 0
imp 15972 89
all 15973
imp 15974 89
imp 15975 521
all 15976
imp 15977 89
all 15978
imp 15979 89
imp 112 15980
ind 15958
s 6315
* 15983 1
* 268 0
s 15985
= 15984 15986
imp 15987 89
all 15988
imp 15989 89
imp 15975 15990
all 15991
spec 15978 0 1929
imp 112 201
imp 266 15994
spec 3018 0 3019
spec 15995 1 15996
mp 15975 15997 1929
mp 112 15998 6524
mp 195 3005 15999
intro 16000
dne 16001
intro 16002
gen 16003
mp 15992 15993 16004
intro 16005
intro 16006
mp 15981 15982 16007
spec 13093 5 13094
mp 117 16009 13096
mp 466 16010 1929
mp 219 1929 16011
* 12589 17
s 16013
= 13863 16014
imp 16015 89
all 16016
imp 16017 89
imp 5397 16018
all 16019
imp 16020 89
all 16021
imp 16022 89
* 471 5
= 16024 14057
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
all 16029
* 601 5
= 16031 14068
imp 16032 89
all 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 1531 16038
imp 14004 16039
imp 12587 16040
imp 1832 16041
imp 6305 2136
imp 332 16043
all 16044
* 772 5
s 14093
= 16046 16047
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
all 16052
imp 16053 89
imp 466 16054
imp 5384 16055
imp 16045 16056
imp 2838 16057
all 16058
imp 451 2209
imp 332 16060
all 16061
* 805 5
* 11882 1
s 16064
= 16063 16065
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 466 16072
imp 462 16073
imp 16062 16074
imp 3524 16075
all 16076
all 16077
spec 487 127 1929
spec 16078 17 16079
spec 16059 17 16080
spec 16042 5 16081
mp 447 16082 1929
mp 458 16083 1929
spec 107 17 1929
mp 5283 16084 16085
mp 827 16086 1929
* 14198 17
s 16088
= 14226 16089
imp 16090 89
all 16091
imp 16092 89
imp 8479 16093
all 16094
imp 16095 89
all 16096
imp 16097 89
= 7 876
imp 16099 89
all 16100
imp 16101 89
* 12846 1
* 12877 17
s 16104
= 16103 16105
imp 16106 89
all 16107
imp 16108 89
imp 16102 16109
all 16110
imp 16111 89
all 16112
imp 16113 89
* 142 16089
+ 16115 17
* 14198 16116
s 16117
= 14226 16118
imp 16119 89
all 16120
imp 16121 89
imp 8479 16122
all 16123
* 17 14057
+ 16125 1
spec 16112 16126 1929
* 805 1
= 16128 5
imp 16129 89
all 16130
imp 16131 89
s 14302
* 13912 16133
* 127 16133
+ 16135 5
* 12589 16136
s 16137
= 1 16118
* 14198 1
s 16140
* 142 16141
+ 16142 1
* 14198 16143
s 16144
* 14200 16141
= 16145 16146
* 12877 1
s 16148
* 5 16149
+ 16150 1
* 12877 16151
s 16152
* 12877 5
s 16154
* 16155 16149
= 16153 16156
all 16157
spec 498 12589 1929
spec 16158 127 16159
spec 16147 5 16160
refl 16138
law 16162
subst 16139 16138 16134 16161 16163
imp 1869 89
* 14200 16089
= 14226 16166
imp 16167 89
all 16168
imp 16169 89
* 12877 282
s 16171
= 16128 16172
imp 16173 89
all 16174
imp 16175 89
* 16172 5
= 16128 16177
imp 16178 89
all 16179
imp 16180 89
imp 16176 16181
= 14150 17
imp 16183 89
all 16184
imp 16185 89
= 14150 69
imp 16187 89
all 16188
imp 16189 89
imp 16186 16190
all 16191
* 208 599
s 16193
spec 352 16194 1929
spec 16192 13912 16195
spec 16182 16133 16196
= 16103 16172
imp 16198 89
all 16199
imp 16200 89
imp 5841 16201
spec 16202 1 1929
spec 224 142 13810
spec 354 142 5398
mp 8479 16205 1929
mp 2986 16204 16206
mp 16165 16207 1929
mp 1572 16203 16208
mp 14230 16197 16209
mp 16170 1929 16210
intro 16211
* 12877 127
s 16213
* 16172 16214
= 16103 16215
imp 16216 89
all 16217
imp 16218 89
subst 1275 1 142 1929 3762
* 876 777
s 16221
* 16222 1
= 16223 5
imp 16224 89
all 16225
imp 16226 89
* 16133 13912
= 1 16166
* 14200 1
* 1 14200
= 16230 16231
spec 66 13912 1929
spec 16232 16133 16233
refl 16134
law 16235
subst 16229 16134 16228 16234 16236
* 11852 1
= 16238 16089
imp 16239 89
all 16240
imp 16241 89
= 16223 16214
imp 16243 89
all 16244
imp 16245 89
* 16214 5
= 16223 16247
imp 16248 89
all 16249
imp 16250 89
imp 16246 16251
* 2374 810
s 16253
* 16254 1
= 16255 17
imp 16256 89
all 16257
imp 16258 89
= 16255 69
imp 16260 89
all 16261
imp 16262 89
imp 16259 16263
all 16264
spec 352 11823 1929
spec 16265 16133 16266
spec 16252 13912 16267
* 11823 17
= 16269 16133
spec 16240 17 1929
mp 16270 16271 1929
intro 16272
mp 16242 16268 16273
subst 16227 16228 16134 16237 16274
subst 16219 142 1 16220 16275
mp 16170 1929 16276
intro 16277
mp 16165 16212 16278
intro 16279
dne 16280
subst 16132 16134 16138 16164 16281
intro 16282
gen 16283
mp 16124 16127 16284
intro 16285
mp 16114 1929 16286
intro 16287
gen 16288
mp 16027 1929 16289
intro 16290
dne 16291
mp 16098 1929 16292
intro 16293
gen 16294
mp 16030 16087 16295
intro 16296
dne 16297
mp 16023 1929 16298
intro 16299
gen 16300
mp 15956 16012 16301
intro 16302
dne 16303
intro 16304
intro 16305
gen 16306
mp 15971 16008 16307
mp 15959 15963 16308
intro 16309
intro 16310
gen 16311
gen 16312
mp 530 15952 16313
intro 16314
* 17 3968
+ 16316 5
* 127 16317
s 16318
= 16319 1
* 17 17
* 5 16321
* 1 16322
+ 4183 4540
+ 16323 16324
+ 51 16325
s 436
* 16327 3968
= 1 16328
= 16328 1
+ 51 4540
+ 51 4183
* 16331 16332
+ 51 1709
* 16334 4003
= 16335 1
+ 16323 4540
+ 16332 16337
* 5 15065
+ 16339 1709
+ 4003 16340
= 16341 1
+ 4183 16337
+ 51 16343
+ 4002 16340
+ 51 16345
= 16346 319
+ 16339 1
+ 4002 16348
+ 4002 1
+ 16339 16350
= 16349 16351
+ 1704 8
+ 5 4007
= 16353 16354
all 16355
spec 34 4183 1929
spec 16356 16323 16357
spec 16352 4540 16358
refl 16344
law 16360
subst 16347 16343 16325 16359 16361
+ 4003 1
+ 51 16350
= 16363 16364
+ 2271 1
= 16366 15862
all 16367
spec 23 51 1929
spec 16368 4183 16369
spec 16365 16337 16370
subst 16342 16344 16326 16362 16371
* 51 16332
* 4540 16332
+ 16373 16374
* 51 4003
* 1709 4003
+ 16376 16377
= 16378 1
+ 16332 16374
+ 4003 16377
= 16381 16363
= 16377 1
+ 4540 16323
+ 1709 1
+ 1 1709
= 16385 16386
spec 15 4540 1929
spec 16387 16323 16388
* 4540 4183
+ 15359 16390
* 1709 51
* 1709 4002
+ 16392 16393
= 16394 1
+ 4540 16390
+ 1709 16393
= 16397 16385
= 16393 1
* 1 16321
* 5 16400
* 5 15064
* 17 16402
= 16403 1
* 64 16321
spec 15368 16321 15369
* 59 16321
* 69 15064
* 1 15064
= 16408 16409
refl 16407
law 16411
subst 16410 59 64 4455 16412
= 1 16408
spec 5056 1 5057
spec 84 16321 16415
subst 16414 16407 16401 16416 16412
subst 16404 16407 16405 16413 16417
subst 16404 16405 16323 16406 16418
* 17 4183
* 5 16420
* 127 4002
* 17 16422
= 16423 70
= 16422 1
* 4183 17
spec 5183 17 5184
* 70 17
* 163 127
= 16429 1045
refl 16428
law 16431
subst 16430 70 4183 4662 16432
= 1 16429
spec 5055 17 5194
subst 16434 16428 16420 16435 16432
subst 16425 16428 16426 16433 16436
subst 16425 16426 16400 16427 16437
refl 16421
law 16439
subst 16424 16420 16400 16438 16440
spec 7232 4183 7233
subst 16399 16421 16401 16441 16442
subst 16399 16401 16323 16419 16443
refl 16396
law 16445
subst 16398 16390 16323 16444 16446
+ 1 16393
= 16394 16448
spec 53 4540 1929
refl 16391
law 16451
subst 16449 15359 4540 16450 16452
subst 16395 16396 16384 16447 16453
* 1709 319
+ 16392 5176
= 16455 16456
* 4512 8
+ 5043 5204
= 16458 16459
all 16460
spec 74 4540 1929
spec 16461 51 16462
spec 16457 4183 16463
subst 16383 16391 16384 16454 16464
subst 16383 16384 16337 16389 16465
refl 16380
law 16467
subst 16382 16374 16337 16466 16468
+ 1 16377
= 16378 16470
= 16376 1
* 51 51
* 51 4183
+ 16473 16474
* 51 4002
+ 16473 16476
= 16477 1
+ 51 16474
+ 51 16476
= 16480 319
spec 56 4183 1929
refl 16479
law 16483
subst 16481 16474 4183 16482 16484
+ 1 16476
= 16477 16486
spec 56 51 1929
refl 16475
law 16489
subst 16487 16473 51 16488 16490
subst 16478 16479 16332 16485 16491
* 51 319
+ 16473 55
= 16493 16494
spec 15831 51 15832
spec 16495 4183 16496
subst 16472 16475 16332 16492 16497
refl 16375
law 16499
subst 16471 16373 16332 16498 16500
subst 16379 16380 16338 16469 16501
* 16334 1
+ 55 5176
= 16503 16504
spec 4178 4540 4179
spec 16505 16332 16506
subst 16336 16375 16338 16502 16507
subst 16336 16338 16326 16372 16508
* 16331 489
* 16334 3968
= 16511 16503
= 3968 1
+ 4183 51
+ 1 4002
= 16350 16515
spec 15 4183 1929
spec 16516 51 16517
s 4183
= 1 4006
= 4006 1
+ 4183 0
s 16522
= 4026 208
add0 4183
law 16525
refl 16523
law 16527
subst 16524 16522 4183 16526 16528
addS 4183 0
law 16530
subst 16521 16523 16519 16529 16531
refl 16514
law 16533
subst 16520 16514 16519 16532 16534
= 3968 208
refl 489
law 16537
subst 16536 70 4183 4662 16538
subst 16513 16519 16514 16535 16539
subst 16513 16514 16332 16518 16540
refl 16510
law 16542
subst 16512 489 16332 16541 16543
* 1 3968
= 16328 16545
= 16327 1
+ 4540 51
spec 16387 51 16388
s 4540
+ 1709 51
= 1 16551
= 16551 1
+ 4540 0
s 16554
+ 1709 0
s 16556
= 16557 208
add0 4540
law 16559
refl 16555
law 16561
subst 16558 16554 4540 16560 16562
addS 4540 0
law 16564
subst 16553 16555 16550 16563 16565
refl 16548
law 16567
subst 16552 16548 16550 16566 16568
= 16327 208
refl 494
law 16571
subst 16570 69 4540 4543 16572
subst 16547 16550 16548 16569 16573
subst 16547 16548 16331 16549 16574
refl 495
law 16576
subst 16546 494 16331 16575 16577
subst 16330 16510 16333 16544 16578
subst 16330 16333 16326 16509 16579
subst 16329 495 16326 16580 16577
+ 16325 51
+ 4002 1709
+ 16339 16583
+ 16584 51
= 16585 1
+ 51 16324
+ 16323 16587
+ 16339 319
+ 51 16348
= 16589 16590
* 17 15086
+ 16592 8
+ 16592 1
+ 5 16594
= 16593 16595
all 16596
spec 34 16323 1929
spec 16597 51 16598
spec 16591 16324 16599
+ 16324 51
+ 16323 16601
+ 16583 51
+ 16339 16603
= 16604 16348
= 16603 1
+ 4183 16331
+ 4002 319
= 16608 16364
spec 16356 51 16357
spec 16609 4540 16610
+ 4183 16548
+ 4002 16551
= 16613 16350
refl 16612
law 16615
subst 16614 16548 16331 16549 16616
+ 16583 1
+ 4002 16385
= 16618 16619
+ 1704 5
+ 16621 1
= 16622 16353
all 16623
spec 23 4183 1929
spec 16624 4540 16625
spec 16620 51 16626
subst 16606 16612 16607 16617 16627
subst 16606 16607 16587 16611 16628
refl 16602
law 16630
subst 16605 16601 16587 16629 16631
+ 16584 1
+ 16339 16618
= 16633 16634
+ 16592 5
+ 16636 1
= 16637 16593
all 16638
spec 23 16323 1929
spec 16639 16324 16640
spec 16635 51 16641
subst 16586 16602 16588 16632 16642
subst 16586 16588 16326 16600 16643
s 16325
= 1 16585
+ 16325 0
s 16647
+ 16584 0
s 16649
= 16650 208
add0 16325
law 16652
refl 16648
law 16654
subst 16651 16647 16325 16653 16655
addS 16325 0
law 16657
subst 16586 16648 16645 16656 16658
refl 16582
law 16660
subst 16646 16582 16645 16659 16661
= 16319 208
= 16318 1
* 1 4540
+ 16665 5
+ 1 16666
* 17 16667
* 5 1709
+ 16669 17
+ 5 16670
* 127 16671
= 16672 1
* 17 16666
+ 70 16674
* 127 16670
+ 163 16676
= 16677 1
+ 4183 16674
+ 4002 16676
= 16680 16350
= 16676 1
* 17 16665
+ 16683 69
* 127 16669
+ 16685 436
= 16686 1
+ 16323 69
+ 16339 436
= 16689 16348
refl 16688
law 16691
subst 16690 69 4540 4543 16692
+ 1 436
= 16686 16694
= 16685 1
* 17 4540
* 1 16697
* 5 15729
= 16699 59
= 15729 1
* 4540 17
spec 7232 17 7233
* 69 17
= 15735 1045
refl 16704
law 16706
subst 16705 69 4540 4543 16707
= 1 15735
spec 7242 17 7243
subst 16709 16704 16697 16710 16707
subst 16701 16704 16702 16708 16711
subst 16701 16702 16322 16703 16712
refl 16698
law 16714
subst 16700 16697 16322 16713 16715
* 4183 4540
spec 5183 4540 5184
* 70 4540
* 163 1709
= 16720 5137
refl 16719
law 16722
subst 16721 70 4183 4662 16723
= 1 16720
spec 5055 4540 5194
subst 16725 16719 16683 16726 16723
subst 16696 16719 16717 16724 16727
subst 16696 16717 16698 16718 16728
subst 16696 16698 16323 16716 16729
refl 16684
law 16731
subst 16695 16683 16323 16730 16732
subst 16687 16688 16337 16693 16733
+ 16669 1
* 127 16735
+ 16685 341
= 16736 16737
spec 15274 16665 15275
spec 16738 5 16739
subst 16682 16684 16337 16734 16740
refl 16679
law 16742
subst 16681 16674 16337 16741 16743
+ 1 16676
= 16677 16745
refl 16675
law 16747
subst 16746 70 4183 4662 16748
subst 16678 16679 16343 16744 16749
spec 15274 1 15275
spec 14489 16666 16751
subst 16673 16675 16343 16750 16752
subst 16673 16343 16325 16359 16753
= 16318 341
= 16317 1
+ 16666 1
+ 16670 5
= 16758 1
+ 16665 13
+ 16669 8
+ 5 16735
= 16761 16762
* 17 4512
+ 16764 8
+ 16764 1
+ 5 16766
= 16765 16767
all 16768
spec 34 16665 1929
spec 16769 1 16770
spec 16763 5 16771
+ 16665 8
+ 16669 18
= 16774 16735
refl 16773
law 16776
subst 16775 8 13 7939 16777
+ 16670 1
+ 16669 25
= 16779 16780
+ 16764 5
+ 16782 1
= 16783 16765
all 16784
spec 23 16665 1929
spec 16785 5 16786
spec 16781 1 16787
subst 16759 16773 16760 16778 16788
subst 16759 16760 16667 16772 16789
= 16317 13
= 16316 1
* 5 16332
* 17 4003
= 16794 1
+ 5 16665
spec 2273 16665 2274
* 5 4183
+ 14474 16798
* 17 4002
+ 4575 16800
= 16801 1
+ 5 16798
+ 17 16800
= 16804 25
= 16800 1
* 64 17
spec 15368 17 15369
* 59 17
* 69 127
= 16810 1045
refl 16809
law 16812
subst 16811 59 64 4455 16813
= 1 16810
spec 84 17 16415
subst 16815 16809 16798 16816 16813
subst 16806 16809 16807 16814 16817
subst 16806 16807 16665 16808 16818
refl 16803
law 16820
subst 16805 16798 16665 16819 16821
+ 1 16800
= 16801 16823
refl 16799
law 16825
subst 16824 14474 5 9381 16826
subst 16802 16803 16796 16822 16827
spec 14505 4183 14506
subst 16795 16799 16796 16828 16829
subst 16795 16796 16666 16797 16830
= 16316 70
refl 490
law 16833
subst 16832 489 16332 16541 16834
subst 16792 16793 16666 16831 16835
refl 491
law 16837
subst 16791 490 16666 16836 16838
subst 16756 16757 16667 16790 16839
refl 492
law 16841
subst 16755 491 16667 16840 16842
subst 16664 16668 16325 16754 16843
refl 493
law 16845
subst 16663 492 16325 16844 16846
subst 16320 16645 16582 16662 16847
subst 16320 16582 16326 16644 16848
subst 16320 16326 495 16581 16849
gen 16850
gen 16851
gen 16852
mp 499 16315 16853
intro 16854
* 11203 5
* 11823 1
s 16857
= 16856 16858
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
all 16863
imp 16864 89
= 58 282
imp 16866 89
all 16867
spec 12586 208 1929
spec 323 1 1929
mp 323 16869 16870
spec 5405 127 5406
+ 208 5
= 16873 17
spec 508 5 1929
+ 6 17
= 16876 1
+ 51 13
+ 183 5
= 1 16879
= 16879 1
+ 9608 5
= 16882 1
+ 51 18
= 16884 319
refl 15862
law 16886
subst 16885 8 13 7939 16887
+ 9608 1
+ 51 25
= 16889 16890
spec 16368 5 16369
spec 16891 1 16892
subst 16883 15862 16878 16888 16893
= 16879 13
refl 7
law 16896
subst 16895 6 2271 2293 16897
subst 16881 16366 16878 16894 16898
subst 16880 7 16878 16899 16897
+ 319 5
spec 16368 1 16369
spec 16367 5 16902
= 16876 42
refl 16873
law 16905
subst 16904 208 319 2322 16906
subst 16877 16901 16878 16903 16907
subst 16877 16878 7 16900 16908
subst 16877 7 17 1929 16909
mp 16874 16875 16910
intro 16911
mp 510 16872 16912
mp 2977 16913 1929
mp 1531 16871 16914
* 12728 5
s 16238
= 16916 16917
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
* 11203 1
* 11202 11202
* 11202 16926
s 16927
= 16925 16928
imp 16929 89
all 16930
= 319 11202
imp 16932 89
all 16933
imp 16934 89
spec 434 467 1929
= 319 655
imp 16937 89
all 16938
imp 16939 89
imp 332 16940
imp 6253 16941
spec 339 183 1929
spec 16942 282 16943
mp 6249 16944 14035
mp 2838 16945 1929
mp 16935 16936 16946
* 650 777
s 16948
* 16949 5
s 16223
= 16950 16951
imp 16952 89
all 16953
imp 16954 89
imp 16955 89
all 16956
imp 16957 89
* 648 12727
* 3927 16959
+ 16960 5
* 12728 16961
= 16962 16917
imp 16963 89
all 16964
imp 16965 89
* 386 11202
* 3967 16967
+ 16968 1
spec 16956 16969 1929
* 11203 16969
* 11823 16968
s 16972
= 16971 16973
spec 16964 16968 1929
= 16962 1
* 11203 16968
+ 16977 16925
* 12728 16960
+ 16979 16916
= 16980 1
+ 16977 16928
* 12727 12727
* 12727 16983
s 16984
+ 16979 16985
= 16986 1
* 600 16968
s 16988
+ 16977 16989
* 11761 16960
s 16991
+ 16979 16992
= 16993 1
+ 11203 600
* 16995 16968
s 16996
+ 12728 11761
* 16998 16960
s 16999
* 1 16960
s 17001
= 17000 17002
= 1 11852
= 11852 1
+ 386 183
* 17006 599
s 17007
+ 648 386
* 17009 606
s 17010
= 17011 1
+ 11202 600
s 17013
= 1 16998
+ 12728 1
+ 12727 1
s 17017
= 17016 17018
spec 11 11202 1929
spec 17019 600 17020
refl 16995
law 17022
subst 17015 16995 17014 17021 17023
= 17011 208
* 17009 1
+ 658 391
= 17026 17027
+ 650 5
* 17029 1
+ 13311 59
= 17030 17031
all 17032
spec 80 386 1929
spec 17033 183 17034
spec 17028 599 17035
refl 17008
law 17037
subst 17025 17007 17013 17036 17038
subst 17012 17014 16995 17024 17039
s 7107
= 11852 17041
+ 386 17
s 17043
= 1 17009
addS 386 17
law 17046
refl 17006
law 17048
subst 17045 17006 17044 17047 17049
= 650 208
+ 648 127
= 1 17052
refl 17043
law 17054
subst 17053 17043 142 1929 17055
refl 648
law 17057
subst 17051 142 17043 17056 17058
subst 14638 17044 17006 17050 17059
refl 11823
law 17061
subst 17042 648 17006 17060 17062
subst 17005 17008 16995 17040 17063
subst 17004 11823 16995 17064 17062
refl 16997
law 17066
subst 17003 16995 11823 17065 17067
+ 16977 16988
s 17069
+ 16979 16991
s 17071
= 17072 208
= 1 16999
* 16998 1
* 12728 1
* 11761 1
+ 17076 17077
= 17075 17078
+ 16949 5
* 17080 1
* 16949 1
+ 17082 59
= 17081 17083
all 17084
spec 80 11203 1929
spec 17085 600 17086
spec 17079 16968 17087
refl 16996
law 17089
subst 17074 16996 17069 17088 17090
refl 17070
law 17092
subst 17073 17069 16996 17091 17093
addS 16977 16988
law 17095
subst 16994 17070 16997 17094 17096
subst 16994 16997 16973 17068 17097
+ 16979 208
= 16986 17099
= 1 16991
= 16991 1
* 183 3967
* 599 16967
* 17103 17104
* 606 16959
* 1 17106
= 17107 16984
* 386 3927
= 1 17109
= 17109 1
* 386 6327
* 386 17
* 648 17113
= 17114 658
refl 17112
law 17116
subst 17115 6327 599 1929 17117
+ 16669 4002
+ 4540 17119
+ 5 17120
= 1 17114
= 17114 1
+ 5 4540
* 4152 17124
* 4154 15067
= 17126 1
+ 17124 17119
+ 15067 1
+ 17 16385
= 17129 17130
spec 14382 4540 14383
spec 17131 17119 17132
* 51 17124
* 127 17124
+ 17134 17135
* 51 15067
* 142 15067
+ 17137 17138
= 17139 1
+ 17124 17135
+ 15067 17138
= 17142 17129
= 17138 1
+ 4002 16669
spec 4009 16669 4010
* 127 4540
+ 163 17147
* 142 1709
+ 161 17149
= 17150 1
+ 4002 17147
+ 1704 17149
= 17153 4007
= 17149 1
* 5 436
* 17 1563
= 17157 70
refl 17156
law 17159
subst 17158 436 1709 5146 17160
* 4002 17
spec 5052 17 5058
* 163 17
* 161 127
= 17165 1045
refl 17164
law 17167
subst 17166 163 4002 4015 17168
= 1 17165
spec 5067 17 5073
subst 17170 17164 17147 17171 17168
subst 17155 17164 17162 17169 17172
subst 17155 17162 17156 17163 17173
subst 17155 17156 16669 17161 17174
refl 17152
law 17176
subst 17154 17147 16669 17175 17177
+ 1 17149
= 17150 17179
refl 17148
law 17181
subst 17180 163 4002 4015 17182
subst 17151 17152 17145 17178 17183
* 142 25
+ 161 1469
= 17185 17186
* 282 8
+ 1434 1436
= 17188 17189
all 17190
spec 74 127 1929
spec 17191 5 17192
spec 17187 4540 17193
subst 17144 17148 17145 17184 17194
subst 17144 17145 17119 17146 17195
refl 17141
law 17197
subst 17143 17135 17119 17196 17198
+ 1 17138
= 17139 17200
= 17137 1
* 51 4540
+ 248 17203
+ 3284 15807
= 17205 1
+ 5 17203
+ 17 15807
= 17208 25
spec 56 4540 1929
refl 17207
law 17211
subst 17209 17203 4540 17210 17212
+ 1 15807
= 17205 17214
refl 17204
law 17216
subst 17215 248 5 3317 17217
subst 17206 17207 17124 17213 17218
spec 15827 4540 15833
subst 17202 17204 17124 17219 17220
refl 17136
law 17222
subst 17201 17134 17124 17221 17223
subst 17140 17141 17128 17199 17224
spec 4174 17124 4180
subst 17127 17136 17128 17225 17226
subst 17127 17128 17121 17133 17227
* 4152 6327
* 4154 17113
= 17230 4172
= 17113 1
* 9608 5
* 4152 17
= 17234 1
+ 248 69
+ 3284 436
= 17237 1
+ 5 69
+ 17 436
= 17240 25
refl 17239
law 17242
subst 17241 69 4540 4543 17243
= 17237 16694
refl 17236
law 17246
subst 17245 248 5 3317 17247
subst 17238 17239 17124 17244 17248
= 15907 15910
spec 4178 17 4179
spec 17250 5 17251
subst 17235 17236 17124 17249 17252
= 17113 4183
refl 6327
law 17255
subst 17254 183 9608 9640 17256
subst 17232 17233 17124 17253 17257
refl 17229
law 17259
subst 17231 6327 17124 17258 17260
* 1 17113
= 17114 17262
subst 17263 386 4152 4210 17117
subst 17123 17229 17125 17261 17264
subst 17123 17125 17121 17228 17265
subst 17122 17112 17121 17266 17117
* 9608 4149
+ 17 1704
* 4152 17269
= 17270 1
+ 4540 16669
+ 4149 17272
+ 1709 16764
+ 17269 17274
= 17275 1
+ 4002 17272
+ 5 17277
+ 1704 17274
+ 17 17279
= 17280 25
= 17279 1
+ 4540 17145
+ 1704 16764
+ 1709 17284
= 17285 16385
refl 17283
law 17287
subst 17286 17145 17119 17146 17288
+ 1704 16385
+ 1709 4007
= 17290 17291
+ 884 8
+ 884 1
+ 5 17294
= 17293 17295
all 17296
spec 34 4002 1929
spec 17297 4540 17298
spec 17292 16669 17299
subst 17282 17283 17120 17289 17300
refl 17278
law 17302
subst 17281 17277 17120 17301 17303
+ 17269 1
+ 17 4007
= 17305 17306
spec 14382 4002 14383
spec 17307 17272 17308
subst 17276 17278 17121 17304 17309
* 51 4149
* 17 4149
+ 17311 17312
* 51 17269
* 127 17269
+ 17314 17315
= 17316 1
+ 4149 17312
+ 17269 17315
= 17319 17305
= 17315 1
+ 69 16800
* 127 1704
+ 436 17323
= 17324 1
+ 4540 16800
+ 1709 17323
= 17327 16385
= 17323 1
* 4540 127
spec 7232 127 7233
* 436 142
= 17332 3855
refl 16810
law 17334
subst 17333 69 4540 4543 17335
= 1 17332
spec 7242 127 7243
subst 17337 16810 16800 17338 17335
subst 17329 16810 17330 17336 17339
subst 17329 17330 16669 17331 17340
refl 17326
law 17342
subst 17328 16800 16669 17341 17343
+ 1 17323
= 17324 17345
refl 17322
law 17347
subst 17346 69 4540 4543 17348
subst 17325 17326 17272 17344 17349
* 127 25
+ 436 341
= 17351 17352
spec 15274 5 15275
spec 17353 4002 17354
subst 17321 17322 17272 17350 17355
refl 17318
law 17357
subst 17320 17312 17272 17356 17358
+ 1 17315
= 17316 17360
= 17314 1
+ 248 16476
* 51 1704
+ 3284 17364
= 17365 1
+ 5 16476
+ 17 17364
= 17368 25
spec 56 4002 1929
refl 17367
law 17371
subst 17369 16476 4002 17370 17372
+ 1 17364
= 17365 17374
refl 17363
law 17376
subst 17375 248 5 3317 17377
subst 17366 17367 4149 17373 17378
spec 15827 4002 15833
subst 17362 17363 4149 17379 17380
refl 17313
law 17382
subst 17361 17311 4149 17381 17383
subst 17317 17318 17273 17359 17384
spec 17250 4149 17251
subst 17271 17313 17273 17385 17386
subst 17271 17273 17121 17310 17387
* 9608 3967
* 4152 3927
= 17390 15907
refl 17389
law 17392
subst 17391 3967 4149 4214 17393
* 1 3927
= 17109 17395
refl 17103
law 17397
subst 17396 183 9608 9640 17398
subst 17111 17389 17268 17394 17399
subst 17111 17268 17121 17388 17400
subst 17111 17121 17112 17267 17401
subst 17111 17112 11202 17118 17402
subst 17110 17103 11202 17403 17398
* 12727 1
= 17405 16984
= 1 17106
= 17106 1
* 599 386
* 17409 11202
* 606 648
* 17411 12727
* 1 12727
= 17412 17413
spec 7108 386 7109
refl 17410
law 17416
subst 17414 17409 11202 17415 17417
= 1 17412
* 17411 1
* 606 658
= 17420 17421
spec 7135 386 7136
spec 17422 11202 17423
subst 17419 17410 17104 17424 17417
subst 17408 17410 16926 17418 17425
refl 17104
law 17427
subst 17407 17104 16926 17426 17428
refl 16927
law 17430
subst 17406 16926 17104 17429 17431
subst 17108 11202 17103 17404 17432
* 3927 1
* 11761 17434
* 17109 2698
= 17435 17436
* 11807 59
* 655 2741
= 17438 17439
all 17440
* 10218 59
* 1018 70
= 17442 17443
all 17444
all 17445
spec 442 183 1929
spec 17446 599 17447
spec 17441 3967 17448
spec 17437 16967 17449
subst 17102 17105 16927 17433 17450
refl 16988
law 17452
subst 17101 16988 16927 17451 17453
refl 16982
law 17455
subst 17100 16927 16988 17454 17456
subst 16987 16990 16973 17098 17457
+ 16979 1
= 16980 17459
refl 16978
law 17461
subst 17460 16925 16928 1929 17462
subst 16981 16982 16973 17458 17463
+ 16960 1
* 12728 17465
+ 16979 17076
= 17466 17467
* 16949 8
+ 16950 17082
= 17469 17470
all 17471
spec 74 11203 1929
spec 17472 16968 17473
spec 17468 1 17474
subst 16976 16978 16973 17464 17475
mp 16974 16975 17476
intro 17477
mp 16966 16970 17478
intro 17479
mp 16958 1929 17480
intro 17481
gen 17482
mp 16931 16947 17483
intro 17484
dne 17485
mp 16924 1929 17486
intro 17487
gen 17488
mp 16868 16915 17489
intro 17490
dne 17491
mp 16865 1929 17492
intro 17493
gen 17494
mp 465 1929 17495
intro 17496
dne 17497
intro 17498
intro 17499
intro 17500
intro 17501
gen 17502
gen 17503
gen 17504
gen 17505
mp 488 16855 17506
intro 17507
* 1563 69
= 17509 1
* 127 83
* 127 69
* 142 17512
= 17513 1
* 127 15367
* 161 163
= 1 17516
spec 5067 70 5073
refl 438
law 17519
subst 17517 438 17515 17518 17520
= 17513 1469
= 17512 1
* 17 163
= 1 17524
= 17524 1
= 17524 70
refl 15367
law 17528
subst 17527 70 4183 4662 17529
subst 17526 16798 16665 16819 17530
subst 17525 15367 16665 17531 17529
* 17 64
= 17147 1
* 1 69
= 17156 59
refl 17535
law 17537
subst 17536 69 4540 4543 17538
* 4183 5
spec 5183 5 5184
* 70 5
= 17164 4183
refl 17542
law 17544
subst 17543 70 4183 4662 17545
= 1 17164
spec 5055 5 5194
subst 17547 17542 17533 17548 17545
subst 17534 17542 17540 17546 17549
subst 17534 17540 17535 17541 17550
subst 17534 17535 16665 17539 17551
= 17512 341
refl 83
law 17554
subst 17553 59 64 4455 17555
subst 17523 17533 16665 17552 17556
subst 17523 16665 15367 17532 17557
refl 17511
law 17559
subst 17522 83 15367 17558 17560
subst 17514 17515 438 17521 17561
spec 15743 59 15744
subst 17510 17511 438 17562 17563
gen 17564
gen 17565
gen 17566
gen 17567
mp 443 17508 17568
intro 17569
* 17 16321
s 17571
= 6330 17572
imp 17573 89
all 17574
imp 17575 89
s 59
* 6 17577
= 17578 429
spec 17574 17577 1929
s 64
* 208 17581
* 1 1
* 1 17583
s 17584
= 17582 17585
* 6 5
s 17587
* 11443 17588
= 17589 1
+ 17583 17584
+ 17583 17591
+ 17583 17592
+ 1 17593
+ 1 17594
+ 1 17595
+ 51 17596
+ 51 17597
* 208 208
* 208 17599
s 17600
* 6 6
* 6 17602
s 17603
= 1 17604
= 17604 1
+ 17597 51
+ 427 428
+ 427 17608
+ 427 17609
+ 5 17610
+ 5 17611
+ 5 17612
+ 51 17613
+ 17614 51
= 17615 1
+ 17596 51
+ 51 17617
+ 17613 51
+ 51 17619
= 17620 319
= 17619 1
+ 51 17595
+ 1 17623
spec 15863 17595 15865
+ 17595 51
+ 1 17626
+ 17612 51
+ 5 17628
= 17629 8
= 17628 1
+ 51 17594
+ 1 17632
spec 15863 17594 15865
+ 17594 51
+ 1 17635
+ 17611 51
+ 5 17637
= 17638 8
= 17637 1
+ 51 17593
+ 1 17641
spec 15863 17593 15865
+ 17593 51
+ 1 17644
+ 17610 51
+ 5 17646
= 17647 8
= 17646 1
+ 51 17592
+ 17583 17650
+ 427 319
+ 427 1
+ 51 17653
= 17652 17654
+ 16321 8
+ 16321 1
+ 5 17657
= 17656 17658
all 17659
spec 34 17583 1929
spec 17660 51 17661
spec 17655 17592 17662
+ 17592 51
+ 17583 17664
+ 17609 51
+ 427 17666
= 17667 17653
= 17666 1
+ 51 17591
+ 17583 17670
spec 17655 17591 17662
+ 17591 51
+ 17583 17673
+ 17608 51
+ 427 17675
= 17676 17653
= 17675 1
+ 51 17584
+ 17583 17679
spec 17655 17584 17662
+ 17584 51
+ 17583 17682
+ 428 51
+ 427 17684
= 17685 17653
+ 428 1
+ 1 428
= 17687 17688
spec 15 17584 1929
spec 17689 51 17690
refl 17683
law 17692
subst 17686 17682 17679 17691 17693
+ 17608 1
+ 427 17687
= 17695 17696
+ 16321 5
+ 17698 1
= 17699 17656
all 17700
spec 23 17583 1929
spec 17701 17584 17702
spec 17697 51 17703
subst 17678 17683 17680 17694 17704
subst 17678 17680 17670 17681 17705
refl 17674
law 17707
subst 17677 17673 17670 17706 17708
+ 17609 1
+ 427 17695
= 17710 17711
spec 17701 17591 17702
spec 17712 51 17713
subst 17669 17674 17671 17709 17714
subst 17669 17671 17650 17672 17715
refl 17665
law 17717
subst 17668 17664 17650 17716 17718
+ 17610 1
+ 427 17710
= 17720 17721
spec 17701 17592 17702
spec 17722 51 17723
subst 17649 17665 17651 17719 17724
subst 17649 17651 17641 17663 17725
refl 17645
law 17727
subst 17648 17644 17641 17726 17728
+ 17611 1
+ 5 17720
= 17730 17731
spec 22 17593 14424
spec 17732 51 17733
subst 17640 17645 17642 17729 17734
subst 17640 17642 17632 17643 17735
refl 17636
law 17737
subst 17639 17635 17632 17736 17738
+ 17612 1
+ 5 17730
= 17740 17741
spec 22 17594 14424
spec 17742 51 17743
subst 17631 17636 17633 17739 17744
subst 17631 17633 17623 17634 17745
refl 17627
law 17747
subst 17630 17626 17623 17746 17748
+ 17613 1
+ 5 17740
= 17750 17751
spec 22 17595 14424
spec 17752 51 17753
subst 17622 17627 17624 17749 17754
subst 17622 17624 17597 17625 17755
refl 17618
law 17757
subst 17621 17617 17597 17756 17758
+ 17614 1
+ 51 17750
= 17760 17761
spec 16368 17596 16369
spec 17762 51 17763
subst 17616 17618 17598 17759 17764
s 17597
= 1 17615
+ 17597 0
s 17768
+ 17614 0
s 17770
= 17771 208
add0 17597
law 17773
refl 17769
law 17775
subst 17772 17768 17597 17774 17776
addS 17597 0
law 17778
subst 17616 17769 17766 17777 17779
refl 17607
law 17781
subst 17767 17607 17766 17780 17782
= 17604 208
= 17603 1
+ 1 17583
+ 1 17786
+ 51 17787
* 319 17788
+ 5 427
+ 5 17790
+ 51 17791
* 2271 17792
= 17793 1
+ 1 17592
+ 17788 17795
+ 5 17609
+ 17792 17797
= 17798 1
+ 17787 17795
+ 51 17800
+ 17791 17797
+ 51 17802
= 17803 319
= 17802 1
+ 17786 17795
+ 1 17806
+ 17790 17797
+ 5 17808
= 17809 8
= 17808 1
+ 17583 17795
+ 1 17812
+ 427 17797
+ 5 17814
= 17815 8
+ 427 8
+ 5 17653
= 17817 17818
spec 17660 1 17661
spec 17819 17592 17820
refl 17813
law 17822
subst 17816 17812 17594 17821 17823
+ 17790 1
= 17825 17818
spec 22 17583 14424
spec 17826 17795 17827
subst 17811 17813 17595 17824 17828
refl 17807
law 17830
subst 17810 17806 17595 17829 17831
+ 17791 1
+ 5 17825
= 17833 17834
spec 22 17786 14424
spec 17835 17795 17836
subst 17805 17807 17596 17832 17837
refl 17801
law 17839
subst 17804 17800 17596 17838 17840
+ 17792 1
+ 51 17833
= 17842 17843
spec 16368 17787 16369
spec 17844 17795 17845
subst 17799 17801 17597 17841 17846
* 51 17788
* 1 17788
+ 17848 17849
* 51 17792
* 5 17792
+ 17851 17852
= 17853 1
+ 17788 17849
+ 17792 17852
= 17856 17842
= 17852 1
* 1 17787
+ 52 17859
* 5 17791
+ 14474 17861
= 17862 1
+ 1 17859
+ 5 17861
= 17865 8
= 17861 1
* 1 17786
+ 17583 17868
* 5 17790
+ 427 17870
= 17871 17653
* 5 8
+ 427 59
= 17873 17874
spec 73 1 14526
spec 17875 17583 17876
refl 17869
law 17878
subst 17872 17868 17591 17877 17879
spec 17875 17786 17876
subst 17867 17869 17592 17880 17881
refl 17864
law 17883
subst 17866 17859 17592 17882 17884
+ 1 17861
= 17862 17886
refl 17860
law 17888
subst 17887 52 1 14534 17889
subst 17863 17864 17795 17885 17890
spec 14541 17787 14542
subst 17858 17860 17795 17891 17892
refl 17855
law 17894
subst 17857 17849 17795 17893 17895
+ 1 17852
= 17853 17897
= 17851 1
* 51 17787
+ 16473 17900
* 51 17791
+ 16473 17902
= 17903 1
+ 51 17900
+ 51 17902
= 17906 319
= 17902 1
* 51 17786
+ 55 17909
* 51 17790
+ 248 17911
= 17912 1
+ 1 17909
+ 5 17911
= 17915 8
= 17911 1
* 51 17583
+ 55 17918
* 51 427
+ 248 17920
= 17921 1
+ 1 17918
+ 5 17920
= 17924 8
spec 56 17583 1929
refl 17923
law 17927
subst 17925 17918 17583 17926 17928
+ 1 17920
= 17921 17930
refl 17919
law 17932
subst 17931 55 1 8766 17933
subst 17922 17923 17786 17929 17934
spec 15831 1 15832
spec 15830 17583 17936
subst 17917 17919 17786 17935 17937
refl 17914
law 17939
subst 17916 17909 17786 17938 17940
+ 1 17911
= 17912 17942
refl 17910
law 17944
subst 17943 55 1 8766 17945
subst 17913 17914 17787 17941 17946
spec 15830 17786 17936
subst 17908 17910 17787 17947 17948
refl 17905
law 17950
subst 17907 17900 17787 17949 17951
+ 1 17902
= 17903 17953
refl 17901
law 17955
subst 17954 16473 51 16488 17956
subst 17904 17905 17788 17952 17957
spec 16495 17787 16496
subst 17899 17901 17788 17958 17959
refl 17850
law 17961
subst 17898 17848 17788 17960 17962
subst 17854 17855 17796 17896 17963
spec 4178 1 4179
spec 4177 17788 17965
subst 17794 17850 17796 17964 17966
subst 17794 17796 17597 17847 17967
* 319 17599
* 2271 17602
= 17970 4175
= 17602 1
* 319 319
* 2271 2271
= 17974 1
+ 319 17786
spec 16367 17786 16902
* 1 319
+ 16493 17978
* 51 2271
* 5 2271
+ 17980 17981
= 17982 1
+ 319 17978
+ 2271 17981
= 17985 16366
= 17981 1
+ 52 17583
+ 14474 427
+ 1 427
= 17989 17990
refl 17988
law 17992
subst 17991 52 1 14534 17993
spec 14541 1 14542
subst 17987 17988 17786 17994 17995
refl 17984
law 17997
subst 17986 17978 17786 17996 17998
+ 1 17981
= 17982 18000
= 17980 1
+ 16473 248
= 18003 1
+ 51 55
+ 51 248
= 18006 319
refl 18005
law 18008
subst 18007 55 1 8766 18009
+ 1 248
= 18003 18011
refl 16494
law 18013
subst 18012 16473 51 16488 18014
subst 18004 18005 319 18010 18015
spec 16495 1 16496
subst 18002 16494 319 18016 18017
refl 17979
law 18019
subst 18001 16493 319 18018 18020
subst 17983 17984 17976 17999 18021
spec 4177 319 17965
subst 17975 17979 17976 18022 18023
subst 17975 17976 17788 17977 18024
* 319 208
* 2271 6
= 18027 4175
refl 18026
law 18029
subst 18028 208 319 2322 18030
* 1 6
= 17602 18032
refl 17599
law 18034
subst 18033 208 319 2322 18035
subst 17972 18026 17973 18031 18036
subst 17972 17973 17788 18025 18037
refl 17969
law 18039
subst 17971 17599 17788 18038 18040
* 1 17602
= 17603 18042
refl 17600
law 18044
subst 18043 208 319 2322 18045
subst 17785 17969 17789 18041 18046
subst 17785 17789 17597 17968 18047
refl 17601
law 18049
subst 17784 17600 17597 18048 18050
subst 17606 17766 17607 17783 18051
subst 17606 17607 17598 17765 18052
subst 17605 17601 17598 18053 18050
+ 51 319
+ 51 17786
* 18055 18056
+ 51 2271
+ 51 17790
* 18058 18059
= 18060 1
+ 1 17795
+ 51 18062
+ 18056 18063
+ 5 17797
+ 51 18065
+ 18059 18066
= 18067 1
+ 17786 18063
+ 51 18069
+ 17790 18066
+ 51 18071
= 18072 319
= 18071 1
+ 17583 18063
+ 1 18075
+ 427 18066
+ 5 18077
= 18078 8
= 18077 1
+ 17583 18062
+ 51 18081
+ 427 18065
+ 51 18083
= 18084 319
= 18083 1
spec 17819 17795 17820
subst 18086 17813 17595 17824 18087
refl 18082
law 18089
subst 18085 18081 17595 18088 18090
spec 17655 18062 17662
subst 18080 18082 17623 18091 18092
refl 18076
law 18094
subst 18079 18075 17623 18093 18095
spec 17826 18063 17827
subst 18074 18076 17624 18096 18097
subst 18074 17624 17597 17625 18098
refl 18070
law 18100
subst 18073 18069 17597 18099 18101
+ 18059 1
+ 51 17825
= 18103 18104
spec 16368 17786 16369
spec 18105 18063 18106
subst 18068 18070 17598 18102 18107
* 51 18056
* 319 18056
+ 18109 18110
* 51 18059
* 2271 18059
+ 18112 18113
= 18114 1
+ 18056 18110
+ 18059 18113
= 18117 18103
= 18113 1
+ 1 17591
+ 18056 18120
+ 5 17608
+ 18059 18122
= 18123 1
+ 17786 18120
+ 51 18125
+ 17790 18122
+ 51 18127
= 18128 319
= 18127 1
+ 17583 18120
+ 1 18131
+ 427 18122
+ 5 18133
= 18134 8
spec 17819 17591 17820
refl 18132
law 18137
subst 18135 18131 17795 18136 18138
spec 17826 18120 17827
subst 18130 18132 18062 18139 18140
refl 18126
law 18142
subst 18129 18125 18062 18141 18143
spec 18105 18120 18106
subst 18124 18126 18063 18144 18145
* 1 18056
+ 18109 18147
* 5 18059
+ 18112 18149
= 18150 1
+ 18056 18147
+ 18059 18149
= 18153 18103
= 18149 1
+ 52 17868
+ 14474 17870
= 18157 1
+ 1 17868
+ 5 17870
= 18160 8
refl 18159
law 18162
subst 18161 17868 17591 17877 18163
+ 1 17870
= 18157 18165
refl 18156
law 18167
subst 18166 52 1 14534 18168
subst 18158 18159 18120 18164 18169
spec 14541 17786 14542
subst 18155 18156 18120 18170 18171
refl 18152
law 18173
subst 18154 18147 18120 18172 18174
+ 1 18149
= 18150 18176
= 18112 1
+ 16473 17909
+ 16473 17911
= 18180 1
+ 51 17909
+ 51 17911
= 18183 319
refl 18182
law 18185
subst 18184 17909 17786 17938 18186
= 18180 17942
refl 18179
law 18189
subst 18188 16473 51 16488 18190
subst 18181 18182 18056 18187 18191
spec 16495 17786 16496
subst 18178 18179 18056 18192 18193
refl 18148
law 18195
subst 18177 18109 18056 18194 18196
subst 18151 18152 18121 18175 18197
spec 4177 18056 17965
subst 18119 18148 18121 18198 18199
subst 18119 18121 18063 18146 18200
refl 18116
law 18202
subst 18118 18110 18063 18201 18203
+ 1 18113
= 18114 18205
refl 18111
law 18207
subst 18206 18109 18056 18194 18208
subst 18115 18116 18064 18204 18209
* 18058 1
+ 55 4175
= 18211 18212
spec 4178 319 4179
spec 18213 18056 18214
subst 18061 18111 18064 18210 18215
subst 18061 18064 17598 18108 18216
* 208 1
s 18218
* 18055 18219
* 18058 17588
= 18221 18211
= 17588 1
+ 17786 51
+ 17790 51
= 18225 1
+ 51 17583
+ 1 18227
spec 15863 17583 15865
+ 17583 51
+ 1 18230
+ 427 51
+ 5 18232
= 18233 8
= 17653 17990
spec 15 17583 1929
spec 18235 51 18236
refl 18231
law 18238
subst 18234 18230 18227 18237 18239
spec 17826 51 17827
subst 18226 18231 18228 18240 18241
subst 18226 18228 18056 18229 18242
s 17786
= 1 18225
+ 17786 0
s 18246
+ 17790 0
s 18248
= 18249 208
add0 17786
law 18251
refl 18247
law 18253
subst 18250 18246 17786 18252 18254
addS 17786 0
law 18256
subst 18226 18247 18244 18255 18257
refl 18224
law 18259
subst 18245 18224 18244 18258 18260
= 17588 208
= 17587 1
* 319 1
* 2271 5
= 18265 1
+ 55 17583
+ 248 427
= 18268 17990
refl 18267
law 18270
subst 18269 55 1 8766 18271
spec 4177 1 17965
subst 18266 18267 17786 18272 18273
= 17587 64
refl 18218
law 18276
subst 18275 208 319 2322 18277
subst 18263 18264 17786 18274 18278
refl 18219
law 18280
subst 18262 18218 17786 18279 18281
subst 18223 18244 18224 18261 18282
subst 18223 18224 18056 18243 18283
refl 18220
law 18285
subst 18222 18219 18056 18284 18286
* 1 17588
= 17589 18288
s 208
= 11443 1
+ 319 51
+ 2271 51
= 18293 1
+ 51 1924
+ 51 1923
= 18296 319
refl 18295
law 18298
subst 18297 1924 319 2305 18299
spec 16367 51 16902
subst 18294 18295 18055 18300 18301
s 319
= 1 18293
+ 319 0
s 18305
+ 2271 0
s 18307
= 18308 208
add0 319
law 18310
refl 18306
law 18312
subst 18309 18305 319 18311 18313
addS 319 0
law 18315
subst 18294 18306 18303 18314 18316
refl 18292
law 18318
subst 18304 18292 18303 18317 18319
= 11443 208
refl 18290
law 18322
subst 18321 208 319 2322 18323
subst 18291 18303 18292 18320 18324
subst 18291 18292 18055 18302 18325
* 18290 18219
refl 18327
law 18328
subst 18289 18290 18055 18326 18329
subst 17590 18220 18057 18287 18330
subst 17590 18057 17598 18217 18331
subst 17590 17598 17601 18054 18332
subst 17586 208 5 8448 18333
mp 17579 17580 18334
intro 18335
mp 17576 1929 18336
intro 18337
gen 18338
mp 211 8441 18339
intro 18340
dne 18341
intro 18342
gen 18343
mp 435 17570 18344
intro 18345
spec 213 1 1929
mp 207 18347 6591
intro 18348
gen 18349
mp 426 18346 18350
intro 18351
imp 413 89
all 18353
= 13114 17
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
imp 703 18359
imp 18360 89
imp 18361 89
all 18362
imp 18363 89
* 208 5
spec 403 18365 1929
spec 18364 17 18366
imp 711 89
all 18368
imp 18369 89
spec 18368 1 1929
imp 13121 711
* 468 1
+ 18373 5
= 18374 599
imp 18375 89
all 18376
imp 18377 89
imp 18378 89
imp 10937 18379
imp 18380 89
imp 18381 10946
all 18382
= 406 606
imp 18384 89
all 18385
imp 18386 89
imp 18387 89
imp 272 18388
imp 18389 89
= 606 274
imp 18391 89
all 18392
imp 18393 89
imp 18394 89
imp 272 18395
imp 18396 89
imp 18390 18397
all 18398
all 18399
spec 417 127 1929
spec 18400 17 18401
spec 18383 5 18402
spec 18372 1 18403
mp 413 18404 1929
mp 281 18371 18405
intro 18406
mp 18370 1929 18407
intro 18408
gen 18409
mp 18354 18367 18410
intro 18411
dne 18412
gen 18413
gen 18414
gen 18415
mp 424 18352 18416
intro 18417
mp 412 1929 13260
intro 18419
dne 18420
mp 272 1929 18421
mp 410 1929 1929
intro 18423
intro 18424
mp 412 1929 18425
intro 18426
dne 18427
spec 551 1 1929
= 1 13273
subst 18430 406 142 1929 13281
subst 6306 406 274 13282 18431
mp 275 18429 18432
intro 18433
mp 553 1929 18434
intro 18435
gen 18436
mp 409 18428 18437
intro 18438
dne 18439
mp 278 18422 18440
intro 18441
intro 18442
gen 18443
gen 18444
gen 18445
gen 18446
mp 418 18418 18447
intro 18448
= 392 183
imp 18450 89
all 18451
imp 18452 89
imp 18453 89
imp 390 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
imp 402 18459
all 18460
= 8453 0
imp 18462 89
all 18463
imp 18464 89
imp 18465 89
imp 8452 18466
imp 18467 89
imp 18468 89
all 18469
imp 18470 89
ind 402
+ 58 0
= 18473 0
imp 18474 89
all 18475
imp 18476 89
imp 18477 89
imp 323 18478
imp 18479 89
spec 18469 0 1929
mp 323 1929 16870
* 208 0
+ 18483 0
= 18484 0
spec 18475 0 1929
* 6 0
+ 18487 0
= 18488 1
mul0 208
law 18490
add0 18483
law 18492
subst 18489 18483 0 18491 18493
mp 18485 18486 18494
intro 18495
mp 18477 18482 18496
intro 18497
mp 18480 18481 18498
intro 18499
mp 18471 18472 18500
+ 658 5
= 18502 386
imp 18503 89
all 18504
imp 18505 89
imp 18506 89
imp 5397 18507
imp 18508 89
imp 18509 89
all 18510
imp 18511 89
mp 396 1929 1929
intro 18513
intro 18514
mp 398 1929 18515
intro 18516
dne 18517
+ 13311 5
= 18519 648
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
imp 8479 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
= 6 386
imp 18530 89
= 11146 648
imp 18532 89
all 18533
imp 18534 89
+ 658 183
= 18536 386
imp 18537 89
all 18538
imp 18539 89
imp 18540 89
imp 18535 18541
imp 18542 89
spec 18527 6 1929
imp 2270 89
= 11151 5
imp 18546 89
all 18547
imp 18548 89
imp 18545 18549
imp 3015 18550
spec 225 6 1929
spec 18551 386 18552
mp 12467 18553 1929
mp 18531 18554 1929
mp 18535 1929 18555
+ 391 6
= 18557 183
spec 18538 1 1929
+ 655 183
= 18560 1
s 392
s 13303
= 18563 208
refl 18562
law 18565
subst 18564 392 17 1929 18566
addS 391 5
law 18568
subst 18561 18562 183 18567 18569
mp 18558 18559 18570
intro 18571
mp 18540 18556 18572
intro 18573
mp 18543 18544 18574
intro 18575
mp 18529 1929 18576
intro 18577
+ 658 0
= 18579 386
imp 18580 89
all 18581
imp 18582 89
imp 18583 89
imp 6253 18584
imp 18585 89
spec 18527 0 1929
spec 323 127 1929
mp 6253 1929 18588
* 386 208
+ 18590 0
= 18591 183
spec 18581 208 1929
+ 13719 0
= 18594 1
+ 391 386
= 13565 1
+ 64 1
+ 64 183
= 18598 18599
= 1 648
= 1 183
refl 6
law 18603
subst 18602 6 386 1929 18604
refl 386
law 18606
subst 18601 386 6 18605 18607
+ 58 6
refl 18609
law 18610
subst 18600 6 386 18608 18611
subst 18597 18557 183 18570 18612
mulS 386 1
law 18614
add0 18590
law 18616
subst 18595 18590 18596 18615 18617
subst 18595 18596 183 18613 18618
mp 18592 18593 18619
intro 18620
mp 18583 18589 18621
intro 18622
mp 18586 18587 18623
intro 18624
mp 18529 1929 18625
intro 18626
mp 18531 18578 18627
intro 18628
dne 18629
mp 18529 1929 18630
intro 18631
gen 18632
mp 395 18518 18633
intro 18634
dne 18635
intro 18636
mp 398 1929 13457
intro 18638
dne 18639
mp 390 18637 18640
mp 18512 1929 18641
intro 18642
gen 18643
mp 401 1929 18644
intro 18645
dne 18646
intro 18647
gen 18648
mp 18461 18501 18649
gen 18650
mp 404 18449 18651
intro 18652
= 8 386
imp 18654 89
all 18655
imp 18656 89
imp 18657 371
imp 332 18658
all 18659
imp 18660 375
imp 18661 89
imp 18662 89
imp 332 18663
imp 18664 89
imp 18665 89
all 18666
imp 18667 89
imp 383 18668
all 18669
imp 1316 371
imp 332 18671
all 18672
imp 18673 215
imp 18674 89
imp 18675 89
imp 332 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
ind 383
= 59 183
imp 18683 89
all 18684
imp 18685 89
imp 1316 18686
imp 332 18687
all 18688
imp 117 89
imp 18689 18690
imp 18691 89
imp 18692 89
imp 323 18693
imp 18694 89
spec 18679 208 1929
= 319 0
imp 18697 89
all 18698
imp 18699 89
spec 196 0 1929
spec 3413 1 3414
spec 3412 0 18702
mp 332 18703 1929
mp 1316 18704 1929
mp 18700 18701 18705
intro 18706
dne 18707
intro 18708
intro 18709
gen 18710
mp 18689 1929 18711
mp 117 18712 13096
intro 18713
mp 18692 18482 18714
intro 18715
mp 18695 18696 18716
intro 18717
mp 18681 18682 18718
= 8 648
imp 18720 89
all 18721
imp 18722 89
imp 18723 371
imp 332 18724
all 18725
imp 722 89
imp 18726 18727
imp 18728 89
imp 18729 89
imp 332 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
* 5 183
= 319 18736
imp 18737 89
all 18738
imp 18739 89
* 17 386
= 59 18741
imp 18742 89
all 18743
imp 18744 89
imp 18657 18745
imp 332 18746
all 18747
= 128 18736
imp 18749 89
all 18750
imp 18751 89
imp 18752 89
imp 18748 18753
imp 18754 89
imp 18755 89
imp 18740 18756
imp 18757 89
spec 18733 18032 1929
spec 338 6 3898
mp 332 18760 1929
spec 323 5 1929
mp 6611 18761 18762
mp 18740 1929 18763
imp 18602 89
spec 4560 183 4562
imp 451 503
imp 332 18767
spec 18768 1 1929
mp 332 18769 1929
spec 354 17 5398
spec 224 183 13810
mp 18657 18772 1929
mp 18765 18773 1929
mp 390 18771 18774
mp 367 18770 18775
mp 371 18766 18776
mp 18745 1929 18777
intro 18778
= 64 18736
spec 18743 5 1929
= 4183 18741
subst 1275 1 183 1929 3762
* 1 386
= 391 18784
spec 66 183 1929
spec 18785 5 18786
subst 18782 183 1 18783 18787
mp 18780 18781 18788
intro 18789
mp 18745 1929 18790
intro 18791
mp 18765 18779 18792
intro 18793
dne 18794
intro 18795
intro 18796
gen 18797
mp 18748 1929 18798
= 8 18736
imp 18800 89
all 18801
imp 18802 89
spec 8681 1 8682
spec 13955 18032 18804
mp 136 18805 1929
spec 362 1 1929
spec 361 6 18807
mp 6611 18808 18762
mp 18803 18806 18809
mp 18752 18799 18810
intro 18811
mp 18755 18764 18812
intro 18813
mp 18758 18759 18814
intro 18815
intro 18816
mp 136 1929 1929
intro 18818
intro 18819
mp 376 1929 18820
intro 18821
dne 18822
mp 136 18817 18823
intro 18824
mp 374 1929 1929
intro 18826
intro 18827
mp 376 1929 18828
intro 18829
dne 18830
mp 374 18825 18831
intro 18832
mp 377 1929 1929
intro 18834
intro 18835
mp 379 1929 18836
intro 18837
dne 18838
mp 377 18833 18839
intro 18840
mp 379 1929 12433
intro 18842
dne 18843
mp 332 18841 18844
intro 18845
mp 380 18846 1929
mp 18735 1929 18847
intro 18848
gen 18849
mp 382 1929 18850
intro 18851
dne 18852
intro 18853
gen 18854
mp 18670 18719 18855
gen 18856
mp 385 18653 18857
intro 18858
+ 4575 1
= 18860 69
imp 18861 89
all 18862
imp 18863 89
= 25 4575
imp 18865 89
all 18866
imp 18867 89
= 128 15262
imp 18869 89
all 18870
imp 18871 89
+ 15262 1
= 18873 5
imp 18874 89
all 18875
imp 18876 89
imp 18877 136
imp 18872 18878
spec 13956 14474 13957
spec 18879 59 18880
= 5 14474
spec 3133 14474 3134
= 1 4575
refl 14474
law 18885
subst 18884 14474 5 9381 18886
mp 18882 18883 18887
mp 18868 18881 18888
= 18873 163
imp 18890 89
all 18891
imp 18892 89
imp 332 18893
imp 5283 18894
= 162 1467
imp 18896 89
all 18897
imp 18898 89
imp 123 18899
imp 14004 18900
all 18901
= 3328 163
imp 18903 89
all 18904
imp 18905 89
imp 123 18906
imp 6297 18907
all 18908
all 18909
spec 172 5 1929
spec 18910 5 18911
spec 18902 51 18912
spec 18895 1 18913
mp 3369 18914 3425
mp 332 18915 1929
mp 18864 18889 18916
intro 18917
gen 18918
gen 18919
mp 363 18859 18920
intro 18921
+ 2045 1
= 18923 1923
imp 18924 89
all 18925
imp 18926 89
= 7974 18
imp 18928 89
all 18929
imp 18930 89
imp 18931 13953
all 18932
spec 181 5 1929
spec 18933 1 18934
spec 179 51 18935
= 184 1923
imp 18937 89
all 18938
imp 18939 89
= 18923 183
imp 18941 89
all 18942
imp 18943 89
+ 4186 1
= 18945 386
imp 18946 89
all 18947
imp 18948 89
= 18945 5
imp 18950 89
all 18951
imp 18952 89
imp 3015 18953
imp 18949 18954
+ 4191 1
= 18956 17
imp 18957 89
all 18958
imp 18959 89
= 18956 5
imp 18961 89
all 18962
imp 18963 89
imp 123 18964
imp 18960 18965
all 18966
spec 140 1923 1929
spec 18967 6 18968
spec 18955 1924 18969
= 1923 6
imp 2120 18953
spec 125 1923 1929
spec 18972 6 18973
subst 18602 6 2271 2293 18604
subst 2120 2271 6 18975 2275
mp 18971 18974 18976
mp 18944 18970 18977
= 7 1923
imp 18979 89
all 18980
imp 18981 89
imp 201 3015
imp 6314 18983
spec 3162 208 3163
spec 18984 1924 18985
mp 188 18986 1929
= 208 1924
imp 2302 201
spec 125 208 1929
spec 18989 1924 18990
mp 18988 18991 2323
mp 18982 18987 18992
mp 18940 18978 18993
mp 18927 18936 18994
intro 18995
gen 18996
gen 18997
mp 356 18922 18998
intro 18999
= 1469 436
imp 19001 89
all 19002
imp 19003 89
* 127 64
= 19005 69
spec 19002 64 1929
* 142 4540
= 19008 1
* 341 5
* 1467 17
= 19011 4183
refl 19010
law 19013
subst 19012 341 17 1929 19014
= 1 19011
spec 5166 5 5167
subst 19016 19010 19005 19017 19014
subst 19009 19010 69 19015 19018
mp 19006 19007 19019
intro 19020
mp 19004 1929 19021
intro 19022
gen 19023
mp 344 1929 19024
intro 19025
dne 19026
intro 19027
gen 19028
gen 19029
gen 19030
mp 353 19000 19031
intro 19032
+ 16473 1
= 19034 69
imp 19035 89
all 19036
imp 19037 89
= 319 16473
imp 19039 89
all 19040
imp 19041 89
= 19034 5
imp 19043 89
all 19044
imp 19045 89
imp 19046 332
imp 19042 19047
spec 3413 16473 3414
spec 19048 59 19049
= 51 16473
imp 8565 332
spec 125 51 1929
spec 19052 16473 19053
= 1 16473
refl 16473
law 19056
subst 19055 16473 51 16488 19057
mp 19051 19054 19058
mp 19042 19050 19059
= 19034 163
imp 19061 89
all 19062
imp 19063 89
imp 332 19064
imp 580 19065
= 14015 1467
imp 19067 89
all 19068
imp 19069 89
imp 123 19070
imp 447 19071
all 19072
spec 14030 5 14031
spec 19073 51 19074
spec 19066 1 19075
mp 328 19076 1929
mp 332 19077 1929
mp 19038 19060 19078
intro 19079
intro 19080
gen 19081
gen 19082
mp 340 19033 19083
intro 19084
gen 6617
mp 324 19085 19086
intro 19087
= 51 255
imp 19089 89
all 19090
imp 19091 89
imp 19092 89
imp 253 19093
imp 19094 89
= 51 274
imp 19096 89
all 19097
imp 19098 89
imp 19099 89
imp 272 19100
imp 19101 89
s 3281
+ 19103 1
= 19104 288
imp 19105 89
all 19106
imp 19107 89
+ 293 3281
= 51 19109
imp 19110 89
all 19111
imp 19112 89
imp 19113 89
imp 19108 19114
imp 19115 89
imp 19102 19116
imp 266 19117
all 19118
all 19119
imp 19095 89
imp 19120 19121
imp 19122 89
imp 19123 89
imp 19095 19124
imp 19125 89
imp 19126 89
all 19127
imp 19128 89
spec 315 51 1929
s 16473
= 247 19131
imp 19132 89
all 19133
imp 19134 89
* 1 19131
+ 19136 51
= 51 19137
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
imp 19135 19142
imp 19143 89
* 183 51
s 19145
= 7 19146
imp 19147 89
all 19148
imp 19149 89
* 1 19146
+ 19151 5
= 51 19152
imp 19153 89
all 19154
imp 19155 89
imp 19156 89
imp 19150 19157
imp 19158 89
+ 4021 1
* 286 51
s 19161
= 19160 19162
imp 19163 89
all 19164
imp 19165 89
* 1 19162
+ 19167 4002
= 51 19168
imp 19169 89
all 19170
imp 19171 89
imp 19172 89
imp 19166 19173
imp 19174 89
imp 19159 19175
imp 266 19176
all 19177
all 19178
imp 19144 89
imp 19179 19180
imp 19181 89
imp 19182 89
imp 19144 19183
imp 19184 89
spec 19127 51 1929
+ 246 0
= 19187 19131
spec 19133 0 1929
= 19187 1
+ 51 51
= 1 19131
= 19131 1
= 1 19191
= 19191 1
+ 51 0
s 19196
= 19197 208
add0 51
law 19199
refl 19197
law 19201
subst 19198 19196 51 19200 19202
addS 51 0
law 19204
subst 19195 19197 246 19203 19205
refl 19191
law 19207
subst 19194 19191 246 19206 19208
= 19131 208
refl 19131
law 19211
subst 19210 16473 51 16488 19212
subst 19193 246 19191 19209 19213
subst 19192 19131 19191 19214 19212
+ 19191 0
add0 19191
law 19217
= 19187 2310
refl 19187
law 19220
subst 19219 246 19191 19209 19221
subst 19190 19216 19191 19218 19222
subst 19190 19191 19131 19215 19223
mp 19188 19189 19224
intro 19225
mp 19135 1929 19226
* 0 19131
+ 19228 51
= 51 19229
spec 19139 0 1929
= 1 19229
= 19229 1
+ 0 51
spec 3 51 1929
= 19229 1924
= 19228 1
* 0 19191
spec 49 19191 1929
= 19228 48
refl 19228
law 19241
subst 19240 19131 19191 19214 19242
subst 19237 19238 0 19239 19243
refl 19229
law 19245
subst 19236 19228 0 19244 19246
subst 19233 19234 51 19235 19247
subst 19232 19229 51 19248 19246
mp 19230 19231 19249
intro 19250
mp 19141 19227 19251
intro 19252
mp 19144 1929 19253
mp 19179 1929 12518
mp 19144 19255 19253
intro 19256
mp 19182 19254 19257
intro 19258
mp 19185 19186 19259
intro 19260
mp 19129 19130 19261
intro 19262
gen 19263
mp 318 19088 19264
intro 19265
imp 132 89
= 236 235
= 235 5019
imp 19269 5450
imp 2977 19270
= 5019 236
imp 19272 1578
imp 13953 19273
all 19274
spec 241 5 1929
spec 19275 17 19276
spec 19271 1 19277
imp 18727 451
spec 221 17 1929
spec 19279 5 19280
mp 19267 19281 1929
mp 462 19278 19282
* 127 6
= 1 19284
refl 235
law 19286
subst 19285 235 236 1929 19287
mp 19268 19283 19288
subst 1264 5 17 19289 3241
mp 37 1929 19290
intro 19291
= 5019 235
imp 19293 1855
imp 147 19294
* 142 208
= 19296 236
imp 19297 6059
imp 7993 19298
all 19299
spec 241 17 1929
spec 19300 5 19301
spec 19295 1 19302
mp 132 19303 1929
mp 237 19304 1929
mp 37 1929 19305
intro 19306
mp 19267 19292 19307
intro 19308
dne 19309
intro 19310
gen 19311
gen 19312
gen 19313
mp 245 19266 19314
intro 19315
= 18032 0
= 142 143
= 1 4196
refl 4194
law 19320
subst 19319 4194 127 4200 19321
subst 19318 0 1 3763 19322
subst 2987 128 17 1929 19323
intro 19324
= 18598 0
= 15099 0
imp 19327 206
spec 233 64 1929
spec 19328 1 19329
+ 4540 5
= 19331 1
= 1 18736
mulS 1 5
law 19334
refl 18032
law 19336
subst 19333 18032 18598 19335 19337
subst 19332 18032 0 1929 19338
mp 19326 19330 19339
mp 206 19325 19340
intro 19341
+ 19284 18032
+ 19284 0
= 19343 19344
+ 1 18736
= 19346 2310
= 18736 0
imp 19347 19348
+ 1 18741
= 19350 13
= 18741 5
imp 19351 19352
all 19353
spec 46 18032 1929
spec 19354 0 19355
spec 19349 19284 19356
* 142 183
+ 19358 18736
= 19359 1
* 128 6
* 7853 183
= 19362 1
* 17 6
* 127 183
= 19365 1
+ 19358 0
= 1 19367
add0 19284
law 19369
refl 19344
law 19371
subst 19368 19344 19284 19370 19372
= 1 19358
refl 19284
law 19375
subst 19374 19284 19364 1929 19376
subst 19366 19284 19344 19373 19377
* 1 183
= 19362 19379
refl 19361
law 19381
subst 19380 128 17 1929 19382
subst 19363 19364 19344 19378 19383
+ 4002 127
+ 64 19385
+ 1 19386
= 1 19362
* 7507 2271
+ 5 142
* 19390 9608
= 19391 1
+ 1 64
+ 19393 19385
+ 17124 1
+ 5 15099
= 19395 19396
spec 22 64 14424
spec 19397 19385 19398
* 1 2271
* 127 2271
+ 19400 19401
* 5 9608
* 142 9608
+ 19403 19404
= 19405 1
+ 19393 19401
+ 17124 19404
= 19408 19395
= 19404 1
+ 127 4002
spec 4188 4002 4189
+ 15262 163
+ 4607 161
= 19414 1
+ 127 163
+ 142 161
= 19417 143
refl 19416
law 19419
subst 19418 163 4002 4015 19420
= 19414 4166
spec 53 127 1929
refl 19413
law 19424
subst 19422 15262 127 19423 19425
subst 19415 19416 19411 19421 19426
* 142 319
+ 4607 1469
= 19428 19429
spec 17191 51 17192
spec 19430 5 19431
subst 19410 19413 19411 19427 19432
subst 19410 19411 19385 19412 19433
refl 19407
law 19435
subst 19409 19401 19385 19434 19436
+ 1 19404
= 19405 19438
= 19403 1
+ 52 64
+ 14474 4540
+ 1 4540
= 19442 19443
refl 19441
law 19445
subst 19444 52 1 14534 19446
spec 14541 5 14542
subst 19440 19441 19393 19447 19448
refl 19402
law 19450
subst 19439 19400 19393 19449 19451
subst 19406 19407 19394 19437 19452
* 19390 1
+ 59 1469
= 19454 19455
spec 79 127 14552
spec 19456 2271 19457
subst 19392 19402 19394 19453 19458
subst 19392 19394 19387 19399 19459
* 7507 6
* 19390 183
= 19462 19454
refl 19461
law 19464
subst 19463 6 2271 2293 19465
spec 4188 1 4189
subst 19380 128 7507 19467 19382
subst 19363 19461 19389 19466 19468
subst 19363 19389 19387 19460 19469
subst 19388 19361 19387 19470 19382
+ 19385 19393
+ 1704 142
+ 19473 17124
= 19474 1
+ 64 127
+ 1 19476
+ 4002 19477
+ 4540 142
+ 5 19479
+ 1704 19480
= 19481 1
+ 4002 19476
+ 1 19483
+ 1704 19479
+ 5 19485
= 19486 8
+ 1704 15099
+ 4540 4007
= 19488 19489
spec 17297 64 17298
spec 19490 127 19491
refl 19484
law 19493
subst 19487 19483 19386 19492 19494
spec 17297 1 17298
spec 16355 19476 19496
subst 19482 19484 19387 19495 19497
+ 127 19393
+ 4002 19499
+ 142 17124
+ 1704 19501
= 19502 4007
= 19501 1
+ 127 64
+ 1 19505
+ 142 4540
+ 5 19507
= 19508 8
spec 4188 64 4189
refl 19506
law 19511
subst 19509 19505 19476 19510 19512
spec 9656 64 14872
subst 19504 19506 19477 19513 19514
refl 19500
law 19516
subst 19503 19499 19477 19515 19517
+ 19473 1
+ 1704 143
= 19519 19520
+ 884 5
+ 19522 1
= 19523 17293
all 19524
spec 23 4002 1929
spec 19525 127 19526
spec 19521 19393 19527
subst 19475 19500 19478 19518 19528
subst 19475 19478 19387 19498 19529
+ 19385 18032
+ 19473 18736
= 19532 19519
= 18736 1
= 18736 59
subst 19535 6 2271 2293 19337
subst 19534 19400 19393 19449 19536
refl 19531
law 19538
subst 19533 18032 19393 19537 19539
= 19359 19346
= 19358 1
= 19358 1469
subst 19543 6 2271 2293 19376
subst 19542 19401 19385 19434 19544
refl 19343
law 19546
subst 19541 19284 19385 19545 19547
subst 19360 19531 19472 19540 19548
subst 19360 19472 19387 19530 19549
subst 19360 19387 19361 19471 19550
subst 19360 19361 19344 19384 19551
mp 19345 19357 19552
mp 19317 19342 19553
mp 1855 1929 19554
intro 19555
gen 19556
mp 131 1929 19557
intro 19558
dne 19559
intro 19560
intro 19561
gen 19562
gen 19563
gen 19564
mp 242 19316 19565
intro 19566
+ 5 208
= 19568 0
imp 19569 2299
imp 232 19570
all 19571
= 2310 0
imp 19573 6571
ind 232
mp 19574 19575 6587
= 9 0
nz 8
law 19578
s 18
= 19580 1
+ 17 6
= 1 19582
addS 5 1
law 19584
refl 19568
law 19586
subst 19583 19568 9 19585 19587
subst 19581 19568 0 1929 19588
mp 19577 19579 19589
intro 19590
dne 19591
intro 19592
intro 19593
gen 19594
mp 19572 19576 19595
gen 19596
mp 234 19567 19597
intro 19598
spec 11424 1 11425
mp 123 19600 1929
mp 202 19601 1929
mp 201 3165 19602
mp 219 19603 1929
mp 3154 3155 19604
intro 19605
dne 19606
intro 19607
intro 19608
gen 19609
gen 19610
mp 230 19599 19611
intro 19612
mp 207 18347 1929
spec 1808 1 1929
+ 648 5
= 19616 1
= 1 148
refl 150
law 19619
subst 19618 150 17 1929 19620
subst 1344 17 150 19621 6625
= 19616 143
+ 51 7507
+ 127 208
+ 142 6
= 1 19626
= 19626 1
+ 142 2271
= 19629 1
+ 51 7853
= 19631 319
refl 9652
law 19633
subst 19632 128 7507 19467 19634
+ 142 319
+ 51 143
= 19636 19637
spec 14864 51 14865
spec 19638 1 19639
subst 19630 9652 19624 19635 19640
= 19626 143
refl 19625
law 19643
subst 19642 208 319 2322 19644
subst 19628 9651 19624 19641 19645
subst 19627 19625 19624 19646 19644
+ 4152 1
+ 4154 5
= 19649 1
+ 4154 1
= 19651 19637
spec 16368 127 16369
spec 19652 1 19653
subst 19650 9652 19624 19635 19654
= 19616 13
refl 752
law 19657
subst 19656 386 4152 4210 19658
subst 19617 19648 19624 19655 19659
subst 19617 19624 19625 19647 19660
subst 19623 208 5 8448 19661
subst 19617 150 17 19622 19662
mp 3008 19615 19663
intro 19664
mp 1810 1929 19665
intro 19666
gen 19667
mp 211 19614 19668
intro 19669
dne 19670
mp 3011 1929 19671
intro 19672
= 127 128
subst 19674 0 1 3763 9416
subst 6037 25 5 1929 19675
mp 37 1929 19676
intro 19677
dne 19678
mp 3011 1929 19679
intro 19680
mp 207 19673 19681
intro 19682
dne 19683
mp 3011 1929 19684
intro 19685
gen 19686
mp 122 1929 19687
intro 19688
dne 19689
intro 19690
intro 19691
gen 19692
gen 19693
mp 226 19613 19694
intro 19695
= 8 183
imp 19697 89
all 19698
imp 19699 89
imp 1803 19700
all 19701
imp 221 19702
all 19703
imp 112 89
imp 19705 1316
all 19706
ind 221
mp 112 1929 6524
intro 19709
dne 19710
intro 19711
gen 19712
mp 19707 19708 19713
spec 190 1 1929
spec 189 17 19715
spec 19279 1 1929
imp 722 6277
spec 190 17 1929
spec 19718 1 19719
mp 136 19720 1929
subst 3000 208 5 8448 19721
mp 3011 1929 19722
intro 19723
mp 375 19717 19724
mp 367 19716 19725
subst 18723 208 5 8448 19726
mp 5313 1929 19727
intro 19728
gen 19729
mp 211 19614 19730
intro 19731
dne 19732
mp 19700 1929 19733
intro 19734
spec 112 6 1929
subst 18657 0 1 3763 19736
mp 19700 1929 19737
intro 19738
mp 207 19735 19739
intro 19740
dne 19741
intro 19742
gen 19743
intro 19744
gen 19745
mp 19704 19714 19746
mp 222 19696 19747
intro 19748
imp 2299 89
= 6 208
imp 19751 89
all 19752
imp 19753 89
imp 19750 19754
imp 213 19755
all 19756
imp 6571 89
= 0 208
imp 19759 89
all 19760
imp 19761 89
imp 19758 19762
ind 213
mp 6571 1929 2939
intro 19765
dne 19766
intro 19767
mp 19763 19764 19768
= 208 208
spec 19752 1 1929
refl 208
law 19772
mp 19770 19771 19773
intro 19774
intro 19775
intro 19776
gen 19777
mp 19757 19769 19778
mp 214 19749 19779
intro 19780
mp 201 3165 1929
mp 219 19782 3243
mp 3154 3155 19783
intro 19784
intro 19785
gen 19786
gen 19787
mp 205 19781 19788
intro 19789
= 19568 2279
+ 1 6
= 19792 2310
imp 19793 2267
+ 1 183
= 19795 13
= 183 5
imp 19796 19797
all 19798
spec 46 208 1929
spec 19799 0 19800
spec 19794 5 19801
= 19582 1
= 1 2281
refl 2279
law 19805
subst 19804 2279 5 2285 19806
subst 16881 5 2279 19807 1929
+ 17 2271
= 19809 1
+ 17 319
= 19811 16890
spec 14708 51 14709
spec 19812 1 19813
subst 19810 15862 16878 16888 19814
= 19582 25
subst 19816 208 319 2322 19587
subst 19803 15861 16878 19815 19817
subst 19803 16878 7 16900 19818
subst 19803 7 2279 19808 19819
mp 19791 19802 19820
mp 2299 2301 19821
mp 89 1929 19822
intro 19823
gen 19824
mp 194 1929 19825
intro 19826
dne 19827
intro 19828
gen 19829
mp 197 19790 19830
intro 19831
spec 6312 1 1929
+ 386 5
= 19834 208
= 1 150
refl 25
law 19837
subst 19836 25 5 1929 19838
subst 1264 5 25 19839 3241
= 19834 1
+ 51 42
s 25
s 150
= 1 19844
= 19844 1
+ 42 51
+ 7472 51
= 19848 1
+ 1 9608
spec 15863 17 15865
+ 1 2045
+ 5 4186
= 19853 8
refl 19852
law 19855
subst 19854 2045 9608 9627 19856
+ 7472 1
= 19858 14706
spec 22 17 14424
spec 19859 51 19860
subst 19849 19852 19850 19857 19861
subst 19849 19850 19842 19851 19862
s 42
= 1 19848
+ 42 0
s 19866
+ 7472 0
s 19868
= 19869 208
add0 42
law 19871
refl 19867
law 19873
subst 19870 19866 42 19872 19874
addS 42 0
law 19876
subst 19849 19867 19864 19875 19877
refl 19847
law 19879
subst 19865 19847 19864 19878 19880
= 19844 208
refl 19843
law 19883
subst 19882 25 42 7510 19884
subst 19846 19864 19847 19881 19885
subst 19846 19847 19842 19863 19886
subst 19845 19843 19842 19887 19884
+ 4152 5
= 19889 1
+ 51 150
= 19891 319
refl 16890
law 19893
subst 19892 25 42 7510 19894
= 19648 9652
spec 16368 17 16369
spec 19896 1 19897
subst 19890 16890 19842 19895 19898
= 19834 13
refl 184
law 19901
subst 19900 183 9608 9640 19902
subst 19841 16889 19842 19899 19903
subst 19841 19842 19843 19888 19904
subst 19835 25 5 19840 19905
mp 185 19833 19906
intro 19907
mp 6314 1929 19908
intro 19909
gen 19910
mp 122 1929 19911
intro 19912
dne 19913
intro 19914
gen 19915
gen 19916
mp 191 19832 19917
intro 19918
spec 145 1 1929
+ 128 5
= 19921 18
= 7974 128
= 7853 127
imp 19923 19924
= 11969 8
= 11968 5
imp 19926 19927
all 19928
spec 40 128 1929
spec 19929 17 19930
spec 19925 5 19931
+ 7853 17
= 19933 1
+ 1 7472
+ 148 5
= 1 19936
= 19936 1
+ 7772 5
= 19939 1
+ 5 7507
spec 32 127 14724
+ 17 7853
= 19943 25
refl 14706
law 19945
subst 19944 128 7507 19467 19946
+ 7772 1
+ 17 143
= 19948 19949
spec 14382 127 14383
spec 19950 1 19951
subst 19940 14706 19941 19947 19952
subst 19940 19941 19935 19942 19953
= 19936 13
refl 174
law 19956
subst 19955 150 7472 7797 19957
subst 19938 19858 19935 19954 19958
subst 19937 174 19935 19959 19957
+ 7507 5
+ 19390 17
= 19962 1
+ 1 150
+ 5 148
= 19965 8
refl 19964
law 19967
subst 19966 150 7472 7797 19968
+ 19390 1
= 19970 9655
spec 22 127 14424
spec 19971 5 19972
subst 19963 19964 19935 19969 19973
= 19933 42
refl 19921
law 19976
subst 19975 128 7507 19467 19977
subst 19934 19961 19935 19974 19978
subst 19934 19935 174 19960 19979
subst 19934 174 18 1929 19980
mp 19922 19932 19981
mp 129 19920 19982
intro 19983
mp 147 1929 19984
intro 19985
gen 19986
mp 177 1929 19987
intro 19988
dne 19989
intro 19990
gen 19991
gen 19992
gen 19993
mp 182 19919 19994
intro 19995
= 4093 161
imp 19997 89
all 19998
imp 19999 89
= 4105 1125
imp 20001 89
all 20002
imp 20003 89
+ 4002 1469
+ 1125 20005
= 20006 161
spec 20002 20005 1929
+ 1704 64
+ 3953 20009
= 20010 1045
= 1 14272
refl 562
law 20013
subst 20012 562 142 1929 20014
subst 2038 142 562 20015 6434
* 14272 5
+ 1704 20017
+ 3953 20018
* 14272 1
= 20019 20020
= 1 7853
refl 128
law 20023
subst 20022 128 17 1929 20024
subst 1344 17 128 20025 6625
= 20019 1
+ 4002 884
+ 3433 20028
+ 64 20029
* 562 128
* 14272 7853
= 1 20032
= 20032 1
+ 5 282
* 20035 7507
+ 17 599
* 20037 19390
= 20038 1
+ 64 4002
+ 3433 884
+ 20040 20041
+ 4540 1704
+ 924 4735
+ 20043 20044
= 20045 1
+ 4002 20041
+ 64 20047
+ 1704 20044
+ 4540 20049
= 20050 15099
+ 1704 14352
+ 924 4007
= 20052 20053
spec 17297 3433 17298
spec 20054 884 20055
refl 20048
law 20057
subst 20051 20047 20029 20056 20058
+ 20043 1
= 20060 19489
spec 15209 4002 15210
spec 20061 20041 20062
subst 20046 20048 20030 20059 20063
* 5 7507
* 282 7507
+ 20065 20066
* 17 19390
* 599 19390
+ 20068 20069
= 20070 1
+ 20040 20066
+ 20043 20069
= 20073 20060
= 20069 1
+ 1436 1125
+ 3370 3953
= 20077 1
+ 3433 1125
+ 924 3953
= 20080 14352
spec 14933 127 14934
refl 20079
law 20083
subst 20081 1125 884 20082 20084
+ 1 3953
= 20077 20086
refl 20076
law 20088
subst 20087 1436 3433 14935 20089
subst 20078 20079 20041 20085 20090
* 599 8
+ 3370 2685
= 20092 20093
spec 8255 1 8256
spec 20094 127 20095
subst 20075 20076 20041 20091 20096
refl 20072
law 20098
subst 20074 20066 20041 20097 20099
+ 1 20069
= 20070 20101
= 20068 1
+ 59 4002
+ 69 1704
= 20105 4008
refl 20104
law 20107
subst 20106 59 64 4455 20108
spec 14490 1 14491
spec 72 127 20110
subst 20103 20104 20040 20109 20111
refl 20067
law 20113
subst 20102 20065 20040 20112 20114
subst 20071 20072 20042 20100 20115
* 20037 1
+ 70 2685
= 20117 20118
* 150 1
+ 341 59
= 20120 20121
all 20122
spec 80 5 1929
spec 20123 282 20124
spec 20119 7507 20125
subst 20039 20067 20042 20116 20126
subst 20039 20042 20030 20064 20127
* 20035 128
* 20037 7853
= 20130 20117
refl 20129
law 20132
subst 20131 128 7507 19467 20133
* 1 7853
= 20032 20135
spec 7579 5 7580
refl 20031
law 20138
subst 20136 562 20035 20137 20139
subst 20034 20129 20036 20134 20140
subst 20034 20036 20030 20128 20141
subst 20033 20031 20030 20142 20139
+ 3433 4002
+ 64 20144
+ 884 20145
+ 924 1704
+ 4540 20147
+ 4735 20148
= 20149 1
+ 884 20144
+ 64 20151
+ 4735 20147
+ 4540 20153
= 20154 15099
= 20153 1
+ 884 4002
+ 3433 20157
+ 4735 1704
+ 924 20159
= 20160 14352
+ 4735 1
+ 1 4735
= 20162 20163
spec 15 884 1929
spec 20164 4002 20165
refl 20158
law 20167
subst 20161 20157 20028 20166 20168
+ 4735 14352
+ 924 20162
= 20170 20171
+ 4832 8
+ 4832 1
+ 5 20174
= 20173 20175
all 20176
spec 34 884 1929
spec 20177 3433 20178
spec 20172 4002 20179
subst 20156 20158 20029 20169 20180
refl 20152
law 20182
subst 20155 20151 20029 20181 20183
+ 4735 15099
+ 4540 20162
= 20185 20186
spec 20177 64 20178
spec 20187 20144 20188
subst 20150 20152 20030 20184 20189
* 562 1
+ 4002 20191
+ 884 20192
+ 4735 20018
= 20194 20162
= 20018 1
+ 64 3433
+ 4002 20197
+ 4540 924
+ 1704 20199
= 20200 1
+ 4002 3433
+ 64 20202
+ 1704 924
+ 4540 20204
= 20205 15099
spec 4009 3433 4010
refl 20203
law 20208
subst 20206 20202 20144 20207 20209
spec 19490 3433 19491
subst 20201 20203 20145 20210 20211
= 20018 4007
= 20017 1
* 20035 1
* 20037 5
= 20216 1
+ 59 1436
+ 69 3370
= 20219 1
+ 64 1436
+ 4540 3370
= 20222 15099
refl 20221
law 20224
subst 20223 1436 3433 14935 20225
= 20219 8224
refl 20218
law 20228
subst 20227 59 64 4455 20229
subst 20220 20221 20197 20226 20230
spec 20119 1 20125
subst 20217 20218 20197 20231 20232
= 20017 64
refl 20191
law 20235
subst 20234 562 20035 20137 20236
subst 20214 20215 20197 20233 20237
refl 20192
law 20239
subst 20213 20191 20197 20238 20240
subst 20196 20198 20145 20212 20241
refl 20193
law 20243
subst 20195 20192 20145 20242 20244
+ 1 20018
= 20019 20246
+ 1125 20192
refl 20248
law 20249
subst 20247 1125 884 20082 20250
subst 20027 20193 20146 20245 20251
subst 20027 20146 20030 20190 20252
subst 20027 20030 20031 20143 20253
subst 20021 128 17 20026 20254
subst 20011 562 142 20016 20255
mp 20007 20008 20256
intro 20257
mp 20004 1929 20258
intro 20259
gen 20260
mp 131 1929 20261
intro 20262
dne 20263
mp 20000 1929 20264
intro 20265
gen 20266
mp 146 1929 20267
intro 20268
dne 20269
intro 20270
intro 20271
gen 20272
gen 20273
gen 20274
gen 20275
mp 173 19996 20276
intro 20277
+ 9601 1
= 20279 148
imp 20280 89
all 20281
imp 20282 89
+ 1128 1
= 20284 9601
imp 20285 89
all 20286
imp 20287 89
+ 9601 8
= 20289 148
spec 20286 8 1929
+ 1128 18
= 20292 7507
+ 14272 1
= 20292 20294
= 20292 1
+ 5 9647
+ 1 20297
+ 562 128
+ 14272 7853
= 1 20300
= 20300 1
+ 20035 7507
+ 20037 19390
= 20304 1
+ 1 9647
+ 5 20306
spec 32 9647 14724
+ 282 7507
+ 5 20309
+ 599 19390
+ 17 20311
= 20312 25
= 20311 1
+ 1 9601
+ 5 1128
= 20316 8
spec 7579 127 7580
refl 20315
law 20319
subst 20317 9601 9647 20318 20320
+ 606 8
+ 5 3728
= 20322 20323
all 20324
spec 34 282 1929
spec 20325 1 20326
spec 7463 127 20327
subst 20314 20315 20306 20321 20328
refl 20310
law 20330
subst 20313 20309 20306 20329 20331
+ 20037 1
+ 17 3719
= 20333 20334
spec 14382 282 14383
spec 20335 7507 20336
subst 20305 20310 20307 20332 20337
subst 20305 20307 20298 20308 20338
+ 20035 128
+ 20037 7853
= 20341 20333
refl 20340
law 20343
subst 20342 128 7507 19467 20344
+ 1 7853
= 20300 20346
refl 20299
law 20348
subst 20347 562 20035 20137 20349
subst 20302 20340 20303 20345 20350
subst 20302 20303 20298 20339 20351
subst 20301 20299 20298 20352 20349
+ 9647 13
+ 142 599
+ 20355 7917
= 20356 1
+ 1 20035
+ 127 20358
+ 5 20037
+ 142 20360
= 20361 1
+ 127 20035
+ 1 20363
+ 142 20037
+ 5 20365
= 20366 8
+ 142 25
= 20368 19949
spec 14864 5 14865
spec 20369 282 20370
refl 20364
law 20372
subst 20367 20363 20297 20371 20373
spec 9656 20035 14872
subst 20362 20364 20298 20374 20375
+ 282 13
+ 127 20377
+ 599 7917
+ 142 20379
= 20380 143
= 20379 1
+ 1 562
+ 5 14272
= 20384 8
refl 20383
law 20386
subst 20385 562 20035 20137 20387
spec 7463 5 20327
subst 20382 20383 20358 20388 20389
refl 20378
law 20391
subst 20381 20377 20358 20390 20392
+ 20355 1
+ 142 3719
= 20394 20395
= 7985 14861
all 20397
spec 23 127 1929
spec 20398 282 20399
spec 20396 13 20400
subst 20357 20378 20359 20393 20401
subst 20357 20359 20298 20376 20402
+ 9647 8
+ 20355 18
= 20405 20394
refl 20404
law 20407
subst 20406 8 13 7939 20408
+ 1 18
= 20292 20410
refl 20289
law 20412
subst 20411 9601 9647 20318 20413
subst 20296 20404 20354 20409 20414
subst 20296 20354 20298 20403 20415
subst 20296 20298 20299 20353 20416
subst 20295 128 17 20026 20417
subst 20293 562 142 20016 20418
mp 20290 20291 20419
intro 20420
mp 20288 1929 20421
intro 20422
gen 20423
mp 131 1929 20424
intro 20425
dne 20426
mp 20283 1929 20427
intro 20428
gen 20429
mp 146 1929 20430
intro 20431
dne 20432
intro 20433
intro 20434
gen 20435
gen 20436
gen 20437
gen 20438
mp 160 20278 20439
intro 20440
= 9654 17
spec 6295 8 1929
+ 282 18
= 20444 1
= 20444 13
= 1 11968
subst 20447 7853 127 1929 12094
refl 127
law 20449
subst 1869 127 7853 20448 20450
+ 1 19390
+ 11968 5
= 1 20453
= 20453 1
+ 12269 5
= 20456 1
+ 5 4187
spec 32 142 14724
+ 17 562
= 20460 25
spec 7219 1 7220
refl 9655
law 20463
subst 20461 143 4187 20462 20464
+ 12269 1
+ 17 2978
= 20466 20467
spec 14382 142 14383
spec 20468 1 20469
subst 20457 9655 20458 20465 20470
subst 20457 20458 20452 20459 20471
= 20453 13
spec 7219 5 7220
refl 7974
law 20475
subst 20473 7853 19390 20474 20476
subst 20455 19970 20452 20472 20477
subst 20454 7974 20452 20478 20476
+ 142 13
+ 282 7917
= 20481 1
+ 5 11968
= 20483 8
refl 20346
law 20485
subst 20484 7853 19390 20474 20486
spec 7464 1 7465
spec 14863 5 20488
subst 20482 20346 20452 20487 20489
= 20444 2978
refl 9654
law 20492
subst 20491 8 13 7939 20493
subst 20445 20480 20452 20490 20494
subst 20445 20452 7974 20479 20495
subst 20446 7853 127 20451 20496
subst 20445 128 17 20026 20497
mp 20442 20443 20498
intro 20499
mp 6297 1929 20500
intro 20501
gen 20502
mp 131 1929 20503
intro 20504
dne 20505
mp 13953 1929 20506
intro 20507
gen 20508
mp 131 1929 20509
intro 20510
dne 20511
intro 20512
intro 20513
gen 20514
gen 20515
gen 20516
mp 141 20441 20517
intro 20518
= 2279 1
spec 121 0 1929
= 2281 1
subst 20522 5 1 1929 2285
mp 20520 20521 20523
intro 20524
intro 20525
gen 20526
gen 20527
mp 126 20519 20528
intro 20529
= 1924 208
spec 115 51 1929
= 1 6
subst 20533 208 319 2322 19773
subst 2309 319 208 20534 2305
mp 20531 20532 20535
intro 20536
gen 20537
mp 118 20530 20538
intro 20539
spec 110 1 1929
mp 3 20541 5986
intro 20542
gen 20543
mp 113 20540 20544
intro 20545
= 2310 1
spec 105 0 1929
mp 20547 20548 2314
intro 20549
gen 20550
mp 108 20546 20551
intro 20552
* 1 0
= 20554 0
spec 100 0 1929
mul0 1
law 20557
mp 20555 20556 20558
intro 20559
gen 20560
mp 103 20553 20561
intro 20562
spec 95 1 1929
mp 56 20564 8766
intro 20565
gen 20566
mp 98 20563 20567
intro 20568
spec 90 51 1929
mp 53 20570 14534
intro 20571
gen 20572
mp 93 20569 20573
intro 20574
* 69 208
* 17 236
= 20576 20577
imp 84 20578
all 20579
* 59 0
* 5 20554
= 20581 20582
ind 84
* 69 0
= 20585 1
= 5777 70
= 1 6573
refl 20554
law 20589
subst 20588 20554 0 20558 20590
refl 6573
law 20592
subst 20587 0 20554 20591 20593
= 1 5777
mul0 5
law 20596
subst 20595 6573 0 20597 20593
subst 2930 6573 20582 20594 20598
mul0 59
law 20600
subst 20586 0 20582 20599 20601
mp 20583 20584 20602
* 436 6
= 20604 1
+ 82 69
* 436 5
+ 20607 436
= 20608 1
+ 83 69
+ 17512 436
= 20611 1
+ 59 5
* 17 20613
+ 69 17
* 127 20615
= 20616 341
= 1 19364
mulS 5 1
law 20619
refl 236
law 20621
subst 20618 236 20613 20620 20622
refl 20614
law 20624
subst 20617 20613 236 20623 20625
= 1 20616
* 127 1329
+ 17512 341
= 20628 20629
spec 15274 59 15275
spec 20630 5 20631
subst 20627 20614 20610 20632 20625
subst 20612 20614 20577 20626 20633
= 20608 16694
refl 20606
law 20636
subst 20635 82 83 1929 20637
subst 20609 20610 20577 20634 20638
mulS 69 1
law 20640
subst 20605 20606 20577 20639 20641
intro 20642
gen 20643
mp 20580 20603 20644
gen 20645
gen 20646
mp 87 20575 20647
intro 20648
* 7949 5
= 20650 1
* 1 18
* 5 7949
= 20653 1
+ 4183 64
+ 4002 4540
= 20656 1
+ 70 64
+ 163 4540
= 20659 5737
spec 66 1 1929
spec 65 5 20661
refl 20658
law 20663
subst 20660 64 59 20662 20664
= 20656 19443
spec 65 17 20661
refl 20655
law 20668
subst 20666 4183 70 20667 20669
subst 20657 20658 77 20665 20670
* 5 128
+ 4002 59
= 20672 20673
spec 73 17 14526
spec 20674 5 20675
subst 20654 20655 77 20671 20676
* 7949 1
* 1 7949
= 20678 20679
spec 66 18 1929
spec 20680 1 20681
subst 20651 20652 77 20677 20682
gen 20683
gen 20684
gen 20685
mp 81 20649 20686
intro 20687
* 17 19568
+ 69 235
= 20689 20690
imp 72 20691
all 20692
* 5 2310
+ 59 6573
= 20694 20695
ind 72
* 17 2279
= 20698 1
= 69 1
+ 59 0
+ 69 0
= 20702 1329
refl 20701
law 20704
subst 20703 0 6573 20598 20705
= 1 20702
add0 59
law 20708
subst 20707 20701 59 20709 20705
subst 20700 20701 20695 20706 20710
= 20698 70
refl 20694
law 20713
subst 20712 2310 1 2314 20714
subst 20699 59 20695 20711 20715
mp 20696 20697 20716
* 127 19582
= 20718 1
* 17 9
* 127 19580
= 20721 1
+ 68 17
* 127 18
+ 20724 127
= 20725 1
+ 71 17
+ 436 163
+ 20728 127
= 20729 1
+ 70 17
+ 69 20731
+ 163 127
+ 436 20733
= 20734 1532
mulS 17 1
law 20736
subst 19285 235 20731 20737 19287
refl 20732
law 20739
subst 20735 20731 235 20738 20740
+ 20728 1
+ 436 5737
= 20742 20743
+ 6040 1
+ 1563 8
= 20745 20746
all 20747
spec 23 69 1929
spec 20748 70 20749
spec 20744 17 20750
subst 20730 20732 20690 20741 20751
= 20725 7507
refl 20723
law 20754
subst 20753 68 71 1929 20755
subst 20726 20727 20690 20752 20756
mulS 17 8
law 20758
subst 20722 20723 20690 20757 20759
= 20718 341
refl 20689
law 20762
subst 20761 19568 9 19585 20763
subst 20719 20720 20690 20760 20764
intro 20765
gen 20766
mp 20693 20717 20767
gen 20768
gen 20769
mp 75 20688 20770
intro 20771
= 236 18365
imp 65 20773
all 20774
= 20554 48
ind 65
= 6573 1
subst 8646 48 0 8645 8648
subst 20778 0 48 20779 20558
mp 20776 20777 20780
= 19364 1
= 20615 1
+ 64 5
* 6 17
= 1 20785
spec 62 1 1929
spec 61 5 20787
refl 18365
law 20789
subst 20786 18365 20784 20788 20790
= 20615 42
refl 20613
law 20793
subst 20792 59 64 1929 20794
subst 20783 20784 18365 20791 20795
subst 20782 20613 18365 20796 20620
intro 20797
gen 20798
mp 20775 20781 20799
gen 20800
mp 67 20772 20801
intro 20802
* 6 208
+ 236 208
= 20804 20805
imp 61 20806
all 20807
+ 20554 0
= 18483 20809
ind 61
= 18487 1
+ 6573 0
= 1 20813
add0 20554
law 20815
refl 20809
law 20817
subst 20814 20809 20554 20816 20818
subst 2930 20554 20809 20819 20591
subst 20812 0 20809 20820 18491
mp 20810 20811 20821
* 183 6
= 20823 1
+ 6327 183
= 20825 1
+ 60 6
+ 69 5
+ 20828 183
= 20829 1
+ 60 5
s 20831
+ 20828 17
s 20833
= 20834 1
+ 20613 1
s 20836
+ 20615 5
s 20838
= 20839 1
+ 20613 208
+ 20615 6
= 20842 19792
refl 20841
law 20844
subst 20843 20613 236 20623 20845
= 1 20842
addS 20613 1
law 20848
subst 20847 20841 20837 20849 20845
subst 20840 20841 20805 20846 20850
= 20834 208
+ 20828 1
+ 1329 5
= 20853 20854
+ 532 1
+ 1532 5
= 20856 20857
all 20858
spec 29 59 1929
spec 20859 1 20860
spec 20855 5 20861
refl 20832
law 20863
subst 20852 20831 20836 20862 20864
subst 20835 20837 20805 20851 20865
addS 60 5
law 20867
subst 20830 20832 20805 20866 20868
= 20825 19795
subst 20870 58 60 1929 18611
subst 20826 20827 20805 20869 20871
mulS 6 1
law 20873
subst 20824 18609 20805 20872 20874
intro 20875
gen 20876
mp 20808 20822 20877
gen 20878
mp 63 20803 20879
intro 20880
* 51 208
= 20882 208
imp 56 20883
all 20884
* 51 0
= 20886 0
ind 56
mul0 51
law 20889
mp 20887 20888 20890
* 51 6
= 20892 1
+ 55 51
+ 248 51
= 20895 1
+ 55 0
s 20897
+ 248 0
s 20899
= 20900 1
s 55
= 249 208
refl 20902
law 20904
subst 20903 55 1 1929 20905
= 20900 208
add0 55
law 20908
refl 20898
law 20910
subst 20907 20897 55 20909 20911
subst 20901 20902 208 20906 20912
addS 55 0
law 20914
subst 20896 20898 208 20913 20915
mulS 51 1
law 20917
subst 20893 20894 208 20916 20918
intro 20919
gen 20920
mp 20885 20891 20921
mp 57 20881 20922
intro 20923
= 14474 1
+ 20554 1
+ 6573 5
= 20927 1
= 20927 13
refl 20926
law 20930
subst 20929 20554 0 20558 20931
subst 20928 2 1 5986 20932
mulS 1 0
law 20934
subst 20925 20926 1 20933 20935
gen 20936
mp 54 20924 20937
intro 20938
* 0 208
= 20940 0
imp 49 20941
all 20942
* 0 0
= 20944 0
ind 49
mul0 0
law 20947
mp 20945 20946 20948
* 0 6
= 20950 1
+ 48 0
+ 5989 0
= 20953 1
add0 48
law 20955
subst 20954 48 0 1929 20956
mulS 0 1
law 20958
subst 20951 20952 0 20957 20959
intro 20960
gen 20961
mp 20943 20949 20962
mp 50 20939 20963
intro 20964
= 128 25
imp 20966 1855
= 143 8
imp 20968 6059
all 20969
spec 40 17 1929
spec 20970 5 20971
spec 20967 1 20972
= 150 1
= 7472 1
spec 14 5 2304
subst 20975 13 8 20976 1929
subst 20974 42 8 20977 7510
mp 36 20973 20978
intro 20979
gen 20980
gen 20981
gen 20982
mp 47 20965 20983
intro 20984
+ 17 208
= 20986 19568
imp 20987 37
imp 38 20988
all 20989
= 2279 2310
imp 20991 119
ind 38
subst 20522 2310 1 2314 1929
subst 1579 2279 1 20994 19807
intro 20995
mp 20992 20993 20996
= 19843 9
inj 25 8
law 20999
+ 127 6
= 21001 1
subst 21002 19568 9 19585 1929
= 1 21001
addS 17 1
law 21005
refl 20986
law 21007
subst 21004 20986 19843 21006 21008
subst 19846 20986 9 21003 21009
mp 20998 21000 21010
mp 36 1929 21011
intro 21012
intro 21013
gen 21014
mp 20990 20997 21015
gen 21016
gen 21017
mp 41 20985 21018
intro 21019
+ 127 18
= 21021 1
+ 7949 5
= 21023 1
+ 7917 1
+ 8039 1
= 21026 15126
spec 14382 17 14383
spec 21027 1 21028
= 21023 13
spec 7508 5 7509
refl 19
law 21032
subst 21030 18 7917 21031 21033
subst 21024 21025 31 21029 21034
= 1 21023
+ 7949 1
= 21037 15125
spec 9672 5 9673
spec 21038 1 21039
subst 21036 19 20 21040 21033
subst 21022 19 31 21035 21041
gen 21042
gen 21043
gen 21044
mp 35 21020 21045
intro 21046
+ 17 13
+ 150 17
= 1 21049
spec 9672 1 9673
spec 14381 5 21051
refl 26
law 21053
subst 21050 26 21048 21052 21054
= 21021 128
refl 20
law 21057
subst 21056 8 13 7939 21058
subst 21022 21048 26 21055 21059
subst 21024 20 26 21060 21040
gen 21061
gen 21062
gen 21063
mp 30 21047 21064
intro 21065
+ 18 208
+ 17 19568
= 21067 21068
imp 21 21069
all 21070
+ 8 0
+ 5 2310
= 21072 21073
ind 21
+ 18 0
= 21076 1
= 18 25
= 1 2279
refl 2310
law 21080
subst 21079 2310 1 2314 21081
refl 8
law 21083
subst 21078 1 2310 21082 21084
add0 8
law 21086
subst 21077 8 21073 21085 21087
mp 21074 21075 21088
+ 7949 6
= 21090 1
s 19
s 21023
= 21093 1
s 20
s 21021
= 21096 1
+ 17 9
+ 127 19580
= 21099 128
refl 21098
law 21101
subst 21100 9 19568 19588 21102
= 1 21099
addS 17 8
law 21105
subst 21104 21098 21095 21106 21102
subst 21097 21098 21068 21103 21107
= 21093 208
refl 21092
law 21110
subst 21109 19 20 1929 21111
subst 21094 21095 21068 21108 21112
addS 18 1
law 21114
subst 21091 21092 21068 21113 21115
intro 21116
gen 21117
mp 21071 21089 21118
gen 21119
gen 21120
mp 24 21066 21121
intro 21122
= 19568 16873
imp 14 21124
all 21125
= 2310 2
ind 14
= 1 7975
refl 2
law 21130
subst 21129 2 1 5986 21131
subst 20520 1 2 21132 2314
mp 21127 21128 21133
s 13
= 1 16876
spec 11 1 1929
spec 10 5 21137
subst 21136 16873 21135 21138 16906
= 19580 208
refl 9
law 21141
subst 21140 8 13 1929 21142
subst 19581 21135 16873 21139 21143
subst 19803 9 16873 21144 19585
intro 21145
gen 21146
mp 21126 21134 21147
gen 21148
mp 16 21123 21149
intro 21150
+ 6 208
s 19568
= 21152 21153
imp 10 21154
all 21155
+ 208 0
= 21157 2311
ind 10
+ 6 0
= 21160 1
subst 19751 1 2310 21082 19773
add0 208
law 21163
subst 21161 208 2311 21162 21164
mp 21158 21159 21165
+ 183 6
= 21167 1
s 7
s 16879
= 21170 1
s 9
s 19580
= 21173 208
refl 21172
law 21175
subst 21174 9 19568 19588 21176
= 21170 208
refl 21169
law 21179
subst 21178 7 9 1929 21180
subst 21171 21172 21153 21177 21181
addS 6 1
law 21183
subst 21168 21169 21153 21182 21184
intro 21185
gen 21186
mp 21156 21166 21187
gen 21188
mp 12 21151 21189
intro 21190
+ 0 208
= 21192 208
imp 3 21193
all 21194
+ 0 0
= 21196 0
ind 3
add0 0
law 21199
mp 21197 21198 21200
+ 0 6
= 21202 1
s 2
s 7975
= 21205 208
refl 21204
law 21207
subst 21206 2 1 1929 21208
addS 0 1
law 21210
subst 21203 21204 208 21209 21211
intro 21212
gen 21213
mp 21195 21201 21214
mp 4 21191 21215"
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
noncomputable def part14 := take Peanis.Theory.pa part13.rest 4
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
    (link Peanis.Theory.pa target part13.rest 4 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → ((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n2 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n3 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n3 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n3 + (Nat.succ 0))) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = n5))))) → (((n0 = n1) → ((n2 = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n2 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n2 + (Nat.succ 0))) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n3 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ (n3 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n3 + (Nat.succ 0))) * n7))) + n5)))))))) → (n4 = n5))))) → ((n0 = n1) ∧ (n2 = n3))))))))) :=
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
