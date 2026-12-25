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
v n2
= 27 43
imp 44 7
* 1 11
s 46
= 4 47
imp 48 7
all 49
imp 50 7
* 3 47
+ 52 1
= 43 53
imp 54 7
all 55
imp 56 7
imp 57 7
imp 51 58
imp 59 7
s 43
+ 61 3
v n8
= 62 63
imp 64 7
all 65
imp 66 7
s 11
+ 68 3
* 61 27
s 70
= 69 71
imp 72 7
all 73
imp 74 7
* 3 71
+ 76 11
= 5 77
imp 78 7
all 79
imp 80 7
imp 81 7
imp 75 82
imp 83 7
v n10
* 11 85
s 86
+ 87 3
s 61
* 89 27
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 86
= 5 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 84 104
imp 67 105
all 106
all 107
s 5
+ 109 3
v n6
s 111
* 112 11
s 113
= 110 114
imp 115 7
all 116
imp 117 7
* 3 114
+ 119 5
= 43 120
imp 121 7
all 122
imp 123 7
imp 124 7
imp 118 125
imp 126 7
imp 127 7
imp 108 128
imp 129 7
imp 130 7
imp 60 131
imp 132 7
imp 133 7
all 134
imp 135 7
imp 136 7
all 137
imp 138 7
v n7
= 62 140
imp 141 7
all 142
imp 143 7
v n9
* 11 145
s 146
+ 147 3
= 148 91
imp 149 7
all 150
imp 151 7
+ 96 146
= 5 153
imp 154 7
all 155
imp 156 7
imp 157 7
imp 152 158
imp 159 7
imp 84 160
imp 144 161
all 162
all 163
s 27
+ 165 3
s 13
* 167 11
s 168
= 166 169
imp 170 7
all 171
imp 172 7
* 3 169
+ 174 27
= 43 175
imp 176 7
all 177
imp 178 7
imp 179 7
imp 173 180
imp 181 7
imp 182 7
imp 164 183
imp 184 7
imp 185 7
imp 60 186
imp 187 7
imp 188 7
all 189
imp 190 7
imp 191 7
all 192
imp 193 7
= 12 27
imp 195 7
all 196
imp 197 7
= 12 43
imp 199 7
all 200
imp 201 7
imp 202 18
imp 198 203
all 204
imp 194 205
imp 139 206
all 207
all 208
imp 45 209
imp 42 210
imp 26 211
all 212
all 213
all 214
all 215"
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
= 714 580
= 798 1
= 1 580
imp 1301 1464
imp 1464 1301
imp 1466 89
imp 1465 1467
= 250 714
imp 1469 89
all 1470
imp 1471 89
= 59 798
imp 1473 89
all 1474
imp 1475 89
= 1 714
imp 260 1477
imp 1476 1478
all 1479
imp 1480 89
imp 1472 1481
imp 1482 89
spec 565 1 1459
spec 564 580 1484
mp 267 1485 1459
mp 1483 1486 1459
mp 1465 1459 1459
intro 1488
intro 1489
mp 1468 1487 1490
intro 1491
dne 1492
= 184 850
imp 1494 89
all 1495
imp 1496 89
v n10
* 5 1498
s 1499
+ 1500 1
= 1501 720
imp 1502 89
all 1503
imp 1504 89
+ 725 1499
= 142 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1505 1511
imp 1512 89
imp 646 1513
imp 1497 1514
all 1515
all 1516
* 793 5
s 1518
= 435 1519
imp 1520 89
all 1521
imp 1522 89
* 1 1519
+ 1524 142
= 17 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
imp 1523 1530
imp 1531 89
imp 1532 89
imp 1517 1533
imp 1534 89
imp 1535 89
imp 709 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
v n9
= 184 1545
imp 1546 89
all 1547
imp 1548 89
v n11
* 5 1550
s 1551
+ 1552 1
= 1553 720
imp 1554 89
all 1555
imp 1556 89
+ 725 1551
= 142 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1557 1563
imp 1564 89
imp 646 1565
imp 1549 1566
all 1567
all 1568
s 798
* 1570 5
s 1571
= 480 1572
imp 1573 89
all 1574
imp 1575 89
* 1 1572
+ 1577 127
= 17 1578
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
imp 1576 1583
imp 1584 89
imp 1585 89
imp 1569 1586
imp 1587 89
imp 1588 89
imp 709 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
= 70 798
imp 1598 89
all 1599
imp 1600 89
imp 291 1601
imp 1597 1602
v n12
* 5 1604
s 1605
+ 1606 1
= 1607 720
imp 1608 89
all 1609
imp 1610 89
+ 725 1605
= 142 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 646 1619
imp 1412 1620
all 1621
all 1622
imp 1623 1430
imp 1624 89
imp 1625 89
imp 709 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
= 330 850
imp 1635 89
all 1636
imp 1637 89
imp 338 1638
imp 1634 1639
all 1640
spec 1451 1 1459
spec 1450 580 1642
mp 267 1643 1459
spec 1641 127 1644
spec 1603 5 1645
mp 1544 1646 1459
mp 258 1647 1459
mp 1301 1493 1648
imp 1476 1477
imp 1477 1476
imp 1651 89
imp 1650 1652
= 250 798
imp 1654 89
all 1655
imp 1656 89
= 59 850
imp 1658 89
all 1659
imp 1660 89
= 1 798
imp 260 1662
imp 1661 1663
all 1664
imp 1665 89
imp 1657 1666
imp 1667 89
spec 564 714 1484
mp 267 1669 1459
mp 1668 1670 1459
mp 1650 1459 1459
intro 1672
intro 1673
mp 1653 1671 1674
intro 1675
dne 1676
+ 581 1
= 1678 1572
imp 1679 89
all 1680
imp 1681 89
+ 1577 580
= 17 1683
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
imp 1682 1688
imp 1689 89
imp 1690 89
imp 1569 1691
imp 1692 89
imp 1693 89
imp 709 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
= 184 1498
imp 1703 89
all 1704
imp 1705 89
imp 1706 1620
all 1707
all 1708
s 850
* 1710 5
s 1711
= 480 1712
imp 1713 89
all 1714
imp 1715 89
* 1 1712
+ 1717 127
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1716 1723
imp 1724 89
imp 1725 89
imp 1709 1726
imp 1727 89
imp 1728 89
imp 709 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
= 70 850
imp 1738 89
all 1739
imp 1740 89
imp 291 1741
imp 1737 1742
v n13
* 5 1744
s 1745
+ 1746 1
= 1747 720
imp 1748 89
all 1749
imp 1750 89
+ 725 1745
= 142 1752
imp 1753 89
all 1754
imp 1755 89
imp 1756 89
imp 1751 1757
imp 1758 89
imp 646 1759
imp 1412 1760
all 1761
all 1762
imp 1763 1430
imp 1764 89
imp 1765 89
imp 709 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
= 330 1545
imp 1775 89
all 1776
imp 1777 89
imp 338 1778
imp 1774 1779
all 1780
spec 1450 714 1642
mp 267 1782 1459
spec 1781 142 1783
spec 1743 17 1784
mp 1702 1785 1459
mp 510 1786 1459
mp 1476 1677 1787
refl 1
law 1789
subst 261 1 714 1788 1790
subst 1463 1 580 1649 1791
mp 1462 1459 1792
intro 1793
intro 1794
intro 1795
gen 1796
mp 551 1461 1797
intro 1798
intro 1799
gen 1800
gen 1801
intro 1802
intro 1803
intro 1804
gen 1805
gen 1806
gen 1807
gen 1808
intro 1809
imp 845 1446
all 1811
imp 1448 1812
all 1813
imp 338 334
imp 761 1815
all 1816
ind 1448
= 330 51
imp 1819 89
all 1820
imp 1821 89
spec 578 17 1459
mp 1397 1823 1459
imp 713 814
all 1825
all 1826
imp 1827 750
imp 1828 89
imp 1829 89
imp 709 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 259
spec 763 5 1459
spec 1839 1 1840
mp 761 1841 1459
subst 1445 1 51 1842 1459
mp 1822 1824 1843
intro 1844
dne 1845
intro 1846
intro 1847
gen 1848
mp 1817 1818 1849
= 184 1570
imp 1851 89
all 1852
imp 1853 89
imp 1854 866
all 1855
all 1856
s 581
* 1858 5
s 1859
= 480 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 127
= 17 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
imp 1873 89
imp 1857 1874
imp 1875 89
imp 1876 89
imp 709 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
* 5 1545
s 1886
+ 1887 1
= 1888 720
imp 1889 89
all 1890
imp 1891 89
+ 725 1886
= 142 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 646 1900
imp 1497 1901
all 1902
all 1903
= 480 1519
imp 1905 89
all 1906
imp 1907 89
+ 1524 127
= 17 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 1916 89
imp 1904 1917
imp 1918 89
imp 1919 89
imp 709 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
* 1 142
= 5 1929
imp 1930 89
imp 1928 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1885 1936
imp 797 1901
all 1938
all 1939
imp 1940 834
imp 1941 89
imp 1942 89
imp 709 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 849 1514
all 1952
all 1953
imp 1954 885
imp 1955 89
imp 1956 89
imp 709 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
* 1 580
= 5 1966
imp 1967 89
imp 1965 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1951 1973
all 1974
spec 907 17 1459
spec 1975 5 1976
spec 1937 1 1977
mp 845 1978 1459
= 1040 142
imp 1980 89
all 1981
imp 1982 89
= 1040 5
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
* 5 142
= 1040 1989
imp 1990 89
all 1991
imp 1992 89
imp 1988 1983
imp 1993 1994
imp 1994 1993
imp 1996 89
imp 1995 1997
= 250 580
imp 1999 89
all 2000
imp 2001 89
imp 260 1464
imp 1301 2003
all 2004
imp 2005 89
imp 2002 2006
imp 2007 89
* 714 1
= 2009 69
imp 2010 89
all 2011
imp 2012 89
= 2009 17
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
= 2009 5
imp 2019 89
all 2020
imp 2021 89
imp 2018 2022
imp 2013 2023
imp 2023 2013
imp 2025 89
imp 2024 2026
imp 2027 89
imp 1483 2028
* 798 1
= 2030 69
imp 2031 89
all 2032
imp 2033 89
= 2030 17
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
= 2030 5
imp 2040 89
all 2041
imp 2042 89
imp 2039 2043
imp 2034 2044
imp 2044 2034
imp 2046 89
imp 2045 2047
imp 2048 89
imp 1668 2049
all 2050
spec 1407 142 1459
spec 2051 1 2052
spec 2029 127 2053
mp 2008 2054 1459
mp 1995 1459 1459
intro 2056
intro 2057
mp 1998 2055 2058
intro 2059
dne 2060
subst 2022 5 897 1459 1459
mp 1993 2061 2062
mp 1988 2063 1459
mp 1983 1459 2064
intro 2065
= 2009 580
imp 2067 89
all 2068
imp 2069 89
imp 2022 2070
imp 1928 2071
spec 2072 1 1459
mp 896 2073 1459
mp 1987 2074 1459
mp 1983 1459 2075
intro 2076
mp 1988 2066 2077
intro 2078
dne 2079
intro 2080
mp 898 1459 1459
intro 2082
intro 2083
mp 900 1459 2084
intro 2085
dne 2086
mp 898 2081 2087
intro 2088
mp 896 1459 1459
intro 2090
intro 2091
mp 900 1459 2092
intro 2093
dne 2094
mp 896 2089 2095
intro 2096
mp 901 2097 1459
mp 1983 1459 2098
intro 2099
gen 2100
mp 903 1979 2101
intro 2102
dne 2103
intro 2104
intro 2105
gen 2106
intro 2107
gen 2108
mp 1814 1850 2109
intro 2110
gen 2111
gen 2112
mp 1452 1810 2113
intro 2114
imp 1355 338
imp 338 1355
imp 2117 89
imp 2116 2118
imp 989 1360
all 2120
imp 1111 259
imp 258 2122
all 2123
= 59 161
imp 2125 89
all 2126
imp 2127 89
imp 2128 258
imp 258 2128
imp 2130 89
imp 2129 2131
imp 2132 89
imp 2124 2133
all 2134
spec 1386 5 1459
spec 2135 1 2136
spec 1384 17 2137
= 1 142
imp 260 2139
imp 1111 2140
= 250 142
imp 2142 89
all 2143
imp 2144 89
all 2141
imp 2146 89
imp 2145 2147
mp 2146 1459 1459
intro 2149
intro 2150
mp 2148 1459 2151
intro 2152
dne 2153
spec 2141 1 2154
mp 989 2155 1459
mp 260 2156 1459
subst 989 1 127 2157 1459
mp 1098 1459 2158
intro 2159
dne 2160
intro 2161
intro 2162
gen 2163
mp 2121 2138 2164
mp 2116 1459 1459
intro 2166
intro 2167
mp 2119 2165 2168
intro 2169
dne 2170
mp 1355 2171 1459
intro 2172
intro 2173
mp 1400 1459 2174
= 1 69
* 1 17
= 70 2177
spec 66 5 1459
spec 2178 1 2179
refl 59
law 2181
subst 2176 59 64 2180 2182
= 1073 17
imp 2184 89
all 2185
imp 2186 89
= 1073 69
imp 2188 89
all 2189
imp 2190 89
imp 2187 2191
= 1040 17
imp 2193 89
all 2194
imp 2195 89
= 1040 69
imp 2197 89
all 2198
imp 2199 89
imp 2196 2200
all 2201
spec 1358 17 1459
spec 2202 1 2203
spec 2192 5 2204
mp 1398 1459 1459
mp 338 2205 2206
subst 1445 64 59 2183 2207
mp 1355 1459 2208
intro 2209
= 1073 163
imp 2211 89
all 2212
imp 2213 89
imp 1098 2214
spec 2202 5 2203
spec 2215 1 2216
mp 334 2217 1459
mp 1355 1459 2218
intro 2219
mp 1398 2210 2220
intro 2221
dne 2222
intro 2223
mp 1401 2175 2224
intro 2225
intro 2226
gen 2227
gen 2228
gen 2229
mp 1408 2115 2230
intro 2231
imp 1325 258
imp 258 1325
imp 2234 89
imp 2233 2235
* 127 142
= 59 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 510
imp 510 2241
imp 2243 89
imp 2242 2244
imp 2245 89
imp 2124 2246
imp 2128 989
imp 989 2128
imp 2249 89
imp 2248 2250
imp 2251 89
imp 1362 2252
all 2253
spec 1374 5 1459
spec 2254 17 2255
spec 2247 1 2256
mp 1378 2257 1459
mp 2233 1459 1459
intro 2259
intro 2260
mp 2236 2258 2261
intro 2262
dne 2263
* 5 17
= 330 897
spec 66 17 1459
spec 2266 5 2267
subst 291 69 2265 2268 1459
mp 1325 2264 2269
intro 2270
mp 1379 1459 2271
= 1 1140
refl 69
law 2274
subst 2273 69 2265 2268 2275
= 70 127
imp 2277 89
all 2278
imp 2279 89
= 70 163
imp 2281 89
all 2282
imp 2283 89
imp 2280 2284
spec 1358 1 1459
spec 1357 5 2286
spec 2285 17 2287
mp 258 2288 1459
subst 291 2265 69 2276 2289
intro 2290
mp 1380 2272 2291
intro 2292
intro 2293
gen 2294
gen 2295
gen 2296
mp 1387 2232 2297
intro 2298
* 17 51
spec 53 17 1459
= 59 163
imp 2302 89
all 2303
imp 2304 89
imp 510 574
imp 258 2306
all 2307
imp 2308 89
imp 1339 2309
imp 2310 89
imp 2311 89
imp 97 2312
imp 2313 89
= 55 127
imp 2315 89
all 2316
imp 2317 89
imp 989 574
imp 510 2319
all 2320
imp 2321 89
imp 2318 2322
imp 2323 89
imp 2324 89
imp 1339 2325
imp 2326 89
= 59 1172
imp 2328 89
all 2329
imp 2330 89
* 142 51
= 59 2332
imp 2333 89
all 2334
imp 2335 89
imp 2331 2336
imp 2128 2337
imp 2327 2338
= 55 142
imp 2340 89
all 2341
imp 2342 89
imp 1111 574
imp 989 2344
all 2345
imp 2346 89
imp 2343 2347
imp 2348 89
imp 2349 89
imp 2318 2350
imp 2351 89
= 59 2300
imp 2353 89
all 2354
imp 2355 89
imp 1320 2356
imp 1325 2357
imp 2352 2358
all 2359
imp 1301 989
imp 1111 2361
all 2362
imp 2363 89
imp 1293 2364
imp 2365 89
imp 2366 89
imp 1297 2367
imp 2368 89
imp 1315 1325
imp 1320 2370
imp 2369 2371
all 2372
all 2373
spec 1332 1 1459
spec 1331 5 2375
spec 2374 51 2376
spec 2360 17 2377
spec 2339 1 2378
spec 1350 1 1459
spec 1349 5 2380
mp 1362 2381 1459
mp 2314 2379 2382
= 2177 70
spec 2303 17 1459
= 1 163
spec 2266 1 2267
refl 70
law 2388
subst 2386 70 2177 2387 2389
mp 2384 2385 2390
intro 2391
mp 2305 2383 2392
mp 1366 2393 1459
subst 291 2300 17 2301 2394
intro 2395
mp 1367 1459 2396
= 70 142
imp 2398 89
all 2399
imp 2400 89
= 70 1071
imp 2402 89
all 2403
imp 2404 89
imp 2401 2405
spec 1357 17 2286
spec 2406 5 2407
mp 510 2408 1459
intro 2409
mp 1368 2397 2410
intro 2411
intro 2412
gen 2413
gen 2414
gen 2415
mp 1375 2299 2416
intro 2417
= 1073 1140
imp 2419 89
all 2420
imp 2421 89
* 127 64
= 2423 69
spec 2420 64 1459
* 142 2265
= 2426 1
* 330 5
* 1071 17
= 2429 2177
refl 2428
law 2431
subst 2430 330 17 1459 2432
= 1 2429
* 1071 1
* 142 59
= 2435 2436
* 1038 1
* 580 59
= 2438 2439
all 2440
spec 86 127 1459
spec 2441 1 2442
spec 2437 5 2443
subst 2434 2428 2423 2444 2432
subst 2427 2428 69 2433 2445
mp 2424 2425 2446
intro 2447
mp 2422 1459 2448
intro 2449
gen 2450
mp 333 1459 2451
intro 2452
dne 2453
intro 2454
gen 2455
gen 2456
gen 2457
mp 1359 2418 2458
intro 2459
spec 97 5 1459
mp 1339 1459 2461
spec 97 1 1459
mp 97 1459 2463
spec 1334 1 1459
spec 559 51 2465
spec 2120 1 1459
mp 510 2467 1459
mp 258 2468 1459
mp 259 2466 2469
intro 2470
intro 2471
gen 2472
mp 1342 2464 2473
intro 2474
mp 1345 2462 2475
intro 2476
intro 2477
gen 2478
gen 2479
mp 1351 2460 2480
intro 2481
spec 92 5 1459
subst 338 5 1 1459 2483
intro 2484
gen 2485
gen 2486
mp 1335 2482 2487
intro 2488
* 127 714
= 59 2490
imp 2491 89
all 2492
imp 2493 89
* 127 580
= 59 2495
imp 2496 89
all 2497
imp 2498 89
* 142 798
= 59 2500
imp 2501 89
all 2502
imp 2503 89
* 142 714
= 59 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 258
imp 2504 2510
all 2511
imp 2512 89
imp 2499 2513
imp 2514 89
imp 2515 89
imp 2494 2516
imp 2517 89
imp 2518 89
all 2519
* 580 850
= 59 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 990
all 2526
imp 2527 89
imp 258 2528
imp 2529 89
imp 2530 89
imp 2504 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
* 5 127
spec 1273 1989 1459
spec 2536 2537 2538
= 70 2237
imp 2540 89
all 2541
imp 2542 89
= 330 2495
imp 2544 89
all 2545
imp 2546 89
= 330 2490
imp 2548 89
all 2549
imp 2550 89
mp 2515 1459 1459
intro 2552
intro 2553
mp 2517 1459 2554
intro 2555
dne 2556
mp 2512 1459 1459
intro 2558
intro 2559
mp 2514 2557 2560
intro 2561
dne 2562
spec 2511 17 2563
= 1311 1311
spec 2549 580 1459
refl 1311
law 2567
mp 2565 2566 2568
intro 2569
mp 2551 2564 2570
= 1316 1316
spec 2545 142 1459
refl 1316
law 2574
mp 2572 2573 2575
intro 2576
mp 2547 2571 2577
* 142 580
= 330 2579
imp 2580 89
all 2581
imp 2582 89
= 70 2579
imp 2584 89
all 2585
imp 2586 89
imp 338 1445
imp 1098 2588
imp 291 1987
imp 2196 2590
all 2591
spec 342 17 1459
spec 2592 5 2593
spec 2589 2237 2594
= 330 2505
imp 2596 89
all 2597
imp 2598 89
= 330 2500
imp 2600 89
all 2601
imp 2602 89
* 580 798
= 59 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 510
imp 2525 2609
= 70 2505
imp 2611 89
all 2612
imp 2613 89
all 2610
imp 2615 89
imp 2614 2616
= 70 2500
imp 2618 89
all 2619
imp 2620 89
imp 2617 89
imp 2622 89
imp 2621 2623
mp 2622 1459 1459
intro 2625
intro 2626
mp 2624 1459 2627
intro 2628
dne 2629
mp 2615 1459 1459
intro 2631
intro 2632
mp 2617 2630 2633
intro 2634
dne 2635
spec 2610 17 2636
mp 2603 2637 1459
mp 2599 2638 1459
mp 334 2595 2639
* 580 714
= 59 2641
imp 2642 89
all 2643
imp 2644 89
* 580 17
* 2646 1
= 2647 1038
imp 2648 89
all 2649
imp 2650 89
imp 291 2651
* 714 17
* 2653 1
* 714 5
= 2654 2655
imp 2656 89
all 2657
imp 2658 89
imp 291 2659
all 2660
spec 1282 127 1459
spec 2661 1 2662
spec 2652 142 2663
imp 1476 1301
imp 1661 2665
= 1040 714
imp 2667 89
all 2668
imp 2669 89
all 2666
imp 2671 89
imp 2670 2672
= 1040 798
imp 2674 89
all 2675
imp 2676 89
imp 2673 89
imp 2678 89
imp 2677 2679
mp 2678 1459 1459
intro 2681
intro 2682
mp 2680 1459 2683
intro 2684
dne 2685
mp 2671 1459 1459
intro 2687
intro 2688
mp 2673 2686 2689
intro 2690
dne 2691
spec 2666 1 2692
= 2435 2500
imp 2694 89
all 2695
imp 2696 89
imp 1225 89
= 142 0
imp 2699 89
imp 2651 291
imp 2700 2701
= 580 0
imp 2703 89
imp 2659 291
imp 2704 2705
all 2706
spec 1288 127 1459
spec 2707 1 2708
spec 2702 714 2709
mp 2698 2710 1459
= 1 1071
refl 330
law 2713
subst 2712 330 5 1459 2714
mp 2621 1459 1459
intro 2716
intro 2717
mp 2624 1459 2718
intro 2719
dne 2720
subst 2525 5 330 2715 2721
mp 2697 2711 2722
mp 1476 2693 2723
= 2435 2505
imp 2725 89
all 2726
imp 2727 89
spec 2702 580 2709
mp 2698 2729 1459
mp 2614 1459 1459
intro 2731
intro 2732
mp 2617 2630 2733
intro 2734
dne 2735
subst 2608 5 330 2715 2736
mp 2728 2730 2737
mp 1301 2724 2738
mp 1111 2664 2739
subst 2645 330 5 1459 2740
mp 2587 2640 2741
mp 2583 1459 2742
intro 2743
gen 2744
mp 337 2578 2745
intro 2746
dne 2747
mp 2543 1459 2748
intro 2749
gen 2750
mp 2520 2539 2751
intro 2752
dne 2753
mp 1325 1459 2754
intro 2755
= 1 1321
= 897 0
refl 5
law 2759
subst 515 5 0 1459 2760
spec 49 17 1459
subst 2758 0 5 2761 2762
refl 2265
law 2764
subst 2757 2265 0 2763 2765
spec 102 1 1459
subst 291 0 2265 2766 2767
mp 1325 1459 2768
intro 2769
mp 293 2756 2770
intro 2771
dne 2772
intro 2773
intro 2774
intro 2775
gen 2776
gen 2777
gen 2778
gen 2779
gen 2780
mp 1333 2489 2781
intro 2782
spec 332 1 1459
= 142 208
imp 2785 89
all 2786
spec 213 127 1459
mp 2698 2788 1459
= 163 17
* 163 208
= 2791 235
* 161 208
* 127 208
= 2793 2794
= 161 127
imp 2795 2796
* 580 127
* 2798 208
= 2799 236
= 2798 5
imp 2800 2801
all 2802
spec 244 163 1459
spec 2803 17 2804
spec 2797 1 2805
* 161 1
= 2807 330
* 161 580
= 2809 1
* 1172 5
* 580 142
* 2812 17
= 2813 1
= 1040 1966
spec 66 142 1459
spec 2815 17 2816
subst 2814 161 1316 2817 1459
* 5 2237
= 1 2813
* 2237 5
* 2579 17
= 2822 1
* 127 1989
* 142 1311
= 2825 1
* 2537 142
* 1316 1
* 17 1073
= 2828 2829
* 163 1
* 127 59
= 2831 2832
all 2833
spec 86 5 1459
spec 2834 127 2835
spec 2830 142 2836
* 163 142
= 2809 1966
= 1073 1929
spec 66 127 1459
spec 2840 5 2841
refl 2838
law 2843
subst 2839 163 2537 2842 2844
= 1 2809
* 142 70
= 2807 2847
spec 2441 5 2442
spec 2848 142 2849
subst 2846 2838 2824 2850 2844
subst 2826 2838 2827 2845 2851
subst 2826 2827 2819 2837 2852
* 127 1071
* 142 2646
= 2855 1073
spec 2815 5 2816
refl 2854
law 2858
subst 2856 1071 1989 2857 2859
* 2579 1
* 142 1040
= 2861 2862
spec 2441 142 2442
spec 2863 5 2864
subst 2823 2854 2824 2860 2865
subst 2823 2824 2819 2853 2866
= 2813 2177
spec 2815 127 2816
refl 2811
law 2870
subst 2868 1172 2237 2869 2871
subst 2814 2821 2819 2867 2872
subst 2820 2811 2819 2873 2871
subst 2810 2827 2819 2837 2845
subst 2810 2819 2811 2874 2875
subst 2810 2811 1316 2818 2876
subst 2808 142 208 1459 2877
mp 2792 2806 2878
mp 2790 1459 2879
intro 2880
gen 2881
mp 2787 2789 2882
intro 2883
dne 2884
mp 288 2784 2885
intro 2886
mp 334 1459 2887
intro 2888
gen 2889
mp 1278 1459 2890
intro 2891
dne 2892
intro 2893
intro 2894
gen 2895
gen 2896
gen 2897
mp 1289 2783 2898
intro 2899
* 1172 1
= 2901 161
imp 2902 89
all 2903
imp 2904 89
spec 2903 1 1459
= 2811 1
* 127 70
* 142 163
= 2909 1073
refl 2908
law 2911
subst 2910 70 5 1459 2912
* 1 1321
= 1 2909
= 2909 1
* 127 2177
* 142 2537
= 2918 1
* 1 1140
* 5 1172
= 2921 59
spec 2840 17 2841
refl 2920
law 2924
subst 2922 1140 1321 2923 2925
* 897 17
* 1989 1
* 5 1073
= 2928 2929
spec 86 1 1459
spec 85 127 2931
spec 2930 17 2932
* 330 17
* 1071 127
= 2935 897
spec 2840 1 2841
refl 2934
law 2938
subst 2936 330 897 2937 2939
= 1 2935
spec 2437 17 2443
subst 2941 2934 2917 2942 2939
subst 2919 2934 2927 2940 2943
subst 2919 2927 2920 2933 2944
subst 2919 2920 2914 2926 2945
subst 2910 70 2177 2387 2912
subst 2916 2917 2914 2946 2947
subst 2915 2908 2914 2948 2912
* 1321 1
= 2821 1
* 17 897
= 2824 1
* 2177 127
* 2537 1
* 5 330
= 2955 2956
spec 85 17 2931
spec 2957 127 2958
* 70 127
= 2838 1929
refl 2960
law 2962
subst 2961 70 2177 2387 2963
= 1 2838
all 2437
spec 86 17 1459
spec 2966 1 2967
spec 2833 127 2968
subst 2965 2960 2952 2969 2963
subst 2953 2960 2954 2964 2970
subst 2953 2954 2914 2959 2971
* 17 330
= 2854 330
refl 2973
law 2975
subst 2974 330 897 2937 2976
* 2237 1
* 127 1073
= 2978 2979
spec 2966 127 2967
spec 2980 1 2981
subst 2951 2973 2952 2977 2982
subst 2951 2952 2914 2972 2983
= 2811 64
refl 1275
law 2986
subst 2985 1140 1321 2923 2987
subst 2907 2950 2914 2984 2988
subst 2907 2914 2908 2949 2989
subst 2907 2908 163 2913 2990
mp 1276 2906 2991
intro 2992
mp 2905 1459 2993
intro 2994
gen 2995
mp 290 1459 2996
intro 2997
dne 2998
intro 2999
gen 3000
gen 3001
gen 3002
mp 1283 2900 3003
intro 3004
= 25 17
imp 3006 89
all 3007
imp 3008 89
= 128 127
imp 3010 89
all 3011
imp 3012 89
imp 1111 990
all 3014
imp 3015 89
imp 258 3016
imp 3017 89
imp 3018 89
imp 989 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3013 3024
= 25 142
imp 3026 89
all 3027
imp 3028 89
imp 3029 1268
all 3030
spec 1271 5 1459
spec 3031 5 3032
spec 3025 1 3033
spec 107 5 1459
mp 3009 3034 3035
gen 3036
gen 3037
mp 1274 3005 3038
intro 3039
= 25 394
imp 3041 89
all 3042
imp 3043 89
imp 3044 1268
all 3045
all 3046
imp 1271 3047
all 3048
= 25 0
imp 3050 89
all 3051
imp 3052 89
imp 3053 1268
all 3054
all 3055
ind 1271
imp 510 914
all 3058
imp 3059 89
imp 92 3060
imp 3061 89
imp 3062 89
imp 258 3063
imp 3064 89
spec 1266 1 1459
= 70 17
imp 3067 89
all 3068
imp 3069 89
imp 510 510
imp 258 3071
all 3072
imp 3073 89
imp 3070 3074
imp 3075 89
imp 3076 89
imp 291 3077
imp 3078 89
spec 912 5 1459
mp 3053 3080 1459
subst 515 5 0 3081 2760
spec 922 1 1459
subst 3079 0 5 3082 3083
mp 3065 3066 3084
intro 3085
intro 3086
gen 3087
gen 3088
mp 3056 3057 3089
imp 944 261
= 951 17
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
imp 929 3096
imp 3097 89
imp 950 3098
imp 3099 89
imp 3091 3100
imp 3101 89
imp 3102 89
all 3103
spec 984 1 1459
spec 983 5 3105
imp 1255 89
all 3107
imp 3108 89
imp 1128 89
all 3110
= 8 142
imp 3112 89
all 3113
imp 3114 89
= 25 580
imp 3116 89
all 3117
imp 3118 89
imp 3119 1268
= 25 714
imp 3121 89
all 3122
imp 3123 89
imp 3124 1268
all 3125
spec 3126 1 1459
spec 3120 17 3127
= 7 434
imp 3129 89
all 3130
imp 3131 89
spec 247 1 1459
spec 246 127 3133
= 128 434
imp 3135 89
all 3136
imp 3137 89
= 143 5
imp 3139 89
all 3140
imp 3141 89
imp 3142 201
imp 1235 3143
= 480 17
imp 3145 89
all 3146
imp 3147 89
= 480 5
imp 3149 89
all 3150
imp 3151 89
imp 123 3152
imp 3148 3153
all 3154
spec 140 208 1459
spec 3155 17 3156
spec 3144 394 3157
mp 3099 1459 1459
intro 3159
intro 3160
mp 3101 1459 3161
intro 3162
dne 3163
= 0 17
imp 3165 89
= 2 127
imp 3167 89
all 3168
imp 3169 89
= 0 1
imp 3171 89
imp 3172 302
imp 112 3173
spec 225 0 1459
spec 3174 17 3175
spec 112 17 1459
mp 3170 3176 3177
refl 0
law 3179
subst 206 0 17 1459 3180
mp 944 1459 3181
intro 3182
mp 3166 3178 3183
mp 950 3164 3184
mp 929 1459 1459
intro 3186
intro 3187
mp 3097 3185 3188
intro 3189
dne 3190
mp 929 3158 3191
mp 3138 3192 1459
mp 3132 3134 3193
mp 3115 3128 3194
imp 1301 1112
all 3196
imp 3197 89
imp 989 3198
imp 3199 89
imp 3200 89
imp 1111 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
spec 3204 1 1459
= 17 127
imp 2699 3208
= 298 580
imp 3210 89
all 3211
imp 3212 89
+ 1040 127
= 3214 142
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
imp 1171 3219
imp 3220 89
imp 3213 3221
imp 3222 89
imp 3209 3223
imp 3224 89
imp 1301 258
imp 989 3226
all 3227
imp 3228 89
imp 1111 3229
imp 3230 89
imp 3231 89
imp 510 3232
imp 3233 89
imp 3234 3203
imp 3225 3235
= 5 142
imp 2703 3237
= 298 714
imp 3239 89
all 3240
imp 3241 89
+ 2009 17
= 3243 580
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 1412 3248
imp 3249 89
imp 3242 3250
imp 3251 89
imp 3238 3252
imp 3253 89
imp 1476 258
imp 510 3255
all 3256
imp 3257 89
imp 1301 3258
imp 3259 89
imp 3260 89
imp 258 3261
imp 3262 89
imp 1476 3226
all 3264
imp 3265 89
imp 1111 3266
imp 3267 89
imp 3268 89
imp 1301 3269
imp 3270 89
imp 3263 3271
imp 3254 3272
all 3273
= 714 0
imp 3275 1226
= 298 798
imp 3277 89
all 3278
imp 3279 89
+ 2030 17
= 3281 127
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
imp 849 3286
imp 3287 89
imp 3280 3288
imp 3289 89
imp 3276 3290
imp 3291 89
imp 1661 258
imp 510 3293
all 3294
imp 3295 89
imp 1476 3296
imp 3297 89
imp 3298 89
imp 258 3299
imp 3300 89
imp 1661 999
all 3302
imp 3303 89
imp 510 3304
imp 3305 89
imp 3306 89
imp 1476 3307
imp 3308 89
imp 3301 3309
imp 3292 3310
all 3311
all 3312
spec 1260 127 1459
spec 3313 17 3314
spec 3274 5 3315
spec 3236 1 3316
mp 1247 3317 1459
mp 1128 3318 1459
mp 1255 3207 3319
intro 3320
mp 3206 1459 3321
intro 3322
gen 3323
mp 3111 3195 3324
intro 3325
dne 3326
mp 3109 1459 3327
intro 3328
gen 3329
mp 3104 3106 3330
intro 3331
dne 3332
mp 1268 1459 3333
intro 3334
subst 3079 0 5 2761 3083
mp 3065 3066 3336
intro 3337
mp 1268 1459 3338
intro 3339
mp 293 3335 3340
intro 3341
dne 3342
intro 3343
gen 3344
gen 3345
intro 3346
gen 3347
mp 3049 3090 3348
mp 1272 3040 3349
intro 3350
imp 1111 3226
all 3352
imp 3353 89
imp 1111 3354
imp 3355 89
imp 3356 89
imp 989 3357
imp 3358 89
imp 3359 3203
imp 1301 990
all 3361
imp 3362 89
imp 258 3363
imp 3364 89
imp 3365 89
imp 1111 3366
imp 3367 89
imp 510 3226
all 3369
imp 3370 89
imp 1111 3371
imp 3372 89
imp 3373 89
imp 258 3374
imp 3375 89
imp 3368 3376
all 3377
spec 1010 17 1459
spec 3378 127 3379
spec 3360 1 3380
+ 142 1040
= 1049 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
+ 142 2655
+ 580 2009
= 3390 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3234 3359
imp 3398 3399
* 798 5
+ 580 3401
+ 127 2030
= 3402 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 1111 3255
all 3411
imp 3412 89
imp 1301 3413
imp 3414 89
imp 3415 89
imp 989 3416
imp 3417 89
imp 3418 3263
imp 3410 3419
all 3420
* 850 5
+ 142 3422
* 850 1
+ 127 3424
= 3423 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 989 3293
all 3433
imp 3434 89
imp 1476 3435
imp 3436 89
imp 3437 89
imp 510 3438
imp 3439 89
imp 3440 3301
imp 3432 3441
all 3442
all 3443
spec 1133 127 1459
spec 3444 5 3445
spec 3421 17 3446
spec 3400 1 3447
imp 2699 945
+ 1040 5
= 3450 142
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 1181 3455
imp 3456 89
imp 3213 3457
imp 3458 89
imp 3449 3459
imp 3460 89
+ 17 2655
= 3462 3391
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3461 3469
imp 292 2139
= 969 580
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 317 3476
imp 3477 89
imp 443 3478
imp 3479 89
imp 3471 3480
imp 3481 89
+ 714 330
= 1026 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3482 3490
all 3491
spec 1223 17 1459
spec 3492 127 3493
spec 3470 5 3494
mp 1247 3495 1459
mp 3389 3448 3496
mp 1128 3497 1459
mp 1120 3381 3498
intro 3499
intro 3500
gen 3501
gen 3502
gen 3503
gen 3504
mp 1261 3351 3505
intro 3506
imp 944 206
+ 163 1
= 3509 142
imp 3510 89
imp 1139 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 950 3516
imp 3517 89
imp 3508 3518
imp 3519 89
imp 3520 89
all 3521
= 930 580
imp 3523 89
imp 929 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 443 3529
imp 3530 89
imp 1158 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
spec 1166 17 1459
spec 3536 5 3537
+ 580 1073
= 1072 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
spec 3544 1 1459
+ 5 70
* 17 0
+ 127 3549
= 3548 3550
spec 1215 0 1459
= 1026 1
+ 163 17
= 3554 1
* 127 0
+ 142 3556
= 1 3557
= 3557 1
+ 127 0
add0 127
law 3561
= 3557 143
mul0 17
law 3564
refl 3550
law 3566
subst 3563 3549 0 3565 3567
subst 3559 3560 127 3562 3568
subst 3558 3550 127 3569 3567
= 5 127
imp 944 3571
= 184 127
imp 3573 89
all 3574
imp 3575 89
+ 330 17
= 3577 142
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
imp 3576 3582
imp 3583 89
imp 950 3584
imp 3585 89
imp 3572 3586
imp 3587 89
imp 1225 292
= 162 580
imp 3590 89
imp 1181 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 1231 3596
imp 3597 89
imp 3589 3598
imp 3599 89
imp 1225 2139
+ 1073 5
= 3602 580
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 1139 3607
imp 3608 89
imp 1231 3609
imp 3610 89
imp 3601 3611
imp 3612 89
imp 3613 3510
imp 3600 3614
imp 2699 292
= 7 714
imp 3617 89
all 3618
imp 3619 89
+ 2646 1
= 3621 714
imp 3622 89
imp 3620 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3213 3628
imp 3629 89
imp 3616 3630
imp 3631 89
imp 2699 1464
= 3450 714
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 1181 3638
imp 3639 89
imp 3213 3640
imp 3641 89
imp 3633 3642
imp 3643 89
imp 3644 1183
imp 3632 3645
all 3646
= 1141 798
imp 3648 89
imp 1139 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 950 3654
imp 3655 89
imp 1135 3656
imp 3657 89
imp 944 1477
= 951 798
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
imp 929 3664
imp 3665 89
imp 950 3666
imp 3667 89
imp 3659 3668
imp 3669 89
= 930 714
imp 3670 3671
imp 3658 3672
all 3673
all 3674
spec 1211 127 1459
spec 3675 17 3676
spec 3647 1 3677
spec 3615 5 3678
mp 3520 3679 1459
mp 3588 3680 1459
subst 3555 127 3550 3570 3681
+ 2177 5
= 1 3554
= 3554 42
refl 969
law 3686
subst 3685 70 2177 2387 3687
subst 3684 969 3683 3688 3687
+ 5 2177
= 25 42
spec 15 5 1459
spec 3691 2177 3692
= 1026 25
refl 3548
law 3695
subst 3694 70 2177 2387 3696
subst 3553 3690 3683 3693 3697
subst 3553 3683 969 3689 3698
subst 3553 969 3550 3682 3699
mp 3551 3552 3700
intro 3701
mp 1217 3547 3702
intro 3703
mp 3546 1459 3704
intro 3705
gen 3706
mp 3522 3538 3707
intro 3708
dne 3709
intro 3710
gen 3711
gen 3712
gen 3713
mp 1224 3507 3714
intro 3715
imp 1225 944
+ 1172 1
= 3718 580
imp 3719 89
imp 1181 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 1231 3725
imp 3726 89
imp 3717 3727
imp 3728 89
imp 3613 1145
imp 3729 3730
imp 1231 3731
imp 3644 1186
imp 3632 3733
imp 3213 3734
all 3735
imp 3671 89
imp 929 3737
imp 3738 89
imp 3670 3739
imp 3658 3740
imp 950 3741
all 3742
all 3743
spec 1205 127 1459
spec 3744 17 3745
spec 3736 5 3746
spec 3732 1 3747
mp 950 3748 3184
mp 1152 3749 1459
mp 962 3750 1459
mp 931 1459 1459
intro 3752
intro 3753
mp 933 3751 3754
intro 3755
dne 3756
mp 931 1459 3757
intro 3758
+ 1140 5
= 3760 1
mp 946 1459 1459
intro 3762
intro 3763
mp 961 1459 3764
intro 3765
dne 3766
mp 944 3767 1459
spec 3 1 1459
= 3760 13
= 1140 1
* 0 5
spec 49 5 1459
= 1140 2177
subst 3774 17 0 1459 2275
subst 3771 3772 0 3773 3775
refl 930
law 3777
subst 3770 69 0 3776 3778
subst 3761 2 1 3769 3779
subst 3761 1 127 3768 3780
mp 931 1459 3781
intro 3782
mp 1284 3759 3783
intro 3784
dne 3785
intro 3786
intro 3787
gen 3788
gen 3789
gen 3790
gen 3791
mp 1212 3716 3792
intro 3793
mp 1149 1459 1459
intro 3795
intro 3796
mp 1151 1459 3797
intro 3798
dne 3799
mp 950 3800 1459
= 3760 142
imp 3802 89
imp 1235 3803
imp 3804 89
= 1236 580
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 1235 3810
imp 3811 89
imp 1171 3807
imp 3813 89
+ 2812 1
= 3815 714
imp 3816 89
imp 3620 3817
imp 3818 89
= 127 1
imp 1226 89
imp 3820 3821
= 184 580
imp 3823 89
all 3824
imp 3825 89
+ 1172 5
= 3827 580
imp 3828 89
imp 3826 3829
imp 3830 89
= 480 714
imp 3832 89
all 3833
imp 3834 89
+ 2812 17
= 3836 714
imp 3837 89
imp 3835 3838
imp 3839 89
+ 1038 1
= 3841 714
imp 3842 89
imp 3620 3843
imp 3844 89
= 142 5
imp 3846 1189
imp 3847 89
imp 3845 3848
imp 3840 3849
= 435 798
imp 3851 89
all 3852
imp 3853 89
* 714 580
+ 3855 127
= 3856 798
imp 3857 89
imp 3854 3858
imp 3859 89
= 7 798
imp 3861 89
all 3862
imp 3863 89
+ 2655 1
= 3865 798
imp 3866 89
imp 3864 3867
imp 3868 89
= 580 5
imp 3820 89
imp 3870 3871
imp 3872 89
imp 3869 3873
imp 3860 3874
all 3875
= 480 850
imp 3877 89
all 3878
imp 3879 89
* 798 714
+ 3881 17
= 3882 850
imp 3883 89
imp 3880 3884
imp 3885 89
= 7 850
imp 3887 89
all 3888
imp 3889 89
+ 3401 1
= 3891 850
imp 3892 89
imp 3890 3893
imp 3894 89
= 714 5
imp 3896 1189
imp 3897 89
imp 3895 3898
imp 3886 3899
all 3900
all 3901
= 480 1545
imp 3903 89
all 3904
imp 3905 89
* 850 127
+ 3907 17
= 3908 1545
imp 3909 89
imp 3906 3910
imp 3911 89
= 7 1545
imp 3913 89
all 3914
imp 3915 89
+ 3422 1
= 3917 1545
imp 3918 89
imp 3916 3919
imp 3920 89
imp 3921 1191
imp 3912 3922
all 3923
all 3924
all 3925
= 1173 1498
imp 3927 89
imp 1171 3928
imp 3929 89
= 1182 1498
imp 3931 89
imp 1181 3932
imp 3933 89
imp 3934 1191
imp 3930 3935
all 3936
all 3937
all 3938
all 3939
spec 1198 580 1459
spec 3940 142 3941
spec 3926 127 3942
spec 3902 5 3943
spec 3876 1 3944
spec 3850 17 3945
mp 3831 3946 1459
mp 3814 3947 1459
mp 1226 1459 1459
intro 3949
intro 3950
mp 3822 3948 3951
intro 3952
dne 3953
subst 3819 5 17 3954 1459
intro 3955
mp 1171 1459 1459
mp 3806 3957 1459
intro 3958
mp 3814 3956 3959
mp 1177 1459 3960
intro 3961
gen 3962
mp 3808 1459 3963
intro 3964
dne 3965
intro 3966
mp 3809 1459 1459
intro 3968
intro 3969
mp 3811 1459 3970
intro 3971
dne 3972
mp 3809 3967 3973
intro 3974
mp 1235 1459 1459
intro 3976
intro 3977
mp 3811 1459 3978
intro 3979
dne 3980
mp 1235 3975 3981
intro 3982
imp 1225 3237
imp 1231 3812
imp 3985 89
imp 3984 3986
mp 3985 1459 1459
intro 3988
intro 3989
mp 3987 1459 3990
intro 3991
dne 3992
mp 1231 3993 1459
mp 3812 3983 3994
intro 3995
mp 1142 1459 1459
intro 3997
intro 3998
mp 1144 1459 3999
intro 4000
dne 4001
mp 1142 3996 4002
intro 4003
mp 1139 1459 1459
intro 4005
intro 4006
mp 1144 1459 4007
intro 4008
dne 4009
mp 1139 4004 4010
intro 4011
mp 1145 4012 1459
mp 3805 1459 4013
intro 4014
gen 4015
mp 1147 3801 4016
intro 4017
dne 4018
intro 4019
intro 4020
intro 4021
gen 4022
gen 4023
gen 4024
gen 4025
mp 1206 3794 4026
intro 4027
= 580 208
imp 4029 89
all 4030
spec 924 142 1459
= 298 394
imp 4033 89
all 4034
imp 4035 89
= 298 434
imp 4037 89
all 4038
imp 4039 89
= 435 5
imp 4041 89
all 4042
imp 4043 89
imp 4044 302
imp 4040 4045
imp 123 302
imp 443 4047
all 4048
spec 140 51 1459
spec 4049 183 4050
spec 4046 142 4051
imp 112 768
spec 190 0 1459
spec 4053 17 4054
mp 3170 4055 3177
mp 4036 4052 4056
intro 3957
intro 4058
mp 1176 1459 4059
intro 4060
dne 4061
mp 1171 4057 4062
mp 3213 4032 4063
= 142 17
imp 1187 89
imp 4065 4066
imp 4067 89
= 435 6
imp 4069 89
all 4070
imp 4071 89
* 208 142
+ 4073 127
= 4074 714
imp 4075 89
imp 4072 4076
imp 4077 89
* 208 17
+ 4079 5
= 4080 714
imp 4081 89
imp 188 4082
imp 4083 89
= 128 580
imp 4085 89
all 4086
imp 4087 89
+ 580 1
= 4089 127
imp 4090 89
all 4091
imp 4092 89
+ 714 1
= 4094 5
imp 4095 89
all 4096
imp 4097 89
= 8 714
imp 4099 89
all 4100
imp 4101 89
= 580 1
imp 4102 4103
imp 4098 4104
spec 229 142 1459
spec 4105 17 4106
= 480 183
imp 4108 89
all 4109
imp 4110 89
* 6 127
+ 4112 17
= 4113 798
+ 58 142
= 4115 798
imp 4116 3115
imp 4114 4117
imp 4111 4118
= 435 394
imp 4120 89
all 4121
imp 4122 89
* 183 5
+ 4124 127
= 4125 850
* 183 1
+ 4127 580
= 4128 850
imp 4129 219
imp 4126 4130
imp 4123 4131
all 4132
= 1678 434
imp 4134 89
all 4135
imp 4136 89
* 394 5
+ 4138 142
= 4139 1545
= 606 1545
imp 4141 219
imp 4140 4142
imp 4137 4143
all 4144
all 4145
= 587 1498
= 590 1498
imp 4148 219
imp 4147 4149
imp 585 4150
all 4151
all 4152
all 4153
= 587 1550
= 590 1550
imp 4156 219
imp 4155 4157
imp 585 4158
all 4159
all 4160
all 4161
all 4162
spec 599 714 1459
spec 4163 1 4164
spec 4154 5 4165
spec 4146 127 4166
spec 4133 17 4167
spec 4119 142 4168
mp 188 4169 1459
mp 4081 4170 1459
mp 4075 4171 1459
mp 4093 4107 4172
= 1678 183
imp 4174 89
all 4175
imp 4176 89
* 6 580
+ 4178 142
= 4179 798
+ 58 17
= 4181 798
imp 4182 4102
imp 4180 4183
imp 4177 4184
+ 793 1
= 4186 394
imp 4187 89
all 4188
imp 4189 89
+ 4124 580
= 4191 850
+ 4127 127
= 4193 850
imp 4194 219
imp 4192 4195
imp 4190 4196
all 4197
+ 1570 1
= 4199 434
imp 4200 89
all 4201
imp 4202 89
+ 4138 714
= 4204 1545
imp 4205 4142
imp 4203 4206
all 4207
all 4208
spec 4154 127 4165
spec 4209 5 4210
spec 4198 142 4211
spec 4185 17 4212
mp 4072 4213 1459
mp 4075 4214 1459
mp 4081 4215 1459
mp 4088 4173 4216
mp 4065 1459 4217
+ 4073 5
= 4074 4219
+ 1 142
= 4221 42
imp 4222 4065
+ 1 580
= 4224 13
imp 4225 3870
all 4226
spec 46 127 1459
spec 4227 5 4228
spec 4223 4073 4229
= 4179 1
= 4113 4181
refl 142
law 4233
subst 1464 142 17 4217 4234
refl 4080
law 4236
subst 4232 17 142 4235 4237
= 1 4113
subst 4239 4080 714 1459 4237
subst 1463 4080 4219 4238 4240
subst 4231 714 4219 4241 1459
mp 4220 4230 4242
mp 1187 4218 4243
intro 4244
intro 4245
mp 4081 1459 1459
intro 4247
intro 4248
mp 4083 1459 4249
intro 4250
dne 4251
mp 4081 4246 4252
intro 4253
mp 188 1459 1459
intro 4255
intro 4256
mp 4083 1459 4257
intro 4258
dne 4259
mp 188 4254 4260
intro 4261
+ 897 17
= 4263 798
imp 4264 89
imp 3152 4265
imp 4266 89
subst 4267 580 208 1459 1459
mp 4084 4262 4268
intro 4269
mp 4075 1459 1459
intro 4271
intro 4272
mp 4077 1459 4273
intro 4274
dne 4275
mp 4075 4270 4276
intro 4277
mp 4072 1459 1459
intro 4279
intro 4280
mp 4077 1459 4281
intro 4282
dne 4283
mp 4072 4278 4284
intro 4285
= 1678 5
imp 4287 89
all 4288
imp 4289 89
+ 1966 142
= 4291 798
imp 4292 89
imp 4290 4293
imp 4294 89
subst 4295 580 208 1459 1459
mp 4078 4286 4296
mp 4068 1459 4297
intro 4298
gen 4299
mp 4031 4064 4300
intro 4301
dne 4302
intro 4303
intro 4304
gen 4305
gen 4306
gen 4307
gen 4308
gen 4309
gen 4310
mp 1199 4028 4311
intro 4312
= 930 142
imp 4314 89
imp 929 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 302 4323
spec 942 5 1459
spec 4324 1 4325
spec 3174 1 3175
spec 112 1 1459
mp 112 4327 4328
subst 206 0 1 1459 3180
mp 206 1459 4330
intro 4331
mp 3172 4329 4332
mp 302 4326 4333
imp 3522 89
imp 1225 206
imp 1186 89
all 4337
imp 4338 89
imp 1231 4339
imp 4340 89
imp 4336 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
spec 4344 5 1459
imp 1145 3729
imp 1186 3632
all 4349
imp 3739 3658
all 4351
all 4352
spec 1156 127 1459
spec 4353 17 4354
spec 4350 5 4355
spec 4348 1 4356
mp 934 4357 1459
mp 1152 4347 4358
intro 4359
mp 4346 1459 4360
intro 4361
gen 4362
mp 936 1459 4363
intro 4364
dne 4365
mp 4335 1459 4366
intro 4367
gen 4368
mp 939 4334 4369
intro 4370
dne 4371
mp 1165 1459 4372
intro 4373
= 0 0
imp 206 4375
* 5 0
+ 4377 1
= 4378 17
imp 4379 89
imp 317 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 302 4385
imp 4386 89
imp 4376 4387
imp 4388 89
spec 1163 0 1459
intro 3180
mp 4376 1459 4391
imp 302 3172
spec 204 0 1459
spec 4393 1 4394
mp 302 4395 1459
subst 261 1 0 1459 1790
mp 3171 4396 4397
intro 4398
dne 4399
intro 4400
mp 4386 4392 4401
intro 4402
mp 4389 4390 4403
intro 4404
mp 1165 1459 4405
intro 4406
mp 207 4374 4407
intro 4408
dne 4409
gen 4410
gen 4411
mp 1167 4313 4412
intro 4413
spec 4393 17 4394
= 298 183
imp 4416 89
all 4417
imp 4418 89
imp 201 302
imp 4419 4420
spec 4049 208 4050
spec 4421 17 4422
spec 4053 1 4054
mp 112 4424 4328
mp 768 4423 4425
mp 933 1459 3188
intro 4427
dne 4428
mp 929 4426 4429
mp 950 4415 4430
refl 17
law 4432
subst 945 17 0 1459 4433
mp 3165 4431 4434
intro 4435
dne 4436
intro 4437
mp 1135 1459 4438
spec 1146 1 1459
mp 934 4440 1459
intro 4441
intro 4442
mp 1149 4439 4443
intro 4444
intro 4445
gen 4446
gen 4447
gen 4448
gen 4449
mp 1157 4414 4450
intro 4451
+ 127 69
+ 0 70
= 4453 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
spec 1036 1 1459
spec 1035 5 4462
+ 142 69
= 4464 4454
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
+ 142 70
= 4453 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
+ 142 163
+ 580 330
= 4480 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
+ 580 163
+ 17 330
= 4489 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
= 4480 4490
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
imp 4497 4504
imp 4488 4505
+ 580 1071
= 4507 1083
imp 4508 89
all 4509
imp 4510 89
imp 4511 89
all 4512
imp 4513 89
= 4507 1074
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 1081 4521
imp 4514 4522
all 4523
spec 1069 1 1459
spec 1068 5 4525
spec 4524 17 4526
spec 4506 0 4527
+ 127 70
= 4464 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
all 4534
imp 4535 89
= 1026 4481
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
all 4541
imp 4542 89
imp 4497 4543
spec 1093 1 1459
spec 1092 17 4545
spec 4544 5 4546
= 70 580
imp 4548 89
all 4549
imp 4550 89
+ 580 2655
+ 17 2009
= 4552 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 4497
imp 4551 4561
= 330 714
imp 4563 89
all 4564
imp 4565 89
+ 127 3401
+ 17 2030
= 4567 4568
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 1081
imp 4566 4576
all 4577
spec 1103 1 1459
spec 1102 127 4579
spec 4578 17 4580
spec 4562 5 4581
mp 1117 1459 1459
intro 4583
intro 4584
mp 1119 1459 4585
intro 4586
dne 4587
mp 989 1459 1459
intro 4589
intro 4590
mp 1116 4588 4591
intro 4592
dne 4593
mp 989 4582 4594
mp 1048 4595 1459
mp 4536 4547 4596
mp 4479 4528 4597
spec 1106 1 1459
spec 1105 17 4599
mp 510 1459 1459
intro 4601
intro 4602
mp 1119 1459 4603
intro 4604
dne 4605
mp 510 4600 4606
mp 4471 4598 4607
mp 4461 4463 4608
mp 258 1459 4609
mp 989 1459 4594
imp 1301 510
imp 1111 4612
all 4613
imp 4614 89
imp 4551 4615
imp 4616 89
imp 4617 89
imp 2401 4618
mp 4617 1459 1459
intro 4620
intro 4621
mp 4619 1459 4622
intro 4623
dne 4624
mp 4614 1459 1459
intro 4626
intro 4627
mp 4616 4625 4628
intro 4629
dne 4630
spec 4613 1 4631
+ 580 69
= 4633 4454
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
all 4638
imp 4639 89
spec 1035 127 4462
= 4633 4472
imp 4642 89
all 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
+ 714 163
= 4649 4481
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
= 4649 4490
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4497 4663
imp 4656 4664
+ 798 1071
= 4666 1083
imp 4667 89
all 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
= 4666 1074
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 1081 4680
imp 4673 4681
all 4682
spec 1068 127 4525
spec 4683 17 4684
spec 4665 0 4685
+ 580 70
= 4464 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
spec 4544 127 4546
= 70 714
imp 4696 89
all 4697
imp 4698 89
= 3402 4568
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 4497
imp 4699 4707
= 330 798
imp 4709 89
all 4710
imp 4711 89
+ 127 3422
+ 17 3424
= 4713 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 1081
imp 4712 4722
all 4723
spec 1102 142 4579
spec 4724 17 4725
spec 4708 127 4726
mp 1111 4727 1459
+ 142 2009
= 4552 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
+ 714 3401
= 4737 4568
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
+ 17 3401
+ 714 2030
= 4745 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4744 4753
+ 17 3422
= 4755 3425
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4721 4762
all 4763
spec 1093 142 1459
spec 4764 127 4765
spec 4754 17 4766
mp 4736 4767 1459
mp 3398 4728 4768
mp 4694 4695 4769
mp 4648 4686 4770
mp 510 4600 1459
mp 4471 4771 4772
mp 4640 4641 4773
mp 989 4632 4774
mp 1111 4775 1459
intro 4776
intro 4777
gen 4778
mp 1122 4611 4779
intro 4780
mp 1125 4610 4781
intro 4782
intro 4783
intro 4784
gen 4785
gen 4786
gen 4787
gen 4788
mp 1134 4452 4789
intro 4790
+ 0 1073
= 1072 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
+ 17 3556
= 4800 1027
imp 4801 89
all 4802
imp 4803 89
spec 4797 0 1459
+ 5 3549
= 4806 4454
spec 4802 1 1459
= 4800 1
= 163 1
+ 0 163
= 1 4811
= 4811 1
+ 0 2177
spec 3 2177 1459
= 4811 2
refl 4454
law 4817
subst 4816 70 2177 2387 4818
subst 4813 4814 2177 4815 4819
subst 4812 4454 2177 4820 4818
subst 4810 2177 4454 4821 2387
subst 2386 70 5 1459 2389
subst 1188 70 4454 4822 4823
+ 5 0
add0 5
law 4826
= 4800 25
refl 4806
law 4829
subst 4828 3549 0 3565 4830
subst 4809 4825 5 4827 4831
subst 4809 5 4454 4824 4832
mp 4807 4808 4833
intro 4834
mp 4804 4805 4835
intro 4836
mp 4799 1459 4837
intro 4838
gen 4839
mp 290 1459 4840
intro 4841
dne 4842
intro 4843
gen 4844
gen 4845
mp 1107 4791 4846
intro 4847
+ 127 2009
= 3390 4849
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
+ 142 2030
= 3402 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
+ 714 3422
+ 580 3424
= 4865 4866
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
* 798 1140
+ 580 4874
= 4875 4857
imp 4876 89
all 4877
imp 4878 89
spec 4871 69 1459
* 714 69
+ 142 4881
* 714 70
+ 127 4883
= 4882 4884
spec 4877 70 1459
= 4875 1
* 2653 5
+ 142 4888
* 798 127
* 4890 17
+ 580 4891
= 4892 1
+ 580 2653
= 4894 1
= 3390 1
+ 127 2654
* 4890 5
+ 142 4898
= 4899 1
* 17 714
* 1 4901
+ 4902 127
* 798 163
+ 142 4904
= 1 4905
= 4905 1
+ 127 4902
= 143 4221
spec 15 127 1459
spec 4909 4902 4910
= 4905 143
= 4904 1
* 714 2177
* 798 2537
= 4915 1
* 1 2653
* 5 4890
= 4918 59
* 1 798
= 2030 4920
spec 66 714 1459
spec 4921 17 4922
refl 4917
law 4924
subst 4919 2653 4901 4923 4925
* 1 714
* 4927 17
* 799 1
* 5 2030
= 4929 4930
spec 85 714 2931
spec 4931 17 4932
* 2009 17
* 3401 127
= 4935 897
spec 4921 1 4922
refl 4934
law 4938
subst 4936 2009 4927 4937 4939
= 1 4935
* 3401 1
* 798 59
= 4942 4943
* 3422 1
* 850 59
= 4945 4946
all 4947
spec 86 714 1459
spec 4948 1 4949
spec 4944 17 4950
subst 4941 4934 4914 4951 4939
subst 4916 4934 4928 4940 4952
subst 4916 4928 4917 4933 4953
subst 4916 4917 4902 4926 4954
= 4904 2030
refl 4883
law 4957
subst 4956 70 2177 2387 4958
subst 4913 4914 4902 4955 4959
refl 4884
law 4961
subst 4912 4883 4902 4960 4962
subst 4907 4908 4903 4911 4963
subst 4906 4884 4903 4964 4962
= 4899 143
= 4898 1
* 4901 1
* 127 798
* 4969 5
= 4970 1
* 17 4927
* 127 799
= 4973 1
* 2177 714
spec 2957 714 2958
* 70 714
* 163 798
= 4978 4920
refl 4977
law 4980
subst 4979 70 2177 2387 4981
= 1 4978
spec 2833 714 2968
subst 4983 4977 4972 4984 4981
subst 4974 4977 4975 4982 4985
subst 4974 4975 4902 4976 4986
* 17 2009
* 127 3401
= 4989 330
refl 4988
law 4991
subst 4990 2009 4927 4937 4992
* 4969 1
* 127 2030
= 4994 4995
spec 2966 714 2967
spec 4996 1 4997
subst 4971 4988 4972 4993 4998
subst 4971 4972 4902 4987 4999
= 4898 64
refl 2654
law 5002
subst 5001 2653 4901 4923 5003
subst 4967 4968 4902 5000 5004
refl 4897
law 5006
subst 4966 2654 4902 5005 5007
subst 4900 4908 4903 4911 5008
subst 4900 4903 4884 4965 5009
+ 142 64
= 3390 5011
= 1 4890
refl 2653
law 5014
subst 5013 2653 580 1459 5015
refl 1041
law 5017
subst 5012 580 2653 5016 5018
subst 4896 4897 4884 5010 5019
subst 4895 1041 4884 5020 1459
+ 580 2177
= 4892 5022
refl 4889
law 5024
subst 5023 2653 580 1459 5025
subst 4893 1039 4884 5021 5026
* 5 4901
+ 5028 142
= 1 4892
+ 142 5028
= 4089 4224
spec 15 142 1459
spec 5032 5028 5033
= 4892 4089
= 4891 1
* 4901 5
* 4969 17
= 5038 1
* 17 715
* 17 798
* 127 5041
= 5042 1
* 2265 714
= 2950 2973
spec 2834 17 2835
spec 5045 714 5046
* 69 714
* 1140 798
= 5049 4920
refl 5048
law 5051
subst 5050 69 2265 2268 5052
= 1 5049
= 1275 2908
spec 2966 5 2967
spec 5055 714 5056
subst 5054 5048 5040 5057 5052
subst 5043 5048 5044 5053 5058
subst 5043 5044 5028 5047 5059
* 17 2655
* 798 17
* 127 5062
= 5063 330
spec 4921 5 4922
refl 5061
law 5066
subst 5064 2655 715 5065 5067
spec 4996 5 4997
subst 5039 5061 5040 5068 5069
subst 5039 5040 5028 5060 5070
= 4891 2177
refl 4888
law 5073
subst 5072 2653 4901 4923 5074
subst 5036 5037 5028 5071 5075
subst 5035 4888 5028 5076 5025
subst 4893 5031 5029 5034 5077
subst 5030 4889 5029 5078 5025
= 4875 4089
= 4874 1
* 714 2265
* 798 1321
= 5083 1
* 5 2653
* 17 4890
= 5086 70
refl 5085
law 5088
subst 5087 2653 4901 4923 5089
* 715 17
* 5041 1
* 17 2030
= 5092 5093
spec 2834 714 2835
spec 5094 17 5095
* 2655 17
* 5062 127
= 5098 897
refl 5097
law 5100
subst 5099 2655 715 5065 5101
= 1 5098
* 5062 1
* 798 70
= 5104 5105
spec 4948 5 4949
spec 5106 17 5107
subst 5103 5097 5082 5108 5101
subst 5084 5097 5091 5102 5109
subst 5084 5091 5085 5096 5110
subst 5084 5085 5028 5090 5111
= 4874 2030
refl 4881
law 5114
subst 5113 69 2265 2268 5115
subst 5081 5082 5028 5112 5116
refl 4882
law 5118
subst 5080 4881 5028 5117 5119
subst 4887 5031 5029 5034 5120
subst 4887 5029 4889 5079 5121
subst 4887 4889 4884 5027 5122
mp 4885 4886 5123
intro 5124
mp 4879 4880 5125
intro 5126
mp 4873 1459 5127
intro 5128
gen 5129
mp 1044 1459 5130
intro 5131
dne 5132
mp 4864 1459 5133
intro 5134
gen 5135
mp 1047 1459 5136
intro 5137
dne 5138
mp 4856 1459 5139
intro 5140
gen 5141
mp 1097 1459 5142
intro 5143
dne 5144
intro 5145
intro 5146
gen 5147
gen 5148
gen 5149
gen 5150
mp 1104 4848 5151
intro 5152
spec 3396 1 1459
= 1074 1072
spec 3384 5 1459
+ 142 2646
= 1 5157
refl 1072
law 5159
subst 5158 1072 1074 1459 5160
mp 5155 5156 5161
intro 5162
mp 3386 5154 5163
intro 5164
mp 3398 1459 5165
intro 5166
gen 5167
mp 1077 1459 5168
intro 5169
dne 5170
mp 3389 1459 5171
intro 5172
gen 5173
mp 1080 1459 5174
intro 5175
dne 5176
intro 5177
gen 5178
gen 5179
gen 5180
mp 1094 5153 5181
intro 5182
= 4552 4849
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
= 4737 4857
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
+ 798 3422
= 5198 4866
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
* 1545 5
+ 850 5206
* 1545 1
+ 714 5208
= 5207 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
* 850 148
+ 798 5217
= 5218 4866
imp 5219 89
all 5220
imp 5221 89
spec 5214 150 1459
* 798 150
+ 714 5224
* 798 25
+ 142 5226
= 5225 5227
spec 5220 25 1459
= 5218 1
+ 714 4890
+ 5231 3401
* 850 142
+ 798 5233
* 850 17
+ 5234 5235
= 5236 1
+ 580 5062
+ 5238 3401
+ 714 3907
+ 5240 5235
= 5241 1
+ 3402 5062
+ 714 5235
+ 5244 3907
= 5245 1
+ 4857 5062
+ 580 3422
+ 5248 3907
= 5249 1
+ 5041 142
+ 4920 5251
* 850 150
+ 580 5253
= 1 5254
= 5254 1
+ 4920 5041
+ 142 5257
* 127 850
+ 851 5259
+ 580 5260
= 5261 1
+ 142 5041
+ 4920 5263
+ 580 5259
+ 851 5265
+ 851 1
= 5266 5267
spec 5032 5041 5033
refl 5264
law 5270
subst 5268 5263 5251 5269 5271
+ 580 5267
+ 851 4089
= 5273 5274
+ 714 8
+ 5 4094
= 5276 5277
all 5278
spec 34 142 1459
spec 5279 4920 5280
spec 5275 5041 5281
subst 5262 5264 5252 5272 5282
= 5254 4089
= 5253 1
* 798 42
+ 5 127
* 850 5287
= 5288 1
+ 2030 5062
+ 3422 3907
= 5291 1
+ 4920 5062
+ 851 3907
= 5294 5267
* 1 850
= 3424 5296
spec 66 798 1459
spec 5297 17 5298
refl 5293
law 5300
subst 5295 5062 5041 5299 5301
+ 1 3907
= 5291 5303
spec 5297 1 5298
refl 5290
law 5306
subst 5304 2030 4920 5305 5307
subst 5292 5293 5257 5302 5308
* 850 8
+ 3422 3424
= 5310 5311
* 1545 8
+ 5206 5208
= 5313 5314
all 5315
spec 74 798 1459
spec 5316 1 5317
spec 5312 17 5318
subst 5289 5290 5257 5309 5319
= 5253 3424
+ 1 127
= 128 5322
spec 15 17 1459
spec 5323 1 5324
refl 5226
law 5326
subst 5321 25 42 5325 5327
subst 5285 5286 5257 5320 5328
refl 5227
law 5330
subst 5284 5226 5257 5329 5331
subst 5256 5258 5252 5283 5332
subst 5255 5227 5252 5333 5331
+ 4920 142
+ 5335 5041
+ 851 580
+ 5337 5259
= 5338 1
+ 5337 1
= 5340 5274
* 17 1545
+ 5342 5
+ 5343 1
+ 5342 8
= 5344 5345
all 5346
spec 23 4920 1459
spec 5347 142 5348
spec 5341 5041 5349
subst 5339 5264 5252 5272 5350
+ 5335 5062
+ 5337 3907
= 5353 5340
refl 5352
law 5355
subst 5354 5062 5041 5299 5356
= 5249 5303
= 5248 1
+ 142 4920
spec 5032 4920 5033
= 5248 4089
refl 4857
law 5363
subst 5362 2030 4920 5305 5364
subst 5359 5360 5335 5361 5365
refl 5247
law 5367
subst 5358 4857 5335 5366 5368
subst 5250 5352 5336 5357 5369
subst 5250 5336 5252 5351 5370
subst 5250 5252 5227 5334 5371
= 5245 5303
refl 5243
law 5374
subst 5373 3402 4857 1459 5375
subst 5246 5247 5227 5372 5376
+ 5041 580
+ 799 5378
= 1 5245
+ 799 580
+ 5381 5041
* 17 850
+ 5383 714
+ 5384 5259
= 5385 1
+ 580 5041
+ 799 5387
+ 714 5259
+ 5383 5389
+ 5383 1
= 5390 5391
+ 1 714
= 4094 5393
spec 15 580 1459
spec 5394 5041 5395
refl 5388
law 5397
subst 5392 5387 5378 5396 5398
+ 5384 1
+ 5383 4094
= 5400 5401
* 127 1545
+ 5403 5
+ 5404 1
+ 5403 8
= 5405 5406
all 5407
spec 23 799 1459
spec 5408 580 5409
spec 5402 5041 5410
subst 5386 5388 5379 5399 5411
+ 5381 5062
+ 5384 3907
= 5414 5400
refl 5413
law 5416
subst 5415 5062 5041 5299 5417
= 5244 1
+ 580 799
spec 5394 799 5395
= 5244 4094
spec 5297 5 5298
refl 3402
law 5424
subst 5422 3401 799 5423 5425
subst 5419 5420 5381 5421 5426
subst 5373 3402 5381 5427 5375
subst 5246 5413 5382 5418 5428
subst 5246 5382 5379 5412 5429
subst 5380 5243 5379 5430 5375
+ 5378 799
+ 5259 714
+ 5433 5383
= 5434 1
+ 5041 5381
+ 5259 5391
+ 5259 1
+ 5383 5438
= 5437 5439
* 142 1545
+ 5441 8
+ 5441 1
+ 5 5443
= 5442 5444
all 5445
spec 34 5041 1459
spec 5446 799 5447
spec 5440 580 5448
+ 5041 5420
+ 714 5383
+ 5259 5451
= 5452 5438
refl 5450
law 5454
subst 5453 5420 5381 5421 5455
+ 5433 1
+ 5259 4094
= 5457 5458
+ 5441 5
+ 5460 1
= 5461 5442
all 5462
spec 23 5041 1459
spec 5463 580 5464
spec 5459 799 5465
subst 5435 5450 5436 5456 5466
subst 5435 5436 5379 5449 5467
+ 5378 3401
+ 5433 5235
= 5470 5457
refl 5469
law 5472
subst 5471 3401 799 5423 5473
+ 1 5235
= 5241 5475
= 5240 1
= 5240 4094
refl 5238
law 5479
subst 5478 5062 5041 5299 5480
subst 5477 5387 5378 5396 5481
refl 5239
law 5483
subst 5476 5238 5378 5482 5484
subst 5242 5469 5432 5474 5485
subst 5242 5432 5379 5468 5486
subst 5242 5379 5243 5431 5487
subst 5242 5243 5227 5377 5488
= 5236 5475
refl 5232
law 5491
subst 5490 5231 5238 1459 5492
subst 5237 5239 5227 5489 5493
+ 4969 714
+ 799 5495
= 1 5236
+ 5495 799
* 142 850
+ 5499 798
+ 5500 5383
= 5501 1
+ 799 714
+ 4969 5503
+ 5499 5391
+ 5499 1
+ 5383 5506
= 5505 5507
* 580 1545
+ 5509 8
+ 5509 1
+ 5 5511
= 5510 5512
all 5513
spec 34 4969 1459
spec 5514 799 5515
spec 5508 714 5516
+ 714 799
+ 4969 5518
+ 798 5383
+ 5499 5520
= 5521 5506
+ 798 1
+ 1 798
= 5523 5524
spec 15 714 1459
spec 5525 799 5526
refl 5519
law 5528
subst 5522 5518 5503 5527 5529
+ 5500 1
+ 5499 5523
= 5531 5532
+ 5509 5
+ 5534 1
= 5535 5510
all 5536
spec 23 4969 1459
spec 5537 714 5538
spec 5533 799 5539
subst 5502 5519 5504 5530 5540
subst 5502 5504 5496 5517 5541
+ 5495 3401
+ 5500 5235
= 5544 5531
refl 5543
law 5546
subst 5545 3401 799 5423 5547
= 5234 1
+ 714 4969
spec 5525 4969 5526
= 5234 5523
spec 5297 127 5298
refl 5231
law 5554
subst 5552 4890 4969 5553 5555
subst 5549 5550 5495 5551 5556
subst 5490 5231 5495 5557 5492
subst 5237 5543 5498 5548 5558
subst 5237 5498 5496 5542 5559
subst 5497 5232 5496 5560 5492
+ 799 4969
+ 714 5562
+ 5383 5499
+ 798 5564
= 5565 1
+ 799 5550
+ 798 5499
+ 5383 5568
= 5569 5391
refl 5567
law 5571
subst 5570 5550 5495 5551 5572
+ 798 5391
+ 5383 5523
= 5574 5575
+ 850 8
+ 850 1
+ 5 5578
= 5577 5579
all 5580
spec 34 714 1459
spec 5581 799 5582
spec 5576 4969 5583
subst 5566 5567 5496 5573 5584
= 5218 5523
= 5217 1
* 798 5287
+ 17 142
* 850 5589
= 5590 1
+ 3401 4890
+ 5235 5233
= 5593 1
+ 799 4890
+ 5383 5233
= 5596 5391
refl 5595
law 5598
subst 5597 4890 4969 5553 5599
+ 1 5233
= 5593 5601
refl 5592
law 5603
subst 5602 3401 799 5423 5604
subst 5594 5595 5562 5600 5605
* 850 25
+ 5235 3424
= 5607 5608
spec 5316 5 5317
spec 5609 127 5610
subst 5591 5592 5562 5606 5611
= 5217 3424
spec 4909 5 4910
refl 5224
law 5615
subst 5613 150 5287 5614 5616
subst 5587 5588 5562 5612 5617
refl 5225
law 5619
subst 5586 5224 5562 5618 5620
subst 5230 5563 5496 5585 5621
subst 5230 5496 5232 5561 5622
subst 5230 5232 5227 5494 5623
mp 5228 5229 5624
intro 5625
mp 5222 5223 5626
intro 5627
mp 5216 1459 5628
intro 5629
gen 5630
mp 4860 1459 5631
intro 5632
dne 5633
mp 5205 1459 5634
intro 5635
gen 5636
mp 4863 1459 5637
intro 5638
dne 5639
mp 5197 1459 5640
intro 5641
gen 5642
mp 1044 1459 5643
intro 5644
dne 5645
mp 5190 1459 5646
intro 5647
gen 5648
mp 1047 1459 5649
intro 5650
dne 5651
intro 5652
intro 5653
gen 5654
gen 5655
gen 5656
gen 5657
mp 1070 5183 5658
intro 5659
+ 127 161
= 1073 5661
imp 5662 89
all 5663
imp 5664 89
= 1073 161
imp 5666 89
all 5667
imp 5668 89
+ 142 5
= 1040 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 1983
imp 1987 5675
= 2009 18
imp 5677 89
all 5678
imp 5679 89
imp 5680 2017
imp 2022 5681
all 5682
spec 1024 127 1459
spec 5683 17 5684
spec 5676 163 5685
= 163 163
spec 5667 5 1459
refl 163
law 5689
mp 5687 5688 5690
intro 5691
mp 5669 5686 5692
= 330 1026
spec 5663 1 1459
= 1071 1
= 1 5661
refl 1026
law 5698
subst 5697 1026 1027 1459 5699
+ 0 1071
= 1 5701
= 5701 1
+ 0 897
spec 3 897 1459
= 5701 2
refl 1027
law 5707
subst 5706 330 897 2937 5708
subst 5703 5704 897 5705 5709
subst 5702 1027 897 5710 5708
subst 5696 897 1027 5711 2937
subst 5696 1027 1026 5700 5712
mp 5694 5695 5713
intro 5714
mp 5665 5693 5715
mp 1098 1459 5716
intro 5717
gen 5718
mp 1030 1459 5719
intro 5720
dne 5721
mp 334 1459 5722
intro 5723
gen 5724
mp 1033 1459 5725
intro 5726
dne 5727
intro 5728
gen 5729
gen 5730
mp 1037 5660 5731
intro 5732
+ 5 17
= 330 5734
imp 5735 89
all 5736
imp 5737 89
= 1073 18
imp 5739 89
all 5740
imp 5741 89
imp 5742 1445
imp 2187 5743
= 1040 18
imp 5745 89
all 5746
imp 5747 89
imp 5748 1987
imp 2196 5749
all 5750
spec 1019 17 1459
spec 5751 1 5752
spec 5744 5 5753
mp 338 5754 1459
spec 3691 1 3692
subst 1445 8 13 5756 1459
mp 5738 5755 5757
intro 5758
intro 5759
gen 5760
gen 5761
gen 5762
mp 1025 5733 5763
intro 5764
+ 127 17
= 1073 5766
imp 5767 89
all 5768
= 1040 127
imp 5770 89
all 5771
imp 5772 89
+ 142 127
+ 5774 1
= 5775 142
imp 5776 89
all 5777
imp 5778 89
spec 102 142 1459
subst 2022 0 17 4434 5780
intro 5781
= 128 0
imp 5783 89
all 5784
imp 5785 89
spec 912 17 1459
+ 127 142
+ 5788 1
+ 0 142
= 5789 5790
imp 5791 89
all 5792
imp 5793 89
+ 5670 1
+ 0 5
= 5795 5796
imp 5797 89
all 5798
imp 5799 89
= 143 0
imp 5801 89
all 5802
imp 5803 89
imp 5800 5804
+ 580 5
+ 5806 1
= 5807 18
imp 5808 89
all 5809
imp 5810 89
= 4089 17
imp 5812 89
all 5813
imp 5814 89
imp 5811 5815
all 5816
spec 181 17 1459
spec 5817 0 5818
spec 5805 127 5819
= 5775 5790
imp 5821 89
all 5822
imp 5823 89
= 5789 5774
imp 5825 89
all 5826
imp 5827 89
+ 142 580
+ 5829 1
+ 580 142
= 5830 5831
imp 5832 89
all 5833
imp 5834 89
+ 5831 1
= 5836 5
imp 5837 89
all 5838
imp 5839 89
= 5830 5
imp 5841 89
all 5842
imp 5843 89
imp 5840 5844
imp 5835 5845
+ 0 127
+ 580 714
+ 5848 1
= 5849 17
imp 5850 89
all 5851
imp 5852 89
= 5849 5
imp 5854 89
all 5855
imp 5856 89
imp 123 5857
imp 5853 5858
all 5859
+ 17 127
spec 140 5861 1459
spec 5860 5766 5862
spec 5846 5847 5863
= 5861 5766
= 5788 1
imp 5866 5844
spec 125 5861 1459
spec 5867 5766 5868
= 1 5774
spec 4909 17 4910
refl 5766
law 5872
subst 5870 5766 5861 5871 5873
mp 5865 5869 5874
mp 5828 5864 5875
= 143 5790
imp 5877 89
all 5878
imp 5879 89
= 5836 580
imp 5881 89
all 5882
imp 5883 89
= 4089 5
imp 5885 89
all 5886
imp 5887 89
imp 5888 5840
imp 5884 5889
+ 714 580
+ 5891 1
= 5892 17
imp 5893 89
all 5894
imp 5895 89
= 5892 5
imp 5897 89
all 5898
imp 5899 89
imp 123 5900
imp 5896 5901
all 5902
spec 140 5766 1459
spec 5903 127 5904
spec 5890 5847 5905
mp 5779 5906 1459
= 127 5847
= 142 1
imp 5909 5888
spec 125 127 1459
spec 5910 5847 5911
= 1 5790
spec 3 127 1459
refl 5847
law 5915
subst 5913 5847 127 5914 5916
mp 5908 5912 5917
mp 5880 5907 5918
mp 5824 5876 5919
mp 5794 5820 5920
mp 5786 5787 5921
mp 944 5782 5922
intro 5923
= 3841 142
imp 5925 89
all 5926
imp 5927 89
= 5775 1038
imp 5929 89
all 5930
imp 5931 89
= 5836 2653
imp 5933 89
all 5934
imp 5935 89
+ 2653 1
= 5937 5
imp 5938 89
all 5939
imp 5940 89
imp 5941 5840
imp 5936 5942
spec 5903 1073 5904
spec 5943 127 5944
= 5766 1073
= 5774 1
imp 5947 5840
spec 125 5766 1459
spec 5948 1073 5949
= 1 1038
refl 1073
law 5952
subst 5951 1073 5766 1459 5953
mp 5946 5950 5954
mp 5932 5945 5955
= 3621 142
imp 5957 89
all 5958
imp 5959 89
= 3841 2646
imp 5961 89
all 5962
imp 5963 89
* 714 127
= 5937 5965
imp 5966 89
all 5967
imp 5968 89
+ 5965 1
= 5970 5
imp 5971 89
all 5972
imp 5973 89
imp 5974 5941
imp 5969 5975
+ 4890 1
= 5977 17
imp 5978 89
all 5979
imp 5980 89
= 5977 5
imp 5982 89
all 5983
imp 5984 89
imp 123 5985
imp 5981 5986
all 5987
spec 140 1073 1459
spec 5988 1071 5989
spec 5976 127 5990
= 4089 580
imp 5992 89
all 5993
imp 5994 89
= 4094 714
imp 5996 89
all 5997
imp 5998 89
= 5937 2655
imp 6000 89
all 6001
imp 6002 89
imp 123 6003
imp 5999 6004
= 5523 798
imp 6006 89
all 6007
imp 6008 89
+ 5062 1
= 6010 3401
imp 6011 89
all 6012
imp 6013 89
imp 123 6014
imp 6009 6015
all 6016
= 5578 127
imp 6018 89
all 6019
imp 6020 89
+ 5235 1
= 6022 163
imp 6023 89
all 6024
imp 6025 89
imp 123 6026
imp 6021 6027
all 6028
all 6029
spec 172 142 1459
spec 6030 142 6031
spec 6017 1 6032
spec 6005 5 6033
spec 107 142 1459
mp 5995 6034 6035
imp 136 89
= 8 127
imp 6038 89
all 6039
imp 6040 89
imp 6037 6041
spec 221 5 1459
spec 6042 1 6043
mp 215 6044 1459
mp 219 6036 6045
mp 5964 5991 6046
= 1071 127
= 2646 1
imp 6049 5974
spec 125 1071 1459
spec 6050 127 6051
mp 6048 6052 1459
mp 5960 6047 6053
mp 5928 5956 6054
mp 5779 5924 6055
mp 5773 1459 6056
intro 6057
= 2009 142
imp 6059 89
all 6060
imp 6061 89
spec 6060 1 1459
= 3382 5774
+ 1 2655
= 6065 4221
= 2655 142
imp 6066 6067
+ 1 5062
= 6069 13
= 5062 5
imp 6070 6071
all 6072
spec 46 1040 1459
spec 6073 127 6074
spec 6068 142 6075
= 4552 1
+ 2646 1040
+ 5965 2655
= 6079 1
* 580 25
* 714 150
= 6082 1
= 6082 2009
refl 6081
law 6085
subst 6084 25 5 1459 6086
subst 6083 1038 5774 1459 6087
= 1 6082
* 714 128
+ 5965 2009
= 6090 6091
* 798 8
+ 3401 2030
= 6093 6094
all 6095
spec 74 580 1459
spec 6096 17 6097
spec 6092 1 6098
subst 6089 6081 6078 6099 6086
subst 6080 6081 5774 6088 6100
= 4552 6065
= 1 5965
refl 2646
law 6104
subst 6103 2646 142 1459 6105
refl 3382
law 6107
subst 6102 142 2646 6106 6108
subst 6077 6078 5774 6101 6109
mp 6064 6076 6110
mp 5770 6063 6111
intro 6112
mp 6062 1459 6113
intro 6114
gen 6115
mp 122 1459 6116
intro 6117
dne 6118
mp 5773 1459 6119
intro 6120
mp 215 6058 6121
intro 6122
dne 6123
mp 5773 1459 6124
intro 6125
gen 6126
mp 5769 1459 6127
intro 6128
dne 6129
mp 2187 1459 6130
intro 6131
gen 6132
mp 333 1459 6133
intro 6134
dne 6135
intro 6136
intro 6137
gen 6138
gen 6139
gen 6140
mp 1020 5765 6141
intro 6142
mp 995 1459 1459
intro 6144
intro 6145
mp 997 1459 6146
intro 6147
dne 6148
mp 258 1459 1459
intro 6150
intro 6151
mp 994 6149 6152
intro 6153
dne 6154
mp 258 1459 6155
mp 997 1459 4603
intro 6157
dne 6158
mp 510 1459 6159
imp 989 510
imp 1111 6161
all 6162
imp 6163 89
imp 2280 6164
imp 6165 89
imp 6166 89
imp 2401 6167
mp 6166 1459 1459
intro 6169
intro 6170
mp 6168 1459 6171
intro 6172
dne 6173
mp 6163 1459 1459
intro 6175
intro 6176
mp 6165 6174 6177
intro 6178
dne 6179
spec 6162 1 6180
mp 989 6181 1459
mp 510 6182 1459
intro 6183
intro 6184
gen 6185
mp 1001 6160 6186
intro 6187
mp 1004 6156 6188
intro 6189
intro 6190
gen 6191
gen 6192
gen 6193
mp 1011 6143 6194
intro 6195
imp 962 89
all 6197
imp 6198 89
imp 3613 89
all 6200
imp 6201 89
spec 6200 1 1459
imp 1145 3613
imp 1186 3644
all 6205
imp 3739 3670
all 6207
all 6208
spec 966 127 1459
spec 6209 17 6210
spec 6206 5 6211
spec 6204 1 6212
mp 934 6213 1459
mp 962 6203 6214
intro 6215
mp 6202 1459 6216
intro 6217
gen 6218
mp 936 1459 6219
intro 6220
dne 6221
mp 6199 1459 6222
intro 6223
gen 6224
mp 939 4334 6225
intro 6226
dne 6227
mp 983 1459 6228
intro 6229
= 5 5
imp 206 6231
+ 59 17
= 6233 17
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 201 6238
imp 6239 89
imp 302 6240
imp 6241 89
imp 6232 6242
imp 6243 89
spec 981 5 1459
intro 2760
mp 6232 1459 6246
mp 6241 6247 4401
intro 6248
mp 6244 6245 6249
intro 6250
mp 983 1459 6251
intro 6252
mp 207 6230 6253
intro 6254
dne 6255
gen 6256
gen 6257
mp 985 6196 6258
intro 6259
mp 946 1459 4438
mp 929 1459 4429
spec 953 5 1459
mp 933 1459 3754
intro 6264
dne 6265
mp 931 6263 6266
intro 6267
mp 955 6262 6268
intro 6269
intro 6270
mp 959 6261 6271
intro 6272
intro 6273
gen 6274
gen 6275
gen 6276
gen 6277
mp 967 6260 6278
intro 6279
spec 924 1 1459
mp 302 6281 1459
imp 3516 89
all 6283
imp 6284 89
imp 3529 89
all 6286
imp 6287 89
subst 515 5 208 1459 2760
= 7 183
imp 6290 89
all 6291
imp 6292 89
+ 4127 5
= 6294 142
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 6293 6299
imp 6300 89
imp 6301 89
all 6302
spec 780 1 1459
spec 779 17 6304
+ 4138 1
= 6306 580
imp 6307 89
imp 3132 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
= 7 581
imp 6317 89
all 6318
imp 6319 89
+ 586 1
= 6321 714
imp 6322 89
imp 6320 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
spec 6329 1 1459
imp 604 6296
imp 6333 89
spec 6311 5 1459
mp 604 1459 1459
mp 6295 6336 1459
intro 6337
mp 6334 6335 6338
intro 6339
mp 6313 6332 6340
intro 6341
mp 6331 1459 6342
intro 6343
gen 6344
mp 6297 1459 6345
intro 6346
dne 6347
intro 6348
mp 6298 1459 1459
intro 6350
intro 6351
mp 6300 1459 6352
intro 6353
dne 6354
mp 6298 6349 6355
intro 6356
mp 6293 1459 1459
intro 6358
intro 6359
mp 6300 1459 6360
intro 6361
dne 6362
mp 6293 6357 6363
intro 6364
mp 6301 6365 1459
mp 6316 1459 6366
intro 6367
gen 6368
mp 6303 6305 6369
intro 6370
dne 6371
subst 6288 208 5 6289 6372
mp 6285 1459 6373
intro 6374
gen 6375
mp 211 6282 6376
intro 6377
dne 6378
intro 6379
gen 6380
gen 6381
mp 943 6280 6382
intro 6383
spec 213 1 1459
mp 207 6385 4399
intro 6386
gen 6387
mp 925 6384 6388
intro 6389
mp 102 1459 2767
spec 92 1 1459
mp 92 1459 6392
intro 1459
intro 6394
gen 6395
mp 916 6393 6396
intro 6397
mp 919 6391 6398
intro 6399
gen 6400
mp 923 6390 6401
intro 6402
spec 229 1 1459
spec 228 0 6404
mp 911 6405 1459
mp 112 6406 4328
intro 6407
gen 6408
mp 913 6403 6409
intro 6410
= 17 1929
imp 6412 89
imp 1928 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
imp 1549 1514
all 6419
all 6420
imp 6421 1586
imp 6422 89
imp 6423 89
imp 709 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
= 127 1966
imp 6433 89
imp 6432 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
* 581 17
s 6440
= 7 6441
imp 6442 89
all 6443
imp 6444 89
* 1 6441
+ 6446 5
= 127 6447
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 6445 6452
imp 6453 89
imp 6454 89
all 6455
= 580 639
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 637 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
all 6466
spec 791 5 1459
spec 6467 1 6468
spec 789 127 6469
imp 1706 1566
all 6471
all 6472
imp 6473 1726
imp 6474 89
imp 6475 89
imp 709 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
= 142 4927
imp 6485 89
imp 6484 6486
imp 6487 89
imp 6488 89
all 6489
imp 6490 89
spec 6489 1 1459
= 142 702
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 700 6497
imp 6498 89
= 714 639
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 637 6504
imp 6505 89
= 714 1893
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 1892 6511
imp 6512 89
imp 6506 6513
imp 1497 6514
all 6515
all 6516
= 184 1519
imp 6518 89
all 6519
imp 6520 89
+ 1524 17
= 142 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6521 6527
imp 6528 89
imp 6529 89
imp 6517 6530
imp 6531 89
imp 6532 89
imp 6499 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
spec 6430 17 1459
* 51 17
s 6540
= 250 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 51
= 127 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
* 183 142
s 6555
= 7 6556
imp 6557 89
all 6558
imp 6559 89
* 1 6556
+ 6561 5
= 580 6562
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
imp 6560 6567
imp 6568 89
* 718 142
s 6570
= 853 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 851
= 580 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
imp 6569 6584
imp 849 6585
all 6586
all 6587
imp 6588 6455
imp 6589 89
imp 6590 89
imp 6554 6591
imp 6592 89
spec 6536 5 1459
mp 6554 1459 1459
= 480 1710
imp 6596 89
all 6597
imp 6598 89
* 394 580
s 6600
= 7 6601
imp 6602 89
all 6603
imp 6604 89
* 1 6601
+ 6606 5
= 714 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6605 6612
imp 6613 89
* 399 580
s 6615
= 1888 6616
imp 6617 89
all 6618
imp 6619 89
* 1 6616
+ 6621 1886
= 714 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6620 6627
imp 6628 89
imp 6614 6629
imp 6599 6630
s 1545
= 184 6632
imp 6633 89
all 6634
imp 6635 89
* 183 714
s 6637
= 7 6638
imp 6639 89
all 6640
imp 6641 89
* 1 6638
+ 6643 5
= 798 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6642 6649
imp 6650 89
* 718 714
s 6652
= 1501 6653
imp 6654 89
all 6655
imp 6656 89
* 1 6653
+ 6658 1499
= 798 6659
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 6657 6664
imp 6665 89
imp 6651 6666
imp 6636 6667
all 6668
spec 6669 5 1459
spec 6631 1 6670
= 5523 1570
imp 6672 89
all 6673
imp 6674 89
= 5578 5
imp 6676 89
all 6677
imp 6678 89
imp 6679 3152
imp 3880 6680
= 435 17
imp 6682 89
all 6683
imp 6684 89
imp 123 4044
imp 6685 6686
all 6687
spec 140 6 1459
spec 6688 714 6689
spec 6681 793 6690
mp 849 6691 1459
spec 117 714 1459
mp 6675 6692 6693
mp 1854 6671 6694
mp 6569 6695 1459
intro 6696
intro 6697
gen 6698
gen 6699
mp 6588 1459 6700
mp 6454 6701 1459
intro 6702
mp 6590 6595 6703
intro 6704
mp 6593 6594 6705
intro 6706
mp 6538 6539 6707
intro 6708
mp 6432 1459 6709
* 1858 17
s 6711
= 717 6712
imp 6713 89
all 6714
imp 6715 89
* 1 6712
+ 6717 715
= 127 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6716 6723
imp 6724 89
= 435 6712
imp 6726 89
all 6727
imp 6728 89
+ 6717 142
= 127 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
s 793
* 6738 127
s 6739
= 1678 6740
imp 6741 89
all 6742
imp 6743 89
* 1 6740
+ 6745 580
= 142 6746
imp 6747 89
all 6748
imp 6749 89
imp 6750 89
imp 6744 6751
imp 6752 89
= 7 6740
imp 6754 89
all 6755
imp 6756 89
+ 6745 5
= 142 6758
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 6757 6763
imp 6764 89
imp 6765 5909
imp 6753 6766
s 1570
* 6768 142
s 6769
= 184 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 17
= 580 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
= 7 6770
imp 6784 89
all 6785
imp 6786 89
+ 6775 5
= 580 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6787 6793
imp 6794 89
imp 6795 119
imp 6783 6796
all 6797
= 184 6601
imp 6799 89
all 6800
imp 6801 89
+ 6606 17
= 714 6803
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 6802 6808
imp 6809 89
imp 6614 119
imp 6810 6811
all 6812
all 6813
= 798 668
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 666 6819
imp 6820 89
= 798 680
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 679 6826
imp 6827 89
imp 6828 119
imp 6821 6829
all 6830
all 6831
all 6832
spec 693 17 1459
spec 6833 5 6834
spec 6814 434 6835
spec 6798 127 6836
spec 6767 1966 6837
mp 6737 6838 1459
= 1678 581
imp 6840 89
all 6841
imp 6842 89
= 4186 793
imp 6844 89
all 6845
imp 6846 89
* 793 127
s 6848
= 7 6849
imp 6850 89
all 6851
imp 6852 89
* 1 6849
+ 6854 5
= 142 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6853 6860
imp 6861 89
= 801 6740
imp 6863 89
all 6864
imp 6865 89
+ 6745 799
= 142 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6866 6872
imp 6873 89
imp 6862 6874
imp 6847 6875
imp 1854 6585
all 6877
spec 6878 142 1459
spec 6876 1 6879
spec 107 434 1459
mp 6843 6880 6881
mp 6454 6882 1459
mp 6725 6839 6883
mp 6433 6710 6884
intro 6885
mp 6436 6492 6886
intro 6887
mp 6491 1459 6888
intro 6889
gen 6890
mp 6456 6470 6891
intro 6892
dne 6893
intro 6894
mp 833 1459 1459
intro 6896
intro 6897
mp 835 1459 6898
intro 6899
dne 6900
mp 833 6895 6901
intro 6902
mp 817 1459 1459
intro 6904
intro 6905
mp 835 1459 6906
intro 6907
dne 6908
mp 817 6903 6909
intro 6910
mp 836 1459 1459
intro 6912
intro 6913
mp 838 1459 6914
intro 6915
dne 6916
mp 836 6911 6917
intro 6918
mp 709 1459 1459
intro 6920
intro 6921
mp 838 1459 6922
intro 6923
dne 6924
mp 709 6919 6925
intro 6926
mp 839 6927 1459
mp 6439 1459 6928
intro 6929
gen 6930
mp 841 1459 6931
intro 6932
dne 6933
mp 6418 1459 6934
intro 6935
gen 6936
mp 844 1459 6937
intro 6938
dne 6939
intro 6940
gen 6941
gen 6942
gen 6943
mp 908 6411 6944
intro 6945
imp 655 89
all 6947
* 662 1
+ 6949 5
= 6950 17
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 679 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
* 208 5
spec 780 6961 1459
spec 6960 17 6962
imp 687 89
all 6964
imp 6965 89
spec 6964 1 1459
= 6950 580
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 679 6972
imp 6973 89
imp 6974 687
* 183 580
s 6976
= 7 6977
imp 6978 89
all 6979
imp 6980 89
* 6977 1
+ 6982 5
= 6983 714
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
* 1 6977
+ 6991 5
= 714 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6981 6997
imp 6998 89
imp 6990 6999
all 7000
= 648 798
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 637 7006
imp 7007 89
= 798 639
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 637 7013
imp 7014 89
imp 7008 7015
all 7016
all 7017
spec 785 127 1459
spec 7018 17 7019
spec 7001 5 7020
spec 6975 1 7021
mp 655 7022 1459
mp 646 6967 7023
intro 7024
mp 6966 1459 7025
intro 7026
gen 7027
mp 6948 6963 7028
intro 7029
dne 7030
gen 7031
gen 7032
gen 7033
mp 792 6946 7034
intro 7035
mp 637 1459 1459
intro 7037
intro 7038
mp 654 1459 7039
intro 7040
dne 7041
mp 637 1459 7042
mp 652 1459 1459
intro 7044
intro 7045
mp 654 1459 7046
intro 7047
dne 7048
spec 670 1 1459
* 662 5
+ 7051 17
= 7052 42
= 6949 667
spec 66 633 1459
spec 7054 1 7055
refl 648
law 7057
subst 7053 647 638 7056 7058
= 1 7052
subst 7060 648 142 1459 7058
subst 4103 648 639 7059 7061
mp 640 7050 7062
intro 7063
mp 672 1459 7064
intro 7065
gen 7066
mp 651 7049 7067
intro 7068
dne 7069
mp 643 7043 7070
intro 7071
intro 7072
gen 7073
gen 7074
gen 7075
gen 7076
mp 786 7036 7077
intro 7078
= 618 183
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 617 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 779 7089
all 7090
= 6294 0
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 6293 7096
imp 7097 89
imp 7098 89
all 7099
imp 7100 89
ind 779
+ 58 0
= 7103 0
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
imp 768 7108
imp 7109 89
spec 7099 0 1459
spec 768 1 1459
mp 768 1459 7112
* 208 0
+ 7114 0
= 7115 0
spec 7105 0 1459
* 6 0
+ 7118 0
= 7119 1
mul0 208
law 7121
add0 7114
law 7123
subst 7120 7114 0 7122 7124
mp 7116 7117 7125
intro 7126
mp 7107 7113 7127
intro 7128
mp 7110 7111 7129
intro 7130
mp 7101 7102 7131
+ 589 5
= 7133 394
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 3132 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
mp 773 1459 1459
intro 7144
intro 7145
mp 775 1459 7146
intro 7147
dne 7148
* 581 1
+ 7150 5
= 7151 434
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 6320 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
= 6 394
imp 7162 89
+ 718 1
= 7164 434
imp 7165 89
all 7166
imp 7167 89
+ 589 183
= 7169 394
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
imp 7168 7174
imp 7175 89
spec 7159 6 1459
= 184 434
imp 7178 89
all 7179
imp 7180 89
= 183 1
imp 7182 89
= 400 5
imp 7184 89
all 7185
imp 7186 89
imp 7183 7187
imp 3152 7188
spec 225 6 1459
spec 7189 394 7190
mp 7181 7191 1459
mp 7163 7192 1459
mp 7168 1459 7193
+ 605 6
= 7195 183
spec 7171 1 1459
+ 586 183
= 7198 1
s 618
+ 586 17
s 7201
= 7202 208
refl 7200
law 7204
subst 7203 618 17 1459 7205
addS 605 5
law 7207
subst 7199 7200 183 7206 7208
mp 7196 7197 7209
intro 7210
mp 7173 7194 7211
intro 7212
mp 7176 7177 7213
intro 7214
mp 7161 1459 7215
intro 7216
+ 589 0
= 7218 394
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 4040 7223
imp 7224 89
spec 7159 0 1459
spec 768 127 1459
mp 4040 1459 7227
* 394 208
+ 7229 0
= 7230 183
spec 7220 208 1459
* 434 6
+ 7233 0
= 7234 1
+ 605 394
+ 586 434
= 7237 1
+ 64 1
+ 64 183
= 7239 7240
= 1 434
= 1 183
refl 6
law 7244
subst 7243 6 394 1459 7245
refl 394
law 7247
subst 7242 394 6 7246 7248
+ 58 6
refl 7250
law 7251
subst 7241 6 394 7249 7252
subst 7238 7195 183 7209 7253
mulS 394 1
law 7255
add0 7229
law 7257
subst 7235 7229 7236 7256 7258
subst 7235 7236 183 7254 7259
mp 7231 7232 7260
intro 7261
mp 7222 7228 7262
intro 7263
mp 7225 7226 7264
intro 7265
mp 7161 1459 7266
intro 7267
mp 7163 7217 7268
intro 7269
dne 7270
mp 7161 1459 7271
intro 7272
gen 7273
mp 772 7149 7274
intro 7275
dne 7276
intro 7277
mp 617 1459 1459
intro 7279
intro 7280
mp 775 1459 7281
intro 7282
dne 7283
mp 617 7278 7284
mp 7143 1459 7285
intro 7286
gen 7287
mp 778 1459 7288
intro 7289
dne 7290
intro 7291
gen 7292
mp 7091 7132 7293
gen 7294
mp 781 7079 7295
intro 7296
gen 4425
mp 769 7297 7298
intro 7299
= 17 51
= 435 6541
imp 7302 89
all 7303
imp 7304 89
+ 6546 142
= 127 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7305 7311
imp 7312 89
= 7 6541
imp 7314 89
all 7315
imp 7316 89
+ 6546 5
= 127 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7325 3820
imp 7313 7326
* 51 127
s 7328
= 184 7329
imp 7330 89
all 7331
imp 7332 89
* 1 7329
+ 7334 17
= 142 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7333 7340
imp 7341 89
= 7 7329
imp 7343 89
all 7344
imp 7345 89
+ 7334 5
= 142 7347
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
imp 7346 7352
imp 7353 89
imp 7354 119
imp 7342 7355
all 7356
= 714 668
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
imp 666 7362
imp 7363 89
= 714 680
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 679 7369
imp 7370 89
imp 7371 119
imp 7364 7372
all 7373
all 7374
all 7375
spec 693 5 1459
spec 7376 1 7377
spec 691 0 7378
spec 7357 17 7379
spec 7327 51 7380
mp 749 7381 1459
mp 709 7382 1459
intro 7383
mp 749 1459 1459
intro 7385
intro 7386
mp 751 1459 7387
intro 7388
dne 7389
mp 749 7384 7390
intro 7391
mp 737 1459 1459
intro 7393
intro 7394
mp 751 1459 7395
intro 7396
dne 7397
mp 737 7392 7398
intro 7399
mp 752 1459 1459
intro 7401
intro 7402
mp 754 1459 7403
intro 7404
dne 7405
mp 752 7400 7406
intro 7407
mp 754 1459 6922
intro 7409
dne 7410
mp 709 7408 7411
intro 7412
mp 755 7413 1459
mp 7301 1459 7414
intro 7415
gen 7416
mp 757 1459 7417
intro 7418
dne 7419
mp 418 1459 7420
intro 7421
gen 7422
mp 760 1459 7423
intro 7424
dne 7425
intro 7426
gen 7427
gen 7428
mp 764 7300 7429
intro 7430
+ 6949 17
= 7432 580
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 666 7437
imp 7438 89
* 434 580
s 7440
= 480 7441
imp 7442 89
all 7443
imp 7444 89
* 7441 1
+ 7446 127
= 7447 714
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
imp 7445 7452
imp 7453 89
= 7 7441
imp 7455 89
all 7456
imp 7457 89
+ 7446 5
= 7459 714
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 7458 7464
imp 7465 89
imp 7466 1188
imp 7454 7467
* 581 714
s 7469
= 184 7470
imp 7471 89
all 7472
imp 7473 89
* 7470 1
+ 7475 17
= 7476 798
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7474 7481
imp 7482 89
= 7 7470
imp 7484 89
all 7485
imp 7486 89
+ 7475 5
= 7488 798
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 119
imp 7483 7496
all 7497
= 606 850
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
imp 604 7503
imp 7504 89
= 618 850
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
imp 617 7510
imp 7511 89
imp 7512 119
imp 7505 7513
all 7514
all 7515
spec 630 142 1459
spec 7516 632 7517
spec 7498 5 7518
spec 7468 1 7519
* 1 7441
+ 7521 5
= 714 7522
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 7458 7527
imp 7528 89
imp 7529 7466
* 6638 1
+ 7531 5
= 7532 798
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 6642 7537
imp 7538 89
imp 6651 7539
all 7540
= 850 639
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 637 7546
imp 7547 89
= 648 850
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 637 7553
imp 7554 89
imp 7548 7555
all 7556
all 7557
spec 659 142 1459
spec 7558 127 7559
spec 7541 17 7560
spec 7530 5 7561
mp 675 7562 1459
mp 7439 7520 7563
spec 7530 1 7561
mp 687 7565 1459
mp 6974 7564 7566
intro 7567
intro 7568
gen 7569
gen 7570
gen 7571
gen 7572
gen 7573
mp 694 7431 7574
intro 7575
mp 645 1459 7039
intro 7577
dne 7578
mp 637 1459 7579
mp 643 1459 1459
intro 7581
intro 7582
mp 645 1459 7583
intro 7584
dne 7585
spec 7434 1 1459
= 7052 1
subst 1464 142 639 1459 4234
subst 7588 639 142 7589 7059
mp 649 7587 7590
intro 7591
mp 7436 1459 7592
intro 7593
gen 7594
mp 642 7586 7595
intro 7596
dne 7597
mp 652 7580 7598
intro 7599
intro 7600
gen 7601
gen 7602
gen 7603
gen 7604
mp 660 7576 7605
intro 7606
imp 591 89
all 7608
= 127 17
= 587 7201
= 4221 5322
= 142 127
imp 7612 7613
spec 4227 17 4228
spec 7614 586 7615
+ 6440 142
= 7617 1
= 714 1
+ 7150 127
+ 6440 127
= 7620 7621
imp 6041 1188
imp 136 7623
spec 229 5 1459
spec 7624 1 7625
= 480 581
imp 7627 89
all 7628
imp 7629 89
= 435 793
imp 7631 89
all 7632
imp 7633 89
+ 870 127
= 7635 714
+ 7150 142
= 7637 714
imp 7638 219
imp 7636 7639
imp 7634 7640
= 1678 1570
imp 7642 89
all 7643
imp 7644 89
+ 1518 142
= 7646 798
* 793 1
+ 7648 580
= 7649 798
imp 7650 219
imp 7647 7651
imp 7645 7652
all 7653
= 4186 1710
imp 7655 89
all 7656
imp 7657 89
+ 1571 580
= 7659 850
* 1570 1
+ 7661 17
= 7662 850
imp 7663 219
imp 7660 7664
imp 7658 7665
all 7666
all 7667
= 435 6632
imp 7669 89
all 7670
imp 7671 89
+ 1711 127
= 7673 1545
* 1710 1
+ 7675 17
= 7676 1545
imp 7677 219
imp 7674 7678
imp 7672 7679
all 7680
all 7681
all 7682
all 4154
spec 599 580 1459
spec 7684 142 7685
spec 7683 17 7686
spec 7668 127 7687
spec 7654 1 7688
spec 7641 5 7689
mp 7630 7690 1459
mp 591 7691 1459
mp 588 7692 1459
mp 123 7626 7693
= 1678 793
imp 7695 89
all 7696
imp 7697 89
= 7617 714
= 7620 714
imp 7700 6041
imp 7699 7701
imp 7698 7702
= 4186 1570
imp 7704 89
all 7705
imp 7706 89
+ 1518 580
= 7708 798
+ 7648 142
= 7710 798
imp 7711 219
imp 7709 7712
imp 7707 7713
all 7714
= 4199 1710
imp 7716 89
all 7717
imp 7718 89
+ 1571 714
= 7720 850
imp 7721 7664
imp 7719 7722
all 7723
all 7724
spec 7683 127 7686
spec 7725 17 7726
spec 7715 5 7727
spec 7703 1 7728
mp 585 7729 1459
mp 588 7730 1459
mp 591 7731 1459
mp 219 7694 7732
subst 515 5 1 7733 2760
subst 261 1 5 7734 1790
refl 7201
law 7736
subst 7622 5 1 7735 7737
= 1 7635
refl 590
law 7740
subst 7739 590 580 1459 7741
subst 7619 590 7201 7738 7742
subst 7618 580 7201 7743 1459
mp 7611 7616 7744
mp 7610 1459 7745
intro 7746
gen 7747
mp 7609 1459 7748
intro 7749
dne 7750
mp 37 1459 7751
intro 7752
gen 7753
mp 609 1459 7754
intro 7755
dne 7756
intro 7757
mp 622 1459 1459
intro 7759
intro 7760
mp 624 1459 7761
intro 7762
dne 7763
mp 622 7758 7764
intro 7765
mp 624 1459 7281
intro 7767
dne 7768
mp 617 7766 7769
intro 7770
mp 625 7771 1459
intro 7772
mp 610 1459 1459
intro 7774
intro 7775
mp 612 1459 7776
intro 7777
dne 7778
mp 610 7773 7779
intro 7780
intro 6336
intro 7782
mp 612 1459 7783
intro 7784
dne 7785
mp 604 7781 7786
intro 7787
mp 613 7788 1459
intro 7789
intro 7790
gen 7791
gen 7792
gen 7793
gen 7794
mp 631 7607 7795
intro 7796
s 7617
+ 7798 1
= 7799 7617
imp 7800 89
all 7801
imp 7802 89
spec 196 587 1459
+ 7635 1
= 7805 7617
imp 7806 89
all 7807
imp 7808 89
= 7799 7635
imp 7810 89
all 7811
imp 7812 89
+ 6848 580
s 7814
+ 7815 1
* 793 17
+ 7817 142
= 7816 7818
imp 7819 89
all 7820
imp 7821 89
+ 7818 1
= 7823 5
imp 7824 89
all 7825
imp 7826 89
= 7816 5
imp 7828 89
all 7829
imp 7830 89
imp 7827 7831
imp 7822 7832
* 1570 142
+ 7834 714
s 7835
+ 7836 1
= 7837 17
imp 7838 89
all 7839
imp 7840 89
= 7837 5
imp 7842 89
all 7843
imp 7844 89
imp 123 7845
imp 7841 7846
all 7847
s 587
spec 140 7849 1459
spec 7848 590 7850
spec 7833 587 7851
+ 6440 581
+ 7853 1
= 7854 7635
imp 7855 89
all 7856
imp 7857 89
= 7799 7853
imp 7859 89
all 7860
imp 7861 89
+ 6848 793
= 7816 7863
imp 7864 89
all 7865
imp 7866 89
+ 7863 1
= 7868 5
imp 7869 89
all 7870
imp 7871 89
imp 7872 7831
imp 7867 7873
spec 7848 7237 7850
spec 7874 590 7875
+ 6440 434
+ 7877 1
= 7878 7853
imp 7879 89
all 7880
imp 7881 89
= 7799 7877
imp 7883 89
all 7884
imp 7885 89
+ 6848 581
= 7816 7887
imp 7888 89
all 7889
imp 7890 89
+ 7887 1
= 7892 5
imp 7893 89
all 7894
imp 7895 89
imp 7896 7831
imp 7891 7897
+ 586 394
spec 7848 7899 7850
spec 7898 7237 7900
= 7849 7899
= 7798 1
imp 7903 7831
spec 125 7849 1459
spec 7904 7899 7905
= 1 7877
addS 586 127
law 7908
refl 7899
law 7910
subst 7907 7899 7849 7909 7911
mp 7902 7906 7912
mp 7886 7901 7913
+ 6440 1
= 7915 6440
imp 7916 89
all 7917
imp 7918 89
+ 6848 1
= 7920 6848
imp 7921 89
all 7922
imp 7923 89
+ 6848 5
= 7892 7925
imp 7926 89
all 7927
imp 7928 89
imp 4290 7929
imp 7924 7930
+ 7834 1
= 7932 7834
imp 7933 89
all 7934
imp 7935 89
+ 7834 17
+ 7937 1
+ 7834 5
= 7938 7939
imp 7940 89
all 7941
imp 7942 89
imp 123 7943
imp 7936 7944
all 7945
* 1710 580
+ 7947 1
= 7948 127
imp 7949 89
all 7950
imp 7951 89
+ 7947 17
+ 7953 1
= 7954 150
imp 7955 89
all 7956
imp 7957 89
imp 123 7958
imp 7952 7959
all 7960
all 7961
spec 159 586 1459
spec 7962 586 7963
spec 7946 394 7964
spec 7931 434 7965
spec 107 586 1459
mp 7919 7966 7967
mp 585 7968 1459
mp 7882 7914 7969
mp 7862 7876 7970
+ 870 1
= 7972 7635
imp 7973 89
all 7974
imp 7975 89
= 7854 870
imp 7977 89
all 7978
imp 7979 89
= 7868 7817
imp 7981 89
all 7982
imp 7983 89
+ 7817 1
= 7985 5
imp 7986 89
all 7987
imp 7988 89
imp 7989 7872
imp 7984 7990
+ 7834 1570
+ 7992 1
= 7993 17
imp 7994 89
all 7995
imp 7996 89
= 7993 5
imp 7998 89
all 7999
imp 8000 89
imp 123 8001
imp 7997 8002
all 8003
spec 140 7237 1459
spec 8004 589 8005
spec 7991 590 8006
* 581 183
+ 8008 1
= 8009 870
imp 8010 89
all 8011
imp 8012 89
= 7854 8008
imp 8014 89
all 8015
imp 8016 89
* 793 394
= 7868 8018
imp 8019 89
all 8020
imp 8021 89
+ 8018 1
= 8023 5
imp 8024 89
all 8025
imp 8026 89
imp 8027 7872
imp 8022 8028
spec 8004 7233 8005
spec 8029 589 8030
= 7237 7233
= 7853 1
imp 8033 7872
spec 125 7237 1459
spec 8034 7233 8035
= 1 8008
mulS 434 5
law 8038
refl 7233
law 8040
subst 8037 7233 7237 8039 8041
mp 8032 8036 8042
mp 8017 8031 8043
= 8023 1518
imp 8045 89
all 8046
imp 8047 89
imp 3152 8048
imp 6847 8049
= 4199 1570
imp 8051 89
all 8052
imp 8053 89
* 1570 17
+ 8055 1
= 8056 1571
imp 8057 89
all 8058
imp 8059 89
imp 123 8060
imp 8054 8061
all 8062
+ 1710 1
= 8064 127
imp 8065 89
all 8066
imp 8067 89
* 1710 17
+ 8069 1
= 8070 163
imp 8071 89
all 8072
imp 8073 89
imp 123 8074
imp 8068 8075
all 8076
all 8077
spec 172 434 1459
spec 8078 434 8079
spec 8063 6 8080
spec 8050 1 8081
mp 6843 8082 6881
mp 201 8083 1459
mp 8013 8044 8084
mp 7980 8007 8085
= 590 590
spec 7974 17 1459
mp 8087 8088 7741
intro 8089
mp 7976 8086 8090
mp 7858 7971 8091
mp 7813 7852 8092
= 590 587
= 7635 1
imp 8095 7827
spec 125 590 1459
spec 8096 587 8097
= 1 7617
refl 587
law 8100
subst 8099 587 580 1459 8101
subst 8095 580 587 8102 1459
mp 8094 8098 8103
mp 7809 8093 8104
mp 7803 7804 8105
intro 8106
imp 219 89
spec 359 1 1459
spec 358 5 8109
mp 8108 8110 1459
mp 201 8107 8111
intro 8112
dne 8113
intro 8114
intro 8115
intro 8116
gen 8117
gen 8118
gen 8119
gen 8120
gen 8121
gen 8122
mp 600 7797 8123
intro 8124
= 51 1
imp 8126 89
imp 254 8127
spec 204 51 1459
spec 8128 1 8129
mp 254 1459 1459
intro 8131
intro 8132
mp 266 1459 8133
intro 8134
dne 8135
mp 254 8130 8136
subst 261 1 51 1459 1790
mp 8126 8137 8138
intro 8139
spec 575 1 1459
mp 574 8141 1459
mp 259 8140 8142
intro 8143
intro 8144
gen 8145
mp 579 8125 8146
intro 8147
spec 569 1 1459
spec 568 51 8149
mp 574 8150 1459
mp 97 8151 2463
intro 8152
gen 8153
mp 576 8148 8154
intro 8155
imp 207 136
imp 338 8157
spec 312 5 1459
spec 8158 1 8159
mp 291 8160 1459
mp 207 8161 1459
mp 123 7626 8162
spec 312 1 1459
spec 311 5 8164
mp 258 8165 1459
mp 293 8166 1459
mp 219 8163 8167
mp 119 1459 8168
intro 8169
subst 119 0 5 2761 1459
intro 8171
= 48 17
imp 8173 89
all 8174
imp 8175 89
spec 286 5 1459
subst 510 1 0 1459 1459
mp 8176 8177 8178
mp 292 8172 8179
subst 261 1 5 8180 1790
mp 119 1459 8181
intro 8182
mp 207 8170 8183
intro 8184
dne 8185
mp 119 1459 8186
intro 8187
subst 1188 0 1 4397 1459
intro 8189
spec 286 1 1459
subst 258 5 0 1459 1459
mp 285 8191 8192
mp 206 8190 8193
mp 119 1459 8194
intro 8195
mp 293 8188 8196
intro 8197
dne 8198
intro 8199
intro 8200
gen 8201
gen 8202
mp 570 8156 8203
intro 8204
mp 264 1459 1459
intro 8206
intro 8207
mp 266 1459 8208
intro 8209
dne 8210
spec 263 5 8211
mp 291 8212 1459
= 51 5
spec 8128 5 8129
mp 428 1459 1459
intro 8216
intro 8217
mp 520 1459 8218
intro 8219
dne 8220
mp 428 8215 8221
subst 515 5 51 1459 2760
mp 8214 8222 8223
intro 8224
mp 419 8213 8225
intro 8226
mp 558 1459 8227
mp 559 8228 2485
intro 8229
intro 8230
intro 8231
gen 8232
gen 8233
mp 566 8205 8234
intro 8235
spec 547 1 1459
mp 260 8237 1459
imp 989 89
imp 1111 8239
imp 267 8240
spec 8241 1 1459
mp 267 8242 1459
imp 338 291
imp 2280 8244
spec 342 1 1459
spec 341 5 8246
spec 8245 127 8247
mp 258 8248 1459
mp 2401 8249 1459
mp 989 8243 8250
spec 8245 17 8247
mp 258 8252 1459
mp 2280 8253 1459
mp 510 8251 8254
intro 8255
mp 542 1459 6152
intro 8257
dne 8258
mp 258 8256 8259
intro 8260
mp 267 1459 1459
intro 8262
intro 8263
mp 542 1459 8264
intro 8265
dne 8266
mp 267 8261 8267
intro 8268
mp 543 8269 1459
mp 89 1459 8270
intro 8271
gen 8272
mp 545 8238 8273
intro 8274
dne 8275
intro 8276
dne 8277
intro 8278
intro 8279
gen 8280
intro 8281
gen 8282
gen 8283
mp 557 8236 8284
intro 8285
imp 317 547
all 8287
all 8288
= 7 6
imp 8290 89
all 8291
imp 8292 89
imp 6293 547
spec 8288 208 1459
spec 8294 1 8295
spec 107 208 1459
mp 8293 8296 8297
gen 8298
intro 8299
all 8294
imp 8288 8301
all 8302
= 7 0
imp 8304 89
all 8305
imp 8306 89
imp 8307 547
all 8308
ind 8288
spec 196 1 1459
imp 112 201
imp 713 8312
spec 3155 0 3156
spec 8313 1 8314
mp 8307 8315 1459
mp 112 8316 4328
mp 195 8311 8317
intro 8318
dne 8319
intro 8320
gen 8321
mp 8309 8310 8322
spec 328 1 1459
imp 8127 254
imp 302 8325
spec 225 51 1459
spec 8326 1 8327
mp 302 8328 4333
refl 51
law 8330
subst 259 51 1 1459 8331
mp 259 1459 8332
intro 8333
mp 8127 8329 8334
mp 254 8324 8335
mp 268 8336 1459
imp 267 511
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 929 547
spec 8343 1 1459
mp 317 8344 1459
mp 254 8130 1459
mp 8126 8346 8138
intro 8347
mp 260 8345 8348
imp 267 8239
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
spec 8352 1 1459
mp 510 8262 8254
intro 8356
mp 8339 8355 8357
intro 8358
intro 8359
mp 258 8360 8259
intro 8361
mp 267 8362 8267
intro 8363
mp 543 8364 1459
mp 8354 1459 8365
intro 8366
gen 8367
mp 545 8349 8368
intro 8369
dne 8370
intro 8371
mp 317 1459 1459
intro 8373
intro 8374
mp 319 1459 8375
intro 8376
dne 8377
mp 317 8372 8378
intro 8379
mp 319 1459 8133
intro 8381
dne 8382
mp 254 8380 8383
intro 8384
mp 320 1459 1459
intro 8386
intro 8387
mp 322 1459 8388
intro 8389
dne 8390
mp 320 8385 8391
intro 8392
mp 322 1459 6152
intro 8394
dne 8395
mp 258 8393 8396
intro 8397
mp 323 8398 1459
mp 8342 1459 8399
intro 8400
gen 8401
mp 325 8337 8402
intro 8403
dne 8404
mp 546 1459 8405
intro 8406
imp 92 89
imp 267 8408
imp 8409 89
spec 544 1 1459
mp 92 8262 6392
intro 8412
mp 8410 8411 8413
intro 8414
mp 546 1459 8415
intro 8416
mp 268 8407 8417
intro 8418
dne 8419
mp 546 1459 8420
intro 8421
* 249 1
= 8423 5
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 541 8428
imp 8429 89
spec 544 249 1459
mp 541 1459 1459
spec 102 249 1459
subst 8427 0 1 4397 8433
mp 8427 8432 8434
intro 8435
mp 8430 8431 8436
intro 8437
mp 546 1459 8438
intro 8439
mp 207 8422 8440
intro 8441
dne 8442
intro 8443
intro 8444
imp 1139 547
spec 8446 1 1459
imp 136 201
imp 3576 8448
spec 3155 5 3156
spec 8449 17 8450
mp 317 8451 1459
= 480 6
imp 8453 89
all 8454
imp 8455 89
imp 8456 136
spec 247 5 1459
spec 8457 17 8458
mp 604 8459 1459
mp 1265 8452 8460
mp 929 8447 8461
intro 8462
gen 8463
mp 8288 8445 8464
intro 8465
gen 8466
intro 8467
gen 8468
mp 8303 8323 8469
mp 8289 8300 8470
mp 548 8286 8471
intro 8472
= 8 51
imp 8474 89
all 8475
imp 8476 89
imp 534 89
imp 8477 8478
imp 254 8479
all 8480
s 249
+ 8482 1
* 249 249
= 8483 8484
imp 8485 89
all 8486
imp 8487 89
= 8483 368
imp 8489 89
all 8490
imp 8491 89
imp 219 8478
imp 254 8493
all 8494
imp 8495 541
imp 8492 8496
imp 530 8497
spec 525 249 1459
spec 8498 51 8499
+ 249 0
= 8501 249
spec 528 0 1459
= 8501 1
+ 51 51
= 1 8505
= 8505 1
+ 51 0
s 8508
= 8509 208
add0 51
law 8511
refl 8509
law 8513
subst 8510 8508 51 8512 8514
addS 51 0
law 8516
subst 8507 8509 249 8515 8517
refl 8505
law 8519
subst 8506 8505 249 8518 8520
refl 249
law 8522
subst 535 249 8505 8521 8523
+ 8505 0
add0 8505
law 8526
+ 1 0
= 8501 8528
refl 8501
law 8530
subst 8529 249 8505 8521 8531
subst 8504 8525 8505 8527 8532
subst 8504 8505 249 8524 8533
mp 8502 8503 8534
intro 8535
mp 530 8500 8536
+ 8482 51
= 8538 8484
spec 8486 51 1459
= 8538 1
+ 51 8505
+ 51 8542
= 1 8484
= 8484 1
* 8505 8505
= 8546 1
+ 8505 8505
+ 8505 1
+ 51 298
= 8549 8550
+ 51 5
+ 8552 1
+ 51 8
= 8553 8554
all 8555
spec 23 51 1459
spec 8556 51 8557
spec 8551 8505 8558
* 51 8505
+ 8560 8560
= 8561 1
+ 8505 8560
= 8563 8549
= 8560 1
+ 350 350
= 8566 1
+ 51 350
= 8568 298
spec 56 51 1459
refl 8568
law 8571
subst 8569 350 51 8570 8572
+ 1 350
= 8566 8574
refl 8566
law 8576
subst 8575 350 51 8570 8577
subst 8567 8568 8505 8573 8578
* 51 298
+ 350 55
= 8580 8581
* 51 8
+ 695 55
= 8583 8584
all 8585
spec 74 51 1459
spec 8586 51 8587
spec 8582 51 8588
subst 8565 8566 8505 8579 8589
refl 8563
law 8591
subst 8564 8560 8505 8590 8592
+ 1 8560
= 8561 8594
refl 8561
law 8596
subst 8595 8560 8505 8590 8597
subst 8562 8563 8548 8593 8598
* 8505 1
+ 55 55
= 8600 8601
* 8552 1
+ 55 59
= 8603 8604
all 8605
spec 80 51 1459
spec 8606 51 8607
spec 8602 8505 8608
subst 8547 8561 8548 8599 8609
subst 8547 8548 8543 8559 8610
* 8505 249
= 8612 8600
refl 8612
law 8614
subst 8613 249 8505 8521 8615
* 1 249
= 8484 8617
refl 8484
law 8619
subst 8618 249 8505 8521 8620
subst 8545 8612 8546 8616 8621
subst 8545 8546 8543 8611 8622
subst 8544 8484 8543 8623 8620
+ 8542 51
= 8625 1
+ 8505 51
+ 51 8627
= 8628 298
spec 8551 51 8558
refl 8628
law 8631
subst 8629 8627 8542 8630 8632
+ 8542 1
+ 51 8549
= 8634 8635
spec 8556 8505 8557
spec 8636 51 8637
subst 8626 8628 8543 8633 8638
+ 1 51
= 8538 8640
= 8482 1
s 8505
= 1 8627
= 8627 1
s 8525
= 8646 208
refl 8646
law 8648
subst 8647 8525 8505 8527 8649
addS 8505 0
law 8651
subst 8645 8646 8643 8650 8652
refl 8627
law 8654
subst 8644 8627 8643 8653 8655
= 8482 208
refl 8482
law 8658
subst 8657 249 8505 8521 8659
subst 8642 8643 8627 8656 8660
subst 8642 8627 8542 8630 8661
refl 8538
law 8663
subst 8641 8482 8542 8662 8664
subst 8541 8625 8543 8639 8665
subst 8541 8543 8484 8624 8666
mp 8539 8540 8667
intro 8668
mp 8488 8537 8669
= 250 51
imp 8671 89
all 8672
imp 8673 89
spec 196 51 1459
imp 123 254
imp 428 8676
all 8677
spec 140 249 1459
spec 8678 1 8679
spec 8677 51 8680
mp 254 8681 1459
mp 8477 8682 1459
mp 8674 8675 8683
intro 8684
intro 8685
intro 8686
gen 8687
mp 8481 8670 8688
mp 541 8473 8689
intro 8690
= 374 142
imp 8692 89
all 8693
imp 8694 89
= 435 368
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8695 8700
imp 8701 89
imp 8702 123
all 8703
imp 8704 511
imp 254 8705
all 8706
imp 8707 89
imp 428 8708
imp 8709 89
imp 521 8710
imp 8710 521
imp 8712 89
imp 8711 8713
spec 505 5 1459
mp 8712 1459 1459
intro 8716
intro 8717
mp 8714 8715 8718
intro 8719
dne 8720
imp 6041 8239
imp 254 8722
spec 8723 1 1459
mp 254 8724 1459
imp 3152 89
imp 8726 6041
spec 363 5 1459
spec 8727 1 8728
imp 8702 89
all 8730
spec 416 17 1459
= 435 142
imp 8733 89
all 8734
imp 8735 89
spec 196 127 1459
* 394 394
+ 8738 1
= 8739 142
imp 8740 89
all 8741
imp 8742 89
= 435 8738
imp 8744 89
all 8745
imp 8746 89
* 434 434
= 1678 8748
imp 8749 89
all 8750
imp 8751 89
+ 8748 1
= 8753 5
imp 8754 89
all 8755
imp 8756 89
imp 8757 4290
imp 8752 8758
= 4186 17
imp 8760 89
all 8761
imp 8762 89
= 4186 5
imp 8764 89
all 8765
imp 8766 89
imp 123 8767
imp 8763 8768
all 8769
* 183 183
spec 140 394 1459
spec 8770 8771 8772
spec 8759 127 8773
mp 8747 8774 1459
= 8739 365
imp 8776 89
all 8777
imp 8778 89
= 8753 470
imp 8780 89
all 8781
imp 8782 89
= 471 5
imp 8784 89
all 8785
imp 8786 89
imp 8787 8757
imp 8783 8788
* 581 581
+ 8790 1
= 8791 17
imp 8792 89
all 8793
imp 8794 89
= 8791 5
imp 8796 89
all 8797
imp 8798 89
imp 123 8799
imp 8795 8800
all 8801
* 1 1
spec 140 8771 1459
spec 8802 8803 8804
spec 8789 127 8805
= 8753 69
imp 8807 89
all 8808
imp 8809 89
imp 4044 8810
imp 6685 8811
= 1678 127
imp 8813 89
all 8814
imp 8815 89
= 7915 163
imp 8817 89
all 8818
imp 8819 89
imp 123 8820
imp 8816 8821
all 8822
= 4186 127
imp 8824 89
all 8825
imp 8826 89
= 7985 163
imp 8828 89
all 8829
imp 8830 89
imp 123 8831
imp 8827 8832
all 8833
all 8834
spec 172 183 1459
spec 8835 1 8836
spec 8823 183 8837
spec 8812 1 8838
imp 136 4044
imp 439 8840
= 1678 17
imp 8842 89
all 8843
imp 8844 89
imp 123 4290
imp 8845 8846
all 8847
spec 140 183 1459
spec 8848 5 8849
spec 8841 1 8850
mp 3148 8851 1459
= 374 580
imp 8853 89
all 8854
imp 8855 89
= 1678 368
imp 8857 89
all 8858
imp 8859 89
imp 8860 89
imp 8856 8861
imp 8862 89
imp 8863 136
spec 8864 1 1459
mp 8702 8865 1459
mp 123 8852 8866
mp 3152 8839 8867
mp 3152 8868 8867
mp 8779 8806 8869
mp 8695 1459 1459
intro 8871
intro 8872
mp 8701 1459 8873
intro 8874
dne 8875
mp 8695 8870 8876
mp 8743 8775 8877
mp 8736 8737 8878
mp 89 1459 8879
intro 8880
gen 8881
mp 8731 8732 8882
intro 8883
dne 8884
intro 8885
mp 361 8729 8886
mp 219 8725 8887
mp 510 8888 1459
intro 8889
intro 8890
intro 8891
gen 8892
mp 8707 8216 8893
intro 8894
mp 8710 8721 8895
intro 8896
intro 8897
intro 8898
gen 8899
gen 8900
mp 526 8691 8901
intro 8902
mp 254 1459 8136
imp 487 89
all 8905
spec 416 5 1459
imp 3152 268
imp 1391 8908
imp 338 8909
spec 432 5 1459
spec 8910 17 8911
mp 2280 8912 1459
mp 428 8913 1459
imp 201 3152
imp 4111 8915
spec 6688 208 6689
spec 8916 17 8917
imp 136 8456
spec 190 5 1459
spec 8919 1 8920
imp 8702 136
spec 8922 1 1459
mp 487 8923 1459
mp 123 8921 8924
mp 188 8918 8925
imp 8702 1139
spec 468 17 1459
mp 1391 1459 1459
intro 8929
intro 8930
mp 1396 1459 8931
intro 8932
dne 8933
mp 1391 8928 8934
spec 8927 1 8935
mp 487 8936 1459
mp 929 8926 8937
mp 3576 8914 8938
mp 1397 8939 1459
mp 89 1459 8940
intro 8941
gen 8942
mp 8906 8907 8943
intro 8944
dne 8945
intro 8946
intro 8947
intro 8948
gen 8949
mp 497 8904 8950
intro 8951
intro 8952
mp 501 1459 8953
mp 254 8324 1459
mp 268 8955 1459
imp 8863 123
all 8957
imp 8958 8239
imp 254 8959
spec 8960 1 1459
spec 296 1 1459
spec 295 17 8962
= 64 17
spec 508 5 1459
= 2265 1
subst 8966 59 17 1459 2183
mp 8964 8965 8967
intro 8968
mp 510 8963 8969
= 298 249
imp 8971 89
all 8972
imp 8973 89
imp 254 302
imp 8974 8975
spec 4049 249 4050
spec 8976 17 8977
spec 117 51 1459
mp 8974 8978 8979
mp 1391 8980 1459
mp 950 4415 8981
mp 3165 8982 4434
intro 8983
mp 1284 8970 8984
mp 206 8985 4330
intro 8986
mp 3172 4329 8987
mp 302 8328 8988
imp 3152 1189
spec 204 5 1459
spec 8990 17 8991
mp 3576 8992 1459
spec 53 5 1459
subst 3067 51 1 8138 8994
subst 2176 59 5 8995 2182
subst 1188 59 17 1459 8996
mp 1226 8993 8997
intro 8998
mp 259 8999 8332
intro 9000
mp 8127 8989 9001
mp 254 8961 9002
= 471 142
imp 9004 89
all 9005
imp 9006 89
* 127 127
+ 9008 1
= 9009 580
imp 9010 89
all 9011
imp 9012 89
imp 9013 8864
= 471 714
imp 9015 89
all 9016
imp 9017 89
= 374 714
imp 9019 89
all 9020
imp 9021 89
= 4186 368
imp 9023 89
all 9024
imp 9025 89
imp 9026 89
imp 9022 9027
imp 9028 89
imp 9029 123
imp 9018 9030
all 9031
spec 491 127 1459
spec 9032 5 9033
spec 9014 1 9034
all 1143
imp 9036 89
= 471 1140
imp 9038 89
all 9039
imp 9040 89
= 9009 1172
imp 9042 89
all 9043
imp 9044 89
= 3718 5
imp 9046 89
all 9047
imp 9048 89
= 9009 5
imp 9050 89
all 9051
imp 9052 89
imp 9049 9053
imp 9045 9054
* 142 142
+ 9056 1
= 9057 17
imp 9058 89
all 9059
imp 9060 89
= 9057 5
imp 9062 89
all 9063
imp 9064 89
imp 123 9065
imp 9061 9066
all 9067
spec 140 365 1459
spec 9068 69 9069
spec 9055 127 9070
= 128 142
imp 9072 89
all 9073
imp 9074 89
= 9009 1071
imp 9076 89
all 9077
imp 9078 89
imp 136 9079
imp 9075 9080
= 143 580
imp 9082 89
all 9083
imp 9084 89
= 162 1038
imp 9086 89
all 9087
imp 9088 89
imp 123 9089
imp 9085 9090
all 9091
= 3621 163
imp 9093 89
all 9094
imp 9095 89
imp 123 9096
imp 4093 9097
all 9098
all 9099
spec 172 5 1459
spec 9100 17 9101
spec 9092 5 9102
spec 9081 5 9103
imp 132 89
imp 3142 89
imp 9106 3115
spec 221 17 1459
spec 9107 5 9108
mp 9105 9109 1459
mp 1265 9104 9110
mp 3009 9111 3035
mp 9041 9071 9112
= 69 127
imp 3771 9049
spec 125 69 1459
spec 9115 127 9116
mp 9114 9117 1459
mp 9037 9113 9118
mp 9007 9035 9119
mp 8702 9120 1459
intro 9121
gen 9122
mp 8704 9003 9123
mp 510 9124 8969
mp 89 1459 9125
intro 9126
all 8922
spec 8960 5 1459
mp 428 9129 1459
= 9009 142
imp 9131 89
all 9132
imp 9133 89
= 9057 580
imp 9135 89
all 9136
imp 9137 89
imp 8863 3142
imp 9138 9139
spec 9032 17 9033
spec 9140 1 9141
= 9009 1140
imp 9143 89
all 9144
imp 9145 89
= 9057 1172
imp 9147 89
all 9148
imp 9149 89
imp 9049 9065
imp 9150 9151
* 580 580
+ 9153 1
= 9154 17
imp 9155 89
all 9156
imp 9157 89
= 9154 5
imp 9159 89
all 9160
imp 9161 89
imp 123 9162
imp 9158 9163
all 9164
spec 140 470 1459
spec 9165 69 9166
spec 9152 127 9167
= 143 142
imp 9169 89
all 9170
imp 9171 89
= 9057 1071
imp 9173 89
all 9174
imp 9175 89
imp 3142 9176
imp 9172 9177
= 3621 1038
imp 9179 89
all 9180
imp 9181 89
imp 123 9182
imp 5995 9183
all 9184
= 4094 127
imp 9186 89
all 9187
imp 9188 89
= 5937 163
imp 9190 89
all 9191
imp 9192 89
imp 123 9193
imp 9189 9194
all 9195
all 9196
spec 172 17 1459
spec 9197 17 9198
spec 9185 17 9199
spec 9178 5 9200
spec 107 17 1459
mp 3013 9201 9202
mp 132 9203 1459
mp 9146 9168 9204
mp 9037 9205 9118
mp 9134 9142 9206
mp 8702 9207 1459
intro 9208
gen 9209
mp 9128 9130 9210
mp 2280 9211 1459
mp 89 1459 9212
intro 9213
mp 215 9127 9214
intro 9215
dne 9216
mp 89 1459 9217
intro 9218
gen 9219
mp 257 1459 9220
intro 9221
dne 9222
intro 9223
mp 317 9224 8378
intro 9225
mp 254 9226 8383
intro 9227
mp 320 9228 8391
intro 9229
mp 258 9230 8396
intro 9231
mp 323 9232 1459
mp 89 1459 9233
intro 9234
gen 9235
mp 325 8956 9236
intro 9237
dne 9238
intro 9239
dne 9240
intro 9241
mp 497 1459 1459
intro 9243
intro 9244
mp 499 1459 9245
intro 9246
dne 9247
mp 497 9242 9248
intro 9249
mp 499 1459 8133
intro 9251
dne 9252
mp 254 9250 9253
intro 9254
mp 500 9255 1459
intro 9256
mp 502 8954 9257
intro 9258
gen 9259
mp 506 8903 9260
intro 9261
spec 363 1 1459
spec 362 5 9263
= 480 127
imp 9265 89
all 9266
imp 9267 89
spec 196 17 1459
+ 368 1
= 9270 127
imp 9271 89
all 9272
imp 9273 89
= 435 8771
imp 9275 89
all 9276
imp 9277 89
+ 8771 1
= 9279 5
imp 9280 89
all 9281
imp 9282 89
imp 9283 4044
imp 9278 9284
* 208 208
spec 8848 9286 8849
spec 9285 17 9287
mp 484 1459 1459
intro 9289
intro 9290
mp 486 1459 9291
intro 9292
dne 9293
mp 484 9288 9294
= 9270 470
imp 9296 89
all 9297
imp 9298 89
= 9279 9008
imp 9300 89
all 9301
imp 9302 89
imp 9053 9283
imp 9303 9304
= 8739 17
imp 9306 89
all 9307
imp 9308 89
= 8739 5
imp 9310 89
all 9311
imp 9312 89
imp 123 9313
imp 9309 9314
all 9315
spec 140 9286 1459
spec 9316 365 9317
spec 9305 17 9318
= 9279 163
imp 9320 89
all 9321
imp 9322 89
imp 201 9323
imp 3576 9324
= 480 142
imp 9326 89
all 9327
imp 9328 89
* 394 17
+ 9330 1
= 9331 1071
imp 9332 89
all 9333
imp 9334 89
imp 123 9335
imp 9329 9336
all 9337
* 434 17
+ 9339 1
= 9340 163
imp 9341 89
all 9342
imp 9343 89
imp 123 9344
imp 439 9345
all 9346
all 9347
spec 172 208 1459
spec 9348 5 9349
spec 9338 208 9350
spec 9325 5 9351
mp 317 9352 1459
mp 317 9353 1459
mp 9299 9319 9354
mp 475 9355 1459
mp 9274 9295 9356
mp 9268 9269 9357
intro 9358
mp 318 9264 9359
intro 9360
intro 9361
gen 9362
gen 9363
gen 9364
mp 492 9262 9365
intro 9366
imp 487 929
imp 1391 9368
spec 465 5 1459
spec 9369 1 9370
mp 428 9371 1459
mp 393 9372 1459
intro 9373
gen 9374
intro 9375
gen 9376
mp 469 9367 9377
intro 9378
imp 6037 929
spec 359 5 1459
spec 9380 1 9381
= 184 17
imp 9383 89
all 9384
imp 9385 89
spec 196 5 1459
= 471 17
imp 9388 89
all 9389
imp 9390 89
= 184 470
imp 9392 89
all 9393
imp 9394 89
= 480 9008
imp 9396 89
all 9397
imp 9398 89
imp 9053 3152
imp 9399 9400
spec 6688 365 6689
spec 9401 5 9402
spec 461 5 1459
mp 428 9404 1459
mp 9395 9403 9405
= 471 365
imp 9407 89
all 9408
imp 9409 89
= 9009 470
imp 9411 89
all 9412
imp 9413 89
imp 8787 9053
imp 9414 9415
spec 9068 8803 9069
spec 9416 5 9417
= 9009 69
imp 9419 89
all 9420
imp 9421 89
imp 136 9422
imp 132 9423
spec 9100 1 9101
spec 170 5 9425
spec 9424 1 9426
mp 123 9427 1459
mp 123 9428 1459
mp 9410 9418 9429
mp 386 1459 1459
intro 9431
intro 9432
mp 392 1459 9433
intro 9434
dne 9435
mp 386 9430 9436
mp 9391 9406 9437
mp 9386 9387 9438
intro 9439
mp 215 9382 9440
intro 9441
intro 9442
gen 9443
gen 9444
mp 466 9379 9445
intro 9446
+ 696 1
= 9448 365
imp 9449 89
all 9450
imp 9451 89
= 7 696
imp 9453 89
all 9454
imp 9455 89
= 184 6541
imp 9457 89
all 9458
imp 9459 89
+ 6541 1
= 9461 5
imp 9462 89
all 9463
imp 9464 89
imp 9465 201
imp 9460 9466
s 55
spec 3155 9468 3156
spec 9467 8803 9469
= 208 9468
= 6 1
imp 9472 201
spec 125 208 1459
spec 9473 9468 9474
= 1 696
= 696 1
spec 15 1 1459
spec 14 51 9478
+ 5 51
= 1 9480
= 9480 1
s 8528
s 4825
= 9484 208
add0 1
law 9486
refl 9483
law 9488
subst 9485 8528 1 9487 9489
addS 1 0
law 9491
subst 9482 9483 208 9490 9492
refl 8640
law 9494
subst 9481 8640 208 9493 9495
= 696 208
spec 56 1 1459
refl 9468
law 9499
subst 9497 55 1 9498 9500
subst 9477 208 8640 9496 9501
subst 9477 8640 298 9479 9502
subst 9476 9468 298 9503 9500
subst 9472 8640 298 9479 9496
subst 9472 298 9468 9504 9505
mp 9471 9475 9506
mp 9456 9470 9507
= 9461 470
imp 9509 89
all 9510
imp 9511 89
imp 8787 9465
imp 9512 9513
+ 7329 1
= 9515 17
imp 9516 89
all 9517
imp 9518 89
= 9515 5
imp 9520 89
all 9521
imp 9522 89
imp 123 9523
imp 9519 9524
all 9525
spec 140 9468 1459
spec 9526 8803 9527
spec 9514 8803 9528
= 9461 69
imp 9530 89
all 9531
imp 9532 89
imp 123 9533
imp 443 9534
imp 428 9535
= 9461 163
imp 9537 89
all 9538
imp 9539 89
imp 123 9540
imp 443 9541
imp 1391 9542
all 9543
all 9544
spec 455 51 1459
spec 9545 1 9546
spec 9544 1 9547
spec 9536 1 9548
mp 254 9549 1459
spec 8976 1 8977
mp 8974 9551 8979
mp 254 9552 1459
mp 302 9550 9553
spec 107 1 1459
mp 107 9554 9555
mp 9452 9529 9556
= 8803 8803
= 365 1
imp 9559 8787
spec 125 8803 1459
spec 9560 8803 9561
refl 8803
law 9563
mp 9558 9562 9564
mp 378 9557 9565
mp 9452 9508 9566
intro 9567
gen 9568
mp 462 9447 9569
intro 9570
= 445 9339
imp 9572 89
all 9573
imp 9574 89
s 2798
+ 9576 1
* 581 127
= 9577 9578
imp 9579 89
all 9580
imp 9581 89
+ 9578 1
= 9583 5
imp 9584 89
all 9585
imp 9586 89
= 9577 5
imp 9588 89
all 9589
imp 9590 89
imp 9587 9591
imp 9582 9592
* 714 142
s 9594
+ 9595 1
= 9596 17
imp 9597 89
all 9598
imp 9599 89
= 9596 5
imp 9601 89
all 9602
imp 9603 89
imp 123 9604
imp 9600 9605
all 9606
s 163
spec 140 9608 1459
spec 9607 4138 9609
spec 9593 70 9610
+ 161 51
+ 9612 1
= 9613 9339
imp 9614 89
all 9615
imp 9616 89
= 445 9612
imp 9618 89
all 9619
imp 9620 89
+ 2798 51
= 9577 9622
imp 9623 89
all 9624
imp 9625 89
+ 9622 1
= 9627 5
imp 9628 89
all 9629
imp 9630 89
imp 9631 9591
imp 9626 9632
+ 163 51
spec 9607 9634 9609
spec 9633 4138 9635
= 9608 9634
= 444 1
imp 9638 9591
spec 125 9608 1459
spec 9639 9634 9640
+ 51 2537
= 1 9612
= 9612 1
+ 2537 51
+ 1316 1
+ 1 1316
= 9646 9647
spec 15 2537 1459
spec 9648 51 9649
= 9612 8640
refl 9634
law 9652
subst 9651 163 2537 2842 9653
subst 9644 9645 9642 9650 9654
subst 9643 9634 9642 9655 9653
s 2537
+ 1316 51
= 1 9658
= 9658 1
+ 2537 0
s 9661
+ 1316 0
s 9663
= 9664 208
add0 2537
law 9666
refl 9662
law 9668
subst 9665 9661 2537 9667 9669
addS 2537 0
law 9671
subst 9660 9662 9657 9670 9672
refl 9645
law 9674
subst 9659 9645 9657 9673 9675
= 444 208
refl 9608
law 9678
subst 9677 163 2537 2842 9679
subst 9638 9657 9645 9676 9680
subst 9638 9645 9642 9650 9681
subst 9638 9642 9634 9656 9682
mp 9637 9641 9683
mp 9621 9636 9684
+ 161 17
+ 9686 1
= 9687 9339
imp 9688 89
all 9689
imp 9690 89
= 9613 9686
imp 9692 89
all 9693
imp 9694 89
+ 2798 127
= 9627 9696
imp 9697 89
all 9698
imp 9699 89
+ 9696 1
= 9701 5
imp 9702 89
all 9703
imp 9704 89
imp 9705 9631
imp 9700 9706
+ 9594 51
+ 9708 1
= 9709 17
imp 9710 89
all 9711
imp 9712 89
= 9709 5
imp 9714 89
all 9715
imp 9716 89
imp 123 9717
imp 9713 9718
all 9719
+ 163 5
spec 140 9634 1459
spec 9720 9721 9722
spec 9707 4138 9723
= 162 161
imp 9725 89
all 9726
imp 9727 89
+ 2798 1
= 9729 2798
imp 9730 89
all 9731
imp 9732 89
+ 2798 5
= 9627 9734
imp 9735 89
all 9736
imp 9737 89
imp 302 9738
imp 9733 9739
+ 9594 1
= 9741 9594
imp 9742 89
all 9743
imp 9744 89
+ 9594 17
+ 9746 1
+ 9594 5
= 9747 9748
imp 9749 89
all 9750
imp 9751 89
imp 123 9752
imp 9745 9753
all 9754
* 798 580
+ 9756 1
= 9757 127
imp 9758 89
all 9759
imp 9760 89
+ 9756 17
+ 9762 1
= 9763 150
imp 9764 89
all 9765
imp 9766 89
imp 123 9767
imp 9761 9768
all 9769
all 9770
spec 159 163 1459
spec 9771 163 9772
spec 9755 51 9773
spec 9740 5 9774
spec 107 163 1459
mp 9728 9775 9776
mp 443 9777 1459
mp 9695 9724 9778
= 9721 4138
= 9686 1
imp 9781 9705
spec 125 9721 1459
spec 9782 4138 9783
+ 5 2537
= 1 9339
= 9339 1
+ 51 127
* 9788 5
+ 51 142
* 9790 17
= 9791 1
+ 695 163
+ 6540 161
= 9794 1
+ 5 163
+ 17 161
= 9797 25
refl 9796
law 9799
subst 9798 163 2537 2842 9800
+ 1 161
= 9794 9802
spec 56 5 1459
refl 9793
law 9805
subst 9803 695 5 9804 9806
subst 9795 9796 9785 9801 9807
* 9790 1
+ 55 1073
= 9809 9810
spec 8606 127 8607
spec 9811 5 9812
subst 9792 9793 9785 9808 9813
= 9339 2177
= 434 1
+ 127 51
spec 4909 51 4910
+ 142 51
= 1 9819
= 9819 1
s 3560
+ 142 0
s 9823
= 9824 208
refl 9822
law 9826
subst 9825 3560 127 3562 9827
addS 127 0
law 9829
subst 9821 9822 394 9828 9830
refl 9817
law 9832
subst 9820 9817 394 9831 9833
subst 9816 9817 9788 9818 9834
refl 4138
law 9836
subst 9815 394 9788 9835 9837
subst 9787 9789 9785 9814 9838
subst 9786 4138 9785 9839 9837
+ 2537 5
spec 9648 5 9649
= 9686 42
refl 9721
law 9844
subst 9843 163 2537 2842 9845
subst 9781 9841 9785 9842 9846
subst 9781 9785 4138 9840 9847
mp 9780 9784 9848
mp 9691 9779 9849
mp 9617 9685 9850
mp 9575 9611 9851
= 1678 142
imp 9853 89
all 9854
imp 9855 89
= 9583 1071
imp 9857 89
all 9858
imp 9859 89
imp 136 9860
imp 9856 9861
= 4186 580
imp 9863 89
all 9864
imp 9865 89
= 7985 1038
imp 9867 89
all 9868
imp 9869 89
imp 123 9870
imp 9866 9871
all 9872
= 4199 127
imp 9874 89
all 9875
imp 9876 89
= 8056 163
imp 9878 89
all 9879
imp 9880 89
imp 123 9881
imp 9877 9882
all 9883
all 9884
spec 172 394 1459
spec 9885 17 9886
spec 9873 5 9887
spec 9862 1 9888
mp 439 9889 1459
mp 123 9890 1459
mp 9344 9852 9891
intro 9892
intro 9893
intro 9894
gen 9895
gen 9896
gen 9897
gen 9898
mp 456 9571 9899
intro 9900
imp 7301 89
imp 1189 268
imp 9902 9903
imp 338 9904
spec 423 5 1459
spec 9905 1 9906
mp 291 9907 1459
mp 428 8215 1459
mp 8214 9909 8223
intro 9910
mp 419 9908 9911
spec 8990 1 8991
mp 201 9913 1459
mp 202 9912 9914
intro 9915
intro 9916
intro 9917
gen 9918
gen 9919
mp 433 9901 9920
intro 9921
mp 419 8213 1459
mp 119 1459 9923
intro 9924
intro 9925
intro 9926
intro 9927
gen 9928
gen 9929
mp 424 9922 9930
intro 9931
= 374 183
imp 9933 89
all 9934
imp 9935 89
= 7164 368
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
imp 9936 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 416 9946
all 9947
= 374 0
imp 9949 89
all 9950
imp 9951 89
= 298 368
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
imp 9952 9957
imp 9958 89
imp 9959 89
all 9960
imp 9961 89
ind 416
spec 9960 0 1459
mp 357 9964 1459
intro 9965
mp 9962 9963 9966
= 374 434
imp 9968 89
all 9969
imp 9970 89
+ 818 1
= 9972 368
imp 9973 89
all 9974
imp 9975 89
imp 9976 89
imp 9971 9977
imp 9978 89
imp 9979 89
all 9980
imp 9981 89
imp 487 9982
spec 412 5 1459
spec 9983 1 9984
mp 393 9985 1459
mp 410 1459 9986
intro 9987
gen 9988
mp 415 1459 9989
intro 9990
dne 9991
intro 9992
gen 9993
mp 9948 9967 9994
mp 417 9932 9995
intro 9996
= 9270 183
imp 9998 89
all 9999
imp 10000 89
s 6
* 10002 10002
= 7164 10003
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
imp 10001 10008
imp 10009 89
spec 408 208 1459
* 718 718
= 7 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 9283 10017
imp 10018 89
= 8 8771
imp 10020 89
all 10021
imp 10022 89
= 368 1
imp 10023 10024
imp 9283 10025
spec 229 9286 1459
spec 10026 6 10027
imp 7187 89
= 8 394
imp 10030 89
all 10031
imp 10032 89
imp 10029 10033
spec 363 6 1459
spec 10034 9286 10035
mp 9941 10036 1459
mp 10001 10028 10037
mp 390 1459 1459
intro 10039
intro 10040
mp 392 1459 10041
intro 10042
dne 10043
mp 390 10038 10044
spec 381 208 1459
subst 10019 9286 6 10045 10046
mp 10010 10011 10047
intro 10048
mp 410 1459 10049
intro 10050
spec 408 1 1459
= 25 183
imp 10053 89
all 10054
imp 10055 89
imp 136 8787
imp 475 10057
= 9009 17
imp 10059 89
all 10060
imp 10061 89
imp 123 9053
imp 10062 10063
all 10064
spec 140 8803 1459
spec 10065 5 10066
spec 10058 6 10067
mp 386 10068 9436
spec 117 5 1459
mp 10056 10069 10070
mp 9936 1459 10071
mp 9940 10072 1459
intro 10073
mp 9943 10052 10074
intro 10075
mp 410 1459 10076
intro 10077
mp 9941 10051 10078
intro 10079
dne 10080
intro 10081
gen 10082
gen 10083
mp 413 9997 10084
intro 10085
spec 107 8803 1459
mp 378 1459 10087
spec 372 1 1459
mp 372 10088 10089
intro 10090
gen 10091
mp 382 10086 10092
intro 10093
s 8803
+ 1 1
+ 10095 10096
= 10097 9286
spec 370 10096 1459
+ 5 5
+ 366 10100
= 10101 1
+ 1 8803
+ 1 10103
+ 51 10104
= 1 368
* 298 298
* 8552 8552
= 10108 1
+ 298 10103
spec 8556 1 8557
spec 8555 10103 10111
* 1 298
+ 8580 10113
* 51 8552
* 5 8552
+ 10115 10116
= 10117 1
+ 298 10113
+ 8552 10116
= 10120 8553
= 10116 1
+ 52 8803
* 5 51
+ 10124 365
+ 1 365
= 10125 10126
spec 53 1 1459
refl 10123
law 10129
subst 10127 52 1 10128 10130
* 5 298
+ 10124 59
= 10132 10133
spec 74 1 1459
spec 73 51 10135
spec 10134 1 10136
subst 10122 10123 10103 10131 10137
refl 10119
law 10139
subst 10121 10113 10103 10138 10140
+ 1 10116
= 10117 10142
= 10115 1
+ 350 695
= 10145 1
+ 51 55
+ 51 695
= 10148 298
refl 10147
law 10150
subst 10149 55 1 9498 10151
+ 1 695
= 10145 10153
refl 8581
law 10155
subst 10154 350 51 8570 10156
subst 10146 10147 298 10152 10157
spec 8582 1 8588
subst 10144 8581 298 10158 10159
refl 10114
law 10161
subst 10143 8580 298 10160 10162
subst 10118 10119 10110 10141 10163
spec 8606 1 8607
spec 8605 298 10165
subst 10109 10114 10110 10164 10166
subst 10109 10110 10105 10112 10167
* 298 208
* 8552 6
= 10170 8603
refl 10169
law 10172
subst 10171 208 298 9505 10173
* 1 6
= 368 10175
refl 9286
law 10177
subst 10176 208 298 9505 10178
subst 10024 10169 10107 10174 10179
subst 10024 10107 10105 10168 10180
subst 10106 9286 10105 10181 10178
+ 51 8803
+ 10183 10096
+ 51 365
+ 10185 10100
= 10186 1
+ 8803 10096
+ 51 10188
+ 365 10100
+ 51 10190
= 10191 298
= 10190 1
+ 8803 1
+ 1 10194
+ 365 5
+ 5 10196
= 10197 8
= 374 10126
spec 15 8803 1459
spec 10199 1 10200
refl 10195
law 10202
subst 10198 10194 10103 10201 10203
+ 365 8
+ 5 374
= 10205 10206
+ 470 8
+ 5 471
= 10208 10209
all 10210
spec 34 8803 1459
spec 10211 1 10212
spec 10207 1 10213
subst 10193 10195 10104 10204 10214
refl 10189
law 10216
subst 10192 10188 10104 10215 10217
+ 10185 1
+ 51 374
= 10219 10220
spec 8556 8803 8557
spec 10221 10096 10222
subst 10187 10189 10105 10218 10223
+ 1 10100
= 10101 10225
= 366 1
+ 8803 51
spec 10199 51 10200
+ 365 51
= 1 10230
= 10230 1
+ 8803 0
s 10233
+ 365 0
s 10235
= 10236 208
add0 8803
law 10238
refl 10234
law 10240
subst 10237 10233 8803 10239 10241
addS 8803 0
law 10243
subst 10232 10234 10095 10242 10244
refl 10228
law 10246
subst 10231 10228 10095 10245 10247
subst 10227 10228 10183 10229 10248
refl 10097
law 10250
subst 10226 10095 10183 10249 10251
subst 10102 10184 10105 10224 10252
subst 10102 10105 9286 10182 10253
mp 10098 10099 10254
intro 10255
gen 10256
mp 373 10094 10257
intro 10258
mp 201 1459 8111
intro 10260
dne 10261
intro 10262
gen 10263
gen 10264
mp 364 10259 10265
intro 10266
spec 225 1 1459
spec 224 5 10268
mp 219 10269 6045
imp 1188 136
spec 125 5 1459
spec 10271 1 10272
subst 261 1 5 1459 1790
mp 119 10273 10274
mp 123 1459 10275
intro 10276
mp 269 10270 10277
intro 10278
gen 10279
gen 10280
mp 360 10267 10281
intro 10282
+ 344 0
= 10284 0
spec 347 0 1459
= 10284 1
+ 0 0
add0 0
law 10289
= 10284 8528
mul0 0
law 10292
refl 10284
law 10294
subst 10291 344 0 10293 10295
subst 10287 10288 0 10290 10296
mp 10285 10286 10297
intro 10298
mp 349 1459 10299
= 8508 350
spec 352 0 1459
= 8508 1
= 1 350
refl 350
law 10305
subst 10304 350 51 8570 10306
subst 10303 51 350 10307 8512
mp 10301 10302 10308
intro 10309
mp 354 10300 10310
intro 10311
mp 357 10283 10312
intro 10313
= 2436 17
spec 5771 59 1459
* 580 69
= 10317 1
* 2646 5
= 10319 1
= 10319 64
refl 2435
law 10322
subst 10321 1071 127 1459 10323
subst 10320 330 17 1459 10324
= 1 10319
* 580 70
= 2647 10327
* 2655 1
* 714 59
= 10329 10330
all 10331
spec 86 142 1459
spec 10332 5 10333
spec 10328 1 10334
subst 10326 2435 2436 10335 10323
subst 10318 2435 17 10325 10336
mp 10315 10316 10337
intro 10338
mp 5773 1459 10339
intro 10340
gen 10341
mp 333 1459 10342
intro 10343
dne 10344
mp 2187 1459 10345
intro 10346
gen 10347
mp 333 1459 10348
intro 10349
dne 10350
intro 10351
intro 10352
gen 10353
gen 10354
gen 10355
mp 343 10314 10356
intro 10357
spec 280 1 1459
mp 254 10359 1459
mp 268 10360 1459
imp 929 89
imp 254 10362
imp 10363 89
imp 10364 89
imp 510 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
spec 10368 1 1459
spec 295 5 8962
mp 258 10372 1459
= 0 5
spec 4393 5 4394
spec 8976 5 8977
mp 8974 10376 8979
mp 428 10377 1459
mp 443 10375 10378
mp 10374 10379 2761
intro 10380
mp 293 10373 10381
mp 206 10382 4330
intro 10383
mp 3172 4329 10384
mp 302 8328 10385
mp 8127 10386 8334
mp 254 1459 10387
mp 293 8166 10381
mp 219 10269 10389
mp 269 10390 1459
mp 317 10388 10391
intro 10392
mp 320 6150 10393
intro 10394
mp 323 10371 10395
intro 10396
intro 10397
mp 269 1459 1459
intro 10399
intro 10400
mp 271 1459 10401
intro 10402
dne 10403
mp 269 10398 10404
intro 10405
mp 260 1459 1459
intro 10407
intro 10408
mp 271 1459 10409
intro 10410
dne 10411
mp 260 10406 10412
intro 10413
mp 272 1459 1459
intro 10415
intro 10416
mp 274 1459 10417
intro 10418
dne 10419
mp 272 10414 10420
intro 10421
mp 274 1459 6152
intro 10423
dne 10424
mp 258 10422 10425
intro 10426
mp 275 10427 1459
mp 10370 1459 10428
intro 10429
gen 10430
mp 277 10361 10431
intro 10432
dne 10433
intro 10434
intro 10435
gen 10436
mp 329 10358 10437
intro 10438
= 3509 17
imp 10440 89
all 10441
imp 10442 89
= 128 163
imp 10444 89
all 10445
imp 10446 89
= 143 161
imp 10448 89
all 10449
imp 10450 89
= 162 5
imp 10452 89
all 10453
imp 10454 89
imp 10455 3142
imp 10451 10456
imp 123 5888
imp 5815 10458
all 10459
spec 140 17 1459
spec 10460 70 10461
spec 10457 5 10462
= 143 1071
imp 10464 89
all 10465
imp 10466 89
imp 302 10467
spec 308 17 1459
spec 10468 1 10469
mp 302 10470 4333
mp 10447 10463 10471
imp 4810 10455
spec 125 70 1459
spec 10473 5 10474
mp 288 10475 1459
mp 10443 10472 10476
intro 10477
= 163 330
subst 10479 1 0 1459 2389
subst 4810 3549 0 3565 10480
subst 1188 70 0 10481 4823
mp 292 1459 10482
intro 10483
mp 207 10478 10484
mp 132 1459 10485
intro 10486
gen 10487
mp 290 1459 10488
intro 10489
dne 10490
intro 10491
intro 10492
gen 10493
gen 10494
mp 313 10439 10495
intro 10496
+ 2300 1
= 10498 69
imp 10499 89
all 10500
imp 10501 89
= 25 2300
imp 10503 89
all 10504
imp 10505 89
* 127 51
= 128 10507
imp 10508 89
all 10509
imp 10510 89
+ 10507 1
= 10512 5
imp 10513 89
all 10514
imp 10515 89
imp 10516 136
imp 10511 10517
= 143 17
imp 10519 89
all 10520
imp 10521 89
imp 123 3142
imp 10522 10523
all 10524
spec 140 5 1459
spec 10525 10124 10526
spec 10518 59 10527
= 5 10124
spec 10271 10124 10272
= 1 2300
refl 10124
law 10532
subst 10531 10124 5 8994 10533
mp 10529 10530 10534
mp 10506 10528 10535
= 10512 163
imp 10537 89
all 10538
imp 10539 89
imp 302 10540
imp 3013 10541
= 162 1071
imp 10543 89
all 10544
imp 10545 89
imp 123 10546
imp 9172 10547
all 10548
spec 9100 5 9101
spec 10549 51 10550
spec 10542 1 10551
mp 3009 10552 3035
mp 302 10553 1459
mp 10502 10536 10554
intro 10555
gen 10556
gen 10557
mp 309 10497 10558
intro 10559
mp 206 1459 8193
intro 10561
intro 10562
intro 10563
gen 10564
gen 10565
mp 297 10560 10566
intro 10567
spec 49 1 1459
= 1 3772
refl 48
law 10571
subst 10570 48 5 1459 10572
subst 1188 48 0 10569 10573
mp 292 1459 10574
intro 10575
gen 10576
mp 284 1459 10577
intro 10578
dne 10579
intro 10580
gen 10581
mp 287 10568 10582
intro 10583
imp 515 89
imp 10585 89
imp 260 10586
imp 10587 89
imp 10588 89
imp 510 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
spec 10592 1 1459
mp 269 10407 1459
intro 10596
mp 272 6150 10597
intro 10598
mp 275 10595 10599
intro 10600
mp 10594 1459 10601
intro 10602
dne 10603
intro 10604
intro 10605
gen 10606
mp 264 8131 10607
intro 10608
mp 267 1459 10609
intro 10610
dne 10611
intro 10612
intro 10613
gen 10614
mp 281 10584 10615
intro 10616
+ 17 51
+ 10618 1
= 10619 9480
imp 10620 89
all 10621
imp 10622 89
= 5795 18
imp 10624 89
all 10625
imp 10626 89
imp 10627 10522
all 10628
spec 181 5 1459
spec 10629 1 10630
spec 179 51 10631
= 184 9480
imp 10633 89
all 10634
imp 10635 89
= 10619 183
imp 10637 89
all 10638
imp 10639 89
+ 9817 1
= 10641 394
imp 10642 89
all 10643
imp 10644 89
= 10641 5
imp 10646 89
all 10647
imp 10648 89
imp 3152 10649
imp 10645 10650
+ 9819 1
= 10652 17
imp 10653 89
all 10654
imp 10655 89
= 10652 5
imp 10657 89
all 10658
imp 10659 89
imp 123 10660
imp 10656 10661
all 10662
spec 140 9480 1459
spec 10663 6 10664
spec 10651 8640 10665
= 9480 6
= 10618 1
imp 10668 10649
spec 125 9480 1459
spec 10669 6 10670
spec 3691 51 3692
= 1 10618
+ 17 0
s 10674
= 10675 208
refl 9484
law 10677
subst 10676 4825 5 4827 10678
addS 5 0
law 10680
subst 10668 9484 6 10679 10681
refl 9480
law 10683
subst 10673 9480 6 10682 10684
subst 7182 9480 8552 10672 10685
subst 7243 6 8552 10686 7245
subst 10668 8552 6 10687 10672
mp 10667 10671 10688
mp 10640 10666 10689
= 7 9480
imp 10691 89
all 10692
imp 10693 89
spec 8916 8640 8917
mp 188 10695 1459
= 208 8640
spec 9473 8640 9474
subst 9481 8640 298 9479 9495
subst 9472 298 8640 10699 9505
mp 10697 10698 10700
mp 10694 10696 10701
mp 10636 10690 10702
mp 10623 10632 10703
intro 10704
gen 10705
gen 10706
mp 248 10617 10707
intro 10708
= 236 235
= 235 2794
imp 10711 3208
imp 9075 10712
= 2794 236
imp 10714 1187
imp 10522 10715
all 10716
spec 241 5 1459
spec 10717 17 10718
spec 10713 1 10719
mp 1265 10720 9110
* 127 6
= 1 10722
refl 235
law 10724
subst 10723 235 236 1459 10725
mp 10710 10721 10726
subst 515 5 17 10727 2760
mp 37 1459 10728
intro 10729
= 2794 235
imp 10731 7610
imp 147 10732
* 142 208
= 10734 236
imp 10735 3846
imp 5815 10736
all 10737
spec 241 17 1459
spec 10738 5 10739
spec 10733 1 10740
mp 132 10741 1459
mp 237 10742 1459
mp 37 1459 10743
intro 10744
mp 9105 10730 10745
intro 10746
dne 10747
intro 10748
gen 10749
gen 10750
gen 10751
mp 245 10709 10752
intro 10753
= 10175 0
= 142 143
= 1 9823
refl 3560
law 10758
subst 10757 3560 127 3562 10759
subst 10756 0 1 4397 10760
subst 5909 128 17 1459 10761
intro 10762
= 7239 0
+ 2265 1
= 10765 0
imp 10766 206
spec 233 64 1459
spec 10767 1 10768
+ 2265 5
= 10770 1
* 5 183
= 1 10772
mulS 1 5
law 10774
refl 10175
law 10776
subst 10773 10175 7239 10775 10777
subst 10771 10175 0 1459 10778
mp 10764 10769 10779
mp 206 10763 10780
intro 10781
+ 10722 10175
+ 10722 0
= 10783 10784
+ 1 10772
= 10786 8528
= 10772 0
imp 10787 10788
* 17 394
+ 1 10790
= 10791 13
= 10790 5
imp 10792 10793
all 10794
spec 46 10175 1459
spec 10795 0 10796
spec 10789 10722 10797
* 142 183
+ 10799 10772
= 10800 1
* 128 6
* 5670 183
= 10803 1
* 17 6
* 127 183
= 10806 1
+ 10799 0
= 1 10808
add0 10722
law 10810
refl 10784
law 10812
subst 10809 10784 10722 10811 10813
= 1 10799
refl 10722
law 10816
subst 10815 10722 10805 1459 10817
subst 10807 10722 10784 10814 10818
* 1 183
= 10803 10820
refl 10802
law 10822
subst 10821 128 17 1459 10823
subst 10804 10805 10784 10819 10824
+ 2537 127
+ 64 10826
+ 1 10827
= 1 10803
* 5322 8552
+ 5 142
+ 51 17
* 10831 10832
= 10833 1
+ 1 64
+ 10835 10826
+ 5 2265
+ 10837 1
+ 5 10765
= 10838 10839
spec 23 1 1459
spec 22 64 10841
spec 10840 10826 10842
* 1 8552
* 127 8552
+ 10844 10845
* 5 10832
* 142 10832
+ 10847 10848
= 10849 1
+ 10835 10845
+ 10837 10848
= 10852 10838
= 10848 1
+ 127 2537
spec 4909 2537 4910
+ 10507 163
+ 2332 161
= 10858 1
+ 127 163
+ 142 161
= 10861 143
refl 10860
law 10863
subst 10862 163 2537 2842 10864
= 10858 9802
spec 53 127 1459
refl 10857
law 10868
subst 10866 10507 127 10867 10869
subst 10859 10860 10855 10865 10870
* 142 298
+ 2332 1073
= 10872 10873
* 580 8
+ 1038 1040
= 10875 10876
all 10877
spec 74 127 1459
spec 10878 51 10879
spec 10874 5 10880
subst 10854 10857 10855 10871 10881
subst 10854 10855 10826 10856 10882
refl 10851
law 10884
subst 10853 10845 10826 10883 10885
+ 1 10848
= 10849 10887
= 10847 1
+ 52 64
+ 10124 2265
+ 1 2265
= 10891 10892
refl 10890
law 10894
subst 10893 52 1 10128 10895
spec 10134 5 10136
subst 10889 10890 10835 10896 10897
refl 10846
law 10899
subst 10888 10844 10835 10898 10900
subst 10850 10851 10836 10886 10901
* 10831 1
+ 59 1073
= 10903 10904
spec 80 1 1459
spec 79 127 10906
spec 10905 8552 10907
subst 10834 10846 10836 10902 10908
subst 10834 10836 10828 10843 10909
* 5322 6
* 10831 183
= 10912 10903
refl 10911
law 10914
subst 10913 6 8552 10686 10915
spec 4909 1 4910
subst 10821 128 5322 10917 10823
subst 10804 10911 10830 10916 10918
subst 10804 10830 10828 10910 10919
subst 10829 10802 10828 10920 10823
+ 10826 10835
+ 1316 142
+ 10923 10837
= 10924 1
+ 64 127
+ 1 10926
+ 2537 10927
+ 2265 142
+ 5 10929
+ 1316 10930
= 10931 1
+ 2537 10926
+ 1 10933
+ 1316 10929
+ 5 10935
= 10936 8
+ 1316 10765
+ 2265 9646
= 10938 10939
+ 2495 8
+ 2495 1
+ 5 10942
= 10941 10943
all 10944
spec 34 2537 1459
spec 10945 64 10946
spec 10940 127 10947
refl 10934
law 10949
subst 10937 10933 10827 10948 10950
+ 1316 8
+ 5 9646
= 10952 10953
spec 10945 1 10946
spec 10954 10926 10955
subst 10932 10934 10828 10951 10956
+ 127 10835
+ 2537 10958
+ 142 10837
+ 1316 10960
= 10961 9646
= 10960 1
+ 127 64
+ 1 10964
+ 142 2265
+ 5 10966
= 10967 8
spec 4909 64 4910
refl 10965
law 10970
subst 10968 10964 10926 10969 10971
+ 142 8
+ 5 143
= 10973 10974
+ 580 8
+ 5 4089
= 10976 10977
all 10978
spec 34 127 1459
spec 10979 1 10980
spec 10975 64 10981
subst 10963 10965 10927 10972 10982
refl 10959
law 10984
subst 10962 10958 10927 10983 10985
+ 10923 1
+ 1316 143
= 10987 10988
+ 2495 5
+ 10990 1
= 10991 10941
all 10992
spec 23 2537 1459
spec 10993 127 10994
spec 10989 10835 10995
subst 10925 10959 10928 10986 10996
subst 10925 10928 10828 10957 10997
+ 10826 10175
+ 10923 10772
= 11000 10987
= 10772 1
= 10772 59
subst 11003 6 8552 10686 10777
subst 11002 10844 10835 10898 11004
refl 10999
law 11006
subst 11001 10175 10835 11005 11007
= 10800 10786
= 10799 1
= 10799 1073
subst 11011 6 8552 10686 10817
subst 11010 10845 10826 10883 11012
refl 10783
law 11014
subst 11009 10722 10826 11013 11015
subst 10801 10999 10922 11008 11016
subst 10801 10922 10828 10998 11017
subst 10801 10828 10802 10921 11018
subst 10801 10802 10784 10825 11019
mp 10785 10798 11020
mp 10755 10782 11021
mp 7610 1459 11022
intro 11023
gen 11024
mp 131 1459 11025
intro 11026
dne 11027
intro 11028
intro 11029
gen 11030
gen 11031
gen 11032
mp 242 10754 11033
intro 11034
+ 5 208
= 11036 0
= 208 0
imp 11037 11038
imp 232 11039
all 11040
= 8528 0
imp 11042 4375
ind 232
mp 11043 11044 4391
= 9 0
nz 8
law 11047
s 18
= 11049 1
+ 17 6
= 1 11051
addS 5 1
law 11053
refl 11036
law 11055
subst 11052 11036 9 11054 11056
subst 11050 11036 0 1459 11057
mp 11046 11048 11058
intro 11059
dne 11060
intro 11061
intro 11062
gen 11063
mp 11041 11045 11064
gen 11065
mp 234 11035 11066
intro 11067
spec 6688 1 6689
spec 3154 5 11069
imp 1189 3152
imp 136 11071
spec 225 5 1459
spec 11072 1 11073
mp 123 11074 1459
mp 202 11075 1459
mp 201 11070 11076
mp 219 11077 1459
mp 9386 9387 11078
intro 11079
dne 11080
intro 11081
intro 11082
gen 11083
gen 11084
mp 230 11068 11085
intro 11086
mp 207 6385 1459
spec 437 1 1459
+ 434 5
= 11090 1
= 1 148
refl 150
law 11093
subst 11092 150 17 1459 11094
subst 945 17 150 11095 4433
= 11090 143
+ 51 5322
+ 127 208
+ 142 6
= 1 11100
= 11100 1
+ 127 298
+ 142 8552
= 11104 1
+ 51 128
+ 51 5670
= 11107 298
refl 11106
law 11109
subst 11108 128 5322 10917 11110
+ 142 298
+ 51 143
= 11112 11113
spec 10979 51 10980
spec 11114 1 11115
subst 11105 11106 11098 11111 11116
= 11100 143
refl 11099
law 11119
subst 11118 208 298 9505 11120
subst 11102 11103 11098 11117 11121
subst 11101 11099 11098 11122 11120
+ 9788 1
+ 9790 5
= 11125 1
+ 9790 1
= 11127 11113
spec 8556 127 8557
spec 11128 1 11129
subst 11126 11106 11098 11111 11130
= 11090 13
refl 480
law 11133
subst 11132 394 9788 9835 11134
subst 11091 11124 11098 11131 11135
subst 11091 11098 11099 11123 11136
subst 11097 208 5 6289 11137
subst 11091 150 17 11096 11138
mp 3145 11089 11139
intro 11140
mp 439 1459 11141
intro 11142
gen 11143
mp 211 11088 11144
intro 11145
dne 11146
mp 3148 1459 11147
intro 11148
= 127 128
= 1 3560
add0 17
law 11152
refl 10674
law 11154
subst 11151 10674 17 11153 11155
subst 11150 0 1 4397 11156
subst 3820 25 5 1459 11157
mp 37 1459 11158
intro 11159
dne 11160
mp 3148 1459 11161
intro 11162
mp 207 11149 11163
intro 11164
dne 11165
mp 3148 1459 11166
intro 11167
gen 11168
mp 122 1459 11169
intro 11170
dne 11171
intro 11172
intro 11173
gen 11174
gen 11175
mp 226 11087 11176
intro 11177
= 8 183
imp 11179 89
all 11180
imp 11181 89
imp 361 11182
all 11183
imp 221 11184
all 11185
imp 112 89
imp 11187 911
all 11188
ind 221
mp 112 1459 4328
intro 11191
dne 11192
intro 11193
gen 11194
mp 11189 11190 11195
= 8 434
imp 11197 89
all 11198
imp 11199 89
spec 190 1 1459
spec 189 17 11201
spec 9107 1 1459
imp 3142 4072
spec 190 17 1459
spec 11204 1 11205
mp 136 11206 1459
subst 4044 208 5 6289 11207
mp 3148 1459 11208
intro 11209
mp 6037 11203 11210
mp 6041 11202 11211
subst 11200 208 5 6289 11212
mp 3044 1459 11213
intro 11214
gen 11215
mp 211 11088 11216
intro 11217
dne 11218
mp 11182 1459 11219
intro 11220
spec 112 6 1459
subst 10033 0 1 4397 11222
mp 11182 1459 11223
intro 11224
mp 207 11221 11225
intro 11226
dne 11227
intro 11228
gen 11229
intro 11230
gen 11231
mp 11186 11196 11232
mp 222 11178 11233
intro 11234
imp 11038 89
= 6 208
imp 11237 89
all 11238
imp 11239 89
imp 11236 11240
imp 213 11241
all 11242
imp 4375 89
= 0 208
imp 11245 89
all 11246
imp 11247 89
imp 11244 11248
ind 213
mp 4375 1459 3180
intro 11251
dne 11252
intro 11253
mp 11249 11250 11254
= 208 208
spec 11238 1 1459
refl 208
law 11258
mp 11256 11257 11259
intro 11260
intro 11261
intro 11262
gen 11263
mp 11243 11255 11264
mp 214 11235 11265
intro 11266
mp 201 11070 1459
spec 125 1 1459
spec 124 5 11269
subst 515 5 1 1459 2760
mp 261 11270 11271
mp 219 11268 11272
mp 9386 9387 11273
intro 11274
intro 11275
gen 11276
gen 11277
mp 205 11267 11278
intro 11279
nz 1
law 11281
= 11036 4825
+ 1 6
= 11284 8528
= 6 0
imp 11285 11286
+ 1 183
= 11288 13
= 183 5
imp 11289 11290
all 11291
spec 46 208 1459
spec 11292 0 11293
spec 11287 5 11294
= 11051 1
+ 183 5
= 11297 1
= 1 10674
refl 4825
law 11300
subst 11299 4825 5 4827 11301
subst 11298 5 4825 11302 1459
+ 51 13
= 1 11297
+ 10832 5
= 11306 1
+ 51 18
= 11308 298
refl 8554
law 11310
subst 11309 8 13 5756 11311
+ 10832 1
+ 51 25
= 11313 11314
spec 8556 5 8557
spec 11315 1 11316
subst 11307 8554 11304 11312 11317
= 11297 13
refl 7
law 11320
subst 11319 6 8552 10686 11321
subst 11298 8553 11304 11318 11322
subst 11305 7 11304 11323 11321
+ 5 298
+ 17 8552
= 11326 1
+ 17 298
= 11328 11314
+ 127 8
+ 5 128
= 11330 11331
all 11332
spec 34 5 1459
spec 11333 51 11334
spec 11329 1 11335
subst 11327 8554 11304 11312 11336
= 11051 25
subst 11338 208 298 9505 11056
subst 11296 11325 11304 11337 11339
subst 11296 11304 7 11324 11340
subst 11296 7 4825 11303 11341
mp 11283 11295 11342
mp 11038 11282 11343
mp 89 1459 11344
intro 11345
gen 11346
mp 194 1459 11347
intro 11348
dne 11349
intro 11350
gen 11351
mp 197 11280 11352
intro 11353
spec 4109 1 1459
+ 394 5
= 11356 208
= 1 150
refl 25
law 11359
subst 11358 25 5 1459 11360
subst 515 5 25 11361 2760
= 11356 1
+ 51 42
s 25
s 150
= 1 11366
= 11366 1
+ 42 51
+ 5287 51
= 11370 1
+ 1 10832
= 11325 8554
spec 34 1 1459
spec 33 51 11374
spec 11373 17 11375
+ 1 10618
+ 5 9817
= 11378 8
spec 5323 51 5324
refl 11377
law 11381
subst 11379 10618 10832 11380 11382
+ 5287 1
= 11384 11331
spec 22 17 10841
spec 11385 51 11386
subst 11371 11377 11372 11383 11387
subst 11371 11372 11364 11376 11388
s 42
= 1 11370
+ 42 0
s 11392
+ 5287 0
s 11394
= 11395 208
add0 42
law 11397
refl 11393
law 11399
subst 11396 11392 42 11398 11400
addS 42 0
law 11402
subst 11371 11393 11390 11401 11403
refl 11369
law 11405
subst 11391 11369 11390 11404 11406
= 11366 208
refl 11365
law 11409
subst 11408 25 42 5325 11410
subst 11368 11390 11369 11407 11411
subst 11368 11369 11364 11389 11412
subst 11367 11365 11364 11413 11410
+ 9788 5
= 11415 1
+ 51 150
= 11417 298
refl 11314
law 11419
subst 11418 25 42 5325 11420
= 11124 11106
spec 8556 17 8557
spec 11422 1 11423
subst 11416 11314 11364 11421 11424
= 11356 13
= 394 1
= 1 9817
= 9817 1
= 9822 208
refl 10675
law 11431
subst 11430 10674 17 11153 11432
addS 17 0
law 11434
subst 11429 10675 183 11433 11435
refl 10618
law 11437
subst 11428 10618 183 11436 11438
subst 11427 10618 10832 11380 11439
refl 184
law 11441
subst 11426 183 10832 11440 11442
subst 11363 11313 11364 11425 11443
subst 11363 11364 11365 11414 11444
subst 11357 25 5 11362 11445
mp 185 11355 11446
intro 11447
mp 4111 1459 11448
intro 11449
gen 11450
mp 122 1459 11451
intro 11452
dne 11453
intro 11454
gen 11455
gen 11456
mp 191 11354 11457
intro 11458
spec 145 1 1459
+ 128 5
= 11461 18
= 5795 128
= 5670 127
imp 11463 11464
+ 580 17
+ 11466 1
= 11467 8
= 11466 5
imp 11468 11469
all 11470
spec 40 128 1459
spec 11471 17 11472
spec 11465 5 11473
+ 5670 17
= 11475 1
+ 1 5287
+ 148 5
= 1 11478
= 11478 1
+ 5589 5
= 11481 1
+ 5 5322
spec 11333 1 11334
spec 32 127 11484
+ 17 5670
= 11486 25
refl 11331
law 11488
subst 11487 128 5322 10917 11489
+ 5589 1
+ 17 143
= 11491 11492
= 174 11330
all 11494
spec 23 5 1459
spec 11495 127 11496
spec 11493 1 11497
subst 11482 11331 11483 11490 11498
subst 11482 11483 11477 11485 11499
= 11478 13
refl 174
law 11502
subst 11501 150 5287 5614 11503
subst 11480 11384 11477 11500 11504
subst 11479 174 11477 11505 11503
+ 5322 5
+ 10831 17
= 11508 1
+ 1 150
+ 5 148
= 11511 8
refl 11510
law 11513
subst 11512 150 5287 5614 11514
+ 10831 1
= 11516 10974
spec 22 127 10841
spec 11517 5 11518
subst 11509 11510 11477 11515 11519
= 11475 42
refl 11461
law 11522
subst 11521 128 5322 10917 11523
subst 11476 11507 11477 11520 11524
subst 11476 11477 174 11506 11525
subst 11476 174 18 1459 11526
mp 11462 11474 11527
mp 129 11460 11528
intro 11529
mp 147 1459 11530
intro 11531
gen 11532
mp 177 1459 11533
intro 11534
dne 11535
intro 11536
gen 11537
gen 11538
gen 11539
mp 182 11459 11540
intro 11541
= 9729 161
imp 11543 89
all 11544
imp 11545 89
= 9741 2798
imp 11547 89
all 11548
imp 11549 89
+ 2537 1073
+ 2798 11551
= 11552 161
spec 11548 11551 1459
+ 1316 64
+ 9594 11555
= 11556 897
+ 714 17
= 1 11558
refl 5806
law 11560
subst 11559 5806 142 1459 11561
subst 1464 142 5806 11562 4234
* 11558 5
+ 1316 11564
+ 9594 11565
* 11558 1
= 11566 11567
= 1 5670
refl 128
law 11570
subst 11569 128 17 1459 11571
subst 945 17 128 11572 4433
= 11566 1
+ 2537 2495
+ 1966 11575
+ 64 11576
* 5806 128
* 11558 5670
= 1 11579
= 11579 1
+ 5 580
* 11582 5322
+ 17 714
* 11584 10831
= 11585 1
+ 64 2537
+ 1966 2495
+ 11587 11588
+ 2265 1316
+ 715 2505
+ 11590 11591
= 11592 1
+ 2537 11588
+ 64 11594
+ 1316 11591
+ 2265 11596
= 11597 10765
+ 715 1
+ 1316 11599
+ 715 9646
= 11600 11601
spec 10945 1966 10946
spec 11602 2495 11603
refl 11595
law 11605
subst 11598 11594 11576 11604 11606
+ 11590 1
= 11608 10939
+ 1321 5
+ 11610 1
+ 1321 8
= 11611 11612
all 11613
spec 23 64 1459
spec 11614 2537 11615
spec 11609 11588 11616
subst 11593 11595 11577 11607 11617
* 5 5322
* 580 5322
+ 11619 11620
* 17 10831
* 714 10831
+ 11622 11623
= 11624 1
+ 11587 11620
+ 11590 11623
= 11627 11608
= 11623 1
+ 1040 2798
+ 2655 9594
= 11631 1
+ 1966 2798
+ 715 9594
= 11634 11599
= 2009 4927
spec 66 580 1459
spec 11636 127 11637
refl 11633
law 11639
subst 11635 2798 2495 11638 11640
+ 1 9594
= 11631 11642
spec 11636 1 11637
refl 11630
law 11645
subst 11643 1040 1966 11644 11646
subst 11632 11633 11588 11641 11647
* 714 8
+ 2655 2009
= 11649 11650
spec 6096 1 6097
spec 11651 127 11652
subst 11629 11630 11588 11648 11653
refl 11626
law 11655
subst 11628 11620 11588 11654 11656
+ 1 11623
= 11624 11658
= 11622 1
+ 59 2537
+ 69 1316
= 11662 9647
refl 11661
law 11664
subst 11663 59 64 2180 11665
* 127 8
+ 163 330
= 11667 11668
all 11669
spec 74 5 1459
spec 11670 1 11671
spec 72 127 11672
subst 11660 11661 11587 11666 11673
refl 11621
law 11675
subst 11659 11619 11587 11674 11676
subst 11625 11626 11589 11657 11677
* 11584 1
+ 70 2009
= 11679 11680
* 150 1
+ 330 59
= 11682 11683
all 11684
spec 80 5 1459
spec 11685 580 11686
spec 11681 5322 11687
subst 11586 11621 11589 11678 11688
subst 11586 11589 11577 11618 11689
* 11582 128
* 11584 5670
= 11692 11679
refl 11691
law 11694
subst 11693 128 5322 10917 11695
* 1 5670
= 11579 11697
spec 5394 5 5395
refl 11578
law 11700
subst 11698 5806 11582 11699 11701
subst 11581 11691 11583 11696 11702
subst 11581 11583 11577 11690 11703
subst 11580 11578 11577 11704 11701
+ 1966 2537
+ 64 11706
+ 2495 11707
+ 715 1316
+ 2265 11709
+ 2505 11710
= 11711 1
+ 2495 11706
+ 64 11713
+ 2505 11709
+ 2265 11715
= 11716 10765
= 11715 1
+ 2495 2537
+ 1966 11719
+ 2505 1316
+ 715 11721
= 11722 11599
+ 2505 1
+ 1 2505
= 11724 11725
spec 15 2495 1459
spec 11726 2537 11727
refl 11720
law 11729
subst 11723 11719 11575 11728 11730
+ 2505 11599
+ 715 11724
= 11732 11733
+ 2604 8
+ 2604 1
+ 5 11736
= 11735 11737
all 11738
spec 34 2495 1459
spec 11739 1966 11740
spec 11734 2537 11741
subst 11718 11720 11576 11731 11742
refl 11714
law 11744
subst 11717 11713 11576 11743 11745
+ 2505 10765
+ 2265 11724
= 11747 11748
spec 11739 64 11740
spec 11749 11706 11750
subst 11712 11714 11577 11746 11751
* 5806 1
+ 2537 11753
+ 2495 11754
+ 2505 11565
= 11756 11724
= 11565 1
+ 64 1966
+ 2537 11759
+ 2265 715
+ 1316 11761
= 11762 1
+ 2537 1966
+ 64 11764
+ 1316 715
+ 2265 11766
= 11767 10765
spec 9648 1966 9649
refl 11765
law 11770
subst 11768 11764 11706 11769 11771
spec 10940 1966 10947
subst 11763 11765 11707 11772 11773
= 11565 9646
= 11564 1
* 11582 1
* 11584 5
= 11778 1
+ 59 1040
+ 69 2655
= 11781 1
+ 64 1040
+ 2265 2655
= 11784 10765
refl 11783
law 11786
subst 11785 1040 1966 11644 11787
= 11781 6065
refl 11780
law 11790
subst 11789 59 64 2180 11791
subst 11782 11783 11759 11788 11792
spec 11681 1 11687
subst 11779 11780 11759 11793 11794
= 11564 64
refl 11753
law 11797
subst 11796 5806 11582 11699 11798
subst 11776 11777 11759 11795 11799
refl 11754
law 11801
subst 11775 11753 11759 11800 11802
subst 11758 11760 11707 11774 11803
refl 11755
law 11805
subst 11757 11754 11707 11804 11806
+ 1 11565
= 11566 11808
+ 2798 11754
refl 11810
law 11811
subst 11809 2798 2495 11638 11812
subst 11574 11755 11708 11807 11813
subst 11574 11708 11577 11752 11814
subst 11574 11577 11578 11705 11815
subst 11568 128 17 11573 11816
subst 11557 5806 142 11563 11817
mp 11553 11554 11818
intro 11819
mp 11550 1459 11820
intro 11821
gen 11822
mp 131 1459 11823
intro 11824
dne 11825
mp 11546 1459 11826
intro 11827
gen 11828
mp 146 1459 11829
intro 11830
dne 11831
intro 11832
intro 11833
gen 11834
gen 11835
gen 11836
gen 11837
mp 173 11542 11838
intro 11839
+ 580 127
+ 11841 1
= 11842 148
imp 11843 89
all 11844
imp 11845 89
+ 714 142
+ 11847 1
= 11848 11841
imp 11849 89
all 11850
imp 11851 89
+ 11841 8
= 11853 148
spec 11850 8 1459
+ 11847 18
= 11856 5322
+ 11558 1
= 11856 11858
= 11856 1
+ 127 580
+ 5 11861
+ 1 11862
+ 5806 128
+ 11558 5670
= 1 11865
= 11865 1
+ 11582 5322
+ 11584 10831
= 11869 1
+ 1 11861
+ 5 11871
spec 32 11861 11484
+ 580 5322
+ 5 11874
+ 714 10831
+ 17 11876
= 11877 25
= 11876 1
+ 1 11841
+ 5 11847
= 11881 8
spec 5394 127 5395
refl 11880
law 11884
subst 11882 11841 11861 11883 11885
+ 798 8
+ 5 5523
= 11887 11888
all 11889
spec 34 580 1459
spec 11890 1 11891
spec 5278 127 11892
subst 11879 11880 11871 11886 11893
refl 11875
law 11895
subst 11878 11874 11871 11894 11896
+ 11584 1
+ 17 4094
= 11898 11899
spec 11495 580 11496
spec 11900 5322 11901
subst 11870 11875 11872 11897 11902
subst 11870 11872 11863 11873 11903
+ 11582 128
+ 11584 5670
= 11906 11898
refl 11905
law 11908
subst 11907 128 5322 10917 11909
+ 1 5670
= 11865 11911
refl 11864
law 11913
subst 11912 5806 11582 11699 11914
subst 11867 11905 11868 11910 11915
subst 11867 11868 11863 11904 11916
subst 11866 11864 11863 11917 11914
+ 11861 13
+ 142 714
+ 11920 5734
= 11921 1
+ 1 11582
+ 127 11923
+ 5 11584
+ 142 11925
= 11926 1
+ 127 11582
+ 1 11928
+ 142 11584
+ 5 11930
= 11931 8
+ 142 25
= 11933 11492
spec 10979 5 10980
spec 11934 580 11935
refl 11929
law 11937
subst 11932 11928 11862 11936 11938
spec 10975 11582 10981
subst 11927 11929 11863 11939 11940
+ 580 13
+ 127 11942
+ 714 5734
+ 142 11944
= 11945 143
= 11944 1
+ 1 5806
+ 5 11558
= 11949 8
refl 11948
law 11951
subst 11950 5806 11582 11699 11952
spec 5278 5 11892
subst 11947 11948 11923 11953 11954
refl 11943
law 11956
subst 11946 11942 11923 11955 11957
+ 11920 1
+ 142 4094
= 11959 11960
= 5807 10976
all 11962
spec 23 127 1459
spec 11963 580 11964
spec 11961 13 11965
subst 11922 11943 11924 11958 11966
subst 11922 11924 11863 11941 11967
+ 11861 8
+ 11920 18
= 11970 11959
refl 11969
law 11972
subst 11971 8 13 5756 11973
+ 1 18
= 11856 11975
refl 11853
law 11977
subst 11976 11841 11861 11883 11978
subst 11860 11969 11919 11974 11979
subst 11860 11919 11863 11968 11980
subst 11860 11863 11864 11918 11981
subst 11859 128 17 11573 11982
subst 11857 5806 142 11563 11983
mp 11854 11855 11984
intro 11985
mp 11852 1459 11986
intro 11987
gen 11988
mp 131 1459 11989
intro 11990
dne 11991
mp 11846 1459 11992
intro 11993
gen 11994
mp 146 1459 11995
intro 11996
dne 11997
intro 11998
intro 11999
gen 12000
gen 12001
gen 12002
gen 12003
mp 160 11840 12004
intro 12005
= 10973 17
spec 4091 8 1459
+ 580 18
= 12009 1
= 12009 13
= 1 11466
refl 5670
law 12013
subst 12012 5670 127 1459 12014
refl 127
law 12016
subst 2139 127 5670 12015 12017
+ 1 10831
+ 11466 5
= 1 12020
= 12020 1
+ 17 580
+ 12023 5
= 12024 1
+ 5 4221
spec 32 142 11484
+ 17 5806
= 12028 25
spec 5032 1 5033
refl 10974
law 12031
subst 12029 143 4221 12030 12032
+ 12023 1
+ 17 4089
= 12034 12035
spec 11495 142 11496
spec 12036 1 12037
subst 12025 10974 12026 12033 12038
subst 12025 12026 12019 12027 12039
= 12020 13
spec 5032 5 5033
refl 5795
law 12043
subst 12041 5670 10831 12042 12044
subst 12022 11516 12019 12040 12045
subst 12021 5795 12019 12046 12044
+ 142 13
+ 580 5734
= 12049 1
+ 5 11466
= 12051 8
refl 11911
law 12053
subst 12052 5670 10831 12042 12054
spec 5279 1 5280
spec 10978 5 12056
subst 12050 11911 12019 12055 12057
= 12009 4089
refl 10973
law 12060
subst 12059 8 13 5756 12061
subst 12010 12048 12019 12058 12062
subst 12010 12019 5795 12047 12063
subst 12011 5670 127 12018 12064
subst 12010 128 17 11573 12065
mp 12007 12008 12066
intro 12067
mp 4093 1459 12068
intro 12069
gen 12070
mp 131 1459 12071
intro 12072
dne 12073
mp 10522 1459 12074
intro 12075
gen 12076
mp 131 1459 12077
intro 12078
dne 12079
intro 12080
intro 12081
gen 12082
gen 12083
gen 12084
mp 141 12006 12085
intro 12086
= 4825 1
spec 121 0 1459
= 10674 1
subst 12090 5 1 1459 4827
mp 12088 12089 12091
intro 12092
intro 12093
gen 12094
gen 12095
mp 126 12087 12096
intro 12097
= 8640 208
spec 115 51 1459
= 1 6
subst 12101 208 298 9505 11259
subst 9482 298 208 12102 9479
mp 12099 12100 12103
intro 12104
gen 12105
mp 118 12098 12106
intro 12107
spec 110 1 1459
mp 3 12109 3769
intro 12110
gen 12111
mp 113 12108 12112
intro 12113
= 8528 1
spec 105 0 1459
mp 12115 12116 9487
intro 12117
gen 12118
mp 108 12114 12119
intro 12120
* 1 0
= 12122 0
spec 100 0 1459
mul0 1
law 12125
mp 12123 12124 12126
intro 12127
gen 12128
mp 103 12121 12129
intro 12130
spec 95 1 1459
mp 56 12132 9498
intro 12133
gen 12134
mp 98 12131 12135
intro 12136
spec 90 51 1459
mp 53 12138 10128
intro 12139
gen 12140
mp 93 12137 12141
intro 12142
* 69 208
* 17 236
= 12144 12145
imp 84 12146
all 12147
* 59 0
* 5 12122
= 12149 12150
ind 84
* 69 0
= 12153 1
= 3549 70
= 1 4377
refl 12122
law 12157
subst 12156 12122 0 12126 12158
refl 4377
law 12160
subst 12155 0 12122 12159 12161
= 1 3549
mul0 5
law 12164
subst 12163 4377 0 12165 12161
subst 3171 4377 12150 12162 12166
mul0 59
law 12168
subst 12154 0 12150 12167 12169
mp 12151 12152 12170
* 1140 6
= 12172 1
+ 82 69
* 1140 5
+ 12175 1140
= 12176 1
+ 83 69
* 127 69
+ 12179 1140
= 12180 1
+ 59 5
* 17 12182
+ 69 17
* 127 12184
= 12185 330
= 1 10805
mulS 5 1
law 12188
refl 236
law 12190
subst 12187 236 12182 12189 12191
refl 12183
law 12193
subst 12186 12182 236 12192 12194
= 1 12185
* 127 930
+ 12179 330
= 12197 12198
* 142 8
+ 1071 1073
= 12200 12201
all 12202
spec 74 17 1459
spec 12203 59 12204
spec 12199 5 12205
subst 12196 12183 12178 12206 12194
subst 12181 12183 12145 12195 12207
+ 1 1140
= 12176 12209
refl 12174
law 12211
subst 12210 82 83 1459 12212
subst 12177 12178 12145 12208 12213
mulS 69 1
law 12215
subst 12173 12174 12145 12214 12216
intro 12217
gen 12218
mp 12148 12171 12219
gen 12220
gen 12221
mp 87 12143 12222
intro 12223
* 5766 5
= 12225 1
* 1 18
* 5 5766
= 12228 1
+ 2177 64
+ 2537 2265
= 12231 1
+ 70 64
+ 163 2265
= 12234 3509
spec 66 1 1459
spec 65 5 12236
refl 12233
law 12238
subst 12235 64 59 12237 12239
= 12231 10892
spec 65 17 12236
refl 12230
law 12243
subst 12241 2177 70 12242 12244
subst 12232 12233 77 12240 12245
* 5 128
+ 2537 59
= 12247 12248
spec 73 17 10135
spec 12249 5 12250
subst 12229 12230 77 12246 12251
* 5766 1
* 1 5766
= 12253 12254
spec 66 18 1459
spec 12255 1 12256
subst 12226 12227 77 12252 12257
gen 12258
gen 12259
gen 12260
mp 81 12224 12261
intro 12262
* 17 11036
+ 69 235
= 12264 12265
imp 72 12266
all 12267
* 5 8528
+ 59 4377
= 12269 12270
ind 72
* 17 4825
= 12273 1
= 69 1
+ 59 0
+ 69 0
= 12277 930
refl 12276
law 12279
subst 12278 0 4377 12166 12280
= 1 12277
add0 59
law 12283
subst 12282 12276 59 12284 12280
subst 12275 12276 12270 12281 12285
= 12273 70
refl 12269
law 12288
subst 12287 8528 1 9487 12289
subst 12274 59 12270 12286 12290
mp 12271 12272 12291
* 127 11051
= 12293 1
* 17 9
* 127 11049
= 12296 1
+ 68 17
* 127 18
+ 12299 127
= 12300 1
+ 71 17
+ 1140 163
+ 12303 127
= 12304 1
+ 70 17
+ 69 12306
+ 163 127
+ 1140 12308
= 12309 1141
mulS 17 1
law 12311
subst 10723 235 12306 12312 10725
refl 12307
law 12314
subst 12310 12306 235 12313 12315
+ 12303 1
+ 1140 3509
= 12317 12318
+ 3827 1
+ 1172 8
= 12320 12321
all 12322
spec 23 69 1459
spec 12323 70 12324
spec 12319 17 12325
subst 12305 12307 12265 12316 12326
= 12300 5322
refl 12298
law 12329
subst 12328 68 71 1459 12330
subst 12301 12302 12265 12327 12331
mulS 17 8
law 12333
subst 12297 12298 12265 12332 12334
= 12293 330
refl 12264
law 12337
subst 12336 11036 9 11054 12338
subst 12294 12295 12265 12335 12339
intro 12340
gen 12341
mp 12268 12292 12342
gen 12343
gen 12344
mp 75 12263 12345
intro 12346
= 236 6961
imp 65 12348
all 12349
= 12122 48
ind 65
= 4377 1
subst 10570 48 0 10569 10572
subst 12353 0 48 12354 12126
mp 12351 12352 12355
= 10805 1
= 12184 1
+ 64 5
* 6 17
= 1 12360
spec 62 1 1459
spec 61 5 12362
refl 6961
law 12364
subst 12361 6961 12359 12363 12365
= 12184 42
refl 12182
law 12368
subst 12367 59 64 1459 12369
subst 12358 12359 6961 12366 12370
subst 12357 12182 6961 12371 12189
intro 12372
gen 12373
mp 12350 12356 12374
gen 12375
mp 67 12347 12376
intro 12377
* 6 208
+ 236 208
= 12379 12380
imp 61 12381
all 12382
+ 12122 0
= 7114 12384
ind 61
= 7118 1
+ 4377 0
= 1 12388
add0 12122
law 12390
refl 12384
law 12392
subst 12389 12384 12122 12391 12393
subst 3171 12122 12384 12394 12159
subst 12387 0 12384 12395 7122
mp 12385 12386 12396
* 183 6
= 12398 1
+ 4124 183
= 12400 1
+ 60 6
+ 69 5
+ 12403 183
= 12404 1
+ 60 5
s 12406
+ 12403 17
s 12408
= 12409 1
+ 12182 1
s 12411
+ 12184 5
s 12413
= 12414 1
+ 12182 208
+ 12184 6
= 12417 11284
refl 12416
law 12419
subst 12418 12182 236 12192 12420
= 1 12417
addS 12182 1
law 12423
subst 12422 12416 12412 12424 12420
subst 12415 12416 12380 12421 12425
= 12409 208
+ 12403 1
+ 930 5
= 12428 12429
+ 3760 1
+ 1141 5
= 12431 12432
all 12433
spec 29 59 1459
spec 12434 1 12435
spec 12430 5 12436
refl 12407
law 12438
subst 12427 12406 12411 12437 12439
subst 12410 12412 12380 12426 12440
addS 60 5
law 12442
subst 12405 12407 12380 12441 12443
= 12400 11288
subst 12445 58 60 1459 7252
subst 12401 12402 12380 12444 12446
mulS 6 1
law 12448
subst 12399 7250 12380 12447 12449
intro 12450
gen 12451
mp 12383 12397 12452
gen 12453
mp 63 12378 12454
intro 12455
* 51 208
= 12457 208
imp 56 12458
all 12459
* 51 0
= 12461 0
ind 56
mul0 51
law 12464
mp 12462 12463 12465
* 51 6
= 12467 1
+ 55 51
+ 695 51
= 12470 1
+ 55 0
s 12472
+ 695 0
s 12474
= 12475 1
subst 9497 55 1 1459 9500
= 12475 208
add0 55
law 12479
refl 12473
law 12481
subst 12478 12472 55 12480 12482
subst 12476 9468 208 12477 12483
addS 55 0
law 12485
subst 12471 12473 208 12484 12486
mulS 51 1
law 12488
subst 12468 12469 208 12487 12489
intro 12490
gen 12491
mp 12460 12466 12492
mp 57 12456 12493
intro 12494
= 10124 1
+ 12122 1
+ 4377 5
= 12498 1
= 12498 13
refl 12497
law 12501
subst 12500 12122 0 12126 12502
subst 12499 2 1 3769 12503
mulS 1 0
law 12505
subst 12496 12497 1 12504 12506
gen 12507
mp 54 12495 12508
intro 12509
* 0 208
= 12511 0
imp 49 12512
all 12513
= 344 0
ind 49
mp 12515 12516 10293
* 0 6
= 12518 1
+ 48 0
+ 3772 0
= 12521 1
add0 48
law 12523
subst 12522 48 0 1459 12524
mulS 0 1
law 12526
subst 12519 12520 0 12525 12527
intro 12528
gen 12529
mp 12514 12517 12530
mp 50 12510 12531
intro 12532
= 128 25
imp 12534 7610
= 143 8
imp 12536 3846
all 12537
spec 40 17 1459
spec 12538 5 12539
spec 12535 1 12540
= 150 1
= 5287 1
spec 14 5 9478
subst 12543 13 8 12544 1459
subst 12542 42 8 12545 5325
mp 36 12541 12546
intro 12547
gen 12548
gen 12549
gen 12550
mp 47 12533 12551
intro 12552
+ 17 208
= 12554 11036
imp 12555 37
imp 38 12556
all 12557
= 4825 8528
imp 12559 119
ind 38
subst 12090 8528 1 9487 1459
subst 1188 4825 1 12562 11302
intro 12563
mp 12560 12561 12564
= 11365 9
inj 25 8
law 12567
+ 127 6
= 12569 1
subst 12570 11036 9 11054 1459
= 1 12569
addS 17 1
law 12573
refl 12554
law 12575
subst 12572 12554 11365 12574 12576
subst 11368 12554 9 12571 12577
mp 12566 12568 12578
mp 36 1459 12579
intro 12580
intro 12581
gen 12582
mp 12558 12565 12583
gen 12584
gen 12585
mp 41 12553 12586
intro 12587
+ 127 18
= 12589 1
+ 5766 5
= 12591 1
+ 5734 1
+ 5861 1
+ 17 128
= 12594 12595
spec 11495 17 11496
spec 12596 1 12597
= 12591 13
spec 5323 5 5324
refl 19
law 12601
subst 12599 18 5734 12600 12602
subst 12592 12593 31 12598 12603
= 1 12591
+ 5766 1
+ 127 25
= 12606 12607
= 5795 10973
all 12609
spec 23 17 1459
spec 12610 5 12611
spec 12608 1 12612
subst 12605 19 20 12613 12602
subst 12590 19 31 12604 12614
gen 12615
gen 12616
gen 12617
mp 35 12588 12618
intro 12619
+ 17 13
+ 150 17
= 1 12622
spec 12610 1 12611
spec 11494 5 12624
refl 26
law 12626
subst 12623 26 12621 12625 12627
= 12589 128
refl 20
law 12630
subst 12629 8 13 5756 12631
subst 12590 12621 26 12628 12632
subst 12592 20 26 12633 12613
gen 12634
gen 12635
gen 12636
mp 30 12620 12637
intro 12638
+ 18 208
+ 17 11036
= 12640 12641
imp 21 12642
all 12643
+ 8 0
+ 5 8528
= 12645 12646
ind 21
+ 18 0
= 12649 1
= 18 25
= 1 4825
refl 8528
law 12653
subst 12652 8528 1 9487 12654
refl 8
law 12656
subst 12651 1 8528 12655 12657
add0 8
law 12659
subst 12650 8 12646 12658 12660
mp 12647 12648 12661
+ 5766 6
= 12663 1
s 19
s 12591
= 12666 1
s 20
s 12589
= 12669 1
+ 17 9
+ 127 11049
= 12672 128
refl 12671
law 12674
subst 12673 9 11036 11057 12675
= 1 12672
addS 17 8
law 12678
subst 12677 12671 12668 12679 12675
subst 12670 12671 12641 12676 12680
= 12666 208
refl 12665
law 12683
subst 12682 19 20 1459 12684
subst 12667 12668 12641 12681 12685
addS 18 1
law 12687
subst 12664 12665 12641 12686 12688
intro 12689
gen 12690
mp 12644 12662 12691
gen 12692
gen 12693
mp 24 12639 12694
intro 12695
+ 208 5
= 11036 12697
imp 14 12698
all 12699
= 8528 2
ind 14
= 1 5796
refl 2
law 12704
subst 12703 2 1 3769 12705
subst 12088 1 2 12706 9487
mp 12701 12702 12707
s 13
+ 6 17
= 1 12710
spec 11 1 1459
spec 10 5 12712
refl 12697
law 12714
subst 12711 12697 12709 12713 12715
= 11049 208
refl 9
law 12718
subst 12717 8 13 1459 12719
subst 11050 12709 12697 12716 12720
subst 11296 9 12697 12721 11054
intro 12722
gen 12723
mp 12700 12708 12724
gen 12725
mp 16 12696 12726
intro 12727
+ 6 208
s 11036
= 12729 12730
imp 10 12731
all 12732
+ 208 0
= 12734 9483
ind 10
+ 6 0
= 12737 1
subst 11237 1 8528 12655 11259
add0 208
law 12740
subst 12738 208 9483 12739 12741
mp 12735 12736 12742
+ 183 6
= 12744 1
s 7
s 11297
= 12747 1
s 9
s 11049
= 12750 208
refl 12749
law 12752
subst 12751 9 11036 11057 12753
= 12747 208
refl 12746
law 12756
subst 12755 7 9 1459 12757
subst 12748 12749 12730 12754 12758
addS 6 1
law 12760
subst 12745 12746 12730 12759 12761
intro 12762
gen 12763
mp 12733 12743 12764
gen 12765
mp 12 12728 12766
intro 12767
+ 0 208
= 12769 208
imp 3 12770
all 12771
= 10288 0
ind 3
mp 12773 12774 10290
+ 0 6
= 12776 1
s 2
s 5796
= 12779 208
refl 12778
law 12781
subst 12780 2 1 1459 12782
addS 0 1
law 12784
subst 12777 12778 208 12783 12785
intro 12786
gen 12787
mp 12772 12775 12788
mp 4 12768 12789"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n0) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0)))) → False)) → False) → (((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n4 * n5) = n1) → False)) → False) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1)))) → False)) → False) → (((n0 = n1) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n3) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False) → (n6 = (Nat.succ 0)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n0)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n0))))) → (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) ∧ (∀ n4 : Nat, ((∃ n5 : Nat, ((n4 * n5) = n1)) → (((n4 = (Nat.succ 0)) → False) → (n4 = n1))))) → (((n0 = n1) → False) → (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n3)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n1)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n1))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n3) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n3) * n7))) + n5)))))))) → (∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = n4)) → ((∃ n7 : Nat, ((n6 * n7) = n5)) → (n6 = (Nat.succ 0)))))))))))))))) :=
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
