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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n8
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n5
s 72
+ 73 3
v n6
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
+ 1 3
+ 72 1
* 105 32
= 104 106
imp 107 9
all 108
imp 109 9
+ 1 5
+ 39 1
* 112 13
= 111 113
imp 110 114
+ 106 3
= 116 1
imp 117 9
all 118
imp 119 9
= 5 0
imp 120 121
imp 122 9
imp 115 123
imp 124 9
s 32
+ 126 3
= 127 78
imp 128 9
all 129
imp 130 9
+ 83 32
= 13 132
imp 133 9
all 134
imp 135 9
imp 136 9
imp 131 137
imp 138 9
imp 139 9
imp 71 140
imp 141 9
imp 142 9
imp 22 143
imp 144 9
imp 145 9
all 146
imp 147 9
imp 148 9
all 149
imp 150 9
+ 5 1
* 112 3
= 152 153
imp 151 154
imp 125 155
imp 103 156
all 157
all 158
all 159
all 160
all 161"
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
= 8 5
bot
imp 82 83
all 84
imp 85 83
all 86
= 2 5
imp 88 83
all 89
imp 90 83
all 91
= 8 6
imp 93 83
all 94
imp 95 83
all 96
= 5 1
= 25 5
imp 99 83
all 100
imp 101 83
imp 98 102
all 103
all 104
v n3
+ 106 1
= 107 17
imp 108 83
all 109
imp 110 83
= 107 5
imp 112 83
all 113
imp 114 83
imp 102 115
imp 111 116
all 117
all 118
all 119
v n4
+ 121 1
= 122 106
imp 123 83
all 124
imp 125 83
+ 121 17
+ 127 1
+ 106 5
= 128 129
imp 130 83
all 131
imp 132 83
imp 102 133
imp 126 134
all 135
all 136
all 137
all 138
* 121 17
+ 140 1
* 106 5
= 141 142
imp 143 83
all 144
imp 145 83
imp 102 146
imp 126 147
all 148
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 83
all 156
imp 157 83
imp 102 158
all 159
all 160
= 7 5
imp 162 83
all 163
imp 164 83
imp 165 83
all 166
= 1 0
imp 168 83
s 1
= 5 170
imp 171 83
all 172
imp 173 83
imp 169 174
all 175
imp 102 83
= 8 17
imp 178 83
all 179
imp 180 83
imp 177 181
all 182
all 183
imp 98 83
= 154 5
imp 186 83
all 187
imp 188 83
imp 185 189
imp 102 190
all 191
all 192
imp 181 98
imp 102 194
all 195
all 196
= 25 106
imp 198 83
all 199
imp 200 83
imp 201 178
imp 111 168
imp 203 83
imp 202 204
imp 205 83
imp 206 202
all 207
all 208
all 209
= 7 17
imp 211 83
all 212
imp 213 83
imp 177 214
all 215
all 216
s 121
+ 218 1
v n5
s 220
= 219 221
imp 222 83
all 223
imp 224 83
* 218 5
+ 226 106
= 227 220
* 218 1
+ 229 17
= 230 220
imp 231 181
imp 228 232
imp 225 233
all 234
all 235
all 236
all 237
all 238
all 239
s 106
= 154 241
imp 242 83
all 243
imp 244 83
* 241 1
+ 246 17
= 247 121
imp 248 83
all 249
imp 250 83
imp 251 83
imp 245 252
imp 253 83
= 7 241
imp 255 83
all 256
imp 257 83
+ 246 5
= 259 121
imp 260 83
all 261
imp 262 83
imp 263 83
imp 258 264
imp 265 83
imp 266 98
imp 254 267
all 268
all 269
all 270
all 271
* 153 106
s 273
= 7 274
imp 275 83
all 276
imp 277 83
* 1 274
+ 279 5
= 121 280
imp 281 83
all 282
imp 283 83
imp 284 83
imp 278 285
imp 286 83
* 274 1
+ 288 5
= 289 121
imp 290 83
all 291
imp 292 83
imp 293 83
imp 278 294
imp 295 83
imp 287 296
all 297
all 298
all 299
all 300
* 241 121
s 302
= 154 303
imp 304 83
all 305
imp 306 83
* 1 303
+ 308 17
= 220 309
imp 310 83
all 311
imp 312 83
imp 313 83
imp 307 314
imp 315 83
= 7 303
imp 317 83
all 318
imp 319 83
+ 308 5
= 220 321
imp 322 83
all 323
imp 324 83
imp 325 83
imp 320 326
imp 327 83
imp 328 98
imp 316 329
all 330
all 331
all 332
all 333
all 334
s 51
+ 336 1
* 51 5
s 338
= 337 339
imp 340 83
all 341
imp 342 83
* 1 339
+ 344 51
= 17 345
imp 346 83
all 347
imp 348 83
imp 349 83
imp 343 350
imp 351 83
= 154 0
imp 353 83
all 354
imp 355 83
v n6
* 5 357
s 358
+ 359 1
s 153
* 361 106
s 362
= 360 363
imp 364 83
all 365
imp 366 83
* 1 363
+ 368 358
= 121 369
imp 370 83
all 371
imp 372 83
imp 373 83
imp 367 374
imp 375 83
imp 287 376
imp 356 377
all 378
all 379
+ 241 1
= 381 339
imp 382 83
all 383
imp 384 83
+ 344 106
= 17 386
imp 387 83
all 388
imp 389 83
imp 390 83
imp 385 391
imp 392 83
imp 393 83
imp 380 394
imp 395 83
imp 396 83
imp 352 397
imp 398 83
imp 399 83
all 400
imp 401 83
imp 402 83
all 403
imp 404 83
= 1 51
imp 405 406
all 407
all 408
+ 51 1
= 410 6
imp 411 83
all 412
imp 413 83
all 414
= 259 17
imp 416 83
all 417
imp 418 83
imp 419 83
imp 258 420
imp 421 83
imp 422 83
all 423
imp 424 83
all 425
all 426
imp 296 287
all 428
all 429
all 430
all 431
imp 287 83
all 433
imp 434 83
all 435
all 436
all 437
s 357
= 154 439
imp 440 83
all 441
imp 442 83
v n7
* 5 444
s 445
+ 446 1
= 447 363
imp 448 83
all 449
imp 450 83
+ 368 445
= 121 452
imp 453 83
all 454
imp 455 83
imp 456 83
imp 451 457
imp 458 83
imp 287 459
imp 443 460
all 461
all 462
s 218
* 464 5
s 465
= 381 466
imp 467 83
all 468
imp 469 83
* 1 466
+ 471 106
= 17 472
imp 473 83
all 474
imp 475 83
imp 476 83
imp 470 477
imp 478 83
imp 479 83
imp 463 480
imp 481 83
imp 482 83
imp 352 483
imp 484 83
imp 485 83
all 486
imp 487 83
imp 488 83
all 489
imp 490 83
= 154 444
imp 492 83
all 493
imp 494 83
v n8
* 5 496
s 497
+ 498 1
= 499 363
imp 500 83
all 501
imp 502 83
+ 368 497
= 121 504
imp 505 83
all 506
imp 507 83
imp 508 83
imp 503 509
imp 510 83
imp 287 511
imp 495 512
all 513
all 514
* 221 5
s 516
= 381 517
imp 518 83
all 519
imp 520 83
* 1 517
+ 522 106
= 17 523
imp 524 83
all 525
imp 526 83
imp 527 83
imp 521 528
imp 529 83
imp 530 83
imp 515 531
imp 532 83
imp 533 83
imp 352 534
imp 535 83
imp 536 83
all 537
imp 538 83
imp 539 83
all 540
imp 541 83
* 1 106
= 5 543
imp 544 83
imp 542 545
imp 546 83
imp 547 83
all 548
imp 549 83
imp 491 550
all 551
all 552
all 553
= 410 17
imp 555 83
all 556
imp 557 83
= 410 5
imp 559 83
all 560
imp 561 83
= 410 69
imp 563 83
all 564
imp 565 83
imp 562 566
imp 558 567
all 568
all 569
= 154 357
imp 571 83
all 572
imp 573 83
imp 574 460
all 575
all 576
s 226
= 381 578
imp 579 83
all 580
imp 581 83
* 1 578
+ 583 106
= 17 584
imp 585 83
all 586
imp 587 83
imp 588 83
imp 582 589
imp 590 83
imp 591 83
imp 577 592
imp 593 83
imp 594 83
imp 352 595
imp 596 83
imp 597 83
all 598
imp 599 83
imp 600 83
all 601
imp 602 83
imp 603 562
all 604
all 605
imp 562 606
all 607
= 219 517
imp 609 83
all 610
imp 611 83
+ 522 121
= 17 613
imp 614 83
all 615
imp 616 83
imp 617 83
imp 612 618
imp 619 83
imp 620 83
imp 515 621
imp 622 83
imp 623 83
imp 352 624
imp 625 83
imp 626 83
all 627
imp 628 83
imp 629 83
all 630
imp 631 83
imp 542 98
imp 632 633
all 634
all 635
all 636
all 637
+ 17 51
= 639 1
+ 51 5
+ 121 51
* 642 1
+ 51 17
= 644 1
* 642 17
+ 220 51
* 647 106
* 647 1
= 648 649
= 154 496
imp 651 83
all 652
imp 653 83
* 5 336
s 655
+ 656 1
= 657 363
imp 658 83
all 659
imp 660 83
+ 368 655
= 121 662
imp 663 83
all 664
imp 665 83
imp 666 83
imp 661 667
imp 668 83
imp 287 669
imp 654 670
all 671
all 672
* 439 5
s 674
= 381 675
imp 676 83
all 677
imp 678 83
* 1 675
+ 680 106
= 17 681
imp 682 83
all 683
imp 684 83
imp 685 83
imp 679 686
imp 687 83
imp 688 83
imp 673 689
imp 690 83
imp 691 83
imp 352 692
imp 693 83
imp 694 83
all 695
imp 696 83
imp 697 83
all 698
imp 699 83
+ 221 1
= 701 675
imp 702 83
all 703
imp 704 83
+ 680 220
= 17 706
imp 707 83
all 708
imp 709 83
imp 710 83
imp 705 711
imp 712 83
imp 713 83
imp 673 714
imp 715 83
imp 716 83
imp 352 717
imp 718 83
imp 719 83
all 720
imp 721 83
imp 722 83
all 723
imp 724 83
v n9
= 154 726
imp 727 83
all 728
imp 729 83
imp 730 670
all 731
all 732
+ 439 1
s 444
* 735 5
s 736
= 734 737
imp 738 83
all 739
imp 740 83
* 1 737
+ 742 357
= 17 743
imp 744 83
all 745
imp 746 83
imp 747 83
imp 741 748
imp 749 83
imp 750 83
imp 733 751
imp 752 83
imp 753 83
imp 352 754
imp 755 83
imp 756 83
all 757
imp 758 83
imp 759 83
all 760
imp 761 83
= 381 737
imp 763 83
all 764
imp 765 83
+ 742 106
= 17 767
imp 768 83
all 769
imp 770 83
imp 771 83
imp 766 772
imp 773 83
imp 774 83
imp 733 775
imp 776 83
imp 777 83
imp 352 778
imp 779 83
imp 780 83
all 781
imp 782 83
imp 783 83
all 784
imp 785 83
= 106 1
imp 786 787
imp 762 788
v n10
= 154 790
imp 791 83
all 792
imp 793 83
imp 794 670
all 795
all 796
s 496
* 798 5
s 799
= 219 800
imp 801 83
all 802
imp 803 83
* 1 800
+ 805 121
= 17 806
imp 807 83
all 808
imp 809 83
imp 810 83
imp 804 811
imp 812 83
imp 813 83
imp 797 814
imp 815 83
imp 816 83
imp 352 817
imp 818 83
imp 819 83
all 820
imp 821 83
imp 822 83
all 823
imp 824 83
= 381 800
imp 826 83
all 827
imp 828 83
+ 805 106
= 17 830
imp 831 83
all 832
imp 833 83
imp 834 83
imp 829 835
imp 836 83
imp 837 83
imp 797 838
imp 839 83
imp 840 83
imp 352 841
imp 842 83
imp 843 83
all 844
imp 845 83
imp 846 83
all 847
imp 848 83
imp 849 98
imp 825 850
all 851
imp 495 670
all 853
all 854
imp 855 621
imp 856 83
imp 857 83
imp 352 858
imp 859 83
imp 860 83
all 861
imp 862 83
imp 863 83
all 864
imp 865 83
imp 855 531
imp 867 83
imp 868 83
imp 352 869
imp 870 83
imp 871 83
all 872
imp 873 83
imp 874 83
all 875
imp 876 83
imp 877 98
imp 866 878
all 879
all 880
hyp
spec 637 336 882
spec 881 106 883
spec 852 17 884
spec 789 1 885
mp 725 886 882
mp 700 887 882
refl 646
law 889
subst 650 17 1 888 890
= 410 648
imp 892 83
all 893
imp 894 83
= 641 646
imp 895 896
+ 648 1
= 898 51
imp 899 83
all 900
imp 901 83
= 5 0
imp 902 903
imp 904 83
imp 897 905
imp 906 83
+ 357 51
* 908 121
= 410 909
imp 910 83
all 911
imp 912 83
imp 913 892
+ 909 1
= 915 51
imp 916 83
all 917
imp 918 83
imp 919 168
imp 920 83
imp 914 921
imp 922 83
imp 923 914
+ 444 51
* 925 220
= 25 926
imp 927 83
all 928
imp 929 83
= 8 909
imp 930 931
+ 926 1
= 933 17
imp 934 83
all 935
imp 936 83
imp 937 168
imp 938 83
imp 932 939
imp 940 83
imp 941 932
all 942
spec 209 646 882
spec 943 51 944
spec 924 5 945
mp 907 946 882
+ 647 1
= 948 648
imp 949 83
all 950
imp 951 83
= 410 647
imp 953 83
all 954
imp 955 83
= 410 908
imp 957 83
all 958
imp 959 83
+ 908 1
= 961 5
imp 962 83
all 963
imp 964 83
imp 965 562
imp 960 966
imp 102 562
imp 558 968
all 969
spec 119 51 882
spec 970 642 971
spec 967 646 972
+ 0 51
+ 974 1
= 975 647
imp 976 83
all 977
imp 978 83
= 410 974
imp 980 83
all 981
imp 982 83
= 975 5
imp 984 83
all 985
imp 986 83
imp 987 562
imp 983 988
spec 970 974 971
spec 989 642 990
= 51 974
= 51 1
imp 993 562
spec 104 51 882
spec 994 974 995
= 1 974
spec 3 51 882
refl 974
law 999
subst 997 974 51 998 1000
mp 992 996 1001
mp 983 991 1002
= 948 647
imp 1004 83
all 1005
imp 1006 83
= 975 908
imp 1008 83
all 1009
imp 1010 83
imp 965 987
imp 1011 1012
= 975 17
imp 1014 83
all 1015
imp 1016 83
imp 102 987
imp 1017 1018
all 1019
spec 119 974 882
spec 1020 642 1021
spec 1013 642 1022
= 410 51
imp 1024 83
all 1025
imp 1026 83
= 2 220
imp 1028 83
all 1029
imp 1030 83
= 2 357
imp 1032 83
all 1033
imp 1034 83
+ 357 5
= 975 1036
imp 1037 83
all 1038
imp 1039 83
imp 562 1040
imp 1035 1041
= 2 444
imp 1043 83
all 1044
imp 1045 83
+ 0 17
+ 1047 1
+ 444 5
= 1048 1049
imp 1050 83
all 1051
imp 1052 83
imp 102 1053
imp 1046 1054
all 1055
= 2 106
imp 1057 83
all 1058
imp 1059 83
= 1048 129
imp 1061 83
all 1062
imp 1063 83
imp 102 1064
imp 1060 1065
all 1066
all 1067
spec 138 0 882
spec 1068 121 1069
spec 1056 51 1070
spec 1042 51 1071
spec 91 121 882
mp 1031 1072 1073
spec 86 51 882
mp 1027 1074 1075
mp 979 1023 1076
= 642 642
= 647 1
imp 1079 965
spec 104 642 882
spec 1080 642 1081
refl 642
law 1083
mp 1078 1082 1084
mp 1007 1077 1085
mp 979 1003 1086
mp 956 973 1087
* 647 51
+ 1089 1
= 1090 648
imp 1091 83
all 1092
imp 1093 83
= 948 1089
imp 1095 83
all 1096
imp 1097 83
* 908 51
= 961 1099
imp 1100 83
all 1101
imp 1102 83
+ 1099 1
= 1104 5
imp 1105 83
all 1106
imp 1107 83
imp 1108 965
imp 1103 1109
+ 925 1
= 1111 17
imp 1112 83
all 1113
imp 1114 83
= 1111 5
imp 1116 83
all 1117
imp 1118 83
imp 102 1119
imp 1115 1120
all 1121
* 642 51
spec 119 642 882
spec 1122 1123 1124
spec 1110 646 1125
= 642 1123
spec 1080 1123 1081
+ 51 121
= 1 1089
= 1089 1
* 1129 51
+ 51 220
* 1133 51
= 1134 1
* 51 51
* 121 51
+ 1136 1137
* 220 51
+ 1136 1139
= 1140 1
+ 51 1137
+ 51 1139
= 1143 410
spec 53 121 882
refl 1142
law 1146
subst 1144 1137 121 1145 1147
+ 1 1139
= 1140 1149
spec 56 51 882
refl 1138
law 1152
subst 1150 1136 51 1151 1153
subst 1141 1142 1129 1148 1154
* 1133 1
* 220 1
+ 55 1157
= 1156 1158
* 641 1
+ 55 59
= 1160 1161
all 1162
spec 80 51 882
spec 1163 121 1164
spec 1159 51 1165
subst 1135 1138 1129 1155 1166
= 1089 52
+ 220 1
+ 1 220
= 1169 1170
spec 15 121 882
spec 1171 51 1172
refl 1123
law 1174
subst 1168 642 1129 1173 1175
subst 1131 1132 1129 1167 1176
subst 1130 1123 1129 1177 1175
subst 1079 1129 1123 1178 1173
mp 1127 1128 1179
mp 1098 1126 1180
= 898 648
imp 1182 83
all 1183
imp 1184 83
= 1104 909
imp 1186 83
all 1187
imp 1188 83
= 915 5
imp 1190 83
all 1191
imp 1192 83
imp 1193 1108
imp 1189 1194
* 925 51
+ 1196 1
= 1197 17
imp 1198 83
all 1199
imp 1200 83
= 1197 5
imp 1202 83
all 1203
imp 1204 83
imp 102 1205
imp 1201 1206
all 1207
spec 119 1123 882
spec 1208 646 1209
spec 1195 646 1210
= 410 106
imp 1212 83
all 1213
imp 1214 83
= 961 908
imp 1216 83
all 1217
imp 1218 83
* 908 5
= 1104 1220
imp 1221 83
all 1222
imp 1223 83
imp 562 1224
imp 1219 1225
= 1111 925
imp 1227 83
all 1228
imp 1229 83
* 925 17
+ 1231 1
* 925 5
= 1232 1233
imp 1234 83
all 1235
imp 1236 83
imp 102 1237
imp 1230 1238
all 1239
+ 496 51
+ 1241 1
= 1242 106
imp 1243 83
all 1244
imp 1245 83
* 1241 17
+ 1247 1
= 1248 142
imp 1249 83
all 1250
imp 1251 83
imp 102 1252
imp 1246 1253
all 1254
all 1255
spec 151 642 882
spec 1256 642 1257
spec 1240 51 1258
spec 1226 17 1259
spec 86 642 882
mp 1007 1260 1261
imp 786 562
imp 574 670
all 1264
all 1265
imp 1266 592
imp 1267 83
imp 1268 83
imp 352 1269
imp 1270 83
imp 1271 83
all 1272
imp 1273 83
imp 1274 83
all 1275
imp 1276 83
imp 1277 562
all 1278
= 410 336
imp 1280 83
all 1281
imp 1282 83
spec 607 336 882
spec 414 51 882
mp 1283 1284 1285
spec 1279 106 1286
spec 1263 17 1287
mp 725 1288 882
mp 1215 1262 1289
mp 1094 1211 1290
= 646 646
= 648 1
imp 1293 1193
spec 104 646 882
spec 1294 646 1295
mp 1292 1296 890
mp 1185 1291 1297
mp 1094 1181 1298
mp 952 1088 1299
mp 895 947 1300
subst 645 646 643 891 1301
= 25 42
spec 15 5 882
spec 1303 51 1304
subst 640 641 643 1302 1305
intro 1306
intro 1307
intro 1308
gen 1309
gen 1310
gen 1311
gen 1312
gen 1313
intro 1314
= 154 735
imp 1316 83
all 1317
imp 1318 83
imp 1319 512
all 1320
all 1321
s 221
* 1323 5
s 1324
= 219 1325
imp 1326 83
all 1327
imp 1328 83
* 1 1325
+ 1330 121
= 17 1331
imp 1332 83
all 1333
imp 1334 83
imp 1335 83
imp 1329 1336
imp 1337 83
imp 1338 83
imp 1322 1339
imp 1340 83
imp 1341 83
imp 352 1342
imp 1343 83
imp 1344 83
all 1345
imp 1346 83
imp 1347 83
all 1348
imp 1349 83
= 381 1325
imp 1351 83
all 1352
imp 1353 83
+ 1330 106
= 17 1355
imp 1356 83
all 1357
imp 1358 83
imp 1359 83
imp 1354 1360
imp 1361 83
imp 1362 83
imp 1322 1363
imp 1364 83
imp 1365 83
imp 352 1366
imp 1367 83
imp 1368 83
all 1369
imp 1370 83
imp 1371 83
all 1372
imp 1373 83
imp 1374 98
imp 1350 1375
all 1376
all 1377
imp 636 1378
all 1379
imp 356 460
all 1381
all 1382
= 219 339
imp 1384 83
all 1385
imp 1386 83
+ 344 121
= 17 1388
imp 1389 83
all 1390
imp 1391 83
imp 1392 83
imp 1387 1393
imp 1394 83
imp 1395 83
imp 1383 1396
imp 1397 83
imp 1398 83
imp 352 1399
imp 1400 83
imp 1401 83
all 1402
imp 1403 83
imp 1404 83
all 1405
imp 1406 83
imp 1383 394
imp 1408 83
imp 1409 83
imp 352 1410
imp 1411 83
imp 1412 83
all 1413
imp 1414 83
imp 1415 83
all 1416
imp 1417 83
imp 1418 98
imp 1407 1419
all 1420
all 1421
ind 636
= 17 1
= 1 5
imp 356 512
all 1426
all 1427
imp 1428 394
imp 1429 83
imp 1430 83
imp 352 1431
imp 1432 83
imp 1433 83
all 1434
imp 1435 83
imp 1436 83
all 1437
imp 1438 83
imp 1439 406
spec 408 17 882
spec 1440 1 1441
mp 1418 1442 882
refl 1
law 1444
subst 1425 1 51 1443 1445
spec 1440 5 1441
mp 1407 1447 882
subst 1424 51 1 1446 1448
intro 1449
intro 1450
gen 1451
gen 1452
mp 1422 1423 1453
* 5 726
s 1455
+ 1456 1
= 1457 363
imp 1458 83
all 1459
imp 1460 83
+ 368 1455
= 121 1462
imp 1463 83
all 1464
imp 1465 83
imp 1466 83
imp 1461 1467
imp 1468 83
imp 287 1469
imp 654 1470
all 1471
all 1472
imp 1473 689
imp 1474 83
imp 1475 83
imp 352 1476
imp 1477 83
imp 1478 83
all 1479
imp 1480 83
imp 1481 83
all 1482
imp 1483 83
* 1 121
= 17 1485
imp 1486 83
imp 1484 1487
imp 1488 83
imp 1489 83
all 1490
= 154 798
imp 1492 83
all 1493
imp 1494 83
imp 1495 1470
all 1496
all 1497
s 439
* 1499 5
s 1500
= 381 1501
imp 1502 83
all 1503
imp 1504 83
* 1 1501
+ 1506 106
= 17 1507
imp 1508 83
all 1509
imp 1510 83
imp 1511 83
imp 1505 1512
imp 1513 83
imp 1514 83
imp 1498 1515
imp 1516 83
imp 1517 83
imp 352 1518
imp 1519 83
imp 1520 83
all 1521
imp 1522 83
imp 1523 83
all 1524
imp 1525 83
* 5 790
s 1527
+ 1528 1
= 1529 363
imp 1530 83
all 1531
imp 1532 83
+ 368 1527
= 121 1534
imp 1535 83
all 1536
imp 1537 83
imp 1538 83
imp 1533 1539
imp 1540 83
imp 287 1541
imp 730 1542
all 1543
all 1544
imp 1545 775
imp 1546 83
imp 1547 83
imp 352 1548
imp 1549 83
imp 1550 83
all 1551
imp 1552 83
imp 1553 83
all 1554
imp 1555 83
* 1 220
= 5 1557
imp 1558 83
imp 1556 1559
imp 1560 83
imp 1561 83
all 1562
imp 1563 83
imp 1526 1564
imp 443 1542
all 1566
all 1567
imp 1568 480
imp 1569 83
imp 1570 83
imp 352 1571
imp 1572 83
imp 1573 83
all 1574
imp 1575 83
imp 1576 83
all 1577
imp 1578 83
v n11
* 5 1580
s 1581
+ 1582 1
= 1583 363
imp 1584 83
all 1585
imp 1586 83
+ 368 1581
= 121 1588
imp 1589 83
all 1590
imp 1591 83
imp 1592 83
imp 1587 1593
imp 1594 83
imp 287 1595
imp 495 1596
all 1597
all 1598
imp 1599 531
imp 1600 83
imp 1601 83
imp 352 1602
imp 1603 83
imp 1604 83
all 1605
imp 1606 83
imp 1607 83
all 1608
imp 1609 83
* 1 357
= 5 1611
imp 1612 83
imp 1610 1613
imp 1614 83
imp 1615 83
all 1616
imp 1617 83
imp 1579 1618
all 1619
spec 553 106 882
spec 1620 17 1621
spec 1565 5 1622
mp 1350 1623 882
= 17 1557
imp 1625 83
imp 1556 1626
imp 1627 83
imp 1628 83
all 1629
= 219 1501
imp 1631 83
all 1632
imp 1633 83
+ 1506 121
= 17 1635
imp 1636 83
all 1637
imp 1638 83
imp 1639 83
imp 1634 1640
imp 1641 83
imp 1642 83
imp 1498 1643
imp 1644 83
imp 1645 83
imp 352 1646
imp 1647 83
imp 1648 83
all 1649
imp 1650 83
imp 1651 83
all 1652
imp 1653 83
s 726
= 154 1655
imp 1656 83
all 1657
imp 1658 83
imp 1659 1542
all 1660
all 1661
s 735
* 1663 5
s 1664
= 381 1665
imp 1666 83
all 1667
imp 1668 83
* 1 1665
+ 1670 106
= 17 1671
imp 1672 83
all 1673
imp 1674 83
imp 1675 83
imp 1669 1676
imp 1677 83
imp 1678 83
imp 1662 1679
imp 1680 83
imp 1681 83
imp 352 1682
imp 1683 83
imp 1684 83
all 1685
imp 1686 83
imp 1687 83
all 1688
imp 1689 83
imp 794 1596
all 1691
all 1692
imp 1693 838
imp 1694 83
imp 1695 83
imp 352 1696
imp 1697 83
imp 1698 83
all 1699
imp 1700 83
imp 1701 83
all 1702
imp 1703 83
imp 1704 1613
imp 1705 83
imp 1706 83
all 1707
imp 1708 83
imp 1690 1709
imp 443 1596
all 1711
all 1712
imp 1713 480
imp 1714 83
imp 1715 83
imp 352 1716
imp 1717 83
imp 1718 83
all 1719
imp 1720 83
imp 1721 83
all 1722
imp 1723 83
v n12
* 5 1725
s 1726
+ 1727 1
= 1728 363
imp 1729 83
all 1730
imp 1731 83
+ 368 1726
= 121 1733
imp 1734 83
all 1735
imp 1736 83
imp 1737 83
imp 1732 1738
imp 1739 83
imp 287 1740
imp 495 1741
all 1742
all 1743
imp 1744 531
imp 1745 83
imp 1746 83
imp 352 1747
imp 1748 83
imp 1749 83
all 1750
imp 1751 83
imp 1752 83
all 1753
imp 1754 83
* 1 444
= 5 1756
imp 1757 83
imp 1755 1758
imp 1759 83
imp 1760 83
all 1761
imp 1762 83
imp 1724 1763
all 1764
spec 553 121 882
spec 1765 106 1766
spec 1710 5 1767
mp 1654 1768 882
= 106 17
= 121 1
* 5 220
* 17 357
= 1773 1
= 1 106
mp 1625 882 882
intro 1776
intro 1777
mp 1627 882 1778
intro 1779
dne 1780
refl 17
law 1782
subst 1775 17 1557 1781 1783
= 1773 1611
= 219 737
imp 1786 83
all 1787
imp 1788 83
+ 742 121
= 17 1790
imp 1791 83
all 1792
imp 1793 83
imp 1794 83
imp 1789 1795
imp 1796 83
imp 1797 83
imp 1545 1798
imp 1799 83
imp 1800 83
imp 352 1801
imp 1802 83
imp 1803 83
all 1804
imp 1805 83
imp 1806 83
all 1807
imp 1808 83
= 701 800
imp 1810 83
all 1811
imp 1812 83
+ 805 220
= 17 1814
imp 1815 83
all 1816
imp 1817 83
imp 1818 83
imp 1813 1819
imp 1820 83
imp 1821 83
imp 1693 1822
imp 1823 83
imp 1824 83
imp 352 1825
imp 1826 83
imp 1827 83
all 1828
imp 1829 83
imp 1830 83
all 1831
imp 1832 83
imp 1704 1424
imp 1833 1834
= 154 1580
imp 1836 83
all 1837
imp 1838 83
imp 1839 1741
all 1840
all 1841
* 1655 5
s 1843
= 219 1844
imp 1845 83
all 1846
imp 1847 83
* 1 1844
+ 1849 121
= 17 1850
imp 1851 83
all 1852
imp 1853 83
imp 1854 83
imp 1848 1855
imp 1856 83
imp 1857 83
imp 1842 1858
imp 1859 83
imp 1860 83
imp 352 1861
imp 1862 83
imp 1863 83
all 1864
imp 1865 83
imp 1866 83
all 1867
imp 1868 83
= 381 1844
imp 1870 83
all 1871
imp 1872 83
+ 1849 106
= 17 1874
imp 1875 83
all 1876
imp 1877 83
imp 1878 83
imp 1873 1879
imp 1880 83
imp 1881 83
imp 1842 1882
imp 1883 83
imp 1884 83
imp 352 1885
imp 1886 83
imp 1887 83
all 1888
imp 1889 83
imp 1890 83
all 1891
imp 1892 83
imp 1893 98
imp 1869 1894
all 1895
spec 1896 5 882
spec 1835 1 1897
= 106 1772
imp 1899 83
imp 1809 1900
mp 1809 882 882
intro 1902
intro 1903
mp 1901 882 1904
intro 1905
dne 1906
mp 1809 1898 1907
mp 1556 882 882
intro 1909
intro 1910
mp 1627 882 1911
intro 1912
dne 1913
mp 1556 1908 1914
refl 1772
law 1916
subst 1785 5 1 1915 1917
subst 1774 1557 17 1784 1918
mp 1899 882 882
intro 1920
intro 1921
mp 1901 882 1922
intro 1923
dne 1924
subst 1771 1772 17 1919 1925
mp 1770 882 1926
intro 1927
gen 1928
mp 1630 1769 1929
intro 1930
dne 1931
mp 37 882 1932
intro 1933
gen 1934
mp 1491 1624 1935
intro 1936
dne 1937
intro 1938
intro 1939
gen 1940
gen 1941
intro 1942
gen 1943
mp 1380 1454 1944
gen 1945
mp 638 1315 1946
intro 1947
imp 491 562
all 1949
imp 605 1950
all 1951
imp 405 562
all 1953
ind 605
imp 1418 406
spec 408 5 882
spec 1956 1 1957
mp 405 1958 882
subst 1425 1 51 1959 1445
subst 562 51 1 1960 1075
intro 1961
gen 1962
mp 1954 1955 1963
= 5 1485
imp 1965 83
imp 1484 1966
imp 1967 83
imp 1968 83
all 1969
imp 1970 83
imp 1374 1971
imp 443 1470
all 1973
all 1974
imp 1975 480
imp 1976 83
imp 1977 83
imp 352 1978
imp 1979 83
imp 1980 83
all 1981
imp 1982 83
imp 1983 83
all 1984
imp 1985 83
imp 495 1542
all 1987
all 1988
imp 1989 531
imp 1990 83
imp 1991 83
imp 352 1992
imp 1993 83
imp 1994 83
all 1995
imp 1996 83
imp 1997 83
all 1998
imp 1999 83
imp 2000 1559
imp 2001 83
imp 2002 83
all 2003
imp 2004 83
imp 1986 2005
all 2006
spec 553 17 882
spec 2007 5 2008
spec 1972 1 2009
mp 491 2010 882
= 1 17
mp 544 882 882
intro 2013
intro 2014
mp 546 882 2015
intro 2016
dne 2017
refl 5
law 2019
subst 2012 5 543 2018 2020
= 410 121
imp 2022 83
all 2023
imp 2024 83
spec 569 1 882
spec 568 106 2026
imp 1484 562
spec 2028 1 882
mp 542 882 882
intro 2030
intro 2031
mp 546 882 2032
intro 2033
dne 2034
mp 542 2029 2035
mp 562 2027 2036
mp 2025 2037 882
subst 562 543 5 2021 2038
mp 558 882 2039
intro 2040
gen 2041
mp 549 2011 2042
intro 2043
dne 2044
intro 2045
gen 2046
intro 2047
gen 2048
mp 1952 1964 2049
intro 2050
gen 2051
mp 608 1948 2052
intro 2053
+ 1136 1
= 2055 69
imp 2056 83
all 2057
imp 2058 83
= 410 1136
imp 2060 83
all 2061
imp 2062 83
= 2055 5
imp 2064 83
all 2065
imp 2066 83
imp 2067 562
imp 2063 2068
spec 970 1136 971
spec 2069 59 2070
= 51 1136
spec 994 1136 995
= 1 1136
refl 1136
law 2075
subst 2074 1136 51 1151 2076
mp 2072 2073 2077
mp 2063 2071 2078
= 2055 142
imp 2080 83
all 2081
imp 2082 83
imp 562 2083
imp 1215 2084
* 51 17
+ 2086 1
* 121 5
= 2087 2088
imp 2089 83
all 2090
imp 2091 83
imp 102 2092
imp 2025 2093
all 2094
= 2087 142
imp 2096 83
all 2097
imp 2098 83
imp 102 2099
imp 1215 2100
all 2101
all 2102
spec 151 51 882
spec 2103 5 2104
spec 2095 51 2105
spec 2085 1 2106
mp 558 2107 882
mp 562 2108 882
mp 2059 2079 2109
intro 2110
intro 2111
gen 2112
gen 2113
mp 570 2054 2114
intro 2115
imp 1491 83
= 106 1557
imp 2118 83
imp 1556 2119
imp 2120 83
imp 2121 83
all 2122
imp 2123 83
* 221 17
s 2125
= 7 2126
imp 2127 83
all 2128
imp 2129 83
* 1 2126
+ 2131 5
= 106 2132
imp 2133 83
all 2134
imp 2135 83
imp 2136 83
imp 2130 2137
imp 2138 83
imp 2139 83
all 2140
= 220 280
imp 2142 83
all 2143
imp 2144 83
imp 2145 83
imp 278 2146
imp 2147 83
imp 2148 83
all 2149
imp 2150 83
all 2151
spec 437 5 882
spec 2152 1 2153
spec 435 106 2154
= 121 1611
imp 2156 83
imp 1704 2157
imp 2158 83
imp 2159 83
all 2160
imp 2161 83
spec 2160 1 882
= 121 345
imp 2164 83
all 2165
imp 2166 83
imp 2167 83
imp 343 2168
imp 2169 83
= 357 280
imp 2171 83
all 2172
imp 2173 83
imp 2174 83
imp 278 2175
imp 2176 83
= 357 1462
imp 2178 83
all 2179
imp 2180 83
imp 2181 83
imp 1461 2182
imp 2183 83
imp 2177 2184
imp 654 2185
all 2186
all 2187
= 154 675
imp 2189 83
all 2190
imp 2191 83
+ 680 17
= 121 2193
imp 2194 83
all 2195
imp 2196 83
imp 2197 83
imp 2192 2198
imp 2199 83
imp 2200 83
imp 2188 2201
imp 2202 83
imp 2203 83
imp 2170 2204
imp 2205 83
imp 2206 83
all 2207
imp 2208 83
spec 1554 17 882
s 2086
= 337 2211
imp 2212 83
all 2213
imp 2214 83
* 1 2211
+ 2216 51
= 106 2217
imp 2218 83
all 2219
imp 2220 83
imp 2221 83
imp 2215 2222
imp 2223 83
* 153 121
s 2225
= 7 2226
imp 2227 83
all 2228
imp 2229 83
* 1 2226
+ 2231 5
= 220 2232
imp 2233 83
all 2234
imp 2235 83
imp 2236 83
imp 2230 2237
imp 2238 83
* 361 121
s 2240
= 499 2241
imp 2242 83
all 2243
imp 2244 83
* 1 2241
+ 2246 497
= 220 2247
imp 2248 83
all 2249
imp 2250 83
imp 2251 83
imp 2245 2252
imp 2253 83
imp 2239 2254
imp 495 2255
all 2256
all 2257
imp 2258 2140
imp 2259 83
imp 2260 83
imp 2224 2261
imp 2262 83
spec 2207 5 882
mp 2224 882 882
= 381 798
imp 2266 83
all 2267
imp 2268 83
* 241 220
s 2270
= 7 2271
imp 2272 83
all 2273
imp 2274 83
* 1 2271
+ 2276 5
= 357 2277
imp 2278 83
all 2279
imp 2280 83
imp 2281 83
imp 2275 2282
imp 2283 83
s 241
* 2285 220
s 2286
= 1457 2287
imp 2288 83
all 2289
imp 2290 83
* 1 2287
+ 2292 1455
= 357 2293
imp 2294 83
all 2295
imp 2296 83
imp 2297 83
imp 2291 2298
imp 2299 83
imp 2284 2300
imp 2269 2301
* 153 357
s 2303
= 7 2304
imp 2305 83
all 2306
imp 2307 83
* 1 2304
+ 2309 5
= 444 2310
imp 2311 83
all 2312
imp 2313 83
imp 2314 83
imp 2308 2315
imp 2316 83
* 361 357
s 2318
= 1529 2319
imp 2320 83
all 2321
imp 2322 83
* 1 2319
+ 2324 1527
= 444 2325
imp 2326 83
all 2327
imp 2328 83
imp 2329 83
imp 2323 2330
imp 2331 83
imp 2317 2332
imp 1659 2333
all 2334
spec 2335 5 882
spec 2302 1 2336
+ 444 1
= 2338 735
imp 2339 83
all 2340
imp 2341 83
= 381 496
imp 2343 83
all 2344
imp 2345 83
+ 496 1
= 2347 5
imp 2348 83
all 2349
imp 2350 83
= 381 5
imp 2352 83
all 2353
imp 2354 83
imp 2351 2355
imp 2346 2356
= 219 17
imp 2358 83
all 2359
imp 2360 83
= 219 5
imp 2362 83
all 2363
imp 2364 83
imp 102 2365
imp 2361 2366
all 2367
spec 119 6 882
spec 2368 357 2369
spec 2357 439 2370
mp 495 2371 882
spec 96 357 882
mp 2342 2372 2373
mp 1319 2337 2374
mp 2239 2375 882
intro 2376
intro 2377
gen 2378
gen 2379
mp 2258 882 2380
mp 2139 2381 882
intro 2382
mp 2260 2265 2383
intro 2384
mp 2263 2264 2385
intro 2386
mp 2209 2210 2387
intro 2388
mp 1556 882 2389
* 1323 17
s 2391
= 360 2392
imp 2393 83
all 2394
imp 2395 83
* 1 2392
+ 2397 358
= 106 2398
imp 2399 83
all 2400
imp 2401 83
imp 2402 83
imp 2396 2403
imp 2404 83
= 219 2392
imp 2406 83
all 2407
imp 2408 83
+ 2397 121
= 106 2410
imp 2411 83
all 2412
imp 2413 83
imp 2414 83
imp 2409 2415
imp 2416 83
* 1499 106
s 2418
= 701 2419
imp 2420 83
all 2421
imp 2422 83
* 1 2419
+ 2424 220
= 121 2425
imp 2426 83
all 2427
imp 2428 83
imp 2429 83
imp 2423 2430
imp 2431 83
= 7 2419
imp 2433 83
all 2434
imp 2435 83
+ 2424 5
= 121 2437
imp 2438 83
all 2439
imp 2440 83
imp 2441 83
imp 2436 2442
imp 2443 83
imp 2444 1771
imp 2432 2445
* 1663 121
s 2447
= 154 2448
imp 2449 83
all 2450
imp 2451 83
* 1 2448
+ 2453 17
= 220 2454
imp 2455 83
all 2456
imp 2457 83
imp 2458 83
imp 2452 2459
imp 2460 83
= 7 2448
imp 2462 83
all 2463
imp 2464 83
+ 2453 5
= 220 2466
imp 2467 83
all 2468
imp 2469 83
imp 2470 83
imp 2465 2471
imp 2472 83
imp 2473 98
imp 2461 2474
all 2475
= 154 2271
imp 2477 83
all 2478
imp 2479 83
+ 2276 17
= 357 2481
imp 2482 83
all 2483
imp 2484 83
imp 2485 83
imp 2480 2486
imp 2487 83
imp 2284 98
imp 2488 2489
all 2490
all 2491
= 444 309
imp 2493 83
all 2494
imp 2495 83
imp 2496 83
imp 307 2497
imp 2498 83
= 444 321
imp 2500 83
all 2501
imp 2502 83
imp 2503 83
imp 320 2504
imp 2505 83
imp 2506 98
imp 2499 2507
all 2508
all 2509
all 2510
spec 334 17 882
spec 2511 5 2512
spec 2492 218 2513
spec 2476 106 2514
spec 2446 1557 2515
mp 2417 2516 882
= 701 221
imp 2518 83
all 2519
imp 2520 83
= 734 439
imp 2522 83
all 2523
imp 2524 83
* 439 106
s 2526
= 7 2527
imp 2528 83
all 2529
imp 2530 83
* 1 2527
+ 2532 5
= 121 2533
imp 2534 83
all 2535
imp 2536 83
imp 2537 83
imp 2531 2538
imp 2539 83
= 447 2419
imp 2541 83
all 2542
imp 2543 83
+ 2424 445
= 121 2545
imp 2546 83
all 2547
imp 2548 83
imp 2549 83
imp 2544 2550
imp 2551 83
imp 2540 2552
imp 2525 2553
imp 1319 2255
all 2555
spec 2556 121 882
spec 2554 1 2557
spec 86 218 882
mp 2521 2558 2559
mp 2139 2560 882
mp 2405 2517 2561
mp 2118 2390 2562
intro 2563
mp 2121 2163 2564
intro 2565
mp 2162 882 2566
intro 2567
gen 2568
mp 2141 2155 2569
intro 2570
dne 2571
intro 2572
mp 479 882 882
intro 2574
intro 2575
mp 481 882 2576
intro 2577
dne 2578
mp 479 2573 2579
intro 2580
mp 463 882 882
intro 2582
intro 2583
mp 481 882 2584
intro 2585
dne 2586
mp 463 2581 2587
intro 2588
mp 482 882 882
intro 2590
intro 2591
mp 484 882 2592
intro 2593
dne 2594
mp 482 2589 2595
intro 2596
mp 352 882 882
intro 2598
intro 2599
mp 484 882 2600
intro 2601
dne 2602
mp 352 2597 2603
intro 2604
mp 485 2605 882
mp 2124 882 2606
intro 2607
gen 2608
mp 487 882 2609
intro 2610
dne 2611
mp 2117 882 2612
intro 2613
gen 2614
mp 490 882 2615
intro 2616
dne 2617
intro 2618
gen 2619
gen 2620
gen 2621
mp 554 2116 2622
intro 2623
imp 296 83
all 2625
* 303 1
+ 2627 5
= 2628 17
imp 2629 83
all 2630
imp 2631 83
imp 2632 83
imp 320 2633
imp 2634 83
imp 2635 83
all 2636
imp 2637 83
* 170 5
spec 426 2639 882
spec 2638 17 2640
imp 328 83
all 2642
imp 2643 83
spec 2642 1 882
= 2628 220
imp 2646 83
all 2647
imp 2648 83
imp 2649 83
imp 320 2650
imp 2651 83
imp 2652 328
* 153 220
s 2654
= 7 2655
imp 2656 83
all 2657
imp 2658 83
* 2655 1
+ 2660 5
= 2661 357
imp 2662 83
all 2663
imp 2664 83
imp 2665 83
imp 2659 2666
imp 2667 83
* 1 2655
+ 2669 5
= 357 2670
imp 2671 83
all 2672
imp 2673 83
imp 2674 83
imp 2659 2675
imp 2676 83
imp 2668 2677
all 2678
= 289 444
imp 2680 83
all 2681
imp 2682 83
imp 2683 83
imp 278 2684
imp 2685 83
= 444 280
imp 2687 83
all 2688
imp 2689 83
imp 2690 83
imp 278 2691
imp 2692 83
imp 2686 2693
all 2694
all 2695
spec 431 106 882
spec 2696 17 2697
spec 2679 5 2698
spec 2653 1 2699
mp 296 2700 882
mp 287 2645 2701
intro 2702
mp 2644 882 2703
intro 2704
gen 2705
mp 2626 2641 2706
intro 2707
dne 2708
gen 2709
gen 2710
gen 2711
mp 438 2624 2712
intro 2713
mp 278 882 882
intro 2715
intro 2716
mp 295 882 2717
intro 2718
dne 2719
mp 278 882 2720
mp 293 882 882
intro 2722
intro 2723
mp 295 882 2724
intro 2725
dne 2726
spec 311 1 882
= 220 1
* 303 5
+ 2730 17
= 2731 42
= 2627 308
spec 66 274 882
spec 2733 1 2734
refl 289
law 2736
subst 2732 288 279 2735 2737
= 1 2731
subst 2739 289 121 882 2737
subst 2729 289 280 2738 2740
mp 281 2728 2741
intro 2742
mp 313 882 2743
intro 2744
gen 2745
mp 292 2727 2746
intro 2747
dne 2748
mp 284 2721 2749
intro 2750
intro 2751
gen 2752
gen 2753
gen 2754
gen 2755
mp 432 2714 2756
intro 2757
= 259 153
imp 2759 83
all 2760
imp 2761 83
imp 2762 83
imp 258 2763
imp 2764 83
imp 2765 83
all 2766
imp 2767 83
imp 425 2768
all 2769
= 7 153
imp 2771 83
all 2772
imp 2773 83
* 153 1
+ 2775 5
= 2776 0
imp 2777 83
all 2778
imp 2779 83
imp 2780 83
imp 2774 2781
imp 2782 83
imp 2783 83
all 2784
imp 2785 83
ind 425
+ 58 0
= 2788 0
imp 2789 83
all 2790
imp 2791 83
imp 2792 83
imp 414 2793
imp 2794 83
spec 2784 0 882
spec 414 1 882
mp 414 882 2797
* 170 0
+ 2799 0
= 2800 0
spec 2790 0 882
* 6 0
+ 2803 0
= 2804 1
mul0 170
law 2806
add0 2799
law 2808
subst 2805 2799 0 2807 2809
mp 2801 2802 2810
intro 2811
mp 2792 2798 2812
intro 2813
mp 2795 2796 2814
intro 2815
mp 2786 2787 2816
= 7 218
imp 2818 83
all 2819
imp 2820 83
+ 229 5
= 2822 241
imp 2823 83
all 2824
imp 2825 83
imp 2826 83
imp 2821 2827
imp 2828 83
imp 2829 83
all 2830
imp 2831 83
mp 419 882 882
intro 2833
intro 2834
mp 421 882 2835
intro 2836
dne 2837
= 7 221
imp 2839 83
all 2840
imp 2841 83
* 221 1
+ 2843 5
= 2844 218
imp 2845 83
all 2846
imp 2847 83
imp 2848 83
imp 2842 2849
imp 2850 83
imp 2851 83
all 2852
imp 2853 83
= 6 241
imp 2855 83
+ 361 1
= 2857 218
imp 2858 83
all 2859
imp 2860 83
+ 229 153
= 2862 241
imp 2863 83
all 2864
imp 2865 83
imp 2866 83
imp 2861 2867
imp 2868 83
spec 2852 6 882
= 154 218
imp 2871 83
all 2872
imp 2873 83
= 153 1
imp 2875 83
+ 2285 1
= 2877 5
imp 2878 83
all 2879
imp 2880 83
imp 2876 2881
imp 2355 2882
spec 192 6 882
spec 2883 241 2884
mp 2874 2885 882
mp 2856 2886 882
mp 2861 882 2887
+ 246 6
= 2889 153
spec 2864 1 882
+ 226 153
= 2892 1
s 259
+ 226 17
s 2895
= 2896 170
refl 2894
law 2898
subst 2897 259 17 882 2899
addS 246 5
law 2901
subst 2893 2894 153 2900 2902
mp 2890 2891 2903
intro 2904
mp 2866 2888 2905
intro 2906
mp 2869 2870 2907
intro 2908
mp 2854 882 2909
intro 2910
= 410 218
imp 2912 83
all 2913
imp 2914 83
+ 229 0
= 2916 241
imp 2917 83
all 2918
imp 2919 83
imp 2920 83
imp 2915 2921
imp 2922 83
spec 2852 0 882
spec 414 106 882
mp 2915 882 2925
* 241 170
+ 2927 0
= 2928 153
spec 2918 170 882
* 218 6
+ 2931 0
= 2932 1
+ 246 241
+ 226 218
= 2935 1
+ 64 1
+ 64 153
= 2937 2938
= 1 218
= 1 153
refl 6
law 2942
subst 2941 6 241 882 2943
refl 241
law 2945
subst 2940 241 6 2944 2946
+ 58 6
refl 2948
law 2949
subst 2939 6 241 2947 2950
subst 2936 2889 153 2903 2951
mulS 241 1
law 2953
add0 2927
law 2955
subst 2933 2927 2934 2954 2956
subst 2933 2934 153 2952 2957
mp 2929 2930 2958
intro 2959
mp 2920 2926 2960
intro 2961
mp 2923 2924 2962
intro 2963
mp 2854 882 2964
intro 2965
mp 2856 2911 2966
intro 2967
dne 2968
mp 2854 882 2969
intro 2970
gen 2971
mp 418 2838 2972
intro 2973
dne 2974
intro 2975
mp 258 882 882
intro 2977
intro 2978
mp 421 882 2979
intro 2980
dne 2981
mp 258 2976 2982
mp 2832 882 2983
intro 2984
gen 2985
mp 424 882 2986
intro 2987
dne 2988
intro 2989
gen 2990
mp 2770 2817 2991
gen 2992
mp 427 2758 2993
intro 2994
imp 91 414
spec 160 0 882
spec 2996 1 2997
spec 91 1 882
mp 91 2998 2999
gen 3000
mp 415 2995 3001
intro 3002
= 5 51
= 17 51
= 219 2211
imp 3006 83
all 3007
imp 3008 83
+ 2216 121
= 106 3010
imp 3011 83
all 3012
imp 3013 83
imp 3014 83
imp 3009 3015
imp 3016 83
= 7 2211
imp 3018 83
all 3019
imp 3020 83
+ 2216 5
= 106 3022
imp 3023 83
all 3024
imp 3025 83
imp 3026 83
imp 3021 3027
imp 3028 83
imp 3029 787
imp 3017 3030
* 51 106
s 3032
= 154 3033
imp 3034 83
all 3035
imp 3036 83
* 1 3033
+ 3038 17
= 121 3039
imp 3040 83
all 3041
imp 3042 83
imp 3043 83
imp 3037 3044
imp 3045 83
= 7 3033
imp 3047 83
all 3048
imp 3049 83
+ 3038 5
= 121 3051
imp 3052 83
all 3053
imp 3054 83
imp 3055 83
imp 3050 3056
imp 3057 83
imp 3058 98
imp 3046 3059
all 3060
= 357 309
imp 3062 83
all 3063
imp 3064 83
imp 3065 83
imp 307 3066
imp 3067 83
= 357 321
imp 3069 83
all 3070
imp 3071 83
imp 3072 83
imp 320 3073
imp 3074 83
imp 3075 98
imp 3068 3076
all 3077
all 3078
all 3079
spec 334 5 882
spec 3080 1 3081
spec 332 0 3082
spec 3061 17 3083
spec 3031 51 3084
mp 393 3085 882
mp 352 3086 882
intro 3087
mp 393 882 882
intro 3089
intro 3090
mp 395 882 3091
intro 3092
dne 3093
mp 393 3088 3094
intro 3095
mp 380 882 882
intro 3097
intro 3098
mp 395 882 3099
intro 3100
dne 3101
mp 380 3096 3102
intro 3103
mp 396 882 882
intro 3105
intro 3106
mp 398 882 3107
intro 3108
dne 3109
mp 396 3104 3110
intro 3111
mp 398 882 2600
intro 3113
dne 3114
mp 352 3112 3115
intro 3116
mp 399 3117 882
mp 3005 882 3118
intro 3119
gen 3120
mp 401 882 3121
intro 3122
dne 3123
mp 3004 882 3124
intro 3125
gen 3126
mp 404 882 3127
intro 3128
dne 3129
intro 3130
gen 3131
gen 3132
mp 409 3003 3133
intro 3134
+ 2627 17
= 3136 220
imp 3137 83
all 3138
imp 3139 83
imp 3140 83
imp 307 3141
imp 3142 83
* 218 220
s 3144
= 381 3145
imp 3146 83
all 3147
imp 3148 83
* 3145 1
+ 3150 106
= 3151 357
imp 3152 83
all 3153
imp 3154 83
imp 3155 83
imp 3149 3156
imp 3157 83
= 7 3145
imp 3159 83
all 3160
imp 3161 83
+ 3150 5
= 3163 357
imp 3164 83
all 3165
imp 3166 83
imp 3167 83
imp 3162 3168
imp 3169 83
imp 3170 1424
imp 3158 3171
* 221 357
s 3173
= 154 3174
imp 3175 83
all 3176
imp 3177 83
* 3174 1
+ 3179 17
= 3180 444
imp 3181 83
all 3182
imp 3183 83
imp 3184 83
imp 3178 3185
imp 3186 83
= 7 3174
imp 3188 83
all 3189
imp 3190 83
+ 3179 5
= 3192 444
imp 3193 83
all 3194
imp 3195 83
imp 3196 83
imp 3191 3197
imp 3198 83
imp 3199 98
imp 3187 3200
all 3201
= 247 496
imp 3203 83
all 3204
imp 3205 83
imp 3206 83
imp 245 3207
imp 3208 83
= 259 496
imp 3210 83
all 3211
imp 3212 83
imp 3213 83
imp 258 3214
imp 3215 83
imp 3216 98
imp 3209 3217
all 3218
all 3219
spec 271 121 882
spec 3220 273 3221
spec 3202 5 3222
spec 3172 1 3223
* 1 3145
+ 3225 5
= 357 3226
imp 3227 83
all 3228
imp 3229 83
imp 3230 83
imp 3162 3231
imp 3232 83
imp 3233 3170
* 2304 1
+ 3235 5
= 3236 444
imp 3237 83
all 3238
imp 3239 83
imp 3240 83
imp 2308 3241
imp 3242 83
imp 2317 3243
all 3244
= 496 280
imp 3246 83
all 3247
imp 3248 83
imp 3249 83
imp 278 3250
imp 3251 83
= 289 496
imp 3253 83
all 3254
imp 3255 83
imp 3256 83
imp 278 3257
imp 3258 83
imp 3252 3259
all 3260
all 3261
spec 300 121 882
spec 3262 106 3263
spec 3245 17 3264
spec 3234 5 3265
mp 316 3266 882
mp 3143 3224 3267
spec 3234 1 3265
mp 328 3269 882
mp 2652 3268 3270
intro 3271
intro 3272
gen 3273
gen 3274
gen 3275
gen 3276
gen 3277
mp 335 3135 3278
intro 3279
mp 286 882 2717
intro 3281
dne 3282
mp 278 882 3283
mp 284 882 882
intro 3285
intro 3286
mp 286 882 3287
intro 3288
dne 3289
spec 3138 1 882
= 2731 1
= 1 220
refl 121
law 3294
subst 3293 121 280 882 3295
subst 3292 280 121 3296 2738
mp 290 3291 3297
intro 3298
mp 3140 882 3299
intro 3300
gen 3301
mp 283 3290 3302
intro 3303
dne 3304
mp 293 3284 3305
intro 3306
intro 3307
gen 3308
gen 3309
gen 3310
gen 3311
mp 301 3280 3312
intro 3313
imp 231 83
all 3315
= 227 2895
+ 1 121
+ 1 106
= 3318 3319
= 121 106
imp 3320 3321
= 1170 13
= 220 5
imp 3323 3324
all 3325
spec 46 106 882
spec 3326 17 3327
spec 3322 226 3328
+ 2125 121
= 3330 1
= 357 1
+ 2843 106
+ 2125 106
= 3333 3334
= 8 106
imp 3336 83
all 3337
imp 3338 83
imp 3339 1424
imp 115 3340
spec 196 5 882
spec 3341 1 3342
= 381 221
imp 3344 83
all 3345
imp 3346 83
= 219 439
imp 3348 83
all 3349
imp 3350 83
+ 516 106
= 3352 357
+ 2843 121
= 3354 357
imp 3355 181
imp 3353 3356
imp 3351 3357
= 701 735
imp 3359 83
all 3360
imp 3361 83
+ 674 121
= 3363 444
* 439 1
+ 3365 220
= 3366 444
imp 3367 181
imp 3364 3368
imp 3362 3369
all 3370
= 734 798
imp 3372 83
all 3373
imp 3374 83
+ 736 220
= 3376 496
* 735 1
+ 3378 17
= 3379 496
imp 3380 181
imp 3377 3381
imp 3375 3382
all 3383
all 3384
= 219 1655
imp 3386 83
all 3387
imp 3388 83
+ 799 106
= 3390 726
* 798 1
+ 3392 17
= 3393 726
imp 3394 181
imp 3391 3395
imp 3389 3396
all 3397
all 3398
all 3399
= 227 790
= 230 790
imp 3402 181
imp 3401 3403
imp 225 3404
all 3405
all 3406
all 3407
all 3408
spec 239 220 882
spec 3409 121 3410
spec 3400 17 3411
spec 3385 106 3412
spec 3371 1 3413
spec 3358 5 3414
mp 3347 3415 882
mp 231 3416 882
mp 228 3417 882
mp 102 3343 3418
= 701 439
imp 3420 83
all 3421
imp 3422 83
= 3330 357
= 3333 357
imp 3425 3339
imp 3424 3426
imp 3423 3427
= 734 735
imp 3429 83
all 3430
imp 3431 83
+ 674 220
= 3433 444
+ 3365 121
= 3435 444
imp 3436 181
imp 3434 3437
imp 3432 3438
all 3439
+ 735 1
= 3441 798
imp 3442 83
all 3443
imp 3444 83
+ 736 357
= 3446 496
imp 3447 3381
imp 3445 3448
all 3449
all 3450
spec 3400 106 3411
spec 3451 17 3452
spec 3440 5 3453
spec 3428 1 3454
mp 225 3455 882
mp 228 3456 882
mp 231 3457 882
mp 181 3419 3458
subst 2012 5 1 3459 2020
subst 1425 1 5 3460 1445
refl 2895
law 3462
subst 3335 5 1 3461 3463
= 1 3352
refl 230
law 3466
subst 3465 230 220 882 3467
subst 3332 230 2895 3464 3468
subst 3331 220 2895 3469 882
mp 3317 3329 3470
mp 1770 882 3471
intro 3472
gen 3473
mp 3316 882 3474
intro 3475
dne 3476
mp 37 882 3477
intro 3478
gen 3479
mp 250 882 3480
intro 3481
dne 3482
intro 3483
mp 263 882 882
intro 3485
intro 3486
mp 265 882 3487
intro 3488
dne 3489
mp 263 3484 3490
intro 3491
mp 265 882 2979
intro 3493
dne 3494
mp 258 3492 3495
intro 3496
mp 266 3497 882
intro 3498
mp 251 882 882
intro 3500
intro 3501
mp 253 882 3502
intro 3503
dne 3504
mp 251 3499 3505
intro 3506
mp 245 882 882
intro 3508
intro 3509
mp 253 882 3510
intro 3511
dne 3512
mp 245 3507 3513
intro 3514
mp 254 3515 882
intro 3516
intro 3517
gen 3518
gen 3519
gen 3520
gen 3521
mp 272 3314 3522
intro 3523
s 3330
+ 3525 1
= 3526 3330
imp 3527 83
all 3528
imp 3529 83
spec 166 227 882
+ 3352 1
= 3532 3330
imp 3533 83
all 3534
imp 3535 83
= 3526 3352
imp 3537 83
all 3538
imp 3539 83
+ 2526 220
s 3541
+ 3542 1
* 439 17
+ 3544 121
= 3543 3545
imp 3546 83
all 3547
imp 3548 83
+ 3545 1
= 3550 5
imp 3551 83
all 3552
imp 3553 83
= 3543 5
imp 3555 83
all 3556
imp 3557 83
imp 3554 3558
imp 3549 3559
* 735 121
+ 3561 357
s 3562
+ 3563 1
= 3564 17
imp 3565 83
all 3566
imp 3567 83
= 3564 5
imp 3569 83
all 3570
imp 3571 83
imp 102 3572
imp 3568 3573
all 3574
s 227
spec 119 3576 882
spec 3575 230 3577
spec 3560 227 3578
+ 2125 221
+ 3580 1
= 3581 3352
imp 3582 83
all 3583
imp 3584 83
= 3526 3580
imp 3586 83
all 3587
imp 3588 83
+ 2526 439
= 3543 3590
imp 3591 83
all 3592
imp 3593 83
+ 3590 1
= 3595 5
imp 3596 83
all 3597
imp 3598 83
imp 3599 3558
imp 3594 3600
spec 3575 2935 3577
spec 3601 230 3602
+ 2125 218
+ 3604 1
= 3605 3580
imp 3606 83
all 3607
imp 3608 83
= 3526 3604
imp 3610 83
all 3611
imp 3612 83
+ 2526 221
= 3543 3614
imp 3615 83
all 3616
imp 3617 83
+ 3614 1
= 3619 5
imp 3620 83
all 3621
imp 3622 83
imp 3623 3558
imp 3618 3624
+ 226 241
spec 3575 3626 3577
spec 3625 2935 3627
= 3576 3626
= 3525 1
imp 3630 3558
spec 104 3576 882
spec 3631 3626 3632
= 1 3604
addS 226 106
law 3635
refl 3626
law 3637
subst 3634 3626 3576 3636 3638
mp 3629 3633 3639
mp 3613 3628 3640
+ 2125 1
= 3642 2125
imp 3643 83
all 3644
imp 3645 83
+ 2526 1
= 3647 2526
imp 3648 83
all 3649
imp 3650 83
= 701 5
imp 3652 83
all 3653
imp 3654 83
+ 2526 5
= 3619 3656
imp 3657 83
all 3658
imp 3659 83
imp 3655 3660
imp 3651 3661
+ 3561 1
= 3663 3561
imp 3664 83
all 3665
imp 3666 83
+ 3561 17
+ 3668 1
+ 3561 5
= 3669 3670
imp 3671 83
all 3672
imp 3673 83
imp 102 3674
imp 3667 3675
all 3676
* 798 220
+ 3678 1
= 3679 106
imp 3680 83
all 3681
imp 3682 83
+ 3678 17
+ 3684 1
= 3685 129
imp 3686 83
all 3687
imp 3688 83
imp 102 3689
imp 3683 3690
all 3691
all 3692
spec 138 226 882
spec 3693 226 3694
spec 3677 241 3695
spec 3662 218 3696
spec 86 226 882
mp 3646 3697 3698
mp 225 3699 882
mp 3609 3641 3700
mp 3589 3603 3701
+ 516 1
= 3703 3352
imp 3704 83
all 3705
imp 3706 83
= 3581 516
imp 3708 83
all 3709
imp 3710 83
= 3595 3544
imp 3712 83
all 3713
imp 3714 83
+ 3544 1
= 3716 5
imp 3717 83
all 3718
imp 3719 83
imp 3720 3599
imp 3715 3721
+ 3561 735
+ 3723 1
= 3724 17
imp 3725 83
all 3726
imp 3727 83
= 3724 5
imp 3729 83
all 3730
imp 3731 83
imp 102 3732
imp 3728 3733
all 3734
spec 119 2935 882
spec 3735 229 3736
spec 3722 230 3737
* 221 153
+ 3739 1
= 3740 516
imp 3741 83
all 3742
imp 3743 83
= 3581 3739
imp 3745 83
all 3746
imp 3747 83
* 439 241
= 3595 3749
imp 3750 83
all 3751
imp 3752 83
+ 3749 1
= 3754 5
imp 3755 83
all 3756
imp 3757 83
imp 3758 3599
imp 3753 3759
spec 3735 2931 3736
spec 3760 229 3761
= 2935 2931
= 3580 1
imp 3764 3599
spec 104 2935 882
spec 3765 2931 3766
= 1 3739
mulS 218 5
law 3769
refl 2931
law 3771
subst 3768 2931 2935 3770 3772
mp 3763 3767 3773
mp 3748 3762 3774
= 3754 674
imp 3776 83
all 3777
imp 3778 83
imp 2355 3779
imp 2525 3780
= 3441 735
imp 3782 83
all 3783
imp 3784 83
* 735 17
+ 3786 1
= 3787 736
imp 3788 83
all 3789
imp 3790 83
imp 102 3791
imp 3785 3792
all 3793
+ 798 1
= 3795 106
imp 3796 83
all 3797
imp 3798 83
* 798 17
+ 3800 1
= 3801 142
imp 3802 83
all 3803
imp 3804 83
imp 102 3805
imp 3799 3806
all 3807
all 3808
spec 151 218 882
spec 3809 218 3810
spec 3794 6 3811
spec 3781 1 3812
mp 2521 3813 2559
mp 189 3814 882
mp 3744 3775 3815
mp 3711 3738 3816
= 230 230
spec 3705 17 882
mp 3818 3819 3467
intro 3820
mp 3707 3817 3821
mp 3585 3702 3822
mp 3540 3579 3823
= 230 227
= 3352 1
imp 3826 3554
spec 104 230 882
spec 3827 227 3828
= 1 3330
refl 227
law 3831
subst 3830 227 220 882 3832
subst 3826 220 227 3833 882
mp 3825 3829 3834
mp 3536 3824 3835
mp 3530 3531 3836
intro 3837
imp 181 83
spec 216 1 882
spec 215 5 3840
mp 3839 3841 882
mp 189 3838 3842
intro 3843
dne 3844
intro 3845
intro 3846
intro 3847
gen 3848
gen 3849
gen 3850
gen 3851
gen 3852
gen 3853
mp 240 3524 3854
intro 3855
imp 1425 83
spec 192 1 882
spec 191 5 3858
imp 115 83
imp 3860 3339
spec 183 5 882
spec 3861 1 3862
mp 177 3863 882
mp 181 3859 3864
imp 1424 115
spec 104 5 882
spec 3866 1 3867
subst 1425 1 5 882 1445
mp 98 3868 3869
mp 102 882 3870
intro 3871
mp 3857 3865 3872
intro 3873
gen 3874
gen 3875
mp 217 3856 3876
intro 3877
mp 202 882 882
intro 3879
intro 3880
mp 205 882 3881
intro 3882
dne 3883
mp 201 3884 882
intro 3885
intro 3886
gen 3887
gen 3888
gen 3889
mp 210 3878 3890
intro 3891
= 154 17
imp 3893 83
all 3894
imp 3895 83
spec 166 5 882
= 381 17
imp 3898 83
all 3899
imp 3900 83
imp 102 2355
imp 3901 3902
spec 2368 1 2369
spec 3903 5 3904
imp 1424 83
imp 3906 2355
imp 115 3907
spec 192 5 882
spec 3908 1 3909
mp 102 3910 882
mp 185 3911 882
mp 189 3905 3912
mp 181 3913 882
mp 3896 3897 3914
intro 3915
dne 3916
intro 3917
intro 3918
gen 3919
gen 3920
mp 197 3892 3921
intro 3922
spec 175 1 882
mp 169 3924 882
= 219 106
imp 3926 83
all 3927
imp 3928 83
spec 3927 1 882
+ 218 5
= 3931 1
= 1 127
refl 129
law 3934
subst 3933 129 17 882 3935
subst 1775 17 129 3936 1783
= 3931 122
subst 2012 5 170 882 2020
+ 51 3319
+ 106 170
+ 121 6
= 1 3942
= 3942 1
+ 106 410
+ 121 641
= 3946 1
+ 51 107
+ 121 5
+ 51 3949
= 3950 410
= 122 3318
spec 15 106 882
spec 3952 1 3953
refl 3948
law 3955
subst 3951 107 3319 3954 3956
+ 121 410
+ 51 122
= 3958 3959
+ 220 8
+ 5 1169
= 3961 3962
all 3963
spec 34 106 882
spec 3964 51 3965
spec 3960 1 3966
subst 3947 3948 3940 3957 3967
= 3942 122
= 6 1
+ 1 51
spec 15 1 882
spec 14 51 3972
+ 5 51
= 1 3974
= 3974 1
+ 1 0
s 3977
+ 5 0
s 3979
= 3980 170
add0 1
law 3982
refl 3978
law 3984
subst 3981 3977 1 3983 3985
addS 1 0
law 3987
subst 3976 3978 170 3986 3988
refl 3971
law 3990
subst 3975 3971 170 3989 3991
subst 3970 3971 410 3973 3992
refl 3941
law 3994
subst 3969 170 410 3993 3995
subst 3944 3945 3940 3968 3996
subst 3943 3941 3940 3997 3995
+ 51 106
+ 3999 1
+ 1129 5
= 4001 1
+ 1129 1
= 4003 3959
+ 641 1
+ 51 8
= 4005 4006
all 4007
spec 23 51 882
spec 4008 106 4009
spec 4004 1 4010
subst 4002 3948 3940 3957 4011
= 3931 13
= 218 1
+ 106 51
spec 3952 51 3953
= 1 642
= 642 1
+ 106 0
s 4019
+ 121 0
s 4021
= 4022 170
add0 106
law 4024
refl 4020
law 4026
subst 4023 4019 106 4025 4027
addS 106 0
law 4029
subst 4018 4020 241 4028 4030
refl 4015
law 4032
subst 4017 4015 241 4031 4033
subst 4014 4015 3999 4016 4034
refl 381
law 4036
subst 4013 241 3999 4035 4037
subst 3932 4000 3940 4012 4038
subst 3932 3940 3941 3998 4039
subst 3938 170 5 3939 4040
subst 3932 129 17 3937 4041
mp 3898 3930 4042
intro 4043
mp 3929 882 4044
intro 4045
gen 4046
mp 173 3925 4047
intro 4048
dne 4049
mp 3901 882 4050
intro 4051
= 106 107
subst 1425 1 0 882 1445
= 1 4019
+ 17 0
add0 17
law 4057
refl 4056
law 4059
subst 4055 4056 17 4058 4060
subst 4053 0 1 4054 4061
subst 787 25 5 882 4062
mp 37 882 4063
intro 4064
dne 4065
mp 3901 882 4066
intro 4067
mp 169 4052 4068
intro 4069
dne 4070
mp 3901 882 4071
intro 4072
gen 4073
mp 101 882 4074
intro 4075
dne 4076
intro 4077
intro 4078
gen 4079
gen 4080
mp 193 3923 4081
intro 4082
imp 189 83
= 8 153
imp 4085 83
all 4086
imp 4087 83
imp 4084 4088
all 4089
imp 183 4090
all 4091
imp 91 83
= 8 0
imp 4094 83
all 4095
imp 4096 83
imp 4093 4097
all 4098
ind 183
mp 91 882 2999
intro 4101
dne 4102
intro 4103
gen 4104
mp 4099 4100 4105
= 25 241
imp 4107 83
all 4108
imp 4109 83
= 8 218
imp 4111 83
all 4112
imp 4113 83
spec 160 1 882
spec 159 17 4115
= 122 5
imp 4117 83
all 4118
imp 4119 83
imp 4120 83
= 8 121
imp 4122 83
all 4123
imp 4124 83
imp 4121 4125
spec 4126 1 882
= 219 6
imp 4128 83
all 4129
imp 4130 83
imp 4120 4131
spec 160 17 882
spec 4132 1 4133
mp 115 4134 882
subst 2365 170 5 3939 4135
mp 3901 882 4136
intro 4137
mp 3860 4127 4138
mp 3339 4116 4139
subst 4114 170 5 3939 4140
mp 4110 882 4141
intro 4142
gen 4143
mp 173 3925 4144
intro 4145
dne 4146
mp 4088 882 4147
intro 4148
= 8 241
imp 4150 83
all 4151
imp 4152 83
spec 91 6 882
subst 4153 0 1 4054 4154
mp 4088 882 4155
intro 4156
mp 169 4149 4157
intro 4158
dne 4159
intro 4160
gen 4161
intro 4162
gen 4163
mp 4092 4106 4164
mp 184 4083 4165
intro 4166
= 170 0
imp 4168 83
= 6 170
imp 4170 83
all 4171
imp 4172 83
imp 4169 4173
imp 175 4174
all 4175
= 0 0
imp 4177 83
= 0 170
imp 4179 83
all 4180
imp 4181 83
imp 4178 4182
ind 175
refl 0
law 4185
mp 4177 882 4186
intro 4187
dne 4188
intro 4189
mp 4183 4184 4190
= 170 170
spec 4171 1 882
refl 170
law 4194
mp 4192 4193 4195
intro 4196
intro 4197
intro 4198
gen 4199
mp 4176 4191 4200
mp 176 4167 4201
intro 4202
nz 1
law 4204
+ 5 170
= 4206 3979
+ 1 6
= 4208 3977
= 6 0
imp 4209 4210
+ 1 153
= 4212 13
= 153 5
imp 4213 4214
all 4215
spec 46 170 882
spec 4216 0 4217
spec 4211 5 4218
+ 17 6
= 4220 1
+ 153 5
= 4222 1
= 1 4056
add0 5
law 4225
refl 3979
law 4227
subst 4224 3979 5 4226 4228
subst 4223 5 3979 4229 882
+ 51 13
= 1 4222
+ 644 5
= 4233 1
+ 51 18
= 4235 410
spec 1303 1 1304
refl 4006
law 4238
subst 4236 8 13 4237 4239
+ 644 1
+ 51 25
= 4241 4242
spec 4008 5 4009
spec 4243 1 4244
subst 4234 4006 4231 4240 4245
= 4222 13
= 1 639
s 4056
= 4249 170
refl 3980
law 4251
subst 4250 3979 5 4226 4252
addS 5 0
law 4254
subst 640 3980 6 4253 4255
refl 3974
law 4257
subst 4248 3974 6 4256 4258
subst 2875 3974 641 1305 4259
refl 7
law 4261
subst 4247 6 641 4260 4262
subst 4223 4005 4231 4246 4263
subst 4232 7 4231 4264 4262
+ 5 410
+ 17 641
= 4267 1
+ 17 410
= 4269 4242
+ 106 8
+ 5 107
= 4271 4272
all 4273
spec 34 5 882
spec 4274 51 4275
spec 4270 1 4276
subst 4268 4006 4231 4240 4277
= 4220 25
refl 4206
law 4280
subst 4279 170 410 3993 4281
subst 4221 4266 4231 4278 4282
subst 4221 4231 7 4265 4283
subst 4221 7 3979 4230 4284
mp 4207 4219 4285
mp 4168 4205 4286
mp 83 882 4287
intro 4288
gen 4289
mp 164 882 4290
intro 4291
dne 4292
intro 4293
gen 4294
mp 167 4203 4295
intro 4296
= 381 153
imp 4298 83
all 4299
imp 4300 83
spec 4299 1 882
+ 241 5
= 4303 170
= 1 129
refl 25
law 4306
subst 4305 25 5 882 4307
subst 2012 5 25 4308 2020
= 4303 1
+ 51 42
s 25
s 129
= 1 4313
= 4313 1
+ 42 51
+ 5 106
+ 4317 51
= 4318 1
+ 1 644
= 4266 4006
spec 34 1 882
spec 33 51 4322
spec 4321 17 4323
+ 1 639
+ 5 4015
= 4326 8
= 107 3319
spec 15 17 882
spec 4328 51 4329
refl 4325
law 4331
subst 4327 639 644 4330 4332
+ 4317 1
= 4334 4272
spec 23 1 882
spec 22 17 4336
spec 4335 51 4337
subst 4319 4325 4320 4333 4338
subst 4319 4320 4311 4324 4339
s 42
= 1 4318
+ 42 0
s 4343
+ 4317 0
s 4345
= 4346 170
add0 42
law 4348
refl 4344
law 4350
subst 4347 4343 42 4349 4351
addS 42 0
law 4353
subst 4319 4344 4341 4352 4354
refl 4316
law 4356
subst 4342 4316 4341 4355 4357
= 4313 170
spec 4328 1 4329
refl 4312
law 4361
subst 4359 25 42 4360 4362
subst 4315 4341 4316 4358 4363
subst 4315 4316 4311 4340 4364
subst 4314 4312 4311 4365 4362
+ 3999 5
= 4367 1
+ 51 129
= 4369 410
refl 4242
law 4371
subst 4370 25 42 4360 4372
= 4000 3948
spec 4008 17 4009
spec 4374 1 4375
subst 4368 4242 4311 4373 4376
= 4303 13
= 241 1
= 1 4015
= 4015 1
= 4020 170
refl 4249
law 4383
subst 4382 4056 17 4058 4384
addS 17 0
law 4386
subst 4381 4249 153 4385 4387
refl 639
law 4389
subst 4380 639 153 4388 4390
subst 4379 639 644 4330 4391
refl 154
law 4393
subst 4378 153 644 4392 4394
subst 4310 4241 4311 4377 4395
subst 4310 4311 4312 4366 4396
subst 4304 25 5 4309 4397
mp 155 4302 4398
intro 4399
mp 4301 882 4400
intro 4401
gen 4402
mp 101 882 4403
intro 4404
dne 4405
intro 4406
gen 4407
gen 4408
mp 161 4297 4409
intro 4410
* 220 106
+ 4412 1
= 4413 140
imp 4414 83
all 4415
imp 4416 83
* 357 121
+ 4418 1
= 4419 4412
imp 4420 83
all 4421
imp 4422 83
* 5 106
* 121 1
+ 4424 4425
+ 4412 4426
= 4427 140
spec 4421 4426 882
* 17 121
+ 4430 64
+ 4418 4431
= 4432 543
+ 220 5
+ 357 17
= 1 4435
refl 4434
law 4437
subst 4436 4434 121 882 4438
subst 3293 121 4434 4439 3295
* 4435 5
+ 4430 4441
+ 4418 4442
* 4435 1
= 4443 4444
= 1 3949
refl 107
law 4447
subst 4446 107 17 882 4448
subst 1775 17 107 4449 1783
= 4443 1
* 106 220
+ 4424 4452
+ 1557 4453
+ 64 4454
* 4434 107
* 4435 3949
= 1 4457
= 4457 1
+ 5 220
* 4460 3319
+ 17 357
+ 5 121
* 4462 4463
= 4464 1
+ 64 4424
+ 1557 4452
+ 4466 4467
* 5 17
+ 4469 4430
* 121 357
+ 358 4471
+ 4470 4472
= 4473 1
+ 4424 4467
+ 64 4475
+ 4430 4472
+ 4469 4477
+ 4469 1
= 4478 4479
+ 358 1
+ 4430 4481
+ 4430 1
+ 358 4483
= 4482 4484
+ 4452 8
+ 4452 1
+ 5 4487
= 4486 4488
all 4489
spec 34 4424 882
spec 4490 1557 4491
spec 4485 4452 4492
refl 4476
law 4494
subst 4480 4475 4454 4493 4495
+ 4470 1
+ 4469 4483
= 4497 4498
* 17 106
+ 4500 5
+ 4501 1
+ 4500 8
= 4502 4503
all 4504
spec 23 64 882
spec 4505 4424 4506
spec 4499 4467 4507
subst 4474 4476 4455 4496 4508
* 5 3319
* 220 3319
+ 4510 4511
* 17 4463
* 357 4463
+ 4513 4514
= 4515 1
+ 4466 4511
+ 4470 4514
= 4518 4497
= 4514 1
+ 1157 4412
* 357 5
+ 4522 4418
= 4523 1
+ 1557 4412
+ 358 4418
= 4526 4481
* 357 1
= 4528 1611
spec 66 220 882
spec 4529 106 4530
refl 4525
law 4532
subst 4527 4412 4452 4531 4533
+ 1 4418
= 4523 4535
spec 4529 1 4530
refl 4521
law 4538
subst 4536 1157 1557 4537 4539
subst 4524 4525 4467 4534 4540
* 357 8
+ 4522 4528
= 4542 4543
* 444 8
* 444 5
* 444 1
+ 4546 4547
= 4545 4548
all 4549
spec 74 220 882
spec 4550 1 4551
spec 4544 106 4552
subst 4520 4521 4467 4541 4553
refl 4517
law 4555
subst 4519 4511 4467 4554 4556
+ 1 4514
= 4515 4558
= 4513 1
+ 59 4424
+ 69 4430
+ 1 4430
= 4562 4563
* 1 17
= 70 4565
spec 66 5 882
spec 4566 1 4567
refl 4561
law 4569
subst 4564 59 64 4568 4570
* 106 8
* 106 1
+ 142 4573
= 4572 4574
all 4575
spec 74 5 882
spec 4576 1 4577
spec 72 106 4578
subst 4560 4561 4466 4571 4579
refl 4512
law 4581
subst 4559 4510 4466 4580 4582
subst 4516 4517 4468 4557 4583
* 4462 1
+ 70 4528
= 4585 4586
* 129 1
+ 4573 59
= 4588 4589
all 4590
spec 80 5 882
spec 4591 220 4592
spec 4587 3319 4593
subst 4465 4512 4468 4584 4594
subst 4465 4468 4455 4509 4595
* 4460 107
* 4462 3949
= 4598 4585
refl 4597
law 4600
subst 4599 107 3319 3954 4601
* 1 3949
= 4457 4603
+ 357 1
+ 1 357
= 4605 4606
spec 15 220 882
spec 4607 5 4608
refl 4456
law 4610
subst 4604 4434 4460 4609 4611
subst 4459 4597 4461 4602 4612
subst 4459 4461 4455 4596 4613
subst 4458 4456 4455 4614 4611
+ 1557 4424
+ 64 4616
+ 4452 4617
+ 358 4430
+ 4469 4619
+ 4471 4620
= 4621 1
+ 4452 4616
+ 64 4623
+ 4471 4619
+ 4469 4625
= 4626 4479
= 4625 1
+ 4452 4424
+ 1557 4629
+ 4471 4430
+ 358 4631
= 4632 4481
+ 4471 1
+ 1 4471
= 4634 4635
spec 15 4452 882
spec 4636 4424 4637
refl 4630
law 4639
subst 4633 4629 4453 4638 4640
+ 4471 4481
+ 358 4634
= 4642 4643
* 220 444
+ 4645 8
+ 4645 1
+ 5 4647
= 4646 4648
all 4649
spec 34 4452 882
spec 4650 1557 4651
spec 4644 4424 4652
subst 4628 4630 4454 4641 4653
refl 4624
law 4655
subst 4627 4623 4454 4654 4656
+ 4471 4479
+ 4469 4634
= 4658 4659
spec 4650 64 4651
spec 4660 4616 4661
subst 4622 4624 4455 4657 4662
* 4434 1
+ 4424 4664
+ 4452 4665
+ 4471 4442
= 4667 4634
= 4442 1
+ 64 1557
+ 4424 4670
+ 4469 358
+ 4430 4672
= 4673 1
+ 4424 1557
+ 64 4675
+ 4430 358
+ 4469 4677
= 4678 4479
= 4483 4563
spec 15 4424 882
spec 4680 1557 4681
refl 4676
law 4683
subst 4679 4675 4616 4682 4684
+ 4430 4479
= 4686 4498
spec 4490 64 4491
spec 4687 1557 4688
subst 4674 4676 4617 4685 4689
= 4442 4483
= 4441 1
* 4460 1
* 4462 5
= 4694 1
+ 59 1157
+ 69 4522
= 4697 1
+ 64 1157
+ 4469 4522
= 4700 4479
refl 4699
law 4702
subst 4701 1157 1557 4537 4703
+ 1 4522
= 4697 4705
refl 4696
law 4707
subst 4706 59 64 4568 4708
subst 4698 4699 4670 4704 4709
spec 4587 1 4593
subst 4695 4696 4670 4710 4711
= 4441 64
refl 4664
law 4714
subst 4713 4434 4460 4609 4715
subst 4692 4693 4670 4712 4716
refl 4665
law 4718
subst 4691 4664 4670 4717 4719
subst 4669 4671 4617 4690 4720
refl 4666
law 4722
subst 4668 4665 4617 4721 4723
+ 1 4442
= 4443 4725
+ 4412 4665
refl 4727
law 4728
subst 4726 4412 4452 4531 4729
subst 4451 4666 4618 4724 4730
subst 4451 4618 4455 4663 4731
subst 4451 4455 4456 4615 4732
subst 4445 107 17 4450 4733
subst 4433 4434 121 4440 4734
mp 4428 4429 4735
intro 4736
mp 4423 882 4737
intro 4738
gen 4739
mp 110 882 4740
intro 4741
dne 4742
mp 4417 882 4743
intro 4744
gen 4745
mp 125 882 4746
intro 4747
dne 4748
intro 4749
intro 4750
gen 4751
gen 4752
gen 4753
gen 4754
mp 152 4411 4755
intro 4756
+ 220 106
+ 4758 1
= 4759 127
imp 4760 83
all 4761
imp 4762 83
+ 357 121
+ 4764 1
= 4765 4758
imp 4766 83
all 4767
imp 4768 83
+ 4758 8
= 4770 127
spec 4767 8 882
+ 4764 18
= 4773 3319
+ 4435 1
= 4773 4775
= 4773 1
+ 106 220
+ 5 4778
+ 1 4779
+ 4434 107
+ 4435 3949
= 1 4782
= 4782 1
+ 4460 3319
+ 4462 4463
= 4786 1
+ 1 4778
+ 5 4788
spec 4274 1 4275
spec 32 4778 4790
+ 220 3319
+ 5 4792
+ 357 4463
+ 17 4794
= 4795 25
= 4794 1
+ 1 4758
+ 5 4764
= 4799 8
spec 4607 106 4608
refl 4798
law 4802
subst 4800 4758 4778 4801 4803
+ 357 8
+ 5 4605
= 4805 4806
+ 444 8
+ 5 2338
= 4808 4809
all 4810
spec 34 220 882
spec 4811 1 4812
spec 4807 106 4813
subst 4797 4798 4788 4804 4814
refl 4793
law 4816
subst 4796 4792 4788 4815 4817
+ 4462 1
+ 17 4605
= 4819 4820
+ 129 1
= 4822 4271
all 4823
spec 23 5 882
spec 4824 220 4825
spec 4821 3319 4826
subst 4787 4793 4789 4818 4827
subst 4787 4789 4780 4791 4828
+ 4460 107
+ 4462 3949
= 4831 4819
refl 4830
law 4833
subst 4832 107 3319 3954 4834
+ 1 3949
= 4782 4836
refl 4781
law 4838
subst 4837 4434 4460 4609 4839
subst 4784 4830 4785 4835 4840
subst 4784 4785 4780 4829 4841
subst 4783 4781 4780 4842 4839
+ 4778 13
+ 121 357
+ 5 17
+ 4845 4846
= 4847 1
+ 1 4460
+ 106 4849
+ 5 4462
+ 121 4851
= 4852 1
+ 106 4460
+ 1 4854
+ 121 4462
+ 5 4856
= 4857 8
+ 121 25
+ 17 122
= 4859 4860
spec 3964 5 3965
spec 4861 220 4862
refl 4855
law 4864
subst 4858 4854 4779 4863 4865
+ 121 8
+ 5 122
= 4867 4868
spec 3964 1 3965
spec 4869 4460 4870
subst 4853 4855 4780 4866 4871
+ 220 13
+ 106 4873
+ 357 4846
+ 121 4875
= 4876 122
= 4875 1
+ 1 4434
+ 5 4435
= 4880 8
refl 4879
law 4882
subst 4881 4434 4460 4609 4883
spec 4807 5 4813
subst 4878 4879 4849 4884 4885
refl 4874
law 4887
subst 4877 4873 4849 4886 4888
+ 4845 1
+ 121 4605
= 4890 4891
+ 4434 1
= 4893 3961
all 4894
spec 23 106 882
spec 4895 220 4896
spec 4892 13 4897
subst 4848 4874 4850 4889 4898
subst 4848 4850 4780 4872 4899
+ 4778 8
+ 4845 18
= 4902 4890
refl 4901
law 4904
subst 4903 8 13 4237 4905
+ 1 18
= 4773 4907
refl 4770
law 4909
subst 4908 4758 4778 4801 4910
subst 4777 4901 4844 4906 4911
subst 4777 4844 4780 4900 4912
subst 4777 4780 4781 4843 4913
subst 4776 107 17 4450 4914
subst 4774 4434 121 4440 4915
mp 4771 4772 4916
intro 4917
mp 4769 882 4918
intro 4919
gen 4920
mp 110 882 4921
intro 4922
dne 4923
mp 4763 882 4924
intro 4925
gen 4926
mp 125 882 4927
intro 4928
dne 4929
intro 4930
intro 4931
gen 4932
gen 4933
gen 4934
gen 4935
mp 139 4757 4936
intro 4937
= 122 17
imp 4939 83
all 4940
imp 4941 83
= 1169 106
imp 4943 83
all 4944
imp 4945 83
= 4867 17
spec 4944 8 882
+ 220 18
= 4949 1
= 4949 13
= 1 121
+ 220 17
= 1 4953
refl 3949
law 4955
subst 4954 3949 106 882 4956
refl 106
law 4958
subst 4952 106 3949 4957 4959
+ 1 4463
+ 3949 1
+ 4953 5
= 1 4963
= 4963 1
+ 4463 1
+ 17 220
+ 4967 5
= 4968 1
+ 5 3318
spec 32 121 4790
+ 17 4434
= 4972 25
spec 1171 1 1172
refl 4868
law 4975
subst 4973 122 3318 4974 4976
+ 4967 1
+ 17 1169
= 4978 4979
spec 4824 121 4825
spec 4980 1 4981
subst 4969 4868 4970 4977 4982
subst 4969 4970 4961 4971 4983
= 4963 13
spec 1171 5 1172
refl 4962
law 4987
subst 4985 3949 4463 4986 4988
subst 4965 4966 4961 4984 4989
subst 4964 4962 4961 4990 4988
+ 121 13
+ 220 4846
= 4993 1
+ 5 4953
= 4995 8
refl 4836
law 4997
subst 4996 3949 4463 4986 4998
all 4807
spec 34 121 882
spec 5000 1 5001
spec 3963 5 5002
subst 4994 4836 4961 4999 5003
= 4949 1169
refl 4867
law 5006
subst 5005 8 13 4237 5007
subst 4950 4992 4961 5004 5008
subst 4950 4961 4962 4991 5009
subst 4951 3949 106 4960 5010
subst 4950 107 17 4450 5011
mp 4947 4948 5012
intro 5013
mp 4946 882 5014
intro 5015
gen 5016
mp 110 882 5017
intro 5018
dne 5019
mp 4942 882 5020
intro 5021
gen 5022
mp 110 882 5023
intro 5024
dne 5025
intro 5026
intro 5027
gen 5028
gen 5029
gen 5030
mp 120 4938 5031
intro 5032
= 3979 1
spec 100 0 882
= 4056 1
subst 5036 5 1 882 4226
mp 5034 5035 5037
intro 5038
intro 5039
gen 5040
gen 5041
mp 105 5033 5042
intro 5043
= 3971 170
spec 94 51 882
= 1 6
subst 5047 170 410 3993 4195
subst 3976 410 170 5048 3973
mp 5045 5046 5049
intro 5050
gen 5051
mp 97 5044 5052
intro 5053
spec 89 1 882
spec 3 1 882
mp 3 5055 5056
intro 5057
gen 5058
mp 92 5054 5059
intro 5060
= 3977 1
spec 84 0 882
mp 5062 5063 3983
intro 5064
gen 5065
mp 87 5061 5066
intro 5067
+ 106 17
* 5069 5
= 5070 1
* 1 18
* 5 5069
= 5073 1
+ 4565 64
+ 4424 4469
= 5076 1
+ 70 64
+ 142 4469
+ 142 1
= 5079 5080
spec 66 1 882
spec 65 5 5082
refl 5078
law 5084
subst 5081 64 59 5083 5085
+ 1 4469
= 5076 5087
spec 65 17 5082
refl 5075
law 5090
subst 5088 4565 70 5089 5091
subst 5077 5078 77 5086 5092
* 5 107
+ 4424 59
= 5094 5095
spec 74 1 882
spec 73 17 5097
spec 5096 5 5098
subst 5074 5075 77 5093 5099
* 5069 1
* 1 5069
= 5101 5102
spec 66 18 882
spec 5103 1 5104
subst 5071 5072 77 5100 5105
gen 5106
gen 5107
gen 5108
mp 81 5068 5109
intro 5110
* 17 4206
* 17 170
+ 69 5113
= 5112 5114
imp 72 5115
all 5116
* 5 3977
* 5 0
+ 59 5119
= 5118 5120
ind 72
* 17 3979
= 5123 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 5127 5128
* 17 0
= 1 5130
mul0 5
law 5132
refl 5119
law 5134
subst 5131 5119 0 5133 5135
refl 5126
law 5137
subst 5129 0 5119 5136 5138
= 1 5127
add0 59
law 5141
subst 5140 5126 59 5142 5138
subst 5125 5126 5120 5139 5143
= 5123 70
refl 5118
law 5146
subst 5145 3977 1 3983 5147
subst 5124 59 5120 5144 5148
mp 5121 5122 5149
* 106 4220
= 5151 1
* 17 9
s 18
* 106 5154
= 5155 1
+ 68 17
* 106 18
+ 5158 106
= 5159 1
+ 71 17
* 106 17
+ 5162 142
+ 5163 106
= 5164 1
+ 70 17
+ 69 5166
+ 142 106
+ 5162 5168
+ 5162 1
= 5169 5170
* 106 6
= 1 5172
mulS 17 1
law 5174
refl 5113
law 5176
subst 5173 5113 5166 5175 5177
refl 5167
law 5179
subst 5171 5166 5113 5178 5180
+ 5163 1
+ 5162 5080
= 5182 5183
* 121 106
+ 5185 5
+ 5186 1
+ 5185 8
= 5187 5188
all 5189
spec 23 69 882
spec 5190 70 5191
spec 5184 17 5192
subst 5165 5167 5114 5181 5193
= 5159 3319
refl 5157
law 5196
subst 5195 68 71 882 5197
subst 5160 5161 5114 5194 5198
mulS 17 8
law 5200
subst 5156 5157 5114 5199 5201
= 5151 4573
addS 5 1
law 5204
refl 5112
law 5206
subst 5203 4206 9 5205 5207
subst 5152 5153 5114 5202 5208
intro 5209
gen 5210
mp 5117 5150 5211
gen 5212
gen 5213
mp 75 5111 5214
intro 5215
* 5 170
= 5217 2639
imp 65 5218
all 5219
* 1 0
= 5221 48
ind 65
= 5119 1
* 0 5
= 1 5225
spec 49 1 882
refl 48
law 5228
subst 5226 48 0 5227 5229
mul0 1
law 5231
subst 5224 0 48 5230 5232
mp 5222 5223 5233
* 17 6
= 5235 1
+ 59 5
+ 69 17
= 5238 1
+ 64 5
* 6 17
= 1 5241
spec 62 1 882
spec 61 5 5243
refl 2639
law 5245
subst 5242 2639 5240 5244 5246
= 5238 42
refl 5237
law 5249
subst 5248 59 64 882 5250
subst 5239 5240 2639 5247 5251
mulS 5 1
law 5253
subst 5236 5237 2639 5252 5254
intro 5255
gen 5256
mp 5220 5234 5257
gen 5258
mp 67 5216 5259
intro 5260
* 6 170
+ 5217 170
= 5262 5263
imp 61 5264
all 5265
+ 5221 0
= 2799 5267
ind 61
= 2803 1
= 0 1
+ 5119 0
= 1 5272
add0 5221
law 5274
refl 5267
law 5276
subst 5273 5267 5221 5275 5277
= 1 5119
refl 5221
law 5280
subst 5279 5221 0 5232 5281
subst 5271 5221 5267 5278 5282
subst 5270 0 5267 5283 2807
mp 5268 5269 5284
* 153 6
= 5286 1
* 153 5
+ 5288 153
= 5289 1
+ 60 6
+ 69 5
+ 5292 153
= 5293 1
+ 60 5
s 5295
+ 5292 17
s 5297
= 5298 1
+ 5237 1
s 5300
+ 5238 5
s 5302
= 5303 1
+ 5237 170
+ 5238 6
= 5306 4208
= 1 5235
refl 5217
law 5309
subst 5308 5217 5237 5254 5310
refl 5305
law 5312
subst 5307 5237 5217 5311 5313
= 1 5306
addS 5237 1
law 5316
subst 5315 5305 5301 5317 5313
subst 5304 5305 5263 5314 5318
= 5298 170
+ 5292 1
+ 5128 5
= 5321 5322
+ 5162 5
+ 5324 1
+ 5170 5
= 5325 5326
all 5327
spec 29 59 882
spec 5328 1 5329
spec 5323 5 5330
refl 5296
law 5332
subst 5320 5295 5300 5331 5333
subst 5299 5301 5263 5319 5334
addS 60 5
law 5336
subst 5294 5296 5263 5335 5337
= 5289 4212
subst 5339 58 60 882 2950
subst 5290 5291 5263 5338 5340
mulS 6 1
law 5342
subst 5287 2948 5263 5341 5343
intro 5344
gen 5345
mp 5266 5285 5346
gen 5347
mp 63 5261 5348
intro 5349
* 51 170
= 5351 170
imp 56 5352
all 5353
* 51 0
= 5355 0
ind 56
mul0 51
law 5358
mp 5356 5357 5359
* 51 6
= 5361 1
+ 55 51
+ 338 51
= 5364 1
+ 55 0
s 5366
+ 338 0
s 5368
= 5369 1
s 55
= 339 170
refl 5371
law 5373
subst 5372 55 1 882 5374
= 5369 170
add0 55
law 5377
refl 5367
law 5379
subst 5376 5366 55 5378 5380
subst 5370 5371 170 5375 5381
addS 55 0
law 5383
subst 5365 5367 170 5382 5384
mulS 51 1
law 5386
subst 5362 5363 170 5385 5387
intro 5388
gen 5389
mp 5354 5360 5390
mp 57 5350 5391
intro 5392
* 5 51
= 5394 1
+ 5221 1
+ 5119 5
= 5397 1
= 5397 13
refl 5396
law 5400
subst 5399 5221 0 5232 5401
subst 5398 2 1 5056 5402
mulS 1 0
law 5404
subst 5395 5396 1 5403 5405
gen 5406
mp 54 5393 5407
intro 5408
* 0 170
= 5410 0
imp 49 5411
all 5412
* 0 0
= 5414 0
ind 49
mul0 0
law 5417
mp 5415 5416 5418
* 0 6
= 5420 1
+ 48 0
+ 5225 0
= 5423 1
add0 48
law 5425
subst 5424 48 0 882 5426
mulS 0 1
law 5428
subst 5421 5422 0 5427 5429
intro 5430
gen 5431
mp 5413 5419 5432
mp 50 5409 5433
intro 5434
= 107 25
imp 5436 1770
= 122 8
= 121 5
imp 5438 5439
all 5440
spec 40 17 882
spec 5441 5 5442
spec 5437 1 5443
= 129 1
= 4317 1
spec 14 5 3972
subst 5446 13 8 5447 882
subst 5445 42 8 5448 4360
mp 36 5444 5449
intro 5450
gen 5451
gen 5452
gen 5453
mp 47 5435 5454
intro 5455
+ 17 170
= 5457 4206
imp 5458 37
imp 38 5459
all 5460
= 3979 3977
imp 5462 98
ind 38
subst 5036 3977 1 3983 882
subst 1424 3979 1 5465 4229
intro 5466
mp 5463 5464 5467
= 4312 9
inj 25 8
law 5470
+ 106 6
= 5472 1
subst 5473 4206 9 5205 882
= 1 5472
addS 17 1
law 5476
refl 5457
law 5478
subst 5475 5457 4312 5477 5479
subst 4315 5457 9 5474 5480
mp 5469 5471 5481
mp 36 882 5482
intro 5483
intro 5484
gen 5485
mp 5461 5468 5486
gen 5487
gen 5488
mp 41 5456 5489
intro 5490
+ 106 18
= 5492 1
+ 5069 5
= 5494 1
+ 4846 1
+ 17 106
+ 5497 1
+ 17 107
= 5498 5499
spec 4824 17 4825
spec 5500 1 5501
= 5494 13
spec 4328 5 4329
refl 19
law 5505
subst 5503 18 4846 5504 5506
subst 5495 5496 31 5502 5507
= 1 5494
+ 5069 1
+ 106 25
= 5510 5511
= 4962 4867
all 5513
spec 23 17 882
spec 5514 5 5515
spec 5512 1 5516
subst 5509 19 20 5517 5506
subst 5493 19 31 5508 5518
gen 5519
gen 5520
gen 5521
mp 35 5491 5522
intro 5523
+ 17 13
+ 129 17
= 1 5526
spec 5514 1 5515
spec 4823 5 5528
refl 26
law 5530
subst 5527 26 5525 5529 5531
= 5492 107
refl 20
law 5534
subst 5533 8 13 4237 5535
subst 5493 5525 26 5532 5536
subst 5495 20 26 5537 5517
gen 5538
gen 5539
gen 5540
mp 30 5524 5541
intro 5542
+ 18 170
+ 17 4206
= 5544 5545
imp 21 5546
all 5547
+ 8 0
+ 5 3977
= 5549 5550
ind 21
+ 18 0
= 5553 1
= 18 25
= 1 3979
refl 3977
law 5557
subst 5556 3977 1 3983 5558
refl 8
law 5560
subst 5555 1 3977 5559 5561
add0 8
law 5563
subst 5554 8 5550 5562 5564
mp 5551 5552 5565
+ 5069 6
= 5567 1
s 19
s 5494
= 5570 1
s 20
s 5492
= 5573 1
+ 17 9
+ 106 5154
= 5576 107
= 1 4220
subst 5578 4206 9 5205 4281
refl 5575
law 5580
subst 5577 9 4206 5579 5581
= 1 5576
addS 17 8
law 5584
subst 5583 5575 5572 5585 5581
subst 5574 5575 5545 5582 5586
= 5570 170
refl 5569
law 5589
subst 5588 19 20 882 5590
subst 5571 5572 5545 5587 5591
addS 18 1
law 5593
subst 5568 5569 5545 5592 5594
intro 5595
gen 5596
mp 5548 5566 5597
gen 5598
gen 5599
mp 24 5543 5600
intro 5601
+ 170 5
= 4206 5603
imp 14 5604
all 5605
= 3977 2
ind 14
+ 0 5
= 1 5609
refl 2
law 5611
subst 5610 2 1 5056 5612
subst 5034 1 2 5613 3983
mp 5607 5608 5614
= 5154 1
s 13
+ 6 17
= 1 5618
spec 11 1 882
spec 10 5 5620
refl 5603
law 5622
subst 5619 5603 5617 5621 5623
= 5154 170
refl 9
law 5626
subst 5625 8 13 882 5627
subst 5616 5617 5603 5624 5628
subst 4221 9 5603 5629 5205
intro 5630
gen 5631
mp 5606 5615 5632
gen 5633
mp 16 5602 5634
intro 5635
+ 6 170
s 4206
= 5637 5638
imp 10 5639
all 5640
+ 170 0
= 5642 3978
ind 10
+ 6 0
= 5645 1
subst 4170 1 3977 5559 4195
add0 170
law 5648
subst 5646 170 3978 5647 5649
mp 5643 5644 5650
+ 153 6
= 5652 1
s 7
s 4222
= 5655 1
s 9
s 5154
= 5658 170
refl 5657
law 5660
subst 5659 9 4206 5579 5661
= 5655 170
refl 5654
law 5664
subst 5663 7 9 882 5665
subst 5656 5657 5638 5662 5666
addS 6 1
law 5668
subst 5653 5654 5638 5667 5669
intro 5670
gen 5671
mp 5641 5651 5672
gen 5673
mp 12 5636 5674
intro 5675
+ 0 170
= 5677 170
imp 3 5678
all 5679
+ 0 0
= 5681 0
ind 3
add0 0
law 5684
mp 5682 5683 5685
+ 0 6
= 5687 1
s 2
s 5609
= 5690 170
refl 5689
law 5692
subst 5691 2 1 882 5693
addS 0 1
law 5695
subst 5688 5689 170 5694 5696
intro 5697
gen 5698
mp 5680 5686 5699
mp 4 5676 5700"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = ((n0 + (Nat.succ 0)) * n2)) → False)) → False) → (((Nat.succ 0) + n3) = ((n0 + (Nat.succ 0)) * n2))) → ((((∀ n5 : Nat, (((((n0 + (Nat.succ 0)) * n2) + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n3 + (Nat.succ 0)) = ((n0 + (Nat.succ 0)) * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n2)))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = ((n0 + (Nat.succ 0)) * n2))) → (((Nat.succ 0) + n3) = ((n0 + (Nat.succ 0)) * n2))) ∧ ((∃ n5 : Nat, ((((n0 + (Nat.succ 0)) * n2) + n5) = (Nat.succ 0))) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))))))) → ((n3 + (Nat.succ 0)) = ((n0 + (Nat.succ 0)) * n4)))))))))) :=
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
