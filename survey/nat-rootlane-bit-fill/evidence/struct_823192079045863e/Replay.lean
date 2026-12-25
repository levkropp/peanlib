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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n6
+ 9 1
v n7
= 10 11
imp 12 5
all 13
imp 14 5
v n5
v n4
+ 16 17
= 18 9
imp 15 19
+ 11 1
= 21 9
imp 22 5
all 23
imp 24 5
z
= 17 26
imp 25 27
imp 28 5
imp 20 29
imp 30 5
s 26
s 32
+ 33 1
* 32 0
s 35
= 34 36
imp 37 5
all 38
imp 39 5
* 1 36
+ 41 32
= 3 42
imp 43 5
all 44
imp 45 5
imp 46 5
imp 40 47
imp 48 5
s 3
+ 50 1
v n9
= 51 52
imp 53 5
all 54
imp 55 5
s 0
+ 57 1
v n3
* 50 59
s 60
= 58 61
imp 62 5
all 63
imp 64 5
* 1 61
+ 66 0
= 17 67
imp 68 5
all 69
imp 70 5
imp 71 5
imp 65 72
imp 73 5
* 0 33
s 75
+ 76 1
s 50
* 78 59
s 79
= 77 80
imp 81 5
all 82
imp 83 5
* 1 80
+ 85 75
= 17 86
imp 87 5
all 88
imp 89 5
imp 90 5
imp 84 91
imp 92 5
imp 74 93
imp 56 94
all 95
all 96
s 9
+ 98 1
s 11
* 100 0
s 101
= 99 102
imp 103 5
all 104
imp 105 5
* 1 102
+ 107 9
= 3 108
imp 109 5
all 110
imp 111 5
imp 112 5
imp 106 113
imp 114 5
imp 115 5
imp 97 116
imp 117 5
imp 118 5
imp 49 119
imp 120 5
imp 121 5
all 122
imp 123 5
imp 124 5
all 125
imp 126 5
v n11
= 51 128
imp 129 5
all 130
imp 131 5
imp 132 94
all 133
all 134
s 16
+ 136 1
s 52
* 138 0
s 139
= 137 140
imp 141 5
all 142
imp 143 5
* 1 140
+ 145 16
= 3 146
imp 147 5
all 148
imp 149 5
imp 150 5
imp 144 151
imp 152 5
imp 153 5
imp 135 154
imp 155 5
imp 156 5
imp 49 157
imp 158 5
imp 159 5
all 160
imp 161 5
imp 162 5
all 163
imp 164 5
v n10
= 51 166
imp 167 5
all 168
imp 169 5
imp 170 94
all 171
all 172
s 17
+ 174 1
v n8
s 176
* 177 0
s 178
= 175 179
imp 180 5
all 181
imp 182 5
* 1 179
+ 184 17
= 3 185
imp 186 5
all 187
imp 188 5
imp 189 5
imp 183 190
imp 191 5
imp 192 5
imp 173 193
imp 194 5
imp 195 5
imp 49 196
imp 197 5
imp 198 5
all 199
imp 200 5
imp 201 5
all 202
imp 203 5
= 0 26
= 1 26
imp 205 206
+ 32 1
= 208 3
imp 209 5
all 210
imp 211 5
= 58 59
imp 213 5
all 214
imp 215 5
* 3 0
+ 217 1
* 176 59
= 218 219
imp 220 5
imp 216 221
imp 222 5
imp 223 5
all 224
imp 225 5
imp 212 226
imp 227 5
imp 207 228
imp 229 5
* 11 59
= 231 1
imp 230 232
imp 204 233
imp 165 234
imp 127 235
imp 31 236
all 237
all 238
all 239
all 240
all 241
imp 8 242
all 243
all 244
all 245"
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
= 7 17
imp 223 89
all 224
imp 225 89
imp 200 226
all 227
all 228
s 127
+ 230 1
v n5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 230 5
+ 238 112
= 239 232
* 230 1
+ 241 17
= 242 232
imp 243 204
imp 240 244
imp 237 245
all 246
all 247
all 248
all 249
all 250
all 251
s 112
+ 253 1
= 254 232
imp 255 89
all 256
imp 257 89
* 127 112
+ 259 17
= 260 232
imp 261 89
imp 258 262
imp 263 89
= 7 232
imp 265 89
all 266
imp 267 89
* 127 5
+ 269 1
= 270 232
imp 271 89
imp 268 272
imp 273 89
= 112 5
= 17 1
imp 276 89
imp 275 277
imp 278 89
imp 274 279
imp 264 280
all 281
all 282
all 283
all 284
all 285
all 286
= 17 0
= 5 0
imp 288 289
= 216 112
imp 291 89
all 292
imp 293 89
= 7 127
imp 295 89
all 296
imp 297 89
* 112 17
+ 299 1
= 300 127
imp 301 89
imp 298 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 294 307
imp 308 89
imp 290 309
imp 310 89
imp 288 191
+ 148 1
= 313 127
imp 314 89
imp 298 315
imp 316 89
imp 317 89
all 318
imp 319 89
imp 294 320
imp 321 89
imp 312 322
imp 323 89
imp 324 104
imp 311 325
all 326
all 327
all 328
all 329
= 7 112
imp 331 89
all 332
imp 333 89
+ 69 1
= 335 112
imp 336 89
imp 334 337
imp 338 89
imp 339 311
all 340
all 341
all 342
all 343
= 169 253
imp 345 89
all 346
imp 347 89
* 253 1
+ 349 17
= 350 127
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 7 253
imp 358 89
all 359
imp 360 89
+ 349 5
= 362 127
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 369 104
imp 357 370
all 371
all 372
all 373
all 374
* 168 112
s 376
= 7 377
imp 378 89
all 379
imp 380 89
* 1 377
+ 382 5
= 127 383
imp 384 89
all 385
imp 386 89
imp 387 89
imp 381 388
imp 389 89
* 377 1
+ 391 5
= 392 127
imp 393 89
all 394
imp 395 89
imp 396 89
imp 381 397
imp 398 89
imp 390 399
all 400
all 401
all 402
all 403
* 253 127
s 405
= 169 406
imp 407 89
all 408
imp 409 89
* 1 406
+ 411 17
= 232 412
imp 413 89
all 414
imp 415 89
imp 416 89
imp 410 417
imp 418 89
= 7 406
imp 420 89
all 421
imp 422 89
+ 411 5
= 232 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 104
imp 419 432
all 433
all 434
all 435
all 436
all 437
s 51
+ 439 1
* 51 5
s 441
= 440 442
imp 443 89
all 444
imp 445 89
* 1 442
+ 447 51
= 17 448
imp 449 89
all 450
imp 451 89
imp 452 89
imp 446 453
imp 454 89
= 169 0
imp 456 89
all 457
imp 458 89
v n6
* 5 460
s 461
+ 462 1
s 168
* 464 112
s 465
= 463 466
imp 467 89
all 468
imp 469 89
* 1 466
+ 471 461
= 127 472
imp 473 89
all 474
imp 475 89
imp 476 89
imp 470 477
imp 478 89
imp 390 479
imp 459 480
all 481
all 482
= 254 442
imp 484 89
all 485
imp 486 89
+ 447 112
= 17 488
imp 489 89
all 490
imp 491 89
imp 492 89
imp 487 493
imp 494 89
imp 495 89
imp 483 496
imp 497 89
imp 498 89
imp 455 499
imp 500 89
imp 501 89
all 502
imp 503 89
imp 504 89
all 505
imp 506 89
= 1 51
imp 507 508
all 509
all 510
= 216 6
imp 512 89
all 513
imp 514 89
all 515
= 362 17
imp 517 89
all 518
imp 519 89
imp 520 89
imp 361 521
imp 522 89
imp 523 89
all 524
imp 525 89
all 526
all 527
imp 399 390
all 529
all 530
all 531
all 532
imp 390 89
all 534
imp 535 89
all 536
all 537
all 538
s 460
= 169 540
imp 541 89
all 542
imp 543 89
v n7
* 5 545
s 546
+ 547 1
= 548 466
imp 549 89
all 550
imp 551 89
+ 471 546
= 127 553
imp 554 89
all 555
imp 556 89
imp 557 89
imp 552 558
imp 559 89
imp 390 560
imp 544 561
all 562
all 563
s 230
* 565 5
s 566
= 254 567
imp 568 89
all 569
imp 570 89
* 1 567
+ 572 112
= 17 573
imp 574 89
all 575
imp 576 89
imp 577 89
imp 571 578
imp 579 89
imp 580 89
imp 564 581
imp 582 89
imp 583 89
imp 455 584
imp 585 89
imp 586 89
all 587
imp 588 89
imp 589 89
all 590
imp 591 89
= 169 545
imp 593 89
all 594
imp 595 89
v n8
* 5 597
s 598
+ 599 1
= 600 466
imp 601 89
all 602
imp 603 89
+ 471 598
= 127 605
imp 606 89
all 607
imp 608 89
imp 609 89
imp 604 610
imp 611 89
imp 390 612
imp 596 613
all 614
all 615
* 233 5
s 617
= 254 618
imp 619 89
all 620
imp 621 89
* 1 618
+ 623 112
= 17 624
imp 625 89
all 626
imp 627 89
imp 628 89
imp 622 629
imp 630 89
imp 631 89
imp 616 632
imp 633 89
imp 634 89
imp 455 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 640 89
all 641
imp 642 89
* 1 112
= 5 644
imp 645 89
imp 643 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 592 651
all 652
all 653
all 654
= 216 17
imp 656 89
all 657
imp 658 89
= 216 69
imp 660 89
all 661
imp 662 89
imp 220 663
imp 659 664
all 665
all 666
= 169 460
imp 668 89
all 669
imp 670 89
imp 671 561
all 672
all 673
s 238
= 254 675
imp 676 89
all 677
imp 678 89
* 1 675
+ 680 112
= 17 681
imp 682 89
all 683
imp 684 89
imp 685 89
imp 679 686
imp 687 89
imp 688 89
imp 674 689
imp 690 89
imp 691 89
imp 455 692
imp 693 89
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 220
all 701
all 702
imp 220 703
all 704
= 231 618
imp 706 89
all 707
imp 708 89
+ 623 127
= 17 710
imp 711 89
all 712
imp 713 89
imp 714 89
imp 709 715
imp 716 89
imp 717 89
imp 616 718
imp 719 89
imp 720 89
imp 455 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 643 104
imp 729 730
all 731
all 732
all 733
all 734
= 25 112
imp 736 89
all 737
imp 738 89
imp 739 201
imp 117 191
imp 741 89
imp 740 742
imp 743 89
imp 744 740
all 745
all 746
all 747
* 112 1
= 749 17
imp 750 89
all 751
imp 752 89
= 749 69
imp 754 89
all 755
imp 756 89
imp 753 757
all 758
all 759
all 760
imp 173 108
all 762
all 763
= 25 69
imp 765 89
all 766
imp 767 89
imp 220 768
all 769
all 770
= 8 112
imp 772 89
all 773
imp 774 89
= 59 17
imp 776 89
all 777
imp 778 89
imp 775 779
imp 220 780
all 781
imp 121 89
imp 782 783
imp 784 89
imp 785 89
imp 220 786
imp 787 89
imp 788 89
all 789
imp 790 89
all 791
all 792
* 5 5
* 5 794
s 795
= 58 796
imp 797 89
all 798
imp 799 89
imp 220 800
all 801
* 299 59
* 148 70
= 803 804
all 805
all 806
all 807
all 808
= 216 127
imp 810 89
all 811
imp 812 89
= 8 127
imp 814 89
all 815
imp 816 89
= 59 232
imp 818 89
all 819
imp 820 89
imp 817 821
imp 220 822
all 823
* 168 232
s 825
* 826 5
* 253 232
s 828
* 829 1
s 830
= 827 831
imp 832 89
all 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 226 838
imp 739 839
imp 824 840
imp 813 841
all 842
all 843
all 844
all 845
s 70
* 5 847
+ 848 1
* 17 849
s 850
s 69
* 852 847
= 851 853
all 854
all 855
all 856
= 59 112
imp 858 89
all 859
imp 860 89
imp 204 861
imp 220 862
all 863
* 6 127
s 865
* 866 1
* 406 17
s 868
= 867 869
imp 870 89
all 871
imp 872 89
imp 334 873
all 874
imp 875 89
all 876
imp 877 89
imp 864 878
imp 659 879
all 880
all 881
s 349
+ 299 5
* 883 884
+ 17 885
* 1 884
+ 887 17
* 888 253
+ 889 5
= 886 890
all 891
all 892
all 893
all 894
* 406 1
= 896 5
imp 897 89
all 898
imp 899 89
+ 232 5
= 901 412
imp 902 89
all 903
imp 904 89
imp 905 89
imp 410 906
imp 907 89
imp 900 908
imp 419 909
all 910
all 911
all 912
all 913
all 914
= 59 127
imp 916 89
all 917
imp 918 89
imp 775 919
imp 220 920
all 921
= 5 412
imp 923 89
all 924
imp 925 89
imp 926 89
imp 410 927
imp 928 89
= 169 232
imp 930 89
all 931
imp 932 89
* 168 460
s 934
= 7 935
imp 936 89
all 937
imp 938 89
* 1 935
+ 940 5
= 545 941
imp 942 89
all 943
imp 944 89
imp 945 89
imp 939 946
imp 947 89
= 112 941
imp 949 89
all 950
imp 951 89
imp 952 89
imp 939 953
imp 954 89
imp 948 955
imp 933 956
all 957
all 958
imp 959 89
imp 929 960
imp 961 89
imp 962 89
all 963
imp 964 89
imp 775 965
imp 922 966
imp 294 967
all 968
all 969
all 970
all 971
imp 390 817
all 973
all 974
all 975
all 976
= 128 5
imp 978 89
all 979
imp 980 89
* 168 127
s 982
= 7 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 5
= 112 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
imp 948 996
imp 933 997
all 998
all 999
imp 1000 89
all 1001
imp 1002 89
imp 981 1003
imp 782 1004
imp 220 1005
all 1006
all 1007
all 1008
all 1009
* 168 545
s 1011
= 7 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 5
= 597 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
imp 1025 390
imp 671 1026
all 1027
all 1028
imp 1029 89
imp 688 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
all 1038
all 1039
all 1040
all 1041
* 168 597
s 1043
= 7 1044
imp 1045 89
all 1046
imp 1047 89
v n9
* 1 1044
+ 1050 5
= 1049 1051
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
imp 1048 1056
imp 1057 89
imp 1058 948
imp 933 1059
all 1060
all 1061
= 169 112
imp 1063 89
all 1064
imp 1065 89
= 232 989
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 987 1071
imp 1072 89
imp 1073 948
imp 1066 1074
imp 1062 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
all 1082
* 112 232
s 1084
+ 1085 1
= 1086 567
imp 1087 89
all 1088
imp 1089 89
+ 572 1084
= 17 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1090 1096
imp 1097 89
imp 1098 89
imp 564 1099
imp 1100 89
imp 1101 89
imp 455 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 700 1110
all 1111
all 1112
all 1113
* 5 1049
s 1115
+ 1116 1
= 1117 466
imp 1118 89
all 1119
imp 1120 89
+ 471 1115
= 127 1122
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
imp 1121 1127
imp 1128 89
imp 390 1129
imp 671 1130
all 1131
all 1132
imp 1133 689
imp 1134 89
imp 1135 89
imp 455 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
+ 597 460
= 169 1145
imp 1146 89
all 1147
imp 1148 89
imp 1149 1130
all 1150
all 1151
* 232 112
s 1153
+ 1154 1
+ 460 127
s 1156
* 1157 5
s 1158
= 1155 1159
imp 1160 89
all 1161
imp 1162 89
* 1 1159
+ 1164 1153
= 17 1165
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
imp 1163 1170
imp 1171 89
imp 1172 89
imp 1152 1173
imp 1174 89
imp 1175 89
imp 455 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1144 1184
all 1185
all 1186
imp 700 1187
all 1188
all 1189
all 1190
imp 289 191
* 597 112
= 335 1193
imp 1194 89
imp 334 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 659 1200
imp 1201 89
imp 1192 1202
imp 1203 89
* 545 112
= 1205 0
imp 289 1206
* 597 127
* 17 1208
+ 1209 1
= 1210 1193
imp 1211 89
imp 334 1212
imp 1213 89
imp 1214 89
all 1215
imp 1216 89
imp 659 1217
imp 1218 89
imp 1207 1219
imp 1220 89
= 1208 0
imp 288 1222
* 1049 232
* 112 1224
+ 1225 1
* 1049 127
= 1226 1227
imp 1228 89
imp 298 1229
imp 1230 89
imp 1231 89
all 1232
imp 1233 89
imp 294 1234
imp 1235 89
imp 1223 1236
imp 1237 89
= 313 1227
imp 1239 89
imp 298 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 294 1245
imp 1246 89
imp 312 1247
imp 1248 89
= 1208 1
imp 1249 1250
imp 1238 1251
= 112 0
imp 1253 289
v n10
* 1255 232
= 147 1256
imp 1257 89
imp 268 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
imp 813 1263
imp 1264 89
imp 1254 1265
imp 1266 89
imp 1253 191
= 270 1256
imp 1269 89
imp 268 1270
imp 1271 89
imp 1272 89
all 1273
imp 1274 89
imp 813 1275
imp 1276 89
imp 1268 1277
imp 1278 89
imp 1279 104
imp 1267 1280
all 1281
v n11
* 1283 460
= 300 1284
imp 1285 89
imp 298 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 294 1291
imp 1292 89
imp 290 1293
imp 1294 89
= 313 1284
imp 1296 89
imp 298 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 294 1302
imp 1303 89
imp 312 1304
imp 1305 89
imp 1306 104
imp 1295 1307
all 1308
all 1309
* 545 17
hyp
spec 329 1311 1312
spec 1310 5 1313
spec 1282 1205 1314
spec 1252 1 1315
* 5 1205
+ 1317 0
= 1318 1311
imp 1319 89
imp 659 1320
imp 1321 89
imp 1214 1238
imp 1242 1267
all 1324
= 335 1256
imp 1326 89
imp 334 1327
imp 1328 89
imp 1329 1295
all 1330
all 1331
spec 343 1311 1312
spec 1332 5 1333
spec 1325 1205 1334
spec 1323 0 1335
= 169 1255
imp 1337 89
all 1338
imp 1339 89
* 5 439
s 1341
+ 1342 1
= 1343 466
imp 1344 89
all 1345
imp 1346 89
+ 471 1341
= 127 1348
imp 1349 89
all 1350
imp 1351 89
imp 1352 89
imp 1347 1353
imp 1354 89
imp 390 1355
imp 1340 1356
all 1357
all 1358
s 597
* 1360 5
s 1361
= 231 1362
imp 1363 89
all 1364
imp 1365 89
* 1 1362
+ 1367 127
= 17 1368
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
imp 1366 1373
imp 1374 89
imp 1375 89
imp 1359 1376
imp 1377 89
imp 1378 89
imp 455 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
= 169 1283
imp 1388 89
all 1389
imp 1390 89
imp 1391 1356
all 1392
all 1393
s 1049
* 1395 5
s 1396
= 254 1397
imp 1398 89
all 1399
imp 1400 89
* 1 1397
+ 1402 112
= 17 1403
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
imp 1401 1408
imp 1409 89
imp 1410 89
imp 1394 1411
imp 1412 89
imp 1413 89
imp 455 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 220
imp 671 1356
all 1424
all 1425
imp 1426 689
imp 1427 89
imp 1428 89
imp 455 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 220
all 1438
= 216 439
imp 1440 89
all 1441
imp 1442 89
spec 704 439 1312
spec 515 51 1312
mp 1443 1444 1445
spec 1439 232 1446
spec 1423 5 1447
mp 1387 1448 1312
mp 659 1312 1449
+ 1209 0
= 1451 1
* 545 148
* 597 146
* 597 1
= 1454 1455
= 1 112
+ 1049 1255
= 169 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 1356
all 1463
all 1464
* 460 127
s 1466
+ 1467 1
+ 545 597
s 1469
* 1470 5
s 1471
= 1468 1472
imp 1473 89
all 1474
imp 1475 89
* 1 1472
+ 1477 1466
= 17 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
imp 1476 1483
imp 1484 89
imp 1485 89
imp 1465 1486
imp 1487 89
imp 1488 89
imp 455 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
+ 233 1
= 1498 1472
imp 1499 89
all 1500
imp 1501 89
+ 1477 232
= 17 1503
imp 1504 89
all 1505
imp 1506 89
imp 1507 89
imp 1502 1508
imp 1509 89
imp 1510 89
imp 1465 1511
imp 1512 89
imp 1513 89
imp 455 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
+ 1255 1283
= 169 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 1356
all 1528
all 1529
+ 540 1
+ 597 1049
s 1532
* 1533 5
s 1534
= 1531 1535
imp 1536 89
all 1537
imp 1538 89
* 1 1535
+ 1540 460
= 17 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1539 1546
imp 1547 89
imp 1548 89
imp 1530 1549
imp 1550 89
imp 1551 89
imp 455 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
= 254 1535
imp 1561 89
all 1562
imp 1563 89
+ 1540 112
= 17 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1564 1570
imp 1571 89
imp 1572 89
imp 1530 1573
imp 1574 89
imp 1575 89
imp 455 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
= 112 1
imp 1584 1585
imp 1560 1586
v n12
+ 1283 1588
= 169 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 1356
all 1594
all 1595
s 1458
* 1597 5
s 1598
= 231 1599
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
imp 1596 1613
imp 1614 89
imp 1615 89
imp 455 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
= 254 1599
imp 1625 89
all 1626
imp 1627 89
+ 1604 112
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1628 1634
imp 1635 89
imp 1636 89
imp 1596 1637
imp 1638 89
imp 1639 89
imp 455 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 104
imp 1624 1649
all 1650
imp 596 1356
all 1652
all 1653
imp 1654 718
imp 1655 89
imp 1656 89
imp 455 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 1654 632
imp 1666 89
imp 1667 89
imp 455 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 104
imp 1665 1677
all 1678
all 1679
+ 127 232
spec 734 439 1312
spec 1680 1681 1682
spec 1651 17 1683
spec 1587 148 1684
imp 933 1356
all 1686
all 1687
* 253 5
s 1689
= 1531 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 460
= 17 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
imp 1703 89
imp 1688 1704
imp 1705 89
imp 1706 89
imp 455 1707
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
= 545 1
+ 232 127
+ 460 1
+ 1 460
= 1718 1719
spec 15 232 1312
spec 1720 127 1721
+ 460 232
= 1 1723
= 1718 545
imp 1725 89
all 1726
imp 1727 89
= 1717 460
imp 1728 1729
+ 545 1
= 1731 460
imp 1732 89
all 1733
imp 1734 89
= 127 0
imp 1735 1736
imp 1737 89
imp 1730 1738
imp 1739 89
= 1731 597
imp 1741 89
all 1742
imp 1743 89
imp 1744 1725
+ 597 1
= 1746 545
imp 1747 89
all 1748
imp 1749 89
imp 1750 191
imp 1751 89
imp 1745 1752
imp 1753 89
imp 1754 1745
= 25 1049
imp 1756 89
all 1757
imp 1758 89
= 8 597
imp 1759 1760
+ 1049 1
= 1762 17
imp 1763 89
all 1764
imp 1765 89
imp 1766 191
imp 1767 89
imp 1761 1768
imp 1769 89
imp 1770 1761
all 1771
spec 747 460 1312
spec 1772 232 1773
spec 1755 127 1774
mp 1740 1775 1312
mp 1728 1776 1312
refl 1717
law 1778
subst 1724 1717 460 1777 1779
subst 1716 1717 1681 1722 1780
subst 1715 460 1681 1781 1312
mp 1522 1685 1782
s 1205
+ 1784 1
= 1785 1535
imp 1786 89
all 1787
imp 1788 89
+ 1540 1205
= 17 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
imp 1789 1795
imp 1796 89
imp 1797 89
imp 1530 1798
imp 1799 89
imp 1800 89
imp 455 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1422 1809
+ 1283 460
= 169 1811
imp 1812 89
all 1813
imp 1814 89
imp 1815 1356
all 1816
all 1817
s 1193
+ 1819 1
+ 1049 127
s 1821
* 1822 5
s 1823
= 1820 1824
imp 1825 89
all 1826
imp 1827 89
* 1 1824
+ 1829 1193
= 17 1830
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1828 1835
imp 1836 89
imp 1837 89
imp 1818 1838
imp 1839 89
imp 1840 89
imp 455 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1437 1849
all 1850
= 169 1049
imp 1852 89
all 1853
imp 1854 89
imp 1855 1356
all 1856
all 1857
s 545
* 1859 5
s 1860
= 1531 1861
imp 1862 89
all 1863
imp 1864 89
* 1 1861
+ 1866 460
= 17 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1865 1872
imp 1873 89
imp 1874 89
imp 1858 1875
imp 1876 89
imp 1877 89
imp 455 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
= 254 1362
imp 1887 89
all 1888
imp 1889 89
+ 1367 112
= 17 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1890 1896
imp 1897 89
imp 1898 89
imp 1359 1899
imp 1900 89
imp 1901 89
imp 455 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
+ 1588 460
= 169 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 1356
all 1916
all 1917
+ 1255 127
s 1919
* 1920 5
s 1921
= 1155 1922
imp 1923 89
all 1924
imp 1925 89
* 1 1922
+ 1927 1153
= 17 1928
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
imp 1926 1933
imp 1934 89
imp 1935 89
imp 1918 1936
imp 1937 89
imp 1938 89
imp 455 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1437 1947
all 1948
all 1949
imp 1910 1950
imp 1149 1356
all 1952
all 1953
imp 1954 1173
imp 1955 89
imp 1956 89
imp 455 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1437 1965
all 1966
all 1967
imp 1437 1968
all 1969
spec 1190 439 1312
spec 1970 127 1971
spec 1951 112 1972
mp 1886 1973 1312
spec 1851 232 1974
spec 1810 5 1975
mp 1387 1976 1312
mp 1497 1783 1977
refl 17
law 1979
subst 1457 17 148 1978 1980
refl 1453
law 1982
subst 1456 148 17 1981 1983
* 112 545
* 5 1985
= 1 1454
= 1454 1
* 5 112
* 545 1989
* 17 127
* 597 1991
= 1992 1
= 1209 70
* 1 597
= 1455 1995
spec 66 545 1312
spec 1996 112 1997
refl 1317
law 1999
subst 1994 1205 1985 1998 2000
* 546 112
* 17 597
* 2003 1
* 17 1455
= 2004 2005
* 148 1
* 112 59
= 2007 2008
all 2009
spec 86 5 1312
spec 2010 545 2011
spec 2006 112 2012
* 545 5
* 2014 112
* 597 17
* 2016 127
* 1 127
= 2017 2018
spec 1996 5 1997
refl 2015
law 2021
subst 2019 2014 546 2020 2022
= 1 2017
* 2016 1
* 597 70
= 2025 2026
* 1049 5
* 2028 1
* 1049 59
= 2029 2030
all 2031
spec 86 545 1312
spec 2032 5 2033
spec 2027 112 2034
subst 2024 2015 1990 2035 2022
subst 1993 2015 2002 2023 2036
subst 1993 2002 1317 2013 2037
subst 1993 1317 1986 2001 2038
* 127 1
= 2040 2018
spec 66 112 1312
spec 2041 5 2042
subst 1456 148 1989 2043 1983
subst 1988 1990 1986 2039 2044
subst 1987 1453 1986 2045 1983
+ 1986 0
add0 1986
law 2048
+ 1 0
= 1451 2050
refl 1318
law 2052
subst 2051 1317 1986 2001 2053
subst 1452 2047 1986 2049 2054
subst 1452 1986 1453 2046 2055
subst 1452 1453 1311 1984 2056
mp 1319 1450 2057
intro 2058
mp 1322 1336 2059
mp 1221 1316 2060
mp 1204 2061 1312
intro 2062
intro 2063
intro 2064
intro 2065
intro 2066
gen 2067
gen 2068
gen 2069
gen 2070
gen 2071
intro 2072
gen 2073
gen 2074
gen 2075
intro 2076
imp 544 1130
all 2078
all 2079
imp 2080 581
imp 2081 89
imp 2082 89
imp 455 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
+ 597 540
= 169 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 1130
all 2097
all 2098
+ 460 230
s 2100
* 2101 5
s 2102
= 1155 2103
imp 2104 89
all 2105
imp 2106 89
* 1 2103
+ 2108 1153
= 17 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2107 2114
imp 2115 89
imp 2116 89
imp 2099 2117
imp 2118 89
imp 2119 89
imp 455 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2091 2128
all 2129
imp 1186 2130
all 2131
imp 459 613
all 2133
all 2134
imp 2135 496
imp 2136 89
imp 2137 89
imp 455 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
+ 545 0
= 169 2147
imp 2148 89
all 2149
imp 2150 89
imp 2151 613
all 2152
all 2153
s 259
+ 2155 1
+ 232 0
s 2157
* 2158 5
s 2159
= 2156 2160
imp 2161 89
all 2162
imp 2163 89
* 1 2160
+ 2165 259
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2164 2171
imp 2172 89
imp 2173 89
imp 2154 2174
imp 2175 89
imp 2176 89
imp 455 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2146 2185
all 2186
ind 1186
+ 597 0
= 169 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 1130
all 2194
all 2195
+ 460 0
s 2197
* 2198 5
s 2199
= 254 2200
imp 2201 89
all 2202
imp 2203 89
* 1 2200
+ 2205 112
= 17 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2204 2211
imp 2212 89
imp 2213 89
imp 2196 2214
imp 2215 89
imp 2216 89
imp 455 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
= 1 69
= 70 17
= 1 5
imp 459 1130
all 2229
all 2230
imp 2231 496
imp 2232 89
imp 2233 89
imp 455 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2242 508
spec 510 112 1312
spec 2243 1 2244
mp 2146 2245 1312
refl 1
law 2247
subst 2228 1 51 2246 2248
spec 53 5 1312
subst 2227 51 1 2249 2250
refl 59
law 2252
subst 2226 59 5 2251 2253
imp 933 1130
all 2255
all 2256
= 1498 1690
imp 2258 89
all 2259
imp 2260 89
+ 1695 232
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 2269 89
imp 2257 2270
imp 2271 89
imp 2272 89
imp 455 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
+ 17 0
+ 112 0
= 1 2283
add0 17
law 2285
refl 2282
law 2287
subst 2284 2282 17 2286 2288
subst 2281 17 2282 2289 1312
subst 2225 5 59 2254 2290
intro 2291
gen 2292
mp 2187 2188 2293
* 5 1255
s 2295
+ 2296 1
= 2297 466
imp 2298 89
all 2299
imp 2300 89
+ 471 2295
= 127 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2301 2307
imp 2308 89
imp 390 2309
imp 596 2310
all 2311
all 2312
imp 2313 632
imp 2314 89
imp 2315 89
imp 455 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
* 1 232
= 5 2325
imp 2326 89
imp 2324 2327
imp 2328 89
imp 2329 89
all 2330
= 169 1859
imp 2332 89
all 2333
imp 2334 89
imp 2335 2310
all 2336
all 2337
s 233
* 2339 5
s 2340
= 254 2341
imp 2342 89
all 2343
imp 2344 89
* 1 2341
+ 2346 112
= 17 2347
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
imp 2345 2352
imp 2353 89
imp 2354 89
imp 2338 2355
imp 2356 89
imp 2357 89
imp 455 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
= 169 597
imp 2367 89
all 2368
imp 2369 89
* 5 1283
s 2371
+ 2372 1
= 2373 466
imp 2374 89
all 2375
imp 2376 89
+ 471 2371
= 127 2378
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
imp 2377 2383
imp 2384 89
imp 390 2385
imp 2370 2386
all 2387
all 2388
* 540 5
s 2390
= 254 2391
imp 2392 89
all 2393
imp 2394 89
* 1 2391
+ 2396 112
= 17 2397
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 2395 2402
imp 2403 89
imp 2404 89
imp 2389 2405
imp 2406 89
imp 2407 89
imp 455 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
* 1 460
= 5 2417
imp 2418 89
imp 2416 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2366 2424
imp 544 2386
all 2426
all 2427
imp 2428 581
imp 2429 89
imp 2430 89
imp 455 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
* 5 1588
s 2440
+ 2441 1
= 2442 466
imp 2443 89
all 2444
imp 2445 89
+ 471 2440
= 127 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 390 2454
imp 596 2455
all 2456
all 2457
imp 2458 632
imp 2459 89
imp 2460 89
imp 455 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
* 1 545
= 5 2470
imp 2471 89
imp 2469 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2439 2477
all 2478
spec 654 127 1312
spec 2479 5 2480
spec 2425 1 2481
mp 2091 2482 1312
+ 1049 1859
= 169 2484
imp 2485 89
all 2486
imp 2487 89
imp 2488 2310
all 2489
all 2490
+ 545 233
s 2492
* 2493 5
s 2494
= 1468 2495
imp 2496 89
all 2497
imp 2498 89
* 1 2495
+ 2500 1466
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2499 2506
imp 2507 89
imp 2508 89
imp 2491 2509
imp 2510 89
imp 2511 89
imp 455 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
+ 1255 1360
= 169 2521
imp 2522 89
all 2523
imp 2524 89
imp 2525 2386
all 2526
all 2527
s 2092
* 2529 5
s 2530
= 254 2531
imp 2532 89
all 2533
imp 2534 89
* 1 2531
+ 2536 112
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2535 2542
imp 2543 89
imp 2544 89
imp 2528 2545
imp 2546 89
imp 2547 89
imp 455 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
* 749 232
* 269 460
= 2558 1
* 112 2325
* 127 461
= 2561 2040
= 1 17
refl 5
law 2564
subst 2563 5 2325 1312 2565
refl 2560
law 2567
subst 2562 2325 5 2566 2568
* 1 1084
= 1 2561
= 2561 1
* 644 232
* 5 127
* 2574 1
* 5 2040
= 2575 2576
spec 86 1 1312
spec 85 112 2578
spec 2577 232 2579
= 2558 2417
spec 2041 1 2042
refl 2557
law 2583
subst 2581 749 644 2582 2584
= 1 2558
* 269 1
* 127 59
= 2587 2588
* 232 5
* 2590 1
* 232 59
= 2591 2592
all 2593
spec 86 112 1312
spec 2594 1 2595
spec 2589 232 2596
subst 2586 2557 2560 2597 2584
subst 2572 2557 2573 2585 2598
subst 2572 2573 2570 2580 2599
subst 2571 2560 2570 2600 2568
subst 2559 2573 2570 2580 2585
subst 2559 2570 2560 2601 2602
subst 2559 2560 148 2569 2603
imp 933 2386
all 2605
all 2606
* 545 127
* 2608 1049
s 2609
+ 2610 1
= 2611 1690
imp 2612 89
all 2613
imp 2614 89
+ 1695 2609
= 17 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2615 2621
imp 2622 89
imp 2623 89
imp 2607 2624
imp 2625 89
imp 2626 89
imp 455 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
s 133
+ 127 168
+ 232 112
s 2638
= 2639 1
+ 17 127
+ 51 2641
+ 232 253
= 1 2643
= 2643 1
+ 51 17
+ 127 2646
+ 51 112
+ 232 2648
= 2649 1
+ 51 133
+ 51 2638
= 2652 216
+ 232 1
+ 1 232
= 2654 2655
spec 15 127 1312
spec 2656 17 2657
refl 2651
law 2659
subst 2653 133 2641 2658 2660
+ 232 216
+ 51 2654
= 2662 2663
+ 460 8
+ 5 1718
= 2665 2666
all 2667
spec 34 127 1312
spec 2668 51 2669
spec 2664 17 2670
subst 2650 2651 2642 2661 2671
= 2643 2654
= 253 1
+ 17 51
+ 1 112
= 113 2676
spec 15 17 1312
spec 2677 51 2678
+ 112 51
= 1 2680
= 2680 1
s 2282
s 2283
= 2684 193
refl 2683
law 2686
subst 2685 2282 17 2286 2687
addS 17 0
law 2689
subst 2682 2683 168 2688 2690
refl 2675
law 2692
subst 2681 2675 168 2691 2693
subst 2674 2675 2646 2679 2694
refl 2637
law 2696
subst 2673 168 2646 2695 2697
subst 2645 2647 2642 2672 2698
subst 2644 2637 2642 2699 2697
+ 2641 51
+ 112 232
+ 2702 51
= 2703 1
+ 51 127
+ 17 2705
+ 112 216
+ 51 113
= 2707 2708
+ 127 8
+ 5 128
= 2710 2711
all 2712
spec 34 17 1312
spec 2713 51 2714
spec 2709 127 2715
+ 127 51
+ 17 2717
+ 232 51
+ 112 2719
= 2720 113
spec 2656 51 2657
refl 2718
law 2723
subst 2721 2717 2705 2722 2724
+ 2702 1
+ 112 2654
= 2726 2727
+ 127 5
+ 2729 1
= 2730 2710
all 2731
spec 23 17 1312
spec 2732 127 2733
spec 2728 51 2734
subst 2704 2718 2706 2725 2735
subst 2704 2706 2642 2716 2736
s 2641
= 1 2703
+ 2641 0
s 2740
+ 2702 0
s 2742
= 2743 193
add0 2641
law 2745
refl 2741
law 2747
subst 2744 2740 2641 2746 2748
addS 2641 0
law 2750
subst 2704 2741 2738 2749 2751
refl 2701
law 2753
subst 2739 2701 2738 2752 2754
= 2639 193
refl 2636
law 2757
subst 2756 133 2641 2658 2758
subst 2640 2738 2701 2755 2759
subst 2640 2701 2642 2737 2760
subst 2640 2642 2637 2700 2761
+ 1049 545
= 169 2763
imp 2764 89
all 2765
imp 2766 89
imp 2767 2310
all 2768
all 2769
* 460 112
s 2771
+ 2772 1
+ 545 232
s 2774
* 2775 5
s 2776
= 2773 2777
imp 2778 89
all 2779
imp 2780 89
* 1 2777
+ 2782 2771
= 17 2783
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
imp 2781 2788
imp 2789 89
imp 2790 89
imp 2770 2791
imp 2792 89
imp 2793 89
imp 455 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
+ 1255 597
= 169 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 2386
all 2808
all 2809
s 1145
* 2811 5
s 2812
= 254 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 112
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 89
imp 2810 2827
imp 2828 89
imp 2829 89
imp 455 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
s 2803
= 169 2839
imp 2840 89
all 2841
imp 2842 89
imp 2843 2386
all 2844
all 2845
* 112 1049
s 2847
+ 2848 1
s 2811
* 2850 5
s 2851
= 2849 2852
imp 2853 89
all 2854
imp 2855 89
* 1 2852
+ 2857 2847
= 17 2858
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
imp 2856 2863
imp 2864 89
imp 2865 89
imp 2846 2866
imp 2867 89
imp 2868 89
imp 455 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
all 2875
imp 2876 89
imp 2838 2877
imp 671 2455
all 2879
all 2880
imp 2881 689
imp 2882 89
imp 2883 89
imp 455 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
all 2890
imp 2891 89
imp 544 2455
all 2893
all 2894
* 112 1255
s 2896
+ 2897 1
= 2898 567
imp 2899 89
all 2900
imp 2901 89
+ 572 2896
= 17 2903
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
imp 2902 2908
imp 2909 89
imp 2910 89
imp 2895 2911
imp 2912 89
imp 2913 89
imp 455 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2892 2922
all 2923
spec 1113 232 1312
spec 2924 133 2925
spec 2878 749 2926
= 1785 2813
imp 2928 89
all 2929
imp 2930 89
+ 2818 1205
= 17 2932
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
imp 2931 2937
imp 2938 89
imp 2939 89
imp 2810 2940
imp 2941 89
imp 2942 89
imp 455 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2416 2951
spec 2952 1 1312
mp 2324 2953 1312
mp 2802 2927 2954
subst 2635 2636 2637 2762 2955
subst 2556 2557 148 2604 2956
intro 2957
mp 2326 1312 1312
intro 2959
intro 2960
mp 2328 1312 2961
intro 2962
dne 2963
mp 2326 2958 2964
intro 2965
mp 2324 1312 1312
intro 2967
intro 2968
mp 2328 1312 2969
intro 2970
dne 2971
mp 2324 2966 2972
intro 2973
mp 2329 2974 1312
mp 2520 1312 2975
intro 2976
gen 2977
mp 2331 2483 2978
intro 2979
dne 2980
intro 2981
gen 2982
intro 2983
gen 2984
mp 2132 2294 2985
intro 2986
gen 2987
gen 2988
gen 2989
mp 1191 2077 2990
intro 2991
imp 2335 613
all 2993
all 2994
* 127 460
s 2996
+ 2997 1
= 2998 2341
imp 2999 89
all 3000
imp 3001 89
+ 2346 2996
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 2995 3011
imp 3012 89
imp 3013 89
imp 455 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
= 169 1360
imp 3023 89
all 3024
imp 3025 89
imp 3026 1130
all 3027
all 3028
* 232 545
s 3030
+ 3031 1
s 540
* 3033 5
s 3034
= 3032 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 3030
= 17 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
imp 3048 89
imp 3029 3049
imp 3050 89
imp 3051 89
imp 455 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
= 7 826
imp 3061 89
all 3062
imp 3063 89
* 1 826
+ 3065 5
= 460 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3064 3071
imp 3072 89
imp 3073 390
imp 3026 3074
all 3075
all 3076
imp 3077 89
imp 3048 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 3083 89
all 3084
s 1859
* 3086 5
s 3087
= 254 3088
imp 3089 89
all 3090
imp 3091 89
* 1 3088
+ 3093 112
= 17 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
imp 3092 3099
imp 3100 89
= 169 1395
imp 3102 89
all 3103
imp 3104 89
imp 948 390
imp 3105 3106
all 3107
all 3108
imp 3109 89
imp 3101 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
= 1049 1018
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
imp 1016 3123
imp 3124 89
imp 3125 390
imp 671 3126
all 3127
all 3128
imp 3129 89
imp 688 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
all 3138
all 3139
spec 1041 5 1312
spec 3140 1 3141
spec 1039 253 3142
spec 3118 1991 3143
imp 3105 2310
all 3145
all 3146
* 460 597
s 3148
+ 3149 1
= 3150 3088
imp 3151 89
all 3152
imp 3153 89
+ 3093 3148
= 17 3155
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
imp 3154 3160
imp 3161 89
imp 3162 89
imp 3147 3163
imp 3164 89
imp 3165 89
imp 455 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 3171 89
all 3172
imp 3173 89
s 1255
= 169 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 2386
all 3180
all 3181
* 545 1049
s 3183
+ 3184 1
s 1360
* 3186 5
s 3187
= 3185 3188
imp 3189 89
all 3190
imp 3191 89
* 1 3188
+ 3193 3183
= 17 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3192 3199
imp 3200 89
imp 3201 89
imp 3182 3202
imp 3203 89
imp 3204 89
imp 455 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
= 112 448
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 446 3218
imp 3219 89
= 232 383
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 381 3225
imp 3226 89
= 232 2302
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 2301 3232
imp 3233 89
imp 3227 3234
imp 3105 3235
all 3236
all 3237
= 112 3155
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
imp 3154 3243
imp 3244 89
imp 3245 89
imp 3238 3246
imp 3247 89
imp 3248 89
imp 3220 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
spec 3211 5 1312
spec 3252 1 1312
* 51 112
s 3257
= 440 3258
imp 3259 89
all 3260
imp 3261 89
* 1 3258
+ 3263 51
= 127 3264
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
imp 3262 3269
imp 3270 89
= 216 540
imp 3272 89
all 3273
imp 3274 89
= 216 1859
imp 3276 89
all 3277
imp 3278 89
* 51 127
s 3280
= 7 3281
imp 3282 89
all 3283
imp 3284 89
* 1 3281
+ 3286 5
= 232 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
imp 3285 3292
imp 3293 89
* 51 17
s 3295
= 7 3296
imp 3297 89
all 3298
imp 3299 89
* 1 3296
+ 3301 5
= 112 3302
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
imp 3300 3307
imp 3308 89
imp 3294 3309
imp 3279 3310
spec 3076 0 1312
spec 3311 51 3312
spec 515 232 1312
mp 3275 3313 3314
mp 3271 3315 1312
mp 455 1312 3316
= 5 545
imp 3318 89
* 464 232
s 3320
= 1117 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 1115
= 460 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
+ 464 1
= 3335 1360
imp 3336 89
all 3337
imp 3338 89
s 253
+ 3340 1
= 3341 1395
imp 3342 89
all 3343
imp 3344 89
* 3340 460
s 3346
= 7 3347
imp 3348 89
all 3349
imp 3350 89
* 1 3347
+ 3352 5
= 545 3353
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
imp 3351 3358
imp 3359 89
* 3340 127
s 3361
= 7 3362
imp 3363 89
all 3364
imp 3365 89
* 1 3362
+ 3367 5
= 232 3368
imp 3369 89
all 3370
imp 3371 89
imp 3372 89
imp 3366 3373
imp 3374 89
imp 3360 3375
imp 3345 3376
imp 1025 3073
imp 3179 3378
all 3379
spec 3380 6 1312
spec 3377 1995 3381
= 254 5
imp 3383 89
all 3384
imp 3385 89
= 3341 6
imp 3387 89
all 3388
imp 3389 89
imp 3386 3390
spec 175 6 1312
spec 3391 545 3392
mp 2370 3393 1312
mp 3339 3382 3394
= 254 1049
imp 3396 89
all 3397
imp 3398 89
* 253 460
s 3400
= 7 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 5
= 545 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
= 2297 3347
imp 3415 89
all 3416
imp 3417 89
+ 3352 2295
= 545 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 3414 3426
imp 3399 3427
* 464 545
s 3429
= 2373 3430
imp 3431 89
all 3432
imp 3433 89
* 1 3430
+ 3435 2371
= 597 3436
imp 3437 89
all 3438
imp 3439 89
imp 3440 89
imp 3434 3441
imp 3442 89
imp 1025 3443
imp 1340 3444
all 3445
spec 3446 5 1312
spec 3428 1 3447
mp 2370 3448 1312
all 3380
s 1283
= 169 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 1059
all 3456
all 3457
= 254 1395
imp 3459 89
all 3460
imp 3461 89
imp 431 3414
imp 3462 3463
imp 3458 3464
s 1588
= 169 3466
imp 3467 89
all 3468
imp 3469 89
* 168 1049
s 3471
= 7 3472
imp 3473 89
all 3474
imp 3475 89
* 1 3472
+ 3477 5
= 1255 3478
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
imp 3476 3483
imp 3484 89
imp 3485 1025
imp 3470 3486
all 3487
all 3488
imp 3073 1025
imp 3179 3490
imp 3489 3491
all 3492
* 168 1255
s 3494
= 7 3495
imp 3496 89
all 3497
imp 3498 89
* 1 3495
+ 3500 5
= 1283 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3499 3506
imp 3507 89
imp 3508 1058
imp 933 3509
all 3510
all 3511
imp 948 1058
imp 1066 3513
imp 3512 3514
all 3515
all 3516
* 168 1283
s 3518
= 7 3519
imp 3520 89
all 3521
imp 3522 89
* 1 3519
+ 3524 5
= 1588 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3523 3530
imp 3531 89
= 1255 941
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 939 3537
imp 3538 89
imp 3532 3539
imp 933 3540
all 3541
all 3542
= 597 989
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 987 3548
imp 3549 89
imp 3550 3485
imp 1066 3551
imp 3543 3552
all 3553
all 3554
all 3555
* 168 1588
s 3557
= 7 3558
imp 3559 89
all 3560
imp 3561 89
v n13
* 1 3558
+ 3564 5
= 3563 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3562 3570
imp 3571 89
imp 3572 948
imp 933 3573
all 3574
all 3575
imp 1073 3508
imp 1066 3577
imp 3576 3578
all 3579
all 3580
all 3581
all 3582
v n14
= 3584 1051
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 1048 3589
imp 3590 89
imp 3591 948
imp 933 3592
all 3593
all 3594
= 1588 941
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 939 3600
imp 3601 89
imp 1073 3602
imp 1066 3603
imp 3595 3604
all 3605
all 3606
all 3607
all 3608
all 3609
spec 1082 232 1312
spec 3610 127 3611
spec 3583 112 3612
spec 3556 17 3613
spec 3517 1859 3614
spec 3493 5 3615
spec 3465 1 3616
mp 3450 3617 1312
mp 3026 3618 1312
mp 390 3619 1312
mp 3073 3449 3620
mp 3334 3395 3621
intro 3622
= 25 597
imp 3624 89
all 3625
imp 3626 89
imp 277 3386
imp 121 3628
spec 210 5 1312
spec 3629 545 3630
= 254 6
imp 3632 89
all 3633
imp 3634 89
imp 3635 121
spec 763 5 1312
spec 3636 545 3637
mp 3026 3638 1312
mp 3627 3631 3639
mp 3319 3640 1312
mp 2370 3623 3641
mp 1129 1312 3642
intro 3643
* 17 1255
s 3645
+ 3646 1
s 6
* 3648 127
s 3649
= 3647 3650
imp 3651 89
all 3652
imp 3653 89
* 1 3650
+ 3655 3645
= 232 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3654 3661
imp 3662 89
subst 2563 5 545 1312 2565
s 1395
* 3665 127
s 3666
= 2297 3667
imp 3668 89
all 3669
imp 3670 89
* 1 3667
+ 3672 2295
= 232 3673
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
imp 3671 3678
imp 3679 89
* 1360 112
s 3681
= 7 3682
imp 3683 89
all 3684
imp 3685 89
* 1 3682
+ 3687 5
= 127 3688
imp 3689 89
all 3690
imp 3691 89
imp 3692 89
imp 3686 3693
imp 3694 89
+ 1859 1
= 3696 3682
imp 3697 89
all 3698
imp 3699 89
+ 3687 545
= 127 3701
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
+ 1360 1
* 1395 127
s 3710
= 3709 3711
imp 3712 89
all 3713
imp 3714 89
* 1 3711
+ 3716 597
= 232 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3715 3722
imp 3723 89
= 7 3711
imp 3725 89
all 3726
imp 3727 89
+ 3716 5
= 232 3729
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
imp 3728 3734
imp 3735 89
imp 3736 1716
imp 3724 3737
* 3175 232
s 3739
= 169 3740
imp 3741 89
all 3742
imp 3743 89
* 1 3740
+ 3745 17
= 460 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3744 3751
imp 3752 89
= 7 3740
imp 3754 89
all 3755
imp 3756 89
+ 3745 5
= 460 3758
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
imp 3757 3763
imp 3764 89
imp 3765 104
imp 3753 3766
all 3767
= 169 3401
imp 3769 89
all 3770
imp 3771 89
+ 3406 17
= 545 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
imp 3772 3778
imp 3779 89
imp 3414 104
imp 3780 3781
all 3782
all 3783
= 597 412
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 410 3789
imp 3790 89
= 597 424
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 423 3796
imp 3797 89
imp 3798 104
imp 3791 3799
all 3800
all 3801
all 3802
spec 437 112 1312
spec 3803 17 3804
spec 3784 545 3805
spec 3768 460 3806
spec 3738 1 3807
* 1360 232
s 3809
= 3696 3810
imp 3811 89
all 3812
imp 3813 89
* 1 3810
+ 3815 545
= 460 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3814 3821
imp 3822 89
= 3709 1360
imp 3824 89
all 3825
imp 3826 89
+ 1395 1
= 3828 1395
imp 3829 89
all 3830
imp 3831 89
* 1395 460
s 3833
= 7 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 5
= 545 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
imp 3847 3736
imp 3832 3848
spec 3380 545 1312
spec 3849 460 3850
spec 92 1859 1312
mp 3827 3851 3852
mp 3823 3853 1312
mp 3708 3808 3854
= 169 866
imp 3856 89
all 3857
imp 3858 89
* 1 866
+ 3860 17
= 232 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
subst 3868 5 545 1312 1312
mp 3695 3855 3869
subst 3680 460 1 3870 1312
subst 3663 545 5 3664 3871
mp 1129 1312 3872
intro 3873
mp 3319 3644 3874
intro 3875
dne 3876
intro 3877
intro 3878
gen 3879
gen 3880
mp 3029 1312 3881
mp 3048 3882 1312
intro 3883
mp 3051 3317 3884
intro 3885
mp 3054 3256 3886
intro 3887
mp 3254 3255 3888
intro 3889
intro 3890
mp 3077 1312 1312
intro 3892
intro 3893
mp 3079 1312 3894
intro 3895
dne 3896
mp 3077 3891 3897
intro 3898
mp 3048 1312 1312
intro 3900
intro 3901
mp 3079 1312 3902
intro 3903
dne 3904
mp 3048 3899 3905
intro 3906
mp 3080 3907 1312
mp 3213 1312 3908
intro 3909
gen 3910
mp 3082 1312 3911
intro 3912
dne 3913
mp 3174 1312 3914
intro 3915
gen 3916
mp 3085 3144 3917
intro 3918
dne 3919
intro 3920
mp 688 1312 1312
intro 3922
intro 3923
mp 690 1312 3924
intro 3925
dne 3926
mp 688 3921 3927
intro 3928
mp 674 1312 1312
intro 3930
intro 3931
mp 690 1312 3932
intro 3933
dne 3934
mp 674 3929 3935
intro 3936
mp 691 1312 1312
intro 3938
intro 3939
mp 693 1312 3940
intro 3941
dne 3942
mp 691 3937 3943
intro 3944
mp 455 1312 1312
intro 3946
intro 3947
mp 693 1312 3948
intro 3949
dne 3950
mp 455 3945 3951
intro 3952
mp 694 3953 1312
mp 3060 1312 3954
intro 3955
gen 3956
mp 696 1312 3957
intro 3958
dne 3959
mp 3022 1312 3960
intro 3961
gen 3962
mp 699 1312 3963
intro 3964
dne 3965
intro 3966
gen 3967
gen 3968
gen 3969
mp 1114 2992 3970
intro 3971
* 253 545
s 3973
= 7 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 5
= 597 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
imp 3987 89
all 3988
imp 1058 89
all 3990
imp 3991 89
= 1255 383
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 381 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
all 4002
spec 538 460 1312
spec 4003 232 4004
spec 3992 5 4005
= 169 3974
imp 4007 89
all 4008
imp 4009 89
+ 3979 17
= 597 4011
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
* 230 597
s 4019
= 7 4020
imp 4021 89
all 4022
imp 4023 89
* 1 4020
+ 4025 5
= 1049 4026
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
imp 4024 4031
imp 4032 89
= 169 829
imp 4034 89
all 4035
imp 4036 89
* 1 829
+ 4038 17
= 460 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
= 7 829
imp 4047 89
all 4048
imp 4049 89
+ 4038 5
= 460 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4050 4056
imp 4057 89
* 230 460
s 4059
= 169 4060
imp 4061 89
all 4062
imp 4063 89
* 1 4060
+ 4065 17
= 545 4066
imp 4067 89
all 4068
imp 4069 89
imp 4070 89
imp 4064 4071
imp 4072 89
= 7 4060
imp 4074 89
all 4075
imp 4076 89
+ 4065 5
= 545 4078
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
imp 4077 4083
imp 4084 89
imp 4085 104
imp 4073 4086
* 233 545
s 4088
= 169 4089
imp 4090 89
all 4091
imp 4092 89
* 1 4089
+ 4094 17
= 597 4095
imp 4096 89
all 4097
imp 4098 89
imp 4099 89
imp 4093 4100
imp 4101 89
= 7 4089
imp 4103 89
all 4104
imp 4105 89
+ 4094 5
= 597 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 4106 4112
imp 4113 89
imp 4114 104
imp 4102 4115
all 4116
* 253 597
s 4118
= 169 4119
imp 4120 89
all 4121
imp 4122 89
* 1 4119
+ 4124 17
= 1049 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4123 4130
imp 4131 89
= 7 4119
imp 4133 89
all 4134
imp 4135 89
+ 4124 5
= 1049 4137
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
imp 4136 4142
imp 4143 89
imp 4144 104
imp 4132 4145
all 4146
all 4147
= 1255 412
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 410 4153
imp 4154 89
= 1255 424
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 423 4160
imp 4161 89
imp 4162 104
imp 4155 4163
all 4164
all 4165
all 4166
spec 437 232 1312
spec 4167 127 4168
spec 4148 17 4169
spec 4117 1 4170
spec 4087 5 4171
= 254 127
imp 4173 89
all 4174
imp 4175 89
= 231 232
imp 4177 89
all 4178
imp 4179 89
imp 4033 4085
imp 4180 4181
imp 671 3486
all 4183
spec 4184 17 1312
spec 4182 1 4185
mp 4176 4186 1312
mp 3987 4187 1312
mp 4058 4172 4188
mp 4046 4189 1312
subst 4033 1 5 4190 1312
mp 4018 1312 4191
intro 4192
gen 4193
mp 3989 4006 4194
intro 4195
dne 4196
intro 4197
intro 4198
intro 4199
gen 4200
gen 4201
gen 4202
gen 4203
gen 4204
gen 4205
gen 4206
mp 1083 3972 4207
intro 4208
imp 817 779
imp 220 4210
all 4211
+ 232 17
+ 4213 1
= 4214 5
imp 4215 89
all 4216
imp 4217 89
imp 4218 89
imp 4212 4219
imp 4220 89
imp 4221 89
imp 220 4222
imp 4223 89
imp 4224 89
all 4225
+ 460 112
+ 4227 1
= 4228 5
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 782 4233
imp 4234 89
imp 4235 89
imp 220 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
spec 792 113 1312
spec 4241 5 4242
imp 1058 390
imp 596 4244
all 4245
all 4246
imp 4247 89
imp 717 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 1025 996
imp 671 4257
all 4258
all 4259
imp 4260 89
all 4261
= 2654 5
imp 4263 89
all 4264
imp 4265 89
= 8 232
imp 4267 89
all 4268
imp 4269 89
imp 4270 779
imp 220 4271
all 4272
= 1718 5
imp 4274 89
all 4275
imp 4276 89
imp 1058 996
imp 596 4278
all 4279
all 4280
imp 4281 89
all 4282
imp 4283 89
imp 4277 4284
imp 4273 4285
imp 220 4286
= 1731 5
imp 4288 89
all 4289
imp 4290 89
imp 3485 996
imp 933 4292
all 4293
all 4294
imp 4295 89
all 4296
imp 4297 89
imp 4291 4298
imp 782 4299
imp 220 4300
all 4301
= 1746 5
imp 4303 89
all 4304
imp 4305 89
= 1283 941
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 939 4311
imp 4312 89
imp 4313 996
imp 933 4314
all 4315
all 4316
imp 4317 89
all 4318
imp 4319 89
imp 4306 4320
imp 782 4321
imp 220 4322
all 4323
all 4324
spec 1009 127 1312
spec 4325 112 4326
spec 4302 17 4327
spec 4287 1 4328
mp 220 4329 1312
mp 4212 4330 1312
= 2654 4213
imp 4332 89
all 4333
imp 4334 89
= 1718 4227
imp 4336 89
all 4337
imp 4338 89
imp 4232 4277
imp 4339 4340
= 1731 17
imp 4342 89
all 4343
imp 4344 89
imp 108 4291
imp 4345 4346
all 4347
spec 125 127 1312
spec 4348 2729 4349
spec 4341 1 4350
= 2729 2729
spec 4333 5 1312
refl 2729
law 4354
mp 4352 4353 4355
intro 4356
mp 4335 4351 4357
mp 4218 4358 1312
mp 4266 4331 4359
= 1498 2391
imp 4361 89
all 4362
imp 4363 89
+ 2396 232
= 17 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4364 4370
imp 4371 89
imp 3485 390
imp 2370 4373
all 4374
all 4375
imp 4376 89
imp 4372 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
* 233 112
s 4386
= 231 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 127
= 5 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
= 127 3066
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
imp 3064 4405
imp 4406 89
= 112 3066
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 3064 4412
imp 4413 89
imp 4407 4414
imp 596 4415
all 4416
all 4417
imp 4418 89
imp 4400 4419
imp 4420 89
imp 4421 89
all 4422
imp 4270 861
imp 220 4424
all 4425
= 8 460
imp 4427 89
all 4428
imp 4429 89
imp 4430 919
imp 220 4431
all 4432
* 540 127
s 4434
= 169 4435
imp 4436 89
all 4437
imp 4438 89
* 1 4435
+ 4440 17
= 5 4441
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
imp 4439 4446
imp 4447 89
= 232 941
imp 4449 89
all 4450
imp 4451 89
imp 4452 89
imp 939 4453
imp 4454 89
imp 4455 955
imp 2370 4456
all 4457
all 4458
imp 4459 89
imp 4448 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 775 4465
imp 4433 4466
imp 294 4467
imp 775 821
imp 220 4469
all 4470
= 5 4039
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 4037 4476
imp 4477 89
= 460 1018
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 1016 4483
imp 4484 89
= 112 1018
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 1016 4490
imp 4491 89
imp 4485 4492
imp 933 4493
all 4494
all 4495
imp 4496 89
imp 4478 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 817 4502
imp 4471 4503
imp 813 4504
all 4505
spec 971 1 1312
spec 970 5 4507
spec 4506 112 4508
spec 4468 17 4509
mp 659 4510 1312
mp 4426 4511 1312
= 4228 17
imp 4513 89
all 4514
imp 4515 89
= 113 4227
imp 4517 89
all 4518
imp 4519 89
+ 545 127
= 128 4521
imp 4522 89
all 4523
imp 4524 89
+ 4521 1
= 4526 5
imp 4527 89
all 4528
imp 4529 89
imp 4530 981
imp 4525 4531
= 2654 17
imp 4533 89
all 4534
imp 4535 89
imp 108 4266
imp 4536 4537
all 4538
spec 125 17 1312
spec 4539 4213 4540
spec 4532 5 4541
+ 17 232
= 4543 4213
spec 4518 232 1312
spec 2677 232 2678
mp 4544 4545 4546
intro 4547
mp 4520 4542 4548
mp 4516 4549 1312
mp 117 4512 4550
imp 3508 390
imp 1855 4552
all 4553
all 4554
imp 4555 89
imp 1874 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
spec 4562 1 1312
imp 1058 4414
imp 596 4566
all 4567
all 4568
imp 4569 89
imp 4400 4570
imp 4571 89
spec 4380 17 1312
mp 4400 1312 1312
= 254 597
imp 4575 89
all 4576
imp 4577 89
= 232 3407
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 3405 4583
imp 4584 89
= 127 3407
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 3405 4590
imp 4591 89
imp 4585 4592
imp 4578 4593
= 232 1018
imp 4595 89
all 4596
imp 4597 89
imp 4598 89
imp 1016 4599
imp 4600 89
imp 4485 4601
imp 1855 4602
all 4603
spec 4604 5 1312
spec 4594 1 4605
mp 596 4606 1312
* 253 1049
s 4608
= 7 4609
imp 4610 89
all 4611
imp 4612 89
* 1 4609
+ 4614 5
= 1255 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4613 4620
imp 4621 89
imp 4622 4585
imp 4578 4623
imp 3508 4485
imp 1855 4625
all 4626
spec 4627 5 1312
spec 4624 1 4628
mp 596 4629 1312
mp 1058 4630 1312
mp 4407 4607 4631
intro 4632
intro 4633
gen 4634
gen 4635
mp 4569 4574 4636
intro 4637
mp 4572 4573 4638
intro 4639
mp 4382 4565 4640
intro 4641
intro 4642
mp 4418 1312 1312
intro 4644
intro 4645
mp 4420 1312 4646
intro 4647
dne 4648
mp 4418 4643 4649
intro 4650
intro 4574
intro 4652
mp 4420 1312 4653
intro 4654
dne 4655
mp 4400 4651 4656
intro 4657
mp 4421 4658 1312
mp 4564 1312 4659
intro 4660
gen 4661
mp 4423 4551 4662
intro 4663
dne 4664
mp 4385 1312 4665
intro 4666
gen 4667
mp 4262 4360 4668
intro 4669
dne 4670
intro 4671
mp 4218 1312 1312
intro 4673
intro 4674
mp 4220 1312 4675
intro 4676
dne 4677
mp 4218 4672 4678
intro 4679
mp 4212 1312 1312
intro 4681
intro 4682
mp 4220 1312 4683
intro 4684
dne 4685
mp 4212 4680 4686
intro 4687
mp 4221 1312 1312
intro 4689
intro 4690
mp 4223 1312 4691
intro 4692
dne 4693
mp 4221 4688 4694
intro 4695
mp 220 1312 1312
intro 4697
intro 4698
mp 4223 1312 4699
intro 4700
dne 4701
mp 220 4696 4702
intro 4703
mp 4224 4704 1312
mp 4256 1312 4705
intro 4706
gen 4707
mp 4226 4243 4708
intro 4709
dne 4710
gen 4711
gen 4712
gen 4713
gen 4714
mp 1042 4209 4715
intro 4716
= 169 127
imp 4718 89
all 4719
imp 4720 89
imp 1025 4414
imp 4721 4722
all 4723
all 4724
imp 4725 89
all 4726
imp 4727 89
imp 775 4728
all 4729
= 25 17
imp 4731 89
all 4732
imp 4733 89
spec 4729 5 1312
spec 92 5 1312
mp 4734 4735 4736
intro 4737
= 169 230
imp 4739 89
all 4740
imp 4741 89
imp 4742 4722
all 4743
all 4744
imp 4745 89
all 4746
imp 4747 89
imp 334 4748
imp 4729 4749
all 4750
= 2 17
imp 4752 89
all 4753
imp 4754 89
imp 459 997
all 4756
all 4757
imp 4758 89
all 4759
imp 4760 89
imp 4755 4761
ind 4729
= 0 383
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 381 4768
imp 4769 89
imp 3073 4770
imp 459 4771
all 4772
all 4773
spec 4759 0 1312
= 169 17
imp 4776 89
all 4777
imp 4778 89
spec 181 5 1312
= 254 0
imp 4781 89
all 4782
imp 4783 89
imp 97 3386
imp 4784 4785
= 231 17
imp 4787 89
all 4788
imp 4789 89
= 231 5
imp 4791 89
all 4792
imp 4793 89
imp 108 4794
imp 4790 4795
all 4796
spec 125 6 1312
spec 4797 0 4798
spec 4786 5 4799
mp 459 4800 1312
spec 97 5 1312
mp 4755 4801 4802
mp 4779 4780 4803
intro 4804
dne 4805
intro 4806
intro 4807
gen 4808
gen 4809
mp 4774 4775 4810
intro 4811
intro 4812
mp 4762 4763 4813
mp 775 1312 1312
= 169 233
imp 4816 89
all 4817
imp 4818 89
imp 1058 955
imp 4819 4820
all 4821
all 4822
imp 4823 89
all 4824
imp 4825 89
imp 3414 89
all 4827
imp 1025 89
all 4829
imp 4830 89
= 1049 383
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
imp 381 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
all 4841
spec 538 232 1312
spec 4842 127 4843
spec 4831 5 4844
imp 3485 4492
imp 544 4846
all 4847
all 4848
imp 4849 89
all 4850
imp 4851 89
* 230 232
s 4853
= 169 4854
imp 4855 89
all 4856
imp 4857 89
* 1 4854
+ 4859 17
= 5 4860
imp 4861 89
all 4862
imp 4863 89
imp 4864 89
imp 4858 4865
imp 4866 89
imp 4601 4492
imp 671 4868
all 4869
all 4870
imp 4871 89
imp 4867 4872
imp 4873 89
imp 4874 89
all 4875
= 216 232
imp 4877 89
all 4878
imp 4879 89
= 59 460
imp 4881 89
all 4882
imp 4883 89
imp 4270 4884
imp 220 4885
all 4886
* 233 460
s 4888
= 169 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 17
= 5 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
= 460 1051
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 1048 4907
imp 4908 89
= 112 1051
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
imp 1048 4914
imp 4915 89
imp 4909 4916
imp 596 4917
all 4918
all 4919
imp 4920 89
imp 4902 4921
imp 4922 89
imp 4923 89
all 4924
imp 4925 89
imp 4270 4926
imp 4887 4927
imp 4880 4928
= 216 460
imp 4930 89
all 4931
imp 4932 89
= 59 545
imp 4934 89
all 4935
imp 4936 89
imp 775 4937
imp 220 4938
all 4939
= 5 4011
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4010 4945
imp 4946 89
= 545 3478
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 3476 4952
imp 4953 89
= 112 3478
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 3476 4959
imp 4960 89
imp 4954 4961
imp 933 4962
all 4963
all 4964
imp 4965 89
imp 4947 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4430 4971
imp 4940 4972
imp 4933 4973
all 4974
= 597 941
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
imp 939 4980
imp 4981 89
imp 4982 955
imp 933 4983
all 4984
all 4985
imp 4986 89
imp 929 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 775 4992
imp 922 4993
imp 294 4994
all 4995
all 4996
spec 971 5 1312
spec 4997 112 4998
spec 4975 17 4999
spec 4929 1 5000
mp 813 5001 1312
= 8 545
imp 5003 89
all 5004
imp 5005 89
imp 5006 4884
imp 220 5007
spec 5008 1 1312
mp 220 5009 1312
= 128 460
imp 5011 89
all 5012
imp 5013 89
= 25 232
imp 5015 89
all 5016
imp 5017 89
imp 4266 108
imp 5018 5019
spec 125 1 1312
spec 124 112 5021
spec 5020 232 5022
mp 817 5023 1312
mp 5014 5024 1312
mp 4430 5010 5025
intro 5026
intro 5027
gen 5028
mp 824 5002 5029
= 1731 127
imp 5031 89
all 5032
imp 5033 89
imp 4306 108
imp 3627 5035
spec 124 460 5021
spec 5036 112 5037
* 230 545
s 5039
= 7 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 5
= 597 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
imp 1760 89
all 5054
imp 5055 89
imp 5053 5056
= 8 1049
imp 5058 89
all 5059
imp 5060 89
imp 1058 5061
all 5062
= 8 1255
imp 5064 89
all 5065
imp 5066 89
imp 3999 5067
all 5068
all 5069
spec 976 460 1312
spec 5070 232 5071
spec 5063 17 5072
spec 5057 1 5073
mp 3414 5074 1312
mp 5006 5038 5075
mp 5034 5076 1312
mp 817 5030 5077
imp 3508 4916
imp 2335 5079
all 5080
all 5081
imp 5082 89
all 5083
imp 5084 89
spec 5083 1 1312
= 5 232
imp 5087 89
= 254 545
imp 5089 89
all 5090
imp 5091 89
= 460 4137
imp 5093 89
all 5094
imp 5095 89
imp 5096 89
imp 4136 5097
imp 5098 89
= 127 4137
imp 5100 89
all 5101
imp 5102 89
imp 5103 89
imp 4136 5104
imp 5105 89
imp 5099 5106
imp 5092 5107
= 232 3478
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 3476 5113
imp 5114 89
imp 4954 5115
imp 2370 5116
all 5117
spec 5118 5 1312
spec 5108 1 5119
mp 671 5120 1312
* 253 1255
s 5122
= 7 5123
imp 5124 89
all 5125
imp 5126 89
* 1 5123
+ 5128 5
= 1283 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5127 5134
imp 5135 89
imp 5136 5099
imp 5092 5137
imp 3532 4954
imp 2370 5139
all 5140
spec 5141 5 1312
spec 5138 1 5142
mp 671 5143 1312
mp 3485 5144 1312
mp 4601 5121 5145
intro 5146
= 25 460
imp 5148 89
all 5149
imp 5150 89
spec 3629 232 3630
spec 3636 232 3637
mp 544 5153 1312
mp 5151 5152 5154
mp 5088 5155 1312
mp 671 5147 5156
mp 4492 1312 5157
intro 5158
* 6 597
s 5160
= 169 5161
imp 5162 89
all 5163
imp 5164 89
* 1 5161
+ 5166 17
= 127 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5165 5172
imp 5173 89
subst 2563 5 232 1312 2565
* 540 1049
s 5176
= 7 5177
imp 5178 89
all 5179
imp 5180 89
* 1 5177
+ 5182 5
= 1255 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5181 5188
imp 5189 89
* 1859 597
s 5191
= 7 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 5
= 127 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
= 231 5177
imp 5206 89
all 5207
imp 5208 89
+ 5182 127
= 1255 5210
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5209 5215
imp 5216 89
* 1859 1255
s 5218
= 1498 5219
imp 5220 89
all 5221
imp 5222 89
* 1 5219
+ 5224 232
= 1283 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5223 5230
imp 5231 89
= 7 5219
imp 5233 89
all 5234
imp 5235 89
+ 5224 5
= 1283 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5236 5242
imp 5243 89
= 127 1
imp 5244 5245
imp 5232 5246
* 1360 1283
s 5248
= 169 5249
imp 5250 89
all 5251
imp 5252 89
* 1 5249
+ 5254 17
= 1588 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5253 5260
imp 5261 89
= 7 5249
imp 5263 89
all 5264
imp 5265 89
+ 5254 5
= 1588 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5266 5272
imp 5273 89
imp 5274 104
imp 5262 5275
all 5276
* 253 1588
s 5278
= 169 5279
imp 5280 89
all 5281
imp 5282 89
* 1 5279
+ 5284 17
= 3563 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5283 5290
imp 5291 89
= 7 5279
imp 5293 89
all 5294
imp 5295 89
+ 5284 5
= 3563 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5296 5302
imp 5303 89
imp 5304 104
imp 5292 5305
all 5306
all 5307
= 3584 412
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 410 5313
imp 5314 89
= 3584 424
imp 5316 89
all 5317
imp 5318 89
imp 5319 89
imp 423 5320
imp 5321 89
imp 5322 104
imp 5315 5323
all 5324
all 5325
all 5326
spec 437 1049 1312
spec 5327 597 5328
spec 5308 232 5329
spec 5277 112 5330
spec 5247 1 5331
mp 5217 5332 1312
mp 5190 5333 1312
subst 5205 112 1 5334 1312
intro 5335
* 6 1255
s 5337
= 169 5338
imp 5339 89
all 5340
imp 5341 89
* 1 5338
+ 5343 17
= 1283 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5342 5349
imp 5350 89
= 1 460
refl 232
law 5353
subst 5352 232 5 5175 5354
subst 5351 5 232 5355 1312
mp 5190 5336 5356
subst 5174 232 5 5175 5357
mp 4492 1312 5358
intro 5359
mp 5088 5159 5360
intro 5361
dne 5362
intro 5363
intro 5364
gen 5365
gen 5366
mp 4849 5086 5367
intro 5368
intro 5369
mp 4871 1312 1312
intro 5371
intro 5372
mp 4873 1312 5373
intro 5374
dne 5375
mp 4871 5370 5376
intro 5377
mp 4867 1312 1312
intro 5379
intro 5380
mp 4873 1312 5381
intro 5382
dne 5383
mp 4867 5378 5384
intro 5385
mp 4874 5386 1312
mp 5085 1312 5387
intro 5388
gen 5389
mp 4876 5078 5390
intro 5391
dne 5392
mp 4852 1312 5393
intro 5394
gen 5395
mp 4828 4845 5396
intro 5397
dne 5398
mp 4826 1312 5399
intro 5400
gen 5401
mp 4727 4815 5402
intro 5403
dne 5404
intro 5405
= 25 168
imp 5407 89
all 5408
imp 5409 89
imp 186 108
imp 5410 5411
spec 124 193 5021
spec 5412 17 5413
spec 102 1 1312
mp 102 5414 5415
mp 334 5416 1312
mp 775 5406 5417
intro 5418
intro 5419
gen 5420
mp 4751 4814 5421
mp 4730 4738 5422
intro 5423
intro 5424
intro 5425
gen 5426
gen 5427
gen 5428
gen 5429
mp 1010 4717 5430
intro 5431
mp 387 1312 1312
intro 5433
intro 5434
mp 389 1312 5435
intro 5436
dne 5437
+ 5 382
= 5439 127
spec 5016 382 1312
* 5 406
+ 17 5442
= 5443 1
= 1 232
refl 127
law 5446
subst 5445 127 383 1312 5447
= 25 42
spec 15 5 1312
spec 5449 382 5450
subst 5444 383 127 5448 5451
mp 5440 5441 5452
intro 5453
mp 5018 1312 5454
intro 5455
gen 5456
mp 386 5438 5457
intro 5458
dne 5459
intro 5460
gen 5461
gen 5462
gen 5463
gen 5464
mp 977 5432 5465
intro 5466
* 6 232
s 5468
* 5469 1
* 4854 17
s 5471
= 5470 5472
imp 5473 89
all 5474
imp 5475 89
imp 298 5476
all 5477
imp 5478 89
all 5479
imp 204 821
imp 220 5481
all 5482
* 6 460
s 5484
* 5485 1
* 3401 17
s 5487
= 5486 5488
imp 5489 89
all 5490
imp 5491 89
imp 334 5492
all 5493
imp 5494 89
all 5495
imp 5496 89
imp 5483 5497
imp 813 5498
spec 881 17 1312
spec 5499 5 5500
mp 294 5501 1312
mp 922 5502 1312
= 254 4854
imp 5504 89
all 5505
imp 5506 89
+ 4859 112
= 5 5508
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
imp 5507 5513
imp 5514 89
imp 1025 4492
imp 671 5516
all 5517
all 5518
imp 5519 89
imp 5515 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
* 406 5
s 5526
* 405 232
+ 5528 17
* 5527 5529
+ 232 5530
= 5531 412
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 410 5536
imp 5537 89
* 4889 112
s 5539
* 4888 545
+ 5541 127
* 5540 5542
+ 545 5543
= 5544 941
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 939 5549
imp 5550 89
imp 948 5551
imp 933 5552
all 5553
all 5554
imp 5555 89
imp 5538 5556
imp 5557 89
s 391
* 376 127
+ 5560 5
* 5559 5561
+ 127 5562
spec 5523 5563 1312
= 25 405
imp 5565 89
all 5566
imp 5567 89
imp 121 3635
spec 175 5 1312
spec 5569 376 5570
= 128 405
imp 5572 89
all 5573
imp 5574 89
= 25 127
imp 5576 89
all 5577
imp 5578 89
= 113 232
imp 5580 89
all 5581
imp 5582 89
imp 4266 121
imp 5583 5584
= 128 17
imp 5586 89
all 5587
imp 5588 89
imp 108 981
imp 5589 5590
all 5591
spec 125 5 1312
spec 5592 112 5593
spec 5585 376 5594
mp 5579 5595 1312
+ 3280 1
= 5597 405
imp 5598 89
all 5599
imp 5600 89
= 128 3280
imp 5602 89
all 5603
imp 5604 89
* 51 232
= 2654 5606
imp 5607 89
all 5608
imp 5609 89
+ 5606 1
= 5611 5
imp 5612 89
all 5613
imp 5614 89
imp 5615 4266
imp 5610 5616
= 1718 17
imp 5618 89
all 5619
imp 5620 89
imp 108 4277
imp 5621 5622
all 5623
spec 125 112 1312
spec 5624 3257 5625
spec 5617 376 5626
= 112 3257
imp 5245 4266
spec 110 112 1312
spec 5629 3257 5630
= 1 3280
spec 56 112 1312
refl 3257
law 5634
subst 5632 3257 112 5633 5635
mp 5628 5631 5636
mp 5605 5627 5637
= 128 127
imp 5639 89
all 5640
imp 5641 89
= 216 253
imp 5643 89
all 5644
imp 5645 89
= 216 230
imp 5647 89
all 5648
imp 5649 89
= 5611 238
imp 5651 89
all 5652
imp 5653 89
imp 4266 5654
imp 5650 5655
= 216 233
imp 5657 89
all 5658
imp 5659 89
+ 3295 1
= 5661 617
imp 5662 89
all 5663
imp 5664 89
imp 108 5665
imp 5660 5666
all 5667
= 5661 148
imp 5669 89
all 5670
imp 5671 89
imp 108 5672
imp 294 5673
all 5674
all 5675
spec 157 51 1312
spec 5676 168 5677
spec 5668 112 5678
spec 5656 112 5679
spec 515 17 1312
mp 5646 5680 5681
spec 92 112 1312
mp 5642 5682 5683
mp 5601 5638 5684
mp 5575 5596 5685
mp 5568 5571 5686
mp 410 1312 5687
* 1 5561
+ 5689 127
* 5690 377
+ 5691 5
= 5563 5692
spec 5533 5690 1312
s 896
* 5695 5529
+ 232 5696
* 1 5529
+ 5698 232
* 5699 406
+ 5700 17
= 5697 5701
* 4854 1
s 5703
* 4853 460
+ 5705 5
* 5704 5706
+ 460 5707
* 1 5706
+ 5709 460
* 5710 4854
+ 5711 5
= 5708 5712
all 5713
* 4889 1
s 5715
* 4888 17
+ 5717 5
* 5716 5718
+ 17 5719
* 1 5718
+ 5721 17
* 5722 4889
+ 5723 5
= 5720 5724
all 5725
all 5726
spec 894 376 1312
spec 5727 127 5728
spec 5714 5 5729
spec 5702 1 5730
mp 5693 5694 5731
intro 5732
mp 5535 5688 5733
intro 5734
mp 5538 1312 5735
* 935 1
= 5737 5543
imp 5738 89
all 5739
imp 5740 89
* 3974 1
= 5742 5
imp 5743 89
all 5744
imp 5745 89
+ 597 5
= 5747 4011
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 4010 5752
imp 5753 89
imp 5746 5754
imp 4018 5755
+ 5705 112
* 5472 5757
= 169 4020
imp 5759 89
all 5760
imp 5761 89
+ 4025 17
= 1049 5763
imp 5764 89
all 5765
imp 5766 89
imp 5767 89
imp 5762 5768
imp 5769 89
* 4020 1
= 5771 5
imp 5772 89
all 5773
imp 5774 89
+ 1049 5
= 5776 5763
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5762 5781
imp 5782 89
imp 5775 5783
imp 5770 5784
all 5785
= 169 4609
imp 5787 89
all 5788
imp 5789 89
+ 4614 17
= 1255 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
* 4609 1
= 5799 5
imp 5800 89
all 5801
imp 5802 89
+ 1255 5
= 5804 5791
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5790 5809
imp 5810 89
imp 5803 5811
imp 5798 5812
all 5813
all 5814
= 1283 412
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 410 5820
imp 5821 89
+ 1283 5
= 5823 412
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 410 5828
imp 5829 89
imp 900 5830
imp 5822 5831
all 5832
all 5833
all 5834
spec 914 460 1312
spec 5835 232 5836
spec 5815 5 5837
spec 5786 1 5838
spec 5756 5758 5839
mp 948 5840 1312
= 5737 5540
imp 5842 89
all 5843
imp 5844 89
* 540 545
s 5846
* 5847 127
s 5848
= 5742 5849
imp 5850 89
all 5851
imp 5852 89
* 5849 5
= 5742 5854
imp 5855 89
all 5856
imp 5857 89
imp 5853 5858
= 5771 17
imp 5860 89
all 5861
imp 5862 89
= 5771 69
imp 5864 89
all 5865
imp 5866 89
imp 5863 5867
all 5868
spec 760 5469 1312
spec 5869 5472 5870
spec 5859 5757 5871
= 7 460
imp 5873 89
all 5874
imp 5875 89
* 6 545
s 5877
* 5878 1
= 5879 5849
imp 5880 89
all 5881
imp 5882 89
imp 5876 5883
spec 5884 5 1312
mp 933 5885 1312
mp 5845 5872 5886
mp 5741 5841 5887
intro 5888
intro 5889
gen 5890
gen 5891
mp 5555 5736 5892
intro 5893
mp 5558 5564 5894
intro 5895
mp 5525 1312 5896
intro 5897
gen 5898
mp 5480 5503 5899
intro 5900
dne 5901
intro 5902
intro 5903
intro 5904
gen 5905
gen 5906
gen 5907
gen 5908
mp 972 5467 5909
intro 5910
mp 410 1312 1312
intro 5912
intro 5913
mp 418 1312 5914
intro 5915
dne 5916
mp 410 1312 5917
mp 416 1312 1312
intro 5919
intro 5920
mp 418 1312 5921
intro 5922
dne 5923
+ 460 17
= 5925 5508
imp 5926 89
all 5927
imp 5928 89
= 5703 17
imp 5930 89
all 5931
+ 545 112
+ 4894 127
= 5933 5934
imp 5935 89
all 5936
imp 5937 89
* 8 4854
+ 5939 112
= 5925 5940
spec 5936 8 1312
* 18 4889
+ 5943 127
= 2676 5944
* 5 4854
+ 5946 112
= 1 545
refl 460
law 5949
subst 5948 460 5947 1312 5950
* 17 4889
+ 5952 127
+ 5953 1
= 5954 5944
* 4889 5
= 1 5956
refl 5703
law 5958
subst 5957 5703 17 1312 5959
subst 1457 17 5703 5960 1980
+ 5953 5956
= 5962 1
* 127 232
* 1 5964
* 5 5964
* 5 232
+ 5967 112
+ 5966 5968
+ 5 5969
+ 2325 5970
+ 5965 5971
+ 1 5972
= 1 5944
= 5944 1
+ 5966 5967
+ 5 5976
+ 2325 5977
+ 5965 5978
+ 1 5979
+ 5980 112
* 232 460
* 5 5982
* 17 5982
* 17 460
+ 5984 5985
+ 17 5986
+ 461 5987
+ 5983 5988
+ 5 5989
+ 5990 127
= 5991 1
+ 5979 112
+ 1 5993
+ 5989 127
+ 5 5995
= 5996 8
= 5995 1
+ 5978 112
+ 5965 5999
+ 5988 127
+ 5983 6001
+ 5983 1
= 6002 6003
= 6001 1
+ 5977 112
+ 2325 6006
+ 5987 127
+ 461 6008
+ 461 1
= 6009 6010
= 6008 1
+ 5976 112
+ 5 6013
+ 5986 127
+ 17 6015
= 6016 25
+ 5986 1
+ 5985 1
+ 5984 6019
= 6018 6020
* 460 545
* 112 6022
+ 6023 5
+ 6024 1
+ 6023 8
= 6025 6026
all 6027
spec 23 5966 1312
spec 6028 5967 6029
spec 6021 112 6030
refl 6014
law 6032
subst 6017 6013 5969 6031 6033
+ 5987 1
+ 17 6018
= 6035 6036
+ 112 8
= 159 6038
all 6039
spec 23 5 1312
spec 6040 5976 6041
spec 6037 112 6042
subst 6012 6014 5970 6034 6043
refl 6007
law 6045
subst 6011 6006 5970 6044 6046
+ 5988 1
+ 461 6035
= 6048 6049
* 17 545
+ 6051 5
+ 6052 1
+ 6051 8
= 6053 6054
all 6055
spec 23 2325 1312
spec 6056 5977 6057
spec 6050 112 6058
subst 6005 6007 5971 6047 6059
refl 6000
law 6061
subst 6004 5999 5971 6060 6062
+ 5989 1
+ 5983 6048
= 6064 6065
* 17 6022
+ 6067 5
+ 6068 1
+ 6067 8
= 6069 6070
all 6071
spec 23 5965 1312
spec 6072 5978 6073
spec 6066 112 6074
subst 5998 6000 5972 6063 6075
refl 5994
law 6077
subst 5997 5993 5972 6076 6078
+ 5990 1
+ 5 6064
= 6080 6081
spec 23 1 1312
spec 22 5979 6083
spec 6082 112 6084
subst 5992 5994 5973 6079 6085
+ 1 127
= 5944 6087
= 5943 1
+ 5964 232
+ 51 6090
* 13 6091
+ 5 17
+ 5982 460
+ 51 6094
* 6093 6095
= 6096 1
+ 5965 2325
+ 1 6098
+ 6099 5977
+ 5983 461
+ 5 6101
+ 6102 5987
= 6103 1
+ 6098 5977
+ 1 6105
+ 6101 5987
+ 5 6107
= 6108 8
+ 6101 1
+ 5983 6010
= 6110 6111
spec 6072 2325 6073
spec 6112 5977 6113
refl 6106
law 6115
subst 6109 6105 5979 6114 6116
+ 6102 1
+ 5 6110
= 6118 6119
spec 22 6098 6083
spec 6120 5977 6121
subst 6104 6106 5980 6117 6122
* 1 6091
* 5 6091
+ 6124 6125
* 5 6095
* 17 6095
+ 6127 6128
= 6129 1
+ 6099 6125
+ 6102 6128
= 6132 6118
= 6128 1
* 5 51
* 5 6090
+ 6135 6136
* 17 51
* 17 6094
+ 6138 6139
= 6140 1
+ 5 6136
+ 17 6139
= 6143 25
+ 5982 1
* 17 6145
+ 5984 70
= 6146 6147
* 112 8
+ 148 749
= 6149 6150
all 6151
spec 74 5 1312
spec 6152 5964 6153
spec 6148 232 6154
refl 6142
law 6156
subst 6144 6136 5976 6155 6157
+ 1 6139
= 6140 6159
refl 6137
law 6161
subst 6160 6135 5 2250 6162
subst 6141 6142 5977 6158 6163
* 17 216
+ 6138 70
= 6165 6166
spec 6152 51 6153
spec 6167 6090 6168
subst 6134 6137 5977 6164 6169
refl 6131
law 6171
subst 6133 6125 5977 6170 6172
+ 1 6128
= 6129 6174
= 6127 1
* 1 6090
+ 52 6177
* 5 6094
+ 6135 6179
= 6180 1
+ 1 6177
+ 5 6179
= 6183 8
* 5 6145
+ 5983 59
= 6185 6186
spec 74 1 1312
spec 73 5964 6188
spec 6187 232 6189
refl 6182
law 6191
subst 6184 6177 6098 6190 6192
+ 1 6179
= 6180 6194
spec 53 1 1312
refl 6178
law 6197
subst 6195 52 1 6196 6198
subst 6181 6182 6099 6193 6199
* 5 216
+ 6135 59
= 6201 6202
spec 73 51 6188
spec 6203 6090 6204
subst 6176 6178 6099 6200 6205
refl 6126
law 6207
subst 6175 6124 6099 6206 6208
subst 6130 6131 6100 6173 6209
* 6093 1
+ 59 70
= 6211 6212
spec 80 1 1312
spec 79 5 6214
spec 6213 6091 6215
subst 6097 6126 6100 6210 6216
subst 6097 6100 5980 6123 6217
* 13 4854
* 6093 4889
= 6220 6211
= 4889 1
+ 6090 51
+ 6094 51
= 6224 1
+ 51 232
+ 5964 6226
+ 5982 216
+ 51 6145
= 6228 6229
+ 6022 8
+ 6022 1
+ 5 6232
= 6231 6233
all 6234
spec 34 5964 1312
spec 6235 51 6236
spec 6230 232 6237
+ 5964 2719
+ 460 51
+ 5982 6240
= 6241 6145
spec 1720 51 1721
refl 6239
law 6244
subst 6242 2719 6226 6243 6245
+ 6094 1
+ 5982 1718
= 6247 6248
+ 6022 5
+ 6250 1
= 6251 6231
all 6252
spec 23 5964 1312
spec 6253 232 6254
spec 6249 51 6255
subst 6225 6239 6227 6246 6256
subst 6225 6227 6091 6238 6257
s 6090
= 1 6224
+ 6090 0
s 6261
+ 6094 0
s 6263
= 6264 193
add0 6090
law 6266
refl 6262
law 6268
subst 6265 6261 6090 6267 6269
addS 6090 0
law 6271
subst 6225 6262 6259 6270 6272
refl 6223
law 6274
subst 6260 6223 6259 6273 6275
= 4889 193
= 4888 1
* 2705 232
* 6226 460
= 6280 1
+ 232 5964
spec 1720 5964 1721
+ 5606 5964
* 51 460
+ 6285 5982
+ 1 5982
= 6286 6287
spec 56 232 1312
refl 6284
law 6290
subst 6288 5606 232 6289 6291
* 6226 1
* 232 1
+ 55 6294
= 6293 6295
+ 51 5
* 6297 1
+ 55 59
= 6298 6299
all 6300
spec 80 51 1312
spec 6301 127 6302
spec 6296 232 6303
subst 6281 6284 6282 6292 6304
subst 6281 6282 6090 6283 6305
= 4888 2417
= 233 1
= 1 2719
= 2719 1
+ 127 0
s 6311
= 2158 193
add0 127
law 6314
refl 6312
law 6316
subst 6313 6311 127 6315 6317
addS 127 0
law 6319
subst 6310 6312 230 6318 6320
refl 2717
law 6322
subst 6309 2717 230 6321 6323
subst 6308 2717 2705 2722 6324
refl 4853
law 6326
subst 6307 230 2705 6325 6327
subst 6278 6279 6090 6306 6328
refl 4854
law 6330
subst 6277 4853 6090 6329 6331
subst 6222 6259 6223 6276 6332
subst 6222 6223 6091 6258 6333
refl 6219
law 6335
subst 6221 4854 6091 6334 6336
= 5943 4894
spec 5449 1 5450
refl 5939
law 6340
subst 6338 8 13 6339 6341
subst 6089 6219 6092 6337 6342
subst 6089 6092 5980 6218 6343
refl 5940
law 6345
subst 6088 5939 5980 6344 6346
subst 5975 5981 5973 6086 6347
subst 5974 5940 5973 6348 6346
+ 5970 6099
+ 5985 127
+ 5984 6351
+ 17 6352
+ 6353 6102
= 6354 1
+ 2325 5969
+ 5965 6356
+ 1 6357
+ 5 6358
+ 461 6352
+ 5983 6360
+ 5 6361
+ 17 6362
= 6363 1
+ 5 6357
+ 1 6365
+ 17 6361
+ 5 6367
= 6368 8
= 6367 1
+ 5 6356
+ 5965 6371
+ 17 6360
+ 5983 6373
= 6374 6003
+ 17 6010
+ 461 25
= 6376 6377
+ 5 113
= 6038 6379
all 6380
spec 34 5 1312
spec 6381 2325 6382
spec 6378 5969 6383
refl 6372
law 6385
subst 6375 6371 5971 6384 6386
+ 17 6003
+ 5983 25
= 6388 6389
spec 6381 5965 6382
spec 6390 6356 6391
subst 6370 6372 5972 6387 6392
refl 6366
law 6394
subst 6369 6365 5972 6393 6395
spec 6381 1 6382
spec 32 6357 6397
subst 6364 6366 5973 6396 6398
+ 5969 6099
+ 5 6400
+ 6352 6102
+ 17 6402
= 6403 25
= 6402 1
+ 2325 5968
+ 5965 6406
+ 1 6407
+ 5966 6408
+ 461 6351
+ 5983 6410
+ 5 6411
+ 5984 6412
= 6413 1
+ 5966 6407
+ 1 6415
+ 5984 6411
+ 5 6417
= 6418 8
= 6417 1
+ 5966 6406
+ 5965 6421
+ 5984 6410
+ 5983 6423
= 6424 6003
+ 5984 6010
+ 5984 1
+ 461 6427
= 6426 6428
+ 6023 1
+ 5 6430
= 6026 6431
all 6432
spec 34 5966 1312
spec 6433 2325 6434
spec 6429 5968 6435
refl 6422
law 6437
subst 6425 6421 6356 6436 6438
+ 5984 6003
+ 5983 6427
= 6440 6441
spec 6433 5965 6434
spec 6442 6406 6443
subst 6420 6422 6357 6439 6444
refl 6416
law 6446
subst 6419 6415 6357 6445 6447
+ 5984 8
+ 5 6427
= 6449 6450
spec 6433 1 6434
spec 6451 6407 6452
subst 6414 6416 6358 6448 6453
+ 5968 6099
+ 5966 6455
+ 6351 6102
+ 5984 6457
= 6458 6427
= 6457 1
+ 2325 112
+ 5965 6461
+ 1 6462
+ 5967 6463
+ 461 127
+ 5983 6465
+ 5 6466
+ 5985 6467
= 6468 1
+ 5967 6462
+ 1 6470
+ 5985 6466
+ 5 6472
= 6473 8
= 6472 1
+ 5967 6461
+ 5965 6476
+ 5985 6465
+ 5983 6478
= 6479 6003
+ 5985 6010
+ 461 6019
= 6481 6482
+ 1985 8
+ 1985 1
+ 5 6485
= 6484 6486
all 6487
spec 34 5967 1312
spec 6488 2325 6489
spec 6483 112 6490
refl 6477
law 6492
subst 6480 6476 6406 6491 6493
+ 5985 6003
+ 5983 6019
= 6495 6496
spec 6488 5965 6489
spec 6497 6461 6498
subst 6475 6477 6407 6494 6499
refl 6471
law 6501
subst 6474 6470 6407 6500 6502
+ 5985 8
+ 5 6019
= 6504 6505
spec 6488 1 6489
spec 6506 6462 6507
subst 6469 6471 6408 6503 6508
+ 112 6099
+ 5967 6510
+ 127 6102
+ 5985 6512
= 6513 6019
= 6512 1
+ 112 6098
+ 1 6516
+ 127 6101
+ 5 6518
= 6519 8
= 6518 1
+ 112 2325
+ 5965 6522
+ 127 461
+ 5983 6524
= 6525 6003
= 128 6087
spec 15 112 1312
spec 6527 2325 6528
refl 6523
law 6530
subst 6526 6522 6461 6529 6531
+ 127 6003
+ 5983 128
= 6533 6534
+ 232 8
+ 5 2654
= 6536 6537
all 6538
spec 34 112 1312
spec 6539 5965 6540
spec 6535 2325 6541
subst 6521 6523 6462 6532 6542
refl 6517
law 6544
subst 6520 6516 6462 6543 6545
spec 6539 1 6540
spec 2712 6098 6547
subst 6515 6517 6463 6546 6548
refl 6511
law 6550
subst 6514 6510 6463 6549 6551
+ 6351 1
+ 5985 128
= 6553 6554
+ 1985 5
+ 6556 1
= 6557 6484
all 6558
spec 23 5967 1312
spec 6559 112 6560
spec 6555 6099 6561
subst 6460 6511 6464 6552 6562
subst 6460 6464 6408 6509 6563
refl 6456
law 6565
subst 6459 6455 6408 6564 6566
+ 6352 1
+ 5984 6553
= 6568 6569
spec 6028 5968 6029
spec 6570 6099 6571
subst 6405 6456 6409 6567 6572
subst 6405 6409 6358 6454 6573
refl 6401
law 6575
subst 6404 6400 6358 6574 6576
+ 6353 1
+ 17 6568
= 6578 6579
spec 6040 5969 6041
spec 6580 6099 6581
subst 6355 6401 6359 6577 6582
subst 6355 6359 5973 6399 6583
+ 5970 5703
+ 6353 5956
= 6586 6578
= 5956 1
* 6091 1
* 6095 5
= 6590 1
* 6090 1
+ 55 6592
* 6094 5
+ 441 6594
= 6595 1
+ 1 6592
+ 5 6594
= 6598 8
= 6594 1
* 5964 1
+ 6601 6294
* 5982 5
* 460 5
+ 6603 6604
= 6605 1
+ 5965 6294
+ 5983 6604
= 6608 6003
* 460 1
= 6610 2417
spec 66 232 1312
spec 6611 1 6612
refl 6607
law 6614
subst 6609 6294 2325 6613 6615
+ 1 6604
= 6605 6617
= 6603 1
* 127 2325
* 232 461
= 6621 1
* 2018 232
* 5967 1
* 5 6294
= 6624 6625
spec 85 127 2578
spec 6626 232 6627
* 2040 232
* 2590 460
= 6630 2417
= 6294 2325
spec 66 127 1312
spec 6632 1 6633
refl 6629
law 6635
subst 6631 2040 2018 6634 6636
= 1 6630
* 6604 1
* 460 59
= 6639 6640
all 6641
spec 86 127 1312
spec 6642 1 6643
spec 2593 232 6644
subst 6638 6629 6620 6645 6636
subst 6622 6629 6623 6637 6646
subst 6622 6623 5965 6628 6647
* 127 6294
* 232 6604
= 6650 6294
refl 6649
law 6652
subst 6651 6294 2325 6613 6653
* 5982 1
* 232 6610
= 6655 6656
spec 6642 232 6643
spec 6657 1 6658
subst 6619 6649 6620 6654 6659
subst 6619 6620 5965 6648 6660
refl 6602
law 6662
subst 6618 6601 5965 6661 6663
subst 6606 6607 6098 6616 6664
* 6094 1
+ 6655 6610
= 6666 6667
* 6250 1
* 6022 1
+ 6670 59
= 6669 6671
all 6672
spec 80 5964 1312
spec 6673 232 6674
spec 6668 1 6675
subst 6600 6602 6098 6665 6676
refl 6597
law 6678
subst 6599 6592 6098 6677 6679
+ 1 6594
= 6595 6681
spec 56 1 1312
refl 6593
law 6684
subst 6682 55 1 6683 6685
subst 6596 6597 6099 6680 6686
* 6095 1
+ 55 6666
= 6688 6689
spec 6301 6090 6302
spec 6690 1 6691
subst 6591 6593 6099 6687 6692
= 5956 64
subst 6694 4854 6091 6334 5959
subst 6588 6589 6099 6693 6695
refl 6585
law 6697
subst 6587 5703 6099 6696 6698
+ 1 5956
= 5962 6700
= 5953 1
= 5953 6087
= 5952 1
= 5952 70
refl 5946
law 6706
subst 6705 4854 6091 6334 6707
subst 6704 6125 5977 6170 6708
refl 5947
law 6710
subst 6703 5946 5977 6709 6711
subst 6702 6006 5970 6044 6712
+ 5947 5703
refl 6714
law 6715
subst 6701 5947 5970 6713 6716
subst 5963 6585 6350 6699 6717
subst 5963 6350 5973 6584 6718
subst 5963 5973 5940 6349 6719
subst 5955 5703 17 5961 6720
subst 5945 5947 460 5951 6721
mp 5941 5942 6722
intro 6723
mp 5938 1312 6724
intro 6725
gen 6726
mp 5932 1312 6727
intro 6728
dne 6729
mp 5929 1312 6730
intro 6731
gen 6732
mp 415 5924 6733
intro 6734
dne 6735
mp 905 5918 6736
intro 6737
intro 6738
intro 6739
gen 6740
gen 6741
gen 6742
gen 6743
gen 6744
mp 915 5911 6745
intro 6746
* 675 260
+ 112 6748
= 6749 1
* 1 1989
* 17 112
* 1 6752
* 112 112
* 17 6754
* 1 6755
+ 17 6752
+ 5 6757
+ 6756 6758
+ 6753 6759
+ 6751 6760
+ 64 6761
* 5 260
+ 6763 112
* 6764 230
+ 6765 17
= 1 6766
= 6766 1
+ 6756 6757
+ 6753 6769
+ 6751 6770
+ 64 6771
+ 6772 5
* 5 17
* 5 1991
* 112 127
* 5 6776
* 127 127
* 112 6778
* 5 6779
+ 112 6776
+ 6780 6781
+ 6777 6782
+ 6775 6783
+ 6774 6784
+ 6785 17
= 6786 1
+ 6771 5
+ 64 6788
+ 6784 17
+ 6774 6790
+ 6774 1
= 6791 6792
= 6790 1
+ 6770 5
+ 6751 6795
+ 6783 17
+ 6775 6797
+ 6775 1
= 6798 6799
= 6797 1
+ 6769 5
+ 6753 6802
+ 6782 17
+ 6777 6804
+ 6777 1
= 6805 6806
= 6804 1
+ 6757 5
+ 6756 6809
+ 6781 17
+ 6780 6811
+ 6780 1
= 6812 6813
= 6811 1
+ 5 6752
+ 17 6816
+ 112 25
+ 17 113
= 6818 6819
spec 2713 5 2714
spec 6820 6752 6821
+ 6752 5
+ 17 6823
+ 6776 17
+ 112 6825
= 6826 113
+ 6776 1
+ 1 6776
= 6828 6829
spec 15 6752 1312
spec 6830 5 6831
refl 6824
law 6833
subst 6827 6823 6816 6832 6834
+ 6781 1
+ 112 6828
= 6836 6837
spec 2732 6752 2733
spec 6838 5 6839
subst 6815 6824 6817 6835 6840
subst 6815 6817 6758 6822 6841
refl 6810
law 6843
subst 6814 6809 6758 6842 6844
+ 6782 1
+ 6780 6836
= 6846 6847
* 232 232
* 127 6849
* 17 6850
+ 6851 5
+ 6852 1
+ 6851 8
= 6853 6854
all 6855
spec 23 6756 1312
spec 6856 6757 6857
spec 6848 5 6858
subst 6808 6810 6759 6845 6859
refl 6803
law 6861
subst 6807 6802 6759 6860 6862
+ 6783 1
+ 6777 6846
= 6864 6865
* 17 5964
+ 6867 5
+ 6868 1
+ 6867 8
= 6869 6870
all 6871
spec 23 6753 1312
spec 6872 6769 6873
spec 6866 5 6874
subst 6801 6803 6760 6863 6875
refl 6796
law 6877
subst 6800 6795 6760 6876 6878
+ 6784 1
+ 6775 6864
= 6880 6881
* 17 1084
+ 6883 5
+ 6884 1
+ 6883 8
= 6885 6886
all 6887
spec 23 6751 1312
spec 6888 6770 6889
spec 6882 5 6890
subst 6794 6796 6761 6879 6891
refl 6789
law 6893
subst 6793 6788 6761 6892 6894
+ 6785 1
+ 6774 6880
= 6896 6897
+ 6823 1
+ 6752 8
= 6899 6900
all 6901
spec 23 64 1312
spec 6902 6771 6903
spec 6898 5 6904
subst 6787 6789 6762 6895 6905
= 6766 42
= 6765 1
+ 6753 17
+ 64 6909
* 6910 2648
+ 6777 112
+ 6774 6912
* 6913 2705
= 6914 1
+ 64 6751
+ 6916 6770
+ 6774 6775
+ 6918 1
+ 6774 6799
= 6919 6920
spec 6902 6751 6903
spec 6921 6770 6922
* 64 2648
* 6909 2648
+ 6924 6925
* 6774 2705
* 6912 2705
+ 6927 6928
= 6929 1
+ 6916 6925
+ 6918 6928
= 6932 6919
= 6928 1
+ 6753 6756
+ 6935 6757
+ 6777 6780
+ 6937 1
+ 6777 6813
= 6938 6939
spec 6872 6756 6873
spec 6940 6757 6941
* 6753 2648
* 17 2648
+ 6943 6944
* 6777 2705
* 112 2705
+ 6946 6947
= 6948 1
+ 6935 6944
+ 6937 6947
= 6951 6938
= 6947 1
+ 6138 6752
* 112 51
+ 6955 6776
= 6956 6829
spec 53 17 1312
refl 6954
law 6959
subst 6957 6138 17 6958 6960
* 112 216
+ 6955 749
= 6962 6963
* 127 8
+ 269 2040
= 6965 6966
all 6967
spec 74 17 1312
spec 6968 51 6969
spec 6964 112 6970
subst 6953 6954 6757 6961 6971
refl 6950
law 6973
subst 6952 6944 6757 6972 6974
+ 1 6947
= 6948 6976
= 6946 1
* 6753 51
* 6753 112
+ 6979 6980
* 6777 51
* 6777 127
+ 6982 6983
= 6984 1
+ 6753 6980
+ 6777 6983
= 6987 6806
= 6983 1
* 6752 112
* 1 6990
* 6776 127
* 5 6992
= 6993 59
* 6776 1
* 112 2040
= 6995 6996
all 2589
spec 86 17 1312
spec 6998 112 6999
spec 6997 112 7000
refl 6991
law 7002
subst 6994 6990 6755 7001 7003
* 6777 1
* 5 6995
= 7005 7006
spec 85 6752 2578
spec 7007 112 7008
subst 6989 6991 6756 7004 7009
refl 6986
law 7011
subst 6988 6980 6756 7010 7012
+ 1 6983
= 6984 7014
spec 53 6753 1312
refl 6981
law 7017
subst 7015 6979 6753 7016 7018
subst 6985 6986 6935 7013 7019
* 6777 216
+ 6982 7005
= 7021 7022
* 6867 8
* 6867 5
* 6867 1
+ 7025 7026
= 7024 7027
all 7028
spec 74 6753 1312
spec 7029 51 7030
spec 7023 112 7031
subst 6978 6981 6935 7020 7032
refl 6945
law 7034
subst 6977 6943 6935 7033 7035
subst 6949 6950 6936 6975 7036
* 6912 1
+ 7005 749
= 7038 7039
* 6868 1
+ 7026 59
= 7041 7042
all 7043
spec 80 6753 1312
spec 7044 17 7045
spec 7040 2648 7046
subst 6934 6945 6936 7037 7047
subst 6934 6936 6770 6942 7048
refl 6931
law 7050
subst 6933 6925 6770 7049 7051
+ 1 6928
= 6929 7053
= 6927 1
* 64 51
* 64 112
+ 7056 7057
* 6774 51
* 6774 127
+ 7059 7060
= 7061 1
+ 64 7057
+ 6774 7060
= 7064 6792
* 6774 1
* 5 70
= 7066 7067
spec 85 5 2578
spec 7068 112 7069
refl 7063
law 7071
subst 7065 7057 6751 7070 7072
+ 1 7060
= 7061 7074
spec 53 64 1312
refl 7058
law 7077
subst 7075 7056 64 7076 7078
subst 7062 7063 6916 7073 7079
* 6774 216
+ 7059 7066
= 7081 7082
* 6752 8
* 6752 5
* 6752 1
+ 7085 7086
= 7084 7087
all 7088
spec 74 64 1312
spec 7089 51 7090
spec 7083 112 7091
subst 7055 7058 6916 7080 7092
refl 6926
law 7094
subst 7054 6924 6916 7093 7095
subst 6930 6931 6917 7052 7096
* 6913 1
+ 7066 7038
= 7098 7099
* 6823 1
+ 7086 59
= 7101 7102
all 7103
spec 80 64 1312
spec 7104 6909 7105
spec 7100 2648 7106
subst 6915 6926 6917 7097 7107
subst 6915 6917 6772 6923 7108
* 6910 253
* 6913 230
= 7111 7098
= 230 1
spec 6527 51 6528
= 1 2717
= 2717 1
= 6312 193
add0 112
law 7118
refl 2684
law 7120
subst 7117 2283 112 7119 7121
addS 112 0
law 7123
subst 7116 2684 253 7122 7124
refl 2680
law 7126
subst 7115 2680 253 7125 7127
subst 7113 2680 2648 7114 7128
refl 7110
law 7130
subst 7112 253 2648 7129 7131
* 1 230
= 6765 7133
= 6764 1
+ 64 6753
+ 7136 17
+ 6774 6777
+ 7138 1
+ 6774 6806
= 7139 7140
spec 6902 6753 6903
spec 7141 17 7142
= 6764 2676
= 6763 1
* 1 6816
* 5 25
+ 6774 59
= 7147 7148
spec 73 5 6188
spec 7149 6752 7150
= 6763 59
= 260 1
= 260 42
spec 2041 17 2042
refl 884
law 7156
subst 7154 299 6752 7155 7157
subst 7153 6823 6816 6832 7158
refl 887
law 7160
subst 7152 884 6816 7159 7161
subst 7145 7146 7136 7151 7162
refl 888
law 7164
subst 7144 887 7136 7163 7165
subst 7135 7137 6910 7143 7166
refl 889
law 7168
subst 7134 888 6910 7167 7169
subst 6908 7110 6911 7132 7170
subst 6908 6911 6772 7109 7171
refl 890
law 7173
subst 6907 889 6772 7172 7174
subst 6768 6773 6762 6906 7175
subst 6767 890 6762 7176 7174
+ 6756 6816
+ 6753 7178
+ 6751 7179
+ 64 7180
+ 17 7181
+ 17 6776
+ 6780 7183
+ 6777 7184
+ 6775 7185
+ 6774 7186
+ 112 7187
= 7188 1
+ 17 7180
+ 64 7190
+ 112 7186
+ 6774 7192
= 7193 6792
= 7192 1
+ 17 7179
+ 6751 7196
+ 112 7185
+ 6775 7198
= 7199 6799
= 7198 1
+ 17 7178
+ 6753 7202
+ 112 7184
+ 6777 7204
= 7205 6806
= 7204 1
+ 6756 6817
+ 112 7183
+ 6780 7209
= 7210 6813
refl 7208
law 7212
subst 7211 6817 6758 6822 7213
+ 112 6813
+ 6780 113
= 7215 7216
spec 2713 6756 2714
spec 7217 6816 7218
subst 7207 7208 6759 7214 7219
refl 7203
law 7221
subst 7206 7202 6759 7220 7222
+ 112 6806
+ 6777 113
= 7224 7225
spec 2713 6753 2714
spec 7226 7178 7227
subst 7201 7203 6760 7223 7228
refl 7197
law 7230
subst 7200 7196 6760 7229 7231
+ 112 6799
+ 6775 113
= 7233 7234
spec 2713 6751 2714
spec 7235 7179 7236
subst 7195 7197 6761 7232 7237
refl 7191
law 7239
subst 7194 7190 6761 7238 7240
+ 112 6792
+ 6774 113
= 7242 7243
spec 2713 64 2714
spec 7244 7180 7245
subst 7189 7191 6762 7241 7246
= 6749 113
= 6748 1
+ 1 644
+ 51 7250
* 7251 6816
+ 5 2574
+ 51 7253
* 7254 7183
= 7255 1
+ 6751 6935
+ 64 7257
+ 6816 7258
+ 6775 6937
+ 6774 7260
+ 7183 7261
= 7262 1
+ 6756 6752
+ 6753 7264
+ 6751 7265
+ 64 7266
+ 5 7267
+ 6780 6776
+ 6777 7269
+ 6775 7270
+ 6774 7271
+ 17 7272
= 7273 1
+ 5 7266
+ 64 7275
+ 17 7271
+ 6774 7277
= 7278 6792
= 7277 1
+ 5 7265
+ 6751 7281
+ 17 7270
+ 6775 7283
= 7284 6799
= 7283 1
+ 5 7264
+ 6753 7287
+ 17 7269
+ 6777 7289
= 7290 6806
+ 17 6813
+ 6780 25
= 7292 7293
spec 6381 6756 6382
spec 7294 6752 7295
refl 7288
law 7297
subst 7291 7287 7178 7296 7298
+ 17 6806
+ 6777 25
= 7300 7301
spec 6381 6753 6382
spec 7302 7264 7303
subst 7286 7288 7179 7299 7304
refl 7282
law 7306
subst 7285 7281 7179 7305 7307
+ 17 6799
+ 6775 25
= 7309 7310
spec 6381 6751 6382
spec 7311 7265 7312
subst 7280 7282 7180 7308 7313
refl 7276
law 7315
subst 7279 7275 7180 7314 7316
+ 17 6792
+ 6774 25
= 7318 7319
spec 6381 64 6382
spec 7320 7266 7321
subst 7274 7276 7181 7317 7322
+ 6752 7258
+ 5 7324
+ 6776 7261
+ 17 7326
= 7327 25
= 7326 1
+ 6752 7257
+ 64 7330
+ 6776 7260
+ 6774 7332
= 7333 6792
= 7332 1
+ 6752 6935
+ 6751 7336
+ 6776 6937
+ 6775 7338
= 7339 6799
= 7338 1
+ 6752 6756
+ 6753 7342
+ 6776 6780
+ 6777 7344
= 7345 6806
spec 6830 6756 6831
refl 7343
law 7348
subst 7346 7342 7264 7347 7349
+ 6776 6806
+ 6777 6828
= 7351 7352
+ 5964 8
+ 5964 1
+ 5 7355
= 7354 7356
all 7357
spec 34 6752 1312
spec 7358 6753 7359
spec 7353 6756 7360
subst 7341 7343 7265 7350 7361
refl 7337
law 7363
subst 7340 7336 7265 7362 7364
+ 6776 6799
+ 6775 6828
= 7366 7367
spec 7358 6751 7359
spec 7368 6935 7369
subst 7335 7337 7266 7365 7370
refl 7331
law 7372
subst 7334 7330 7266 7371 7373
+ 6776 6792
+ 6774 6828
= 7375 7376
spec 7358 64 7359
spec 7377 7257 7378
subst 7329 7331 7267 7374 7379
refl 7325
law 7381
subst 7328 7324 7267 7380 7382
+ 7183 1
+ 17 6828
= 7384 7385
spec 6040 6752 6041
spec 7386 7258 7387
subst 7263 7325 7268 7383 7388
subst 7263 7268 7181 7323 7389
* 51 6816
* 7250 6816
+ 7391 7392
* 51 7183
* 7253 7183
+ 7394 7395
= 7396 1
+ 6816 7392
+ 7183 7395
= 7399 7384
= 7395 1
+ 6751 6756
+ 7136 7402
+ 6775 6780
+ 7138 7404
= 7405 1
+ 6753 7402
+ 64 7407
+ 6777 7404
+ 6774 7409
= 7410 6792
+ 6777 6799
+ 6775 6806
= 7412 7413
+ 6867 1
+ 5 7415
= 6870 7416
all 7417
spec 34 6753 1312
spec 7418 6751 7419
spec 7414 6756 7420
refl 7408
law 7422
subst 7411 7407 7257 7421 7423
spec 7141 7402 7142
subst 7406 7408 7258 7424 7425
* 644 6816
+ 7146 7427
* 5 7183
* 2574 7183
+ 7429 7430
= 7431 1
+ 7136 7427
+ 7138 7430
= 7434 7139
= 7430 1
* 644 5
* 644 6752
+ 7437 7438
* 2574 17
* 2574 6776
+ 7440 7441
= 7442 1
+ 6751 7438
+ 6775 7441
= 7445 6799
= 7441 1
* 112 6752
* 1 7448
* 127 6776
* 5 7450
= 7451 59
= 7450 1
* 299 112
* 259 127
= 7455 2018
refl 7454
law 7457
subst 7456 299 6752 7155 7458
= 1 7455
* 259 1
* 127 749
= 7461 7462
spec 2594 17 2595
spec 7463 112 7464
subst 7460 7454 7448 7465 7458
subst 7453 7454 6990 7459 7466
subst 7453 6990 6755 7001 7467
refl 7449
law 7469
subst 7452 7448 6755 7468 7470
spec 2577 6752 2579
subst 7447 7449 6756 7471 7472
refl 7444
law 7474
subst 7446 7438 6756 7473 7475
+ 1 7441
= 7442 7477
= 7440 1
* 1 148
* 5 146
= 7481 59
refl 7480
law 7483
subst 7482 148 1989 2043 7484
spec 2577 5 2579
subst 7479 7480 6751 7485 7486
refl 7439
law 7488
subst 7478 7437 6751 7487 7489
subst 7443 7444 7402 7476 7490
* 2574 25
+ 7440 2575
= 7492 7493
* 17 232
* 7495 8
* 7495 5
* 7495 1
+ 7497 7498
= 7496 7499
all 7500
spec 74 644 1312
spec 7501 5 7502
spec 7494 6752 7503
subst 7436 7439 7402 7491 7504
refl 7433
law 7506
subst 7435 7427 7402 7505 7507
+ 1 7430
= 7431 7509
refl 7428
law 7511
subst 7510 7146 7136 7151 7512
subst 7432 7433 7403 7508 7513
* 7253 1
+ 59 2575
= 7515 7516
spec 79 644 6214
spec 7517 6816 7518
subst 7401 7428 7403 7514 7519
subst 7401 7403 7258 7426 7520
refl 7398
law 7522
subst 7400 7392 7258 7521 7523
+ 1 7395
= 7396 7525
= 7394 1
* 51 6752
+ 441 7528
* 51 6776
+ 3295 7530
= 7531 1
+ 5 7528
+ 17 7530
= 7534 25
spec 56 6752 1312
refl 7533
law 7537
subst 7535 7528 6752 7536 7538
+ 1 7530
= 7531 7540
spec 56 5 1312
refl 7529
law 7543
subst 7541 441 5 7542 7544
subst 7532 7533 6816 7539 7545
* 51 25
+ 3295 55
= 7547 7548
* 51 8
+ 441 55
= 7550 7551
all 7552
spec 74 51 1312
spec 7553 5 7554
spec 7549 6752 7555
subst 7527 7529 6816 7546 7556
refl 7393
law 7558
subst 7526 7391 6816 7557 7559
subst 7397 7398 7259 7524 7560
* 7254 1
+ 55 7515
= 7562 7563
spec 6301 7250 6302
spec 7564 6816 7565
subst 7256 7393 7259 7561 7566
subst 7256 7259 7181 7390 7567
* 7251 884
* 7254 260
= 7570 7562
refl 7569
law 7572
subst 7571 884 6816 7159 7573
* 1 260
= 6748 7575
= 675 1
+ 7250 51
+ 7253 51
= 7579 1
+ 51 644
+ 1 7581
+ 5 216
+ 51 8
= 7583 7584
spec 34 1 1312
spec 33 51 7586
spec 7585 644 7587
+ 644 51
+ 1 7589
+ 2574 51
+ 5 7591
= 7592 8
+ 2574 1
+ 1 2574
= 7594 7595
spec 15 644 1312
spec 7596 51 7597
refl 7590
law 7599
subst 7593 7589 7581 7598 7600
+ 7253 1
+ 5 7594
= 7602 7603
spec 22 644 6083
spec 7604 51 7605
subst 7580 7590 7582 7601 7606
subst 7580 7582 7251 7588 7607
s 7250
= 1 7579
+ 7250 0
s 7611
+ 7253 0
s 7613
= 7614 193
add0 7250
law 7616
refl 7612
law 7618
subst 7615 7611 7250 7617 7619
addS 7250 0
law 7621
subst 7580 7612 7609 7620 7622
refl 7578
law 7624
subst 7610 7578 7609 7623 7625
= 675 193
= 238 1
* 2648 1
* 2705 5
= 7630 1
+ 55 749
+ 441 269
= 7633 1
+ 1 749
+ 5 269
= 7636 8
refl 7635
law 7638
subst 7637 749 644 2582 7639
+ 1 269
= 7633 7641
refl 7632
law 7643
subst 7642 55 1 6683 7644
subst 7634 7635 7250 7640 7645
* 2705 1
+ 55 2040
= 7647 7648
spec 6301 112 6302
spec 7649 1 7650
subst 7631 7632 7250 7646 7651
= 238 64
refl 349
law 7654
subst 7653 253 2648 7129 7655
subst 7628 7629 7250 7652 7656
refl 883
law 7658
subst 7627 349 7250 7657 7659
subst 7577 7609 7578 7626 7660
subst 7577 7578 7251 7608 7661
refl 885
law 7663
subst 7576 883 7251 7662 7664
subst 7249 7569 7252 7574 7665
subst 7249 7252 7181 7568 7666
refl 886
law 7668
subst 7248 885 7181 7667 7669
subst 6750 7182 6762 7247 7670
subst 6750 6762 890 7177 7671
gen 7672
gen 7673
gen 7674
gen 7675
mp 895 6747 7676
intro 7677
imp 334 5476
all 7679
imp 7680 89
all 7681
imp 7682 89
imp 204 7683
all 7684
spec 7684 1 1312
spec 92 1 1312
mp 92 7686 7687
intro 7688
imp 361 5476
all 7690
imp 7691 89
all 7692
imp 7693 89
imp 226 7694
imp 7684 7695
all 7696
= 7 0
imp 7698 89
all 7699
imp 7700 89
imp 7701 873
all 7702
imp 7703 89
all 7704
imp 7705 89
imp 97 7706
ind 7684
* 6 112
s 7709
* 7710 1
* 377 0
s 7712
= 7711 7713
imp 7714 89
all 7715
imp 7716 89
imp 7701 7717
all 7718
spec 7704 0 1312
spec 181 1 1312
imp 97 186
imp 459 7722
= 254 17
imp 7724 89
all 7725
imp 7726 89
imp 108 3386
imp 7727 7728
all 7729
spec 125 193 1312
spec 7730 0 7731
spec 7723 1 7732
mp 7701 7733 1312
spec 97 1 1312
mp 97 7734 7735
mp 180 7721 7736
intro 7737
dne 7738
intro 7739
gen 7740
mp 7719 7720 7741
intro 7742
intro 7743
mp 7707 7708 7744
spec 5412 5 5413
mp 102 7746 5415
mp 226 7747 1312
mp 204 1312 7748
= 7 230
imp 7750 89
all 7751
imp 7752 89
* 4889 17
s 7754
= 5486 7755
imp 7756 89
all 7757
imp 7758 89
imp 7753 7759
all 7760
imp 7761 89
all 7762
imp 7763 89
* 829 5
= 7765 5704
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
all 7770
= 113 112
imp 7772 89
all 7773
imp 7774 89
* 935 5
= 7776 5716
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
all 7781
imp 7782 89
imp 298 7783
imp 5642 7784
imp 4887 7785
imp 4880 7786
imp 4430 4937
imp 220 7788
all 7789
* 1012 5
s 5742
= 7791 7792
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
imp 226 7799
imp 5018 7800
imp 7790 7801
imp 4933 7802
all 7803
= 216 545
imp 7805 89
all 7806
imp 7807 89
= 59 597
imp 7809 89
all 7810
imp 7811 89
imp 817 7812
imp 220 7813
all 7814
* 1044 5
* 4119 1
s 7817
= 7816 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 226 7825
imp 739 7826
imp 7815 7827
imp 7808 7828
all 7829
all 7830
spec 845 112 1312
spec 7831 17 7832
spec 7804 17 7833
spec 7787 5 7834
mp 813 7835 1312
mp 824 7836 1312
spec 92 17 1312
mp 7775 7837 7838
mp 1066 7839 1312
= 7 233
imp 7841 89
all 7842
imp 7843 89
* 5847 17
s 7845
= 5879 7846
imp 7847 89
all 7848
imp 7849 89
imp 7844 7850
all 7851
imp 7852 89
all 7853
imp 7854 89
= 7 540
imp 7856 89
all 7857
imp 7858 89
* 5161 1
* 5192 17
s 7861
= 7860 7862
imp 7863 89
all 7864
imp 7865 89
imp 7859 7866
all 7867
imp 7868 89
all 7869
imp 7870 89
* 127 7846
+ 7872 17
* 5847 7873
s 7874
= 5879 7875
imp 7876 89
all 7877
imp 7878 89
imp 7844 7879
all 7880
* 17 5704
+ 7882 1
spec 7869 7883 1312
* 1044 1
= 7885 5
imp 7886 89
all 7887
imp 7888 89
s 5956
* 5540 7890
* 112 7890
+ 7892 5
* 4889 7893
s 7894
= 1 7875
* 5847 1
s 7897
* 127 7898
+ 7899 1
* 5847 7900
s 7901
* 5849 7898
= 7902 7903
* 5192 1
s 7905
* 5 7906
+ 7907 1
* 5192 7908
s 7909
* 5192 5
s 7911
* 7912 7906
= 7910 7913
all 7914
spec 856 4889 1312
spec 7915 112 7916
spec 7904 5 7917
refl 7895
law 7919
subst 7896 7895 7891 7918 7920
= 1 127
imp 7922 89
* 5849 7846
= 5879 7924
imp 7925 89
all 7926
imp 7927 89
* 5192 232
s 7929
= 7885 7930
imp 7931 89
all 7932
imp 7933 89
* 7930 5
= 7885 7935
imp 7936 89
all 7937
imp 7938 89
imp 7934 7939
= 5799 17
imp 7941 89
all 7942
imp 7943 89
= 5799 69
imp 7945 89
all 7946
imp 7947 89
imp 7944 7948
all 7949
* 193 460
s 7951
spec 760 7952 1312
spec 7950 5540 7953
spec 7940 7890 7954
= 7860 7930
imp 7956 89
all 7957
imp 7958 89
imp 5876 7959
spec 7960 1 1312
spec 210 1 1312
spec 209 127 7962
spec 763 1 1312
spec 762 127 7964
mp 7844 7965 1312
mp 4270 7963 7966
mp 7923 7967 1312
mp 268 7961 7968
mp 5883 7955 7969
mp 7928 1312 7970
intro 7971
* 5192 112
s 7973
* 7930 7974
= 7860 7975
imp 7976 89
all 7977
imp 7978 89
subst 2228 1 127 1312 2248
* 540 597
s 7981
* 7982 1
= 7983 5
imp 7984 89
all 7985
imp 7986 89
* 7890 5540
= 1 7924
* 5849 1
* 1 5849
= 7990 7991
spec 66 5540 1312
spec 7992 7890 7993
refl 7891
law 7995
subst 7989 7891 7988 7994 7996
* 4089 1
= 7998 7846
imp 7999 89
all 8000
imp 8001 89
= 7983 7974
imp 8003 89
all 8004
imp 8005 89
* 7974 5
= 7983 8007
imp 8008 89
all 8009
imp 8010 89
imp 8006 8011
* 1859 1049
s 8013
* 8014 1
= 8015 17
imp 8016 89
all 8017
imp 8018 89
= 8015 69
imp 8020 89
all 8021
imp 8022 89
imp 8019 8023
all 8024
spec 760 4060 1312
spec 8025 7890 8026
spec 8012 5540 8027
* 4060 17
= 8029 7890
spec 8000 17 1312
mp 8030 8031 1312
intro 8032
mp 8002 8028 8033
subst 7987 7988 7891 7997 8034
subst 7979 127 1 7980 8035
mp 7928 1312 8036
intro 8037
mp 7923 7972 8038
intro 8039
dne 8040
subst 7889 7891 7895 7921 8041
intro 8042
gen 8043
mp 7881 7884 8044
intro 8045
mp 7871 1312 8046
intro 8047
gen 8048
mp 7768 1312 8049
intro 8050
dne 8051
mp 7855 1312 8052
intro 8053
gen 8054
mp 7771 7840 8055
intro 8056
dne 8057
mp 7764 1312 8058
intro 8059
gen 8060
mp 7682 7749 8061
intro 8062
dne 8063
intro 8064
intro 8065
gen 8066
mp 7697 7745 8067
mp 7685 7689 8068
intro 8069
intro 8070
gen 8071
gen 8072
mp 882 7678 8073
intro 8074
s 148
* 17 8076
+ 8077 5
* 112 8078
s 8079
= 8080 1
* 17 17
* 5 8082
* 1 8083
* 1 17
+ 8085 6774
+ 8084 8086
+ 51 8087
s 299
* 8089 8076
= 1 8090
= 8090 1
+ 51 6774
+ 51 8085
* 8093 8094
+ 51 6752
+ 51 1989
* 8096 8097
= 8098 1
+ 8084 6774
+ 8094 8100
* 5 6755
+ 8102 6752
+ 8097 8103
= 8104 1
+ 8085 8100
+ 51 8106
+ 1989 8103
+ 51 8108
= 8109 216
+ 8102 1
+ 1989 8111
+ 1989 1
+ 8102 8113
= 8112 8114
+ 1991 8
+ 1991 1
+ 5 8117
= 8116 8118
all 8119
spec 34 8085 1312
spec 8120 8084 8121
spec 8115 6774 8122
refl 8107
law 8124
subst 8110 8106 8087 8123 8125
+ 8097 1
+ 51 8113
= 8127 8128
+ 6297 1
= 8130 7584
all 8131
spec 23 51 1312
spec 8132 8085 8133
spec 8129 8100 8134
subst 8105 8107 8088 8126 8135
* 51 8094
* 6774 8094
+ 8137 8138
* 51 8097
* 6752 8097
+ 8140 8141
= 8142 1
+ 8094 8138
+ 8097 8141
= 8145 8127
= 8141 1
+ 6774 8084
+ 6752 1
+ 1 6752
= 8149 8150
spec 15 6774 1312
spec 8151 8084 8152
* 6774 8085
+ 7059 8154
* 6752 51
* 6752 1989
+ 8156 8157
= 8158 1
+ 6774 8154
+ 6752 8157
= 8161 8149
= 8157 1
* 1 8082
* 5 8164
* 5 6754
* 17 8166
= 8167 1
* 64 8082
spec 7068 8082 7069
* 59 8082
* 69 6754
* 1 6754
= 8172 8173
= 70 8085
spec 66 5 1312
spec 8175 1 8176
refl 8171
law 8178
subst 8174 59 64 8177 8179
= 1 8172
spec 2010 1 2011
spec 84 8082 8182
subst 8181 8171 8165 8183 8179
subst 8168 8171 8169 8180 8184
subst 8168 8169 8084 8170 8185
* 17 8085
* 5 8187
* 112 1989
* 17 8189
= 8190 70
= 8189 1
* 8085 17
* 1989 1
* 5 749
= 8194 8195
spec 85 17 2578
spec 8196 17 8197
* 70 17
* 148 112
= 8200 644
= 749 644
spec 66 17 1312
spec 8202 1 8203
refl 8199
law 8205
subst 8201 70 8085 8204 8206
= 1 8200
spec 6998 1 6999
spec 2009 17 8209
subst 8208 8199 8187 8210 8206
subst 8192 8199 8193 8207 8211
subst 8192 8193 8164 8198 8212
refl 8188
law 8214
subst 8191 8187 8164 8213 8215
* 17 749
= 7086 8217
spec 2010 17 2011
spec 8218 8085 8219
subst 8163 8188 8165 8216 8220
subst 8163 8165 8084 8186 8221
refl 8160
law 8223
subst 8162 8154 8084 8222 8224
+ 1 8157
= 8158 8226
spec 53 6774 1312
refl 8155
law 8229
subst 8227 7059 6774 8228 8230
subst 8159 8160 8148 8225 8231
* 6752 216
+ 8156 7086
= 8233 8234
* 6776 8
* 6776 5
+ 8237 6995
= 8236 8238
all 8239
spec 74 6774 1312
spec 8240 51 8241
spec 8235 8085 8242
subst 8147 8155 8148 8232 8243
subst 8147 8148 8100 8153 8244
refl 8144
law 8246
subst 8146 8138 8100 8245 8247
+ 1 8141
= 8142 8249
= 8140 1
* 51 51
* 51 8085
+ 8252 8253
* 51 1989
+ 8252 8255
= 8256 1
+ 51 8253
+ 51 8255
= 8259 216
spec 56 8085 1312
refl 8258
law 8262
subst 8260 8253 8085 8261 8263
+ 1 8255
= 8256 8265
spec 56 51 1312
refl 8254
law 8268
subst 8266 8252 51 8267 8269
subst 8257 8258 8094 8264 8270
* 51 216
+ 8252 55
= 8272 8273
spec 7553 51 7554
spec 8274 8085 8275
subst 8251 8254 8094 8271 8276
refl 8139
law 8278
subst 8250 8137 8094 8277 8279
subst 8143 8144 8101 8248 8280
* 8096 1
+ 55 7086
= 8282 8283
spec 6301 6774 6302
spec 8284 8094 8285
subst 8099 8139 8101 8281 8286
subst 8099 8101 8088 8136 8287
* 8093 847
* 8096 8076
= 8290 8282
= 8076 1
+ 8085 51
+ 1 1989
= 8113 8294
spec 15 8085 1312
spec 8295 51 8296
s 8085
+ 1989 51
= 1 8299
= 8299 1
+ 8085 0
s 8302
+ 1989 0
s 8304
= 8305 193
add0 8085
law 8307
refl 8303
law 8309
subst 8306 8302 8085 8308 8310
addS 8085 0
law 8312
subst 8301 8303 8298 8311 8313
refl 8293
law 8315
subst 8300 8293 8298 8314 8316
= 8076 193
refl 847
law 8319
subst 8318 70 8085 8204 8320
subst 8292 8298 8293 8317 8321
subst 8292 8293 8094 8297 8322
refl 8289
law 8324
subst 8291 847 8094 8323 8325
* 1 8076
= 8090 8327
= 8089 1
+ 6774 51
spec 8151 51 8152
s 6774
+ 6752 51
= 1 8333
= 8333 1
+ 6774 0
s 8336
+ 6752 0
s 8338
= 8339 193
add0 6774
law 8341
refl 8337
law 8343
subst 8340 8336 6774 8342 8344
addS 6774 0
law 8346
subst 8335 8337 8332 8345 8347
refl 8330
law 8349
subst 8334 8330 8332 8348 8350
= 8089 193
spec 8202 5 8203
refl 852
law 8354
subst 8352 69 6774 8353 8355
subst 8329 8332 8330 8351 8356
subst 8329 8330 8093 8331 8357
refl 853
law 8359
subst 8328 852 8093 8358 8360
subst 8092 8289 8095 8326 8361
subst 8092 8095 8088 8288 8362
subst 8091 853 8088 8363 8360
+ 8087 51
+ 1989 6752
+ 8102 8366
+ 8367 51
= 8368 1
+ 51 8086
+ 8084 8370
+ 8102 216
+ 51 8111
= 8372 8373
* 17 6779
+ 8375 8
+ 8375 1
+ 5 8377
= 8376 8378
all 8379
spec 34 8084 1312
spec 8380 51 8381
spec 8374 8086 8382
+ 8086 51
+ 8084 8384
+ 8366 51
+ 8102 8386
= 8387 8111
= 8386 1
+ 8085 8093
+ 1989 216
= 8391 8128
spec 8120 51 8121
spec 8392 6774 8393
+ 8085 8330
+ 1989 8333
= 8396 8113
refl 8395
law 8398
subst 8397 8330 8093 8331 8399
+ 8366 1
+ 1989 8149
= 8401 8402
+ 1991 5
+ 8404 1
= 8405 8116
all 8406
spec 23 8085 1312
spec 8407 6774 8408
spec 8403 51 8409
subst 8389 8395 8390 8400 8410
subst 8389 8390 8370 8394 8411
refl 8385
law 8413
subst 8388 8384 8370 8412 8414
+ 8367 1
+ 8102 8401
= 8416 8417
+ 8375 5
+ 8419 1
= 8420 8376
all 8421
spec 23 8084 1312
spec 8422 8086 8423
spec 8418 51 8424
subst 8369 8385 8371 8415 8425
subst 8369 8371 8088 8383 8426
s 8087
= 1 8368
+ 8087 0
s 8430
+ 8367 0
s 8432
= 8433 193
add0 8087
law 8435
refl 8431
law 8437
subst 8434 8430 8087 8436 8438
addS 8087 0
law 8440
subst 8369 8431 8428 8439 8441
refl 8365
law 8443
subst 8429 8365 8428 8442 8444
= 8080 193
= 8079 1
* 1 6774
+ 8448 5
+ 1 8449
* 17 8450
* 5 6752
+ 8452 17
+ 5 8453
* 112 8454
= 8455 1
* 17 8449
+ 70 8457
* 112 8453
+ 148 8459
= 8460 1
+ 8085 8457
+ 1989 8459
= 8463 8113
= 8459 1
* 17 8448
+ 8466 69
* 112 8452
+ 8468 299
= 8469 1
+ 8084 69
+ 8102 299
= 8472 8111
refl 8471
law 8474
subst 8473 69 6774 8353 8475
+ 1 299
= 8469 8477
= 8468 1
* 17 6774
* 1 8480
* 5 7448
= 8482 59
= 7448 1
* 6774 17
spec 8218 17 8219
* 69 17
= 7454 644
refl 8487
law 8489
subst 8488 69 6774 8353 8490
= 1 7454
* 299 1
* 112 70
= 8493 8494
spec 6998 5 6999
spec 8495 17 8496
subst 8492 8487 8480 8497 8490
subst 8484 8487 8485 8491 8498
subst 8484 8485 8083 8486 8499
refl 8481
law 8501
subst 8483 8480 8083 8500 8502
* 8085 6774
spec 8196 6774 8197
* 70 6774
* 148 6752
= 8507 6753
refl 8506
law 8509
subst 8508 70 8085 8204 8510
= 1 8507
spec 2009 6774 8209
subst 8512 8506 8466 8513 8510
subst 8479 8506 8504 8511 8514
subst 8479 8504 8481 8505 8515
subst 8479 8481 8084 8503 8516
refl 8467
law 8518
subst 8478 8466 8084 8517 8519
subst 8470 8471 8100 8476 8520
+ 8452 1
* 112 8522
+ 8468 749
= 8523 8524
spec 6968 8448 6969
spec 8525 5 8526
subst 8465 8467 8100 8521 8527
refl 8462
law 8529
subst 8464 8457 8100 8528 8530
+ 1 8459
= 8460 8532
refl 8458
law 8534
subst 8533 70 8085 8204 8535
subst 8461 8462 8106 8531 8536
spec 6968 1 6969
spec 6151 8449 8538
subst 8456 8458 8106 8537 8539
subst 8456 8106 8087 8123 8540
= 8079 749
= 8078 1
+ 8449 1
+ 8453 5
= 8545 1
+ 8448 13
+ 8452 8
+ 5 8522
= 8548 8549
* 17 6776
+ 8551 8
+ 8551 1
+ 5 8553
= 8552 8554
all 8555
spec 34 8448 1312
spec 8556 1 8557
spec 8550 5 8558
+ 8448 8
+ 8452 18
= 8561 8522
refl 8560
law 8563
subst 8562 8 13 6339 8564
+ 8453 1
+ 8452 25
= 8566 8567
+ 8551 5
+ 8569 1
= 8570 8552
all 8571
spec 23 8448 1312
spec 8572 5 8573
spec 8568 1 8574
subst 8546 8560 8547 8565 8575
subst 8546 8547 8450 8559 8576
= 8078 13
= 8077 1
* 5 8094
* 17 8097
= 8581 1
+ 5 8448
spec 5449 8448 5450
* 5 8085
+ 6135 8585
* 17 1989
+ 6138 8587
= 8588 1
+ 5 8585
+ 17 8587
= 8591 25
= 8587 1
* 64 17
spec 7068 17 7069
* 59 17
* 69 112
= 8597 644
refl 8596
law 8599
subst 8598 59 64 8177 8600
= 1 8597
spec 84 17 8182
subst 8602 8596 8585 8603 8600
subst 8593 8596 8594 8601 8604
subst 8593 8594 8448 8595 8605
refl 8590
law 8607
subst 8592 8585 8448 8606 8608
+ 1 8587
= 8588 8610
refl 8586
law 8612
subst 8611 6135 5 2250 8613
subst 8589 8590 8583 8609 8614
spec 6167 8085 6168
subst 8582 8586 8583 8615 8616
subst 8582 8583 8449 8584 8617
= 8077 70
refl 848
law 8620
subst 8619 847 8094 8323 8621
subst 8579 8580 8449 8618 8622
refl 849
law 8624
subst 8578 848 8449 8623 8625
subst 8543 8544 8450 8577 8626
refl 850
law 8628
subst 8542 849 8450 8627 8629
subst 8447 8451 8087 8541 8630
refl 851
law 8632
subst 8446 850 8087 8631 8633
subst 8081 8428 8365 8445 8634
subst 8081 8365 8088 8427 8635
subst 8081 8088 853 8364 8636
gen 8637
gen 8638
gen 8639
mp 857 8075 8640
intro 8641
* 3401 5
* 4060 1
s 8644
= 8643 8645
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
= 58 232
imp 8653 89
all 8654
spec 4886 193 1312
spec 515 1 1312
mp 515 8656 8657
= 113 127
imp 8659 89
all 8660
imp 8661 89
imp 981 186
imp 4721 8663
spec 7730 17 7731
spec 8664 112 8665
+ 193 5
= 8667 17
spec 332 5 1312
+ 6 17
= 8670 1
+ 51 13
+ 168 5
= 1 8673
= 8673 1
+ 2646 5
= 8676 1
+ 51 18
= 8678 216
refl 7584
law 8680
subst 8679 8 13 6339 8681
+ 2646 1
+ 51 25
= 8683 8684
spec 8132 5 8133
spec 8685 1 8686
subst 8677 7584 8672 8682 8687
= 8673 13
= 168 1
+ 5 51
spec 5449 51 5450
= 1 2675
= 2675 1
+ 5 0
s 8695
= 2683 193
add0 5
law 8698
refl 8696
law 8700
subst 8697 8695 5 8699 8701
addS 5 0
law 8703
subst 8694 8696 6 8702 8704
refl 8691
law 8706
subst 8693 8691 6 8705 8707
subst 8690 8691 6297 8692 8708
refl 7
law 8710
subst 8689 6 6297 8709 8711
subst 8675 8130 8672 8688 8712
subst 8674 7 8672 8713 8711
+ 216 5
spec 8132 1 8133
spec 8131 5 8716
= 8670 42
= 6 1
+ 1 51
spec 15 1 1312
spec 14 51 8721
= 1 8691
= 8691 1
s 2050
= 8696 193
add0 1
law 8727
refl 8725
law 8729
subst 8726 2050 1 8728 8730
addS 1 0
law 8732
subst 8724 8725 193 8731 8733
refl 8720
law 8735
subst 8723 8720 193 8734 8736
subst 8719 8720 216 8722 8737
refl 8667
law 8739
subst 8718 193 216 8738 8740
subst 8671 8715 8672 8717 8741
subst 8671 8672 7 8714 8742
subst 8671 7 17 1312 8743
mp 8668 8669 8744
intro 8745
mp 334 8666 8746
mp 8662 8747 1312
mp 298 8658 8748
* 5040 5
s 7998
= 8750 8751
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
* 3401 1
* 3400 3400
* 3400 8760
s 8761
= 8759 8762
imp 8763 89
all 8764
= 216 3400
imp 8766 89
all 8767
imp 8768 89
spec 801 825 1312
= 216 238
imp 8771 89
all 8772
imp 8773 89
imp 220 8774
imp 5650 8775
spec 666 168 1312
spec 8776 232 8777
mp 5646 8778 5681
mp 4933 8779 1312
mp 8769 8770 8780
* 233 597
s 8782
* 8783 5
s 7983
= 8784 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
* 230 17
* 230 5039
* 8793 8794
+ 8795 5
* 5040 8796
= 8797 8751
imp 8798 89
all 8799
imp 8800 89
* 253 3400
* 1689 8802
+ 8803 1
spec 8790 8804 1312
* 3401 8804
* 4060 8803
s 8807
= 8806 8808
spec 8799 8803 1312
= 8797 1
* 3401 8803
+ 8812 8759
* 5040 8795
+ 8814 8750
= 8815 1
+ 8812 8762
* 5039 5039
* 5039 8818
s 8819
+ 8814 8820
= 8821 1
* 934 8803
s 8823
+ 8812 8824
* 3973 8795
s 8826
+ 8814 8827
= 8828 1
+ 3401 934
* 8830 8803
s 8831
+ 5040 3973
* 8833 8795
s 8834
* 1 8795
s 8836
= 8835 8837
= 1 4089
= 4089 1
+ 253 168
* 8841 460
s 8842
+ 230 253
* 8844 545
s 8845
= 8846 1
+ 3400 934
s 8848
= 1 8833
+ 5040 1
+ 5039 1
s 8852
= 8851 8853
spec 11 3400 1312
spec 8854 934 8855
refl 8830
law 8857
subst 8850 8830 8849 8856 8858
= 8846 193
* 8844 1
+ 241 349
= 8861 8862
+ 233 5
* 8864 1
* 233 1
+ 8866 59
= 8865 8867
all 8868
spec 80 253 1312
spec 8869 168 8870
spec 8863 460 8871
refl 8843
law 8873
subst 8860 8842 8848 8872 8874
subst 8847 8849 8830 8859 8875
s 2470
= 4089 8877
+ 253 17
s 8879
= 1 8844
addS 253 17
law 8882
refl 8841
law 8884
subst 8881 8841 8880 8883 8885
= 233 193
+ 230 112
= 1 8888
refl 8879
law 8890
subst 8889 8879 127 1312 8891
refl 230
law 8893
subst 8887 127 8879 8892 8894
subst 6308 8880 8841 8886 8895
refl 4060
law 8897
subst 8878 230 8841 8896 8898
subst 8840 8843 8830 8876 8899
subst 8839 4060 8830 8900 8898
refl 8832
law 8902
subst 8838 8830 4060 8901 8903
+ 8812 8823
s 8905
+ 8814 8826
s 8907
= 8908 193
= 1 8834
* 8833 1
* 5040 1
* 3973 1
+ 8912 8913
= 8911 8914
+ 8783 5
* 8916 1
* 8783 1
+ 8918 59
= 8917 8919
all 8920
spec 80 3401 1312
spec 8921 934 8922
spec 8915 8803 8923
refl 8831
law 8925
subst 8910 8831 8905 8924 8926
refl 8906
law 8928
subst 8909 8905 8831 8927 8929
addS 8812 8823
law 8931
subst 8829 8906 8832 8930 8932
subst 8829 8832 8808 8904 8933
+ 8814 193
= 8821 8935
= 1 8826
= 8826 1
* 168 1689
* 460 8802
* 8939 8940
* 545 8794
* 1 8942
= 8943 8819
* 253 8793
= 1 8945
= 8945 1
* 168 5
* 253 8948
* 253 17
* 230 8950
= 8951 241
refl 8949
law 8953
subst 8952 8948 460 1312 8954
+ 8452 1989
+ 6774 8956
+ 5 8957
= 1 8951
= 8951 1
+ 5 6774
* 2648 8961
* 2705 6757
= 8963 1
+ 8961 8956
+ 6757 1
+ 17 8149
= 8966 8967
spec 6040 6774 6041
spec 8968 8956 8969
* 51 8961
* 112 8961
+ 8971 8972
* 51 6757
* 127 6757
+ 8974 8975
= 8976 1
+ 8961 8972
+ 6757 8975
= 8979 8966
= 8975 1
+ 1989 8452
+ 1 1991
= 8117 8983
spec 15 1989 1312
spec 8984 8452 8985
* 112 6774
+ 148 8987
* 127 6752
+ 146 8989
= 8990 1
+ 1989 8987
+ 1991 8989
= 8993 8117
= 8989 1
* 5 299
* 17 259
= 8997 70
refl 8996
law 8999
subst 8998 299 6752 7155 9000
* 1989 17
* 1991 1
* 17 2040
= 9003 9004
spec 2010 112 2011
spec 9005 17 9006
* 148 17
* 146 112
= 9009 644
refl 9008
law 9011
subst 9010 148 1989 2043 9012
= 1 9009
* 146 1
* 127 70
= 9015 9016
spec 2594 5 2595
spec 9017 17 9018
subst 9014 9008 8987 9019 9012
subst 8995 9008 9002 9013 9020
subst 8995 9002 8996 9007 9021
subst 8995 8996 8452 9001 9022
refl 8992
law 9024
subst 8994 8987 8452 9023 9025
+ 1 8989
= 8990 9027
refl 8988
law 9029
subst 9028 148 1989 2043 9030
subst 8991 8992 8982 9026 9031
* 127 25
+ 146 2040
= 9033 9034
* 232 8
+ 2590 6294
= 9036 9037
all 9038
spec 74 112 1312
spec 9039 5 9040
spec 9035 6774 9041
subst 8981 8988 8982 9032 9042
subst 8981 8982 8956 8986 9043
refl 8978
law 9045
subst 8980 8972 8956 9044 9046
+ 1 8975
= 8976 9048
= 8974 1
* 51 6774
+ 441 9051
+ 3295 7528
= 9053 1
+ 5 9051
+ 17 7528
= 9056 25
spec 56 6774 1312
refl 9055
law 9059
subst 9057 9051 6774 9058 9060
+ 1 7528
= 9053 9062
refl 9052
law 9064
subst 9063 441 5 7542 9065
subst 9054 9055 8961 9061 9066
spec 7549 6774 7555
subst 9050 9052 8961 9067 9068
refl 8973
law 9070
subst 9049 8971 8961 9069 9071
subst 8977 8978 8965 9047 9072
spec 7649 8961 7650
subst 8964 8973 8965 9073 9074
subst 8964 8965 8958 8970 9075
* 2648 8948
* 2705 8950
= 9078 7647
= 8950 1
* 2646 5
* 2648 17
= 9082 1
+ 441 69
+ 3295 299
= 9085 1
+ 5 69
+ 17 299
= 9088 25
refl 9087
law 9090
subst 9089 69 6774 8353 9091
= 9085 8477
refl 9084
law 9094
subst 9093 441 5 7542 9095
subst 9086 9087 8961 9092 9096
= 7629 7632
spec 6301 17 6302
spec 9098 5 9099
subst 9083 9084 8961 9097 9100
= 8950 8085
refl 8948
law 9103
subst 9102 168 2646 2695 9104
subst 9080 9081 8961 9101 9105
refl 9077
law 9107
subst 9079 8948 8961 9106 9108
* 1 8950
= 8951 9110
subst 9111 253 2648 7129 8954
subst 8960 9077 8962 9109 9112
subst 8960 8962 8958 9076 9113
subst 8959 8949 8958 9114 8954
+ 5 1989
* 2646 9116
+ 17 1991
* 2648 9118
= 9119 1
+ 6774 8452
+ 9116 9121
+ 6752 8551
+ 9118 9123
= 9124 1
+ 1989 9121
+ 5 9126
+ 1991 9123
+ 17 9128
= 9129 25
= 9128 1
+ 6774 8982
+ 1991 8551
+ 6752 9133
= 9134 8149
refl 9132
law 9136
subst 9135 8982 8956 8986 9137
+ 1991 8149
+ 6752 8117
= 9139 9140
+ 1084 8
+ 1084 1
+ 5 9143
= 9142 9144
all 9145
spec 34 1989 1312
spec 9146 6774 9147
spec 9141 8452 9148
subst 9131 9132 8957 9138 9149
refl 9127
law 9151
subst 9130 9126 8957 9150 9152
+ 9118 1
+ 17 8117
= 9154 9155
spec 6040 1989 6041
spec 9156 9121 9157
subst 9125 9127 8958 9153 9158
* 51 9116
* 17 9116
+ 9160 9161
* 51 9118
* 112 9118
+ 9163 9164
= 9165 1
+ 9116 9161
+ 9118 9164
= 9168 9154
= 9164 1
+ 69 8587
* 112 1991
+ 299 9172
= 9173 1
+ 6774 8587
+ 6752 9172
= 9176 8149
= 9172 1
* 6774 112
spec 8218 112 8219
* 299 127
= 9181 2018
refl 8597
law 9183
subst 9182 69 6774 8353 9184
= 1 9181
spec 8495 112 8496
subst 9186 8597 8587 9187 9184
subst 9178 8597 9179 9185 9188
subst 9178 9179 8452 9180 9189
refl 9175
law 9191
subst 9177 8587 8452 9190 9192
+ 1 9172
= 9173 9194
refl 9171
law 9196
subst 9195 69 6774 8353 9197
subst 9174 9175 9121 9193 9198
* 112 25
+ 299 749
= 9200 9201
spec 6968 5 6969
spec 9202 1989 9203
subst 9170 9171 9121 9199 9204
refl 9167
law 9206
subst 9169 9161 9121 9205 9207
+ 1 9164
= 9165 9209
= 9163 1
+ 441 8255
* 51 1991
+ 3295 9213
= 9214 1
+ 5 8255
+ 17 9213
= 9217 25
spec 56 1989 1312
refl 9216
law 9220
subst 9218 8255 1989 9219 9221
+ 1 9213
= 9214 9223
refl 9212
law 9225
subst 9224 441 5 7542 9226
subst 9215 9216 9116 9222 9227
spec 7549 1989 7555
subst 9211 9212 9116 9228 9229
refl 9162
law 9231
subst 9210 9160 9116 9230 9232
subst 9166 9167 9122 9208 9233
spec 9098 9116 9099
subst 9120 9162 9122 9234 9235
subst 9120 9122 8958 9159 9236
* 2646 1689
* 2648 8793
= 9239 7629
= 8793 1
* 2648 5
* 2705 17
= 9243 1
+ 441 148
+ 3295 146
= 9246 1
+ 5 148
+ 17 146
= 9249 25
refl 9248
law 9251
subst 9250 148 1989 2043 9252
+ 1 146
= 9246 9254
refl 9245
law 9256
subst 9255 441 5 7542 9257
subst 9247 9248 9116 9253 9258
spec 7649 5 7650
subst 9244 9245 9116 9259 9260
= 8793 8085
refl 1689
law 9263
subst 9262 253 2648 7129 9264
subst 9241 9242 9116 9261 9265
refl 9238
law 9267
subst 9240 1689 9116 9266 9268
* 1 8793
= 8945 9270
refl 8939
law 9272
subst 9271 168 2646 2695 9273
subst 8947 9238 9117 9269 9274
subst 8947 9117 8958 9237 9275
subst 8947 8958 8949 9115 9276
subst 8947 8949 3400 8955 9277
subst 8946 8939 3400 9278 9273
* 5039 1
= 9280 8819
= 1 8942
= 8942 1
* 460 253
* 9284 3400
* 545 230
* 9286 5039
* 1 5039
= 9287 9288
* 545 1
= 9290 2470
spec 66 460 1312
spec 9291 253 9292
refl 9285
law 9294
subst 9289 9284 3400 9293 9295
= 1 9287
* 9286 1
* 545 241
= 9298 9299
* 597 5
* 9301 1
* 597 59
= 9302 9303
all 9304
spec 86 460 1312
spec 9305 253 9306
spec 9300 3400 9307
subst 9297 9285 8940 9308 9295
subst 9283 9285 8760 9296 9309
refl 8940
law 9311
subst 9282 8940 8760 9310 9312
refl 8761
law 9314
subst 9281 8760 8940 9313 9315
subst 8944 3400 8939 9279 9316
* 8793 1
* 3973 9318
* 8945 9290
= 9319 9320
* 4019 59
* 238 1455
= 9322 9323
all 9324
* 233 17
* 9326 59
* 617 70
= 9327 9328
all 9329
all 9330
spec 808 168 1312
spec 9331 460 9332
spec 9325 1689 9333
spec 9321 8802 9334
subst 8938 8941 8761 9317 9335
refl 8823
law 9337
subst 8937 8823 8761 9336 9338
refl 8817
law 9340
subst 8936 8761 8823 9339 9341
subst 8822 8825 8808 8934 9342
+ 8814 1
= 8815 9344
refl 8813
law 9346
subst 9345 8759 8762 1312 9347
subst 8816 8817 8808 9343 9348
+ 8795 1
* 5040 9350
+ 8814 8912
= 9351 9352
* 8783 8
+ 8784 8918
= 9354 9355
all 9356
spec 74 3401 1312
spec 9357 8803 9358
spec 9353 1 9359
subst 8811 8813 8808 9349 9360
mp 8809 8810 9361
intro 9362
mp 8801 8805 9363
intro 9364
mp 8792 1312 9365
intro 9366
gen 9367
mp 8765 8781 9368
intro 9369
dne 9370
mp 8758 1312 9371
intro 9372
gen 9373
mp 8655 8749 9374
intro 9375
dne 9376
mp 8652 1312 9377
intro 9378
gen 9379
mp 225 1312 9380
intro 9381
dne 9382
intro 9383
intro 9384
intro 9385
intro 9386
gen 9387
gen 9388
gen 9389
gen 9390
mp 846 8642 9391
intro 9392
* 259 69
= 9394 1
* 112 83
* 112 69
* 127 9397
= 9398 1
* 112 7067
* 146 148
= 1 9401
spec 9017 70 9018
refl 804
law 9404
subst 9402 804 9400 9403 9405
= 9398 2040
= 9397 1
* 17 148
= 1 9409
= 9409 1
= 9409 70
refl 7067
law 9413
subst 9412 70 8085 8204 9414
subst 9411 8585 8448 8606 9415
subst 9410 7067 8448 9416 9414
* 17 64
= 8987 1
* 1 69
= 8996 59
refl 9420
law 9422
subst 9421 69 6774 8353 9423
* 8085 5
spec 8196 5 8197
* 70 5
= 9008 8085
refl 9427
law 9429
subst 9428 70 8085 8204 9430
= 1 9008
spec 2009 5 8209
subst 9432 9427 9418 9433 9430
subst 9419 9427 9425 9431 9434
subst 9419 9425 9420 9426 9435
subst 9419 9420 8448 9424 9436
= 9397 749
refl 83
law 9439
subst 9438 59 64 8177 9440
subst 9408 9418 8448 9437 9441
subst 9408 8448 7067 9417 9442
refl 9396
law 9444
subst 9407 83 7067 9443 9445
subst 9399 9400 804 9406 9446
spec 7463 59 7464
subst 9395 9396 804 9447 9448
gen 9449
gen 9450
gen 9451
gen 9452
mp 809 9393 9453
intro 9454
spec 221 1 1312
mp 220 9456 1312
* 168 1
* 17 8082
s 9459
= 9458 9460
imp 9461 89
all 9462
imp 9463 89
s 59
* 6 9465
= 9466 796
spec 9462 9465 1312
s 64
* 193 9469
* 1 1
* 1 9471
s 9472
= 9470 9473
subst 2563 5 193 1312 2565
* 6 5
s 9476
* 3648 9477
= 9478 1
+ 9471 9472
+ 9471 9480
+ 9471 9481
+ 1 9482
+ 1 9483
+ 1 9484
+ 51 9485
+ 51 9486
* 193 193
* 193 9488
s 9489
* 6 6
* 6 9491
s 9492
= 1 9493
= 9493 1
+ 9486 51
+ 794 795
+ 794 9497
+ 794 9498
+ 5 9499
+ 5 9500
+ 5 9501
+ 51 9502
+ 9503 51
= 9504 1
+ 9485 51
+ 51 9506
+ 9502 51
+ 51 9508
= 9509 216
= 9508 1
+ 51 9484
+ 1 9512
spec 7585 9484 7587
+ 9484 51
+ 1 9515
+ 9501 51
+ 5 9517
= 9518 8
= 9517 1
+ 51 9483
+ 1 9521
spec 7585 9483 7587
+ 9483 51
+ 1 9524
+ 9500 51
+ 5 9526
= 9527 8
= 9526 1
+ 51 9482
+ 1 9530
spec 7585 9482 7587
+ 9482 51
+ 1 9533
+ 9499 51
+ 5 9535
= 9536 8
= 9535 1
+ 51 9481
+ 9471 9539
+ 794 216
+ 794 1
+ 51 9542
= 9541 9543
+ 8082 8
+ 8082 1
+ 5 9546
= 9545 9547
all 9548
spec 34 9471 1312
spec 9549 51 9550
spec 9544 9481 9551
+ 9481 51
+ 9471 9553
+ 9498 51
+ 794 9555
= 9556 9542
= 9555 1
+ 51 9480
+ 9471 9559
spec 9544 9480 9551
+ 9480 51
+ 9471 9562
+ 9497 51
+ 794 9564
= 9565 9542
= 9564 1
+ 51 9472
+ 9471 9568
spec 9544 9472 9551
+ 9472 51
+ 9471 9571
+ 795 51
+ 794 9573
= 9574 9542
+ 795 1
+ 1 795
= 9576 9577
spec 15 9472 1312
spec 9578 51 9579
refl 9572
law 9581
subst 9575 9571 9568 9580 9582
+ 9497 1
+ 794 9576
= 9584 9585
+ 8082 5
+ 9587 1
= 9588 9545
all 9589
spec 23 9471 1312
spec 9590 9472 9591
spec 9586 51 9592
subst 9567 9572 9569 9583 9593
subst 9567 9569 9559 9570 9594
refl 9563
law 9596
subst 9566 9562 9559 9595 9597
+ 9498 1
+ 794 9584
= 9599 9600
spec 9590 9480 9591
spec 9601 51 9602
subst 9558 9563 9560 9598 9603
subst 9558 9560 9539 9561 9604
refl 9554
law 9606
subst 9557 9553 9539 9605 9607
+ 9499 1
+ 794 9599
= 9609 9610
spec 9590 9481 9591
spec 9611 51 9612
subst 9538 9554 9540 9608 9613
subst 9538 9540 9530 9552 9614
refl 9534
law 9616
subst 9537 9533 9530 9615 9617
+ 9500 1
+ 5 9609
= 9619 9620
spec 22 9482 6083
spec 9621 51 9622
subst 9529 9534 9531 9618 9623
subst 9529 9531 9521 9532 9624
refl 9525
law 9626
subst 9528 9524 9521 9625 9627
+ 9501 1
+ 5 9619
= 9629 9630
spec 22 9483 6083
spec 9631 51 9632
subst 9520 9525 9522 9628 9633
subst 9520 9522 9512 9523 9634
refl 9516
law 9636
subst 9519 9515 9512 9635 9637
+ 9502 1
+ 5 9629
= 9639 9640
spec 22 9484 6083
spec 9641 51 9642
subst 9511 9516 9513 9638 9643
subst 9511 9513 9486 9514 9644
refl 9507
law 9646
subst 9510 9506 9486 9645 9647
+ 9503 1
+ 51 9639
= 9649 9650
spec 8132 9485 8133
spec 9651 51 9652
subst 9505 9507 9487 9648 9653
s 9486
= 1 9504
+ 9486 0
s 9657
+ 9503 0
s 9659
= 9660 193
add0 9486
law 9662
refl 9658
law 9664
subst 9661 9657 9486 9663 9665
addS 9486 0
law 9667
subst 9505 9658 9655 9666 9668
refl 9496
law 9670
subst 9656 9496 9655 9669 9671
= 9493 193
= 9492 1
+ 1 9471
+ 1 9675
+ 51 9676
* 216 9677
+ 5 794
+ 5 9679
+ 51 9680
* 6297 9681
= 9682 1
+ 1 9481
+ 9677 9684
+ 5 9498
+ 9681 9686
= 9687 1
+ 9676 9684
+ 51 9689
+ 9680 9686
+ 51 9691
= 9692 216
= 9691 1
+ 9675 9684
+ 1 9695
+ 9679 9686
+ 5 9697
= 9698 8
= 9697 1
+ 9471 9684
+ 1 9701
+ 794 9686
+ 5 9703
= 9704 8
+ 794 8
+ 5 9542
= 9706 9707
spec 9549 1 9550
spec 9708 9481 9709
refl 9702
law 9711
subst 9705 9701 9483 9710 9712
+ 9679 1
= 9714 9707
spec 22 9471 6083
spec 9715 9684 9716
subst 9700 9702 9484 9713 9717
refl 9696
law 9719
subst 9699 9695 9484 9718 9720
+ 9680 1
+ 5 9714
= 9722 9723
spec 22 9675 6083
spec 9724 9684 9725
subst 9694 9696 9485 9721 9726
refl 9690
law 9728
subst 9693 9689 9485 9727 9729
+ 9681 1
+ 51 9722
= 9731 9732
spec 8132 9676 8133
spec 9733 9684 9734
subst 9688 9690 9486 9730 9735
* 51 9677
* 1 9677
+ 9737 9738
* 51 9681
* 5 9681
+ 9740 9741
= 9742 1
+ 9677 9738
+ 9681 9741
= 9745 9731
= 9741 1
* 1 9676
+ 52 9748
* 5 9680
+ 6135 9750
= 9751 1
+ 1 9748
+ 5 9750
= 9754 8
= 9750 1
* 1 9675
+ 9471 9757
* 5 9679
+ 794 9759
= 9760 9542
* 5 8
+ 794 59
= 9762 9763
spec 73 1 6188
spec 9764 9471 9765
refl 9758
law 9767
subst 9761 9757 9480 9766 9768
spec 9764 9675 9765
subst 9756 9758 9481 9769 9770
refl 9753
law 9772
subst 9755 9748 9481 9771 9773
+ 1 9750
= 9751 9775
refl 9749
law 9777
subst 9776 52 1 6196 9778
subst 9752 9753 9684 9774 9779
spec 6203 9676 6204
subst 9747 9749 9684 9780 9781
refl 9744
law 9783
subst 9746 9738 9684 9782 9784
+ 1 9741
= 9742 9786
= 9740 1
* 51 9676
+ 8252 9789
* 51 9680
+ 8252 9791
= 9792 1
+ 51 9789
+ 51 9791
= 9795 216
= 9791 1
* 51 9675
+ 55 9798
* 51 9679
+ 441 9800
= 9801 1
+ 1 9798
+ 5 9800
= 9804 8
= 9800 1
* 51 9471
+ 55 9807
* 51 794
+ 441 9809
= 9810 1
+ 1 9807
+ 5 9809
= 9813 8
spec 56 9471 1312
refl 9812
law 9816
subst 9814 9807 9471 9815 9817
+ 1 9809
= 9810 9819
refl 9808
law 9821
subst 9820 55 1 6683 9822
subst 9811 9812 9675 9818 9823
spec 7553 1 7554
spec 7552 9471 9825
subst 9806 9808 9675 9824 9826
refl 9803
law 9828
subst 9805 9798 9675 9827 9829
+ 1 9800
= 9801 9831
refl 9799
law 9833
subst 9832 55 1 6683 9834
subst 9802 9803 9676 9830 9835
spec 7552 9675 9825
subst 9797 9799 9676 9836 9837
refl 9794
law 9839
subst 9796 9789 9676 9838 9840
+ 1 9791
= 9792 9842
refl 9790
law 9844
subst 9843 8252 51 8267 9845
subst 9793 9794 9677 9841 9846
spec 8274 9676 8275
subst 9788 9790 9677 9847 9848
refl 9739
law 9850
subst 9787 9737 9677 9849 9851
subst 9743 9744 9685 9785 9852
spec 6301 1 6302
spec 6300 9677 9854
subst 9683 9739 9685 9853 9855
subst 9683 9685 9486 9736 9856
* 216 9488
* 6297 9491
= 9859 6298
= 9491 1
* 216 216
* 6297 6297
= 9863 1
+ 216 9675
spec 8131 9675 8716
* 1 216
+ 8272 9867
* 51 6297
* 5 6297
+ 9869 9870
= 9871 1
+ 216 9867
+ 6297 9870
= 9874 8130
= 9870 1
+ 52 9471
+ 6135 794
+ 1 794
= 9878 9879
refl 9877
law 9881
subst 9880 52 1 6196 9882
spec 6203 1 6204
subst 9876 9877 9675 9883 9884
refl 9873
law 9886
subst 9875 9867 9675 9885 9887
+ 1 9870
= 9871 9889
= 9869 1
+ 8252 441
= 9892 1
+ 51 55
+ 51 441
= 9895 216
refl 9894
law 9897
subst 9896 55 1 6683 9898
+ 1 441
= 9892 9900
refl 8273
law 9902
subst 9901 8252 51 8267 9903
subst 9893 9894 216 9899 9904
spec 8274 1 8275
subst 9891 8273 216 9905 9906
refl 9868
law 9908
subst 9890 8272 216 9907 9909
subst 9872 9873 9865 9888 9910
spec 6300 216 9854
subst 9864 9868 9865 9911 9912
subst 9864 9865 9677 9866 9913
* 216 193
* 6297 6
= 9916 6298
refl 9915
law 9918
subst 9917 193 216 8738 9919
* 1 6
= 9491 9921
refl 9488
law 9923
subst 9922 193 216 8738 9924
subst 9861 9915 9862 9920 9925
subst 9861 9862 9677 9914 9926
refl 9858
law 9928
subst 9860 9488 9677 9927 9929
* 1 9491
= 9492 9931
refl 9489
law 9933
subst 9932 193 216 8738 9934
subst 9674 9858 9678 9930 9935
subst 9674 9678 9486 9857 9936
refl 9490
law 9938
subst 9673 9489 9486 9937 9939
subst 9495 9655 9496 9672 9940
subst 9495 9496 9487 9654 9941
subst 9494 9490 9487 9942 9939
+ 51 216
+ 51 9675
* 9944 9945
+ 51 6297
+ 51 9679
* 9947 9948
= 9949 1
+ 1 9684
+ 51 9951
+ 9945 9952
+ 5 9686
+ 51 9954
+ 9948 9955
= 9956 1
+ 9675 9952
+ 51 9958
+ 9679 9955
+ 51 9960
= 9961 216
= 9960 1
+ 9471 9952
+ 1 9964
+ 794 9955
+ 5 9966
= 9967 8
= 9966 1
+ 9471 9951
+ 51 9970
+ 794 9954
+ 51 9972
= 9973 216
= 9972 1
spec 9708 9684 9709
subst 9975 9702 9484 9713 9976
refl 9971
law 9978
subst 9974 9970 9484 9977 9979
spec 9544 9951 9551
subst 9969 9971 9512 9980 9981
refl 9965
law 9983
subst 9968 9964 9512 9982 9984
spec 9715 9952 9716
subst 9963 9965 9513 9985 9986
subst 9963 9513 9486 9514 9987
refl 9959
law 9989
subst 9962 9958 9486 9988 9990
+ 9948 1
+ 51 9714
= 9992 9993
spec 8132 9675 8133
spec 9994 9952 9995
subst 9957 9959 9487 9991 9996
* 51 9945
* 216 9945
+ 9998 9999
* 51 9948
* 6297 9948
+ 10001 10002
= 10003 1
+ 9945 9999
+ 9948 10002
= 10006 9992
= 10002 1
+ 1 9480
+ 9945 10009
+ 5 9497
+ 9948 10011
= 10012 1
+ 9675 10009
+ 51 10014
+ 9679 10011
+ 51 10016
= 10017 216
= 10016 1
+ 9471 10009
+ 1 10020
+ 794 10011
+ 5 10022
= 10023 8
spec 9708 9480 9709
refl 10021
law 10026
subst 10024 10020 9684 10025 10027
spec 9715 10009 9716
subst 10019 10021 9951 10028 10029
refl 10015
law 10031
subst 10018 10014 9951 10030 10032
spec 9994 10009 9995
subst 10013 10015 9952 10033 10034
* 1 9945
+ 9998 10036
* 5 9948
+ 10001 10038
= 10039 1
+ 9945 10036
+ 9948 10038
= 10042 9992
= 10038 1
+ 52 9757
+ 6135 9759
= 10046 1
+ 1 9757
+ 5 9759
= 10049 8
refl 10048
law 10051
subst 10050 9757 9480 9766 10052
+ 1 9759
= 10046 10054
refl 10045
law 10056
subst 10055 52 1 6196 10057
subst 10047 10048 10009 10053 10058
spec 6203 9675 6204
subst 10044 10045 10009 10059 10060
refl 10041
law 10062
subst 10043 10036 10009 10061 10063
+ 1 10038
= 10039 10065
= 10001 1
+ 8252 9798
+ 8252 9800
= 10069 1
+ 51 9798
+ 51 9800
= 10072 216
refl 10071
law 10074
subst 10073 9798 9675 9827 10075
= 10069 9831
refl 10068
law 10078
subst 10077 8252 51 8267 10079
subst 10070 10071 9945 10076 10080
spec 8274 9675 8275
subst 10067 10068 9945 10081 10082
refl 10037
law 10084
subst 10066 9998 9945 10083 10085
subst 10040 10041 10010 10064 10086
spec 6300 9945 9854
subst 10008 10037 10010 10087 10088
subst 10008 10010 9952 10035 10089
refl 10005
law 10091
subst 10007 9999 9952 10090 10092
+ 1 10002
= 10003 10094
refl 10000
law 10096
subst 10095 9998 9945 10083 10097
subst 10004 10005 9953 10093 10098
* 9947 1
+ 55 6298
= 10100 10101
spec 6301 216 6302
spec 10102 9945 10103
subst 9950 10000 9953 10099 10104
subst 9950 9953 9487 9997 10105
* 193 1
s 10107
* 9944 10108
* 9947 9477
= 10110 10100
= 9477 1
+ 9675 51
+ 9679 51
= 10114 1
+ 51 9471
+ 1 10116
spec 7585 9471 7587
+ 9471 51
+ 1 10119
+ 794 51
+ 5 10121
= 10122 8
= 9542 9879
spec 15 9471 1312
spec 10124 51 10125
refl 10120
law 10127
subst 10123 10119 10116 10126 10128
spec 9715 51 9716
subst 10115 10120 10117 10129 10130
subst 10115 10117 9945 10118 10131
s 9675
= 1 10114
+ 9675 0
s 10135
+ 9679 0
s 10137
= 10138 193
add0 9675
law 10140
refl 10136
law 10142
subst 10139 10135 9675 10141 10143
addS 9675 0
law 10145
subst 10115 10136 10133 10144 10146
refl 10113
law 10148
subst 10134 10113 10133 10147 10149
= 9477 193
= 9476 1
* 216 1
* 6297 5
= 10154 1
+ 55 9471
+ 441 794
= 10157 9879
refl 10156
law 10159
subst 10158 55 1 6683 10160
spec 6300 1 9854
subst 10155 10156 9675 10161 10162
= 9476 64
refl 10107
law 10165
subst 10164 193 216 8738 10166
subst 10152 10153 9675 10163 10167
refl 10108
law 10169
subst 10151 10107 9675 10168 10170
subst 10112 10133 10113 10150 10171
subst 10112 10113 9945 10132 10172
refl 10109
law 10174
subst 10111 10108 9945 10173 10175
* 1 9477
= 9478 10177
s 193
= 3648 1
+ 216 51
+ 6297 51
= 10182 1
+ 51 8720
+ 51 8691
= 10185 216
refl 10184
law 10187
subst 10186 8720 216 8722 10188
spec 8131 51 8716
subst 10183 10184 9944 10189 10190
s 216
= 1 10182
+ 216 0
s 10194
+ 6297 0
s 10196
= 10197 193
add0 216
law 10199
refl 10195
law 10201
subst 10198 10194 216 10200 10202
addS 216 0
law 10204
subst 10183 10195 10192 10203 10205
refl 10181
law 10207
subst 10193 10181 10192 10206 10208
= 3648 193
refl 10179
law 10211
subst 10210 193 216 8738 10212
subst 10180 10192 10181 10209 10213
subst 10180 10181 9944 10191 10214
* 10179 10108
refl 10216
law 10217
subst 10178 10179 9944 10215 10218
subst 9479 10109 9946 10176 10219
subst 9479 9946 9487 10106 10220
subst 9479 9487 9490 9943 10221
subst 9474 193 5 9475 10222
mp 9467 9468 10223
intro 10224
mp 9464 1312 10225
intro 10226
gen 10227
mp 196 9457 10228
intro 10229
dne 10230
intro 10231
gen 10232
mp 802 9455 10233
intro 10234
= 8 253
imp 10236 89
all 10237
imp 10238 89
imp 10239 779
imp 220 10240
all 10241
imp 10242 783
imp 10243 89
imp 10244 89
imp 220 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 791 10250
all 10251
= 8 0
imp 10253 89
all 10254
imp 10255 89
imp 10256 779
imp 220 10257
all 10258
imp 10259 200
imp 10260 89
imp 10261 89
imp 220 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
ind 791
= 59 168
imp 10269 89
all 10270
imp 10271 89
imp 10256 10272
imp 220 10273
all 10274
imp 102 89
imp 10275 10276
imp 10277 89
imp 10278 89
imp 515 10279
imp 10280 89
spec 10265 193 1312
mp 515 1312 8657
= 216 0
imp 10284 89
all 10285
imp 10286 89
spec 181 0 1312
imp 108 220
imp 659 10289
all 10290
spec 125 51 1312
spec 10291 1 10292
spec 10290 0 10293
mp 220 10294 1312
mp 10256 10295 1312
mp 10287 10288 10296
intro 10297
dne 10298
intro 10299
intro 10300
gen 10301
mp 10275 1312 10302
mp 102 10303 5415
intro 10304
mp 10278 10283 10305
intro 10306
mp 10281 10282 10307
intro 10308
mp 10267 10268 10309
= 8 230
imp 10311 89
all 10312
imp 10313 89
imp 10314 779
imp 220 10315
all 10316
imp 981 89
imp 10317 10318
imp 10319 89
imp 10320 89
imp 220 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
* 5 168
= 216 10327
imp 10328 89
all 10329
imp 10330 89
* 17 253
= 59 10332
imp 10333 89
all 10334
imp 10335 89
imp 10239 10336
imp 220 10337
all 10338
= 113 10327
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
imp 10339 10344
imp 10345 89
imp 10346 89
imp 10331 10347
imp 10348 89
spec 10324 9921 1312
= 216 168
imp 10351 89
all 10352
imp 10353 89
spec 666 1 1312
spec 665 6 10355
mp 220 10356 1312
spec 515 5 1312
mp 10354 10357 10358
mp 10331 1312 10359
= 1 168
imp 10361 89
= 70 112
imp 10363 89
all 10364
imp 10365 89
= 70 148
imp 10367 89
all 10368
imp 10369 89
imp 10366 10370
spec 760 1 1312
spec 759 5 10372
spec 10371 168 10373
imp 817 861
imp 220 10375
spec 10376 1 1312
mp 220 10377 1312
spec 762 17 7964
spec 209 168 7962
mp 10239 10380 1312
mp 10362 10381 1312
mp 361 10379 10382
mp 775 10378 10383
mp 779 10374 10384
mp 10336 1312 10385
intro 10386
= 64 10327
spec 10334 5 1312
= 8085 10332
subst 2228 1 168 1312 2248
* 1 253
= 349 10392
spec 66 168 1312
spec 10393 5 10394
subst 10390 168 1 10391 10395
mp 10388 10389 10396
intro 10397
mp 10336 1312 10398
intro 10399
mp 10362 10387 10400
intro 10401
dne 10402
intro 10403
intro 10404
gen 10405
mp 10339 1312 10406
= 8 10327
imp 10408 89
all 10409
imp 10410 89
spec 4539 1 4540
spec 5591 9921 10412
mp 121 10413 1312
spec 770 1 1312
spec 769 6 10415
mp 10354 10416 10358
mp 10411 10414 10417
mp 10343 10407 10418
intro 10419
mp 10346 10360 10420
intro 10421
mp 10349 10350 10422
intro 10423
intro 10424
mp 121 1312 1312
intro 10426
intro 10427
mp 784 1312 10428
intro 10429
dne 10430
mp 121 10425 10431
intro 10432
mp 782 1312 1312
intro 10434
intro 10435
mp 784 1312 10436
intro 10437
dne 10438
mp 782 10433 10439
intro 10440
mp 785 1312 1312
intro 10442
intro 10443
mp 787 1312 10444
intro 10445
dne 10446
mp 785 10441 10447
intro 10448
mp 787 1312 4699
intro 10450
dne 10451
mp 220 10449 10452
intro 10453
mp 788 10454 1312
mp 10326 1312 10455
intro 10456
gen 10457
mp 790 1312 10458
intro 10459
dne 10460
intro 10461
gen 10462
mp 10252 10310 10463
gen 10464
mp 793 10235 10465
intro 10466
+ 6138 1
= 10468 69
imp 10469 89
all 10470
imp 10471 89
= 25 6138
imp 10473 89
all 10474
imp 10475 89
= 113 6955
imp 10477 89
all 10478
imp 10479 89
+ 6955 1
= 10481 5
imp 10482 89
all 10483
imp 10484 89
imp 10485 121
imp 10480 10486
spec 5592 6135 5593
spec 10487 59 10488
= 5 6135
imp 276 121
spec 110 5 1312
spec 10491 6135 10492
= 1 6138
refl 6135
law 10495
subst 10494 6135 5 2250 10496
mp 10490 10493 10497
mp 10476 10489 10498
= 10481 148
imp 10500 89
all 10501
imp 10502 89
imp 220 10503
imp 7775 10504
= 147 269
imp 10506 89
all 10507
imp 10508 89
imp 108 10509
imp 5642 10510
all 10511
= 2654 112
imp 10513 89
all 10514
imp 10515 89
* 232 17
+ 10517 1
= 10518 148
imp 10519 89
all 10520
imp 10521 89
imp 108 10522
imp 10516 10523
all 10524
all 10525
spec 157 5 1312
spec 10526 5 10527
spec 10512 51 10528
spec 10505 1 10529
mp 4734 10530 4736
mp 220 10531 1312
mp 10472 10499 10532
intro 10533
gen 10534
gen 10535
mp 771 10467 10536
intro 10537
+ 2675 1
= 10539 8691
imp 10540 89
all 10541
imp 10542 89
= 2730 18
imp 10544 89
all 10545
imp 10546 89
imp 10547 5589
all 10548
spec 166 5 1312
spec 10549 1 10550
spec 164 51 10551
= 169 8691
imp 10553 89
all 10554
imp 10555 89
= 10539 168
imp 10557 89
all 10558
imp 10559 89
+ 2680 1
= 10561 253
imp 10562 89
all 10563
imp 10564 89
= 10561 5
imp 10566 89
all 10567
imp 10568 89
imp 3386 10569
imp 10565 10570
+ 2717 1
= 10572 17
imp 10573 89
all 10574
imp 10575 89
= 10572 5
imp 10577 89
all 10578
imp 10579 89
imp 108 10580
imp 10576 10581
all 10582
spec 125 8691 1312
spec 10583 6 10584
spec 10571 8720 10585
= 8691 6
imp 8694 10569
spec 110 8691 1312
spec 10588 6 10589
refl 6
law 10591
subst 10361 6 6297 8709 10592
subst 8694 6297 6 10593 8692
mp 10587 10590 10594
mp 10560 10586 10595
= 7 8691
imp 10597 89
all 10598
imp 10599 89
= 254 168
imp 10601 89
all 10602
imp 10603 89
imp 186 3386
imp 10604 10605
spec 4797 193 4798
spec 10606 8720 10607
mp 173 10608 1312
= 193 8720
imp 8719 186
spec 110 193 1312
spec 10611 8720 10612
subst 8723 8720 216 8722 8736
subst 8719 216 8720 10614 8738
mp 10610 10613 10615
mp 10600 10609 10616
mp 10556 10596 10617
mp 10543 10552 10618
intro 10619
gen 10620
gen 10621
mp 764 10538 10622
intro 10623
= 2040 299
imp 10625 89
all 10626
imp 10627 89
* 112 64
= 10629 69
spec 10626 64 1312
* 127 6774
= 10632 1
* 749 5
* 269 17
= 10635 8085
refl 10634
law 10637
subst 10636 749 17 1312 10638
= 1 10635
spec 2589 5 2596
subst 10640 10634 10629 10641 10638
subst 10633 10634 69 10639 10642
mp 10630 10631 10643
intro 10644
mp 10628 1312 10645
intro 10646
gen 10647
mp 752 1312 10648
intro 10649
dne 10650
intro 10651
gen 10652
gen 10653
gen 10654
mp 761 10624 10655
intro 10656
mp 740 1312 1312
intro 10658
intro 10659
mp 743 1312 10660
intro 10661
dne 10662
mp 739 10663 1312
intro 10664
intro 10665
gen 10666
gen 10667
gen 10668
mp 748 10657 10669
intro 10670
= 231 2341
imp 10672 89
all 10673
imp 10674 89
+ 2346 127
= 17 10676
imp 10677 89
all 10678
imp 10679 89
imp 10680 89
imp 10675 10681
imp 10682 89
imp 10683 89
imp 2995 10684
imp 10685 89
imp 10686 89
imp 455 10687
imp 10688 89
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
all 10693
imp 10694 89
imp 2995 2355
imp 10696 89
imp 10697 89
imp 455 10698
imp 10699 89
imp 10700 89
all 10701
imp 10702 89
imp 10703 89
all 10704
imp 10705 89
imp 10706 104
imp 10695 10707
all 10708
all 10709
imp 733 10710
all 10711
imp 459 561
all 10713
all 10714
= 231 442
imp 10716 89
all 10717
imp 10718 89
+ 447 127
= 17 10720
imp 10721 89
all 10722
imp 10723 89
imp 10724 89
imp 10719 10725
imp 10726 89
imp 10727 89
imp 10715 10728
imp 10729 89
imp 10730 89
imp 455 10731
imp 10732 89
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 10715 496
imp 10740 89
imp 10741 89
imp 455 10742
imp 10743 89
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 104
imp 10739 10751
all 10752
all 10753
ind 733
imp 2146 508
spec 510 17 1312
spec 10756 1 10757
mp 10750 10758 1312
subst 2228 1 51 10759 2248
spec 10756 5 10757
mp 10739 10761 1312
subst 276 51 1 10760 10762
intro 10763
intro 10764
gen 10765
gen 10766
mp 10754 10755 10767
imp 2370 1130
all 10769
all 10770
imp 10771 2405
imp 10772 89
imp 10773 89
imp 455 10774
imp 10775 89
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
all 10780
imp 10781 89
= 17 2018
imp 10783 89
imp 10782 10784
imp 10785 89
imp 10786 89
all 10787
= 254 3035
imp 10789 89
all 10790
imp 10791 89
+ 3040 112
= 17 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10792 10798
imp 10799 89
imp 10800 89
imp 3029 10801
imp 10802 89
imp 10803 89
imp 455 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 1855 2310
all 10813
all 10814
= 254 1861
imp 10816 89
all 10817
imp 10818 89
+ 1866 112
= 17 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10819 10825
imp 10826 89
imp 10827 89
imp 10815 10828
imp 10829 89
imp 10830 89
imp 455 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
all 10837
imp 10838 89
imp 10839 2327
imp 10840 89
imp 10841 89
all 10842
imp 10843 89
imp 10812 10844
imp 544 2310
all 10846
all 10847
imp 10848 581
imp 10849 89
imp 10850 89
imp 455 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 596 2386
all 10860
all 10861
imp 10862 632
imp 10863 89
imp 10864 89
imp 455 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 2419
imp 10874 89
imp 10875 89
all 10876
imp 10877 89
imp 10859 10878
all 10879
spec 654 112 1312
spec 10880 17 10881
spec 10845 5 10882
mp 10695 10883 1312
= 17 2325
imp 10885 89
imp 10839 10886
imp 10887 89
imp 10888 89
all 10889
= 231 3035
imp 10891 89
all 10892
imp 10893 89
+ 3040 127
= 17 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10894 10900
imp 10901 89
imp 10902 89
imp 3029 10903
imp 10904 89
imp 10905 89
imp 455 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
all 10912
imp 10913 89
imp 3101 89
imp 3147 10915
imp 10916 89
imp 10917 89
imp 455 10918
imp 10919 89
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
all 10924
imp 10925 89
imp 1340 2386
all 10927
all 10928
imp 10929 1899
imp 10930 89
imp 10931 89
imp 455 10932
imp 10933 89
imp 10934 89
all 10935
imp 10936 89
imp 10937 89
all 10938
imp 10939 89
imp 10940 2419
imp 10941 89
imp 10942 89
all 10943
imp 10944 89
imp 10926 10945
spec 2479 112 2480
spec 10946 5 10947
mp 10914 10948 1312
= 112 17
= 5985 1
mp 10885 1312 1312
intro 10952
intro 10953
mp 10887 1312 10954
intro 10955
dne 10956
subst 1457 17 2325 10957 1980
= 5985 2417
= 231 1861
imp 10960 89
all 10961
imp 10962 89
+ 1866 127
= 17 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
imp 10971 89
imp 10815 10972
imp 10973 89
imp 10974 89
imp 455 10975
imp 10976 89
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
all 10981
imp 10982 89
= 1498 1362
imp 10984 89
all 10985
imp 10986 89
+ 1367 232
= 17 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 10987 10993
imp 10994 89
imp 10995 89
imp 10929 10996
imp 10997 89
imp 10998 89
imp 455 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 10940 276
imp 11007 11008
imp 1391 2455
all 11010
all 11011
= 231 1397
imp 11013 89
all 11014
imp 11015 89
+ 1402 127
= 17 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11024 89
imp 11012 11025
imp 11026 89
imp 11027 89
imp 455 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
imp 11033 89
all 11034
imp 11035 89
imp 11012 1411
imp 11037 89
imp 11038 89
imp 455 11039
imp 11040 89
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
all 11045
imp 11046 89
imp 11047 104
imp 11036 11048
all 11049
spec 11050 5 1312
spec 11009 1 11051
= 112 5967
imp 11053 89
imp 10983 11054
mp 10983 1312 1312
intro 11056
intro 11057
mp 11055 1312 11058
intro 11059
dne 11060
mp 10983 11052 11061
mp 10839 1312 1312
intro 11063
intro 11064
mp 10887 1312 11065
intro 11066
dne 11067
mp 10839 11062 11068
refl 5967
law 11070
subst 10959 5 1 11069 11071
subst 10951 2325 17 10958 11072
mp 11053 1312 1312
intro 11074
intro 11075
mp 11055 1312 11076
intro 11077
dne 11078
subst 5245 5967 17 11073 11079
mp 10950 1312 11080
intro 11081
gen 11082
mp 10890 10949 11083
intro 11084
dne 11085
mp 37 1312 11086
intro 11087
gen 11088
mp 10788 10884 11089
intro 11090
dne 11091
intro 11092
intro 11093
gen 11094
gen 11095
intro 11096
gen 11097
mp 10712 10768 11098
gen 11099
mp 735 10671 11100
intro 11101
imp 592 220
all 11103
imp 702 11104
all 11105
imp 507 220
all 11107
ind 702
imp 10750 508
spec 510 5 1312
spec 11110 1 11111
mp 507 11112 1312
subst 2228 1 51 11113 2248
spec 92 51 1312
subst 220 51 1 11114 11115
intro 11116
gen 11117
mp 11108 11109 11118
= 5 2018
imp 11120 89
imp 10782 11121
imp 11122 89
imp 11123 89
all 11124
imp 11125 89
imp 10706 11126
imp 2331 89
imp 2091 11128
all 11129
spec 654 17 1312
spec 11130 5 11131
spec 11127 1 11132
mp 592 11133 1312
mp 645 1312 1312
intro 11135
intro 11136
mp 647 1312 11137
intro 11138
dne 11139
subst 2563 5 644 11140 2565
spec 665 112 10355
imp 10782 220
spec 11143 1 1312
mp 643 1312 1312
intro 11145
intro 11146
mp 647 1312 11147
intro 11148
dne 11149
mp 643 11144 11150
mp 220 11142 11151
mp 813 11152 1312
subst 220 644 5 11141 11153
mp 659 1312 11154
intro 11155
gen 11156
mp 650 11134 11157
intro 11158
dne 11159
intro 11160
gen 11161
intro 11162
gen 11163
mp 11106 11119 11164
intro 11165
gen 11166
mp 705 11102 11167
intro 11168
+ 8252 1
= 11170 69
imp 11171 89
all 11172
imp 11173 89
= 216 8252
imp 11175 89
all 11176
imp 11177 89
= 11170 5
imp 11179 89
all 11180
imp 11181 89
imp 11182 220
imp 11178 11183
spec 10291 8252 10292
spec 11184 59 11185
= 51 8252
= 51 1
imp 11188 220
spec 110 51 1312
spec 11189 8252 11190
= 1 8252
refl 8252
law 11193
subst 11192 8252 51 8267 11194
mp 11187 11191 11195
mp 11178 11186 11196
= 11170 148
imp 11198 89
all 11199
imp 11200 89
imp 220 11201
imp 294 11202
= 5661 269
imp 11204 89
all 11205
imp 11206 89
imp 108 11207
imp 813 11208
all 11209
spec 5676 5 5677
spec 11210 51 11211
spec 11203 1 11212
mp 659 11213 1312
mp 220 11214 1312
mp 11174 11197 11215
intro 11216
intro 11217
gen 11218
gen 11219
mp 667 11169 11220
intro 11221
imp 10788 89
= 112 2325
imp 11224 89
imp 10839 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
s 9326
= 7 11231
imp 11232 89
all 11233
imp 11234 89
* 1 11231
+ 11236 5
= 112 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11235 11242
imp 11243 89
imp 11244 89
all 11245
imp 3227 89
all 11247
imp 11248 89
all 11249
spec 538 5 1312
spec 11250 1 11251
spec 536 112 11252
= 127 2417
imp 11254 89
imp 10940 11255
imp 11256 89
imp 11257 89
all 11258
imp 11259 89
spec 11258 1 1312
= 127 448
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 446 11266
imp 11267 89
= 460 383
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 381 11273
imp 11274 89
= 460 1122
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 1121 11280
imp 11281 89
imp 11275 11282
imp 2370 11283
all 11284
all 11285
= 169 2391
imp 11287 89
all 11288
imp 11289 89
+ 2396 17
= 127 11291
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
imp 11290 11296
imp 11297 89
imp 11298 89
imp 11286 11299
imp 11300 89
imp 11301 89
imp 11268 11302
imp 11303 89
imp 11304 89
all 11305
imp 11306 89
spec 10837 17 1312
= 440 3296
imp 11309 89
all 11310
imp 11311 89
+ 3301 51
= 112 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11312 11318
imp 11319 89
* 464 127
s 11321
= 600 11322
imp 11323 89
all 11324
imp 11325 89
* 1 11322
+ 11327 598
= 232 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
imp 11326 11333
imp 11334 89
imp 1073 11335
imp 596 11336
all 11337
all 11338
imp 11339 11245
imp 11340 89
imp 11341 89
imp 11320 11342
imp 11343 89
spec 11305 5 1312
mp 11320 1312 1312
= 254 1360
imp 11347 89
all 11348
imp 11349 89
* 3340 232
s 11351
= 1117 11352
imp 11353 89
all 11354
imp 11355 89
* 1 11352
+ 11357 1115
= 460 11358
imp 11359 89
all 11360
imp 11361 89
imp 11362 89
imp 11356 11363
imp 11364 89
imp 4058 11365
imp 11350 11366
* 464 460
s 11368
= 2297 11369
imp 11370 89
all 11371
imp 11372 89
* 1 11369
+ 11374 2295
= 545 11375
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 11373 11380
imp 11381 89
imp 948 11382
imp 3105 11383
all 11384
spec 11385 5 1312
spec 11367 1 11386
= 1731 1859
imp 11388 89
all 11389
imp 11390 89
imp 4306 3386
imp 4578 11392
spec 4797 460 4798
spec 11393 540 11394
mp 596 11395 1312
spec 102 460 1312
mp 11391 11396 11397
mp 2335 11387 11398
mp 1073 11399 1312
intro 11400
intro 11401
gen 11402
gen 11403
mp 11339 1312 11404
mp 11244 11405 1312
intro 11406
mp 11341 11346 11407
intro 11408
mp 11344 11345 11409
intro 11410
mp 11307 11308 11411
intro 11412
mp 10839 1312 11413
* 2339 17
s 11415
= 463 11416
imp 11417 89
all 11418
imp 11419 89
* 1 11416
+ 11421 461
= 112 11422
imp 11423 89
all 11424
imp 11425 89
imp 11426 89
imp 11420 11427
imp 11428 89
= 231 11416
imp 11430 89
all 11431
imp 11432 89
+ 11421 127
= 112 11434
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
imp 11433 11439
imp 11440 89
* 3033 112
s 11442
= 1498 11443
imp 11444 89
all 11445
imp 11446 89
* 1 11443
+ 11448 232
= 127 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11447 11454
imp 11455 89
= 7 11443
imp 11457 89
all 11458
imp 11459 89
+ 11448 5
= 127 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11460 11466
imp 11467 89
imp 11468 5245
imp 11456 11469
* 3086 127
s 11471
= 169 11472
imp 11473 89
all 11474
imp 11475 89
* 1 11472
+ 11477 17
= 232 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
imp 11476 11483
imp 11484 89
= 7 11472
imp 11486 89
all 11487
imp 11488 89
+ 11477 5
= 232 11490
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 11489 11495
imp 11496 89
imp 11497 104
imp 11485 11498
all 11499
imp 4058 104
imp 4046 11501
all 11502
all 11503
= 545 412
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 410 11509
imp 11510 89
= 545 424
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
imp 423 11516
imp 11517 89
imp 11518 104
imp 11511 11519
all 11520
all 11521
all 11522
spec 437 17 1312
spec 11523 5 11524
spec 11504 230 11525
spec 11500 112 11526
spec 11470 2325 11527
mp 11441 11528 1312
= 1498 233
imp 11530 89
all 11531
imp 11532 89
= 1531 540
imp 11534 89
all 11535
imp 11536 89
* 540 112
s 11538
= 7 11539
imp 11540 89
all 11541
imp 11542 89
* 1 11539
+ 11544 5
= 127 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
imp 11543 11550
imp 11551 89
= 548 11443
imp 11553 89
all 11554
imp 11555 89
+ 11448 546
= 127 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11556 11562
imp 11563 89
imp 11552 11564
imp 11537 11565
imp 2335 11336
all 11567
spec 11568 127 1312
spec 11566 1 11569
spec 92 230 1312
mp 11533 11570 11571
mp 11244 11572 1312
mp 11429 11529 11573
mp 11224 11414 11574
intro 11575
mp 11227 11261 11576
intro 11577
mp 11260 1312 11578
intro 11579
gen 11580
mp 11246 11253 11581
intro 11582
dne 11583
intro 11584
mp 580 1312 1312
intro 11586
intro 11587
mp 582 1312 11588
intro 11589
dne 11590
mp 580 11585 11591
intro 11592
mp 564 1312 1312
intro 11594
intro 11595
mp 582 1312 11596
intro 11597
dne 11598
mp 564 11593 11599
intro 11600
mp 583 1312 1312
intro 11602
intro 11603
mp 585 1312 11604
intro 11605
dne 11606
mp 583 11601 11607
intro 11608
mp 585 1312 3948
intro 11610
dne 11611
mp 455 11609 11612
intro 11613
mp 586 11614 1312
mp 11230 1312 11615
intro 11616
gen 11617
mp 588 1312 11618
intro 11619
dne 11620
mp 11223 1312 11621
intro 11622
gen 11623
mp 591 1312 11624
intro 11625
dne 11626
intro 11627
gen 11628
gen 11629
gen 11630
mp 655 11222 11631
intro 11632
imp 399 89
all 11634
+ 896 5
= 11636 17
imp 11637 89
all 11638
imp 11639 89
imp 11640 89
imp 423 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
* 193 5
spec 527 11647 1312
spec 11646 17 11648
imp 431 89
all 11650
imp 11651 89
spec 11650 1 1312
= 11636 232
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 423 11658
imp 11659 89
imp 11660 431
* 826 1
+ 11662 5
= 11663 460
imp 11664 89
all 11665
imp 11666 89
imp 11667 89
imp 3064 11668
imp 11669 89
imp 11670 3073
all 11671
= 392 545
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 381 11677
imp 11678 89
= 545 383
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 381 11684
imp 11685 89
imp 11679 11686
all 11687
all 11688
spec 532 112 1312
spec 11689 17 11690
spec 11672 5 11691
spec 11661 1 11692
mp 399 11693 1312
mp 390 11653 11694
intro 11695
mp 11652 1312 11696
intro 11697
gen 11698
mp 11635 11649 11699
intro 11700
dne 11701
gen 11702
gen 11703
gen 11704
mp 539 11633 11705
intro 11706
mp 381 1312 1312
intro 11708
intro 11709
mp 398 1312 11710
intro 11711
dne 11712
mp 381 1312 11713
mp 396 1312 1312
intro 11715
intro 11716
mp 398 1312 11717
intro 11718
dne 11719
spec 414 1 1312
= 232 1
+ 5526 17
= 11723 42
= 896 411
spec 66 377 1312
spec 11725 1 11726
refl 392
law 11728
subst 11724 391 382 11727 11729
= 1 11723
subst 11731 392 127 1312 11729
subst 11722 392 383 11730 11732
mp 384 11721 11733
intro 11734
mp 416 1312 11735
intro 11736
gen 11737
mp 395 11720 11738
intro 11739
dne 11740
mp 387 11714 11741
intro 11742
intro 11743
gen 11744
gen 11745
gen 11746
gen 11747
mp 533 11707 11748
intro 11749
= 362 168
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 361 11755
imp 11756 89
imp 11757 89
all 11758
imp 11759 89
imp 526 11760
all 11761
= 7 168
imp 11763 89
all 11764
imp 11765 89
+ 9458 5
= 11767 0
imp 11768 89
all 11769
imp 11770 89
imp 11771 89
imp 11766 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
ind 526
+ 58 0
= 11779 0
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
imp 515 11784
imp 11785 89
spec 11775 0 1312
* 193 0
+ 11788 0
= 11789 0
spec 11781 0 1312
* 6 0
+ 11792 0
= 11793 1
mul0 193
law 11795
add0 11788
law 11797
subst 11794 11788 0 11796 11798
mp 11790 11791 11799
intro 11800
mp 11783 10283 11801
intro 11802
mp 11786 11787 11803
intro 11804
mp 11777 11778 11805
+ 241 5
= 11807 253
imp 11808 89
all 11809
imp 11810 89
imp 11811 89
imp 7753 11812
imp 11813 89
imp 11814 89
all 11815
imp 11816 89
mp 520 1312 1312
intro 11818
intro 11819
mp 522 1312 11820
intro 11821
dne 11822
+ 8866 5
= 11824 230
imp 11825 89
all 11826
imp 11827 89
imp 11828 89
imp 7844 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
= 6 253
imp 11835 89
= 3335 230
imp 11837 89
all 11838
imp 11839 89
+ 241 168
= 11841 253
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11840 11846
imp 11847 89
spec 11832 6 1312
imp 8690 89
= 3341 5
imp 11851 89
all 11852
imp 11853 89
imp 11850 11854
imp 3386 11855
spec 210 6 1312
spec 11856 253 11857
mp 4742 11858 1312
mp 11836 11859 1312
mp 11840 1312 11860
+ 349 6
= 11862 168
spec 11843 1 1312
+ 238 168
= 11865 1
s 362
+ 238 17
s 11868
= 11869 193
refl 11867
law 11871
subst 11870 362 17 1312 11872
addS 349 5
law 11874
subst 11866 11867 168 11873 11875
mp 11863 11864 11876
intro 11877
mp 11845 11861 11878
intro 11879
mp 11848 11849 11880
intro 11881
mp 11834 1312 11882
intro 11883
+ 241 0
= 11885 253
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 5650 11890
imp 11891 89
spec 11832 0 1312
spec 515 112 1312
mp 5650 1312 11894
* 253 193
+ 11896 0
= 11897 168
spec 11887 193 1312
* 230 6
+ 11900 0
= 11901 1
+ 349 253
+ 238 230
= 11904 1
+ 64 1
+ 64 168
= 11906 11907
= 1 230
subst 10361 6 253 1312 10592
refl 253
law 11911
subst 11909 253 6 11910 11912
+ 58 6
refl 11914
law 11915
subst 11908 6 253 11913 11916
subst 11905 11862 168 11876 11917
mulS 253 1
law 11919
add0 11896
law 11921
subst 11902 11896 11903 11920 11922
subst 11902 11903 168 11918 11923
mp 11898 11899 11924
intro 11925
mp 11889 11895 11926
intro 11927
mp 11892 11893 11928
intro 11929
mp 11834 1312 11930
intro 11931
mp 11836 11884 11932
intro 11933
dne 11934
mp 11834 1312 11935
intro 11936
gen 11937
mp 519 11823 11938
intro 11939
dne 11940
intro 11941
mp 361 1312 1312
intro 11943
intro 11944
mp 522 1312 11945
intro 11946
dne 11947
mp 361 11942 11948
mp 11817 1312 11949
intro 11950
gen 11951
mp 525 1312 11952
intro 11953
dne 11954
intro 11955
gen 11956
mp 11762 11806 11957
gen 11958
mp 528 11750 11959
intro 11960
imp 97 515
spec 175 0 1312
spec 11962 1 11963
mp 97 11964 7735
gen 11965
mp 516 11961 11966
intro 11967
= 5 51
= 17 51
= 231 3296
imp 11971 89
all 11972
imp 11973 89
+ 3301 127
= 112 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 3309 1585
imp 11982 11983
= 169 3258
imp 11985 89
all 11986
imp 11987 89
+ 3263 17
= 127 11989
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 11988 11994
imp 11995 89
= 7 3258
imp 11997 89
all 11998
imp 11999 89
+ 3263 5
= 127 12001
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
imp 12000 12006
imp 12007 89
imp 12008 104
imp 11996 12009
all 12010
= 460 412
imp 12012 89
all 12013
imp 12014 89
imp 12015 89
imp 410 12016
imp 12017 89
= 460 424
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 423 12023
imp 12024 89
imp 12025 104
imp 12018 12026
all 12027
all 12028
all 12029
spec 437 5 1312
spec 12030 1 12031
spec 435 0 12032
spec 12011 17 12033
spec 11984 51 12034
mp 495 12035 1312
mp 455 12036 1312
intro 12037
mp 495 1312 1312
intro 12039
intro 12040
mp 497 1312 12041
intro 12042
dne 12043
mp 495 12038 12044
intro 12045
mp 483 1312 1312
intro 12047
intro 12048
mp 497 1312 12049
intro 12050
dne 12051
mp 483 12046 12052
intro 12053
mp 498 1312 1312
intro 12055
intro 12056
mp 500 1312 12057
intro 12058
dne 12059
mp 498 12054 12060
intro 12061
mp 500 1312 3948
intro 12063
dne 12064
mp 455 12062 12065
intro 12066
mp 501 12067 1312
mp 11970 1312 12068
intro 12069
gen 12070
mp 503 1312 12071
intro 12072
dne 12073
mp 11969 1312 12074
intro 12075
gen 12076
mp 506 1312 12077
intro 12078
dne 12079
intro 12080
gen 12081
gen 12082
mp 511 11968 12083
intro 12084
+ 896 17
= 12086 232
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 410 12091
imp 12092 89
+ 5703 112
= 12094 460
imp 12095 89
all 12096
imp 12097 89
imp 12098 89
imp 5507 12099
imp 12100 89
= 7 4854
imp 12102 89
all 12103
imp 12104 89
+ 5703 5
= 12106 460
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
imp 12105 12111
imp 12112 89
imp 12113 276
imp 12101 12114
+ 5715 17
= 12116 545
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 4893 12121
imp 12122 89
= 7 4889
imp 12124 89
all 12125
imp 12126 89
+ 5715 5
= 12128 545
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12127 12133
imp 12134 89
imp 12135 104
imp 12123 12136
all 12137
= 350 597
imp 12139 89
all 12140
imp 12141 89
imp 12142 89
imp 348 12143
imp 12144 89
= 362 597
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 361 12150
imp 12151 89
imp 12152 104
imp 12145 12153
all 12154
all 12155
spec 374 127 1312
spec 12156 376 12157
spec 12138 5 12158
spec 12115 1 12159
+ 4859 5
= 460 12161
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 12105 12166
imp 12167 89
imp 12168 12113
+ 5737 5
= 12170 545
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 939 12175
imp 12176 89
imp 948 12177
all 12178
= 597 383
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 381 12184
imp 12185 89
= 392 597
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
imp 381 12191
imp 12192 89
imp 12186 12193
all 12194
all 12195
spec 403 127 1312
spec 12196 112 12197
spec 12179 17 12198
spec 12169 5 12199
mp 419 12200 1312
mp 12093 12160 12201
spec 12169 1 12199
mp 431 12203 1312
mp 11660 12202 12204
intro 12205
intro 12206
gen 12207
gen 12208
gen 12209
gen 12210
gen 12211
mp 438 12085 12212
intro 12213
mp 389 1312 11710
intro 12215
dne 12216
mp 381 1312 12217
spec 12088 1 1312
= 11723 1
subst 12220 383 127 5448 11730
mp 393 12219 12221
intro 12222
mp 12090 1312 12223
intro 12224
gen 12225
mp 386 5438 12226
intro 12227
dne 12228
mp 396 12218 12229
intro 12230
intro 12231
gen 12232
gen 12233
gen 12234
gen 12235
mp 404 12214 12236
intro 12237
imp 243 89
all 12239
= 239 11868
= 6087 2676
= 127 112
imp 12242 12243
= 2655 13
= 232 5
imp 12245 12246
all 12247
spec 46 112 1312
spec 12248 17 12249
spec 12244 238 12250
+ 9326 127
= 12252 1
= 460 1
+ 8866 112
+ 9326 112
= 12255 12256
imp 775 276
imp 121 12258
spec 214 5 1312
spec 12259 1 12260
= 254 233
imp 12262 89
all 12263
imp 12264 89
= 231 540
imp 12266 89
all 12267
imp 12268 89
+ 617 112
= 12270 460
+ 8866 127
= 12272 460
imp 12273 204
imp 12271 12274
imp 12269 12275
= 1498 1859
imp 12277 89
all 12278
imp 12279 89
+ 2390 127
= 12281 545
* 540 1
+ 12283 232
= 12284 545
imp 12285 204
imp 12282 12286
imp 12280 12287
all 12288
= 1531 1360
imp 12290 89
all 12291
imp 12292 89
+ 1860 232
= 12294 597
* 1859 1
+ 12296 17
= 12297 597
imp 12298 204
imp 12295 12299
imp 12293 12300
all 12301
all 12302
= 231 1395
imp 12304 89
all 12305
imp 12306 89
+ 1361 112
= 12308 1049
* 1360 1
+ 12310 17
= 12311 1049
imp 12312 204
imp 12309 12313
imp 12307 12314
all 12315
all 12316
all 12317
= 239 1255
= 242 1255
imp 12320 204
imp 12319 12321
imp 237 12322
all 12323
all 12324
all 12325
all 12326
spec 251 232 1312
spec 12327 127 12328
spec 12318 17 12329
spec 12303 112 12330
spec 12289 1 12331
spec 12276 5 12332
mp 12265 12333 1312
mp 243 12334 1312
mp 240 12335 1312
mp 108 12261 12336
= 1498 540
imp 12338 89
all 12339
imp 12340 89
= 12252 460
= 12255 460
imp 12343 775
imp 12342 12344
imp 12341 12345
= 1531 1859
imp 12347 89
all 12348
imp 12349 89
+ 2390 232
= 12351 545
+ 12283 127
= 12353 545
imp 12354 204
imp 12352 12355
imp 12350 12356
all 12357
= 3696 1360
imp 12359 89
all 12360
imp 12361 89
+ 1860 460
= 12363 597
imp 12364 12299
imp 12362 12365
all 12366
all 12367
spec 12318 112 12329
spec 12368 17 12369
spec 12358 5 12370
spec 12346 1 12371
mp 237 12372 1312
mp 240 12373 1312
mp 243 12374 1312
mp 204 12337 12375
subst 2563 5 1 12376 2565
subst 2228 1 5 12377 2248
refl 11868
law 12379
subst 12257 5 1 12378 12380
= 1 12270
refl 242
law 12383
subst 12382 242 232 1312 12384
subst 12254 242 11868 12381 12385
subst 12253 232 11868 12386 1312
mp 12241 12251 12387
mp 10950 1312 12388
intro 12389
gen 12390
mp 12240 1312 12391
intro 12392
dne 12393
mp 37 1312 12394
intro 12395
gen 12396
mp 353 1312 12397
intro 12398
dne 12399
intro 12400
mp 366 1312 1312
intro 12402
intro 12403
mp 368 1312 12404
intro 12405
dne 12406
mp 366 12401 12407
intro 12408
mp 368 1312 11945
intro 12410
dne 12411
mp 361 12409 12412
intro 12413
mp 369 12414 1312
intro 12415
mp 354 1312 1312
intro 12417
intro 12418
mp 356 1312 12419
intro 12420
dne 12421
mp 354 12416 12422
intro 12423
mp 348 1312 1312
intro 12425
intro 12426
mp 356 1312 12427
intro 12428
dne 12429
mp 348 12424 12430
intro 12431
mp 357 12432 1312
intro 12433
intro 12434
gen 12435
gen 12436
gen 12437
gen 12438
mp 375 12238 12439
intro 12440
= 0 17
= 0 1
imp 12443 89
imp 220 12444
spec 189 0 1312
spec 12445 17 12446
imp 186 220
imp 10354 12448
spec 10291 193 10292
spec 12449 17 12450
mp 515 12451 11965
mp 334 1312 1312
intro 12453
intro 12454
mp 338 1312 12455
intro 12456
dne 12457
mp 334 12452 12458
mp 294 12447 12459
subst 1457 17 0 1312 1980
mp 12442 12460 12461
intro 12462
dne 12463
intro 12464
mp 290 1312 12465
spec 305 1 1312
mp 339 12467 1312
intro 12468
intro 12469
mp 308 12466 12470
intro 12471
intro 12472
gen 12473
gen 12474
gen 12475
gen 12476
mp 344 12441 12477
intro 12478
imp 288 89
mp 308 1312 1312
intro 12481
intro 12482
mp 310 1312 12483
intro 12484
dne 12485
imp 12442 89
= 2 112
imp 12488 89
all 12489
imp 12490 89
imp 12444 220
imp 97 12492
spec 210 0 1312
spec 12493 17 12494
spec 97 17 1312
mp 12491 12495 12496
refl 0
law 12498
subst 191 0 17 1312 12499
mp 288 1312 12500
intro 12501
mp 12487 12497 12502
mp 294 12486 12503
= 147 232
imp 12505 89
imp 268 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 813 12511
imp 12512 89
imp 1254 12513
mp 12512 1312 1312
intro 12515
intro 12516
mp 12514 1312 12517
intro 12518
dne 12519
= 0 112
imp 12521 89
= 2 127
imp 12523 89
all 12524
imp 12525 89
spec 12493 112 12494
spec 97 112 1312
mp 12526 12527 12528
subst 191 0 112 1312 12499
mp 1253 1312 12530
intro 12531
mp 12522 12529 12532
mp 813 12520 12533
imp 10950 187
+ 259 5
= 12536 232
imp 12537 89
imp 933 12538
imp 12539 89
= 254 460
imp 12541 89
all 12542
imp 12543 89
* 232 127
+ 12545 17
= 12546 460
imp 12547 89
imp 12544 12548
imp 12549 89
+ 1153 1
= 12551 460
imp 12552 89
imp 5876 12553
imp 12554 89
imp 12243 277
imp 12556 89
imp 12555 12557
imp 12550 12558
= 231 545
imp 12560 89
all 12561
imp 12562 89
* 460 232
+ 12564 112
= 12565 545
imp 12566 89
imp 12563 12567
imp 12568 89
= 7 545
imp 12570 89
all 12571
imp 12572 89
+ 6604 1
= 12574 545
imp 12575 89
imp 12573 12576
imp 12577 89
imp 1585 89
imp 12246 12579
imp 12580 89
imp 12578 12581
imp 12569 12582
all 12583
* 545 460
+ 12585 17
= 12586 597
imp 12587 89
imp 4578 12588
imp 12589 89
= 7 597
imp 12591 89
all 12592
imp 12593 89
+ 2014 1
= 12595 597
imp 12596 89
imp 12594 12597
imp 12598 89
= 460 5
imp 12600 277
imp 12601 89
imp 12599 12602
imp 12590 12603
all 12604
all 12605
+ 1193 17
= 12607 1049
imp 12608 89
imp 3399 12609
imp 12610 89
= 7 1049
imp 12612 89
all 12613
imp 12614 89
+ 9301 1
= 12616 1049
imp 12617 89
imp 12615 12618
imp 12619 89
imp 12620 279
imp 12611 12621
all 12622
all 12623
all 12624
= 260 1255
imp 12626 89
imp 258 12627
imp 12628 89
= 270 1255
imp 12630 89
imp 268 12631
imp 12632 89
imp 12633 279
imp 12629 12634
all 12635
all 12636
all 12637
all 12638
spec 286 232 1312
spec 12639 127 12640
spec 12625 112 12641
spec 12606 5 12642
spec 12584 17 12643
spec 12559 1 12644
mp 12540 12645 1312
mp 12508 12646 1312
mp 10950 1312 1312
intro 12648
intro 12649
mp 12535 12647 12650
intro 12651
dne 12652
intro 12653
mp 12505 1312 1312
intro 12655
intro 12656
mp 12507 1312 12657
intro 12658
dne 12659
mp 12505 12654 12660
intro 12661
mp 268 1312 1312
intro 12663
intro 12664
mp 12507 1312 12665
intro 12666
dne 12667
mp 268 12662 12668
intro 12669
mp 12508 12670 1312
mp 10950 1312 12671
intro 12672
gen 12673
mp 12510 12534 12674
intro 12675
dne 12676
intro 12677
mp 301 1312 1312
intro 12679
intro 12680
mp 303 1312 12681
intro 12682
dne 12683
mp 301 12678 12684
intro 12685
mp 298 1312 1312
intro 12687
intro 12688
mp 303 1312 12689
intro 12690
dne 12691
mp 298 12686 12692
intro 12693
mp 304 12694 1312
mp 37 1312 12695
intro 12696
gen 12697
mp 306 12504 12698
intro 12699
dne 12700
mp 104 1312 12701
intro 12702
mp 312 1312 1312
intro 12704
intro 12705
mp 323 1312 12706
intro 12707
dne 12708
mp 288 12709 1312
subst 2228 1 0 12710 2248
mp 290 1312 1312
intro 12712
intro 12713
mp 310 1312 12714
intro 12715
dne 12716
mp 288 12717 1312
subst 276 0 1 12711 12718
mp 104 1312 12719
intro 12720
mp 12480 12703 12721
intro 12722
dne 12723
intro 12724
intro 12725
gen 12726
gen 12727
gen 12728
gen 12729
mp 330 12479 12730
intro 12731
= 232 193
imp 12733 89
all 12734
spec 221 127 1312
imp 4794 220
imp 5650 12737
spec 10291 168 10292
spec 12738 127 12739
spec 11962 17 11963
mp 12491 12741 12496
mp 5646 12740 12742
mp 258 1312 1312
intro 12744
intro 12745
mp 263 1312 12746
intro 12747
dne 12748
mp 258 12743 12749
mp 4880 12736 12750
= 127 17
imp 275 89
imp 12752 12753
imp 12754 89
= 231 6
imp 12756 89
all 12757
imp 12758 89
* 193 127
+ 12760 112
= 12761 460
imp 12762 89
imp 12759 12763
imp 12764 89
* 193 17
+ 12766 5
= 12767 460
imp 12768 89
imp 173 12769
imp 12770 89
imp 4430 11722
imp 4277 12772
spec 214 127 1312
spec 12773 17 12774
+ 7709 17
= 12776 545
+ 58 127
= 12778 545
imp 12779 817
imp 12777 12780
imp 10604 12781
= 231 253
imp 12783 89
all 12784
imp 12785 89
+ 8948 112
= 12787 597
+ 9458 232
= 12789 597
imp 12790 204
imp 12788 12791
imp 12786 12792
all 12793
= 1498 230
imp 12795 89
all 12796
imp 12797 89
+ 1689 127
= 12799 1049
= 350 1049
imp 12801 204
imp 12800 12802
imp 12798 12803
all 12804
all 12805
= 239 1283
= 242 1283
imp 12808 204
imp 12807 12809
imp 237 12810
all 12811
all 12812
all 12813
all 12814
spec 251 460 1312
spec 12815 1 12816
spec 12326 5 12817
spec 12806 112 12818
spec 12794 17 12819
spec 12782 127 12820
mp 173 12821 1312
mp 12768 12822 1312
mp 12762 12823 1312
mp 10516 12775 12824
= 1498 168
imp 12826 89
all 12827
imp 12828 89
+ 5468 127
= 12830 545
+ 58 17
= 12832 545
imp 12833 4430
imp 12831 12834
imp 12829 12835
= 1531 253
imp 12837 89
all 12838
imp 12839 89
+ 8948 232
= 12841 597
+ 9458 112
= 12843 597
imp 12844 204
imp 12842 12845
imp 12840 12846
all 12847
= 3696 230
imp 12849 89
all 12850
imp 12851 89
+ 1689 460
= 12853 1049
imp 12854 12802
imp 12852 12855
all 12856
all 12857
spec 12326 112 12817
spec 12858 5 12859
spec 12848 127 12860
spec 12836 17 12861
mp 12759 12862 1312
mp 12762 12863 1312
mp 12768 12864 1312
mp 5583 12825 12865
mp 12752 1312 12866
+ 12760 5
= 12761 12868
= 6087 42
imp 12870 12752
spec 12248 5 12249
spec 12871 12760 12872
= 12830 1
= 12776 12832
subst 5445 127 17 12866 5447
refl 12767
law 12877
subst 12875 17 127 12876 12878
= 1 12776
subst 12880 12767 460 1312 12878
subst 1716 12767 12868 12879 12881
subst 12874 460 12868 12882 1312
mp 12869 12873 12883
mp 275 12867 12884
intro 12885
intro 12886
mp 12768 1312 1312
intro 12888
intro 12889
mp 12770 1312 12890
intro 12891
dne 12892
mp 12768 12887 12893
intro 12894
mp 173 1312 1312
intro 12896
intro 12897
mp 12770 1312 12898
intro 12899
dne 12900
mp 173 12895 12901
intro 12902
+ 644 17
= 12904 545
imp 12905 89
imp 3386 12906
imp 12907 89
subst 12908 232 193 1312 1312
mp 12771 12903 12909
intro 12910
mp 12762 1312 1312
intro 12912
intro 12913
mp 12764 1312 12914
intro 12915
dne 12916
mp 12762 12911 12917
intro 12918
mp 12759 1312 1312
intro 12920
intro 12921
mp 12764 1312 12922
intro 12923
dne 12924
mp 12759 12919 12925
intro 12926
= 1498 5
imp 12928 89
all 12929
imp 12930 89
+ 2325 127
= 12932 545
imp 12933 89
imp 12931 12934
imp 12935 89
subst 12936 232 193 1312 1312
mp 12765 12927 12937
mp 12755 1312 12938
intro 12939
gen 12940
mp 12735 12751 12941
intro 12942
dne 12943
intro 12944
intro 12945
gen 12946
gen 12947
gen 12948
gen 12949
gen 12950
gen 12951
mp 287 12732 12952
intro 12953
s 12252
+ 12955 1
= 12956 12252
imp 12957 89
all 12958
imp 12959 89
spec 181 239 1312
+ 12270 1
= 12962 12252
imp 12963 89
all 12964
imp 12965 89
= 12956 12270
imp 12967 89
all 12968
imp 12969 89
+ 11538 232
s 12971
+ 12972 1
* 540 17
+ 12974 127
= 12973 12975
imp 12976 89
all 12977
imp 12978 89
+ 12975 1
= 12980 5
imp 12981 89
all 12982
imp 12983 89
= 12973 5
imp 12985 89
all 12986
imp 12987 89
imp 12984 12988
imp 12979 12989
* 1859 127
+ 12991 460
s 12992
+ 12993 1
= 12994 17
imp 12995 89
all 12996
imp 12997 89
= 12994 5
imp 12999 89
all 13000
imp 13001 89
imp 108 13002
imp 12998 13003
all 13004
s 239
spec 125 13006 1312
spec 13005 242 13007
spec 12990 239 13008
+ 9326 233
+ 13010 1
= 13011 12270
imp 13012 89
all 13013
imp 13014 89
= 12956 13010
imp 13016 89
all 13017
imp 13018 89
+ 11538 540
= 12973 13020
imp 13021 89
all 13022
imp 13023 89
+ 13020 1
= 13025 5
imp 13026 89
all 13027
imp 13028 89
imp 13029 12988
imp 13024 13030
spec 13005 11904 13007
spec 13031 242 13032
+ 9326 230
+ 13034 1
= 13035 13010
imp 13036 89
all 13037
imp 13038 89
= 12956 13034
imp 13040 89
all 13041
imp 13042 89
+ 11538 233
= 12973 13044
imp 13045 89
all 13046
imp 13047 89
+ 13044 1
= 13049 5
imp 13050 89
all 13051
imp 13052 89
imp 13053 12988
imp 13048 13054
+ 238 253
spec 13005 13056 13007
spec 13055 11904 13057
= 13006 13056
= 12955 1
imp 13060 12988
spec 110 13006 1312
spec 13061 13056 13062
= 1 13034
addS 238 112
law 13065
refl 13056
law 13067
subst 13064 13056 13006 13066 13068
mp 13059 13063 13069
mp 13043 13058 13070
+ 9326 1
= 13072 9326
imp 13073 89
all 13074
imp 13075 89
+ 11538 1
= 13077 11538
imp 13078 89
all 13079
imp 13080 89
+ 11538 5
= 13049 13082
imp 13083 89
all 13084
imp 13085 89
imp 12931 13086
imp 13081 13087
+ 12991 1
= 13089 12991
imp 13090 89
all 13091
imp 13092 89
+ 12991 17
+ 13094 1
+ 12991 5
= 13095 13096
imp 13097 89
all 13098
imp 13099 89
imp 108 13100
imp 13093 13101
all 13102
+ 3809 1
= 13104 112
imp 13105 89
all 13106
imp 13107 89
+ 3809 17
+ 13109 1
= 13110 135
imp 13111 89
all 13112
imp 13113 89
imp 108 13114
imp 13108 13115
all 13116
all 13117
spec 144 238 1312
spec 13118 238 13119
spec 13103 253 13120
spec 13088 230 13121
spec 92 238 1312
mp 13076 13122 13123
mp 237 13124 1312
mp 13039 13071 13125
mp 13019 13033 13126
+ 617 1
= 13128 12270
imp 13129 89
all 13130
imp 13131 89
= 13011 617
imp 13133 89
all 13134
imp 13135 89
= 13025 12974
imp 13137 89
all 13138
imp 13139 89
+ 12974 1
= 13141 5
imp 13142 89
all 13143
imp 13144 89
imp 13145 13029
imp 13140 13146
+ 12991 1859
+ 13148 1
= 13149 17
imp 13150 89
all 13151
imp 13152 89
= 13149 5
imp 13154 89
all 13155
imp 13156 89
imp 108 13157
imp 13153 13158
all 13159
spec 125 11904 1312
spec 13160 241 13161
spec 13147 242 13162
* 233 168
+ 13164 1
= 13165 617
imp 13166 89
all 13167
imp 13168 89
= 13011 13164
imp 13170 89
all 13171
imp 13172 89
* 540 253
= 13025 13174
imp 13175 89
all 13176
imp 13177 89
+ 13174 1
= 13179 5
imp 13180 89
all 13181
imp 13182 89
imp 13183 13029
imp 13178 13184
spec 13160 11900 13161
spec 13185 241 13186
= 11904 11900
= 13010 1
imp 13189 13029
spec 110 11904 1312
spec 13190 11900 13191
= 1 13164
mulS 230 5
law 13194
refl 11900
law 13196
subst 13193 11900 11904 13195 13197
mp 13188 13192 13198
mp 13173 13187 13199
= 13179 2390
imp 13201 89
all 13202
imp 13203 89
imp 3386 13204
imp 11537 13205
= 3696 1859
imp 13207 89
all 13208
imp 13209 89
* 1859 17
+ 13211 1
= 13212 1860
imp 13213 89
all 13214
imp 13215 89
imp 108 13216
imp 13210 13217
all 13218
= 3709 112
imp 13220 89
all 13221
imp 13222 89
* 1360 17
+ 13224 1
= 13225 148
imp 13226 89
all 13227
imp 13228 89
imp 108 13229
imp 13223 13230
all 13231
all 13232
spec 157 230 1312
spec 13233 230 13234
spec 13219 6 13235
spec 13206 1 13236
mp 11533 13237 11571
mp 186 13238 1312
mp 13169 13200 13239
mp 13136 13163 13240
= 242 242
spec 13130 17 1312
mp 13242 13243 12384
intro 13244
mp 13132 13241 13245
mp 13015 13127 13246
mp 12970 13009 13247
= 242 239
= 12270 1
imp 13250 12984
spec 110 242 1312
spec 13251 239 13252
= 1 12252
refl 239
law 13255
subst 13254 239 232 1312 13256
subst 13250 232 239 13257 1312
mp 13249 13253 13258
mp 12966 13248 13259
mp 12960 12961 13260
intro 13261
imp 204 89
spec 228 1 1312
spec 227 5 13264
mp 13263 13265 1312
mp 186 13262 13266
intro 13267
dne 13268
intro 13269
intro 13270
intro 13271
gen 13272
gen 13273
gen 13274
gen 13275
gen 13276
gen 13277
mp 252 12954 13278
intro 13279
imp 2228 89
spec 209 5 7962
imp 783 775
spec 206 5 1312
spec 13283 1 13284
mp 200 13285 1312
mp 204 13282 13286
spec 10491 1 10492
subst 2228 1 5 1312 2248
mp 104 13288 13289
mp 108 1312 13290
intro 13291
mp 13281 13287 13292
intro 13293
gen 13294
gen 13295
mp 229 13280 13296
intro 13297
spec 198 1 1312
spec 12445 1 12446
mp 220 13300 1312
subst 2228 1 0 1312 2248
mp 12443 13301 13302
intro 13303
mp 192 13299 13304
intro 13305
gen 13306
mp 222 13298 13307
intro 13308
spec 4797 1 4798
spec 7729 5 13310
spec 3629 1 3630
mp 108 13312 1312
mp 187 13313 1312
mp 186 13311 13314
mp 204 13315 1312
mp 4779 4780 13316
intro 13317
dne 13318
intro 13319
intro 13320
gen 13321
gen 13322
mp 215 13309 13323
intro 13324
mp 192 13299 1312
= 231 112
imp 13327 89
all 13328
imp 13329 89
spec 13328 1 1312
+ 230 5
= 13332 1
= 1 133
refl 135
law 13335
subst 13334 135 17 1312 13336
subst 1457 17 135 13337 1980
= 13332 128
+ 51 2676
+ 112 193
+ 127 6
= 1 13342
= 13342 1
+ 127 6297
= 13345 1
+ 51 2729
= 13347 216
spec 6527 1 6528
refl 2708
law 13350
subst 13348 113 2676 13349 13351
+ 127 216
+ 51 128
= 13353 13354
spec 6539 51 6540
spec 13355 1 13356
subst 13346 2708 13340 13352 13357
= 13342 128
refl 13341
law 13360
subst 13359 193 216 8738 13361
subst 13344 2707 13340 13358 13362
subst 13343 13341 13340 13363 13361
+ 2648 1
+ 2705 5
= 13366 1
+ 2705 1
= 13368 13354
spec 8132 112 8133
spec 13369 1 13370
subst 13367 2708 13340 13352 13371
= 13332 13
refl 254
law 13374
subst 13373 253 2648 7129 13375
subst 13333 13365 13340 13372 13376
subst 13333 13340 13341 13364 13377
subst 13339 193 5 9475 13378
subst 13333 135 17 13338 13379
mp 7724 13331 13380
intro 13381
mp 13330 1312 13382
intro 13383
gen 13384
mp 196 13326 13385
intro 13386
dne 13387
mp 7727 1312 13388
intro 13389
= 112 113
subst 13391 0 1 13302 2289
subst 1585 25 5 1312 13392
mp 37 1312 13393
intro 13394
dne 13395
mp 7727 1312 13396
intro 13397
mp 192 13390 13398
intro 13399
dne 13400
mp 7727 1312 13401
intro 13402
gen 13403
mp 107 1312 13404
intro 13405
dne 13406
intro 13407
intro 13408
gen 13409
gen 13410
mp 211 13325 13411
intro 13412
imp 186 89
= 8 168
imp 13415 89
all 13416
imp 13417 89
imp 13414 13418
all 13419
imp 206 13420
all 13421
imp 97 89
imp 13423 10256
all 13424
ind 206
mp 97 1312 7735
intro 13427
dne 13428
intro 13429
gen 13430
mp 13425 13426 13431
= 25 253
imp 13433 89
all 13434
imp 13435 89
spec 175 1 1312
spec 174 17 13437
imp 10318 817
spec 13439 1 1312
imp 981 12759
spec 175 17 1312
spec 13441 1 13442
mp 121 13443 1312
subst 4794 193 5 9475 13444
mp 7727 1312 13445
intro 13446
mp 783 13440 13447
mp 775 13438 13448
subst 10314 193 5 9475 13449
mp 13436 1312 13450
intro 13451
gen 13452
mp 196 13326 13453
intro 13454
dne 13455
mp 13418 1312 13456
intro 13457
spec 97 6 1312
subst 10239 0 1 13302 13459
mp 13418 1312 13460
intro 13461
mp 192 13458 13462
intro 13463
dne 13464
intro 13465
gen 13466
intro 13467
gen 13468
mp 13422 13432 13469
mp 207 13413 13470
intro 13471
= 193 0
imp 13473 89
= 6 193
imp 13475 89
all 13476
imp 13477 89
imp 13474 13478
imp 198 13479
all 13480
= 0 0
imp 13482 89
= 0 193
imp 13484 89
all 13485
imp 13486 89
imp 13483 13487
ind 198
mp 13482 1312 12499
intro 13490
dne 13491
intro 13492
mp 13488 13489 13493
= 193 193
spec 13476 1 1312
refl 193
law 13497
mp 13495 13496 13498
intro 13499
intro 13500
intro 13501
gen 13502
mp 13481 13494 13503
mp 199 13472 13504
intro 13505
mp 186 13311 1312
spec 110 1 1312
spec 109 5 13508
subst 2563 5 1 1312 2565
mp 2228 13509 13510
mp 204 13507 13511
mp 4779 4780 13512
intro 13513
intro 13514
gen 13515
gen 13516
mp 190 13506 13517
intro 13518
nz 1
law 13520
+ 5 193
= 13522 8695
+ 1 6
= 13524 2050
= 6 0
imp 13525 13526
+ 1 168
= 13528 13
= 168 5
imp 13529 13530
all 13531
spec 46 193 1312
spec 13532 0 13533
spec 13527 5 13534
+ 17 6
= 13536 1
= 1 2282
refl 8695
law 13539
subst 13538 8695 5 8699 13540
subst 8675 5 8695 13541 1312
+ 17 6297
= 13543 1
+ 17 216
= 13545 8684
spec 6381 51 6382
spec 13546 1 13547
subst 13544 7584 8672 8682 13548
= 13536 25
refl 13522
law 13551
subst 13550 193 216 8738 13552
subst 13537 7583 8672 13549 13553
subst 13537 8672 7 8714 13554
subst 13537 7 8695 13542 13555
mp 13523 13535 13556
mp 13473 13521 13557
mp 89 1312 13558
intro 13559
gen 13560
mp 179 1312 13561
intro 13562
dne 13563
intro 13564
gen 13565
mp 182 13519 13566
intro 13567
spec 10602 1 1312
+ 253 5
= 13570 193
= 1 135
refl 25
law 13573
subst 13572 25 5 1312 13574
subst 2563 5 25 13575 2565
= 13570 1
+ 51 42
s 25
s 135
= 1 13580
= 13580 1
+ 42 51
+ 5 112
+ 13584 51
= 13585 1
+ 1 2646
spec 7585 17 7587
+ 1 2675
+ 5 2680
= 13590 8
refl 13589
law 13592
subst 13591 2675 2646 2679 13593
+ 13584 1
= 13595 6379
spec 22 17 6083
spec 13596 51 13597
subst 13586 13589 13587 13594 13598
subst 13586 13587 13578 13588 13599
s 42
= 1 13585
+ 42 0
s 13603
+ 13584 0
s 13605
= 13606 193
add0 42
law 13608
refl 13604
law 13610
subst 13607 13603 42 13609 13611
addS 42 0
law 13613
subst 13586 13604 13601 13612 13614
refl 13583
law 13616
subst 13602 13583 13601 13615 13617
= 13580 193
spec 2677 1 2678
refl 13579
law 13621
subst 13619 25 42 13620 13622
subst 13582 13601 13583 13618 13623
subst 13582 13583 13578 13600 13624
subst 13581 13579 13578 13625 13622
+ 2648 5
= 13627 1
+ 51 135
= 13629 216
refl 8684
law 13631
subst 13630 25 42 13620 13632
= 13365 2708
spec 8132 17 8133
spec 13634 1 13635
subst 13628 8684 13578 13633 13636
= 13570 13
refl 169
law 13639
subst 13638 168 2646 2695 13640
subst 13577 8683 13578 13637 13641
subst 13577 13578 13579 13626 13642
subst 13571 25 5 13576 13643
mp 170 13569 13644
intro 13645
mp 10604 1312 13646
intro 13647
gen 13648
mp 107 1312 13649
intro 13650
dne 13651
intro 13652
gen 13653
gen 13654
mp 176 13568 13655
intro 13656
spec 130 1 1312
+ 113 5
= 13659 18
= 2730 113
= 2729 112
imp 13661 13662
= 4214 8
= 4213 5
imp 13664 13665
all 13666
spec 40 113 1312
spec 13667 17 13668
spec 13663 5 13669
+ 2729 17
= 13671 1
+ 1 13584
+ 133 5
= 1 13674
= 13674 1
+ 2641 5
= 13677 1
+ 5 2676
spec 32 112 6397
+ 17 2729
= 13681 25
refl 6379
law 13683
subst 13682 113 2676 13349 13684
+ 2641 1
+ 17 128
= 13686 13687
spec 6040 112 6041
spec 13688 1 13689
subst 13678 6379 13679 13685 13690
subst 13678 13679 13673 13680 13691
= 13674 13
spec 6527 5 6528
refl 159
law 13695
subst 13693 135 13584 13694 13696
subst 13676 13595 13673 13692 13697
subst 13675 159 13673 13698 13696
+ 2676 5
+ 5 127
+ 13701 17
= 13702 1
+ 1 135
+ 5 133
= 13705 8
refl 13704
law 13707
subst 13706 135 13584 13694 13708
+ 13701 1
= 13710 2711
spec 22 112 6083
spec 13711 5 13712
subst 13703 13704 13673 13709 13713
= 13671 42
refl 13659
law 13716
subst 13715 113 2676 13349 13717
subst 13672 13700 13673 13714 13718
subst 13672 13673 159 13699 13719
subst 13672 159 18 1312 13720
mp 13660 13670 13721
mp 114 13658 13722
intro 13723
mp 132 1312 13724
intro 13725
gen 13726
mp 162 1312 13727
intro 13728
dne 13729
intro 13730
gen 13731
gen 13732
gen 13733
mp 167 13657 13734
intro 13735
= 12551 146
imp 13737 89
all 13738
imp 13739 89
+ 1466 1
= 13741 1153
imp 13742 89
all 13743
imp 13744 89
+ 1989 2040
+ 1153 13746
= 13747 146
spec 13743 13746 1312
+ 1991 64
+ 1466 13750
= 13751 644
= 1 5925
refl 901
law 13754
subst 13753 901 127 1312 13755
subst 5445 127 901 13756 5447
* 5925 5
+ 1991 13758
+ 1466 13759
* 5925 1
= 13760 13761
= 1 2729
refl 113
law 13764
subst 13763 113 17 1312 13765
subst 1457 17 113 13766 1980
= 13760 1
+ 1989 1084
+ 2325 13769
+ 64 13770
* 901 113
* 5925 2729
= 1 13773
= 13773 1
+ 5 232
* 13776 2676
+ 17 460
* 13778 13701
= 13779 1
+ 64 1989
+ 2325 1084
+ 13781 13782
+ 6774 1991
+ 461 2996
+ 13784 13785
= 13786 1
+ 1989 13782
+ 64 13788
+ 1991 13785
+ 6774 13790
= 13791 6792
+ 1991 6010
+ 461 8117
= 13793 13794
spec 9146 2325 9147
spec 13795 1084 13796
refl 13789
law 13798
subst 13792 13788 13770 13797 13799
+ 13784 1
+ 6774 8117
= 13801 13802
spec 6902 1989 6903
spec 13803 13782 13804
subst 13787 13789 13771 13800 13805
* 5 2676
* 232 2676
+ 13807 13808
* 17 13701
* 460 13701
+ 13810 13811
= 13812 1
+ 13781 13808
+ 13784 13811
= 13815 13801
= 13811 1
+ 6294 1153
+ 6604 1466
= 13819 1
+ 2325 1153
+ 461 1466
= 13822 6010
spec 6611 112 6612
refl 13821
law 13825
subst 13823 1153 1084 13824 13826
+ 1 1466
= 13819 13828
refl 13818
law 13830
subst 13829 6294 2325 6613 13831
subst 13820 13821 13782 13827 13832
* 460 8
+ 6604 6610
= 13834 13835
* 545 8
+ 2014 9290
= 13837 13838
all 13839
spec 74 232 1312
spec 13840 1 13841
spec 13836 112 13842
subst 13817 13818 13782 13833 13843
refl 13814
law 13845
subst 13816 13808 13782 13844 13846
+ 1 13811
= 13812 13848
= 13810 1
+ 59 1989
+ 69 1991
= 13852 8983
refl 13851
law 13854
subst 13853 59 64 8177 13855
spec 6152 1 6153
spec 72 112 13857
subst 13850 13851 13781 13856 13858
refl 13809
law 13860
subst 13849 13807 13781 13859 13861
subst 13813 13814 13783 13847 13862
* 13778 1
+ 70 6610
= 13864 13865
* 135 1
+ 749 59
= 13867 13868
all 13869
spec 80 5 1312
spec 13870 232 13871
spec 13866 2676 13872
subst 13780 13809 13783 13863 13873
subst 13780 13783 13771 13806 13874
* 13776 113
* 13778 2729
= 13877 13864
refl 13876
law 13879
subst 13878 113 2676 13349 13880
* 1 2729
= 13773 13882
spec 1720 5 1721
refl 13772
law 13885
subst 13883 901 13776 13884 13886
subst 13775 13876 13777 13881 13887
subst 13775 13777 13771 13875 13888
subst 13774 13772 13771 13889 13886
+ 2325 1989
+ 64 13891
+ 1084 13892
+ 461 1991
+ 6774 13894
+ 2996 13895
= 13896 1
+ 1084 13891
+ 64 13898
+ 2996 13894
+ 6774 13900
= 13901 6792
= 13900 1
+ 1084 1989
+ 2325 13904
+ 2996 1991
+ 461 13906
= 13907 6010
+ 2996 1
+ 1 2996
= 13909 13910
spec 15 1084 1312
spec 13911 1989 13912
refl 13905
law 13914
subst 13908 13904 13769 13913 13915
+ 2996 6010
+ 461 13909
= 13917 13918
+ 3030 8
+ 3030 1
+ 5 13921
= 13920 13922
all 13923
spec 34 1084 1312
spec 13924 2325 13925
spec 13919 1989 13926
subst 13903 13905 13770 13916 13927
refl 13899
law 13929
subst 13902 13898 13770 13928 13930
+ 2996 6792
+ 6774 13909
= 13932 13933
spec 13924 64 13925
spec 13934 13891 13935
subst 13897 13899 13771 13931 13936
* 901 1
+ 1989 13938
+ 1084 13939
+ 2996 13759
= 13941 13909
= 13759 1
+ 64 2325
+ 1989 13944
+ 6774 461
+ 1991 13946
= 13947 1
+ 1989 2325
+ 64 13949
+ 1991 461
+ 6774 13951
= 13952 6792
spec 8984 2325 8985
refl 13950
law 13955
subst 13953 13949 13891 13954 13956
+ 1991 6792
= 13958 13802
spec 9146 64 9147
spec 13959 2325 13960
subst 13948 13950 13892 13957 13961
= 13759 8117
= 13758 1
* 13776 1
* 13778 5
= 13966 1
+ 59 6294
+ 69 6604
= 13969 1
+ 64 6294
+ 6774 6604
= 13972 6792
refl 13971
law 13974
subst 13973 6294 2325 6613 13975
= 13969 6617
refl 13968
law 13978
subst 13977 59 64 8177 13979
subst 13970 13971 13944 13976 13980
spec 13866 1 13872
subst 13967 13968 13944 13981 13982
= 13758 64
refl 13938
law 13985
subst 13984 901 13776 13884 13986
subst 13964 13965 13944 13983 13987
refl 13939
law 13989
subst 13963 13938 13944 13988 13990
subst 13943 13945 13892 13962 13991
refl 13940
law 13993
subst 13942 13939 13892 13992 13994
+ 1 13759
= 13760 13996
+ 1153 13939
refl 13998
law 13999
subst 13997 1153 1084 13824 14000
subst 13768 13940 13893 13995 14001
subst 13768 13893 13771 13937 14002
subst 13768 13771 13772 13890 14003
subst 13762 113 17 13767 14004
subst 13752 901 127 13757 14005
mp 13748 13749 14006
intro 14007
mp 13745 1312 14008
intro 14009
gen 14010
mp 116 1312 14011
intro 14012
dne 14013
mp 13740 1312 14014
intro 14015
gen 14016
mp 131 1312 14017
intro 14018
dne 14019
intro 14020
intro 14021
gen 14022
gen 14023
gen 14024
gen 14025
mp 158 13736 14026
intro 14027
+ 2638 1
= 14029 133
imp 14030 89
all 14031
imp 14032 89
+ 1156 1
= 14034 2638
imp 14035 89
all 14036
imp 14037 89
+ 2638 8
= 14039 133
spec 14036 8 1312
+ 1156 18
= 14042 2676
+ 5925 1
= 14042 14044
= 14042 1
+ 5 2702
+ 1 14047
+ 901 113
+ 5925 2729
= 1 14050
= 14050 1
+ 13776 2676
+ 13778 13701
= 14054 1
+ 1 2702
+ 5 14056
spec 32 2702 6397
+ 232 2676
+ 5 14059
+ 460 13701
+ 17 14061
= 14062 25
= 14061 1
+ 1 2638
+ 5 1156
= 14066 8
spec 1720 112 1721
refl 14065
law 14069
subst 14067 2638 2702 14068 14070
+ 545 8
+ 5 1731
= 14072 14073
all 14074
spec 34 232 1312
spec 14075 1 14076
spec 2667 112 14077
subst 14064 14065 14056 14071 14078
refl 14060
law 14080
subst 14063 14059 14056 14079 14081
+ 13778 1
+ 17 1718
= 14083 14084
spec 6040 232 6041
spec 14085 2676 14086
subst 14055 14060 14057 14082 14087
subst 14055 14057 14048 14058 14088
+ 13776 113
+ 13778 2729
= 14091 14083
refl 14090
law 14093
subst 14092 113 2676 13349 14094
+ 1 2729
= 14050 14096
refl 14049
law 14098
subst 14097 901 13776 13884 14099
subst 14052 14090 14053 14095 14100
subst 14052 14053 14048 14089 14101
subst 14051 14049 14048 14102 14099
+ 2702 13
+ 127 460
+ 14105 6093
= 14106 1
+ 1 13776
+ 112 14108
+ 5 13778
+ 127 14110
= 14111 1
+ 112 13776
+ 1 14113
+ 127 13778
+ 5 14115
= 14116 8
+ 127 25
= 14118 13687
spec 6539 5 6540
spec 14119 232 14120
refl 14114
law 14122
subst 14117 14113 14047 14121 14123
spec 2712 13776 6547
subst 14112 14114 14048 14124 14125
+ 232 13
+ 112 14127
+ 460 6093
+ 127 14129
= 14130 128
= 14129 1
+ 1 901
+ 5 5925
= 14134 8
refl 14133
law 14136
subst 14135 901 13776 13884 14137
spec 2667 5 14077
subst 14132 14133 14108 14138 14139
refl 14128
law 14141
subst 14131 14127 14108 14140 14142
+ 14105 1
+ 127 1718
= 14144 14145
+ 901 1
= 14147 6536
all 14148
spec 23 112 1312
spec 14149 232 14150
spec 14146 13 14151
subst 14107 14128 14109 14143 14152
subst 14107 14109 14048 14126 14153
+ 2702 8
+ 14105 18
= 14156 14144
refl 14155
law 14158
subst 14157 8 13 6339 14159
+ 1 18
= 14042 14161
refl 14039
law 14163
subst 14162 2638 2702 14068 14164
subst 14046 14155 14104 14160 14165
subst 14046 14104 14048 14154 14166
subst 14046 14048 14049 14103 14167
subst 14045 113 17 13767 14168
subst 14043 901 127 13757 14169
mp 14040 14041 14170
intro 14171
mp 14038 1312 14172
intro 14173
gen 14174
mp 116 1312 14175
intro 14176
dne 14177
mp 14033 1312 14178
intro 14179
gen 14180
mp 131 1312 14181
intro 14182
dne 14183
intro 14184
intro 14185
gen 14186
gen 14187
gen 14188
gen 14189
mp 145 14028 14190
intro 14191
= 2710 17
spec 10514 8 1312
+ 232 18
= 14195 1
= 14195 13
= 1 4213
subst 14198 2729 112 1312 4355
refl 112
law 14200
subst 7922 112 2729 14199 14201
+ 1 13701
+ 4213 5
= 1 14204
= 14204 1
+ 4543 5
= 14207 1
+ 5 6087
spec 32 127 6397
+ 17 901
= 14211 25
spec 2656 1 2657
refl 2711
law 14214
subst 14212 128 6087 14213 14215
+ 4543 1
+ 17 2654
= 14217 14218
spec 6040 127 6041
spec 14219 1 14220
subst 14208 2711 14209 14216 14221
subst 14208 14209 14203 14210 14222
= 14204 13
spec 2656 5 2657
refl 2730
law 14226
subst 14224 2729 13701 14225 14227
subst 14206 13710 14203 14223 14228
subst 14205 2730 14203 14229 14227
+ 127 13
+ 232 6093
= 14232 1
+ 5 4213
= 14234 8
refl 14096
law 14236
subst 14235 2729 13701 14225 14237
spec 2668 1 2669
spec 6538 5 14239
subst 14233 14096 14203 14238 14240
= 14195 2654
refl 2710
law 14243
subst 14242 8 13 6339 14244
subst 14196 14231 14203 14241 14245
subst 14196 14203 2730 14230 14246
subst 14197 2729 112 14202 14247
subst 14196 113 17 13767 14248
mp 14193 14194 14249
intro 14250
mp 10516 1312 14251
intro 14252
gen 14253
mp 116 1312 14254
intro 14255
dne 14256
mp 5589 1312 14257
intro 14258
gen 14259
mp 116 1312 14260
intro 14261
dne 14262
intro 14263
intro 14264
gen 14265
gen 14266
gen 14267
mp 126 14192 14268
intro 14269
= 8695 1
spec 106 0 1312
= 2282 1
subst 14273 5 1 1312 8699
mp 14271 14272 14274
intro 14275
intro 14276
gen 14277
gen 14278
mp 111 14270 14279
intro 14280
= 8720 193
spec 100 51 1312
= 1 6
subst 14284 193 216 8738 13498
subst 8724 216 193 14285 8722
mp 14282 14283 14286
intro 14287
gen 14288
mp 103 14281 14289
intro 14290
spec 95 1 1312
spec 3 1 1312
mp 3 14292 14293
intro 14294
gen 14295
mp 98 14291 14296
intro 14297
= 2050 1
spec 90 0 1312
mp 14299 14300 8728
intro 14301
gen 14302
mp 93 14298 14303
intro 14304
* 69 193
* 5 193
* 17 14307
= 14306 14308
imp 84 14309
all 14310
* 59 0
* 1 0
* 5 14313
= 14312 14314
ind 84
* 69 0
= 14317 1
* 5 0
* 17 0
= 14320 70
= 1 14319
mul0 1
law 14323
refl 14313
law 14325
subst 14322 14313 0 14324 14326
refl 14319
law 14328
subst 14321 0 14313 14327 14329
= 1 14320
mul0 5
law 14332
subst 14331 14319 0 14333 14329
subst 12443 14319 14314 14330 14334
mul0 59
law 14336
subst 14318 0 14314 14335 14337
mp 14315 14316 14338
* 299 6
= 14340 1
+ 82 69
* 299 5
+ 14343 299
= 14344 1
+ 83 69
+ 9397 299
= 14347 1
+ 59 5
* 17 14349
+ 69 17
* 112 14351
= 14352 749
* 17 6
= 1 14354
mulS 5 1
law 14356
refl 14307
law 14358
subst 14355 14307 14349 14357 14359
refl 14350
law 14361
subst 14353 14349 14307 14360 14362
= 1 14352
* 112 335
+ 9397 749
= 14365 14366
spec 6968 59 6969
spec 14367 5 14368
subst 14364 14350 14346 14369 14362
subst 14348 14350 14308 14363 14370
= 14344 8477
refl 14342
law 14373
subst 14372 82 83 1312 14374
subst 14345 14346 14308 14371 14375
mulS 69 1
law 14377
subst 14341 14342 14308 14376 14378
intro 14379
gen 14380
mp 14311 14339 14381
gen 14382
gen 14383
mp 87 14305 14384
intro 14385
+ 112 17
* 14387 5
= 14388 1
* 1 18
* 5 14387
= 14391 1
+ 8085 64
+ 1989 6774
= 14394 1
+ 70 64
+ 148 6774
= 14397 313
spec 66 1 1312
spec 65 5 14399
refl 14396
law 14401
subst 14398 64 59 14400 14402
+ 1 6774
= 14394 14404
spec 65 17 14399
refl 14393
law 14407
subst 14405 8085 70 14406 14408
subst 14395 14396 77 14403 14409
* 5 113
+ 1989 59
= 14411 14412
spec 73 17 6188
spec 14413 5 14414
subst 14392 14393 77 14410 14415
* 14387 1
* 1 14387
= 14417 14418
spec 66 18 1312
spec 14419 1 14420
subst 14389 14390 77 14416 14421
gen 14422
gen 14423
gen 14424
mp 81 14386 14425
intro 14426
* 17 13522
* 17 193
+ 69 14429
= 14428 14430
imp 72 14431
all 14432
* 5 2050
+ 59 14319
= 14434 14435
ind 72
* 17 8695
= 14438 1
= 69 1
+ 59 0
+ 69 0
= 14442 335
refl 14441
law 14444
subst 14443 0 14319 14334 14445
= 1 14442
add0 59
law 14448
subst 14447 14441 59 14449 14445
subst 14440 14441 14435 14446 14450
= 14438 70
refl 14434
law 14453
subst 14452 2050 1 8728 14454
subst 14439 59 14435 14451 14455
mp 14436 14437 14456
* 112 13536
= 14458 1
* 17 9
s 18
* 112 14461
= 14462 1
+ 68 17
* 112 18
+ 14465 112
= 14466 1
+ 71 17
+ 299 148
+ 14469 112
= 14470 1
+ 70 17
+ 69 14472
+ 148 112
+ 299 14474
= 14475 300
* 112 6
= 1 14477
mulS 17 1
law 14479
refl 14429
law 14481
subst 14478 14429 14472 14480 14482
refl 14473
law 14484
subst 14476 14472 14429 14483 14485
+ 14469 1
+ 299 313
= 14487 14488
+ 12536 1
+ 259 8
= 14490 14491
all 14492
spec 23 69 1312
spec 14493 70 14494
spec 14489 17 14495
subst 14471 14473 14430 14486 14496
= 14466 2676
refl 14464
law 14499
subst 14498 68 71 1312 14500
subst 14467 14468 14430 14497 14501
mulS 17 8
law 14503
subst 14463 14464 14430 14502 14504
= 14458 749
addS 5 1
law 14507
refl 14428
law 14509
subst 14506 13522 9 14508 14510
subst 14459 14460 14430 14505 14511
intro 14512
gen 14513
mp 14433 14457 14514
gen 14515
gen 14516
mp 75 14427 14517
intro 14518
= 14307 11647
imp 65 14520
all 14521
= 14313 48
ind 65
= 14319 1
* 0 5
= 1 14526
spec 49 1 1312
refl 48
law 14529
subst 14527 48 0 14528 14530
subst 14525 0 48 14531 14324
mp 14523 14524 14532
= 14354 1
= 14351 1
+ 64 5
* 6 17
= 1 14537
spec 62 1 1312
spec 61 5 14539
refl 11647
law 14541
subst 14538 11647 14536 14540 14542
= 14351 42
refl 14349
law 14545
subst 14544 59 64 1312 14546
subst 14535 14536 11647 14543 14547
subst 14534 14349 11647 14548 14357
intro 14549
gen 14550
mp 14522 14533 14551
gen 14552
mp 67 14519 14553
intro 14554
* 6 193
+ 14307 193
= 14556 14557
imp 61 14558
all 14559
+ 14313 0
= 11788 14561
ind 61
= 11792 1
+ 14319 0
= 1 14565
add0 14313
law 14567
refl 14561
law 14569
subst 14566 14561 14313 14568 14570
subst 12443 14313 14561 14571 14327
subst 14564 0 14561 14572 11796
mp 14562 14563 14573
* 168 6
= 14575 1
+ 8948 168
= 14577 1
+ 60 6
+ 69 5
+ 14580 168
= 14581 1
+ 60 5
s 14583
+ 14580 17
s 14585
= 14586 1
+ 14349 1
s 14588
+ 14351 5
s 14590
= 14591 1
+ 14349 193
+ 14351 6
= 14594 13524
refl 14593
law 14596
subst 14595 14349 14307 14360 14597
= 1 14594
addS 14349 1
law 14600
subst 14599 14593 14589 14601 14597
subst 14592 14593 14557 14598 14602
= 14586 193
+ 14580 1
+ 335 5
= 14605 14606
+ 884 1
+ 300 5
= 14608 14609
all 14610
spec 29 59 1312
spec 14611 1 14612
spec 14607 5 14613
refl 14584
law 14615
subst 14604 14583 14588 14614 14616
subst 14587 14589 14557 14603 14617
addS 60 5
law 14619
subst 14582 14584 14557 14618 14620
= 14577 13528
subst 14622 58 60 1312 11916
subst 14578 14579 14557 14621 14623
mulS 6 1
law 14625
subst 14576 11914 14557 14624 14626
intro 14627
gen 14628
mp 14560 14574 14629
gen 14630
mp 63 14555 14631
intro 14632
* 51 193
= 14634 193
imp 56 14635
all 14636
* 51 0
= 14638 0
ind 56
mul0 51
law 14641
mp 14639 14640 14642
* 51 6
= 14644 1
+ 55 51
+ 441 51
= 14647 1
+ 55 0
s 14649
+ 441 0
s 14651
= 14652 1
s 55
= 442 193
refl 14654
law 14656
subst 14655 55 1 1312 14657
= 14652 193
add0 55
law 14660
refl 14650
law 14662
subst 14659 14649 55 14661 14663
subst 14653 14654 193 14658 14664
addS 55 0
law 14666
subst 14648 14650 193 14665 14667
mulS 51 1
law 14669
subst 14645 14646 193 14668 14670
intro 14671
gen 14672
mp 14637 14643 14673
mp 57 14633 14674
intro 14675
= 6135 1
+ 14313 1
+ 14319 5
= 14679 1
= 14679 13
refl 14678
law 14682
subst 14681 14313 0 14324 14683
subst 14680 2 1 14293 14684
mulS 1 0
law 14686
subst 14677 14678 1 14685 14687
gen 14688
mp 54 14676 14689
intro 14690
* 0 193
= 14692 0
imp 49 14693
all 14694
* 0 0
= 14696 0
ind 49
mul0 0
law 14699
mp 14697 14698 14700
* 0 6
= 14702 1
+ 48 0
+ 14526 0
= 14705 1
add0 48
law 14707
subst 14706 48 0 1312 14708
mulS 0 1
law 14710
subst 14703 14704 0 14709 14711
intro 14712
gen 14713
mp 14695 14701 14714
mp 50 14691 14715
intro 14716
= 113 25
imp 14718 10950
= 128 8
= 127 5
imp 14720 14721
all 14722
spec 40 17 1312
spec 14723 5 14724
spec 14719 1 14725
= 135 1
= 13584 1
spec 14 5 8721
subst 14728 13 8 14729 1312
subst 14727 42 8 14730 13620
mp 36 14726 14731
intro 14732
gen 14733
gen 14734
gen 14735
mp 47 14717 14736
intro 14737
+ 17 193
= 14739 13522
imp 14740 37
imp 38 14741
all 14742
= 8695 2050
imp 14744 104
ind 38
subst 14273 2050 1 8728 1312
subst 276 8695 1 14747 13541
intro 14748
mp 14745 14746 14749
= 13579 9
inj 25 8
law 14752
+ 112 6
= 14754 1
subst 14755 13522 9 14508 1312
= 1 14754
addS 17 1
law 14758
refl 14739
law 14760
subst 14757 14739 13579 14759 14761
subst 13582 14739 9 14756 14762
mp 14751 14753 14763
mp 36 1312 14764
intro 14765
intro 14766
gen 14767
mp 14743 14750 14768
gen 14769
gen 14770
mp 41 14738 14771
intro 14772
+ 112 18
= 14774 1
+ 14387 5
= 14776 1
+ 6093 1
+ 17 112
+ 14779 1
= 14780 6819
spec 6040 17 6041
spec 14781 1 14782
= 14776 13
spec 2677 5 2678
refl 19
law 14786
subst 14784 18 6093 14785 14787
subst 14777 14778 31 14783 14788
= 1 14776
+ 14387 1
= 14791 6818
spec 2732 5 2733
spec 14792 1 14793
subst 14790 19 20 14794 14787
subst 14775 19 31 14789 14795
gen 14796
gen 14797
gen 14798
mp 35 14773 14799
intro 14800
+ 17 13
+ 135 17
= 1 14803
spec 2732 1 2733
spec 6039 5 14805
refl 26
law 14807
subst 14804 26 14802 14806 14808
= 14774 113
refl 20
law 14811
subst 14810 8 13 6339 14812
subst 14775 14802 26 14809 14813
subst 14777 20 26 14814 14794
gen 14815
gen 14816
gen 14817
mp 30 14801 14818
intro 14819
+ 18 193
+ 17 13522
= 14821 14822
imp 21 14823
all 14824
+ 8 0
+ 5 2050
= 14826 14827
ind 21
+ 18 0
= 14830 1
= 18 25
= 1 8695
refl 2050
law 14834
subst 14833 2050 1 8728 14835
refl 8
law 14837
subst 14832 1 2050 14836 14838
add0 8
law 14840
subst 14831 8 14827 14839 14841
mp 14828 14829 14842
+ 14387 6
= 14844 1
s 19
s 14776
= 14847 1
s 20
s 14774
= 14850 1
+ 17 9
+ 112 14461
= 14853 113
= 1 13536
subst 14855 13522 9 14508 13552
refl 14852
law 14857
subst 14854 9 13522 14856 14858
= 1 14853
addS 17 8
law 14861
subst 14860 14852 14849 14862 14858
subst 14851 14852 14822 14859 14863
= 14847 193
refl 14846
law 14866
subst 14865 19 20 1312 14867
subst 14848 14849 14822 14864 14868
addS 18 1
law 14870
subst 14845 14846 14822 14869 14871
intro 14872
gen 14873
mp 14825 14843 14874
gen 14875
gen 14876
mp 24 14820 14877
intro 14878
= 13522 8667
imp 14 14880
all 14881
= 2050 2
ind 14
+ 0 5
= 1 14885
refl 2
law 14887
subst 14886 2 1 14293 14888
subst 14271 1 2 14889 8728
mp 14883 14884 14890
= 14461 1
s 13
= 1 8670
spec 11 1 1312
spec 10 5 14895
subst 14894 8667 14893 14896 8740
= 14461 193
refl 9
law 14899
subst 14898 8 13 1312 14900
subst 14892 14893 8667 14897 14901
subst 13537 9 8667 14902 14508
intro 14903
gen 14904
mp 14882 14891 14905
gen 14906
mp 16 14879 14907
intro 14908
+ 6 193
s 13522
= 14910 14911
imp 10 14912
all 14913
+ 193 0
= 14915 8725
ind 10
+ 6 0
= 14918 1
subst 13475 1 2050 14836 13498
add0 193
law 14921
subst 14919 193 8725 14920 14922
mp 14916 14917 14923
+ 168 6
= 14925 1
s 7
s 8673
= 14928 1
s 9
s 14461
= 14931 193
refl 14930
law 14933
subst 14932 9 13522 14856 14934
= 14928 193
refl 14927
law 14937
subst 14936 7 9 1312 14938
subst 14929 14930 14911 14935 14939
addS 6 1
law 14941
subst 14926 14927 14911 14940 14942
intro 14943
gen 14944
mp 14914 14924 14945
gen 14946
mp 12 14909 14947
intro 14948
+ 0 193
= 14950 193
imp 3 14951
all 14952
+ 0 0
= 14954 0
ind 3
add0 0
law 14957
mp 14955 14956 14958
+ 0 6
= 14960 1
s 2
s 14885
= 14963 193
refl 14962
law 14965
subst 14964 2 1 1312 14966
addS 0 1
law 14968
subst 14961 14962 193 14967 14969
intro 14970
gen 14971
mp 14953 14959 14972
mp 4 14949 14973"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 9
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 9 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((((∀ n8 : Nat, (((n2 + n8) = n1) → False)) → False) → ((n2 + n3) = n1)) → ((((∀ n8 : Nat, (((n1 + n8) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n3) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n6 = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n6) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n6) → False)) → False) → ((((n6 * n7) + n8) = (n0 * n5)) → False)) → False) → False)) → False)) → False)) → False) → ((n0 * n4) = n7))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((((∃ n8 : Nat, ((n2 + n8) = n1)) → ((n2 + n3) = n1)) ∧ ((∃ n8 : Nat, ((n1 + n8) = n2)) → (n3 = 0))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n3)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n4) + n10) = (Nat.succ ((Nat.succ n3) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n3) * n9))) + n4)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * (Nat.succ (Nat.succ 0)))) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))))))) → ((((n6 = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n6)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n6)) ∧ (((n6 * n7) + n8) = (n0 * n5)))))) → ((n0 * n4) = n7))))))))))))))) :=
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
