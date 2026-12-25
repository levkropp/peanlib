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
  peanis_table% "v n4
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
s 4
+ 10 1
v n1
* 4 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
v n2
* 1 14
+ 20 4
= 19 21
imp 22 6
all 23
imp 24 6
imp 25 6
imp 18 26
imp 27 6
s 19
+ 29 1
v n12
v n11
+ 31 32
= 30 33
imp 34 6
all 35
imp 36 6
s 12
+ 38 1
v n3
* 29 40
s 41
= 39 42
imp 43 6
all 44
imp 45 6
* 1 42
+ 47 12
= 0 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 46 53
imp 54 6
* 12 10
s 56
+ 57 1
s 29
* 59 40
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 1 61
+ 66 56
= 0 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
imp 55 74
imp 37 75
all 76
all 77
v n8
s 79
+ 80 1
v n10
v n9
+ 82 83
s 84
* 85 12
s 86
= 81 87
imp 88 6
all 89
imp 90 6
* 1 87
+ 92 79
= 19 93
imp 94 6
all 95
imp 96 6
imp 97 6
imp 91 98
imp 99 6
imp 100 6
imp 78 101
imp 102 6
imp 103 6
imp 28 104
imp 105 6
imp 106 6
all 107
imp 108 6
imp 109 6
all 110
imp 111 6
+ 82 1
+ 83 82
v n6
* 114 115
= 113 116
imp 117 6
all 118
imp 119 6
+ 83 0
+ 79 83
v n5
* 122 123
= 121 124
imp 120 125
+ 116 1
= 127 82
imp 128 6
all 129
imp 130 6
= 0 3
imp 131 132
imp 133 6
imp 126 134
imp 135 6
= 30 31
imp 137 6
all 138
imp 139 6
imp 140 75
all 141
all 142
s 115
+ 144 1
s 82
* 146 12
s 147
= 145 148
imp 149 6
all 150
imp 151 6
* 1 148
+ 153 115
= 19 154
imp 155 6
all 156
imp 157 6
imp 158 6
imp 152 159
imp 160 6
imp 161 6
imp 143 162
imp 163 6
imp 164 6
imp 28 165
imp 166 6
imp 167 6
all 168
imp 169 6
imp 170 6
all 171
imp 172 6
* 114 0
= 113 174
imp 175 6
all 176
imp 177 6
+ 83 19
* 122 40
= 179 180
imp 178 181
+ 174 1
= 183 82
imp 184 6
all 185
imp 186 6
= 19 3
imp 187 188
imp 189 6
imp 182 190
imp 191 6
= 30 32
imp 193 6
all 194
imp 195 6
imp 196 75
all 197
all 198
s 0
+ 200 1
s 83
* 202 12
s 203
= 201 204
imp 205 6
all 206
imp 207 6
* 1 204
+ 209 0
= 19 210
imp 211 6
all 212
imp 213 6
imp 214 6
imp 208 215
imp 216 6
imp 217 6
imp 199 218
imp 219 6
imp 220 6
imp 28 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
+ 40 82
* 230 19
= 113 231
imp 232 6
all 233
imp 234 6
+ 83 1
+ 19 83
* 237 12
= 236 238
imp 235 239
+ 231 1
= 241 82
imp 242 6
all 243
imp 244 6
= 1 3
imp 245 246
imp 247 6
imp 240 248
imp 249 6
= 0 1
imp 250 251
imp 229 252
imp 192 253
imp 173 254
imp 136 255
imp 112 256
all 257
all 258
all 259
all 260
all 261
all 262
imp 9 263
all 264
all 265
all 266
all 267"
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
= 113 127
imp 216 89
all 217
imp 218 89
= 18 112
imp 219 220
= 5 0
imp 132 222
imp 223 89
imp 221 224
imp 225 89
= 25 112
imp 219 227
imp 132 191
imp 229 89
imp 228 230
imp 231 89
imp 232 104
imp 226 233
all 234
all 235
all 236
all 237
imp 227 89
all 239
imp 240 89
imp 241 201
imp 117 191
imp 243 89
imp 242 244
imp 245 89
imp 246 242
all 247
all 248
all 249
= 7 17
imp 251 89
all 252
imp 253 89
imp 200 254
all 255
all 256
s 127
+ 258 1
v n5
s 260
= 259 261
imp 262 89
all 263
imp 264 89
* 258 5
+ 266 112
= 267 260
* 258 1
+ 269 17
= 270 260
imp 271 204
imp 268 272
imp 265 273
all 274
all 275
all 276
all 277
all 278
all 279
s 112
= 169 281
imp 282 89
all 283
imp 284 89
* 281 1
+ 286 17
= 287 127
imp 288 89
all 289
imp 290 89
imp 291 89
imp 285 292
imp 293 89
= 7 281
imp 295 89
all 296
imp 297 89
+ 286 5
= 299 127
imp 300 89
all 301
imp 302 89
imp 303 89
imp 298 304
imp 305 89
imp 306 104
imp 294 307
all 308
all 309
all 310
all 311
* 168 112
s 313
= 7 314
imp 315 89
all 316
imp 317 89
* 1 314
+ 319 5
= 127 320
imp 321 89
all 322
imp 323 89
imp 324 89
imp 318 325
imp 326 89
* 314 1
+ 328 5
= 329 127
imp 330 89
all 331
imp 332 89
imp 333 89
imp 318 334
imp 335 89
imp 327 336
all 337
all 338
all 339
all 340
* 281 127
s 342
= 169 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 17
= 260 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
= 7 343
imp 357 89
all 358
imp 359 89
+ 348 5
= 260 361
imp 362 89
all 363
imp 364 89
imp 365 89
imp 360 366
imp 367 89
imp 368 104
imp 356 369
all 370
all 371
all 372
all 373
all 374
s 51
+ 376 1
* 51 5
s 378
= 377 379
imp 380 89
all 381
imp 382 89
* 1 379
+ 384 51
= 17 385
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
= 169 0
imp 393 89
all 394
imp 395 89
v n6
* 5 397
s 398
+ 399 1
s 168
* 401 112
s 402
= 400 403
imp 404 89
all 405
imp 406 89
* 1 403
+ 408 398
= 127 409
imp 410 89
all 411
imp 412 89
imp 413 89
imp 407 414
imp 415 89
imp 327 416
imp 396 417
all 418
all 419
+ 281 1
= 421 379
imp 422 89
all 423
imp 424 89
+ 384 112
= 17 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 425 431
imp 432 89
imp 433 89
imp 420 434
imp 435 89
imp 436 89
imp 392 437
imp 438 89
imp 439 89
all 440
imp 441 89
imp 442 89
all 443
imp 444 89
= 1 51
imp 445 446
all 447
all 448
+ 51 1
= 450 6
imp 451 89
all 452
imp 453 89
all 454
= 299 17
imp 456 89
all 457
imp 458 89
imp 459 89
imp 298 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
imp 336 327
all 468
all 469
all 470
all 471
imp 327 89
all 473
imp 474 89
all 475
all 476
all 477
s 397
= 169 479
imp 480 89
all 481
imp 482 89
v n7
* 5 484
s 485
+ 486 1
= 487 403
imp 488 89
all 489
imp 490 89
+ 408 485
= 127 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 491 497
imp 498 89
imp 327 499
imp 483 500
all 501
all 502
s 258
* 504 5
s 505
= 421 506
imp 507 89
all 508
imp 509 89
* 1 506
+ 511 112
= 17 512
imp 513 89
all 514
imp 515 89
imp 516 89
imp 510 517
imp 518 89
imp 519 89
imp 503 520
imp 521 89
imp 522 89
imp 392 523
imp 524 89
imp 525 89
all 526
imp 527 89
imp 528 89
all 529
imp 530 89
= 169 484
imp 532 89
all 533
imp 534 89
v n8
* 5 536
s 537
+ 538 1
= 539 403
imp 540 89
all 541
imp 542 89
+ 408 537
= 127 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 327 551
imp 535 552
all 553
all 554
* 261 5
s 556
= 421 557
imp 558 89
all 559
imp 560 89
* 1 557
+ 562 112
= 17 563
imp 564 89
all 565
imp 566 89
imp 567 89
imp 561 568
imp 569 89
imp 570 89
imp 555 571
imp 572 89
imp 573 89
imp 392 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 579 89
all 580
imp 581 89
* 1 112
= 5 583
imp 584 89
imp 582 585
imp 586 89
imp 587 89
all 588
imp 589 89
imp 531 590
all 591
all 592
all 593
= 450 17
imp 595 89
all 596
imp 597 89
= 450 5
imp 599 89
all 600
imp 601 89
= 450 69
imp 603 89
all 604
imp 605 89
imp 602 606
imp 598 607
all 608
all 609
= 169 397
imp 611 89
all 612
imp 613 89
imp 614 500
all 615
all 616
s 266
= 421 618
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
imp 617 632
imp 633 89
imp 634 89
imp 392 635
imp 636 89
imp 637 89
all 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 643 602
all 644
all 645
imp 602 646
all 647
= 259 557
imp 649 89
all 650
imp 651 89
+ 562 127
= 17 653
imp 654 89
all 655
imp 656 89
imp 657 89
imp 652 658
imp 659 89
imp 660 89
imp 555 661
imp 662 89
imp 663 89
imp 392 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 582 104
imp 672 673
all 674
all 675
all 676
all 677
* 112 1
= 679 17
imp 680 89
all 681
imp 682 89
= 679 69
imp 684 89
all 685
imp 686 89
imp 683 687
all 688
all 689
all 690
imp 173 108
all 692
all 693
= 25 69
imp 695 89
all 696
imp 697 89
imp 602 698
all 699
all 700
= 8 112
imp 702 89
all 703
imp 704 89
= 59 17
imp 706 89
all 707
imp 708 89
imp 705 709
imp 602 710
all 711
imp 121 89
imp 712 713
imp 714 89
imp 715 89
imp 602 716
imp 717 89
imp 718 89
all 719
imp 720 89
all 721
all 722
imp 602 197
all 724
* 5 5
* 5 726
s 727
= 58 728
imp 729 89
all 730
imp 731 89
imp 602 732
all 733
* 112 17
* 735 59
* 148 70
= 736 737
all 738
all 739
all 740
all 741
= 450 127
imp 743 89
all 744
imp 745 89
= 8 127
imp 747 89
all 748
imp 749 89
= 59 260
imp 751 89
all 752
imp 753 89
imp 750 754
imp 602 755
all 756
* 168 260
s 758
* 759 5
* 281 260
s 761
* 762 1
s 763
= 760 764
imp 765 89
all 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 254 771
imp 241 772
imp 757 773
imp 746 774
all 775
all 776
all 777
all 778
s 70
* 5 780
+ 781 1
* 17 782
s 783
s 69
* 785 780
= 784 786
all 787
all 788
all 789
= 59 112
imp 791 89
all 792
imp 793 89
imp 204 794
imp 602 795
all 796
= 7 112
imp 798 89
all 799
imp 800 89
* 6 127
s 802
* 803 1
* 343 17
s 805
= 804 806
imp 807 89
all 808
imp 809 89
imp 801 810
all 811
imp 812 89
all 813
imp 814 89
imp 797 815
imp 598 816
all 817
all 818
s 286
+ 735 5
* 820 821
+ 17 822
* 1 821
+ 824 17
* 825 281
+ 826 5
= 823 827
all 828
all 829
all 830
all 831
* 343 1
= 833 5
imp 834 89
all 835
imp 836 89
+ 260 5
= 838 349
imp 839 89
all 840
imp 841 89
imp 842 89
imp 347 843
imp 844 89
imp 837 845
imp 356 846
all 847
all 848
all 849
all 850
all 851
= 450 112
imp 853 89
all 854
imp 855 89
= 59 127
imp 857 89
all 858
imp 859 89
imp 705 860
imp 602 861
all 862
= 5 349
imp 864 89
all 865
imp 866 89
imp 867 89
imp 347 868
imp 869 89
= 169 260
imp 871 89
all 872
imp 873 89
* 168 397
s 875
= 7 876
imp 877 89
all 878
imp 879 89
* 1 876
+ 881 5
= 484 882
imp 883 89
all 884
imp 885 89
imp 886 89
imp 880 887
imp 888 89
= 112 882
imp 890 89
all 891
imp 892 89
imp 893 89
imp 880 894
imp 895 89
imp 889 896
imp 874 897
all 898
all 899
imp 900 89
imp 870 901
imp 902 89
imp 903 89
all 904
imp 905 89
imp 705 906
imp 863 907
imp 856 908
all 909
all 910
all 911
all 912
imp 327 750
all 914
all 915
all 916
all 917
= 128 5
imp 919 89
all 920
imp 921 89
* 168 127
s 923
= 7 924
imp 925 89
all 926
imp 927 89
* 1 924
+ 929 5
= 112 930
imp 931 89
all 932
imp 933 89
imp 934 89
imp 928 935
imp 936 89
imp 889 937
imp 874 938
all 939
all 940
imp 941 89
all 942
imp 943 89
imp 922 944
imp 712 945
imp 602 946
all 947
all 948
all 949
all 950
* 168 484
s 952
= 7 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 5
= 536 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 327
imp 614 967
all 968
all 969
imp 970 89
imp 631 971
imp 972 89
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
all 979
all 980
all 981
all 982
* 168 536
s 984
= 7 985
imp 986 89
all 987
imp 988 89
v n9
* 1 985
+ 991 5
= 990 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 989 997
imp 998 89
imp 999 889
imp 874 1000
all 1001
all 1002
= 169 112
imp 1004 89
all 1005
imp 1006 89
= 260 930
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
imp 928 1012
imp 1013 89
imp 1014 889
imp 1007 1015
imp 1003 1016
all 1017
all 1018
all 1019
all 1020
all 1021
all 1022
all 1023
* 112 260
s 1025
+ 1026 1
= 1027 506
imp 1028 89
all 1029
imp 1030 89
+ 511 1025
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 1039 89
imp 503 1040
imp 1041 89
imp 1042 89
imp 392 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
imp 643 1051
all 1052
all 1053
all 1054
* 5 990
s 1056
+ 1057 1
= 1058 403
imp 1059 89
all 1060
imp 1061 89
+ 408 1056
= 127 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1062 1068
imp 1069 89
imp 327 1070
imp 614 1071
all 1072
all 1073
imp 1074 632
imp 1075 89
imp 1076 89
imp 392 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
+ 536 397
= 169 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 1071
all 1091
all 1092
* 260 112
s 1094
+ 1095 1
+ 397 127
s 1097
* 1098 5
s 1099
= 1096 1100
imp 1101 89
all 1102
imp 1103 89
* 1 1100
+ 1105 1094
= 17 1106
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
imp 1104 1111
imp 1112 89
imp 1113 89
imp 1093 1114
imp 1115 89
imp 1116 89
imp 392 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1085 1125
all 1126
all 1127
imp 643 1128
all 1129
all 1130
all 1131
v n10
+ 1133 1
+ 990 1133
* 1135 397
= 1134 1136
imp 1137 89
all 1138
imp 1139 89
+ 990 1
+ 536 990
* 1142 260
= 1141 1143
imp 1140 1144
+ 1136 1
= 1146 1133
imp 1147 89
all 1148
imp 1149 89
imp 1150 191
imp 1151 89
imp 1145 1152
imp 1153 89
+ 990 127
= 1155 1143
imp 1140 1156
= 127 0
imp 1150 1158
imp 1159 89
imp 1157 1160
imp 1161 89
v n11
+ 1163 1
+ 1133 1163
* 1165 484
= 1164 1166
imp 1167 89
all 1168
imp 1169 89
+ 1133 260
= 1171 1136
imp 1170 1172
+ 1166 1
= 1174 1163
imp 1175 89
all 1176
imp 1177 89
= 260 0
imp 1178 1179
imp 1180 89
imp 1173 1181
imp 1182 89
imp 1170 1137
imp 1178 191
imp 1185 89
imp 1184 1186
imp 1187 89
= 260 1
imp 1188 1189
imp 1183 1190
v n12
+ 1192 1
+ 1163 1192
* 1194 536
= 1193 1195
imp 1196 89
all 1197
imp 1198 89
+ 1163 5
= 1200 1166
imp 1199 1201
+ 1195 1
= 1203 1192
imp 1204 89
all 1205
imp 1206 89
imp 1207 222
imp 1208 89
imp 1202 1209
imp 1210 89
imp 1199 1167
imp 1207 191
imp 1213 89
imp 1212 1214
imp 1215 89
imp 1216 104
imp 1211 1217
all 1218
v n13
+ 1192 1220
* 1221 990
= 113 1222
imp 1223 89
all 1224
imp 1225 89
= 18 1195
imp 1226 1227
+ 1222 1
= 1229 112
imp 1230 89
all 1231
imp 1232 89
imp 1233 222
imp 1234 89
imp 1228 1235
imp 1236 89
= 25 1195
imp 1226 1238
imp 1233 191
imp 1240 89
imp 1239 1241
imp 1242 89
imp 1243 104
imp 1237 1244
all 1245
all 1246
hyp
spec 237 1143 1248
spec 1247 990 1249
spec 1219 127 1250
spec 1191 1 1251
mp 1162 1252 1248
= 1164 5
imp 1254 89
all 1255
imp 1256 89
+ 1133 5
= 1258 1
imp 1257 1259
= 8 1163
imp 1261 89
all 1262
imp 1263 89
imp 1264 222
imp 1265 89
imp 1260 1266
imp 1267 89
+ 17 990
* 1269 5
+ 112 1133
* 1271 17
= 1272 1
* 1142 112
* 1274 5
* 1135 127
* 1276 17
= 1277 1
* 1142 148
* 1135 146
* 1135 1
= 1280 1281
= 1 397
+ 1192 1163
= 169 1284
imp 1285 89
all 1286
imp 1287 89
* 5 376
s 1289
+ 1290 1
= 1291 403
imp 1292 89
all 1293
imp 1294 89
+ 408 1289
= 127 1296
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
imp 1295 1301
imp 1302 89
imp 327 1303
imp 1288 1304
all 1305
all 1306
* 397 127
s 1308
+ 1309 1
+ 1133 990
s 1311
* 1312 5
s 1313
= 1310 1314
imp 1315 89
all 1316
imp 1317 89
* 1 1314
+ 1319 1308
= 17 1320
imp 1321 89
all 1322
imp 1323 89
imp 1324 89
imp 1318 1325
imp 1326 89
imp 1327 89
imp 1307 1328
imp 1329 89
imp 1330 89
imp 392 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
imp 1336 89
all 1337
imp 1338 89
s 536
+ 1340 1
= 1341 1314
imp 1342 89
all 1343
imp 1344 89
+ 1319 536
= 17 1346
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
imp 1345 1351
imp 1352 89
imp 1353 89
imp 1307 1354
imp 1355 89
imp 1356 89
imp 392 1357
imp 1358 89
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
all 1363
imp 1364 89
+ 1220 1192
= 169 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 1304
all 1371
all 1372
s 990
+ 1374 1
+ 1163 1133
s 1376
* 1377 5
s 1378
= 1375 1379
imp 1380 89
all 1381
imp 1382 89
* 1 1379
+ 1384 990
= 17 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
imp 1383 1390
imp 1391 89
imp 1392 89
imp 1373 1393
imp 1394 89
imp 1395 89
imp 392 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
= 421 1379
imp 1405 89
all 1406
imp 1407 89
+ 1384 112
= 17 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1408 1414
imp 1415 89
imp 1416 89
imp 1373 1417
imp 1418 89
imp 1419 89
imp 392 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
= 397 1
imp 1428 1429
imp 1404 1430
v n14
+ 1432 1220
= 169 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 1304
all 1438
all 1439
s 1284
* 1441 5
s 1442
= 259 1443
imp 1444 89
all 1445
imp 1446 89
* 1 1443
+ 1448 127
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1447 1454
imp 1455 89
imp 1456 89
imp 1440 1457
imp 1458 89
imp 1459 89
imp 392 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
= 421 1443
imp 1469 89
all 1470
imp 1471 89
+ 1448 112
= 17 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
imp 1472 1478
imp 1479 89
imp 1480 89
imp 1440 1481
imp 1482 89
imp 1483 89
imp 392 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 104
imp 1468 1493
all 1494
imp 535 1304
all 1496
all 1497
imp 1498 661
imp 1499 89
imp 1500 89
imp 392 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1498 571
imp 1510 89
imp 1511 89
imp 392 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 104
imp 1509 1521
all 1522
all 1523
+ 484 397
spec 677 376 1248
spec 1524 1525 1526
spec 1495 260 1527
spec 1431 148 1528
mp 1365 1529 1248
= 169 1163
imp 1531 89
all 1532
imp 1533 89
imp 1534 1304
all 1535
all 1536
* 1374 5
s 1538
= 259 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 127
= 17 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
imp 1552 89
imp 1537 1553
imp 1554 89
imp 1555 89
imp 392 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
= 169 1192
imp 1565 89
all 1566
imp 1567 89
imp 1568 1304
all 1569
all 1570
s 1133
* 1572 5
s 1573
= 421 1574
imp 1575 89
all 1576
imp 1577 89
* 1 1574
+ 1579 112
= 17 1580
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
imp 1578 1585
imp 1586 89
imp 1587 89
imp 1571 1588
imp 1589 89
imp 1590 89
imp 392 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
* 484 112
s 1600
+ 1601 1
= 1602 1379
imp 1603 89
all 1604
imp 1605 89
+ 1384 1600
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1606 1612
imp 1613 89
imp 1614 89
imp 1373 1615
imp 1616 89
imp 1617 89
imp 392 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1599 1626
imp 614 1304
all 1628
all 1629
imp 1630 632
imp 1631 89
imp 1632 89
imp 392 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
+ 1432 397
= 169 1642
imp 1643 89
all 1644
imp 1645 89
imp 1646 1304
all 1647
all 1648
* 536 112
s 1650
+ 1651 1
+ 1192 127
s 1653
* 1654 5
s 1655
= 1652 1656
imp 1657 89
all 1658
imp 1659 89
* 1 1656
+ 1661 1650
= 17 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1660 1667
imp 1668 89
imp 1669 89
imp 1649 1670
imp 1671 89
imp 1672 89
imp 392 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1641 1681
all 1682
+ 479 1
= 1684 1574
imp 1685 89
all 1686
imp 1687 89
+ 1579 397
= 17 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
imp 1696 89
imp 1571 1697
imp 1698 89
imp 1699 89
imp 392 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
= 169 1220
imp 1709 89
all 1710
imp 1711 89
imp 1712 1304
all 1713
all 1714
s 1163
* 1716 5
s 1717
= 421 1718
imp 1719 89
all 1720
imp 1721 89
* 1 1718
+ 1723 112
= 17 1724
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1722 1729
imp 1730 89
imp 1731 89
imp 1715 1732
imp 1733 89
imp 1734 89
imp 392 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
v n15
+ 1744 397
= 169 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 1304
all 1750
all 1751
+ 1220 127
s 1753
* 1754 5
s 1755
= 1096 1756
imp 1757 89
all 1758
imp 1759 89
* 1 1756
+ 1761 1094
= 17 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1760 1767
imp 1768 89
imp 1769 89
imp 1752 1770
imp 1771 89
imp 1772 89
imp 392 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1641 1781
all 1782
all 1783
imp 1743 1784
imp 1090 1304
all 1786
all 1787
imp 1788 1114
imp 1789 89
imp 1790 89
imp 392 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1641 1799
all 1800
all 1801
imp 1641 1802
all 1803
spec 1131 376 1248
spec 1804 484 1805
spec 1785 112 1806
mp 1708 1807 1248
spec 1683 397 1808
spec 1627 5 1809
mp 1564 1810 1248
mp 1339 1530 1811
refl 260
law 1813
subst 1283 260 148 1812 1814
refl 1279
law 1816
subst 1282 148 260 1815 1817
* 112 536
* 5 1819
* 112 990
* 5 1821
+ 1820 1822
= 1 1280
= 1280 1
* 5 112
* 1142 1826
* 17 127
* 1135 1828
= 1829 1
* 536 1826
* 990 1826
+ 1831 1832
* 990 1828
* 1133 1828
+ 1834 1835
= 1836 1
+ 1820 1832
* 127 990
* 17 1839
+ 1840 1835
+ 1840 1
= 1841 1842
= 1835 1
* 990 112
* 5 1845
* 1133 127
* 17 1847
= 1848 70
* 1133 1
* 1 1133
= 1850 1851
spec 66 990 1248
spec 1852 112 1853
refl 1846
law 1855
subst 1849 1845 1821 1854 1856
* 1056 112
* 17 1133
* 1859 1
* 17 1850
= 1860 1861
* 148 1
* 112 59
= 1863 1864
all 1865
spec 86 5 1248
spec 1866 990 1867
spec 1862 112 1868
* 990 5
* 1870 112
* 1133 17
* 1872 127
* 1 127
= 1873 1874
spec 1852 5 1853
refl 1871
law 1877
subst 1875 1870 1056 1876 1878
= 1 1873
* 1872 1
* 1133 70
= 1881 1882
* 1163 5
* 1884 1
* 1163 59
= 1885 1886
all 1887
spec 86 990 1248
spec 1888 5 1889
spec 1883 112 1890
subst 1880 1871 1832 1891 1878
subst 1844 1871 1858 1879 1892
subst 1844 1858 1846 1869 1893
subst 1844 1846 1822 1857 1894
refl 1838
law 1896
subst 1843 1832 1822 1895 1897
+ 1 1835
= 1836 1899
= 1834 1
* 5 1650
* 990 127
* 17 1903
= 1904 70
* 990 1
* 1 990
= 1906 1907
spec 66 536 1248
spec 1908 112 1909
refl 1902
law 1911
subst 1905 1650 1819 1910 1912
* 537 112
* 17 990
* 1915 1
* 17 1906
= 1916 1917
spec 1866 536 1867
spec 1918 112 1919
* 536 5
* 1921 112
* 990 17
* 1923 127
= 1924 1874
spec 1908 5 1909
refl 1922
law 1927
subst 1925 1921 537 1926 1928
= 1 1924
* 1923 1
* 990 70
= 1931 1932
* 1133 5
* 1934 1
* 1133 59
= 1935 1936
all 1937
spec 86 536 1248
spec 1938 5 1939
spec 1933 112 1940
subst 1930 1922 1831 1941 1928
subst 1901 1922 1914 1929 1942
subst 1901 1914 1902 1920 1943
subst 1901 1902 1820 1913 1944
refl 1833
law 1946
subst 1900 1831 1820 1945 1947
subst 1837 1838 1823 1898 1948
+ 1906 1850
= 1281 1950
* 1258 1
+ 1850 59
= 1952 1953
all 1954
spec 80 536 1248
spec 1955 990 1956
spec 1951 1826 1957
subst 1830 1833 1823 1949 1958
* 127 1
= 1960 1874
spec 66 112 1248
spec 1961 5 1962
subst 1282 148 1826 1963 1817
subst 1825 1827 1823 1959 1964
subst 1824 1279 1823 1965 1817
+ 1819 1821
* 1967 5
* 127 1133
+ 1839 1969
* 1970 17
= 1971 1
* 1819 5
* 1821 5
+ 1973 1974
* 1839 17
* 1969 17
+ 1976 1977
= 1978 1
+ 1820 1974
+ 1840 1977
= 1981 1842
= 1977 1
* 112 1056
* 127 1859
= 1985 1
* 1826 990
* 1828 1
* 17 1960
= 1988 1989
spec 1866 112 1867
spec 1990 990 1991
* 148 990
* 146 1133
= 1994 1851
refl 1993
law 1996
subst 1995 148 1826 1963 1997
= 1 1994
* 146 1
* 127 70
= 2000 2001
* 260 5
* 2003 1
* 260 59
= 2004 2005
all 2006
spec 86 112 1248
spec 2007 5 2008
spec 2002 990 2009
subst 1999 1993 1984 2010 1997
subst 1986 1993 1987 1998 2011
subst 1986 1987 1822 1992 2012
* 112 1870
* 127 1872
= 2015 1960
refl 2014
law 2017
subst 2016 1870 1056 1876 2018
* 1969 1
* 127 1850
= 2020 2021
spec 2007 990 2008
spec 2022 5 2023
subst 1983 2014 1984 2019 2024
subst 1983 1984 1822 2013 2025
refl 1980
law 2027
subst 1982 1974 1822 2026 2028
+ 1 1977
= 1978 2030
= 1976 1
* 112 537
* 127 1915
= 2034 1
* 1826 536
spec 1990 536 1991
* 148 536
* 146 990
= 2039 1907
refl 2038
law 2041
subst 2040 148 1826 1963 2042
= 1 2039
spec 2002 536 2009
subst 2044 2038 2033 2045 2042
subst 2035 2038 2036 2043 2046
subst 2035 2036 1820 2037 2047
* 112 1921
* 127 1923
= 2050 1960
refl 2049
law 2052
subst 2051 1921 537 1926 2053
* 1839 1
* 127 1906
= 2055 2056
spec 2007 536 2008
spec 2057 5 2058
subst 2032 2049 2033 2054 2059
subst 2032 2033 1820 2048 2060
refl 1975
law 2062
subst 2031 1973 1820 2061 2063
subst 1979 1980 1823 2029 2064
* 1970 1
+ 2055 2020
= 2066 2067
* 260 1133
+ 2069 5
* 2070 1
* 2069 1
+ 2072 59
= 2071 2073
all 2074
spec 80 1819 1248
spec 2075 1821 2076
spec 2068 5 2077
subst 1972 1975 1823 2065 2078
* 1 17
= 1277 2080
= 1276 1
+ 1650 1845
+ 1903 1847
= 2084 1
+ 1819 1845
+ 1839 1847
+ 1839 1
= 2087 2088
refl 2086
law 2090
subst 2089 1845 1821 1854 2091
+ 1 1847
= 2084 2093
refl 2083
law 2095
subst 2094 1650 1819 1910 2096
subst 2085 2086 1967 2092 2097
spec 1951 112 1957
subst 2082 2083 1967 2098 2099
refl 1275
law 2101
subst 2081 1274 1967 2100 2102
subst 1278 1968 1823 2079 2103
subst 1278 1823 1279 1966 2104
subst 1278 1279 1143 1818 2105
= 1272 2080
= 1271 1
+ 990 17
= 1134 1276
imp 2110 89
all 2111
imp 2112 89
= 2109 1274
imp 2113 2114
+ 1276 1
= 2116 1133
imp 2117 89
all 2118
imp 2119 89
= 17 0
imp 2120 2121
imp 2122 89
imp 2115 2123
imp 2124 89
* 1165 260
= 1164 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 2110
+ 2126 1
= 2132 1163
imp 2133 89
all 2134
imp 2135 89
imp 2136 191
imp 2137 89
imp 2131 2138
imp 2139 89
imp 2140 2131
* 1194 397
= 25 2142
imp 2143 89
all 2144
imp 2145 89
= 8 2126
imp 2146 2147
+ 2142 1
= 2149 17
imp 2150 89
all 2151
imp 2152 89
imp 2153 191
imp 2154 89
imp 2148 2155
imp 2156 89
imp 2157 2148
all 2158
spec 249 1274 1248
spec 2159 990 2160
spec 2141 17 2161
mp 2125 2162 1248
+ 1135 1
= 2164 1276
imp 2165 89
all 2166
imp 2167 89
= 1134 1135
imp 2169 89
all 2170
imp 2171 89
= 1164 1165
imp 2173 89
all 2174
imp 2175 89
+ 1165 1
= 2177 5
imp 2178 89
all 2179
imp 2180 89
imp 2181 1257
imp 2176 2182
= 1193 17
imp 2184 89
all 2185
imp 2186 89
= 1193 5
imp 2188 89
all 2189
imp 2190 89
imp 108 2191
imp 2187 2192
all 2193
spec 125 990 1248
spec 2194 1142 2195
spec 2183 1274 2196
+ 0 1133
+ 2198 1
= 2199 1135
imp 2200 89
all 2201
imp 2202 89
= 1134 2198
imp 2204 89
all 2205
imp 2206 89
+ 0 1163
= 1164 2208
imp 2209 89
all 2210
imp 2211 89
+ 2208 1
= 2213 5
imp 2214 89
all 2215
imp 2216 89
imp 2217 1257
imp 2212 2218
+ 0 990
spec 2194 2220 2195
spec 2219 1142 2221
= 990 2220
= 1133 1
imp 2224 1257
spec 110 990 1248
spec 2225 2220 2226
= 1 2198
spec 3 990 1248
refl 2220
law 2230
subst 2228 2220 990 2229 2231
mp 2223 2227 2232
mp 2207 2222 2233
= 2164 1135
imp 2235 89
all 2236
imp 2237 89
= 2213 1165
imp 2239 89
all 2240
imp 2241 89
imp 2181 2217
imp 2242 2243
+ 0 1192
+ 2245 1
= 2246 17
imp 2247 89
all 2248
imp 2249 89
= 2246 5
imp 2251 89
all 2252
imp 2253 89
imp 108 2254
imp 2250 2255
all 2256
spec 125 2220 1248
spec 2257 1142 2258
spec 2244 1142 2259
= 1134 1133
imp 2261 89
all 2262
imp 2263 89
= 2 990
imp 2265 89
all 2266
imp 2267 89
= 2 1133
imp 2269 89
all 2270
imp 2271 89
= 2213 1258
imp 2273 89
all 2274
imp 2275 89
imp 1257 2276
imp 2272 2277
= 2 1163
imp 2279 89
all 2280
imp 2281 89
+ 0 17
+ 2283 1
= 2284 1200
imp 2285 89
all 2286
imp 2287 89
imp 108 2288
imp 2282 2289
all 2290
= 2 112
imp 2292 89
all 2293
imp 2294 89
= 2284 135
imp 2296 89
all 2297
imp 2298 89
imp 108 2299
imp 2295 2300
all 2301
all 2302
spec 144 0 1248
spec 2303 536 2304
spec 2291 990 2305
spec 2278 990 2306
spec 97 536 1248
mp 2268 2307 2308
spec 92 990 1248
mp 2264 2309 2310
mp 2203 2260 2311
= 1142 1142
= 1135 1
imp 2314 2181
spec 110 1142 1248
spec 2315 1142 2316
refl 1142
law 2318
mp 2313 2317 2319
mp 2238 2312 2320
mp 2203 2234 2321
mp 2172 2197 2322
* 1135 51
+ 2324 1
= 2325 1276
imp 2326 89
all 2327
imp 2328 89
= 2164 2324
imp 2330 89
all 2331
imp 2332 89
* 1165 51
= 2177 2334
imp 2335 89
all 2336
imp 2337 89
+ 2334 1
= 2339 5
imp 2340 89
all 2341
imp 2342 89
imp 2343 2181
imp 2338 2344
+ 1194 1
= 2346 17
imp 2347 89
all 2348
imp 2349 89
= 2346 5
imp 2351 89
all 2352
imp 2353 89
imp 108 2354
imp 2350 2355
all 2356
* 1142 51
spec 125 1142 1248
spec 2357 2358 2359
spec 2345 1274 2360
= 1142 2358
spec 2315 2358 2316
= 1 2324
= 2324 1
* 536 51
* 990 51
+ 2366 2367
* 1133 51
+ 2367 2369
= 2370 1
+ 536 2367
+ 990 2369
= 2373 1141
spec 53 990 1248
refl 2372
law 2376
subst 2374 2367 990 2375 2377
+ 1 2369
= 2370 2379
spec 53 536 1248
refl 2368
law 2382
subst 2380 2366 536 2381 2383
subst 2371 2372 1142 2378 2384
spec 1951 51 1957
subst 2365 2368 1142 2385 2386
refl 2358
law 2388
subst 2364 2358 1142 2387 2389
mp 2362 2363 2390
mp 2333 2361 2391
= 2116 1276
imp 2393 89
all 2394
imp 2395 89
= 2339 2126
imp 2397 89
all 2398
imp 2399 89
= 2132 5
imp 2401 89
all 2402
imp 2403 89
imp 2404 2343
imp 2400 2405
* 1194 51
+ 2407 1
= 2408 17
imp 2409 89
all 2410
imp 2411 89
= 2408 5
imp 2413 89
all 2414
imp 2415 89
imp 108 2416
imp 2412 2417
all 2418
spec 125 2358 1248
spec 2419 1274 2420
spec 2406 1274 2421
= 2177 1165
imp 2423 89
all 2424
imp 2425 89
* 1165 5
= 2339 2427
imp 2428 89
all 2429
imp 2430 89
imp 602 2431
imp 2426 2432
= 2346 1194
imp 2434 89
all 2435
imp 2436 89
* 1194 17
+ 2438 1
* 1194 5
= 2439 2440
imp 2441 89
all 2442
imp 2443 89
imp 108 2444
imp 2437 2445
all 2446
+ 1221 1
= 2448 112
imp 2449 89
all 2450
imp 2451 89
* 1221 17
+ 2453 1
= 2454 148
imp 2455 89
all 2456
imp 2457 89
imp 108 2458
imp 2452 2459
all 2460
all 2461
spec 157 1142 1248
spec 2462 1142 2463
spec 2447 51 2464
spec 2433 112 2465
spec 92 1142 1248
mp 2238 2466 2467
imp 1743 602
imp 1641 602
all 2470
= 450 376
imp 2472 89
all 2473
imp 2474 89
spec 647 376 1248
spec 454 51 1248
mp 2475 2476 2477
spec 2471 484 2478
spec 2469 112 2479
mp 1708 2480 1248
mp 746 2468 2481
mp 2329 2422 2482
= 1274 1274
imp 2082 2404
spec 110 1274 1248
spec 2485 1274 2486
refl 1274
law 2488
mp 2484 2487 2489
mp 2396 2483 2490
mp 2329 2392 2491
mp 2168 2323 2492
mp 2113 2163 2493
+ 1133 112
= 1 2495
+ 1 1133
= 1134 2497
spec 15 990 1248
spec 2498 17 2499
refl 2109
law 2501
subst 2496 2109 1269 2500 2502
subst 2108 2109 1274 2494 2503
refl 1270
law 2505
subst 2107 1269 1274 2504 2506
subst 1273 1275 1143 2106 2507
subst 1268 1270 1143 2508 1248
mp 1154 1253 2509
intro 2510
intro 2511
intro 2512
intro 2513
intro 2514
intro 2515
gen 2516
gen 2517
gen 2518
gen 2519
gen 2520
gen 2521
intro 2522
gen 2523
gen 2524
gen 2525
gen 2526
intro 2527
imp 483 1071
all 2529
all 2530
imp 2531 520
imp 2532 89
imp 2533 89
imp 392 2534
imp 2535 89
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
+ 536 479
= 169 2543
imp 2544 89
all 2545
imp 2546 89
imp 2547 1071
all 2548
all 2549
+ 397 258
s 2551
* 2552 5
s 2553
= 1096 2554
imp 2555 89
all 2556
imp 2557 89
* 1 2554
+ 2559 1094
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2558 2565
imp 2566 89
imp 2567 89
imp 2550 2568
imp 2569 89
imp 2570 89
imp 392 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2542 2579
all 2580
imp 1127 2581
all 2582
imp 396 552
all 2584
all 2585
imp 2586 434
imp 2587 89
imp 2588 89
imp 392 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
+ 484 0
= 169 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 552
all 2603
all 2604
* 127 112
s 2606
+ 2607 1
+ 260 0
s 2609
* 2610 5
s 2611
= 2608 2612
imp 2613 89
all 2614
imp 2615 89
* 1 2612
+ 2617 2606
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2616 2623
imp 2624 89
imp 2625 89
imp 2605 2626
imp 2627 89
imp 2628 89
imp 392 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2597 2637
all 2638
ind 1127
+ 536 0
= 169 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 1071
all 2646
all 2647
+ 397 0
s 2649
* 2650 5
s 2651
= 421 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 112
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2648 2666
imp 2667 89
imp 2668 89
imp 392 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 1 69
= 70 17
= 1 5
imp 396 1071
all 2681
all 2682
imp 2683 434
imp 2684 89
imp 2685 89
imp 392 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 446
spec 448 112 1248
spec 2695 1 2696
mp 2597 2697 1248
refl 1
law 2699
subst 2680 1 51 2698 2700
spec 53 5 1248
subst 2679 51 1 2701 2702
refl 59
law 2704
subst 2678 59 5 2703 2705
imp 874 1071
all 2707
all 2708
+ 261 1
* 281 5
s 2711
= 2710 2712
imp 2713 89
all 2714
imp 2715 89
* 1 2712
+ 2717 260
= 17 2718
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 2716 2723
imp 2724 89
imp 2725 89
imp 2709 2726
imp 2727 89
imp 2728 89
imp 392 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
+ 17 0
+ 112 0
= 1 2739
add0 17
law 2741
refl 2738
law 2743
subst 2740 2738 17 2742 2744
subst 2737 17 2738 2745 1248
subst 2677 5 59 2706 2746
intro 2747
gen 2748
mp 2639 2640 2749
* 5 1133
s 2751
+ 2752 1
= 2753 403
imp 2754 89
all 2755
imp 2756 89
+ 408 2751
= 127 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2757 2763
imp 2764 89
imp 327 2765
imp 535 2766
all 2767
all 2768
imp 2769 571
imp 2770 89
imp 2771 89
imp 392 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
all 2778
imp 2779 89
* 1 260
= 5 2781
imp 2782 89
imp 2780 2783
imp 2784 89
imp 2785 89
all 2786
s 484
= 169 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 2766
all 2793
all 2794
s 261
* 2796 5
s 2797
= 421 2798
imp 2799 89
all 2800
imp 2801 89
* 1 2798
+ 2803 112
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2802 2809
imp 2810 89
imp 2811 89
imp 2795 2812
imp 2813 89
imp 2814 89
imp 392 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
= 169 536
imp 2824 89
all 2825
imp 2826 89
* 5 1163
s 2828
+ 2829 1
= 2830 403
imp 2831 89
all 2832
imp 2833 89
+ 408 2828
= 127 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2834 2840
imp 2841 89
imp 327 2842
imp 2827 2843
all 2844
all 2845
* 479 5
s 2847
= 421 2848
imp 2849 89
all 2850
imp 2851 89
* 1 2848
+ 2853 112
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2852 2859
imp 2860 89
imp 2861 89
imp 2846 2862
imp 2863 89
imp 2864 89
imp 392 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
* 1 397
= 5 2874
imp 2875 89
imp 2873 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2823 2881
imp 483 2843
all 2883
all 2884
imp 2885 520
imp 2886 89
imp 2887 89
imp 392 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
* 5 1192
s 2897
+ 2898 1
= 2899 403
imp 2900 89
all 2901
imp 2902 89
+ 408 2897
= 127 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2903 2909
imp 2910 89
imp 327 2911
imp 535 2912
all 2913
all 2914
imp 2915 571
imp 2916 89
imp 2917 89
imp 392 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
* 1 484
= 5 2927
imp 2928 89
imp 2926 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2896 2934
all 2935
spec 593 127 1248
spec 2936 5 2937
spec 2882 1 2938
mp 2542 2939 1248
+ 990 2788
= 169 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 2766
all 2946
all 2947
+ 484 261
s 2949
* 2950 5
s 2951
= 1310 2952
imp 2953 89
all 2954
imp 2955 89
* 1 2952
+ 2957 1308
= 17 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
imp 2956 2963
imp 2964 89
imp 2965 89
imp 2948 2966
imp 2967 89
imp 2968 89
imp 392 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
+ 1133 1340
= 169 2978
imp 2979 89
all 2980
imp 2981 89
imp 2982 2843
all 2983
all 2984
s 2543
* 2986 5
s 2987
= 421 2988
imp 2989 89
all 2990
imp 2991 89
* 1 2988
+ 2993 112
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2992 2999
imp 3000 89
imp 3001 89
imp 2985 3002
imp 3003 89
imp 3004 89
imp 392 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
* 679 260
* 127 5
* 3015 397
= 3016 1
* 112 2781
* 127 398
= 3019 1960
= 1 17
refl 5
law 3022
subst 3021 5 2781 1248 3023
refl 3018
law 3025
subst 3020 2781 5 3024 3026
* 1 1025
= 1 3019
= 3019 1
* 583 260
* 5 127
* 3032 1
* 5 1960
= 3033 3034
spec 86 1 1248
spec 85 112 3036
spec 3035 260 3037
= 3016 2874
spec 1961 1 1962
refl 3014
law 3041
subst 3039 679 583 3040 3042
= 1 3016
* 3015 1
* 127 59
= 3045 3046
spec 2007 1 2008
spec 3047 260 3048
subst 3044 3014 3018 3049 3042
subst 3030 3014 3031 3043 3050
subst 3030 3031 3028 3038 3051
subst 3029 3018 3028 3052 3026
subst 3017 3031 3028 3038 3043
subst 3017 3028 3018 3053 3054
subst 3017 3018 148 3027 3055
imp 874 2843
all 3057
all 3058
* 484 127
* 3060 990
s 3061
+ 3062 1
= 3063 2712
imp 3064 89
all 3065
imp 3066 89
+ 2717 3061
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3067 3073
imp 3074 89
imp 3075 89
imp 3059 3076
imp 3077 89
imp 3078 89
imp 392 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
s 133
+ 127 168
+ 260 112
s 3090
= 3091 1
+ 17 127
+ 51 3093
+ 260 281
= 1 3095
= 3095 1
+ 51 17
+ 127 3098
+ 51 112
+ 260 3100
= 3101 1
+ 51 133
+ 51 3090
= 3104 450
+ 260 1
+ 1 260
= 3106 3107
spec 15 127 1248
spec 3108 17 3109
refl 3103
law 3111
subst 3105 133 3093 3110 3112
+ 260 450
+ 51 3106
= 3114 3115
+ 397 8
+ 397 1
+ 5 3118
= 3117 3119
all 3120
spec 34 127 1248
spec 3121 51 3122
spec 3116 17 3123
subst 3102 3103 3094 3113 3124
= 3095 3106
= 281 1
+ 17 51
+ 1 112
= 113 3129
spec 15 17 1248
spec 3130 51 3131
+ 112 51
= 1 3133
= 3133 1
s 2738
s 2739
= 3137 193
refl 3136
law 3139
subst 3138 2738 17 2742 3140
addS 17 0
law 3142
subst 3135 3136 168 3141 3143
refl 3128
law 3145
subst 3134 3128 168 3144 3146
subst 3127 3128 3098 3132 3147
refl 3089
law 3149
subst 3126 168 3098 3148 3150
subst 3097 3099 3094 3125 3151
subst 3096 3089 3094 3152 3150
+ 3093 51
+ 112 260
+ 3155 51
= 3156 1
+ 51 127
+ 17 3158
+ 112 450
+ 51 113
= 3160 3161
+ 127 8
+ 5 128
= 3163 3164
all 3165
spec 34 17 1248
spec 3166 51 3167
spec 3162 127 3168
+ 127 51
+ 17 3170
+ 260 51
+ 112 3172
= 3173 113
spec 3108 51 3109
refl 3171
law 3176
subst 3174 3170 3158 3175 3177
+ 3155 1
+ 112 3106
= 3179 3180
+ 127 5
+ 3182 1
= 3183 3163
all 3184
spec 23 17 1248
spec 3185 127 3186
spec 3181 51 3187
subst 3157 3171 3159 3178 3188
subst 3157 3159 3094 3169 3189
s 3093
= 1 3156
+ 3093 0
s 3193
+ 3155 0
s 3195
= 3196 193
add0 3093
law 3198
refl 3194
law 3200
subst 3197 3193 3093 3199 3201
addS 3093 0
law 3203
subst 3157 3194 3191 3202 3204
refl 3154
law 3206
subst 3192 3154 3191 3205 3207
= 3091 193
refl 3088
law 3210
subst 3209 133 3093 3110 3211
subst 3092 3191 3154 3208 3212
subst 3092 3154 3094 3190 3213
subst 3092 3094 3089 3153 3214
+ 990 484
= 169 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 2766
all 3221
all 3222
* 397 112
s 3224
+ 3225 1
+ 484 260
s 3227
* 3228 5
s 3229
= 3226 3230
imp 3231 89
all 3232
imp 3233 89
* 1 3230
+ 3235 3224
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3234 3241
imp 3242 89
imp 3243 89
imp 3223 3244
imp 3245 89
imp 3246 89
imp 392 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
+ 1133 536
= 169 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 2843
all 3261
all 3262
s 1086
* 3264 5
s 3265
= 421 3266
imp 3267 89
all 3268
imp 3269 89
* 1 3266
+ 3271 112
= 17 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3270 3277
imp 3278 89
imp 3279 89
imp 3263 3280
imp 3281 89
imp 3282 89
imp 392 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
s 3256
= 169 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 2843
all 3297
all 3298
s 1821
+ 3300 1
s 3264
* 3302 5
s 3303
= 3301 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 1821
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3299 3318
imp 3319 89
imp 3320 89
imp 392 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3291 3329
imp 614 2912
all 3331
all 3332
imp 3333 632
imp 3334 89
imp 3335 89
imp 392 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 483 2912
all 3345
all 3346
* 112 1133
s 3348
+ 3349 1
= 3350 506
imp 3351 89
all 3352
imp 3353 89
+ 511 3348
= 17 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3354 3360
imp 3361 89
imp 3362 89
imp 3347 3363
imp 3364 89
imp 3365 89
imp 392 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3344 3374
all 3375
spec 1054 260 1248
spec 3376 133 3377
spec 3330 679 3378
= 1602 3266
imp 3380 89
all 3381
imp 3382 89
+ 3271 1600
= 17 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3383 3389
imp 3390 89
imp 3391 89
imp 3263 3392
imp 3393 89
imp 3394 89
imp 392 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
all 3401
imp 3402 89
imp 2873 3403
spec 3404 1 1248
mp 2780 3405 1248
mp 3255 3379 3406
subst 3087 3088 3089 3215 3407
subst 3013 3014 148 3056 3408
intro 3409
mp 2782 1248 1248
intro 3411
intro 3412
mp 2784 1248 3413
intro 3414
dne 3415
mp 2782 3410 3416
intro 3417
mp 2780 1248 1248
intro 3419
intro 3420
mp 2784 1248 3421
intro 3422
dne 3423
mp 2780 3418 3424
intro 3425
mp 2785 3426 1248
mp 2977 1248 3427
intro 3428
gen 3429
mp 2787 2940 3430
intro 3431
dne 3432
intro 3433
gen 3434
intro 3435
gen 3436
mp 2583 2750 3437
intro 3438
gen 3439
gen 3440
gen 3441
mp 1132 2528 3442
intro 3443
imp 2792 552
all 3445
all 3446
* 127 397
s 3448
+ 3449 1
= 3450 2798
imp 3451 89
all 3452
imp 3453 89
+ 2803 3448
= 17 3455
imp 3456 89
all 3457
imp 3458 89
imp 3459 89
imp 3454 3460
imp 3461 89
imp 3462 89
imp 3447 3463
imp 3464 89
imp 3465 89
imp 392 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
= 169 1340
imp 3475 89
all 3476
imp 3477 89
imp 3478 1071
all 3479
all 3480
* 260 484
s 3482
+ 3483 1
s 479
* 3485 5
s 3486
= 3484 3487
imp 3488 89
all 3489
imp 3490 89
* 1 3487
+ 3492 3482
= 17 3493
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 3491 3498
imp 3499 89
imp 3500 89
imp 3481 3501
imp 3502 89
imp 3503 89
imp 392 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
= 7 759
imp 3513 89
all 3514
imp 3515 89
* 1 759
+ 3517 5
= 397 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
imp 3525 327
imp 3478 3526
all 3527
all 3528
imp 3529 89
imp 3500 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
s 2788
* 3538 5
s 3539
= 421 3540
imp 3541 89
all 3542
imp 3543 89
* 1 3540
+ 3545 112
= 17 3546
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3544 3551
imp 3552 89
= 169 1374
imp 3554 89
all 3555
imp 3556 89
imp 889 327
imp 3557 3558
all 3559
all 3560
imp 3561 89
imp 3553 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
= 990 959
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 957 3575
imp 3576 89
imp 3577 327
imp 614 3578
all 3579
all 3580
imp 3581 89
imp 631 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
all 3590
all 3591
spec 982 5 1248
spec 3592 1 3593
spec 980 281 3594
spec 3570 1828 3595
imp 3557 2766
all 3597
all 3598
* 397 536
s 3600
+ 3601 1
= 3602 3540
imp 3603 89
all 3604
imp 3605 89
+ 3545 3600
= 17 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3606 3612
imp 3613 89
imp 3614 89
imp 3599 3615
imp 3616 89
imp 3617 89
imp 392 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
= 169 1572
imp 3627 89
all 3628
imp 3629 89
imp 3630 2843
all 3631
all 3632
* 484 990
s 3634
+ 3635 1
s 1340
* 3637 5
s 3638
= 3636 3639
imp 3640 89
all 3641
imp 3642 89
* 1 3639
+ 3644 3634
= 17 3645
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 3633 3653
imp 3654 89
imp 3655 89
imp 392 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
= 112 385
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
imp 383 3669
imp 3670 89
= 260 320
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 318 3676
imp 3677 89
= 260 2758
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 2757 3683
imp 3684 89
imp 3678 3685
imp 3557 3686
all 3687
all 3688
= 112 3607
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3606 3694
imp 3695 89
imp 3696 89
imp 3689 3697
imp 3698 89
imp 3699 89
imp 3671 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
spec 3662 5 1248
spec 3703 1 1248
* 51 112
s 3708
= 377 3709
imp 3710 89
all 3711
imp 3712 89
* 1 3709
+ 3714 51
= 127 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 3713 3720
imp 3721 89
= 450 479
imp 3723 89
all 3724
imp 3725 89
= 450 2788
imp 3727 89
all 3728
imp 3729 89
* 51 127
s 3731
= 7 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 5
= 260 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
* 51 17
s 3746
= 7 3747
imp 3748 89
all 3749
imp 3750 89
* 1 3747
+ 3752 5
= 112 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
imp 3751 3758
imp 3759 89
imp 3745 3760
imp 3730 3761
spec 3528 0 1248
spec 3762 51 3763
spec 454 260 1248
mp 3726 3764 3765
mp 3722 3766 1248
mp 392 1248 3767
= 5 484
imp 3769 89
* 401 260
s 3771
= 1058 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 1056
= 397 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
+ 401 1
= 3786 1340
imp 3787 89
all 3788
imp 3789 89
s 281
+ 3791 1
= 3792 1374
imp 3793 89
all 3794
imp 3795 89
* 3791 397
s 3797
= 7 3798
imp 3799 89
all 3800
imp 3801 89
* 1 3798
+ 3803 5
= 484 3804
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
imp 3802 3809
imp 3810 89
* 3791 127
s 3812
= 7 3813
imp 3814 89
all 3815
imp 3816 89
* 1 3813
+ 3818 5
= 260 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 3817 3824
imp 3825 89
imp 3811 3826
imp 3796 3827
* 1 536
imp 966 3525
imp 3630 3830
all 3831
spec 3832 6 1248
spec 3828 3829 3833
= 421 5
imp 3835 89
all 3836
imp 3837 89
= 3792 6
imp 3839 89
all 3840
imp 3841 89
imp 3838 3842
spec 175 6 1248
spec 3843 484 3844
mp 2827 3845 1248
mp 3790 3834 3846
= 421 990
imp 3848 89
all 3849
imp 3850 89
* 281 397
s 3852
= 7 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 5
= 484 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
= 2753 3798
imp 3867 89
all 3868
imp 3869 89
+ 3803 2751
= 484 3871
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
imp 3870 3876
imp 3877 89
imp 3866 3878
imp 3851 3879
= 169 1133
imp 3881 89
all 3882
imp 3883 89
* 401 484
s 3885
= 2830 3886
imp 3887 89
all 3888
imp 3889 89
* 1 3886
+ 3891 2828
= 536 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3890 3897
imp 3898 89
imp 966 3899
imp 3884 3900
all 3901
spec 3902 5 1248
spec 3880 1 3903
mp 2827 3904 1248
all 3832
= 169 1716
imp 3907 89
all 3908
imp 3909 89
imp 3910 1000
all 3911
all 3912
= 421 1374
imp 3914 89
all 3915
imp 3916 89
imp 368 3866
imp 3917 3918
imp 3913 3919
s 1192
= 169 3921
imp 3922 89
all 3923
imp 3924 89
* 168 990
s 3926
= 7 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 5
= 1133 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
imp 3940 966
imp 3925 3941
all 3942
all 3943
imp 3525 966
imp 3630 3945
imp 3944 3946
all 3947
* 168 1133
s 3949
= 7 3950
imp 3951 89
all 3952
imp 3953 89
* 1 3950
+ 3955 5
= 1163 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3954 3961
imp 3962 89
imp 3963 999
imp 874 3964
all 3965
all 3966
imp 889 999
imp 1007 3968
imp 3967 3969
all 3970
all 3971
* 168 1163
s 3973
= 7 3974
imp 3975 89
all 3976
imp 3977 89
* 1 3974
+ 3979 5
= 1192 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3978 3985
imp 3986 89
= 1133 882
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 880 3992
imp 3993 89
imp 3987 3994
imp 874 3995
all 3996
all 3997
= 536 930
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 928 4003
imp 4004 89
imp 4005 3940
imp 1007 4006
imp 3998 4007
all 4008
all 4009
all 4010
* 168 1192
s 4012
= 7 4013
imp 4014 89
all 4015
imp 4016 89
* 1 4013
+ 4018 5
= 1220 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4017 4024
imp 4025 89
imp 4026 889
imp 874 4027
all 4028
all 4029
imp 1014 3963
imp 1007 4031
imp 4030 4032
all 4033
all 4034
all 4035
all 4036
= 1432 992
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
imp 989 4042
imp 4043 89
imp 4044 889
imp 874 4045
all 4046
all 4047
= 1192 882
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 880 4053
imp 4054 89
imp 1014 4055
imp 1007 4056
imp 4048 4057
all 4058
all 4059
all 4060
all 4061
all 4062
spec 1023 260 1248
spec 4063 127 4064
spec 4037 112 4065
spec 4011 17 4066
spec 3972 2788 4067
spec 3948 5 4068
spec 3920 1 4069
mp 3906 4070 1248
mp 3478 4071 1248
mp 327 4072 1248
mp 3525 3905 4073
mp 3785 3847 4074
intro 4075
= 25 536
imp 4077 89
all 4078
imp 4079 89
= 17 1
imp 4081 89
imp 4082 3838
imp 121 4083
spec 210 5 1248
spec 4084 484 4085
= 421 6
imp 4087 89
all 4088
imp 4089 89
imp 4090 121
spec 693 5 1248
spec 4091 484 4092
mp 3478 4093 1248
mp 4080 4086 4094
mp 3770 4095 1248
mp 2827 4076 4096
mp 1070 1248 4097
intro 4098
s 1859
+ 4100 1
s 6
* 4102 127
s 4103
= 4101 4104
imp 4105 89
all 4106
imp 4107 89
* 1 4104
+ 4109 1859
= 260 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4108 4115
imp 4116 89
subst 3021 5 484 1248 3023
s 1374
* 4119 127
s 4120
= 2753 4121
imp 4122 89
all 4123
imp 4124 89
* 1 4121
+ 4126 2751
= 260 4127
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
imp 4125 4132
imp 4133 89
* 1340 112
s 4135
= 7 4136
imp 4137 89
all 4138
imp 4139 89
* 1 4136
+ 4141 5
= 127 4142
imp 4143 89
all 4144
imp 4145 89
imp 4146 89
imp 4140 4147
imp 4148 89
+ 2788 1
= 4150 4136
imp 4151 89
all 4152
imp 4153 89
+ 4141 484
= 127 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
imp 4154 4160
imp 4161 89
* 1374 127
s 4163
= 1341 4164
imp 4165 89
all 4166
imp 4167 89
* 1 4164
+ 4169 536
= 260 4170
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
imp 4168 4175
imp 4176 89
= 7 4164
imp 4178 89
all 4179
imp 4180 89
+ 4169 5
= 260 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4181 4187
imp 4188 89
= 484 1
imp 4189 4190
imp 4177 4191
* 1572 260
s 4193
= 169 4194
imp 4195 89
all 4196
imp 4197 89
* 1 4194
+ 4199 17
= 397 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4198 4205
imp 4206 89
= 7 4194
imp 4208 89
all 4209
imp 4210 89
+ 4199 5
= 397 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 104
imp 4207 4220
all 4221
= 169 3853
imp 4223 89
all 4224
imp 4225 89
+ 3858 17
= 484 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
imp 3866 104
imp 4234 4235
all 4236
all 4237
= 536 349
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 347 4243
imp 4244 89
= 536 361
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 360 4250
imp 4251 89
imp 4252 104
imp 4245 4253
all 4254
all 4255
all 4256
spec 374 112 1248
spec 4257 17 4258
spec 4238 484 4259
spec 4222 397 4260
spec 4192 1 4261
* 1340 260
s 4263
= 4150 4264
imp 4265 89
all 4266
imp 4267 89
* 1 4264
+ 4269 484
= 397 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
imp 4268 4275
imp 4276 89
= 1341 1340
imp 4278 89
all 4279
imp 4280 89
= 1375 1374
imp 4282 89
all 4283
imp 4284 89
* 1374 397
s 4286
= 7 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 5
= 484 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
imp 4300 4189
imp 4285 4301
spec 3832 484 1248
spec 4302 397 4303
spec 92 2788 1248
mp 4281 4304 4305
mp 4277 4306 1248
mp 4162 4262 4307
= 169 803
imp 4309 89
all 4310
imp 4311 89
* 1 803
+ 4313 17
= 260 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
subst 4321 5 484 1248 1248
mp 4149 4308 4322
subst 4134 397 1 4323 1248
subst 4117 484 5 4118 4324
mp 1070 1248 4325
intro 4326
mp 3770 4099 4327
intro 4328
dne 4329
intro 4330
intro 4331
gen 4332
gen 4333
mp 3481 1248 4334
mp 3500 4335 1248
intro 4336
mp 3503 3768 4337
intro 4338
mp 3506 3707 4339
intro 4340
mp 3705 3706 4341
intro 4342
intro 4343
mp 3529 1248 1248
intro 4345
intro 4346
mp 3531 1248 4347
intro 4348
dne 4349
mp 3529 4344 4350
intro 4351
mp 3500 1248 1248
intro 4353
intro 4354
mp 3531 1248 4355
intro 4356
dne 4357
mp 3500 4352 4358
intro 4359
mp 3532 4360 1248
mp 3664 1248 4361
intro 4362
gen 4363
mp 3534 1248 4364
intro 4365
dne 4366
mp 3626 1248 4367
intro 4368
gen 4369
mp 3537 3596 4370
intro 4371
dne 4372
intro 4373
mp 631 1248 1248
intro 4375
intro 4376
mp 633 1248 4377
intro 4378
dne 4379
mp 631 4374 4380
intro 4381
mp 617 1248 1248
intro 4383
intro 4384
mp 633 1248 4385
intro 4386
dne 4387
mp 617 4382 4388
intro 4389
mp 634 1248 1248
intro 4391
intro 4392
mp 636 1248 4393
intro 4394
dne 4395
mp 634 4390 4396
intro 4397
mp 392 1248 1248
intro 4399
intro 4400
mp 636 1248 4401
intro 4402
dne 4403
mp 392 4398 4404
intro 4405
mp 637 4406 1248
mp 3512 1248 4407
intro 4408
gen 4409
mp 639 1248 4410
intro 4411
dne 4412
mp 3474 1248 4413
intro 4414
gen 4415
mp 642 1248 4416
intro 4417
dne 4418
intro 4419
gen 4420
gen 4421
gen 4422
mp 1055 3444 4423
intro 4424
* 281 484
s 4426
= 7 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 5
= 536 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 89
all 4441
imp 999 89
all 4443
imp 4444 89
= 1133 320
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 318 4450
imp 4451 89
imp 4452 89
all 4453
imp 4454 89
all 4455
spec 477 397 1248
spec 4456 260 4457
spec 4445 5 4458
= 169 4427
imp 4460 89
all 4461
imp 4462 89
+ 4432 17
= 536 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
* 258 536
s 4472
= 7 4473
imp 4474 89
all 4475
imp 4476 89
* 1 4473
+ 4478 5
= 990 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4477 4484
imp 4485 89
= 169 762
imp 4487 89
all 4488
imp 4489 89
* 1 762
+ 4491 17
= 397 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4490 4497
imp 4498 89
= 7 762
imp 4500 89
all 4501
imp 4502 89
+ 4491 5
= 397 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4503 4509
imp 4510 89
* 258 397
s 4512
= 169 4513
imp 4514 89
all 4515
imp 4516 89
* 1 4513
+ 4518 17
= 484 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4517 4524
imp 4525 89
= 7 4513
imp 4527 89
all 4528
imp 4529 89
+ 4518 5
= 484 4531
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
imp 4530 4536
imp 4537 89
imp 4538 104
imp 4526 4539
* 261 484
s 4541
= 169 4542
imp 4543 89
all 4544
imp 4545 89
* 1 4542
+ 4547 17
= 536 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 4546 4553
imp 4554 89
= 7 4542
imp 4556 89
all 4557
imp 4558 89
+ 4547 5
= 536 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4559 4565
imp 4566 89
imp 4567 104
imp 4555 4568
all 4569
* 281 536
s 4571
= 169 4572
imp 4573 89
all 4574
imp 4575 89
* 1 4572
+ 4577 17
= 990 4578
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
imp 4576 4583
imp 4584 89
= 7 4572
imp 4586 89
all 4587
imp 4588 89
+ 4577 5
= 990 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4589 4595
imp 4596 89
imp 4597 104
imp 4585 4598
all 4599
all 4600
= 1133 349
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 347 4606
imp 4607 89
= 1133 361
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
imp 360 4613
imp 4614 89
imp 4615 104
imp 4608 4616
all 4617
all 4618
all 4619
spec 374 260 1248
spec 4620 127 4621
spec 4601 17 4622
spec 4570 1 4623
spec 4540 5 4624
= 421 127
imp 4626 89
all 4627
imp 4628 89
= 259 260
imp 4630 89
all 4631
imp 4632 89
imp 4486 4538
imp 4633 4634
imp 614 3941
all 4636
spec 4637 17 1248
spec 4635 1 4638
mp 4629 4639 1248
mp 4440 4640 1248
mp 4511 4625 4641
mp 4499 4642 1248
subst 4486 1 5 4643 1248
mp 4471 1248 4644
intro 4645
gen 4646
mp 4442 4459 4647
intro 4648
dne 4649
intro 4650
intro 4651
intro 4652
gen 4653
gen 4654
gen 4655
gen 4656
gen 4657
gen 4658
gen 4659
mp 1024 4425 4660
intro 4661
imp 750 709
imp 602 4663
all 4664
+ 260 17
+ 4666 1
= 4667 5
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
imp 4665 4672
imp 4673 89
imp 4674 89
imp 602 4675
imp 4676 89
imp 4677 89
all 4678
+ 397 112
+ 4680 1
= 4681 5
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
imp 712 4686
imp 4687 89
imp 4688 89
imp 602 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
spec 722 113 1248
spec 4694 5 4695
imp 999 327
imp 535 4697
all 4698
all 4699
imp 4700 89
imp 660 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 966 937
imp 614 4710
all 4711
all 4712
imp 4713 89
all 4714
= 3106 5
imp 4716 89
all 4717
imp 4718 89
= 8 260
imp 4720 89
all 4721
imp 4722 89
imp 4723 709
imp 602 4724
all 4725
= 3118 5
imp 4727 89
all 4728
imp 4729 89
imp 999 937
imp 535 4731
all 4732
all 4733
imp 4734 89
all 4735
imp 4736 89
imp 4730 4737
imp 4726 4738
imp 602 4739
+ 484 1
= 4741 5
imp 4742 89
all 4743
imp 4744 89
imp 3940 937
imp 874 4746
all 4747
all 4748
imp 4749 89
all 4750
imp 4751 89
imp 4745 4752
imp 712 4753
imp 602 4754
all 4755
+ 536 1
= 4757 5
imp 4758 89
all 4759
imp 4760 89
= 1163 882
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 880 4766
imp 4767 89
imp 4768 937
imp 874 4769
all 4770
all 4771
imp 4772 89
all 4773
imp 4774 89
imp 4761 4775
imp 712 4776
imp 602 4777
all 4778
all 4779
spec 950 127 1248
spec 4780 112 4781
spec 4756 17 4782
spec 4740 1 4783
mp 602 4784 1248
mp 4665 4785 1248
= 3106 4666
imp 4787 89
all 4788
imp 4789 89
= 3118 4680
imp 4791 89
all 4792
imp 4793 89
imp 4685 4730
imp 4794 4795
= 4741 17
imp 4797 89
all 4798
imp 4799 89
imp 108 4745
imp 4800 4801
all 4802
spec 125 127 1248
spec 4803 3182 4804
spec 4796 1 4805
= 3182 3182
spec 4788 5 1248
refl 3182
law 4809
mp 4807 4808 4810
intro 4811
mp 4790 4806 4812
mp 4671 4813 1248
mp 4719 4786 4814
= 2710 2848
imp 4816 89
all 4817
imp 4818 89
+ 2853 260
= 17 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4819 4825
imp 4826 89
imp 3940 327
imp 2827 4828
all 4829
all 4830
imp 4831 89
imp 4827 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
* 261 112
s 4841
= 259 4842
imp 4843 89
all 4844
imp 4845 89
* 1 4842
+ 4847 127
= 5 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 4846 4853
imp 4854 89
= 127 3518
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
imp 3516 4860
imp 4861 89
= 112 3518
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 3516 4867
imp 4868 89
imp 4862 4869
imp 535 4870
all 4871
all 4872
imp 4873 89
imp 4855 4874
imp 4875 89
imp 4876 89
all 4877
imp 4723 794
imp 602 4879
all 4880
= 8 397
imp 4882 89
all 4883
imp 4884 89
imp 4885 860
imp 602 4886
all 4887
* 479 127
s 4889
= 169 4890
imp 4891 89
all 4892
imp 4893 89
* 1 4890
+ 4895 17
= 5 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4894 4901
imp 4902 89
= 260 882
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 880 4908
imp 4909 89
imp 4910 896
imp 2827 4911
all 4912
all 4913
imp 4914 89
imp 4903 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 705 4920
imp 4888 4921
imp 856 4922
imp 705 754
imp 602 4924
all 4925
= 5 4492
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4490 4931
imp 4932 89
= 397 959
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 957 4938
imp 4939 89
= 112 959
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 957 4945
imp 4946 89
imp 4940 4947
imp 874 4948
all 4949
all 4950
imp 4951 89
imp 4933 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 750 4957
imp 4926 4958
imp 746 4959
all 4960
spec 912 1 1248
spec 911 5 4962
spec 4961 112 4963
spec 4923 17 4964
mp 598 4965 1248
mp 4881 4966 1248
= 4681 17
imp 4968 89
all 4969
imp 4970 89
= 113 4680
imp 4972 89
all 4973
imp 4974 89
+ 484 127
= 128 4976
imp 4977 89
all 4978
imp 4979 89
+ 4976 1
= 4981 5
imp 4982 89
all 4983
imp 4984 89
imp 4985 922
imp 4980 4986
= 3106 17
imp 4988 89
all 4989
imp 4990 89
imp 108 4719
imp 4991 4992
all 4993
spec 125 17 1248
spec 4994 4666 4995
spec 4987 5 4996
+ 17 260
= 4998 4666
spec 4973 260 1248
spec 3130 260 3131
mp 4999 5000 5001
intro 5002
mp 4975 4997 5003
mp 4971 5004 1248
mp 117 4967 5005
* 2788 5
s 5007
= 1684 5008
imp 5009 89
all 5010
imp 5011 89
* 1 5008
+ 5013 397
= 17 5014
imp 5015 89
all 5016
imp 5017 89
imp 5018 89
imp 5012 5019
imp 5020 89
= 169 990
imp 5022 89
all 5023
imp 5024 89
imp 3963 327
imp 5025 5026
all 5027
all 5028
imp 5029 89
imp 5021 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
spec 5036 1 1248
imp 999 4869
imp 535 5040
all 5041
all 5042
imp 5043 89
imp 4855 5044
imp 5045 89
spec 4835 17 1248
mp 4855 1248 1248
= 421 536
imp 5049 89
all 5050
imp 5051 89
= 260 3859
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 3857 5057
imp 5058 89
= 127 3859
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 3857 5064
imp 5065 89
imp 5059 5066
imp 5052 5067
= 260 959
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 957 5073
imp 5074 89
imp 4940 5075
imp 5025 5076
all 5077
spec 5078 5 1248
spec 5068 1 5079
mp 535 5080 1248
* 281 990
s 5082
= 7 5083
imp 5084 89
all 5085
imp 5086 89
* 1 5083
+ 5088 5
= 1133 5089
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 5087 5094
imp 5095 89
imp 5096 5059
imp 5052 5097
imp 3963 4940
imp 5025 5099
all 5100
spec 5101 5 1248
spec 5098 1 5102
mp 535 5103 1248
mp 999 5104 1248
mp 4862 5081 5105
intro 5106
intro 5107
gen 5108
gen 5109
mp 5043 5048 5110
intro 5111
mp 5046 5047 5112
intro 5113
mp 4837 5039 5114
intro 5115
intro 5116
mp 4873 1248 1248
intro 5118
intro 5119
mp 4875 1248 5120
intro 5121
dne 5122
mp 4873 5117 5123
intro 5124
intro 5048
intro 5126
mp 4875 1248 5127
intro 5128
dne 5129
mp 4855 5125 5130
intro 5131
mp 4876 5132 1248
mp 5038 1248 5133
intro 5134
gen 5135
mp 4878 5006 5136
intro 5137
dne 5138
mp 4840 1248 5139
intro 5140
gen 5141
mp 4715 4815 5142
intro 5143
dne 5144
intro 5145
mp 4671 1248 1248
intro 5147
intro 5148
mp 4673 1248 5149
intro 5150
dne 5151
mp 4671 5146 5152
intro 5153
mp 4665 1248 1248
intro 5155
intro 5156
mp 4673 1248 5157
intro 5158
dne 5159
mp 4665 5154 5160
intro 5161
mp 4674 1248 1248
intro 5163
intro 5164
mp 4676 1248 5165
intro 5166
dne 5167
mp 4674 5162 5168
intro 5169
mp 602 1248 1248
intro 5171
intro 5172
mp 4676 1248 5173
intro 5174
dne 5175
mp 602 5170 5176
intro 5177
mp 4677 5178 1248
mp 4709 1248 5179
intro 5180
gen 5181
mp 4679 4696 5182
intro 5183
dne 5184
gen 5185
gen 5186
gen 5187
gen 5188
mp 983 4662 5189
intro 5190
= 169 127
imp 5192 89
all 5193
imp 5194 89
imp 966 4869
imp 5195 5196
all 5197
all 5198
imp 5199 89
all 5200
imp 5201 89
imp 705 5202
all 5203
= 25 17
imp 5205 89
all 5206
imp 5207 89
spec 5203 5 1248
spec 92 5 1248
mp 5208 5209 5210
intro 5211
= 169 258
imp 5213 89
all 5214
imp 5215 89
imp 5216 5196
all 5217
all 5218
imp 5219 89
all 5220
imp 5221 89
imp 801 5222
imp 5203 5223
all 5224
= 2 17
imp 5226 89
all 5227
imp 5228 89
imp 396 938
all 5230
all 5231
imp 5232 89
all 5233
imp 5234 89
imp 5229 5235
ind 5203
= 0 320
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 318 5242
imp 5243 89
imp 3525 5244
imp 396 5245
all 5246
all 5247
spec 5233 0 1248
= 169 17
imp 5250 89
all 5251
imp 5252 89
spec 181 5 1248
= 421 0
imp 5255 89
all 5256
imp 5257 89
imp 97 3838
imp 5258 5259
= 259 17
imp 5261 89
all 5262
imp 5263 89
= 259 5
imp 5265 89
all 5266
imp 5267 89
imp 108 5268
imp 5264 5269
all 5270
spec 125 6 1248
spec 5271 0 5272
spec 5260 5 5273
mp 396 5274 1248
spec 97 5 1248
mp 5229 5275 5276
mp 5253 5254 5277
intro 5278
dne 5279
intro 5280
intro 5281
gen 5282
gen 5283
mp 5248 5249 5284
intro 5285
intro 5286
mp 5236 5237 5287
mp 705 1248 1248
= 169 261
imp 5290 89
all 5291
imp 5292 89
imp 999 896
imp 5293 5294
all 5295
all 5296
imp 5297 89
all 5298
imp 5299 89
imp 3866 89
all 5301
imp 966 89
all 5303
imp 5304 89
= 990 320
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 318 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
all 5315
spec 477 260 1248
spec 5316 127 5317
spec 5305 5 5318
imp 3940 4947
imp 483 5320
all 5321
all 5322
imp 5323 89
all 5324
imp 5325 89
* 258 260
s 5327
= 169 5328
imp 5329 89
all 5330
imp 5331 89
* 1 5328
+ 5333 17
= 5 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5332 5339
imp 5340 89
imp 5075 4947
imp 614 5342
all 5343
all 5344
imp 5345 89
imp 5341 5346
imp 5347 89
imp 5348 89
all 5349
= 450 260
imp 5351 89
all 5352
imp 5353 89
= 59 397
imp 5355 89
all 5356
imp 5357 89
imp 4723 5358
imp 602 5359
all 5360
* 261 397
s 5362
= 169 5363
imp 5364 89
all 5365
imp 5366 89
* 1 5363
+ 5368 17
= 5 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5367 5374
imp 5375 89
= 397 992
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
imp 989 5381
imp 5382 89
= 112 992
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 989 5388
imp 5389 89
imp 5383 5390
imp 535 5391
all 5392
all 5393
imp 5394 89
imp 5376 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 4723 5400
imp 5361 5401
imp 5354 5402
= 450 397
imp 5404 89
all 5405
imp 5406 89
= 59 484
imp 5408 89
all 5409
imp 5410 89
imp 705 5411
imp 602 5412
all 5413
= 5 4464
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 4463 5419
imp 5420 89
= 484 3933
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 3931 5426
imp 5427 89
= 112 3933
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 3931 5433
imp 5434 89
imp 5428 5435
imp 874 5436
all 5437
all 5438
imp 5439 89
imp 5421 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 4885 5445
imp 5414 5446
imp 5407 5447
all 5448
= 536 882
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 880 5454
imp 5455 89
imp 5456 896
imp 874 5457
all 5458
all 5459
imp 5460 89
imp 870 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 705 5466
imp 863 5467
imp 856 5468
all 5469
all 5470
spec 912 5 1248
spec 5471 112 5472
spec 5449 17 5473
spec 5403 1 5474
mp 746 5475 1248
= 8 484
imp 5477 89
all 5478
imp 5479 89
imp 5480 5358
imp 602 5481
spec 5482 1 1248
mp 602 5483 1248
= 128 397
imp 5485 89
all 5486
imp 5487 89
= 25 260
imp 5489 89
all 5490
imp 5491 89
imp 4719 108
imp 5492 5493
spec 125 1 1248
spec 124 112 5495
spec 5494 260 5496
mp 750 5497 1248
mp 5488 5498 1248
mp 4885 5484 5499
intro 5500
intro 5501
gen 5502
mp 757 5476 5503
= 4741 127
imp 5505 89
all 5506
imp 5507 89
imp 4761 108
imp 4080 5509
spec 124 397 5495
spec 5510 112 5511
* 258 484
s 5513
= 7 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 5
= 536 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
= 8 536
imp 5528 89
all 5529
imp 5530 89
imp 5527 5531
= 8 990
imp 5533 89
all 5534
imp 5535 89
imp 999 5536
all 5537
= 8 1133
imp 5539 89
all 5540
imp 5541 89
imp 4452 5542
all 5543
all 5544
spec 917 397 1248
spec 5545 260 5546
spec 5538 17 5547
spec 5532 1 5548
mp 3866 5549 1248
mp 5480 5512 5550
mp 5508 5551 1248
mp 750 5504 5552
imp 3963 5390
imp 2792 5554
all 5555
all 5556
imp 5557 89
all 5558
imp 5559 89
spec 5558 1 1248
= 5 260
imp 5562 89
= 421 484
imp 5564 89
all 5565
imp 5566 89
= 397 4590
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
imp 4589 5572
imp 5573 89
= 127 4590
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 4589 5579
imp 5580 89
imp 5574 5581
imp 5567 5582
= 260 3933
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 3931 5588
imp 5589 89
imp 5428 5590
imp 2827 5591
all 5592
spec 5593 5 1248
spec 5583 1 5594
mp 614 5595 1248
* 281 1133
s 5597
= 7 5598
imp 5599 89
all 5600
imp 5601 89
* 1 5598
+ 5603 5
= 1163 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5602 5609
imp 5610 89
imp 5611 5574
imp 5567 5612
imp 3987 5428
imp 2827 5614
all 5615
spec 5616 5 1248
spec 5613 1 5617
mp 614 5618 1248
mp 3940 5619 1248
mp 5075 5596 5620
intro 5621
= 25 397
imp 5623 89
all 5624
imp 5625 89
spec 4084 260 4085
spec 4091 260 4092
mp 483 5628 1248
mp 5626 5627 5629
mp 5563 5630 1248
mp 614 5622 5631
mp 4947 1248 5632
intro 5633
* 6 536
s 5635
= 169 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 17
= 127 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
subst 3021 5 260 1248 3023
* 479 990
s 5651
= 7 5652
imp 5653 89
all 5654
imp 5655 89
* 1 5652
+ 5657 5
= 1133 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5656 5663
imp 5664 89
* 2788 536
s 5666
= 7 5667
imp 5668 89
all 5669
imp 5670 89
* 1 5667
+ 5672 5
= 127 5673
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5671 5678
imp 5679 89
= 259 5652
imp 5681 89
all 5682
imp 5683 89
+ 5657 127
= 1133 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5684 5690
imp 5691 89
* 2788 1133
s 5693
= 2710 5694
imp 5695 89
all 5696
imp 5697 89
* 1 5694
+ 5699 260
= 1163 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5698 5705
imp 5706 89
= 7 5694
imp 5708 89
all 5709
imp 5710 89
+ 5699 5
= 1163 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
= 127 1
imp 5719 5720
imp 5707 5721
* 1340 1163
s 5723
= 169 5724
imp 5725 89
all 5726
imp 5727 89
* 1 5724
+ 5729 17
= 1192 5730
imp 5731 89
all 5732
imp 5733 89
imp 5734 89
imp 5728 5735
imp 5736 89
= 7 5724
imp 5738 89
all 5739
imp 5740 89
+ 5729 5
= 1192 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5741 5747
imp 5748 89
imp 5749 104
imp 5737 5750
all 5751
* 281 1192
s 5753
= 169 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 17
= 1220 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
= 7 5754
imp 5768 89
all 5769
imp 5770 89
+ 5759 5
= 1220 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5771 5777
imp 5778 89
imp 5779 104
imp 5767 5780
all 5781
all 5782
= 1432 349
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 347 5788
imp 5789 89
= 1432 361
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
imp 360 5795
imp 5796 89
imp 5797 104
imp 5790 5798
all 5799
all 5800
all 5801
spec 374 990 1248
spec 5802 536 5803
spec 5783 260 5804
spec 5752 112 5805
spec 5722 1 5806
mp 5692 5807 1248
mp 5665 5808 1248
subst 5680 112 1 5809 1248
intro 5810
* 6 1133
s 5812
= 169 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 17
= 1163 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
subst 1283 260 5 5650 1814
subst 5826 5 260 5827 1248
mp 5665 5811 5828
subst 5649 260 5 5650 5829
mp 4947 1248 5830
intro 5831
mp 5563 5634 5832
intro 5833
dne 5834
intro 5835
intro 5836
gen 5837
gen 5838
mp 5323 5561 5839
intro 5840
intro 5841
mp 5345 1248 1248
intro 5843
intro 5844
mp 5347 1248 5845
intro 5846
dne 5847
mp 5345 5842 5848
intro 5849
mp 5341 1248 1248
intro 5851
intro 5852
mp 5347 1248 5853
intro 5854
dne 5855
mp 5341 5850 5856
intro 5857
mp 5348 5858 1248
mp 5560 1248 5859
intro 5860
gen 5861
mp 5350 5553 5862
intro 5863
dne 5864
mp 5326 1248 5865
intro 5866
gen 5867
mp 5302 5319 5868
intro 5869
dne 5870
mp 5300 1248 5871
intro 5872
gen 5873
mp 5201 5289 5874
intro 5875
dne 5876
intro 5877
= 25 168
imp 5879 89
all 5880
imp 5881 89
imp 186 108
imp 5882 5883
spec 124 193 5495
spec 5884 17 5885
spec 102 1 1248
mp 102 5886 5887
mp 801 5888 1248
mp 705 5878 5889
intro 5890
intro 5891
gen 5892
mp 5225 5288 5893
mp 5204 5212 5894
intro 5895
intro 5896
intro 5897
gen 5898
gen 5899
gen 5900
gen 5901
mp 951 5191 5902
intro 5903
mp 324 1248 1248
intro 5905
intro 5906
mp 326 1248 5907
intro 5908
dne 5909
+ 5 319
= 5911 127
spec 5490 319 1248
* 5 343
+ 17 5914
= 5915 1
= 1 260
refl 127
law 5918
subst 5917 127 320 1248 5919
= 25 42
spec 15 5 1248
spec 5921 319 5922
subst 5916 320 127 5920 5923
mp 5912 5913 5924
intro 5925
mp 5492 1248 5926
intro 5927
gen 5928
mp 323 5910 5929
intro 5930
dne 5931
intro 5932
gen 5933
gen 5934
gen 5935
gen 5936
mp 918 5904 5937
intro 5938
= 7 127
imp 5940 89
all 5941
imp 5942 89
* 6 260
s 5944
* 5945 1
* 5328 17
s 5947
= 5946 5948
imp 5949 89
all 5950
imp 5951 89
imp 5943 5952
all 5953
imp 5954 89
all 5955
imp 204 754
imp 602 5957
all 5958
* 6 397
s 5960
* 5961 1
* 3853 17
s 5963
= 5962 5964
imp 5965 89
all 5966
imp 5967 89
imp 801 5968
all 5969
imp 5970 89
all 5971
imp 5972 89
imp 5959 5973
imp 746 5974
spec 818 17 1248
spec 5975 5 5976
mp 856 5977 1248
mp 863 5978 1248
= 421 5328
imp 5980 89
all 5981
imp 5982 89
+ 5333 112
= 5 5984
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
imp 5983 5989
imp 5990 89
imp 966 4947
imp 614 5992
all 5993
all 5994
imp 5995 89
imp 5991 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
* 343 5
s 6002
* 342 260
+ 6004 17
* 6003 6005
+ 260 6006
= 6007 349
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 347 6012
imp 6013 89
* 5363 112
s 6015
* 5362 484
+ 6017 127
* 6016 6018
+ 484 6019
= 6020 882
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 880 6025
imp 6026 89
imp 889 6027
imp 874 6028
all 6029
all 6030
imp 6031 89
imp 6014 6032
imp 6033 89
s 328
* 313 127
+ 6036 5
* 6035 6037
+ 127 6038
spec 5999 6039 1248
= 25 342
imp 6041 89
all 6042
imp 6043 89
imp 121 4090
spec 175 5 1248
spec 6045 313 6046
= 128 342
imp 6048 89
all 6049
imp 6050 89
= 25 127
imp 6052 89
all 6053
imp 6054 89
= 113 260
imp 6056 89
all 6057
imp 6058 89
imp 4719 121
imp 6059 6060
= 128 17
imp 6062 89
all 6063
imp 6064 89
imp 108 922
imp 6065 6066
all 6067
spec 125 5 1248
spec 6068 112 6069
spec 6061 313 6070
mp 6055 6071 1248
+ 3731 1
= 6073 342
imp 6074 89
all 6075
imp 6076 89
= 128 3731
imp 6078 89
all 6079
imp 6080 89
* 51 260
= 3106 6082
imp 6083 89
all 6084
imp 6085 89
+ 6082 1
= 6087 5
imp 6088 89
all 6089
imp 6090 89
imp 6091 4719
imp 6086 6092
= 3118 17
imp 6094 89
all 6095
imp 6096 89
imp 108 4730
imp 6097 6098
all 6099
spec 125 112 1248
spec 6100 3708 6101
spec 6093 313 6102
= 112 3708
imp 5720 4719
spec 110 112 1248
spec 6105 3708 6106
= 1 3731
spec 56 112 1248
refl 3708
law 6110
subst 6108 3708 112 6109 6111
mp 6104 6107 6112
mp 6081 6103 6113
= 128 127
imp 6115 89
all 6116
imp 6117 89
= 450 281
imp 6119 89
all 6120
imp 6121 89
= 450 258
imp 6123 89
all 6124
imp 6125 89
= 6087 266
imp 6127 89
all 6128
imp 6129 89
imp 4719 6130
imp 6126 6131
= 450 261
imp 6133 89
all 6134
imp 6135 89
+ 3746 1
= 6137 556
imp 6138 89
all 6139
imp 6140 89
imp 108 6141
imp 6136 6142
all 6143
= 6137 148
imp 6145 89
all 6146
imp 6147 89
imp 108 6148
imp 856 6149
all 6150
all 6151
spec 157 51 1248
spec 6152 168 6153
spec 6144 112 6154
spec 6132 112 6155
spec 454 17 1248
mp 6122 6156 6157
spec 92 112 1248
mp 6118 6158 6159
mp 6077 6114 6160
mp 6051 6072 6161
mp 6044 6047 6162
mp 347 1248 6163
* 1 6037
+ 6165 127
* 6166 314
+ 6167 5
= 6039 6168
spec 6009 6166 1248
s 833
* 6171 6005
+ 260 6172
* 1 6005
+ 6174 260
* 6175 343
+ 6176 17
= 6173 6177
* 5328 1
s 6179
* 5327 397
+ 6181 5
* 6180 6182
+ 397 6183
* 1 6182
+ 6185 397
* 6186 5328
+ 6187 5
= 6184 6188
all 6189
* 5363 1
s 6191
* 5362 17
+ 6193 5
* 6192 6194
+ 17 6195
* 1 6194
+ 6197 17
* 6198 5363
+ 6199 5
= 6196 6200
all 6201
all 6202
spec 831 313 1248
spec 6203 127 6204
spec 6190 5 6205
spec 6178 1 6206
mp 6169 6170 6207
intro 6208
mp 6011 6164 6209
intro 6210
mp 6014 1248 6211
* 876 1
= 6213 6019
imp 6214 89
all 6215
imp 6216 89
* 4427 1
= 6218 5
imp 6219 89
all 6220
imp 6221 89
+ 536 5
= 6223 4464
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 4463 6228
imp 6229 89
imp 6222 6230
imp 4471 6231
+ 6181 112
* 5948 6233
= 169 4473
imp 6235 89
all 6236
imp 6237 89
+ 4478 17
= 990 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
* 4473 1
= 6247 5
imp 6248 89
all 6249
imp 6250 89
+ 990 5
= 6252 6239
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6238 6257
imp 6258 89
imp 6251 6259
imp 6246 6260
all 6261
= 169 5083
imp 6263 89
all 6264
imp 6265 89
+ 5088 17
= 1133 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6266 6272
imp 6273 89
* 5083 1
= 6275 5
imp 6276 89
all 6277
imp 6278 89
= 1258 6267
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6266 6284
imp 6285 89
imp 6279 6286
imp 6274 6287
all 6288
all 6289
= 1163 349
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 347 6295
imp 6296 89
= 1200 349
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
imp 347 6302
imp 6303 89
imp 837 6304
imp 6297 6305
all 6306
all 6307
all 6308
spec 851 397 1248
spec 6309 260 6310
spec 6290 5 6311
spec 6262 1 6312
spec 6232 6234 6313
mp 889 6314 1248
= 6213 6016
imp 6316 89
all 6317
imp 6318 89
* 479 484
s 6320
* 6321 127
s 6322
= 6218 6323
imp 6324 89
all 6325
imp 6326 89
* 6323 5
= 6218 6328
imp 6329 89
all 6330
imp 6331 89
imp 6327 6332
= 6247 17
imp 6334 89
all 6335
imp 6336 89
= 6247 69
imp 6338 89
all 6339
imp 6340 89
imp 6337 6341
all 6342
spec 690 5945 1248
spec 6343 5948 6344
spec 6333 6233 6345
= 7 397
imp 6347 89
all 6348
imp 6349 89
* 6 484
s 6351
* 6352 1
= 6353 6323
imp 6354 89
all 6355
imp 6356 89
imp 6350 6357
spec 6358 5 1248
mp 874 6359 1248
mp 6319 6346 6360
mp 6217 6315 6361
intro 6362
intro 6363
gen 6364
gen 6365
mp 6031 6212 6366
intro 6367
mp 6034 6040 6368
intro 6369
mp 6001 1248 6370
intro 6371
gen 6372
mp 5956 5979 6373
intro 6374
dne 6375
intro 6376
intro 6377
intro 6378
gen 6379
gen 6380
gen 6381
gen 6382
mp 913 5939 6383
intro 6384
mp 347 1248 1248
intro 6386
intro 6387
mp 355 1248 6388
intro 6389
dne 6390
mp 347 1248 6391
mp 353 1248 1248
intro 6393
intro 6394
mp 355 1248 6395
intro 6396
dne 6397
+ 397 17
= 6399 5984
imp 6400 89
all 6401
imp 6402 89
= 6179 17
imp 6404 89
all 6405
+ 484 112
+ 5368 127
= 6407 6408
imp 6409 89
all 6410
imp 6411 89
* 8 5328
+ 6413 112
= 6399 6414
spec 6410 8 1248
* 18 5363
+ 6417 127
= 3129 6418
* 5 5328
+ 6420 112
= 1 484
refl 397
law 6423
subst 6422 397 6421 1248 6424
* 17 5363
+ 6426 127
+ 6427 1
= 6428 6418
= 1 112
* 5363 5
= 1 6431
refl 6179
law 6433
subst 6432 6179 17 1248 6434
refl 17
law 6436
subst 6430 17 6179 6435 6437
+ 6427 6431
= 6439 1
* 127 260
* 1 6441
* 5 6441
* 5 260
+ 6444 112
+ 6443 6445
+ 5 6446
+ 2781 6447
+ 6442 6448
+ 1 6449
= 1 6418
= 6418 1
+ 6443 6444
+ 5 6453
+ 2781 6454
+ 6442 6455
+ 1 6456
+ 6457 112
* 260 397
* 5 6459
* 17 6459
* 17 397
+ 6461 6462
+ 17 6463
+ 398 6464
+ 6460 6465
+ 5 6466
+ 6467 127
= 6468 1
+ 6456 112
+ 1 6470
+ 6466 127
+ 5 6472
= 6473 8
= 6472 1
+ 6455 112
+ 6442 6476
+ 6465 127
+ 6460 6478
+ 6460 1
= 6479 6480
= 6478 1
+ 6454 112
+ 2781 6483
+ 6464 127
+ 398 6485
+ 398 1
= 6486 6487
= 6485 1
+ 6453 112
+ 5 6490
+ 6463 127
+ 17 6492
= 6493 25
+ 6463 1
+ 6462 1
+ 6461 6496
= 6495 6497
* 397 484
* 112 6499
+ 6500 5
+ 6501 1
+ 6500 8
= 6502 6503
all 6504
spec 23 6443 1248
spec 6505 6444 6506
spec 6498 112 6507
refl 6491
law 6509
subst 6494 6490 6446 6508 6510
+ 6464 1
+ 17 6495
= 6512 6513
+ 112 8
= 159 6515
all 6516
spec 23 5 1248
spec 6517 6453 6518
spec 6514 112 6519
subst 6489 6491 6447 6511 6520
refl 6484
law 6522
subst 6488 6483 6447 6521 6523
+ 6465 1
+ 398 6512
= 6525 6526
* 17 484
+ 6528 5
+ 6529 1
+ 6528 8
= 6530 6531
all 6532
spec 23 2781 1248
spec 6533 6454 6534
spec 6527 112 6535
subst 6482 6484 6448 6524 6536
refl 6477
law 6538
subst 6481 6476 6448 6537 6539
+ 6466 1
+ 6460 6525
= 6541 6542
* 17 6499
+ 6544 5
+ 6545 1
+ 6544 8
= 6546 6547
all 6548
spec 23 6442 1248
spec 6549 6455 6550
spec 6543 112 6551
subst 6475 6477 6449 6540 6552
refl 6471
law 6554
subst 6474 6470 6449 6553 6555
+ 6467 1
+ 5 6541
= 6557 6558
spec 23 1 1248
spec 22 6456 6560
spec 6559 112 6561
subst 6469 6471 6450 6556 6562
+ 1 127
= 6418 6564
= 6417 1
+ 6441 260
+ 51 6567
* 13 6568
+ 5 17
+ 6459 397
+ 51 6571
* 6570 6572
= 6573 1
+ 6442 2781
+ 1 6575
+ 6576 6454
+ 6460 398
+ 5 6578
+ 6579 6464
= 6580 1
+ 6575 6454
+ 1 6582
+ 6578 6464
+ 5 6584
= 6585 8
+ 6578 1
+ 6460 6487
= 6587 6588
spec 6549 2781 6550
spec 6589 6454 6590
refl 6583
law 6592
subst 6586 6582 6456 6591 6593
+ 6579 1
+ 5 6587
= 6595 6596
spec 22 6575 6560
spec 6597 6454 6598
subst 6581 6583 6457 6594 6599
* 1 6568
* 5 6568
+ 6601 6602
* 5 6572
* 17 6572
+ 6604 6605
= 6606 1
+ 6576 6602
+ 6579 6605
= 6609 6595
= 6605 1
* 5 51
* 5 6567
+ 6612 6613
* 17 51
* 17 6571
+ 6615 6616
= 6617 1
+ 5 6613
+ 17 6616
= 6620 25
+ 6459 1
* 17 6622
+ 6461 70
= 6623 6624
* 112 8
+ 148 679
= 6626 6627
all 6628
spec 74 5 1248
spec 6629 6441 6630
spec 6625 260 6631
refl 6619
law 6633
subst 6621 6613 6453 6632 6634
+ 1 6616
= 6617 6636
refl 6614
law 6638
subst 6637 6612 5 2702 6639
subst 6618 6619 6454 6635 6640
* 17 450
+ 6615 70
= 6642 6643
spec 6629 51 6630
spec 6644 6567 6645
subst 6611 6614 6454 6641 6646
refl 6608
law 6648
subst 6610 6602 6454 6647 6649
+ 1 6605
= 6606 6651
= 6604 1
* 1 6567
+ 52 6654
* 5 6571
+ 6612 6656
= 6657 1
+ 1 6654
+ 5 6656
= 6660 8
* 5 6622
+ 6460 59
= 6662 6663
spec 74 1 1248
spec 73 6441 6665
spec 6664 260 6666
refl 6659
law 6668
subst 6661 6654 6575 6667 6669
+ 1 6656
= 6657 6671
spec 53 1 1248
refl 6655
law 6674
subst 6672 52 1 6673 6675
subst 6658 6659 6576 6670 6676
* 5 450
+ 6612 59
= 6678 6679
spec 73 51 6665
spec 6680 6567 6681
subst 6653 6655 6576 6677 6682
refl 6603
law 6684
subst 6652 6601 6576 6683 6685
subst 6607 6608 6577 6650 6686
* 6570 1
+ 59 70
= 6688 6689
spec 80 1 1248
spec 79 5 6691
spec 6690 6568 6692
subst 6574 6603 6577 6687 6693
subst 6574 6577 6457 6600 6694
* 13 5328
* 6570 5363
= 6697 6688
= 5363 1
+ 6567 51
+ 6571 51
= 6701 1
+ 51 260
+ 6441 6703
+ 6459 450
+ 51 6622
= 6705 6706
+ 6499 8
+ 6499 1
+ 5 6709
= 6708 6710
all 6711
spec 34 6441 1248
spec 6712 51 6713
spec 6707 260 6714
+ 6441 3172
+ 397 51
+ 6459 6717
= 6718 6622
+ 1 397
= 3118 6720
spec 15 260 1248
spec 6721 51 6722
refl 6716
law 6724
subst 6719 3172 6703 6723 6725
+ 6571 1
+ 6459 3118
= 6727 6728
+ 6499 5
+ 6730 1
= 6731 6708
all 6732
spec 23 6441 1248
spec 6733 260 6734
spec 6729 51 6735
subst 6702 6716 6704 6726 6736
subst 6702 6704 6568 6715 6737
s 6567
= 1 6701
+ 6567 0
s 6741
+ 6571 0
s 6743
= 6744 193
add0 6567
law 6746
refl 6742
law 6748
subst 6745 6741 6567 6747 6749
addS 6567 0
law 6751
subst 6702 6742 6739 6750 6752
refl 6700
law 6754
subst 6740 6700 6739 6753 6755
= 5363 193
= 5362 1
* 3158 260
* 6703 397
= 6760 1
+ 260 6441
spec 6721 6441 6722
+ 6082 6441
* 51 397
+ 6765 6459
+ 1 6459
= 6766 6767
spec 56 260 1248
refl 6764
law 6770
subst 6768 6082 260 6769 6771
* 6703 1
* 260 1
+ 55 6774
= 6773 6775
+ 51 5
* 6777 1
+ 55 59
= 6778 6779
all 6780
spec 80 51 1248
spec 6781 127 6782
spec 6776 260 6783
subst 6761 6764 6762 6772 6784
subst 6761 6762 6567 6763 6785
= 5362 2874
= 261 1
= 1 3172
= 3172 1
+ 127 0
s 6791
= 2610 193
add0 127
law 6794
refl 6792
law 6796
subst 6793 6791 127 6795 6797
addS 127 0
law 6799
subst 6790 6792 258 6798 6800
refl 3170
law 6802
subst 6789 3170 258 6801 6803
subst 6788 3170 3158 3175 6804
refl 5327
law 6806
subst 6787 258 3158 6805 6807
subst 6758 6759 6567 6786 6808
refl 5328
law 6810
subst 6757 5327 6567 6809 6811
subst 6699 6739 6700 6756 6812
subst 6699 6700 6568 6738 6813
refl 6696
law 6815
subst 6698 5328 6568 6814 6816
= 6417 5368
spec 5921 1 5922
refl 6413
law 6820
subst 6818 8 13 6819 6821
subst 6566 6696 6569 6817 6822
subst 6566 6569 6457 6695 6823
refl 6414
law 6825
subst 6565 6413 6457 6824 6826
subst 6452 6458 6450 6563 6827
subst 6451 6414 6450 6828 6826
+ 6447 6576
+ 6462 127
+ 6461 6831
+ 17 6832
+ 6833 6579
= 6834 1
+ 2781 6446
+ 6442 6836
+ 1 6837
+ 5 6838
+ 398 6832
+ 6460 6840
+ 5 6841
+ 17 6842
= 6843 1
+ 5 6837
+ 1 6845
+ 17 6841
+ 5 6847
= 6848 8
= 6847 1
+ 5 6836
+ 6442 6851
+ 17 6840
+ 6460 6853
= 6854 6480
+ 17 6487
+ 398 25
= 6856 6857
+ 5 113
= 6515 6859
all 6860
spec 34 5 1248
spec 6861 2781 6862
spec 6858 6446 6863
refl 6852
law 6865
subst 6855 6851 6448 6864 6866
+ 17 6480
+ 6460 25
= 6868 6869
spec 6861 6442 6862
spec 6870 6836 6871
subst 6850 6852 6449 6867 6872
refl 6846
law 6874
subst 6849 6845 6449 6873 6875
spec 6861 1 6862
spec 32 6837 6877
subst 6844 6846 6450 6876 6878
+ 6446 6576
+ 5 6880
+ 6832 6579
+ 17 6882
= 6883 25
= 6882 1
+ 2781 6445
+ 6442 6886
+ 1 6887
+ 6443 6888
+ 398 6831
+ 6460 6890
+ 5 6891
+ 6461 6892
= 6893 1
+ 6443 6887
+ 1 6895
+ 6461 6891
+ 5 6897
= 6898 8
= 6897 1
+ 6443 6886
+ 6442 6901
+ 6461 6890
+ 6460 6903
= 6904 6480
+ 6461 6487
+ 6461 1
+ 398 6907
= 6906 6908
+ 6500 1
+ 5 6910
= 6503 6911
all 6912
spec 34 6443 1248
spec 6913 2781 6914
spec 6909 6445 6915
refl 6902
law 6917
subst 6905 6901 6836 6916 6918
+ 6461 6480
+ 6460 6907
= 6920 6921
spec 6913 6442 6914
spec 6922 6886 6923
subst 6900 6902 6837 6919 6924
refl 6896
law 6926
subst 6899 6895 6837 6925 6927
+ 6461 8
+ 5 6907
= 6929 6930
spec 6913 1 6914
spec 6931 6887 6932
subst 6894 6896 6838 6928 6933
+ 6445 6576
+ 6443 6935
+ 6831 6579
+ 6461 6937
= 6938 6907
= 6937 1
+ 2781 112
+ 6442 6941
+ 1 6942
+ 6444 6943
+ 398 127
+ 6460 6945
+ 5 6946
+ 6462 6947
= 6948 1
+ 6444 6942
+ 1 6950
+ 6462 6946
+ 5 6952
= 6953 8
= 6952 1
+ 6444 6941
+ 6442 6956
+ 6462 6945
+ 6460 6958
= 6959 6480
+ 6462 6487
+ 398 6496
= 6961 6962
* 112 484
+ 6964 8
+ 6964 1
+ 5 6966
= 6965 6967
all 6968
spec 34 6444 1248
spec 6969 2781 6970
spec 6963 112 6971
refl 6957
law 6973
subst 6960 6956 6886 6972 6974
+ 6462 6480
+ 6460 6496
= 6976 6977
spec 6969 6442 6970
spec 6978 6941 6979
subst 6955 6957 6887 6975 6980
refl 6951
law 6982
subst 6954 6950 6887 6981 6983
+ 6462 8
+ 5 6496
= 6985 6986
spec 6969 1 6970
spec 6987 6942 6988
subst 6949 6951 6888 6984 6989
+ 112 6576
+ 6444 6991
+ 127 6579
+ 6462 6993
= 6994 6496
= 6993 1
+ 112 6575
+ 1 6997
+ 127 6578
+ 5 6999
= 7000 8
= 6999 1
+ 112 2781
+ 6442 7003
+ 127 398
+ 6460 7005
= 7006 6480
= 128 6564
spec 15 112 1248
spec 7008 2781 7009
refl 7004
law 7011
subst 7007 7003 6941 7010 7012
+ 127 6480
+ 6460 128
= 7014 7015
+ 260 8
+ 5 3106
= 7017 7018
all 7019
spec 34 112 1248
spec 7020 6442 7021
spec 7016 2781 7022
subst 7002 7004 6942 7013 7023
refl 6998
law 7025
subst 7001 6997 6942 7024 7026
spec 7020 1 7021
spec 3165 6575 7028
subst 6996 6998 6943 7027 7029
refl 6992
law 7031
subst 6995 6991 6943 7030 7032
+ 6831 1
+ 6462 128
= 7034 7035
+ 6964 5
+ 7037 1
= 7038 6965
all 7039
spec 23 6444 1248
spec 7040 112 7041
spec 7036 6576 7042
subst 6940 6992 6944 7033 7043
subst 6940 6944 6888 6990 7044
refl 6936
law 7046
subst 6939 6935 6888 7045 7047
+ 6832 1
+ 6461 7034
= 7049 7050
spec 6505 6445 6506
spec 7051 6576 7052
subst 6885 6936 6889 7048 7053
subst 6885 6889 6838 6934 7054
refl 6881
law 7056
subst 6884 6880 6838 7055 7057
+ 6833 1
+ 17 7049
= 7059 7060
spec 6517 6446 6518
spec 7061 6576 7062
subst 6835 6881 6839 7058 7063
subst 6835 6839 6450 6879 7064
+ 6447 6179
+ 6833 6431
= 7067 7059
= 6431 1
* 6568 1
* 6572 5
= 7071 1
* 6567 1
+ 55 7073
* 6571 5
+ 378 7075
= 7076 1
+ 1 7073
+ 5 7075
= 7079 8
= 7075 1
* 6441 1
+ 7082 6774
* 6459 5
* 397 5
+ 7084 7085
= 7086 1
+ 6442 6774
+ 6460 7085
= 7089 6480
* 397 1
= 7091 2874
spec 66 260 1248
spec 7092 1 7093
refl 7088
law 7095
subst 7090 6774 2781 7094 7096
+ 1 7085
= 7086 7098
= 7084 1
* 127 2781
* 260 398
= 7102 1
* 1874 260
* 6444 1
* 5 6774
= 7105 7106
spec 85 127 3036
spec 7107 260 7108
* 1960 260
* 2003 397
= 7111 2874
= 6774 2781
spec 66 127 1248
spec 7113 1 7114
refl 7110
law 7116
subst 7112 1960 1874 7115 7117
= 1 7111
* 7085 1
* 397 59
= 7120 7121
all 7122
spec 86 127 1248
spec 7123 1 7124
spec 2006 260 7125
subst 7119 7110 7101 7126 7117
subst 7103 7110 7104 7118 7127
subst 7103 7104 6442 7109 7128
* 127 6774
* 260 7085
= 7131 6774
refl 7130
law 7133
subst 7132 6774 2781 7094 7134
* 6459 1
* 260 7091
= 7136 7137
spec 7123 260 7124
spec 7138 1 7139
subst 7100 7130 7101 7135 7140
subst 7100 7101 6442 7129 7141
refl 7083
law 7143
subst 7099 7082 6442 7142 7144
subst 7087 7088 6575 7097 7145
* 6571 1
+ 7136 7091
= 7147 7148
* 6730 1
* 6499 1
+ 7151 59
= 7150 7152
all 7153
spec 80 6441 1248
spec 7154 260 7155
spec 7149 1 7156
subst 7081 7083 6575 7146 7157
refl 7078
law 7159
subst 7080 7073 6575 7158 7160
+ 1 7075
= 7076 7162
spec 56 1 1248
refl 7074
law 7165
subst 7163 55 1 7164 7166
subst 7077 7078 6576 7161 7167
* 6572 1
+ 55 7147
= 7169 7170
spec 6781 6567 6782
spec 7171 1 7172
subst 7072 7074 6576 7168 7173
= 6431 64
subst 7175 5328 6568 6814 6434
subst 7069 7070 6576 7174 7176
refl 7066
law 7178
subst 7068 6179 6576 7177 7179
+ 1 6431
= 6439 7181
= 6427 1
= 6427 6564
= 6426 1
= 6426 70
refl 6420
law 7187
subst 7186 5328 6568 6814 7188
subst 7185 6602 6454 6647 7189
refl 6421
law 7191
subst 7184 6420 6454 7190 7192
subst 7183 6483 6447 6521 7193
+ 6421 6179
refl 7195
law 7196
subst 7182 6421 6447 7194 7197
subst 6440 7066 6830 7180 7198
subst 6440 6830 6450 7065 7199
subst 6440 6450 6414 6829 7200
subst 6429 6179 17 6438 7201
subst 6419 6421 397 6425 7202
mp 6415 6416 7203
intro 7204
mp 6412 1248 7205
intro 7206
gen 7207
mp 6406 1248 7208
intro 7209
dne 7210
mp 6403 1248 7211
intro 7212
gen 7213
mp 352 6398 7214
intro 7215
dne 7216
mp 842 6392 7217
intro 7218
intro 7219
intro 7220
gen 7221
gen 7222
gen 7223
gen 7224
gen 7225
mp 852 6385 7226
intro 7227
+ 2606 17
* 618 7229
+ 112 7230
= 7231 1
* 1 1826
* 17 112
* 1 7234
* 112 112
* 17 7236
* 1 7237
+ 17 7234
+ 5 7239
+ 7238 7240
+ 7235 7241
+ 7233 7242
+ 64 7243
* 5 7229
+ 7245 112
* 7246 258
+ 7247 17
= 1 7248
= 7248 1
+ 7238 7239
+ 7235 7251
+ 7233 7252
+ 64 7253
+ 7254 5
* 5 17
* 5 1828
* 112 127
* 5 7258
* 127 127
* 112 7260
* 5 7261
+ 112 7258
+ 7262 7263
+ 7259 7264
+ 7257 7265
+ 7256 7266
+ 7267 17
= 7268 1
+ 7253 5
+ 64 7270
+ 7266 17
+ 7256 7272
+ 7256 1
= 7273 7274
= 7272 1
+ 7252 5
+ 7233 7277
+ 7265 17
+ 7257 7279
+ 7257 1
= 7280 7281
= 7279 1
+ 7251 5
+ 7235 7284
+ 7264 17
+ 7259 7286
+ 7259 1
= 7287 7288
= 7286 1
+ 7239 5
+ 7238 7291
+ 7263 17
+ 7262 7293
+ 7262 1
= 7294 7295
= 7293 1
+ 5 7234
+ 17 7298
+ 112 25
+ 17 113
= 7300 7301
spec 3166 5 3167
spec 7302 7234 7303
+ 7234 5
+ 17 7305
+ 7258 17
+ 112 7307
= 7308 113
+ 7258 1
+ 1 7258
= 7310 7311
spec 15 7234 1248
spec 7312 5 7313
refl 7306
law 7315
subst 7309 7305 7298 7314 7316
+ 7263 1
+ 112 7310
= 7318 7319
spec 3185 7234 3186
spec 7320 5 7321
subst 7297 7306 7299 7317 7322
subst 7297 7299 7240 7304 7323
refl 7292
law 7325
subst 7296 7291 7240 7324 7326
+ 7264 1
+ 7262 7318
= 7328 7329
* 260 260
* 127 7331
* 17 7332
+ 7333 5
+ 7334 1
+ 7333 8
= 7335 7336
all 7337
spec 23 7238 1248
spec 7338 7239 7339
spec 7330 5 7340
subst 7290 7292 7241 7327 7341
refl 7285
law 7343
subst 7289 7284 7241 7342 7344
+ 7265 1
+ 7259 7328
= 7346 7347
* 17 6441
+ 7349 5
+ 7350 1
+ 7349 8
= 7351 7352
all 7353
spec 23 7235 1248
spec 7354 7251 7355
spec 7348 5 7356
subst 7283 7285 7242 7345 7357
refl 7278
law 7359
subst 7282 7277 7242 7358 7360
+ 7266 1
+ 7257 7346
= 7362 7363
* 17 1025
+ 7365 5
+ 7366 1
+ 7365 8
= 7367 7368
all 7369
spec 23 7233 1248
spec 7370 7252 7371
spec 7364 5 7372
subst 7276 7278 7243 7361 7373
refl 7271
law 7375
subst 7275 7270 7243 7374 7376
+ 7267 1
+ 7256 7362
= 7378 7379
+ 7305 1
+ 7234 8
= 7381 7382
all 7383
spec 23 64 1248
spec 7384 7253 7385
spec 7380 5 7386
subst 7269 7271 7244 7377 7387
= 7248 42
= 7247 1
+ 7235 17
+ 64 7391
* 7392 3100
+ 7259 112
+ 7256 7394
* 7395 3158
= 7396 1
+ 64 7233
+ 7398 7252
+ 7256 7257
+ 7400 1
+ 7256 7281
= 7401 7402
spec 7384 7233 7385
spec 7403 7252 7404
* 64 3100
* 7391 3100
+ 7406 7407
* 7256 3158
* 7394 3158
+ 7409 7410
= 7411 1
+ 7398 7407
+ 7400 7410
= 7414 7401
= 7410 1
+ 7235 7238
+ 7417 7239
+ 7259 7262
+ 7419 1
+ 7259 7295
= 7420 7421
spec 7354 7238 7355
spec 7422 7239 7423
* 7235 3100
* 17 3100
+ 7425 7426
* 7259 3158
* 112 3158
+ 7428 7429
= 7430 1
+ 7417 7426
+ 7419 7429
= 7433 7420
= 7429 1
+ 6615 7234
* 112 51
+ 7437 7258
= 7438 7311
spec 53 17 1248
refl 7436
law 7441
subst 7439 6615 17 7440 7442
* 112 450
+ 7437 679
= 7444 7445
* 127 8
+ 3015 1960
= 7447 7448
all 7449
spec 74 17 1248
spec 7450 51 7451
spec 7446 112 7452
subst 7435 7436 7239 7443 7453
refl 7432
law 7455
subst 7434 7426 7239 7454 7456
+ 1 7429
= 7430 7458
= 7428 1
* 7235 51
* 7235 112
+ 7461 7462
* 7259 51
* 7259 127
+ 7464 7465
= 7466 1
+ 7235 7462
+ 7259 7465
= 7469 7288
= 7465 1
* 7234 112
* 1 7472
* 7258 127
* 5 7474
= 7475 59
* 7258 1
* 112 1960
= 7477 7478
all 3047
spec 86 17 1248
spec 7480 112 7481
spec 7479 112 7482
refl 7473
law 7484
subst 7476 7472 7237 7483 7485
* 7259 1
* 5 7477
= 7487 7488
spec 85 7234 3036
spec 7489 112 7490
subst 7471 7473 7238 7486 7491
refl 7468
law 7493
subst 7470 7462 7238 7492 7494
+ 1 7465
= 7466 7496
spec 53 7235 1248
refl 7463
law 7499
subst 7497 7461 7235 7498 7500
subst 7467 7468 7417 7495 7501
* 7259 450
+ 7464 7487
= 7503 7504
* 7349 8
* 7349 5
* 7349 1
+ 7507 7508
= 7506 7509
all 7510
spec 74 7235 1248
spec 7511 51 7512
spec 7505 112 7513
subst 7460 7463 7417 7502 7514
refl 7427
law 7516
subst 7459 7425 7417 7515 7517
subst 7431 7432 7418 7457 7518
* 7394 1
+ 7487 679
= 7520 7521
* 7350 1
+ 7508 59
= 7523 7524
all 7525
spec 80 7235 1248
spec 7526 17 7527
spec 7522 3100 7528
subst 7416 7427 7418 7519 7529
subst 7416 7418 7252 7424 7530
refl 7413
law 7532
subst 7415 7407 7252 7531 7533
+ 1 7410
= 7411 7535
= 7409 1
* 64 51
* 64 112
+ 7538 7539
* 7256 51
* 7256 127
+ 7541 7542
= 7543 1
+ 64 7539
+ 7256 7542
= 7546 7274
* 7256 1
* 5 70
= 7548 7549
spec 85 5 3036
spec 7550 112 7551
refl 7545
law 7553
subst 7547 7539 7233 7552 7554
+ 1 7542
= 7543 7556
spec 53 64 1248
refl 7540
law 7559
subst 7557 7538 64 7558 7560
subst 7544 7545 7398 7555 7561
* 7256 450
+ 7541 7548
= 7563 7564
* 7234 8
* 7234 5
* 7234 1
+ 7567 7568
= 7566 7569
all 7570
spec 74 64 1248
spec 7571 51 7572
spec 7565 112 7573
subst 7537 7540 7398 7562 7574
refl 7408
law 7576
subst 7536 7406 7398 7575 7577
subst 7412 7413 7399 7534 7578
* 7395 1
+ 7548 7520
= 7580 7581
* 7305 1
+ 7568 59
= 7583 7584
all 7585
spec 80 64 1248
spec 7586 7391 7587
spec 7582 3100 7588
subst 7397 7408 7399 7579 7589
subst 7397 7399 7254 7405 7590
* 7392 281
* 7395 258
= 7593 7580
= 258 1
spec 7008 51 7009
= 1 3170
= 3170 1
= 6792 193
add0 112
law 7600
refl 3137
law 7602
subst 7599 2739 112 7601 7603
addS 112 0
law 7605
subst 7598 3137 281 7604 7606
refl 3133
law 7608
subst 7597 3133 281 7607 7609
subst 7595 3133 3100 7596 7610
refl 7592
law 7612
subst 7594 281 3100 7611 7613
* 1 258
= 7247 7615
= 7246 1
+ 64 7235
+ 7618 17
+ 7256 7259
+ 7620 1
+ 7256 7288
= 7621 7622
spec 7384 7235 7385
spec 7623 17 7624
= 7246 3129
= 7245 1
* 1 7298
* 5 25
+ 7256 59
= 7629 7630
spec 73 5 6665
spec 7631 7234 7632
= 7245 59
= 7229 1
= 7229 42
spec 1961 17 1962
refl 821
law 7638
subst 7636 735 7234 7637 7639
subst 7635 7305 7298 7314 7640
refl 824
law 7642
subst 7634 821 7298 7641 7643
subst 7627 7628 7618 7633 7644
refl 825
law 7646
subst 7626 824 7618 7645 7647
subst 7617 7619 7392 7625 7648
refl 826
law 7650
subst 7616 825 7392 7649 7651
subst 7390 7592 7393 7614 7652
subst 7390 7393 7254 7591 7653
refl 827
law 7655
subst 7389 826 7254 7654 7656
subst 7250 7255 7244 7388 7657
subst 7249 827 7244 7658 7656
+ 7238 7298
+ 7235 7660
+ 7233 7661
+ 64 7662
+ 17 7663
+ 17 7258
+ 7262 7665
+ 7259 7666
+ 7257 7667
+ 7256 7668
+ 112 7669
= 7670 1
+ 17 7662
+ 64 7672
+ 112 7668
+ 7256 7674
= 7675 7274
= 7674 1
+ 17 7661
+ 7233 7678
+ 112 7667
+ 7257 7680
= 7681 7281
= 7680 1
+ 17 7660
+ 7235 7684
+ 112 7666
+ 7259 7686
= 7687 7288
= 7686 1
+ 7238 7299
+ 112 7665
+ 7262 7691
= 7692 7295
refl 7690
law 7694
subst 7693 7299 7240 7304 7695
+ 112 7295
+ 7262 113
= 7697 7698
spec 3166 7238 3167
spec 7699 7298 7700
subst 7689 7690 7241 7696 7701
refl 7685
law 7703
subst 7688 7684 7241 7702 7704
+ 112 7288
+ 7259 113
= 7706 7707
spec 3166 7235 3167
spec 7708 7660 7709
subst 7683 7685 7242 7705 7710
refl 7679
law 7712
subst 7682 7678 7242 7711 7713
+ 112 7281
+ 7257 113
= 7715 7716
spec 3166 7233 3167
spec 7717 7661 7718
subst 7677 7679 7243 7714 7719
refl 7673
law 7721
subst 7676 7672 7243 7720 7722
+ 112 7274
+ 7256 113
= 7724 7725
spec 3166 64 3167
spec 7726 7662 7727
subst 7671 7673 7244 7723 7728
= 7231 113
= 7230 1
+ 1 583
+ 51 7732
* 7733 7298
+ 5 3032
+ 51 7735
* 7736 7665
= 7737 1
+ 7233 7417
+ 64 7739
+ 7298 7740
+ 7257 7419
+ 7256 7742
+ 7665 7743
= 7744 1
+ 7238 7234
+ 7235 7746
+ 7233 7747
+ 64 7748
+ 5 7749
+ 7262 7258
+ 7259 7751
+ 7257 7752
+ 7256 7753
+ 17 7754
= 7755 1
+ 5 7748
+ 64 7757
+ 17 7753
+ 7256 7759
= 7760 7274
= 7759 1
+ 5 7747
+ 7233 7763
+ 17 7752
+ 7257 7765
= 7766 7281
= 7765 1
+ 5 7746
+ 7235 7769
+ 17 7751
+ 7259 7771
= 7772 7288
+ 17 7295
+ 7262 25
= 7774 7775
spec 6861 7238 6862
spec 7776 7234 7777
refl 7770
law 7779
subst 7773 7769 7660 7778 7780
+ 17 7288
+ 7259 25
= 7782 7783
spec 6861 7235 6862
spec 7784 7746 7785
subst 7768 7770 7661 7781 7786
refl 7764
law 7788
subst 7767 7763 7661 7787 7789
+ 17 7281
+ 7257 25
= 7791 7792
spec 6861 7233 6862
spec 7793 7747 7794
subst 7762 7764 7662 7790 7795
refl 7758
law 7797
subst 7761 7757 7662 7796 7798
+ 17 7274
+ 7256 25
= 7800 7801
spec 6861 64 6862
spec 7802 7748 7803
subst 7756 7758 7663 7799 7804
+ 7234 7740
+ 5 7806
+ 7258 7743
+ 17 7808
= 7809 25
= 7808 1
+ 7234 7739
+ 64 7812
+ 7258 7742
+ 7256 7814
= 7815 7274
= 7814 1
+ 7234 7417
+ 7233 7818
+ 7258 7419
+ 7257 7820
= 7821 7281
= 7820 1
+ 7234 7238
+ 7235 7824
+ 7258 7262
+ 7259 7826
= 7827 7288
spec 7312 7238 7313
refl 7825
law 7830
subst 7828 7824 7746 7829 7831
+ 7258 7288
+ 7259 7310
= 7833 7834
+ 6441 8
+ 6441 1
+ 5 7837
= 7836 7838
all 7839
spec 34 7234 1248
spec 7840 7235 7841
spec 7835 7238 7842
subst 7823 7825 7747 7832 7843
refl 7819
law 7845
subst 7822 7818 7747 7844 7846
+ 7258 7281
+ 7257 7310
= 7848 7849
spec 7840 7233 7841
spec 7850 7417 7851
subst 7817 7819 7748 7847 7852
refl 7813
law 7854
subst 7816 7812 7748 7853 7855
+ 7258 7274
+ 7256 7310
= 7857 7858
spec 7840 64 7841
spec 7859 7739 7860
subst 7811 7813 7749 7856 7861
refl 7807
law 7863
subst 7810 7806 7749 7862 7864
+ 7665 1
+ 17 7310
= 7866 7867
spec 6517 7234 6518
spec 7868 7740 7869
subst 7745 7807 7750 7865 7870
subst 7745 7750 7663 7805 7871
* 51 7298
* 7732 7298
+ 7873 7874
* 51 7665
* 7735 7665
+ 7876 7877
= 7878 1
+ 7298 7874
+ 7665 7877
= 7881 7866
= 7877 1
+ 7233 7238
+ 7618 7884
+ 7257 7262
+ 7620 7886
= 7887 1
+ 7235 7884
+ 64 7889
+ 7259 7886
+ 7256 7891
= 7892 7274
+ 7259 7281
+ 7257 7288
= 7894 7895
+ 7349 1
+ 5 7897
= 7352 7898
all 7899
spec 34 7235 1248
spec 7900 7233 7901
spec 7896 7238 7902
refl 7890
law 7904
subst 7893 7889 7739 7903 7905
spec 7623 7884 7624
subst 7888 7890 7740 7906 7907
* 583 7298
+ 7628 7909
* 5 7665
* 3032 7665
+ 7911 7912
= 7913 1
+ 7618 7909
+ 7620 7912
= 7916 7621
= 7912 1
* 583 5
* 583 7234
+ 7919 7920
* 3032 17
* 3032 7258
+ 7922 7923
= 7924 1
+ 7233 7920
+ 7257 7923
= 7927 7281
= 7923 1
* 112 7234
* 1 7930
* 127 7258
* 5 7932
= 7933 59
= 7932 1
* 735 112
* 2606 127
= 7937 1874
refl 7936
law 7939
subst 7938 735 7234 7637 7940
= 1 7937
* 2606 1
* 127 679
= 7943 7944
spec 2007 17 2008
spec 7945 112 7946
subst 7942 7936 7930 7947 7940
subst 7935 7936 7472 7941 7948
subst 7935 7472 7237 7483 7949
refl 7931
law 7951
subst 7934 7930 7237 7950 7952
spec 3035 7234 3037
subst 7929 7931 7238 7953 7954
refl 7926
law 7956
subst 7928 7920 7238 7955 7957
+ 1 7923
= 7924 7959
= 7922 1
* 1 148
* 5 146
= 7963 59
refl 7962
law 7965
subst 7964 148 1826 1963 7966
spec 3035 5 3037
subst 7961 7962 7233 7967 7968
refl 7921
law 7970
subst 7960 7919 7233 7969 7971
subst 7925 7926 7884 7958 7972
* 3032 25
+ 7922 3033
= 7974 7975
* 17 260
* 7977 8
* 7977 5
* 7977 1
+ 7979 7980
= 7978 7981
all 7982
spec 74 583 1248
spec 7983 5 7984
spec 7976 7234 7985
subst 7918 7921 7884 7973 7986
refl 7915
law 7988
subst 7917 7909 7884 7987 7989
+ 1 7912
= 7913 7991
refl 7910
law 7993
subst 7992 7628 7618 7633 7994
subst 7914 7915 7885 7990 7995
* 7735 1
+ 59 3033
= 7997 7998
spec 79 583 6691
spec 7999 7298 8000
subst 7883 7910 7885 7996 8001
subst 7883 7885 7740 7908 8002
refl 7880
law 8004
subst 7882 7874 7740 8003 8005
+ 1 7877
= 7878 8007
= 7876 1
* 51 7234
+ 378 8010
* 51 7258
+ 3746 8012
= 8013 1
+ 5 8010
+ 17 8012
= 8016 25
spec 56 7234 1248
refl 8015
law 8019
subst 8017 8010 7234 8018 8020
+ 1 8012
= 8013 8022
spec 56 5 1248
refl 8011
law 8025
subst 8023 378 5 8024 8026
subst 8014 8015 7298 8021 8027
* 51 25
+ 3746 55
= 8029 8030
* 51 8
+ 378 55
= 8032 8033
all 8034
spec 74 51 1248
spec 8035 5 8036
spec 8031 7234 8037
subst 8009 8011 7298 8028 8038
refl 7875
law 8040
subst 8008 7873 7298 8039 8041
subst 7879 7880 7741 8006 8042
* 7736 1
+ 55 7997
= 8044 8045
spec 6781 7732 6782
spec 8046 7298 8047
subst 7738 7875 7741 8043 8048
subst 7738 7741 7663 7872 8049
* 7733 821
* 7736 7229
= 8052 8044
refl 8051
law 8054
subst 8053 821 7298 7641 8055
* 1 7229
= 7230 8057
= 618 1
+ 7732 51
+ 7735 51
= 8061 1
+ 51 583
+ 1 8063
+ 5 450
+ 51 8
= 8065 8066
spec 34 1 1248
spec 33 51 8068
spec 8067 583 8069
+ 583 51
+ 1 8071
+ 3032 51
+ 5 8073
= 8074 8
+ 3032 1
+ 1 3032
= 8076 8077
spec 15 583 1248
spec 8078 51 8079
refl 8072
law 8081
subst 8075 8071 8063 8080 8082
+ 7735 1
+ 5 8076
= 8084 8085
spec 22 583 6560
spec 8086 51 8087
subst 8062 8072 8064 8083 8088
subst 8062 8064 7733 8070 8089
s 7732
= 1 8061
+ 7732 0
s 8093
+ 7735 0
s 8095
= 8096 193
add0 7732
law 8098
refl 8094
law 8100
subst 8097 8093 7732 8099 8101
addS 7732 0
law 8103
subst 8062 8094 8091 8102 8104
refl 8060
law 8106
subst 8092 8060 8091 8105 8107
= 618 193
= 266 1
* 3100 1
* 3158 5
= 8112 1
+ 55 679
+ 378 3015
= 8115 1
+ 1 679
+ 5 3015
= 8118 8
refl 8117
law 8120
subst 8119 679 583 3040 8121
+ 1 3015
= 8115 8123
refl 8114
law 8125
subst 8124 55 1 7164 8126
subst 8116 8117 7732 8122 8127
* 3158 1
+ 55 1960
= 8129 8130
spec 6781 112 6782
spec 8131 1 8132
subst 8113 8114 7732 8128 8133
= 266 64
refl 286
law 8136
subst 8135 281 3100 7611 8137
subst 8110 8111 7732 8134 8138
refl 820
law 8140
subst 8109 286 7732 8139 8141
subst 8059 8091 8060 8108 8142
subst 8059 8060 7733 8090 8143
refl 822
law 8145
subst 8058 820 7733 8144 8146
subst 7731 8051 7734 8056 8147
subst 7731 7734 7663 8050 8148
refl 823
law 8150
subst 7730 822 7663 8149 8151
subst 7232 7664 7244 7729 8152
subst 7232 7244 827 7659 8153
gen 8154
gen 8155
gen 8156
gen 8157
mp 832 7228 8158
intro 8159
imp 801 5952
all 8161
imp 8162 89
all 8163
imp 8164 89
imp 204 8165
all 8166
spec 8166 1 1248
spec 92 1 1248
mp 92 8168 8169
intro 8170
imp 298 5952
all 8172
imp 8173 89
all 8174
imp 8175 89
imp 254 8176
imp 8166 8177
all 8178
= 7 0
imp 8180 89
all 8181
imp 8182 89
imp 8183 810
all 8184
imp 8185 89
all 8186
imp 8187 89
imp 97 8188
ind 8166
* 6 112
s 8191
* 8192 1
* 314 0
s 8194
= 8193 8195
imp 8196 89
all 8197
imp 8198 89
imp 8183 8199
all 8200
spec 8186 0 1248
spec 181 1 1248
imp 97 186
imp 396 8204
= 421 17
imp 8206 89
all 8207
imp 8208 89
imp 108 3838
imp 8209 8210
all 8211
spec 125 193 1248
spec 8212 0 8213
spec 8205 1 8214
mp 8183 8215 1248
spec 97 1 1248
mp 97 8216 8217
mp 180 8203 8218
intro 8219
dne 8220
intro 8221
gen 8222
mp 8201 8202 8223
intro 8224
intro 8225
mp 8189 8190 8226
spec 5884 5 5885
mp 102 8228 5887
mp 254 8229 1248
mp 204 1248 8230
= 7 258
imp 8232 89
all 8233
imp 8234 89
* 5363 17
s 8236
= 5962 8237
imp 8238 89
all 8239
imp 8240 89
imp 8235 8241
all 8242
imp 8243 89
all 8244
imp 8245 89
* 762 5
= 8247 6180
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
all 8252
= 113 112
imp 8254 89
all 8255
imp 8256 89
* 876 5
= 8258 6192
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
all 8263
imp 8264 89
imp 5943 8265
imp 6118 8266
imp 5361 8267
imp 5354 8268
imp 4885 5411
imp 602 8270
all 8271
* 953 5
s 6218
= 8273 8274
imp 8275 89
all 8276
imp 8277 89
imp 8278 89
all 8279
imp 8280 89
imp 254 8281
imp 5492 8282
imp 8272 8283
imp 5407 8284
all 8285
= 450 484
imp 8287 89
all 8288
imp 8289 89
= 59 536
imp 8291 89
all 8292
imp 8293 89
imp 750 8294
imp 602 8295
all 8296
* 985 5
* 4572 1
s 8299
= 8298 8300
imp 8301 89
all 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
imp 254 8307
imp 241 8308
imp 8297 8309
imp 8290 8310
all 8311
all 8312
spec 778 112 1248
spec 8313 17 8314
spec 8286 17 8315
spec 8269 5 8316
mp 746 8317 1248
mp 757 8318 1248
spec 92 17 1248
mp 8257 8319 8320
mp 1007 8321 1248
= 7 261
imp 8323 89
all 8324
imp 8325 89
* 6321 17
s 8327
= 6353 8328
imp 8329 89
all 8330
imp 8331 89
imp 8326 8332
all 8333
imp 8334 89
all 8335
imp 8336 89
= 7 479
imp 8338 89
all 8339
imp 8340 89
* 5636 1
* 5667 17
s 8343
= 8342 8344
imp 8345 89
all 8346
imp 8347 89
imp 8341 8348
all 8349
imp 8350 89
all 8351
imp 8352 89
* 127 8328
+ 8354 17
* 6321 8355
s 8356
= 6353 8357
imp 8358 89
all 8359
imp 8360 89
imp 8326 8361
all 8362
* 17 6180
+ 8364 1
spec 8351 8365 1248
* 985 1
= 8367 5
imp 8368 89
all 8369
imp 8370 89
s 6431
* 6016 8372
* 112 8372
+ 8374 5
* 5363 8375
s 8376
= 1 8357
* 6321 1
s 8379
* 127 8380
+ 8381 1
* 6321 8382
s 8383
* 6323 8380
= 8384 8385
* 5667 1
s 8387
* 5 8388
+ 8389 1
* 5667 8390
s 8391
* 5667 5
s 8393
* 8394 8388
= 8392 8395
all 8396
spec 789 5363 1248
spec 8397 112 8398
spec 8386 5 8399
refl 8377
law 8401
subst 8378 8377 8373 8400 8402
= 1 127
imp 8404 89
* 6323 8328
= 6353 8406
imp 8407 89
all 8408
imp 8409 89
* 5667 260
s 8411
= 8367 8412
imp 8413 89
all 8414
imp 8415 89
* 8412 5
= 8367 8417
imp 8418 89
all 8419
imp 8420 89
imp 8416 8421
= 6275 17
imp 8423 89
all 8424
imp 8425 89
= 6275 69
imp 8427 89
all 8428
imp 8429 89
imp 8426 8430
all 8431
* 193 397
s 8433
spec 690 8434 1248
spec 8432 6016 8435
spec 8422 8372 8436
= 7 260
imp 8438 89
all 8439
imp 8440 89
= 8342 8412
imp 8442 89
all 8443
imp 8444 89
imp 6350 8445
spec 8446 1 1248
spec 210 1 1248
spec 209 127 8448
spec 693 1 1248
spec 692 127 8450
mp 8326 8451 1248
mp 4723 8449 8452
mp 8405 8453 1248
mp 8441 8447 8454
mp 6357 8437 8455
mp 8410 1248 8456
intro 8457
* 5667 112
s 8459
* 8412 8460
= 8342 8461
imp 8462 89
all 8463
imp 8464 89
subst 2680 1 127 1248 2700
* 479 536
s 8467
* 8468 1
= 8469 5
imp 8470 89
all 8471
imp 8472 89
* 8372 6016
= 1 8406
* 6323 1
* 1 6323
= 8476 8477
spec 66 6016 1248
spec 8478 8372 8479
refl 8373
law 8481
subst 8475 8373 8474 8480 8482
* 4542 1
= 8484 8328
imp 8485 89
all 8486
imp 8487 89
= 8469 8460
imp 8489 89
all 8490
imp 8491 89
* 8460 5
= 8469 8493
imp 8494 89
all 8495
imp 8496 89
imp 8492 8497
* 2788 990
s 8499
* 8500 1
= 8501 17
imp 8502 89
all 8503
imp 8504 89
= 8501 69
imp 8506 89
all 8507
imp 8508 89
imp 8505 8509
all 8510
spec 690 4513 1248
spec 8511 8372 8512
spec 8498 6016 8513
* 4513 17
= 8515 8372
spec 8486 17 1248
mp 8516 8517 1248
intro 8518
mp 8488 8514 8519
subst 8473 8474 8373 8483 8520
subst 8465 127 1 8466 8521
mp 8410 1248 8522
intro 8523
mp 8405 8458 8524
intro 8525
dne 8526
subst 8371 8373 8377 8403 8527
intro 8528
gen 8529
mp 8363 8366 8530
intro 8531
mp 8353 1248 8532
intro 8533
gen 8534
mp 8250 1248 8535
intro 8536
dne 8537
mp 8337 1248 8538
intro 8539
gen 8540
mp 8253 8322 8541
intro 8542
dne 8543
mp 8246 1248 8544
intro 8545
gen 8546
mp 8164 8231 8547
intro 8548
dne 8549
intro 8550
intro 8551
gen 8552
mp 8179 8227 8553
mp 8167 8171 8554
intro 8555
intro 8556
gen 8557
gen 8558
mp 819 8160 8559
intro 8560
s 148
* 17 8562
+ 8563 5
* 112 8564
s 8565
= 8566 1
* 17 17
* 5 8568
* 1 8569
+ 2080 7256
+ 8570 8571
+ 51 8572
s 735
* 8574 8562
= 1 8575
= 8575 1
+ 51 7256
+ 51 2080
* 8578 8579
+ 51 7234
+ 51 1826
* 8581 8582
= 8583 1
+ 8570 7256
+ 8579 8585
* 5 7237
+ 8587 7234
+ 8582 8588
= 8589 1
+ 2080 8585
+ 51 8591
+ 1826 8588
+ 51 8593
= 8594 450
+ 8587 1
+ 1826 8596
+ 1826 1
+ 8587 8598
= 8597 8599
+ 1828 8
+ 1828 1
+ 5 8602
= 8601 8603
all 8604
spec 34 2080 1248
spec 8605 8570 8606
spec 8600 7256 8607
refl 8592
law 8609
subst 8595 8591 8572 8608 8610
+ 8582 1
+ 51 8598
= 8612 8613
+ 6777 1
= 8615 8066
all 8616
spec 23 51 1248
spec 8617 2080 8618
spec 8614 8585 8619
subst 8590 8592 8573 8611 8620
* 51 8579
* 7256 8579
+ 8622 8623
* 51 8582
* 7234 8582
+ 8625 8626
= 8627 1
+ 8579 8623
+ 8582 8626
= 8630 8612
= 8626 1
+ 7256 8570
+ 7234 1
+ 1 7234
= 8634 8635
spec 15 7256 1248
spec 8636 8570 8637
* 7256 2080
+ 7541 8639
* 7234 51
* 7234 1826
+ 8641 8642
= 8643 1
+ 7256 8639
+ 7234 8642
= 8646 8634
= 8642 1
* 1 8568
* 5 8649
* 5 7236
* 17 8651
= 8652 1
* 64 8568
spec 7550 8568 7551
* 59 8568
* 69 7236
* 1 7236
= 8657 8658
= 70 2080
spec 66 5 1248
spec 8660 1 8661
refl 8656
law 8663
subst 8659 59 64 8662 8664
= 1 8657
spec 1866 1 1867
spec 84 8568 8667
subst 8666 8656 8650 8668 8664
subst 8653 8656 8654 8665 8669
subst 8653 8654 8570 8655 8670
* 17 2080
* 5 8672
* 112 1826
* 17 8674
= 8675 70
= 8674 1
* 2080 17
* 1826 1
* 5 679
= 8679 8680
spec 85 17 3036
spec 8681 17 8682
* 70 17
* 148 112
= 8685 583
= 679 583
spec 66 17 1248
spec 8687 1 8688
refl 8684
law 8690
subst 8686 70 2080 8689 8691
= 1 8685
spec 7480 1 7481
spec 1865 17 8694
subst 8693 8684 8672 8695 8691
subst 8677 8684 8678 8692 8696
subst 8677 8678 8649 8683 8697
refl 8673
law 8699
subst 8676 8672 8649 8698 8700
* 17 679
= 7568 8702
spec 1866 17 1867
spec 8703 2080 8704
subst 8648 8673 8650 8701 8705
subst 8648 8650 8570 8671 8706
refl 8645
law 8708
subst 8647 8639 8570 8707 8709
+ 1 8642
= 8643 8711
spec 53 7256 1248
refl 8640
law 8714
subst 8712 7541 7256 8713 8715
subst 8644 8645 8633 8710 8716
* 7234 450
+ 8641 7568
= 8718 8719
* 7258 8
* 7258 5
+ 8722 7477
= 8721 8723
all 8724
spec 74 7256 1248
spec 8725 51 8726
spec 8720 2080 8727
subst 8632 8640 8633 8717 8728
subst 8632 8633 8585 8638 8729
refl 8629
law 8731
subst 8631 8623 8585 8730 8732
+ 1 8626
= 8627 8734
= 8625 1
* 51 51
* 51 2080
+ 8737 8738
* 51 1826
+ 8737 8740
= 8741 1
+ 51 8738
+ 51 8740
= 8744 450
spec 56 2080 1248
refl 8743
law 8747
subst 8745 8738 2080 8746 8748
+ 1 8740
= 8741 8750
spec 56 51 1248
refl 8739
law 8753
subst 8751 8737 51 8752 8754
subst 8742 8743 8579 8749 8755
* 51 450
+ 8737 55
= 8757 8758
spec 8035 51 8036
spec 8759 2080 8760
subst 8736 8739 8579 8756 8761
refl 8624
law 8763
subst 8735 8622 8579 8762 8764
subst 8628 8629 8586 8733 8765
* 8581 1
+ 55 7568
= 8767 8768
spec 6781 7256 6782
spec 8769 8579 8770
subst 8584 8624 8586 8766 8771
subst 8584 8586 8573 8621 8772
* 8578 780
* 8581 8562
= 8775 8767
= 8562 1
+ 2080 51
+ 1 1826
= 8598 8779
spec 15 2080 1248
spec 8780 51 8781
s 2080
+ 1826 51
= 1 8784
= 8784 1
+ 2080 0
s 8787
+ 1826 0
s 8789
= 8790 193
add0 2080
law 8792
refl 8788
law 8794
subst 8791 8787 2080 8793 8795
addS 2080 0
law 8797
subst 8786 8788 8783 8796 8798
refl 8778
law 8800
subst 8785 8778 8783 8799 8801
= 8562 193
refl 780
law 8804
subst 8803 70 2080 8689 8805
subst 8777 8783 8778 8802 8806
subst 8777 8778 8579 8782 8807
refl 8774
law 8809
subst 8776 780 8579 8808 8810
* 1 8562
= 8575 8812
= 8574 1
+ 7256 51
spec 8636 51 8637
s 7256
+ 7234 51
= 1 8818
= 8818 1
+ 7256 0
s 8821
+ 7234 0
s 8823
= 8824 193
add0 7256
law 8826
refl 8822
law 8828
subst 8825 8821 7256 8827 8829
addS 7256 0
law 8831
subst 8820 8822 8817 8830 8832
refl 8815
law 8834
subst 8819 8815 8817 8833 8835
= 8574 193
spec 8687 5 8688
refl 785
law 8839
subst 8837 69 7256 8838 8840
subst 8814 8817 8815 8836 8841
subst 8814 8815 8578 8816 8842
refl 786
law 8844
subst 8813 785 8578 8843 8845
subst 8577 8774 8580 8811 8846
subst 8577 8580 8573 8773 8847
subst 8576 786 8573 8848 8845
+ 8572 51
+ 1826 7234
+ 8587 8851
+ 8852 51
= 8853 1
+ 51 8571
+ 8570 8855
+ 8587 450
+ 51 8596
= 8857 8858
* 17 7261
+ 8860 8
+ 8860 1
+ 5 8862
= 8861 8863
all 8864
spec 34 8570 1248
spec 8865 51 8866
spec 8859 8571 8867
+ 8571 51
+ 8570 8869
+ 8851 51
+ 8587 8871
= 8872 8596
= 8871 1
+ 2080 8578
+ 1826 450
= 8876 8613
spec 8605 51 8606
spec 8877 7256 8878
+ 2080 8815
+ 1826 8818
= 8881 8598
refl 8880
law 8883
subst 8882 8815 8578 8816 8884
+ 8851 1
+ 1826 8634
= 8886 8887
+ 1828 5
+ 8889 1
= 8890 8601
all 8891
spec 23 2080 1248
spec 8892 7256 8893
spec 8888 51 8894
subst 8874 8880 8875 8885 8895
subst 8874 8875 8855 8879 8896
refl 8870
law 8898
subst 8873 8869 8855 8897 8899
+ 8852 1
+ 8587 8886
= 8901 8902
+ 8860 5
+ 8904 1
= 8905 8861
all 8906
spec 23 8570 1248
spec 8907 8571 8908
spec 8903 51 8909
subst 8854 8870 8856 8900 8910
subst 8854 8856 8573 8868 8911
s 8572
= 1 8853
+ 8572 0
s 8915
+ 8852 0
s 8917
= 8918 193
add0 8572
law 8920
refl 8916
law 8922
subst 8919 8915 8572 8921 8923
addS 8572 0
law 8925
subst 8854 8916 8913 8924 8926
refl 8850
law 8928
subst 8914 8850 8913 8927 8929
= 8566 193
= 8565 1
* 1 7256
+ 8933 5
+ 1 8934
* 17 8935
* 5 7234
+ 8937 17
+ 5 8938
* 112 8939
= 8940 1
* 17 8934
+ 70 8942
* 112 8938
+ 148 8944
= 8945 1
+ 2080 8942
+ 1826 8944
= 8948 8598
= 8944 1
* 17 8933
+ 8951 69
* 112 8937
+ 8953 735
= 8954 1
+ 8570 69
+ 8587 735
= 8957 8596
refl 8956
law 8959
subst 8958 69 7256 8838 8960
+ 1 735
= 8954 8962
= 8953 1
* 17 7256
* 1 8965
* 5 7930
= 8967 59
= 7930 1
* 7256 17
spec 8703 17 8704
* 69 17
= 7936 583
refl 8972
law 8974
subst 8973 69 7256 8838 8975
= 1 7936
* 735 1
* 112 70
= 8978 8979
spec 7480 5 7481
spec 8980 17 8981
subst 8977 8972 8965 8982 8975
subst 8969 8972 8970 8976 8983
subst 8969 8970 8569 8971 8984
refl 8966
law 8986
subst 8968 8965 8569 8985 8987
* 2080 7256
spec 8681 7256 8682
* 70 7256
* 148 7234
= 8992 7235
refl 8991
law 8994
subst 8993 70 2080 8689 8995
= 1 8992
spec 1865 7256 8694
subst 8997 8991 8951 8998 8995
subst 8964 8991 8989 8996 8999
subst 8964 8989 8966 8990 9000
subst 8964 8966 8570 8988 9001
refl 8952
law 9003
subst 8963 8951 8570 9002 9004
subst 8955 8956 8585 8961 9005
+ 8937 1
* 112 9007
+ 8953 679
= 9008 9009
spec 7450 8933 7451
spec 9010 5 9011
subst 8950 8952 8585 9006 9012
refl 8947
law 9014
subst 8949 8942 8585 9013 9015
+ 1 8944
= 8945 9017
refl 8943
law 9019
subst 9018 70 2080 8689 9020
subst 8946 8947 8591 9016 9021
spec 7450 1 7451
spec 6628 8934 9023
subst 8941 8943 8591 9022 9024
subst 8941 8591 8572 8608 9025
= 8565 679
= 8564 1
+ 8934 1
+ 8938 5
= 9030 1
+ 8933 13
+ 8937 8
+ 5 9007
= 9033 9034
* 17 7258
+ 9036 8
+ 9036 1
+ 5 9038
= 9037 9039
all 9040
spec 34 8933 1248
spec 9041 1 9042
spec 9035 5 9043
+ 8933 8
+ 8937 18
= 9046 9007
refl 9045
law 9048
subst 9047 8 13 6819 9049
+ 8938 1
+ 8937 25
= 9051 9052
+ 9036 5
+ 9054 1
= 9055 9037
all 9056
spec 23 8933 1248
spec 9057 5 9058
spec 9053 1 9059
subst 9031 9045 9032 9050 9060
subst 9031 9032 8935 9044 9061
= 8564 13
= 8563 1
* 5 8579
* 17 8582
= 9066 1
+ 5 8933
spec 5921 8933 5922
* 5 2080
+ 6612 9070
* 17 1826
+ 6615 9072
= 9073 1
+ 5 9070
+ 17 9072
= 9076 25
= 9072 1
* 64 17
spec 7550 17 7551
* 59 17
* 69 112
= 9082 583
refl 9081
law 9084
subst 9083 59 64 8662 9085
= 1 9082
spec 84 17 8667
subst 9087 9081 9070 9088 9085
subst 9078 9081 9079 9086 9089
subst 9078 9079 8933 9080 9090
refl 9075
law 9092
subst 9077 9070 8933 9091 9093
+ 1 9072
= 9073 9095
refl 9071
law 9097
subst 9096 6612 5 2702 9098
subst 9074 9075 9068 9094 9099
spec 6644 2080 6645
subst 9067 9071 9068 9100 9101
subst 9067 9068 8934 9069 9102
= 8563 70
refl 781
law 9105
subst 9104 780 8579 8808 9106
subst 9064 9065 8934 9103 9107
refl 782
law 9109
subst 9063 781 8934 9108 9110
subst 9028 9029 8935 9062 9111
refl 783
law 9113
subst 9027 782 8935 9112 9114
subst 8932 8936 8572 9026 9115
refl 784
law 9117
subst 8931 783 8572 9116 9118
subst 8567 8913 8850 8930 9119
subst 8567 8850 8573 8912 9120
subst 8567 8573 786 8849 9121
gen 9122
gen 9123
gen 9124
mp 790 8561 9125
intro 9126
* 3853 5
* 4513 1
s 9129
= 9128 9130
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
= 58 260
imp 9138 89
all 9139
spec 5360 193 1248
spec 454 1 1248
mp 454 9141 9142
imp 922 186
imp 5195 9144
spec 8212 17 8213
spec 9145 112 9146
+ 193 5
= 9148 17
spec 799 5 1248
+ 6 17
= 9151 1
+ 51 13
+ 168 5
= 1 9154
= 9154 1
+ 3098 5
= 9157 1
+ 51 18
= 9159 450
refl 8066
law 9161
subst 9160 8 13 6819 9162
+ 3098 1
+ 51 25
= 9164 9165
spec 8617 5 8618
spec 9166 1 9167
subst 9158 8066 9153 9163 9168
= 9154 13
= 168 1
+ 5 51
spec 5921 51 5922
= 1 3128
= 3128 1
+ 5 0
s 9176
= 3136 193
add0 5
law 9179
refl 9177
law 9181
subst 9178 9176 5 9180 9182
addS 5 0
law 9184
subst 9175 9177 6 9183 9185
refl 9172
law 9187
subst 9174 9172 6 9186 9188
subst 9171 9172 6777 9173 9189
refl 7
law 9191
subst 9170 6 6777 9190 9192
subst 9156 8615 9153 9169 9193
subst 9155 7 9153 9194 9192
+ 450 5
spec 8617 1 8618
spec 8616 5 9197
= 9151 42
= 6 1
+ 1 51
spec 15 1 1248
spec 14 51 9202
= 1 9172
= 9172 1
+ 1 0
s 9206
= 9177 193
add0 1
law 9209
refl 9207
law 9211
subst 9208 9206 1 9210 9212
addS 1 0
law 9214
subst 9205 9207 193 9213 9215
refl 9201
law 9217
subst 9204 9201 193 9216 9218
subst 9200 9201 450 9203 9219
refl 9148
law 9221
subst 9199 193 450 9220 9222
subst 9152 9196 9153 9198 9223
subst 9152 9153 7 9195 9224
subst 9152 7 17 1248 9225
mp 9149 9150 9226
intro 9227
mp 801 9147 9228
mp 219 9229 1248
mp 5943 9143 9230
* 5514 5
s 8484
= 9232 9233
imp 9234 89
all 9235
imp 9236 89
imp 9237 89
all 9238
imp 9239 89
* 3853 1
* 3852 3852
* 3852 9242
s 9243
= 9241 9244
imp 9245 89
all 9246
= 450 3852
imp 9248 89
all 9249
imp 9250 89
spec 733 758 1248
= 450 266
imp 9253 89
all 9254
imp 9255 89
imp 602 9256
imp 6126 9257
spec 609 168 1248
spec 9258 260 9259
mp 6122 9260 6157
mp 5407 9261 1248
mp 9251 9252 9262
* 261 536
s 9264
* 9265 5
s 8469
= 9266 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
* 258 17
* 258 5513
* 9275 9276
+ 9277 5
* 5514 9278
= 9279 9233
imp 9280 89
all 9281
imp 9282 89
* 281 3852
* 2711 9284
+ 9285 1
spec 9272 9286 1248
* 3853 9286
* 4513 9285
s 9289
= 9288 9290
spec 9281 9285 1248
= 9279 1
* 3853 9285
+ 9294 9241
* 5514 9277
+ 9296 9232
= 9297 1
+ 9294 9244
* 5513 5513
* 5513 9300
s 9301
+ 9296 9302
= 9303 1
* 875 9285
s 9305
+ 9294 9306
* 4426 9277
s 9308
+ 9296 9309
= 9310 1
+ 3853 875
* 9312 9285
s 9313
+ 5514 4426
* 9315 9277
s 9316
* 1 9277
s 9318
= 9317 9319
= 1 4542
= 4542 1
+ 281 168
* 9323 397
s 9324
+ 258 281
* 9326 484
s 9327
= 9328 1
+ 3852 875
s 9330
= 1 9315
+ 5514 1
+ 5513 1
s 9334
= 9333 9335
spec 11 3852 1248
spec 9336 875 9337
refl 9312
law 9339
subst 9332 9312 9331 9338 9340
= 9328 193
* 9326 1
+ 269 286
= 9343 9344
+ 261 5
* 9346 1
* 261 1
+ 9348 59
= 9347 9349
all 9350
spec 80 281 1248
spec 9351 168 9352
spec 9345 397 9353
refl 9325
law 9355
subst 9342 9324 9330 9354 9356
subst 9329 9331 9312 9341 9357
s 2927
= 4542 9359
+ 281 17
s 9361
= 1 9326
addS 281 17
law 9364
refl 9323
law 9366
subst 9363 9323 9362 9365 9367
= 261 193
+ 258 112
= 1 9370
refl 9361
law 9372
subst 9371 9361 127 1248 9373
refl 258
law 9375
subst 9369 127 9361 9374 9376
subst 6788 9362 9323 9368 9377
refl 4513
law 9379
subst 9360 258 9323 9378 9380
subst 9322 9325 9312 9358 9381
subst 9321 4513 9312 9382 9380
refl 9314
law 9384
subst 9320 9312 4513 9383 9385
+ 9294 9305
s 9387
+ 9296 9308
s 9389
= 9390 193
= 1 9316
* 9315 1
* 5514 1
* 4426 1
+ 9394 9395
= 9393 9396
+ 9265 5
* 9398 1
* 9265 1
+ 9400 59
= 9399 9401
all 9402
spec 80 3853 1248
spec 9403 875 9404
spec 9397 9285 9405
refl 9313
law 9407
subst 9392 9313 9387 9406 9408
refl 9388
law 9410
subst 9391 9387 9313 9409 9411
addS 9294 9305
law 9413
subst 9311 9388 9314 9412 9414
subst 9311 9314 9290 9386 9415
+ 9296 193
= 9303 9417
= 1 9308
= 9308 1
* 168 2711
* 397 9284
* 9421 9422
* 484 9276
* 1 9424
= 9425 9301
* 281 9275
= 1 9427
= 9427 1
* 168 5
* 281 9430
* 281 17
* 258 9432
= 9433 269
refl 9431
law 9435
subst 9434 9430 397 1248 9436
+ 8937 1826
+ 7256 9438
+ 5 9439
= 1 9433
= 9433 1
+ 5 7256
* 3100 9443
* 3158 7239
= 9445 1
+ 9443 9438
+ 7239 1
+ 17 8634
= 9448 9449
spec 6517 7256 6518
spec 9450 9438 9451
* 51 9443
* 112 9443
+ 9453 9454
* 51 7239
* 127 7239
+ 9456 9457
= 9458 1
+ 9443 9454
+ 7239 9457
= 9461 9448
= 9457 1
+ 1826 8937
+ 1 1828
= 8602 9465
spec 15 1826 1248
spec 9466 8937 9467
* 112 7256
+ 148 9469
* 127 7234
+ 146 9471
= 9472 1
+ 1826 9469
+ 1828 9471
= 9475 8602
= 9471 1
* 5 735
* 17 2606
= 9479 70
refl 9478
law 9481
subst 9480 735 7234 7637 9482
* 1826 17
spec 1990 17 1991
* 148 17
* 146 112
= 9487 583
refl 9486
law 9489
subst 9488 148 1826 1963 9490
= 1 9487
spec 2002 17 2009
subst 9492 9486 9469 9493 9490
subst 9477 9486 9484 9491 9494
subst 9477 9484 9478 9485 9495
subst 9477 9478 8937 9483 9496
refl 9474
law 9498
subst 9476 9469 8937 9497 9499
+ 1 9471
= 9472 9501
refl 9470
law 9503
subst 9502 148 1826 1963 9504
subst 9473 9474 9464 9500 9505
* 127 25
+ 146 1960
= 9507 9508
* 260 8
+ 2003 6774
= 9510 9511
all 9512
spec 74 112 1248
spec 9513 5 9514
spec 9509 7256 9515
subst 9463 9470 9464 9506 9516
subst 9463 9464 9438 9468 9517
refl 9460
law 9519
subst 9462 9454 9438 9518 9520
+ 1 9457
= 9458 9522
= 9456 1
* 51 7256
+ 378 9525
+ 3746 8010
= 9527 1
+ 5 9525
+ 17 8010
= 9530 25
spec 56 7256 1248
refl 9529
law 9533
subst 9531 9525 7256 9532 9534
+ 1 8010
= 9527 9536
refl 9526
law 9538
subst 9537 378 5 8024 9539
subst 9528 9529 9443 9535 9540
spec 8031 7256 8037
subst 9524 9526 9443 9541 9542
refl 9455
law 9544
subst 9523 9453 9443 9543 9545
subst 9459 9460 9447 9521 9546
spec 8131 9443 8132
subst 9446 9455 9447 9547 9548
subst 9446 9447 9440 9452 9549
* 3100 9430
* 3158 9432
= 9552 8129
= 9432 1
* 3098 5
* 3100 17
= 9556 1
+ 378 69
+ 3746 735
= 9559 1
+ 5 69
+ 17 735
= 9562 25
refl 9561
law 9564
subst 9563 69 7256 8838 9565
= 9559 8962
refl 9558
law 9568
subst 9567 378 5 8024 9569
subst 9560 9561 9443 9566 9570
= 8111 8114
spec 6781 17 6782
spec 9572 5 9573
subst 9557 9558 9443 9571 9574
= 9432 2080
refl 9430
law 9577
subst 9576 168 3098 3148 9578
subst 9554 9555 9443 9575 9579
refl 9551
law 9581
subst 9553 9430 9443 9580 9582
* 1 9432
= 9433 9584
subst 9585 281 3100 7611 9436
subst 9442 9551 9444 9583 9586
subst 9442 9444 9440 9550 9587
subst 9441 9431 9440 9588 9436
+ 5 1826
* 3098 9590
+ 17 1828
* 3100 9592
= 9593 1
+ 7256 8937
+ 9590 9595
+ 7234 9036
+ 9592 9597
= 9598 1
+ 1826 9595
+ 5 9600
+ 1828 9597
+ 17 9602
= 9603 25
= 9602 1
+ 7256 9464
+ 1828 9036
+ 7234 9607
= 9608 8634
refl 9606
law 9610
subst 9609 9464 9438 9468 9611
+ 1828 8634
+ 7234 8602
= 9613 9614
+ 1025 8
+ 1025 1
+ 5 9617
= 9616 9618
all 9619
spec 34 1826 1248
spec 9620 7256 9621
spec 9615 8937 9622
subst 9605 9606 9439 9612 9623
refl 9601
law 9625
subst 9604 9600 9439 9624 9626
+ 9592 1
+ 17 8602
= 9628 9629
spec 6517 1826 6518
spec 9630 9595 9631
subst 9599 9601 9440 9627 9632
* 51 9590
* 17 9590
+ 9634 9635
* 51 9592
* 112 9592
+ 9637 9638
= 9639 1
+ 9590 9635
+ 9592 9638
= 9642 9628
= 9638 1
+ 69 9072
* 112 1828
+ 735 9646
= 9647 1
+ 7256 9072
+ 7234 9646
= 9650 8634
= 9646 1
* 7256 112
spec 8703 112 8704
* 735 127
= 9655 1874
refl 9082
law 9657
subst 9656 69 7256 8838 9658
= 1 9655
spec 8980 112 8981
subst 9660 9082 9072 9661 9658
subst 9652 9082 9653 9659 9662
subst 9652 9653 8937 9654 9663
refl 9649
law 9665
subst 9651 9072 8937 9664 9666
+ 1 9646
= 9647 9668
refl 9645
law 9670
subst 9669 69 7256 8838 9671
subst 9648 9649 9595 9667 9672
* 112 25
+ 735 679
= 9674 9675
spec 7450 5 7451
spec 9676 1826 9677
subst 9644 9645 9595 9673 9678
refl 9641
law 9680
subst 9643 9635 9595 9679 9681
+ 1 9638
= 9639 9683
= 9637 1
+ 378 8740
* 51 1828
+ 3746 9687
= 9688 1
+ 5 8740
+ 17 9687
= 9691 25
spec 56 1826 1248
refl 9690
law 9694
subst 9692 8740 1826 9693 9695
+ 1 9687
= 9688 9697
refl 9686
law 9699
subst 9698 378 5 8024 9700
subst 9689 9690 9590 9696 9701
spec 8031 1826 8037
subst 9685 9686 9590 9702 9703
refl 9636
law 9705
subst 9684 9634 9590 9704 9706
subst 9640 9641 9596 9682 9707
spec 9572 9590 9573
subst 9594 9636 9596 9708 9709
subst 9594 9596 9440 9633 9710
* 3098 2711
* 3100 9275
= 9713 8111
= 9275 1
* 3100 5
* 3158 17
= 9717 1
+ 378 148
+ 3746 146
= 9720 1
+ 5 148
+ 17 146
= 9723 25
refl 9722
law 9725
subst 9724 148 1826 1963 9726
+ 1 146
= 9720 9728
refl 9719
law 9730
subst 9729 378 5 8024 9731
subst 9721 9722 9590 9727 9732
spec 8131 5 8132
subst 9718 9719 9590 9733 9734
= 9275 2080
refl 2711
law 9737
subst 9736 281 3100 7611 9738
subst 9715 9716 9590 9735 9739
refl 9712
law 9741
subst 9714 2711 9590 9740 9742
* 1 9275
= 9427 9744
refl 9421
law 9746
subst 9745 168 3098 3148 9747
subst 9429 9712 9591 9743 9748
subst 9429 9591 9440 9711 9749
subst 9429 9440 9431 9589 9750
subst 9429 9431 3852 9437 9751
subst 9428 9421 3852 9752 9747
* 5513 1
= 9754 9301
= 1 9424
= 9424 1
* 397 281
* 9758 3852
* 484 258
* 9760 5513
* 1 5513
= 9761 9762
* 484 1
= 9764 2927
spec 66 397 1248
spec 9765 281 9766
refl 9759
law 9768
subst 9763 9758 3852 9767 9769
= 1 9761
* 9760 1
* 484 269
= 9772 9773
* 1921 1
* 536 59
= 9775 9776
all 9777
spec 86 397 1248
spec 9778 281 9779
spec 9774 3852 9780
subst 9771 9759 9422 9781 9769
subst 9757 9759 9242 9770 9782
refl 9422
law 9784
subst 9756 9422 9242 9783 9785
refl 9243
law 9787
subst 9755 9242 9422 9786 9788
subst 9426 3852 9421 9753 9789
* 9275 1
* 4426 9791
* 9427 9764
= 9792 9793
* 4472 59
* 536 1
* 266 9796
= 9795 9797
all 9798
* 261 17
* 9800 59
* 556 70
= 9801 9802
all 9803
all 9804
spec 741 168 1248
spec 9805 397 9806
spec 9799 2711 9807
spec 9794 9284 9808
subst 9420 9423 9243 9790 9809
refl 9305
law 9811
subst 9419 9305 9243 9810 9812
refl 9299
law 9814
subst 9418 9243 9305 9813 9815
subst 9304 9307 9290 9416 9816
+ 9296 1
= 9297 9818
refl 9295
law 9820
subst 9819 9241 9244 1248 9821
subst 9298 9299 9290 9817 9822
+ 9277 1
* 5514 9824
+ 9296 9394
= 9825 9826
* 9265 8
+ 9266 9400
= 9828 9829
all 9830
spec 74 3853 1248
spec 9831 9285 9832
spec 9827 1 9833
subst 9293 9295 9290 9823 9834
mp 9291 9292 9835
intro 9836
mp 9283 9287 9837
intro 9838
mp 9274 1248 9839
intro 9840
gen 9841
mp 9247 9263 9842
intro 9843
dne 9844
mp 9240 1248 9845
intro 9846
gen 9847
mp 9140 9231 9848
intro 9849
dne 9850
mp 9137 1248 9851
intro 9852
gen 9853
mp 253 1248 9854
intro 9855
dne 9856
intro 9857
intro 9858
intro 9859
intro 9860
gen 9861
gen 9862
gen 9863
gen 9864
mp 779 9127 9865
intro 9866
* 2606 69
= 9868 1
* 112 83
* 112 69
* 127 9871
= 9872 1
* 112 7549
* 146 148
= 1 9875
spec 2002 70 2009
refl 737
law 9878
subst 9876 737 9874 9877 9879
= 9872 1960
= 9871 1
* 17 148
= 1 9883
= 9883 1
= 9883 70
refl 7549
law 9887
subst 9886 70 2080 8689 9888
subst 9885 9070 8933 9091 9889
subst 9884 7549 8933 9890 9888
* 17 64
= 9469 1
* 1 69
= 9478 59
refl 9894
law 9896
subst 9895 69 7256 8838 9897
* 2080 5
spec 8681 5 8682
* 70 5
= 9486 2080
refl 9901
law 9903
subst 9902 70 2080 8689 9904
= 1 9486
spec 1865 5 8694
subst 9906 9901 9892 9907 9904
subst 9893 9901 9899 9905 9908
subst 9893 9899 9894 9900 9909
subst 9893 9894 8933 9898 9910
= 9871 679
refl 83
law 9913
subst 9912 59 64 8662 9914
subst 9882 9892 8933 9911 9915
subst 9882 8933 7549 9891 9916
refl 9870
law 9918
subst 9881 83 7549 9917 9919
subst 9873 9874 737 9880 9920
spec 7945 59 7946
subst 9869 9870 737 9921 9922
gen 9923
gen 9924
gen 9925
gen 9926
mp 742 9867 9927
intro 9928
spec 724 1 1248
mp 602 9930 1248
* 168 1
* 17 8568
s 9933
= 9932 9934
imp 9935 89
all 9936
imp 9937 89
s 59
* 6 9939
= 9940 728
spec 9936 9939 1248
s 64
* 193 9943
* 1 1
* 1 9945
s 9946
= 9944 9947
subst 3021 5 193 1248 3023
* 6 5
s 9950
* 4102 9951
= 9952 1
+ 9945 9946
+ 9945 9954
+ 9945 9955
+ 1 9956
+ 1 9957
+ 1 9958
+ 51 9959
+ 51 9960
* 193 193
* 193 9962
s 9963
* 6 6
* 6 9965
s 9966
= 1 9967
= 9967 1
+ 9960 51
+ 726 727
+ 726 9971
+ 726 9972
+ 5 9973
+ 5 9974
+ 5 9975
+ 51 9976
+ 9977 51
= 9978 1
+ 9959 51
+ 51 9980
+ 9976 51
+ 51 9982
= 9983 450
= 9982 1
+ 51 9958
+ 1 9986
spec 8067 9958 8069
+ 9958 51
+ 1 9989
+ 9975 51
+ 5 9991
= 9992 8
= 9991 1
+ 51 9957
+ 1 9995
spec 8067 9957 8069
+ 9957 51
+ 1 9998
+ 9974 51
+ 5 10000
= 10001 8
= 10000 1
+ 51 9956
+ 1 10004
spec 8067 9956 8069
+ 9956 51
+ 1 10007
+ 9973 51
+ 5 10009
= 10010 8
= 10009 1
+ 51 9955
+ 9945 10013
+ 726 450
+ 726 1
+ 51 10016
= 10015 10017
+ 8568 8
+ 8568 1
+ 5 10020
= 10019 10021
all 10022
spec 34 9945 1248
spec 10023 51 10024
spec 10018 9955 10025
+ 9955 51
+ 9945 10027
+ 9972 51
+ 726 10029
= 10030 10016
= 10029 1
+ 51 9954
+ 9945 10033
spec 10018 9954 10025
+ 9954 51
+ 9945 10036
+ 9971 51
+ 726 10038
= 10039 10016
= 10038 1
+ 51 9946
+ 9945 10042
spec 10018 9946 10025
+ 9946 51
+ 9945 10045
+ 727 51
+ 726 10047
= 10048 10016
+ 727 1
+ 1 727
= 10050 10051
spec 15 9946 1248
spec 10052 51 10053
refl 10046
law 10055
subst 10049 10045 10042 10054 10056
+ 9971 1
+ 726 10050
= 10058 10059
+ 8568 5
+ 10061 1
= 10062 10019
all 10063
spec 23 9945 1248
spec 10064 9946 10065
spec 10060 51 10066
subst 10041 10046 10043 10057 10067
subst 10041 10043 10033 10044 10068
refl 10037
law 10070
subst 10040 10036 10033 10069 10071
+ 9972 1
+ 726 10058
= 10073 10074
spec 10064 9954 10065
spec 10075 51 10076
subst 10032 10037 10034 10072 10077
subst 10032 10034 10013 10035 10078
refl 10028
law 10080
subst 10031 10027 10013 10079 10081
+ 9973 1
+ 726 10073
= 10083 10084
spec 10064 9955 10065
spec 10085 51 10086
subst 10012 10028 10014 10082 10087
subst 10012 10014 10004 10026 10088
refl 10008
law 10090
subst 10011 10007 10004 10089 10091
+ 9974 1
+ 5 10083
= 10093 10094
spec 22 9956 6560
spec 10095 51 10096
subst 10003 10008 10005 10092 10097
subst 10003 10005 9995 10006 10098
refl 9999
law 10100
subst 10002 9998 9995 10099 10101
+ 9975 1
+ 5 10093
= 10103 10104
spec 22 9957 6560
spec 10105 51 10106
subst 9994 9999 9996 10102 10107
subst 9994 9996 9986 9997 10108
refl 9990
law 10110
subst 9993 9989 9986 10109 10111
+ 9976 1
+ 5 10103
= 10113 10114
spec 22 9958 6560
spec 10115 51 10116
subst 9985 9990 9987 10112 10117
subst 9985 9987 9960 9988 10118
refl 9981
law 10120
subst 9984 9980 9960 10119 10121
+ 9977 1
+ 51 10113
= 10123 10124
spec 8617 9959 8618
spec 10125 51 10126
subst 9979 9981 9961 10122 10127
s 9960
= 1 9978
+ 9960 0
s 10131
+ 9977 0
s 10133
= 10134 193
add0 9960
law 10136
refl 10132
law 10138
subst 10135 10131 9960 10137 10139
addS 9960 0
law 10141
subst 9979 10132 10129 10140 10142
refl 9970
law 10144
subst 10130 9970 10129 10143 10145
= 9967 193
= 9966 1
+ 1 9945
+ 1 10149
+ 51 10150
* 450 10151
+ 5 726
+ 5 10153
+ 51 10154
* 6777 10155
= 10156 1
+ 1 9955
+ 10151 10158
+ 5 9972
+ 10155 10160
= 10161 1
+ 10150 10158
+ 51 10163
+ 10154 10160
+ 51 10165
= 10166 450
= 10165 1
+ 10149 10158
+ 1 10169
+ 10153 10160
+ 5 10171
= 10172 8
= 10171 1
+ 9945 10158
+ 1 10175
+ 726 10160
+ 5 10177
= 10178 8
+ 726 8
+ 5 10016
= 10180 10181
spec 10023 1 10024
spec 10182 9955 10183
refl 10176
law 10185
subst 10179 10175 9957 10184 10186
+ 10153 1
= 10188 10181
spec 22 9945 6560
spec 10189 10158 10190
subst 10174 10176 9958 10187 10191
refl 10170
law 10193
subst 10173 10169 9958 10192 10194
+ 10154 1
+ 5 10188
= 10196 10197
spec 22 10149 6560
spec 10198 10158 10199
subst 10168 10170 9959 10195 10200
refl 10164
law 10202
subst 10167 10163 9959 10201 10203
+ 10155 1
+ 51 10196
= 10205 10206
spec 8617 10150 8618
spec 10207 10158 10208
subst 10162 10164 9960 10204 10209
* 51 10151
* 1 10151
+ 10211 10212
* 51 10155
* 5 10155
+ 10214 10215
= 10216 1
+ 10151 10212
+ 10155 10215
= 10219 10205
= 10215 1
* 1 10150
+ 52 10222
* 5 10154
+ 6612 10224
= 10225 1
+ 1 10222
+ 5 10224
= 10228 8
= 10224 1
* 1 10149
+ 9945 10231
* 5 10153
+ 726 10233
= 10234 10016
* 5 8
+ 726 59
= 10236 10237
spec 73 1 6665
spec 10238 9945 10239
refl 10232
law 10241
subst 10235 10231 9954 10240 10242
spec 10238 10149 10239
subst 10230 10232 9955 10243 10244
refl 10227
law 10246
subst 10229 10222 9955 10245 10247
+ 1 10224
= 10225 10249
refl 10223
law 10251
subst 10250 52 1 6673 10252
subst 10226 10227 10158 10248 10253
spec 6680 10150 6681
subst 10221 10223 10158 10254 10255
refl 10218
law 10257
subst 10220 10212 10158 10256 10258
+ 1 10215
= 10216 10260
= 10214 1
* 51 10150
+ 8737 10263
* 51 10154
+ 8737 10265
= 10266 1
+ 51 10263
+ 51 10265
= 10269 450
= 10265 1
* 51 10149
+ 55 10272
* 51 10153
+ 378 10274
= 10275 1
+ 1 10272
+ 5 10274
= 10278 8
= 10274 1
* 51 9945
+ 55 10281
* 51 726
+ 378 10283
= 10284 1
+ 1 10281
+ 5 10283
= 10287 8
spec 56 9945 1248
refl 10286
law 10290
subst 10288 10281 9945 10289 10291
+ 1 10283
= 10284 10293
refl 10282
law 10295
subst 10294 55 1 7164 10296
subst 10285 10286 10149 10292 10297
spec 8035 1 8036
spec 8034 9945 10299
subst 10280 10282 10149 10298 10300
refl 10277
law 10302
subst 10279 10272 10149 10301 10303
+ 1 10274
= 10275 10305
refl 10273
law 10307
subst 10306 55 1 7164 10308
subst 10276 10277 10150 10304 10309
spec 8034 10149 10299
subst 10271 10273 10150 10310 10311
refl 10268
law 10313
subst 10270 10263 10150 10312 10314
+ 1 10265
= 10266 10316
refl 10264
law 10318
subst 10317 8737 51 8752 10319
subst 10267 10268 10151 10315 10320
spec 8759 10150 8760
subst 10262 10264 10151 10321 10322
refl 10213
law 10324
subst 10261 10211 10151 10323 10325
subst 10217 10218 10159 10259 10326
spec 6781 1 6782
spec 6780 10151 10328
subst 10157 10213 10159 10327 10329
subst 10157 10159 9960 10210 10330
* 450 9962
* 6777 9965
= 10333 6778
= 9965 1
* 450 450
* 6777 6777
= 10337 1
+ 450 10149
spec 8616 10149 9197
* 1 450
+ 8757 10341
* 51 6777
* 5 6777
+ 10343 10344
= 10345 1
+ 450 10341
+ 6777 10344
= 10348 8615
= 10344 1
+ 52 9945
+ 6612 726
+ 1 726
= 10352 10353
refl 10351
law 10355
subst 10354 52 1 6673 10356
spec 6680 1 6681
subst 10350 10351 10149 10357 10358
refl 10347
law 10360
subst 10349 10341 10149 10359 10361
+ 1 10344
= 10345 10363
= 10343 1
+ 8737 378
= 10366 1
+ 51 55
+ 51 378
= 10369 450
refl 10368
law 10371
subst 10370 55 1 7164 10372
+ 1 378
= 10366 10374
refl 8758
law 10376
subst 10375 8737 51 8752 10377
subst 10367 10368 450 10373 10378
spec 8759 1 8760
subst 10365 8758 450 10379 10380
refl 10342
law 10382
subst 10364 8757 450 10381 10383
subst 10346 10347 10339 10362 10384
spec 6780 450 10328
subst 10338 10342 10339 10385 10386
subst 10338 10339 10151 10340 10387
* 450 193
* 6777 6
= 10390 6778
refl 10389
law 10392
subst 10391 193 450 9220 10393
* 1 6
= 9965 10395
refl 9962
law 10397
subst 10396 193 450 9220 10398
subst 10335 10389 10336 10394 10399
subst 10335 10336 10151 10388 10400
refl 10332
law 10402
subst 10334 9962 10151 10401 10403
* 1 9965
= 9966 10405
refl 9963
law 10407
subst 10406 193 450 9220 10408
subst 10148 10332 10152 10404 10409
subst 10148 10152 9960 10331 10410
refl 9964
law 10412
subst 10147 9963 9960 10411 10413
subst 9969 10129 9970 10146 10414
subst 9969 9970 9961 10128 10415
subst 9968 9964 9961 10416 10413
+ 51 450
+ 51 10149
* 10418 10419
+ 51 6777
+ 51 10153
* 10421 10422
= 10423 1
+ 1 10158
+ 51 10425
+ 10419 10426
+ 5 10160
+ 51 10428
+ 10422 10429
= 10430 1
+ 10149 10426
+ 51 10432
+ 10153 10429
+ 51 10434
= 10435 450
= 10434 1
+ 9945 10426
+ 1 10438
+ 726 10429
+ 5 10440
= 10441 8
= 10440 1
+ 9945 10425
+ 51 10444
+ 726 10428
+ 51 10446
= 10447 450
= 10446 1
spec 10182 10158 10183
subst 10449 10176 9958 10187 10450
refl 10445
law 10452
subst 10448 10444 9958 10451 10453
spec 10018 10425 10025
subst 10443 10445 9986 10454 10455
refl 10439
law 10457
subst 10442 10438 9986 10456 10458
spec 10189 10426 10190
subst 10437 10439 9987 10459 10460
subst 10437 9987 9960 9988 10461
refl 10433
law 10463
subst 10436 10432 9960 10462 10464
+ 10422 1
+ 51 10188
= 10466 10467
spec 8617 10149 8618
spec 10468 10426 10469
subst 10431 10433 9961 10465 10470
* 51 10419
* 450 10419
+ 10472 10473
* 51 10422
* 6777 10422
+ 10475 10476
= 10477 1
+ 10419 10473
+ 10422 10476
= 10480 10466
= 10476 1
+ 1 9954
+ 10419 10483
+ 5 9971
+ 10422 10485
= 10486 1
+ 10149 10483
+ 51 10488
+ 10153 10485
+ 51 10490
= 10491 450
= 10490 1
+ 9945 10483
+ 1 10494
+ 726 10485
+ 5 10496
= 10497 8
spec 10182 9954 10183
refl 10495
law 10500
subst 10498 10494 10158 10499 10501
spec 10189 10483 10190
subst 10493 10495 10425 10502 10503
refl 10489
law 10505
subst 10492 10488 10425 10504 10506
spec 10468 10483 10469
subst 10487 10489 10426 10507 10508
* 1 10419
+ 10472 10510
* 5 10422
+ 10475 10512
= 10513 1
+ 10419 10510
+ 10422 10512
= 10516 10466
= 10512 1
+ 52 10231
+ 6612 10233
= 10520 1
+ 1 10231
+ 5 10233
= 10523 8
refl 10522
law 10525
subst 10524 10231 9954 10240 10526
+ 1 10233
= 10520 10528
refl 10519
law 10530
subst 10529 52 1 6673 10531
subst 10521 10522 10483 10527 10532
spec 6680 10149 6681
subst 10518 10519 10483 10533 10534
refl 10515
law 10536
subst 10517 10510 10483 10535 10537
+ 1 10512
= 10513 10539
= 10475 1
+ 8737 10272
+ 8737 10274
= 10543 1
+ 51 10272
+ 51 10274
= 10546 450
refl 10545
law 10548
subst 10547 10272 10149 10301 10549
= 10543 10305
refl 10542
law 10552
subst 10551 8737 51 8752 10553
subst 10544 10545 10419 10550 10554
spec 8759 10149 8760
subst 10541 10542 10419 10555 10556
refl 10511
law 10558
subst 10540 10472 10419 10557 10559
subst 10514 10515 10484 10538 10560
spec 6780 10419 10328
subst 10482 10511 10484 10561 10562
subst 10482 10484 10426 10509 10563
refl 10479
law 10565
subst 10481 10473 10426 10564 10566
+ 1 10476
= 10477 10568
refl 10474
law 10570
subst 10569 10472 10419 10557 10571
subst 10478 10479 10427 10567 10572
* 10421 1
+ 55 6778
= 10574 10575
spec 6781 450 6782
spec 10576 10419 10577
subst 10424 10474 10427 10573 10578
subst 10424 10427 9961 10471 10579
* 193 1
s 10581
* 10418 10582
* 10421 9951
= 10584 10574
= 9951 1
+ 10149 51
+ 10153 51
= 10588 1
+ 51 9945
+ 1 10590
spec 8067 9945 8069
+ 9945 51
+ 1 10593
+ 726 51
+ 5 10595
= 10596 8
= 10016 10353
spec 15 9945 1248
spec 10598 51 10599
refl 10594
law 10601
subst 10597 10593 10590 10600 10602
spec 10189 51 10190
subst 10589 10594 10591 10603 10604
subst 10589 10591 10419 10592 10605
s 10149
= 1 10588
+ 10149 0
s 10609
+ 10153 0
s 10611
= 10612 193
add0 10149
law 10614
refl 10610
law 10616
subst 10613 10609 10149 10615 10617
addS 10149 0
law 10619
subst 10589 10610 10607 10618 10620
refl 10587
law 10622
subst 10608 10587 10607 10621 10623
= 9951 193
= 9950 1
* 450 1
* 6777 5
= 10628 1
+ 55 9945
+ 378 726
= 10631 10353
refl 10630
law 10633
subst 10632 55 1 7164 10634
spec 6780 1 10328
subst 10629 10630 10149 10635 10636
= 9950 64
refl 10581
law 10639
subst 10638 193 450 9220 10640
subst 10626 10627 10149 10637 10641
refl 10582
law 10643
subst 10625 10581 10149 10642 10644
subst 10586 10607 10587 10624 10645
subst 10586 10587 10419 10606 10646
refl 10583
law 10648
subst 10585 10582 10419 10647 10649
* 1 9951
= 9952 10651
s 193
= 4102 1
+ 450 51
+ 6777 51
= 10656 1
+ 51 9201
+ 51 9172
= 10659 450
refl 10658
law 10661
subst 10660 9201 450 9203 10662
spec 8616 51 9197
subst 10657 10658 10418 10663 10664
s 450
= 1 10656
+ 450 0
s 10668
+ 6777 0
s 10670
= 10671 193
add0 450
law 10673
refl 10669
law 10675
subst 10672 10668 450 10674 10676
addS 450 0
law 10678
subst 10657 10669 10666 10677 10679
refl 10655
law 10681
subst 10667 10655 10666 10680 10682
= 4102 193
refl 10653
law 10685
subst 10684 193 450 9220 10686
subst 10654 10666 10655 10683 10687
subst 10654 10655 10418 10665 10688
* 10653 10582
refl 10690
law 10691
subst 10652 10653 10418 10689 10692
subst 9953 10583 10420 10650 10693
subst 9953 10420 9961 10580 10694
subst 9953 9961 9964 10417 10695
subst 9948 193 5 9949 10696
mp 9941 9942 10697
intro 10698
mp 9938 1248 10699
intro 10700
gen 10701
mp 196 9931 10702
intro 10703
dne 10704
intro 10705
gen 10706
mp 734 9929 10707
intro 10708
spec 198 1 1248
= 0 1
imp 10711 89
imp 602 10712
spec 189 0 1248
spec 10713 1 10714
mp 602 10715 1248
subst 2680 1 0 1248 2700
mp 10711 10716 10717
intro 10718
mp 192 10710 10719
intro 10720
gen 10721
mp 725 10709 10722
intro 10723
= 8 281
imp 10725 89
all 10726
imp 10727 89
imp 10728 709
imp 602 10729
all 10730
imp 10731 713
imp 10732 89
imp 10733 89
imp 602 10734
imp 10735 89
imp 10736 89
all 10737
imp 10738 89
imp 721 10739
all 10740
= 8 0
imp 10742 89
all 10743
imp 10744 89
imp 10745 709
imp 602 10746
all 10747
imp 10748 200
imp 10749 89
imp 10750 89
imp 602 10751
imp 10752 89
imp 10753 89
all 10754
imp 10755 89
ind 721
= 59 168
imp 10758 89
all 10759
imp 10760 89
imp 10745 10761
imp 602 10762
all 10763
imp 102 89
imp 10764 10765
imp 10766 89
imp 10767 89
imp 454 10768
imp 10769 89
spec 10754 193 1248
mp 454 1248 9142
= 450 0
imp 10773 89
all 10774
imp 10775 89
spec 181 0 1248
imp 108 602
imp 598 10778
all 10779
spec 125 51 1248
spec 10780 1 10781
spec 10779 0 10782
mp 602 10783 1248
mp 10745 10784 1248
mp 10776 10777 10785
intro 10786
dne 10787
intro 10788
intro 10789
gen 10790
mp 10764 1248 10791
mp 102 10792 5887
intro 10793
mp 10767 10772 10794
intro 10795
mp 10770 10771 10796
intro 10797
mp 10756 10757 10798
= 8 258
imp 10800 89
all 10801
imp 10802 89
imp 10803 709
imp 602 10804
all 10805
imp 922 89
imp 10806 10807
imp 10808 89
imp 10809 89
imp 602 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
* 5 168
= 450 10816
imp 10817 89
all 10818
imp 10819 89
* 17 281
= 59 10821
imp 10822 89
all 10823
imp 10824 89
imp 10728 10825
imp 602 10826
all 10827
= 113 10816
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
imp 10828 10833
imp 10834 89
imp 10835 89
imp 10820 10836
imp 10837 89
spec 10813 10395 1248
= 450 168
imp 10840 89
all 10841
imp 10842 89
spec 609 1 1248
spec 608 6 10844
mp 602 10845 1248
spec 454 5 1248
mp 10843 10846 10847
mp 10820 1248 10848
= 1 168
imp 10850 89
= 70 112
imp 10852 89
all 10853
imp 10854 89
= 70 148
imp 10856 89
all 10857
imp 10858 89
imp 10855 10859
spec 690 1 1248
spec 689 5 10861
spec 10860 168 10862
imp 750 794
imp 602 10864
spec 10865 1 1248
mp 602 10866 1248
spec 692 17 8450
spec 209 168 8448
mp 10728 10869 1248
mp 10851 10870 1248
mp 298 10868 10871
mp 705 10867 10872
mp 709 10863 10873
mp 10825 1248 10874
intro 10875
= 64 10816
spec 10823 5 1248
= 2080 10821
subst 2680 1 168 1248 2700
* 1 281
= 286 10881
spec 66 168 1248
spec 10882 5 10883
subst 10879 168 1 10880 10884
mp 10877 10878 10885
intro 10886
mp 10825 1248 10887
intro 10888
mp 10851 10876 10889
intro 10890
dne 10891
intro 10892
intro 10893
gen 10894
mp 10828 1248 10895
= 8 10816
imp 10897 89
all 10898
imp 10899 89
spec 4994 1 4995
spec 6067 10395 10901
mp 121 10902 1248
spec 700 1 1248
spec 699 6 10904
mp 10843 10905 10847
mp 10900 10903 10906
mp 10832 10896 10907
intro 10908
mp 10835 10849 10909
intro 10910
mp 10838 10839 10911
intro 10912
intro 10913
mp 121 1248 1248
intro 10915
intro 10916
mp 714 1248 10917
intro 10918
dne 10919
mp 121 10914 10920
intro 10921
mp 712 1248 1248
intro 10923
intro 10924
mp 714 1248 10925
intro 10926
dne 10927
mp 712 10922 10928
intro 10929
mp 715 1248 1248
intro 10931
intro 10932
mp 717 1248 10933
intro 10934
dne 10935
mp 715 10930 10936
intro 10937
mp 717 1248 5173
intro 10939
dne 10940
mp 602 10938 10941
intro 10942
mp 718 10943 1248
mp 10815 1248 10944
intro 10945
gen 10946
mp 720 1248 10947
intro 10948
dne 10949
intro 10950
gen 10951
mp 10741 10799 10952
gen 10953
mp 723 10724 10954
intro 10955
+ 6615 1
= 10957 69
imp 10958 89
all 10959
imp 10960 89
= 25 6615
imp 10962 89
all 10963
imp 10964 89
= 113 7437
imp 10966 89
all 10967
imp 10968 89
+ 7437 1
= 10970 5
imp 10971 89
all 10972
imp 10973 89
imp 10974 121
imp 10969 10975
spec 6068 6612 6069
spec 10976 59 10977
= 5 6612
imp 4081 121
spec 110 5 1248
spec 10980 6612 10981
= 1 6615
refl 6612
law 10984
subst 10983 6612 5 2702 10985
mp 10979 10982 10986
mp 10965 10978 10987
= 10970 148
imp 10989 89
all 10990
imp 10991 89
imp 602 10992
imp 8257 10993
= 147 3015
imp 10995 89
all 10996
imp 10997 89
imp 108 10998
imp 6118 10999
all 11000
= 3106 112
imp 11002 89
all 11003
imp 11004 89
* 260 17
+ 11006 1
= 11007 148
imp 11008 89
all 11009
imp 11010 89
imp 108 11011
imp 11005 11012
all 11013
all 11014
spec 157 5 1248
spec 11015 5 11016
spec 11001 51 11017
spec 10994 1 11018
mp 5208 11019 5210
mp 602 11020 1248
mp 10961 10988 11021
intro 11022
gen 11023
gen 11024
mp 701 10956 11025
intro 11026
+ 3128 1
= 11028 9172
imp 11029 89
all 11030
imp 11031 89
= 3183 18
imp 11033 89
all 11034
imp 11035 89
imp 11036 6065
all 11037
spec 166 5 1248
spec 11038 1 11039
spec 164 51 11040
= 169 9172
imp 11042 89
all 11043
imp 11044 89
= 11028 168
imp 11046 89
all 11047
imp 11048 89
+ 3133 1
= 11050 281
imp 11051 89
all 11052
imp 11053 89
= 11050 5
imp 11055 89
all 11056
imp 11057 89
imp 3838 11058
imp 11054 11059
+ 3170 1
= 11061 17
imp 11062 89
all 11063
imp 11064 89
= 11061 5
imp 11066 89
all 11067
imp 11068 89
imp 108 11069
imp 11065 11070
all 11071
spec 125 9172 1248
spec 11072 6 11073
spec 11060 9201 11074
= 9172 6
imp 9175 11058
spec 110 9172 1248
spec 11077 6 11078
refl 6
law 11080
subst 10850 6 6777 9190 11081
subst 9175 6777 6 11082 9173
mp 11076 11079 11083
mp 11049 11075 11084
= 7 9172
imp 11086 89
all 11087
imp 11088 89
= 421 168
imp 11090 89
all 11091
imp 11092 89
imp 186 3838
imp 11093 11094
spec 5271 193 5272
spec 11095 9201 11096
mp 173 11097 1248
= 193 9201
imp 9200 186
spec 110 193 1248
spec 11100 9201 11101
subst 9204 9201 450 9203 9218
subst 9200 450 9201 11103 9220
mp 11099 11102 11104
mp 11089 11098 11105
mp 11045 11085 11106
mp 11032 11041 11107
intro 11108
gen 11109
gen 11110
mp 694 11027 11111
intro 11112
= 1960 735
imp 11114 89
all 11115
imp 11116 89
* 112 64
= 11118 69
spec 11115 64 1248
* 127 7256
= 11121 1
* 679 5
* 3015 17
= 11124 2080
refl 11123
law 11126
subst 11125 679 17 1248 11127
= 1 11124
spec 3047 5 3048
subst 11129 11123 11118 11130 11127
subst 11122 11123 69 11128 11131
mp 11119 11120 11132
intro 11133
mp 11117 1248 11134
intro 11135
gen 11136
mp 682 1248 11137
intro 11138
dne 11139
intro 11140
gen 11141
gen 11142
gen 11143
mp 691 11113 11144
intro 11145
= 259 2798
imp 11147 89
all 11148
imp 11149 89
+ 2803 127
= 17 11151
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 11150 11156
imp 11157 89
imp 11158 89
imp 3447 11159
imp 11160 89
imp 11161 89
imp 392 11162
imp 11163 89
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
all 11168
imp 11169 89
imp 3447 2812
imp 11171 89
imp 11172 89
imp 392 11173
imp 11174 89
imp 11175 89
all 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 104
imp 11170 11182
all 11183
all 11184
imp 676 11185
all 11186
imp 396 500
all 11188
all 11189
= 259 379
imp 11191 89
all 11192
imp 11193 89
+ 384 127
= 17 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 89
imp 11190 11203
imp 11204 89
imp 11205 89
imp 392 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 11211 89
all 11212
imp 11213 89
imp 11190 434
imp 11215 89
imp 11216 89
imp 392 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
imp 11224 89
imp 11225 104
imp 11214 11226
all 11227
all 11228
ind 676
imp 2597 446
spec 448 17 1248
spec 11231 1 11232
mp 11225 11233 1248
subst 2680 1 51 11234 2700
spec 11231 5 11232
mp 11214 11236 1248
subst 4081 51 1 11235 11237
intro 11238
intro 11239
gen 11240
gen 11241
mp 11229 11230 11242
imp 2827 1071
all 11244
all 11245
imp 11246 2862
imp 11247 89
imp 11248 89
imp 392 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
= 17 1874
imp 11258 89
imp 11257 11259
imp 11260 89
imp 11261 89
all 11262
= 421 3487
imp 11264 89
all 11265
imp 11266 89
+ 3492 112
= 17 11268
imp 11269 89
all 11270
imp 11271 89
imp 11272 89
imp 11267 11273
imp 11274 89
imp 11275 89
imp 3481 11276
imp 11277 89
imp 11278 89
imp 392 11279
imp 11280 89
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
all 11285
imp 11286 89
imp 5025 2766
all 11288
all 11289
= 421 5008
imp 11291 89
all 11292
imp 11293 89
+ 5013 112
= 17 11295
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 11294 11300
imp 11301 89
imp 11302 89
imp 11290 11303
imp 11304 89
imp 11305 89
imp 392 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 2783
imp 11315 89
imp 11316 89
all 11317
imp 11318 89
imp 11287 11319
imp 483 2766
all 11321
all 11322
imp 11323 520
imp 11324 89
imp 11325 89
imp 392 11326
imp 11327 89
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 535 2843
all 11335
all 11336
imp 11337 571
imp 11338 89
imp 11339 89
imp 392 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 2876
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
imp 11334 11353
all 11354
spec 593 112 1248
spec 11355 17 11356
spec 11320 5 11357
mp 11170 11358 1248
= 17 2781
imp 11360 89
imp 11314 11361
imp 11362 89
imp 11363 89
all 11364
= 259 3487
imp 11366 89
all 11367
imp 11368 89
+ 3492 127
= 17 11370
imp 11371 89
all 11372
imp 11373 89
imp 11374 89
imp 11369 11375
imp 11376 89
imp 11377 89
imp 3481 11378
imp 11379 89
imp 11380 89
imp 392 11381
imp 11382 89
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
all 11387
imp 11388 89
imp 3553 89
imp 3599 11390
imp 11391 89
imp 11392 89
imp 392 11393
imp 11394 89
imp 11395 89
all 11396
imp 11397 89
imp 11398 89
all 11399
imp 11400 89
imp 3884 2843
all 11402
all 11403
* 1340 5
s 11405
= 421 11406
imp 11407 89
all 11408
imp 11409 89
* 1 11406
+ 11411 112
= 17 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
imp 11410 11417
imp 11418 89
imp 11419 89
imp 11404 11420
imp 11421 89
imp 11422 89
imp 392 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 2876
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11401 11436
spec 2936 112 2937
spec 11437 5 11438
mp 11389 11439 1248
= 112 17
= 6462 1
mp 11360 1248 1248
intro 11443
intro 11444
mp 11362 1248 11445
intro 11446
dne 11447
subst 6430 17 2781 11448 6437
= 6462 2874
= 259 5008
imp 11451 89
all 11452
imp 11453 89
+ 5013 127
= 17 11455
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
imp 11290 11463
imp 11464 89
imp 11465 89
imp 392 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
= 2710 11406
imp 11475 89
all 11476
imp 11477 89
+ 11411 260
= 17 11479
imp 11480 89
all 11481
imp 11482 89
imp 11483 89
imp 11478 11484
imp 11485 89
imp 11486 89
imp 11404 11487
imp 11488 89
imp 11489 89
imp 392 11490
imp 11491 89
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
all 11496
imp 11497 89
imp 11431 4081
imp 11498 11499
imp 1534 2912
all 11501
all 11502
imp 11503 1553
imp 11504 89
imp 11505 89
imp 392 11506
imp 11507 89
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
= 421 1539
imp 11515 89
all 11516
imp 11517 89
+ 1544 112
= 17 11519
imp 11520 89
all 11521
imp 11522 89
imp 11523 89
imp 11518 11524
imp 11525 89
imp 11526 89
imp 11503 11527
imp 11528 89
imp 11529 89
imp 392 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
all 11536
imp 11537 89
imp 11538 104
imp 11514 11539
all 11540
spec 11541 5 1248
spec 11500 1 11542
= 112 6444
imp 11544 89
imp 11474 11545
mp 11474 1248 1248
intro 11547
intro 11548
mp 11546 1248 11549
intro 11550
dne 11551
mp 11474 11543 11552
mp 11314 1248 1248
intro 11554
intro 11555
mp 11362 1248 11556
intro 11557
dne 11558
mp 11314 11553 11559
refl 6444
law 11561
subst 11450 5 1 11560 11562
subst 11442 2781 17 11449 11563
mp 11544 1248 1248
intro 11565
intro 11566
mp 11546 1248 11567
intro 11568
dne 11569
subst 5720 6444 17 11564 11570
mp 11441 1248 11571
intro 11572
gen 11573
mp 11365 11440 11574
intro 11575
dne 11576
mp 37 1248 11577
intro 11578
gen 11579
mp 11263 11359 11580
intro 11581
dne 11582
intro 11583
intro 11584
gen 11585
gen 11586
intro 11587
gen 11588
mp 11187 11243 11589
gen 11590
mp 678 11146 11591
intro 11592
imp 531 602
all 11594
imp 645 11595
all 11596
imp 445 602
all 11598
ind 645
imp 11225 446
spec 448 5 1248
spec 11601 1 11602
mp 445 11603 1248
subst 2680 1 51 11604 2700
spec 92 51 1248
subst 602 51 1 11605 11606
intro 11607
gen 11608
mp 11599 11600 11609
= 5 1874
imp 11611 89
imp 11257 11612
imp 11613 89
imp 11614 89
all 11615
imp 11616 89
imp 11181 11617
imp 2787 89
imp 2542 11619
all 11620
spec 593 17 1248
spec 11621 5 11622
spec 11618 1 11623
mp 531 11624 1248
mp 584 1248 1248
intro 11626
intro 11627
mp 586 1248 11628
intro 11629
dne 11630
subst 3021 5 583 11631 3023
spec 608 112 10844
imp 11257 602
spec 11634 1 1248
mp 582 1248 1248
intro 11636
intro 11637
mp 586 1248 11638
intro 11639
dne 11640
mp 582 11635 11641
mp 602 11633 11642
mp 746 11643 1248
subst 602 583 5 11632 11644
mp 598 1248 11645
intro 11646
gen 11647
mp 589 11625 11648
intro 11649
dne 11650
intro 11651
gen 11652
intro 11653
gen 11654
mp 11597 11610 11655
intro 11656
gen 11657
mp 648 11593 11658
intro 11659
+ 8737 1
= 11661 69
imp 11662 89
all 11663
imp 11664 89
= 450 8737
imp 11666 89
all 11667
imp 11668 89
= 11661 5
imp 11670 89
all 11671
imp 11672 89
imp 11673 602
imp 11669 11674
spec 10780 8737 10781
spec 11675 59 11676
= 51 8737
= 51 1
imp 11679 602
spec 110 51 1248
spec 11680 8737 11681
= 1 8737
refl 8737
law 11684
subst 11683 8737 51 8752 11685
mp 11678 11682 11686
mp 11669 11677 11687
= 11661 148
imp 11689 89
all 11690
imp 11691 89
imp 602 11692
imp 856 11693
= 6137 3015
imp 11695 89
all 11696
imp 11697 89
imp 108 11698
imp 746 11699
all 11700
spec 6152 5 6153
spec 11701 51 11702
spec 11694 1 11703
mp 598 11704 1248
mp 602 11705 1248
mp 11665 11688 11706
intro 11707
intro 11708
gen 11709
gen 11710
mp 610 11660 11711
intro 11712
imp 11263 89
= 112 2781
imp 11715 89
imp 11314 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
s 9800
= 7 11722
imp 11723 89
all 11724
imp 11725 89
* 1 11722
+ 11727 5
= 112 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 11726 11733
imp 11734 89
imp 11735 89
all 11736
imp 3678 89
all 11738
imp 11739 89
all 11740
spec 477 5 1248
spec 11741 1 11742
spec 475 112 11743
= 127 2874
imp 11745 89
imp 11431 11746
imp 11747 89
imp 11748 89
all 11749
imp 11750 89
spec 11749 1 1248
= 127 385
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 383 11757
imp 11758 89
= 397 320
imp 11760 89
all 11761
imp 11762 89
imp 11763 89
imp 318 11764
imp 11765 89
= 397 1063
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 1062 11771
imp 11772 89
imp 11766 11773
imp 2827 11774
all 11775
all 11776
= 169 2848
imp 11778 89
all 11779
imp 11780 89
+ 2853 17
= 127 11782
imp 11783 89
all 11784
imp 11785 89
imp 11786 89
imp 11781 11787
imp 11788 89
imp 11789 89
imp 11777 11790
imp 11791 89
imp 11792 89
imp 11759 11793
imp 11794 89
imp 11795 89
all 11796
imp 11797 89
spec 11312 17 1248
= 377 3747
imp 11800 89
all 11801
imp 11802 89
+ 3752 51
= 112 11804
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 11803 11809
imp 11810 89
* 401 127
s 11812
= 539 11813
imp 11814 89
all 11815
imp 11816 89
* 1 11813
+ 11818 537
= 260 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11817 11824
imp 11825 89
imp 1014 11826
imp 535 11827
all 11828
all 11829
imp 11830 11736
imp 11831 89
imp 11832 89
imp 11811 11833
imp 11834 89
spec 11796 5 1248
mp 11811 1248 1248
= 421 1340
imp 11838 89
all 11839
imp 11840 89
* 3791 260
s 11842
= 1058 11843
imp 11844 89
all 11845
imp 11846 89
* 1 11843
+ 11848 1056
= 397 11849
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
imp 11847 11854
imp 11855 89
imp 4511 11856
imp 11841 11857
* 401 397
s 11859
= 2753 11860
imp 11861 89
all 11862
imp 11863 89
* 1 11860
+ 11865 2751
= 484 11866
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
imp 11864 11871
imp 11872 89
imp 889 11873
imp 3557 11874
all 11875
spec 11876 5 1248
spec 11858 1 11877
= 4741 2788
imp 11879 89
all 11880
imp 11881 89
imp 4761 3838
imp 5052 11883
spec 5271 397 5272
spec 11884 479 11885
mp 535 11886 1248
spec 102 397 1248
mp 11882 11887 11888
mp 2792 11878 11889
mp 1014 11890 1248
intro 11891
intro 11892
gen 11893
gen 11894
mp 11830 1248 11895
mp 11735 11896 1248
intro 11897
mp 11832 11837 11898
intro 11899
mp 11835 11836 11900
intro 11901
mp 11798 11799 11902
intro 11903
mp 11314 1248 11904
* 2796 17
s 11906
= 400 11907
imp 11908 89
all 11909
imp 11910 89
* 1 11907
+ 11912 398
= 112 11913
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 11911 11918
imp 11919 89
= 259 11907
imp 11921 89
all 11922
imp 11923 89
+ 11912 127
= 112 11925
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
imp 11924 11930
imp 11931 89
* 3485 112
s 11933
= 2710 11934
imp 11935 89
all 11936
imp 11937 89
* 1 11934
+ 11939 260
= 127 11940
imp 11941 89
all 11942
imp 11943 89
imp 11944 89
imp 11938 11945
imp 11946 89
= 7 11934
imp 11948 89
all 11949
imp 11950 89
+ 11939 5
= 127 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11951 11957
imp 11958 89
imp 11959 5720
imp 11947 11960
* 3538 127
s 11962
= 169 11963
imp 11964 89
all 11965
imp 11966 89
* 1 11963
+ 11968 17
= 260 11969
imp 11970 89
all 11971
imp 11972 89
imp 11973 89
imp 11967 11974
imp 11975 89
= 7 11963
imp 11977 89
all 11978
imp 11979 89
+ 11968 5
= 260 11981
imp 11982 89
all 11983
imp 11984 89
imp 11985 89
imp 11980 11986
imp 11987 89
imp 11988 104
imp 11976 11989
all 11990
imp 4511 104
imp 4499 11992
all 11993
all 11994
= 484 349
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
imp 347 12000
imp 12001 89
= 484 361
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 360 12007
imp 12008 89
imp 12009 104
imp 12002 12010
all 12011
all 12012
all 12013
spec 374 17 1248
spec 12014 5 12015
spec 11995 258 12016
spec 11991 112 12017
spec 11961 2781 12018
mp 11932 12019 1248
= 2710 261
imp 12021 89
all 12022
imp 12023 89
= 1684 479
imp 12025 89
all 12026
imp 12027 89
* 479 112
s 12029
= 7 12030
imp 12031 89
all 12032
imp 12033 89
* 1 12030
+ 12035 5
= 127 12036
imp 12037 89
all 12038
imp 12039 89
imp 12040 89
imp 12034 12041
imp 12042 89
= 487 11934
imp 12044 89
all 12045
imp 12046 89
+ 11939 485
= 127 12048
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 12047 12053
imp 12054 89
imp 12043 12055
imp 12028 12056
imp 2792 11827
all 12058
spec 12059 127 1248
spec 12057 1 12060
spec 92 258 1248
mp 12024 12061 12062
mp 11735 12063 1248
mp 11920 12020 12064
mp 11715 11905 12065
intro 12066
mp 11718 11752 12067
intro 12068
mp 11751 1248 12069
intro 12070
gen 12071
mp 11737 11744 12072
intro 12073
dne 12074
intro 12075
mp 519 1248 1248
intro 12077
intro 12078
mp 521 1248 12079
intro 12080
dne 12081
mp 519 12076 12082
intro 12083
mp 503 1248 1248
intro 12085
intro 12086
mp 521 1248 12087
intro 12088
dne 12089
mp 503 12084 12090
intro 12091
mp 522 1248 1248
intro 12093
intro 12094
mp 524 1248 12095
intro 12096
dne 12097
mp 522 12092 12098
intro 12099
mp 524 1248 4401
intro 12101
dne 12102
mp 392 12100 12103
intro 12104
mp 525 12105 1248
mp 11721 1248 12106
intro 12107
gen 12108
mp 527 1248 12109
intro 12110
dne 12111
mp 11714 1248 12112
intro 12113
gen 12114
mp 530 1248 12115
intro 12116
dne 12117
intro 12118
gen 12119
gen 12120
gen 12121
mp 594 11713 12122
intro 12123
imp 336 89
all 12125
+ 833 5
= 12127 17
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 360 12132
imp 12133 89
imp 12134 89
all 12135
imp 12136 89
* 193 5
spec 466 12138 1248
spec 12137 17 12139
imp 368 89
all 12141
imp 12142 89
spec 12141 1 1248
= 12127 260
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 360 12149
imp 12150 89
imp 12151 368
* 759 1
+ 12153 5
= 12154 397
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 3516 12159
imp 12160 89
imp 12161 3525
all 12162
= 329 484
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 318 12168
imp 12169 89
= 484 320
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 318 12175
imp 12176 89
imp 12170 12177
all 12178
all 12179
spec 471 112 1248
spec 12180 17 12181
spec 12163 5 12182
spec 12152 1 12183
mp 336 12184 1248
mp 327 12144 12185
intro 12186
mp 12143 1248 12187
intro 12188
gen 12189
mp 12126 12140 12190
intro 12191
dne 12192
gen 12193
gen 12194
gen 12195
mp 478 12124 12196
intro 12197
mp 318 1248 1248
intro 12199
intro 12200
mp 335 1248 12201
intro 12202
dne 12203
mp 318 1248 12204
mp 333 1248 1248
intro 12206
intro 12207
mp 335 1248 12208
intro 12209
dne 12210
spec 351 1 1248
+ 6002 17
= 12213 42
= 833 348
spec 66 314 1248
spec 12215 1 12216
refl 329
law 12218
subst 12214 328 319 12217 12219
= 1 12213
subst 12221 329 127 1248 12219
subst 1189 329 320 12220 12222
mp 321 12212 12223
intro 12224
mp 353 1248 12225
intro 12226
gen 12227
mp 332 12211 12228
intro 12229
dne 12230
mp 324 12205 12231
intro 12232
intro 12233
gen 12234
gen 12235
gen 12236
gen 12237
mp 472 12198 12238
intro 12239
= 299 168
imp 12241 89
all 12242
imp 12243 89
imp 12244 89
imp 298 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 465 12250
all 12251
= 7 168
imp 12253 89
all 12254
imp 12255 89
+ 9932 5
= 12257 0
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 12256 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
ind 465
+ 58 0
= 12269 0
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 454 12274
imp 12275 89
spec 12265 0 1248
* 193 0
+ 12278 0
= 12279 0
spec 12271 0 1248
* 6 0
+ 12282 0
= 12283 1
mul0 193
law 12285
add0 12278
law 12287
subst 12284 12278 0 12286 12288
mp 12280 12281 12289
intro 12290
mp 12273 10772 12291
intro 12292
mp 12276 12277 12293
intro 12294
mp 12267 12268 12295
+ 269 5
= 12297 281
imp 12298 89
all 12299
imp 12300 89
imp 12301 89
imp 8235 12302
imp 12303 89
imp 12304 89
all 12305
imp 12306 89
mp 459 1248 1248
intro 12308
intro 12309
mp 461 1248 12310
intro 12311
dne 12312
+ 9348 5
= 12314 258
imp 12315 89
all 12316
imp 12317 89
imp 12318 89
imp 8326 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
= 6 281
imp 12325 89
= 3786 258
imp 12327 89
all 12328
imp 12329 89
+ 269 168
= 12331 281
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
imp 12330 12336
imp 12337 89
spec 12322 6 1248
imp 9171 89
= 3792 5
imp 12341 89
all 12342
imp 12343 89
imp 12340 12344
imp 3838 12345
spec 210 6 1248
spec 12346 281 12347
mp 5216 12348 1248
mp 12326 12349 1248
mp 12330 1248 12350
+ 286 6
= 12352 168
spec 12333 1 1248
+ 266 168
= 12355 1
s 299
+ 266 17
s 12358
= 12359 193
refl 12357
law 12361
subst 12360 299 17 1248 12362
addS 286 5
law 12364
subst 12356 12357 168 12363 12365
mp 12353 12354 12366
intro 12367
mp 12335 12351 12368
intro 12369
mp 12338 12339 12370
intro 12371
mp 12324 1248 12372
intro 12373
+ 269 0
= 12375 281
imp 12376 89
all 12377
imp 12378 89
imp 12379 89
imp 6126 12380
imp 12381 89
spec 12322 0 1248
spec 454 112 1248
mp 6126 1248 12384
* 281 193
+ 12386 0
= 12387 168
spec 12377 193 1248
* 258 6
+ 12390 0
= 12391 1
+ 286 281
+ 266 258
= 12394 1
+ 64 1
+ 64 168
= 12396 12397
= 1 258
subst 10850 6 281 1248 11081
refl 281
law 12401
subst 12399 281 6 12400 12402
+ 58 6
refl 12404
law 12405
subst 12398 6 281 12403 12406
subst 12395 12352 168 12366 12407
mulS 281 1
law 12409
add0 12386
law 12411
subst 12392 12386 12393 12410 12412
subst 12392 12393 168 12408 12413
mp 12388 12389 12414
intro 12415
mp 12379 12385 12416
intro 12417
mp 12382 12383 12418
intro 12419
mp 12324 1248 12420
intro 12421
mp 12326 12374 12422
intro 12423
dne 12424
mp 12324 1248 12425
intro 12426
gen 12427
mp 458 12313 12428
intro 12429
dne 12430
intro 12431
mp 298 1248 1248
intro 12433
intro 12434
mp 461 1248 12435
intro 12436
dne 12437
mp 298 12432 12438
mp 12307 1248 12439
intro 12440
gen 12441
mp 464 1248 12442
intro 12443
dne 12444
intro 12445
gen 12446
mp 12252 12296 12447
gen 12448
mp 467 12240 12449
intro 12450
imp 97 454
spec 175 0 1248
spec 12452 1 12453
mp 97 12454 8217
gen 12455
mp 455 12451 12456
intro 12457
= 5 51
= 17 51
= 259 3747
imp 12461 89
all 12462
imp 12463 89
+ 3752 127
= 112 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12464 12470
imp 12471 89
= 112 1
imp 3760 12473
imp 12472 12474
= 169 3709
imp 12476 89
all 12477
imp 12478 89
+ 3714 17
= 127 12480
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 12479 12485
imp 12486 89
= 7 3709
imp 12488 89
all 12489
imp 12490 89
+ 3714 5
= 127 12492
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
imp 12491 12497
imp 12498 89
imp 12499 104
imp 12487 12500
all 12501
= 397 349
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 347 12507
imp 12508 89
= 397 361
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 360 12514
imp 12515 89
imp 12516 104
imp 12509 12517
all 12518
all 12519
all 12520
spec 374 5 1248
spec 12521 1 12522
spec 372 0 12523
spec 12502 17 12524
spec 12475 51 12525
mp 433 12526 1248
mp 392 12527 1248
intro 12528
mp 433 1248 1248
intro 12530
intro 12531
mp 435 1248 12532
intro 12533
dne 12534
mp 433 12529 12535
intro 12536
mp 420 1248 1248
intro 12538
intro 12539
mp 435 1248 12540
intro 12541
dne 12542
mp 420 12537 12543
intro 12544
mp 436 1248 1248
intro 12546
intro 12547
mp 438 1248 12548
intro 12549
dne 12550
mp 436 12545 12551
intro 12552
mp 438 1248 4401
intro 12554
dne 12555
mp 392 12553 12556
intro 12557
mp 439 12558 1248
mp 12460 1248 12559
intro 12560
gen 12561
mp 441 1248 12562
intro 12563
dne 12564
mp 12459 1248 12565
intro 12566
gen 12567
mp 444 1248 12568
intro 12569
dne 12570
intro 12571
gen 12572
gen 12573
mp 449 12458 12574
intro 12575
+ 833 17
= 12577 260
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
imp 347 12582
imp 12583 89
+ 6179 112
= 12585 397
imp 12586 89
all 12587
imp 12588 89
imp 12589 89
imp 5983 12590
imp 12591 89
= 7 5328
imp 12593 89
all 12594
imp 12595 89
+ 6179 5
= 12597 397
imp 12598 89
all 12599
imp 12600 89
imp 12601 89
imp 12596 12602
imp 12603 89
imp 12604 4081
imp 12592 12605
+ 6191 17
= 12607 484
imp 12608 89
all 12609
imp 12610 89
imp 12611 89
imp 5367 12612
imp 12613 89
= 7 5363
imp 12615 89
all 12616
imp 12617 89
+ 6191 5
= 12619 484
imp 12620 89
all 12621
imp 12622 89
imp 12623 89
imp 12618 12624
imp 12625 89
imp 12626 104
imp 12614 12627
all 12628
= 287 536
imp 12630 89
all 12631
imp 12632 89
imp 12633 89
imp 285 12634
imp 12635 89
= 299 536
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
imp 298 12641
imp 12642 89
imp 12643 104
imp 12636 12644
all 12645
all 12646
spec 311 127 1248
spec 12647 313 12648
spec 12629 5 12649
spec 12606 1 12650
+ 5333 5
= 397 12652
imp 12653 89
all 12654
imp 12655 89
imp 12656 89
imp 12596 12657
imp 12658 89
imp 12659 12604
+ 6213 5
= 12661 484
imp 12662 89
all 12663
imp 12664 89
imp 12665 89
imp 880 12666
imp 12667 89
imp 889 12668
all 12669
= 536 320
imp 12671 89
all 12672
imp 12673 89
imp 12674 89
imp 318 12675
imp 12676 89
= 329 536
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 318 12682
imp 12683 89
imp 12677 12684
all 12685
all 12686
spec 340 127 1248
spec 12687 112 12688
spec 12670 17 12689
spec 12660 5 12690
mp 356 12691 1248
mp 12584 12651 12692
spec 12660 1 12690
mp 368 12694 1248
mp 12151 12693 12695
intro 12696
intro 12697
gen 12698
gen 12699
gen 12700
gen 12701
gen 12702
mp 375 12576 12703
intro 12704
mp 326 1248 12201
intro 12706
dne 12707
mp 318 1248 12708
spec 12579 1 1248
= 12213 1
subst 12711 320 127 5920 12220
mp 330 12710 12712
intro 12713
mp 12581 1248 12714
intro 12715
gen 12716
mp 323 5910 12717
intro 12718
dne 12719
mp 333 12709 12720
intro 12721
intro 12722
gen 12723
gen 12724
gen 12725
gen 12726
mp 341 12705 12727
intro 12728
imp 271 89
all 12730
= 267 12358
= 6564 3129
= 127 112
imp 12733 12734
= 3107 13
= 260 5
imp 12736 12737
all 12738
spec 46 112 1248
spec 12739 17 12740
spec 12735 266 12741
+ 9800 127
= 12743 1
+ 9348 112
+ 9800 112
= 12745 12746
imp 705 4081
imp 121 12748
spec 214 5 1248
spec 12749 1 12750
= 421 261
imp 12752 89
all 12753
imp 12754 89
= 259 479
imp 12756 89
all 12757
imp 12758 89
+ 556 112
= 12760 397
+ 9348 127
= 12762 397
imp 12763 204
imp 12761 12764
imp 12759 12765
= 2710 2788
imp 12767 89
all 12768
imp 12769 89
+ 2847 127
= 12771 484
* 479 1
+ 12773 260
= 12774 484
imp 12775 204
imp 12772 12776
imp 12770 12777
all 12778
= 1684 1340
imp 12780 89
all 12781
imp 12782 89
+ 5007 260
= 12784 536
* 2788 1
+ 12786 17
= 12787 536
imp 12788 204
imp 12785 12789
imp 12783 12790
all 12791
all 12792
= 259 1374
imp 12794 89
all 12795
imp 12796 89
+ 11405 112
= 12798 990
* 1340 1
+ 12800 17
= 12801 990
imp 12802 204
imp 12799 12803
imp 12797 12804
all 12805
all 12806
all 12807
= 267 1133
= 270 1133
imp 12810 204
imp 12809 12811
imp 265 12812
all 12813
all 12814
all 12815
all 12816
spec 279 260 1248
spec 12817 127 12818
spec 12808 17 12819
spec 12793 112 12820
spec 12779 1 12821
spec 12766 5 12822
mp 12755 12823 1248
mp 271 12824 1248
mp 268 12825 1248
mp 108 12751 12826
= 2710 479
imp 12828 89
all 12829
imp 12830 89
= 12743 397
= 12745 397
imp 12833 705
imp 12832 12834
imp 12831 12835
= 1684 2788
imp 12837 89
all 12838
imp 12839 89
+ 2847 260
= 12841 484
+ 12773 127
= 12843 484
imp 12844 204
imp 12842 12845
imp 12840 12846
all 12847
= 4150 1340
imp 12849 89
all 12850
imp 12851 89
+ 5007 397
= 12853 536
imp 12854 12789
imp 12852 12855
all 12856
all 12857
spec 12808 112 12819
spec 12858 17 12859
spec 12848 5 12860
spec 12836 1 12861
mp 265 12862 1248
mp 268 12863 1248
mp 271 12864 1248
mp 204 12827 12865
subst 3021 5 1 12866 3023
subst 2680 1 5 12867 2700
refl 12358
law 12869
subst 12747 5 1 12868 12870
= 1 12760
refl 270
law 12873
subst 12872 270 260 1248 12874
subst 1429 270 12358 12871 12875
subst 12744 260 12358 12876 1248
mp 12732 12742 12877
mp 11441 1248 12878
intro 12879
gen 12880
mp 12731 1248 12881
intro 12882
dne 12883
mp 37 1248 12884
intro 12885
gen 12886
mp 290 1248 12887
intro 12888
dne 12889
intro 12890
mp 303 1248 1248
intro 12892
intro 12893
mp 305 1248 12894
intro 12895
dne 12896
mp 303 12891 12897
intro 12898
mp 305 1248 12435
intro 12900
dne 12901
mp 298 12899 12902
intro 12903
mp 306 12904 1248
intro 12905
mp 291 1248 1248
intro 12907
intro 12908
mp 293 1248 12909
intro 12910
dne 12911
mp 291 12906 12912
intro 12913
mp 285 1248 1248
intro 12915
intro 12916
mp 293 1248 12917
intro 12918
dne 12919
mp 285 12914 12920
intro 12921
mp 294 12922 1248
intro 12923
intro 12924
gen 12925
gen 12926
gen 12927
gen 12928
mp 312 12729 12929
intro 12930
s 12743
+ 12932 1
= 12933 12743
imp 12934 89
all 12935
imp 12936 89
spec 181 267 1248
+ 12760 1
= 12939 12743
imp 12940 89
all 12941
imp 12942 89
= 12933 12760
imp 12944 89
all 12945
imp 12946 89
+ 12029 260
s 12948
+ 12949 1
* 479 17
+ 12951 127
= 12950 12952
imp 12953 89
all 12954
imp 12955 89
+ 12952 1
= 12957 5
imp 12958 89
all 12959
imp 12960 89
= 12950 5
imp 12962 89
all 12963
imp 12964 89
imp 12961 12965
imp 12956 12966
* 2788 127
+ 12968 397
s 12969
+ 12970 1
= 12971 17
imp 12972 89
all 12973
imp 12974 89
= 12971 5
imp 12976 89
all 12977
imp 12978 89
imp 108 12979
imp 12975 12980
all 12981
s 267
spec 125 12983 1248
spec 12982 270 12984
spec 12967 267 12985
+ 9800 261
+ 12987 1
= 12988 12760
imp 12989 89
all 12990
imp 12991 89
= 12933 12987
imp 12993 89
all 12994
imp 12995 89
+ 12029 479
= 12950 12997
imp 12998 89
all 12999
imp 13000 89
+ 12997 1
= 13002 5
imp 13003 89
all 13004
imp 13005 89
imp 13006 12965
imp 13001 13007
spec 12982 12394 12984
spec 13008 270 13009
+ 9800 258
+ 13011 1
= 13012 12987
imp 13013 89
all 13014
imp 13015 89
= 12933 13011
imp 13017 89
all 13018
imp 13019 89
+ 12029 261
= 12950 13021
imp 13022 89
all 13023
imp 13024 89
+ 13021 1
= 13026 5
imp 13027 89
all 13028
imp 13029 89
imp 13030 12965
imp 13025 13031
+ 266 281
spec 12982 13033 12984
spec 13032 12394 13034
= 12983 13033
= 12932 1
imp 13037 12965
spec 110 12983 1248
spec 13038 13033 13039
= 1 13011
addS 266 112
law 13042
refl 13033
law 13044
subst 13041 13033 12983 13043 13045
mp 13036 13040 13046
mp 13020 13035 13047
+ 9800 1
= 13049 9800
imp 13050 89
all 13051
imp 13052 89
+ 12029 1
= 13054 12029
imp 13055 89
all 13056
imp 13057 89
= 2710 5
imp 13059 89
all 13060
imp 13061 89
+ 12029 5
= 13026 13063
imp 13064 89
all 13065
imp 13066 89
imp 13062 13067
imp 13058 13068
+ 12968 1
= 13070 12968
imp 13071 89
all 13072
imp 13073 89
+ 12968 17
+ 13075 1
+ 12968 5
= 13076 13077
imp 13078 89
all 13079
imp 13080 89
imp 108 13081
imp 13074 13082
all 13083
+ 4263 1
= 13085 112
imp 13086 89
all 13087
imp 13088 89
+ 4263 17
+ 13090 1
= 13091 135
imp 13092 89
all 13093
imp 13094 89
imp 108 13095
imp 13089 13096
all 13097
all 13098
spec 144 266 1248
spec 13099 266 13100
spec 13084 281 13101
spec 13069 258 13102
spec 92 266 1248
mp 13053 13103 13104
mp 265 13105 1248
mp 13016 13048 13106
mp 12996 13010 13107
+ 556 1
= 13109 12760
imp 13110 89
all 13111
imp 13112 89
= 12988 556
imp 13114 89
all 13115
imp 13116 89
= 13002 12951
imp 13118 89
all 13119
imp 13120 89
+ 12951 1
= 13122 5
imp 13123 89
all 13124
imp 13125 89
imp 13126 13006
imp 13121 13127
+ 12968 2788
+ 13129 1
= 13130 17
imp 13131 89
all 13132
imp 13133 89
= 13130 5
imp 13135 89
all 13136
imp 13137 89
imp 108 13138
imp 13134 13139
all 13140
spec 125 12394 1248
spec 13141 269 13142
spec 13128 270 13143
* 261 168
+ 13145 1
= 13146 556
imp 13147 89
all 13148
imp 13149 89
= 12988 13145
imp 13151 89
all 13152
imp 13153 89
* 479 281
= 13002 13155
imp 13156 89
all 13157
imp 13158 89
+ 13155 1
= 13160 5
imp 13161 89
all 13162
imp 13163 89
imp 13164 13006
imp 13159 13165
spec 13141 12390 13142
spec 13166 269 13167
= 12394 12390
= 12987 1
imp 13170 13006
spec 110 12394 1248
spec 13171 12390 13172
= 1 13145
mulS 258 5
law 13175
refl 12390
law 13177
subst 13174 12390 12394 13176 13178
mp 13169 13173 13179
mp 13154 13168 13180
= 13160 2847
imp 13182 89
all 13183
imp 13184 89
imp 3838 13185
imp 12028 13186
= 4150 2788
imp 13188 89
all 13189
imp 13190 89
* 2788 17
+ 13192 1
= 13193 5007
imp 13194 89
all 13195
imp 13196 89
imp 108 13197
imp 13191 13198
all 13199
= 1341 112
imp 13201 89
all 13202
imp 13203 89
* 1340 17
+ 13205 1
= 13206 148
imp 13207 89
all 13208
imp 13209 89
imp 108 13210
imp 13204 13211
all 13212
all 13213
spec 157 258 1248
spec 13214 258 13215
spec 13200 6 13216
spec 13187 1 13217
mp 12024 13218 12062
mp 186 13219 1248
mp 13150 13181 13220
mp 13117 13144 13221
= 270 270
spec 13111 17 1248
mp 13223 13224 12874
intro 13225
mp 13113 13222 13226
mp 12992 13108 13227
mp 12947 12986 13228
= 270 267
= 12760 1
imp 13231 12961
spec 110 270 1248
spec 13232 267 13233
= 1 12743
refl 267
law 13236
subst 13235 267 260 1248 13237
subst 13231 260 267 13238 1248
mp 13230 13234 13239
mp 12943 13229 13240
mp 12937 12938 13241
intro 13242
imp 204 89
spec 256 1 1248
spec 255 5 13245
mp 13244 13246 1248
mp 186 13243 13247
intro 13248
dne 13249
intro 13250
intro 13251
intro 13252
gen 13253
gen 13254
gen 13255
gen 13256
gen 13257
gen 13258
mp 280 12931 13259
intro 13260
imp 2680 89
spec 209 5 8448
imp 713 705
spec 206 5 1248
spec 13264 1 13265
mp 200 13266 1248
mp 204 13263 13267
spec 10980 1 10981
subst 2680 1 5 1248 2700
mp 104 13269 13270
mp 108 1248 13271
intro 13272
mp 13262 13268 13273
intro 13274
gen 13275
gen 13276
mp 257 13261 13277
intro 13278
mp 242 1248 1248
intro 13280
intro 13281
mp 245 1248 13282
intro 13283
dne 13284
mp 241 13285 1248
intro 13286
intro 13287
gen 13288
gen 13289
gen 13290
mp 250 13279 13291
intro 13292
imp 132 89
= 18 25
= 3129 13
= 112 5
imp 13296 13297
all 13298
spec 46 5 1248
spec 13299 1 13300
spec 44 17 13301
+ 112 17
= 13303 1
= 1 135
mp 228 1248 1248
intro 13306
intro 13307
mp 231 1248 13308
intro 13309
dne 13310
imp 4719 89
imp 13312 4723
spec 206 112 1248
spec 13313 17 13314
mp 13294 13315 1248
mp 219 13311 13316
refl 25
law 13318
subst 13305 25 112 13317 13319
mp 221 1248 1248
intro 13321
intro 13322
mp 225 1248 13323
intro 13324
dne 13325
mp 219 13326 13316
subst 13304 112 25 13320 13327
mp 13295 13302 13328
mp 104 1248 13329
intro 13330
mp 229 1248 1248
intro 13332
intro 13333
mp 231 1248 13334
intro 13335
dne 13336
mp 132 13337 1248
subst 2680 1 0 13338 2700
mp 223 1248 1248
intro 13340
intro 13341
mp 225 1248 13342
intro 13343
dne 13344
mp 132 13345 1248
subst 4081 0 1 13339 13346
mp 104 1248 13347
intro 13348
mp 13294 13331 13349
intro 13350
dne 13351
intro 13352
intro 13353
gen 13354
gen 13355
gen 13356
gen 13357
mp 238 13293 13358
intro 13359
spec 5271 1 5272
spec 8211 5 13361
spec 4084 1 4085
mp 108 13363 1248
mp 187 13364 1248
mp 186 13362 13365
mp 204 13366 1248
mp 5253 5254 13367
intro 13368
dne 13369
intro 13370
intro 13371
gen 13372
gen 13373
mp 215 13360 13374
intro 13375
mp 192 10710 1248
= 259 112
imp 13378 89
all 13379
imp 13380 89
spec 13379 1 1248
+ 258 5
= 13383 1
= 1 133
refl 135
law 13386
subst 13385 135 17 1248 13387
subst 6430 17 135 13388 6437
= 13383 128
+ 51 3129
+ 112 193
+ 127 6
= 1 13393
= 13393 1
+ 127 6777
= 13396 1
+ 51 3182
= 13398 450
spec 7008 1 7009
refl 3161
law 13401
subst 13399 113 3129 13400 13402
+ 127 450
+ 51 128
= 13404 13405
spec 7020 51 7021
spec 13406 1 13407
subst 13397 3161 13391 13403 13408
= 13393 128
refl 13392
law 13411
subst 13410 193 450 9220 13412
subst 13395 3160 13391 13409 13413
subst 13394 13392 13391 13414 13412
+ 3100 1
+ 3158 5
= 13417 1
+ 3158 1
= 13419 13405
spec 8617 112 8618
spec 13420 1 13421
subst 13418 3161 13391 13403 13422
= 13383 13
refl 421
law 13425
subst 13424 281 3100 7611 13426
subst 13384 13416 13391 13423 13427
subst 13384 13391 13392 13415 13428
subst 13390 193 5 9949 13429
subst 13384 135 17 13389 13430
mp 8206 13382 13431
intro 13432
mp 13381 1248 13433
intro 13434
gen 13435
mp 196 13377 13436
intro 13437
dne 13438
mp 8209 1248 13439
intro 13440
= 112 113
subst 13442 0 1 10717 2745
subst 12473 25 5 1248 13443
mp 37 1248 13444
intro 13445
dne 13446
mp 8209 1248 13447
intro 13448
mp 192 13441 13449
intro 13450
dne 13451
mp 8209 1248 13452
intro 13453
gen 13454
mp 107 1248 13455
intro 13456
dne 13457
intro 13458
intro 13459
gen 13460
gen 13461
mp 211 13376 13462
intro 13463
imp 186 89
= 8 168
imp 13466 89
all 13467
imp 13468 89
imp 13465 13469
all 13470
imp 206 13471
all 13472
imp 97 89
imp 13474 10745
all 13475
ind 206
mp 97 1248 8217
intro 13478
dne 13479
intro 13480
gen 13481
mp 13476 13477 13482
= 25 281
imp 13484 89
all 13485
imp 13486 89
spec 175 1 1248
spec 174 17 13488
imp 10807 750
spec 13490 1 1248
= 259 6
imp 13492 89
all 13493
imp 13494 89
imp 922 13495
spec 175 17 1248
spec 13496 1 13497
mp 121 13498 1248
subst 5268 193 5 9949 13499
mp 8209 1248 13500
intro 13501
mp 713 13491 13502
mp 705 13489 13503
subst 10803 193 5 9949 13504
mp 13487 1248 13505
intro 13506
gen 13507
mp 196 13377 13508
intro 13509
dne 13510
mp 13469 1248 13511
intro 13512
spec 97 6 1248
subst 10728 0 1 10717 13514
mp 13469 1248 13515
intro 13516
mp 192 13513 13517
intro 13518
dne 13519
intro 13520
gen 13521
intro 13522
gen 13523
mp 13473 13483 13524
mp 207 13464 13525
intro 13526
= 193 0
imp 13528 89
= 6 193
imp 13530 89
all 13531
imp 13532 89
imp 13529 13533
imp 198 13534
all 13535
= 0 0
imp 13537 89
= 0 193
imp 13539 89
all 13540
imp 13541 89
imp 13538 13542
ind 198
refl 0
law 13545
mp 13537 1248 13546
intro 13547
dne 13548
intro 13549
mp 13543 13544 13550
= 193 193
spec 13531 1 1248
refl 193
law 13554
mp 13552 13553 13555
intro 13556
intro 13557
intro 13558
gen 13559
mp 13536 13551 13560
mp 199 13527 13561
intro 13562
mp 186 13362 1248
spec 110 1 1248
spec 109 5 13565
subst 3021 5 1 1248 3023
mp 2680 13566 13567
mp 204 13564 13568
mp 5253 5254 13569
intro 13570
intro 13571
gen 13572
gen 13573
mp 190 13563 13574
intro 13575
nz 1
law 13577
+ 5 193
= 13579 9176
+ 1 6
= 13581 9206
= 6 0
imp 13582 13583
+ 1 168
= 13585 13
= 168 5
imp 13586 13587
all 13588
spec 46 193 1248
spec 13589 0 13590
spec 13584 5 13591
+ 17 6
= 13593 1
= 1 2738
refl 9176
law 13596
subst 13595 9176 5 9180 13597
subst 9156 5 9176 13598 1248
+ 17 6777
= 13600 1
+ 17 450
= 13602 9165
spec 6861 51 6862
spec 13603 1 13604
subst 13601 8066 9153 9163 13605
= 13593 25
refl 13579
law 13608
subst 13607 193 450 9220 13609
subst 13594 8065 9153 13606 13610
subst 13594 9153 7 9195 13611
subst 13594 7 9176 13599 13612
mp 13580 13592 13613
mp 13528 13578 13614
mp 89 1248 13615
intro 13616
gen 13617
mp 179 1248 13618
intro 13619
dne 13620
intro 13621
gen 13622
mp 182 13576 13623
intro 13624
spec 11091 1 1248
+ 281 5
= 13627 193
subst 13305 25 5 1248 13319
subst 3021 5 25 13629 3023
= 13627 1
+ 51 42
s 25
s 135
= 1 13634
= 13634 1
+ 42 51
+ 5 112
+ 13638 51
= 13639 1
+ 1 3098
spec 8067 17 8069
+ 1 3128
+ 5 3133
= 13644 8
refl 13643
law 13646
subst 13645 3128 3098 3132 13647
+ 13638 1
= 13649 6859
spec 22 17 6560
spec 13650 51 13651
subst 13640 13643 13641 13648 13652
subst 13640 13641 13632 13642 13653
s 42
= 1 13639
+ 42 0
s 13657
+ 13638 0
s 13659
= 13660 193
add0 42
law 13662
refl 13658
law 13664
subst 13661 13657 42 13663 13665
addS 42 0
law 13667
subst 13640 13658 13655 13666 13668
refl 13637
law 13670
subst 13656 13637 13655 13669 13671
= 13634 193
spec 3130 1 3131
refl 13633
law 13675
subst 13673 25 42 13674 13676
subst 13636 13655 13637 13672 13677
subst 13636 13637 13632 13654 13678
subst 13635 13633 13632 13679 13676
+ 3100 5
= 13681 1
+ 51 135
= 13683 450
refl 9165
law 13685
subst 13684 25 42 13674 13686
= 13416 3161
spec 8617 17 8618
spec 13688 1 13689
subst 13682 9165 13632 13687 13690
= 13627 13
refl 169
law 13693
subst 13692 168 3098 3148 13694
subst 13631 9164 13632 13691 13695
subst 13631 13632 13633 13680 13696
subst 13628 25 5 13630 13697
mp 170 13626 13698
intro 13699
mp 11093 1248 13700
intro 13701
gen 13702
mp 107 1248 13703
intro 13704
dne 13705
intro 13706
gen 13707
gen 13708
mp 176 13625 13709
intro 13710
spec 130 1 1248
+ 113 5
= 13713 18
= 3183 113
= 3182 112
imp 13715 13716
= 4667 8
= 4666 5
imp 13718 13719
all 13720
spec 40 113 1248
spec 13721 17 13722
spec 13717 5 13723
+ 3182 17
= 13725 1
+ 1 13638
+ 133 5
= 1 13728
= 13728 1
+ 3093 5
= 13731 1
+ 5 3129
spec 32 112 6877
+ 17 3182
= 13735 25
refl 6859
law 13737
subst 13736 113 3129 13400 13738
+ 3093 1
+ 17 128
= 13740 13741
spec 6517 112 6518
spec 13742 1 13743
subst 13732 6859 13733 13739 13744
subst 13732 13733 13727 13734 13745
= 13728 13
spec 7008 5 7009
refl 159
law 13749
subst 13747 135 13638 13748 13750
subst 13730 13649 13727 13746 13751
subst 13729 159 13727 13752 13750
+ 3129 5
+ 5 127
+ 13755 17
= 13756 1
+ 1 135
+ 5 133
= 13759 8
refl 13758
law 13761
subst 13760 135 13638 13748 13762
+ 13755 1
= 13764 3164
spec 22 112 6560
spec 13765 5 13766
subst 13757 13758 13727 13763 13767
= 13725 42
refl 13713
law 13770
subst 13769 113 3129 13400 13771
subst 13726 13754 13727 13768 13772
subst 13726 13727 159 13753 13773
subst 13726 159 18 1248 13774
mp 13714 13724 13775
mp 114 13712 13776
intro 13777
mp 132 1248 13778
intro 13779
gen 13780
mp 162 1248 13781
intro 13782
dne 13783
intro 13784
gen 13785
gen 13786
gen 13787
mp 167 13711 13788
intro 13789
+ 1094 1
= 13791 146
imp 13792 89
all 13793
imp 13794 89
+ 1308 1
= 13796 1094
imp 13797 89
all 13798
imp 13799 89
+ 1826 1960
+ 1094 13801
= 13802 146
spec 13798 13801 1248
+ 1828 64
+ 1308 13805
= 13806 583
= 1 6399
refl 838
law 13809
subst 13808 838 127 1248 13810
subst 5917 127 838 13811 5919
* 6399 5
+ 1828 13813
+ 1308 13814
* 6399 1
= 13815 13816
= 1 3182
refl 113
law 13819
subst 13818 113 17 1248 13820
subst 6430 17 113 13821 6437
= 13815 1
+ 1826 1025
+ 2781 13824
+ 64 13825
* 838 113
* 6399 3182
= 1 13828
= 13828 1
+ 5 260
* 13831 3129
+ 17 397
* 13833 13755
= 13834 1
+ 64 1826
+ 2781 1025
+ 13836 13837
+ 7256 1828
+ 398 3448
+ 13839 13840
= 13841 1
+ 1826 13837
+ 64 13843
+ 1828 13840
+ 7256 13845
= 13846 7274
+ 1828 6487
+ 398 8602
= 13848 13849
spec 9620 2781 9621
spec 13850 1025 13851
refl 13844
law 13853
subst 13847 13843 13825 13852 13854
+ 13839 1
+ 7256 8602
= 13856 13857
spec 7384 1826 7385
spec 13858 13837 13859
subst 13842 13844 13826 13855 13860
* 5 3129
* 260 3129
+ 13862 13863
* 17 13755
* 397 13755
+ 13865 13866
= 13867 1
+ 13836 13863
+ 13839 13866
= 13870 13856
= 13866 1
+ 6774 1094
+ 7085 1308
= 13874 1
+ 2781 1094
+ 398 1308
= 13877 6487
spec 7092 112 7093
refl 13876
law 13880
subst 13878 1094 1025 13879 13881
+ 1 1308
= 13874 13883
refl 13873
law 13885
subst 13884 6774 2781 7094 13886
subst 13875 13876 13837 13882 13887
* 397 8
+ 7085 7091
= 13889 13890
* 484 8
* 484 5
+ 13893 9764
= 13892 13894
all 13895
spec 74 260 1248
spec 13896 1 13897
spec 13891 112 13898
subst 13872 13873 13837 13888 13899
refl 13869
law 13901
subst 13871 13863 13837 13900 13902
+ 1 13866
= 13867 13904
= 13865 1
+ 59 1826
+ 69 1828
= 13908 9465
refl 13907
law 13910
subst 13909 59 64 8662 13911
spec 6629 1 6630
spec 72 112 13913
subst 13906 13907 13836 13912 13914
refl 13864
law 13916
subst 13905 13862 13836 13915 13917
subst 13868 13869 13838 13903 13918
* 13833 1
+ 70 7091
= 13920 13921
* 135 1
+ 679 59
= 13923 13924
all 13925
spec 80 5 1248
spec 13926 260 13927
spec 13922 3129 13928
subst 13835 13864 13838 13919 13929
subst 13835 13838 13826 13861 13930
* 13831 113
* 13833 3182
= 13933 13920
refl 13932
law 13935
subst 13934 113 3129 13400 13936
* 1 3182
= 13828 13938
spec 6721 5 6722
refl 13827
law 13941
subst 13939 838 13831 13940 13942
subst 13830 13932 13832 13937 13943
subst 13830 13832 13826 13931 13944
subst 13829 13827 13826 13945 13942
+ 2781 1826
+ 64 13947
+ 1025 13948
+ 398 1828
+ 7256 13950
+ 3448 13951
= 13952 1
+ 1025 13947
+ 64 13954
+ 3448 13950
+ 7256 13956
= 13957 7274
= 13956 1
+ 1025 1826
+ 2781 13960
+ 3448 1828
+ 398 13962
= 13963 6487
+ 3448 1
+ 1 3448
= 13965 13966
spec 15 1025 1248
spec 13967 1826 13968
refl 13961
law 13970
subst 13964 13960 13824 13969 13971
+ 3448 6487
+ 398 13965
= 13973 13974
+ 3482 8
+ 3482 1
+ 5 13977
= 13976 13978
all 13979
spec 34 1025 1248
spec 13980 2781 13981
spec 13975 1826 13982
subst 13959 13961 13825 13972 13983
refl 13955
law 13985
subst 13958 13954 13825 13984 13986
+ 3448 7274
+ 7256 13965
= 13988 13989
spec 13980 64 13981
spec 13990 13947 13991
subst 13953 13955 13826 13987 13992
* 838 1
+ 1826 13994
+ 1025 13995
+ 3448 13814
= 13997 13965
= 13814 1
+ 64 2781
+ 1826 14000
+ 7256 398
+ 1828 14002
= 14003 1
+ 1826 2781
+ 64 14005
+ 1828 398
+ 7256 14007
= 14008 7274
spec 9466 2781 9467
refl 14006
law 14011
subst 14009 14005 13947 14010 14012
+ 1828 7274
= 14014 13857
spec 9620 64 9621
spec 14015 2781 14016
subst 14004 14006 13948 14013 14017
= 13814 8602
= 13813 1
* 13831 1
* 13833 5
= 14022 1
+ 59 6774
+ 69 7085
= 14025 1
+ 64 6774
+ 7256 7085
= 14028 7274
refl 14027
law 14030
subst 14029 6774 2781 7094 14031
= 14025 7098
refl 14024
law 14034
subst 14033 59 64 8662 14035
subst 14026 14027 14000 14032 14036
spec 13922 1 13928
subst 14023 14024 14000 14037 14038
= 13813 64
refl 13994
law 14041
subst 14040 838 13831 13940 14042
subst 14020 14021 14000 14039 14043
refl 13995
law 14045
subst 14019 13994 14000 14044 14046
subst 13999 14001 13948 14018 14047
refl 13996
law 14049
subst 13998 13995 13948 14048 14050
+ 1 13814
= 13815 14052
+ 1094 13995
refl 14054
law 14055
subst 14053 1094 1025 13879 14056
subst 13823 13996 13949 14051 14057
subst 13823 13949 13826 13993 14058
subst 13823 13826 13827 13946 14059
subst 13817 113 17 13822 14060
subst 13807 838 127 13812 14061
mp 13803 13804 14062
intro 14063
mp 13800 1248 14064
intro 14065
gen 14066
mp 116 1248 14067
intro 14068
dne 14069
mp 13795 1248 14070
intro 14071
gen 14072
mp 131 1248 14073
intro 14074
dne 14075
intro 14076
intro 14077
gen 14078
gen 14079
gen 14080
gen 14081
mp 158 13790 14082
intro 14083
+ 3090 1
= 14085 133
imp 14086 89
all 14087
imp 14088 89
+ 1097 1
= 14090 3090
imp 14091 89
all 14092
imp 14093 89
+ 3090 8
= 14095 133
spec 14092 8 1248
+ 1097 18
= 14098 3129
+ 6399 1
= 14098 14100
= 14098 1
+ 5 3155
+ 1 14103
+ 838 113
+ 6399 3182
= 1 14106
= 14106 1
+ 13831 3129
+ 13833 13755
= 14110 1
+ 1 3155
+ 5 14112
spec 32 3155 6877
+ 260 3129
+ 5 14115
+ 397 13755
+ 17 14117
= 14118 25
= 14117 1
+ 1 3090
+ 5 1097
= 14122 8
spec 6721 112 6722
refl 14121
law 14125
subst 14123 3090 3155 14124 14126
+ 484 8
+ 5 4741
= 14128 14129
all 14130
spec 34 260 1248
spec 14131 1 14132
spec 3120 112 14133
subst 14120 14121 14112 14127 14134
refl 14116
law 14136
subst 14119 14115 14112 14135 14137
+ 13833 1
+ 17 3118
= 14139 14140
spec 6517 260 6518
spec 14141 3129 14142
subst 14111 14116 14113 14138 14143
subst 14111 14113 14104 14114 14144
+ 13831 113
+ 13833 3182
= 14147 14139
refl 14146
law 14149
subst 14148 113 3129 13400 14150
+ 1 3182
= 14106 14152
refl 14105
law 14154
subst 14153 838 13831 13940 14155
subst 14108 14146 14109 14151 14156
subst 14108 14109 14104 14145 14157
subst 14107 14105 14104 14158 14155
+ 3155 13
+ 127 397
+ 14161 6570
= 14162 1
+ 1 13831
+ 112 14164
+ 5 13833
+ 127 14166
= 14167 1
+ 112 13831
+ 1 14169
+ 127 13833
+ 5 14171
= 14172 8
+ 127 25
= 14174 13741
spec 7020 5 7021
spec 14175 260 14176
refl 14170
law 14178
subst 14173 14169 14103 14177 14179
spec 3165 13831 7028
subst 14168 14170 14104 14180 14181
+ 260 13
+ 112 14183
+ 397 6570
+ 127 14185
= 14186 128
= 14185 1
+ 1 838
+ 5 6399
= 14190 8
refl 14189
law 14192
subst 14191 838 13831 13940 14193
spec 3120 5 14133
subst 14188 14189 14164 14194 14195
refl 14184
law 14197
subst 14187 14183 14164 14196 14198
+ 14161 1
+ 127 3118
= 14200 14201
+ 838 1
= 14203 7017
all 14204
spec 23 112 1248
spec 14205 260 14206
spec 14202 13 14207
subst 14163 14184 14165 14199 14208
subst 14163 14165 14104 14182 14209
+ 3155 8
+ 14161 18
= 14212 14200
refl 14211
law 14214
subst 14213 8 13 6819 14215
+ 1 18
= 14098 14217
refl 14095
law 14219
subst 14218 3090 3155 14124 14220
subst 14102 14211 14160 14216 14221
subst 14102 14160 14104 14210 14222
subst 14102 14104 14105 14159 14223
subst 14101 113 17 13822 14224
subst 14099 838 127 13812 14225
mp 14096 14097 14226
intro 14227
mp 14094 1248 14228
intro 14229
gen 14230
mp 116 1248 14231
intro 14232
dne 14233
mp 14089 1248 14234
intro 14235
gen 14236
mp 131 1248 14237
intro 14238
dne 14239
intro 14240
intro 14241
gen 14242
gen 14243
gen 14244
gen 14245
mp 145 14084 14246
intro 14247
= 3163 17
spec 11003 8 1248
+ 260 18
= 14251 1
= 14251 13
= 1 4666
subst 14254 3182 112 1248 4810
refl 112
law 14256
subst 8404 112 3182 14255 14257
+ 1 13755
+ 4666 5
= 1 14260
= 14260 1
+ 4998 5
= 14263 1
+ 5 6564
spec 32 127 6877
+ 17 838
= 14267 25
spec 3108 1 3109
refl 3164
law 14270
subst 14268 128 6564 14269 14271
+ 4998 1
+ 17 3106
= 14273 14274
spec 6517 127 6518
spec 14275 1 14276
subst 14264 3164 14265 14272 14277
subst 14264 14265 14259 14266 14278
= 14260 13
spec 3108 5 3109
refl 3183
law 14282
subst 14280 3182 13755 14281 14283
subst 14262 13764 14259 14279 14284
subst 14261 3183 14259 14285 14283
+ 127 13
+ 260 6570
= 14288 1
+ 5 4666
= 14290 8
refl 14152
law 14292
subst 14291 3182 13755 14281 14293
spec 3121 1 3122
spec 7019 5 14295
subst 14289 14152 14259 14294 14296
= 14251 3106
refl 3163
law 14299
subst 14298 8 13 6819 14300
subst 14252 14287 14259 14297 14301
subst 14252 14259 3183 14286 14302
subst 14253 3182 112 14258 14303
subst 14252 113 17 13822 14304
mp 14249 14250 14305
intro 14306
mp 11005 1248 14307
intro 14308
gen 14309
mp 116 1248 14310
intro 14311
dne 14312
mp 6065 1248 14313
intro 14314
gen 14315
mp 116 1248 14316
intro 14317
dne 14318
intro 14319
intro 14320
gen 14321
gen 14322
gen 14323
mp 126 14248 14324
intro 14325
= 9176 1
spec 106 0 1248
= 2738 1
subst 14329 5 1 1248 9180
mp 14327 14328 14330
intro 14331
intro 14332
gen 14333
gen 14334
mp 111 14326 14335
intro 14336
= 9201 193
spec 100 51 1248
= 1 6
subst 14340 193 450 9220 13555
subst 9205 450 193 14341 9203
mp 14338 14339 14342
intro 14343
gen 14344
mp 103 14337 14345
intro 14346
spec 95 1 1248
spec 3 1 1248
mp 3 14348 14349
intro 14350
gen 14351
mp 98 14347 14352
intro 14353
= 9206 1
spec 90 0 1248
mp 14355 14356 9210
intro 14357
gen 14358
mp 93 14354 14359
intro 14360
* 69 193
* 5 193
* 17 14363
= 14362 14364
imp 84 14365
all 14366
* 59 0
* 1 0
* 5 14369
= 14368 14370
ind 84
* 69 0
= 14373 1
* 5 0
* 17 0
= 14376 70
= 1 14375
mul0 1
law 14379
refl 14369
law 14381
subst 14378 14369 0 14380 14382
refl 14375
law 14384
subst 14377 0 14369 14383 14385
= 1 14376
mul0 5
law 14388
subst 14387 14375 0 14389 14385
subst 10711 14375 14370 14386 14390
mul0 59
law 14392
subst 14374 0 14370 14391 14393
mp 14371 14372 14394
* 735 6
= 14396 1
+ 82 69
* 735 5
+ 14399 735
= 14400 1
+ 83 69
+ 9871 735
= 14403 1
+ 59 5
* 17 14405
+ 69 17
* 112 14407
= 14408 679
* 17 6
= 1 14410
mulS 5 1
law 14412
refl 14363
law 14414
subst 14411 14363 14405 14413 14415
refl 14406
law 14417
subst 14409 14405 14363 14416 14418
= 1 14408
+ 69 1
* 112 14421
+ 9871 679
= 14422 14423
spec 7450 59 7451
spec 14424 5 14425
subst 14420 14406 14402 14426 14418
subst 14404 14406 14364 14419 14427
= 14400 8962
refl 14398
law 14430
subst 14429 82 83 1248 14431
subst 14401 14402 14364 14428 14432
mulS 69 1
law 14434
subst 14397 14398 14364 14433 14435
intro 14436
gen 14437
mp 14367 14395 14438
gen 14439
gen 14440
mp 87 14361 14441
intro 14442
* 13303 5
= 14444 1
* 1 18
* 5 13303
= 14447 1
+ 2080 64
+ 1826 7256
= 14450 1
+ 70 64
+ 148 7256
+ 148 1
= 14453 14454
spec 66 1 1248
spec 65 5 14456
refl 14452
law 14458
subst 14455 64 59 14457 14459
+ 1 7256
= 14450 14461
spec 65 17 14456
refl 14449
law 14464
subst 14462 2080 70 14463 14465
subst 14451 14452 77 14460 14466
* 5 113
+ 1826 59
= 14468 14469
spec 73 17 6665
spec 14470 5 14471
subst 14448 14449 77 14467 14472
* 13303 1
* 1 13303
= 14474 14475
spec 66 18 1248
spec 14476 1 14477
subst 14445 14446 77 14473 14478
gen 14479
gen 14480
gen 14481
mp 81 14443 14482
intro 14483
* 17 13579
* 17 193
+ 69 14486
= 14485 14487
imp 72 14488
all 14489
* 5 9206
+ 59 14375
= 14491 14492
ind 72
* 17 9176
= 14495 1
= 69 1
+ 59 0
+ 69 0
= 14499 14421
refl 14498
law 14501
subst 14500 0 14375 14390 14502
= 1 14499
add0 59
law 14505
subst 14504 14498 59 14506 14502
subst 14497 14498 14492 14503 14507
= 14495 70
refl 14491
law 14510
subst 14509 9206 1 9210 14511
subst 14496 59 14492 14508 14512
mp 14493 14494 14513
* 112 13593
= 14515 1
* 17 9
s 18
* 112 14518
= 14519 1
+ 68 17
* 112 18
+ 14522 112
= 14523 1
+ 71 17
+ 735 148
+ 14526 112
= 14527 1
+ 70 17
+ 69 14529
+ 148 112
+ 735 14531
+ 735 1
= 14532 14533
* 112 6
= 1 14535
mulS 17 1
law 14537
refl 14486
law 14539
subst 14536 14486 14529 14538 14540
refl 14530
law 14542
subst 14534 14529 14486 14541 14543
+ 14526 1
+ 735 14454
= 14545 14546
+ 2606 5
+ 14548 1
+ 2606 8
= 14549 14550
all 14551
spec 23 69 1248
spec 14552 70 14553
spec 14547 17 14554
subst 14528 14530 14487 14544 14555
= 14523 3129
refl 14521
law 14558
subst 14557 68 71 1248 14559
subst 14524 14525 14487 14556 14560
mulS 17 8
law 14562
subst 14520 14521 14487 14561 14563
= 14515 679
addS 5 1
law 14566
refl 14485
law 14568
subst 14565 13579 9 14567 14569
subst 14516 14517 14487 14564 14570
intro 14571
gen 14572
mp 14490 14514 14573
gen 14574
gen 14575
mp 75 14484 14576
intro 14577
= 14363 12138
imp 65 14579
all 14580
= 14369 48
ind 65
= 14375 1
* 0 5
= 1 14585
spec 49 1 1248
refl 48
law 14588
subst 14586 48 0 14587 14589
subst 14584 0 48 14590 14380
mp 14582 14583 14591
= 14410 1
= 14407 1
+ 64 5
* 6 17
= 1 14596
spec 62 1 1248
spec 61 5 14598
refl 12138
law 14600
subst 14597 12138 14595 14599 14601
= 14407 42
refl 14405
law 14604
subst 14603 59 64 1248 14605
subst 14594 14595 12138 14602 14606
subst 14593 14405 12138 14607 14413
intro 14608
gen 14609
mp 14581 14592 14610
gen 14611
mp 67 14578 14612
intro 14613
* 6 193
+ 14363 193
= 14615 14616
imp 61 14617
all 14618
+ 14369 0
= 12278 14620
ind 61
= 12282 1
+ 14375 0
= 1 14624
add0 14369
law 14626
refl 14620
law 14628
subst 14625 14620 14369 14627 14629
subst 10711 14369 14620 14630 14383
subst 14623 0 14620 14631 12286
mp 14621 14622 14632
* 168 6
= 14634 1
+ 9430 168
= 14636 1
+ 60 6
+ 69 5
+ 14639 168
= 14640 1
+ 60 5
s 14642
+ 14639 17
s 14644
= 14645 1
+ 14405 1
s 14647
+ 14407 5
s 14649
= 14650 1
+ 14405 193
+ 14407 6
= 14653 13581
refl 14652
law 14655
subst 14654 14405 14363 14416 14656
= 1 14653
addS 14405 1
law 14659
subst 14658 14652 14648 14660 14656
subst 14651 14652 14616 14657 14661
= 14645 193
+ 14639 1
+ 14421 5
= 14664 14665
+ 821 1
+ 14533 5
= 14667 14668
all 14669
spec 29 59 1248
spec 14670 1 14671
spec 14666 5 14672
refl 14643
law 14674
subst 14663 14642 14647 14673 14675
subst 14646 14648 14616 14662 14676
addS 60 5
law 14678
subst 14641 14643 14616 14677 14679
= 14636 13585
subst 14681 58 60 1248 12406
subst 14637 14638 14616 14680 14682
mulS 6 1
law 14684
subst 14635 12404 14616 14683 14685
intro 14686
gen 14687
mp 14619 14633 14688
gen 14689
mp 63 14614 14690
intro 14691
* 51 193
= 14693 193
imp 56 14694
all 14695
* 51 0
= 14697 0
ind 56
mul0 51
law 14700
mp 14698 14699 14701
* 51 6
= 14703 1
+ 55 51
+ 378 51
= 14706 1
+ 55 0
s 14708
+ 378 0
s 14710
= 14711 1
s 55
= 379 193
refl 14713
law 14715
subst 14714 55 1 1248 14716
= 14711 193
add0 55
law 14719
refl 14709
law 14721
subst 14718 14708 55 14720 14722
subst 14712 14713 193 14717 14723
addS 55 0
law 14725
subst 14707 14709 193 14724 14726
mulS 51 1
law 14728
subst 14704 14705 193 14727 14729
intro 14730
gen 14731
mp 14696 14702 14732
mp 57 14692 14733
intro 14734
= 6612 1
+ 14369 1
+ 14375 5
= 14738 1
= 14738 13
refl 14737
law 14741
subst 14740 14369 0 14380 14742
subst 14739 2 1 14349 14743
mulS 1 0
law 14745
subst 14736 14737 1 14744 14746
gen 14747
mp 54 14735 14748
intro 14749
* 0 193
= 14751 0
imp 49 14752
all 14753
* 0 0
= 14755 0
ind 49
mul0 0
law 14758
mp 14756 14757 14759
* 0 6
= 14761 1
+ 48 0
+ 14585 0
= 14764 1
add0 48
law 14766
subst 14765 48 0 1248 14767
mulS 0 1
law 14769
subst 14762 14763 0 14768 14770
intro 14771
gen 14772
mp 14754 14760 14773
mp 50 14750 14774
intro 14775
= 113 25
imp 14777 11441
= 128 8
= 127 5
imp 14779 14780
all 14781
spec 40 17 1248
spec 14782 5 14783
spec 14778 1 14784
= 135 1
= 13638 1
spec 14 5 9202
subst 14787 13 8 14788 1248
subst 14786 42 8 14789 13674
mp 36 14785 14790
intro 14791
gen 14792
gen 14793
gen 14794
mp 47 14776 14795
intro 14796
+ 17 193
= 14798 13579
imp 14799 37
imp 38 14800
all 14801
= 9176 9206
imp 14803 104
ind 38
subst 14329 9206 1 9210 1248
subst 4081 9176 1 14806 13598
intro 14807
mp 14804 14805 14808
= 13633 9
inj 25 8
law 14811
+ 112 6
= 14813 1
subst 14814 13579 9 14567 1248
= 1 14813
addS 17 1
law 14817
refl 14798
law 14819
subst 14816 14798 13633 14818 14820
subst 13636 14798 9 14815 14821
mp 14810 14812 14822
mp 36 1248 14823
intro 14824
intro 14825
gen 14826
mp 14802 14809 14827
gen 14828
gen 14829
mp 41 14797 14830
intro 14831
+ 112 18
= 14833 1
+ 13303 5
= 14835 1
+ 6570 1
+ 17 112
+ 14838 1
= 14839 7301
spec 6517 17 6518
spec 14840 1 14841
= 14835 13
spec 3130 5 3131
refl 19
law 14845
subst 14843 18 6570 14844 14846
subst 14836 14837 31 14842 14847
= 1 14835
+ 13303 1
= 14850 7300
spec 3185 5 3186
spec 14851 1 14852
subst 14849 19 20 14853 14846
subst 14834 19 31 14848 14854
gen 14855
gen 14856
gen 14857
mp 35 14832 14858
intro 14859
+ 17 13
+ 135 17
= 1 14862
spec 3185 1 3186
spec 6516 5 14864
refl 26
law 14866
subst 14863 26 14861 14865 14867
= 14833 113
refl 20
law 14870
subst 14869 8 13 6819 14871
subst 14834 14861 26 14868 14872
subst 14836 20 26 14873 14853
gen 14874
gen 14875
gen 14876
mp 30 14860 14877
intro 14878
+ 18 193
+ 17 13579
= 14880 14881
imp 21 14882
all 14883
+ 8 0
+ 5 9206
= 14885 14886
ind 21
+ 18 0
= 14889 1
= 1 9176
refl 9206
law 14892
subst 14891 9206 1 9210 14893
refl 8
law 14895
subst 13295 1 9206 14894 14896
add0 8
law 14898
subst 14890 8 14886 14897 14899
mp 14887 14888 14900
+ 13303 6
= 14902 1
s 19
s 14835
= 14905 1
s 20
s 14833
= 14908 1
+ 17 9
+ 112 14518
= 14911 113
= 1 13593
subst 14913 13579 9 14567 13609
refl 14910
law 14915
subst 14912 9 13579 14914 14916
= 1 14911
addS 17 8
law 14919
subst 14918 14910 14907 14920 14916
subst 14909 14910 14881 14917 14921
= 14905 193
refl 14904
law 14924
subst 14923 19 20 1248 14925
subst 14906 14907 14881 14922 14926
addS 18 1
law 14928
subst 14903 14904 14881 14927 14929
intro 14930
gen 14931
mp 14884 14901 14932
gen 14933
gen 14934
mp 24 14879 14935
intro 14936
= 13579 9148
imp 14 14938
all 14939
= 9206 2
ind 14
+ 0 5
= 1 14943
refl 2
law 14945
subst 14944 2 1 14349 14946
subst 14327 1 2 14947 9210
mp 14941 14942 14948
= 14518 1
s 13
= 1 9151
spec 11 1 1248
spec 10 5 14953
subst 14952 9148 14951 14954 9222
= 14518 193
refl 9
law 14957
subst 14956 8 13 1248 14958
subst 14950 14951 9148 14955 14959
subst 13594 9 9148 14960 14567
intro 14961
gen 14962
mp 14940 14949 14963
gen 14964
mp 16 14937 14965
intro 14966
+ 6 193
s 13579
= 14968 14969
imp 10 14970
all 14971
+ 193 0
= 14973 9207
ind 10
+ 6 0
= 14976 1
subst 13530 1 9206 14894 13555
add0 193
law 14979
subst 14977 193 9207 14978 14980
mp 14974 14975 14981
+ 168 6
= 14983 1
s 7
s 9154
= 14986 1
s 9
s 14518
= 14989 193
refl 14988
law 14991
subst 14990 9 13579 14914 14992
= 14986 193
refl 14985
law 14995
subst 14994 7 9 1248 14996
subst 14987 14988 14969 14993 14997
addS 6 1
law 14999
subst 14984 14985 14969 14998 15000
intro 15001
gen 15002
mp 14972 14982 15003
gen 15004
mp 12 14967 15005
intro 15006
+ 0 193
= 15008 193
imp 3 15009
all 15010
+ 0 0
= 15012 0
ind 3
add0 0
law 15015
mp 15013 15014 15016
+ 0 6
= 15018 1
s 2
s 14943
= 15021 193
refl 15020
law 15023
subst 15022 2 1 1248 15024
addS 0 1
law 15026
subst 15019 15020 193 15025 15027
intro 15028
gen 15029
mp 15011 15017 15030
mp 4 15007 15031"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 14
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 3
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part8.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 14 result2
    (link Peanis.Theory.pa target part2.rest 4 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 3 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 1 result8 bodyOk)))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n2 + n3)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ (n2 + n3)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n2 + n3)) * n11))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, (((n0 + n10) = ((n1 + n0) * n4)) → False)) → False) → ((n0 + n5) = ((n1 + n0) * n4))) → ((((∀ n10 : Nat, (((((n1 + n0) * n4) + n10) = n0) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, (((n0 + n10) = ((n1 + n0) * n6)) → False)) → False) → ((n0 + n7) = ((n1 + n0) * n6))) → ((((∀ n10 : Nat, (((((n1 + n0) * n6) + n10) = n0) → False)) → False) → (n7 = 0)) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, (((n0 + n10) = ((n7 + n0) * n8)) → False)) → False) → ((n0 + n9) = ((n7 + n0) * n8))) → ((((∀ n10 : Nat, (((((n7 + n0) * n8) + n10) = n0) → False)) → False) → (n9 = 0)) → False)) → False) → (n5 = n9)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n2 + n3))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n4) + n12) = (Nat.succ ((Nat.succ (n2 + n3)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n2 + n3)) * n11))) + n4)))))))) → ((((∃ n10 : Nat, ((n0 + n10) = ((n1 + n0) * n4))) → ((n0 + n5) = ((n1 + n0) * n4))) ∧ ((∃ n10 : Nat, ((((n1 + n0) * n4) + n10) = n0)) → (n5 = 0))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)))))))) → ((((∃ n10 : Nat, ((n0 + n10) = ((n1 + n0) * n6))) → ((n0 + n7) = ((n1 + n0) * n6))) ∧ ((∃ n10 : Nat, ((((n1 + n0) * n6) + n10) = n0)) → (n7 = 0))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * (Nat.succ (Nat.succ 0)))) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n8)))))))) → ((((∃ n10 : Nat, ((n0 + n10) = ((n7 + n0) * n8))) → ((n0 + n9) = ((n7 + n0) * n8))) ∧ ((∃ n10 : Nat, ((((n7 + n0) * n8) + n10) = n0)) → (n9 = 0))) → (n5 = n9)))))))))))))))))) :=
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
