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
= 2 0
v n1
= 4 0
imp 3 5
v n0
+ 1 7
= 8 2
bot
imp 9 10
all 11
imp 12 10
s 4
+ 14 7
= 15 2
imp 16 10
all 17
imp 18 10
v n2
* 2 20
+ 21 7
v n3
= 22 23
imp 24 10
imp 19 25
imp 26 10
imp 27 10
all 28
imp 29 10
imp 13 30
imp 31 10
imp 6 32
imp 33 10
= 7 20
imp 3 35
* 2 7
+ 37 4
= 38 23
imp 39 10
all 40
imp 41 10
imp 42 10
imp 19 43
imp 44 10
imp 13 45
imp 46 10
imp 36 47
imp 48 10
* 2 4
+ 50 7
= 51 20
imp 49 52
imp 34 53
all 54
all 55
all 56"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 155 5
imp 169 89
all 170
imp 171 89
imp 99 89
imp 172 173
all 174
all 175
= 1 0
imp 177 89
s 1
= 5 179
imp 180 89
all 181
imp 182 89
imp 178 183
all 184
imp 103 89
= 8 17
imp 187 89
all 188
imp 189 89
imp 186 190
all 191
all 192
imp 173 172
imp 103 194
all 195
all 196
imp 190 99
imp 103 198
all 199
all 200
+ 51 1
= 202 5
imp 203 89
all 204
imp 205 89
imp 206 183
all 207
= 7 17
imp 209 89
all 210
imp 211 89
imp 186 212
all 213
all 214
s 122
+ 216 1
v n5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 216 5
+ 224 107
= 225 218
* 216 1
+ 227 17
= 228 218
imp 229 190
imp 226 230
imp 223 231
all 232
all 233
all 234
all 235
all 236
all 237
s 107
+ 239 1
= 240 218
imp 241 89
all 242
imp 243 89
* 122 107
+ 245 17
= 246 218
imp 247 89
imp 244 248
imp 249 89
= 7 218
imp 251 89
all 252
imp 253 89
* 122 5
+ 255 1
= 256 218
imp 257 89
imp 254 258
imp 259 89
= 107 5
= 17 1
imp 262 89
imp 261 263
imp 264 89
imp 260 265
imp 250 266
all 267
all 268
all 269
all 270
all 271
all 272
= 202 107
imp 274 89
all 275
imp 276 89
= 17 0
= 5 0
imp 278 279
= 7 122
imp 281 89
all 282
imp 283 89
* 107 17
+ 285 1
= 286 122
imp 287 89
imp 284 288
imp 289 89
imp 290 89
all 291
imp 292 89
imp 277 293
imp 294 89
imp 280 295
imp 296 89
= 1 107
imp 278 298
= 7 107
imp 300 89
all 301
imp 302 89
* 107 1
+ 304 5
= 305 122
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
imp 277 312
imp 313 89
imp 299 314
imp 315 89
+ 69 1
= 317 107
imp 318 89
imp 303 319
imp 320 89
imp 316 321
imp 297 322
imp 277 323
all 324
all 325
all 326
all 327
imp 316 318
imp 297 329
all 330
all 331
all 332
all 333
s 51
= 335 0
= 1 17
imp 336 337
= 202 335
imp 339 89
all 340
imp 341 89
= 7 335
imp 343 89
all 344
imp 345 89
* 335 1
+ 347 5
= 348 107
imp 349 89
all 350
imp 351 89
imp 352 89
imp 346 353
imp 354 89
imp 342 355
imp 356 89
imp 338 357
imp 358 89
imp 336 279
* 335 17
+ 361 1
= 362 107
imp 363 89
imp 346 364
imp 365 89
imp 366 89
all 367
imp 368 89
imp 342 369
imp 370 89
imp 360 371
imp 372 89
imp 336 278
* 335 107
+ 375 1
= 376 122
imp 377 89
imp 346 378
imp 379 89
imp 380 89
all 381
imp 382 89
imp 342 383
imp 384 89
imp 374 385
imp 386 89
imp 336 298
= 348 122
imp 389 89
all 390
imp 391 89
imp 392 89
imp 346 393
imp 394 89
imp 342 395
imp 396 89
imp 388 397
imp 398 89
imp 399 363
imp 387 400
= 362 218
imp 402 89
imp 346 403
imp 404 89
imp 405 89
all 406
imp 407 89
imp 342 408
imp 409 89
imp 360 410
imp 411 89
= 1 122
imp 336 413
= 348 218
imp 415 89
all 416
imp 417 89
imp 418 89
imp 346 419
imp 420 89
imp 342 421
imp 422 89
imp 414 423
imp 424 89
* 335 5
+ 426 1
= 427 122
imp 425 428
imp 412 429
all 430
v n6
= 286 432
imp 433 89
imp 284 434
imp 435 89
imp 436 89
all 437
imp 438 89
imp 277 439
imp 440 89
imp 280 441
imp 442 89
= 1 218
imp 278 444
= 305 432
imp 446 89
all 447
imp 448 89
imp 449 89
imp 303 450
imp 451 89
imp 277 452
imp 453 89
imp 445 454
imp 455 89
= 317 218
imp 456 457
imp 443 458
all 459
all 460
hyp
spec 333 17 462
spec 461 335 463
spec 431 5 464
spec 401 1 465
mp 373 466 462
mp 359 467 462
intro 468
intro 469
gen 470
gen 471
gen 472
intro 473
imp 278 89
= 202 122
imp 476 89
all 477
imp 478 89
= 107 0
imp 480 278
+ 245 1
= 482 218
imp 483 89
imp 254 484
imp 485 89
imp 486 89
all 487
imp 488 89
imp 479 489
imp 490 89
imp 481 491
imp 492 89
imp 480 413
* 122 1
+ 495 5
= 496 218
imp 497 89
all 498
imp 499 89
imp 500 89
imp 284 501
imp 502 89
imp 479 503
imp 504 89
imp 494 505
imp 506 89
imp 507 290
imp 493 508
imp 479 509
= 202 218
imp 511 89
all 512
imp 513 89
= 122 0
imp 515 279
= 7 432
imp 517 89
all 518
imp 519 89
* 218 17
+ 521 1
= 522 432
imp 523 89
imp 520 524
imp 525 89
imp 526 89
all 527
imp 528 89
imp 514 529
imp 530 89
imp 516 531
imp 532 89
imp 515 444
* 218 1
+ 535 5
= 536 432
imp 537 89
all 538
imp 539 89
imp 540 89
imp 254 541
imp 542 89
imp 514 543
imp 544 89
imp 534 545
imp 546 89
imp 547 260
imp 533 548
imp 514 549
all 550
v n7
= 286 552
imp 553 89
imp 284 554
imp 555 89
imp 556 89
all 557
imp 558 89
imp 277 559
imp 560 89
imp 280 561
imp 562 89
= 1 432
imp 278 564
= 305 552
imp 566 89
all 567
imp 568 89
imp 569 89
imp 303 570
imp 571 89
imp 277 572
imp 573 89
imp 565 574
imp 575 89
= 317 432
imp 577 89
imp 303 578
imp 579 89
imp 576 580
imp 563 581
imp 277 582
all 583
all 584
spec 327 107 462
spec 585 17 586
spec 551 5 587
spec 510 1 588
= 0 17
imp 590 89
= 2 107
imp 592 89
all 593
imp 594 89
= 0 1
imp 596 89
imp 597 206
imp 97 598
spec 196 0 462
spec 599 17 600
spec 97 17 462
mp 595 601 602
refl 0
law 604
subst 177 0 17 462 605
mp 278 462 606
intro 607
mp 591 603 608
mp 277 589 609
mp 297 610 462
mp 316 611 462
mp 318 462 462
intro 613
intro 614
mp 320 612 615
intro 616
dne 617
mp 318 462 618
intro 619
+ 285 5
= 621 1
mp 299 462 462
intro 623
intro 624
mp 315 462 625
intro 626
dne 627
mp 278 628 462
spec 3 1 462
= 621 13
= 285 1
* 0 5
spec 49 5 462
* 1 17
= 285 635
refl 69
law 637
subst 636 17 0 462 638
subst 632 633 0 634 639
refl 317
law 641
subst 631 69 0 640 642
subst 622 2 1 630 643
subst 622 1 107 629 644
mp 318 462 645
intro 646
mp 475 620 647
intro 648
dne 649
intro 650
intro 651
gen 652
gen 653
gen 654
gen 655
mp 334 474 656
intro 657
mp 294 462 462
intro 659
intro 660
mp 296 462 661
intro 662
dne 663
mp 277 664 462
= 155 122
imp 666 89
all 667
imp 668 89
= 621 122
imp 670 89
imp 669 671
imp 672 89
+ 495 17
= 674 218
imp 675 89
all 676
imp 677 89
imp 678 89
imp 669 679
imp 680 89
imp 244 676
imp 682 89
* 218 122
+ 684 1
= 685 432
imp 686 89
imp 520 687
imp 688 89
= 107 1
= 5 17
imp 691 89
imp 690 692
= 155 218
imp 694 89
all 695
imp 696 89
+ 245 5
= 698 218
imp 699 89
imp 697 700
imp 701 89
= 240 432
imp 703 89
all 704
imp 705 89
+ 684 17
= 707 432
imp 708 89
imp 706 709
imp 710 89
* 218 5
+ 712 1
= 713 432
imp 714 89
imp 520 715
imp 716 89
= 122 5
imp 718 263
imp 719 89
imp 717 720
imp 711 721
= 217 552
imp 723 89
all 724
imp 725 89
* 432 218
+ 727 107
= 728 552
imp 729 89
imp 726 730
imp 731 89
= 7 552
imp 733 89
all 734
imp 735 89
* 432 5
+ 737 1
= 738 552
imp 739 89
imp 736 740
imp 741 89
= 218 5
imp 690 89
imp 743 744
imp 745 89
imp 742 746
imp 732 747
all 748
v n8
= 240 750
imp 751 89
all 752
imp 753 89
* 552 432
+ 755 17
= 756 750
imp 757 89
imp 754 758
imp 759 89
= 7 750
imp 761 89
all 762
imp 763 89
* 552 5
+ 765 1
= 766 750
imp 767 89
imp 764 768
imp 769 89
= 432 5
imp 771 263
imp 772 89
imp 770 773
imp 760 774
all 775
all 776
v n9
= 240 778
imp 779 89
all 780
imp 781 89
* 750 107
+ 783 17
= 784 778
imp 785 89
imp 782 786
imp 787 89
= 7 778
imp 789 89
all 790
imp 791 89
* 750 5
+ 793 1
= 794 778
imp 795 89
imp 792 796
imp 797 89
imp 798 265
imp 788 799
all 800
all 801
all 802
v n10
= 246 804
imp 805 89
imp 244 806
imp 807 89
= 256 804
imp 809 89
imp 254 810
imp 811 89
imp 812 265
imp 808 813
all 814
all 815
all 816
all 817
spec 272 218 462
spec 818 122 819
spec 803 107 820
spec 777 5 821
spec 749 1 822
spec 722 17 823
mp 702 824 462
mp 683 825 462
mp 691 462 462
intro 827
intro 828
mp 693 826 829
intro 830
dne 831
subst 689 5 17 832 462
intro 833
mp 244 462 462
mp 675 835 462
intro 836
mp 683 834 837
mp 250 462 838
intro 839
gen 840
mp 677 462 841
intro 842
dne 843
intro 844
mp 678 462 462
intro 846
intro 847
mp 680 462 848
intro 849
dne 850
mp 678 845 851
intro 852
mp 669 462 462
intro 854
intro 855
mp 680 462 856
intro 857
dne 858
mp 669 853 859
intro 860
= 5 122
imp 480 862
imp 479 681
imp 864 89
imp 863 865
mp 864 462 462
intro 867
intro 868
mp 866 462 869
intro 870
dne 871
mp 479 872 462
mp 681 861 873
intro 874
mp 287 462 462
intro 876
intro 877
mp 289 462 878
intro 879
dne 880
mp 287 875 881
intro 882
mp 284 462 462
intro 884
intro 885
mp 289 462 886
intro 887
dne 888
mp 284 883 889
intro 890
mp 290 891 462
mp 673 462 892
intro 893
gen 894
mp 292 665 895
intro 896
dne 897
intro 898
intro 899
intro 900
gen 901
gen 902
gen 903
gen 904
mp 328 658 905
intro 906
= 218 179
imp 908 89
all 909
spec 207 122 462
= 202 239
imp 912 89
all 913
imp 914 89
= 202 216
imp 916 89
all 917
imp 918 89
= 217 5
imp 920 89
all 921
imp 922 89
imp 923 206
imp 919 924
= 202 17
imp 926 89
all 927
imp 928 89
imp 103 206
imp 929 930
all 931
spec 120 51 462
spec 932 154 933
spec 925 122 934
= 202 6
imp 936 89
all 937
imp 938 89
imp 97 939
spec 161 0 462
spec 940 17 941
mp 595 942 602
mp 915 935 943
intro 835
intro 945
mp 249 462 946
intro 947
dne 948
mp 244 944 949
mp 514 911 950
= 122 17
imp 261 89
imp 952 953
imp 954 89
= 217 6
imp 956 89
all 957
imp 958 89
* 179 122
+ 960 107
= 961 432
imp 962 89
imp 959 963
imp 964 89
* 179 17
+ 966 5
= 967 432
imp 968 89
imp 159 969
imp 970 89
= 108 218
imp 972 89
all 973
imp 974 89
+ 218 1
= 976 107
imp 977 89
all 978
imp 979 89
+ 432 1
= 981 5
imp 982 89
all 983
imp 984 89
= 8 432
imp 986 89
all 987
imp 988 89
= 218 1
imp 989 990
imp 985 991
spec 200 122 462
spec 992 17 993
= 240 154
imp 995 89
all 996
imp 997 89
* 6 107
+ 999 17
= 1000 552
+ 58 122
= 1002 552
= 8 122
imp 1004 89
all 1005
imp 1006 89
imp 1003 1007
imp 1001 1008
imp 998 1009
= 217 239
imp 1011 89
all 1012
imp 1013 89
* 154 5
+ 1015 107
= 1016 750
* 154 1
+ 1018 218
= 1019 750
imp 1020 190
imp 1017 1021
imp 1014 1022
all 1023
+ 219 1
= 1025 216
imp 1026 89
all 1027
imp 1028 89
* 239 5
+ 1030 122
= 1031 778
* 239 1
+ 1033 17
= 1034 778
imp 1035 190
imp 1032 1036
imp 1029 1037
all 1038
all 1039
= 225 804
= 228 804
imp 1042 190
imp 1041 1043
imp 223 1044
all 1045
all 1046
all 1047
v n11
= 225 1049
= 228 1049
imp 1051 190
imp 1050 1052
imp 223 1053
all 1054
all 1055
all 1056
all 1057
spec 237 432 462
spec 1058 1 1059
spec 1048 5 1060
spec 1040 107 1061
spec 1024 17 1062
spec 1010 122 1063
mp 159 1064 462
mp 968 1065 462
mp 962 1066 462
mp 980 994 1067
= 1025 154
imp 1069 89
all 1070
imp 1071 89
* 6 218
+ 1073 122
= 1074 552
+ 58 17
= 1076 552
imp 1077 989
imp 1075 1078
imp 1072 1079
s 432
+ 1081 1
= 1082 239
imp 1083 89
all 1084
imp 1085 89
+ 1015 218
= 1087 750
+ 1018 107
= 1089 750
imp 1090 190
imp 1088 1091
imp 1086 1092
all 1093
s 552
+ 1095 1
= 1096 216
imp 1097 89
all 1098
imp 1099 89
+ 1030 432
= 1101 778
imp 1102 1036
imp 1100 1103
all 1104
all 1105
spec 1048 107 1060
spec 1106 5 1107
spec 1094 122 1108
spec 1080 17 1109
mp 959 1110 462
mp 962 1111 462
mp 968 1112 462
mp 975 1068 1113
mp 952 462 1114
+ 960 5
= 961 1116
+ 1 122
= 1118 42
imp 1119 952
+ 1 218
= 1121 13
imp 1122 743
all 1123
spec 46 107 462
spec 1124 5 1125
spec 1120 960 1126
= 1074 1
= 552 1
= 1000 1076
refl 122
law 1131
subst 444 122 17 1114 1132
refl 967
law 1134
subst 1130 17 122 1133 1135
= 1 1000
subst 1137 967 432 462 1135
subst 1129 967 1116 1136 1138
subst 1128 432 1116 1139 462
mp 1117 1127 1140
mp 261 1115 1141
intro 1142
intro 1143
mp 968 462 462
intro 1145
intro 1146
mp 970 462 1147
intro 1148
dne 1149
mp 968 1144 1150
intro 1151
mp 159 462 462
intro 1153
intro 1154
mp 970 462 1155
intro 1156
dne 1157
mp 159 1152 1158
intro 1159
= 240 5
imp 1161 89
all 1162
imp 1163 89
* 1 107
+ 1165 17
= 1166 552
imp 1167 89
imp 1164 1168
imp 1169 89
subst 1170 218 179 462 462
mp 971 1160 1171
intro 1172
mp 962 462 462
intro 1174
intro 1175
mp 964 462 1176
intro 1177
dne 1178
mp 962 1173 1179
intro 1180
mp 959 462 462
intro 1182
intro 1183
mp 964 462 1184
intro 1185
dne 1186
mp 959 1181 1187
intro 1188
= 1025 5
imp 1190 89
all 1191
imp 1192 89
* 1 218
+ 1194 122
= 1195 552
imp 1196 89
imp 1193 1197
imp 1198 89
subst 1199 218 179 462 462
mp 965 1189 1200
mp 955 462 1201
intro 1202
gen 1203
mp 910 951 1204
intro 1205
dne 1206
intro 1207
intro 1208
gen 1209
gen 1210
gen 1211
gen 1212
gen 1213
gen 1214
mp 273 907 1215
intro 1216
* 219 17
+ 1218 122
s 1219
+ 1220 1
= 1221 1219
imp 1222 89
all 1223
imp 1224 89
spec 167 225 462
* 219 5
+ 1227 107
+ 1228 1
= 1229 1219
imp 1230 89
all 1231
imp 1232 89
= 1221 1228
imp 1234 89
all 1235
imp 1236 89
* 1081 107
+ 1238 218
s 1239
+ 1240 1
* 1081 17
+ 1242 122
= 1241 1243
imp 1244 89
all 1245
imp 1246 89
+ 1243 1
= 1248 5
imp 1249 89
all 1250
imp 1251 89
= 1241 5
imp 1253 89
all 1254
imp 1255 89
imp 1252 1256
imp 1247 1257
* 1095 122
+ 1259 432
s 1260
+ 1261 1
= 1262 17
imp 1263 89
all 1264
imp 1265 89
= 1262 5
imp 1267 89
all 1268
imp 1269 89
imp 103 1270
imp 1266 1271
all 1272
s 225
spec 120 1274 462
spec 1273 228 1275
spec 1258 225 1276
+ 1218 219
+ 1278 1
= 1279 1228
imp 1280 89
all 1281
imp 1282 89
= 1221 1278
imp 1284 89
all 1285
imp 1286 89
+ 1238 1081
= 1241 1288
imp 1289 89
all 1290
imp 1291 89
+ 1288 1
= 1293 5
imp 1294 89
all 1295
imp 1296 89
imp 1297 1256
imp 1292 1298
+ 224 216
spec 1273 1300 1275
spec 1299 228 1301
+ 1218 216
+ 1303 1
= 1304 1278
imp 1305 89
all 1306
imp 1307 89
= 1221 1303
imp 1309 89
all 1310
imp 1311 89
+ 1238 219
= 1241 1313
imp 1314 89
all 1315
imp 1316 89
+ 1313 1
= 1318 5
imp 1319 89
all 1320
imp 1321 89
imp 1322 1256
imp 1317 1323
+ 224 239
spec 1273 1325 1275
spec 1324 1300 1326
= 1274 1325
= 1220 1
imp 1329 1256
spec 105 1274 462
spec 1330 1325 1331
= 1 1303
addS 224 107
law 1334
refl 1325
law 1336
subst 1333 1325 1274 1335 1337
mp 1328 1332 1338
mp 1312 1327 1339
+ 1218 1
= 1341 1218
imp 1342 89
all 1343
imp 1344 89
+ 1238 1
= 1346 1238
imp 1347 89
all 1348
imp 1349 89
+ 1238 5
= 1318 1351
imp 1352 89
all 1353
imp 1354 89
imp 1193 1355
imp 1350 1356
+ 1259 1
= 1358 1259
imp 1359 89
all 1360
imp 1361 89
+ 1259 17
+ 1363 1
+ 1259 5
= 1364 1365
imp 1366 89
all 1367
imp 1368 89
imp 103 1369
imp 1362 1370
all 1371
s 750
* 1373 218
+ 1374 1
= 1375 107
imp 1376 89
all 1377
imp 1378 89
+ 1374 17
+ 1380 1
= 1381 130
imp 1382 89
all 1383
imp 1384 89
imp 103 1385
imp 1379 1386
all 1387
all 1388
spec 139 224 462
spec 1389 224 1390
spec 1372 239 1391
spec 1357 216 1392
spec 92 224 462
mp 1345 1393 1394
mp 223 1395 462
mp 1308 1340 1396
mp 1287 1302 1397
+ 1227 1
= 1399 1228
imp 1400 89
all 1401
imp 1402 89
= 1279 1227
imp 1404 89
all 1405
imp 1406 89
= 1293 1242
imp 1408 89
all 1409
imp 1410 89
+ 1242 1
= 1412 5
imp 1413 89
all 1414
imp 1415 89
imp 1416 1297
imp 1411 1417
+ 1259 1095
+ 1419 1
= 1420 17
imp 1421 89
all 1422
imp 1423 89
= 1420 5
imp 1425 89
all 1426
imp 1427 89
imp 103 1428
imp 1424 1429
all 1430
spec 120 1300 462
spec 1431 227 1432
spec 1418 228 1433
* 219 154
+ 1435 1
= 1436 1227
imp 1437 89
all 1438
imp 1439 89
= 1279 1435
imp 1441 89
all 1442
imp 1443 89
* 1081 239
= 1293 1445
imp 1446 89
all 1447
imp 1448 89
+ 1445 1
= 1450 5
imp 1451 89
all 1452
imp 1453 89
imp 1454 1297
imp 1449 1455
* 216 6
spec 1431 1457 1432
spec 1456 227 1458
= 1300 1457
= 1278 1
imp 1461 1297
spec 105 1300 462
spec 1462 1457 1463
= 1 1435
mulS 216 5
law 1466
refl 1457
law 1468
subst 1465 1457 1300 1467 1469
mp 1460 1464 1470
mp 1444 1459 1471
= 1025 219
imp 1473 89
all 1474
imp 1475 89
= 1082 1081
imp 1477 89
all 1478
imp 1479 89
* 1081 5
= 1450 1481
imp 1482 89
all 1483
imp 1484 89
imp 1164 1485
imp 1480 1486
= 1096 1095
imp 1488 89
all 1489
imp 1490 89
* 1095 17
+ 1492 1
* 1095 5
= 1493 1494
imp 1495 89
all 1496
imp 1497 89
imp 103 1498
imp 1491 1499
all 1500
+ 1373 1
= 1502 107
imp 1503 89
all 1504
imp 1505 89
* 1373 17
+ 1507 1
= 1508 143
imp 1509 89
all 1510
imp 1511 89
imp 103 1512
imp 1506 1513
all 1514
all 1515
spec 152 216 462
spec 1516 216 1517
spec 1501 6 1518
spec 1487 1 1519
spec 92 216 462
mp 1476 1520 1521
mp 172 1522 462
mp 1440 1472 1523
mp 1407 1434 1524
= 228 228
spec 1401 17 462
refl 228
law 1528
mp 1526 1527 1529
intro 1530
mp 1403 1525 1531
mp 1283 1398 1532
mp 1237 1277 1533
= 228 225
= 1228 1
imp 1536 1252
spec 105 228 462
spec 1537 225 1538
= 1 1219
refl 225
law 1541
subst 1540 225 218 462 1542
subst 1536 218 225 1543 462
mp 1535 1539 1544
mp 1233 1534 1545
mp 1225 1226 1546
intro 1547
imp 190 89
spec 214 1 462
spec 213 5 1550
mp 1549 1551 462
mp 172 1548 1552
intro 1553
dne 1554
intro 1555
intro 1556
intro 1557
gen 1558
gen 1559
gen 1560
gen 1561
gen 1562
gen 1563
mp 238 1217 1564
intro 1565
= 1 5
imp 1567 89
spec 196 1 462
spec 195 5 1569
imp 116 89
= 8 107
imp 1572 89
all 1573
imp 1574 89
imp 1571 1575
spec 192 5 462
spec 1576 1 1577
mp 186 1578 462
mp 190 1570 1579
imp 262 116
spec 105 5 462
spec 1581 1 1582
refl 1
law 1584
subst 1567 1 5 462 1585
mp 99 1583 1586
mp 103 462 1587
intro 1588
mp 1568 1580 1589
intro 1590
gen 1591
gen 1592
mp 215 1566 1593
intro 1594
spec 184 1 462
imp 206 597
spec 175 0 462
spec 1597 1 1598
mp 206 1599 462
subst 1567 1 0 462 1585
mp 596 1600 1601
intro 1602
mp 178 1596 1603
intro 1604
gen 1605
mp 208 1595 1606
intro 1607
= 155 17
imp 1609 89
all 1610
imp 1611 89
spec 167 5 462
= 240 17
imp 1614 89
all 1615
imp 1616 89
imp 103 1164
imp 1617 1618
= 217 17
imp 1620 89
all 1621
imp 1622 89
imp 103 923
imp 1623 1624
all 1625
spec 120 6 462
spec 1626 1 1627
spec 1619 5 1628
imp 263 1164
imp 116 1630
spec 196 5 462
spec 1631 1 1632
mp 103 1633 462
mp 173 1634 462
mp 172 1629 1635
mp 190 1636 462
mp 1612 1613 1637
intro 1638
dne 1639
intro 1640
intro 1641
gen 1642
gen 1643
mp 201 1608 1644
intro 1645
mp 178 1596 462
= 217 107
imp 1648 89
all 1649
imp 1650 89
spec 1649 1 462
+ 216 5
= 1653 1
= 1 128
refl 130
law 1656
subst 1655 130 17 462 1657
refl 17
law 1659
subst 298 17 130 1658 1660
= 1653 123
refl 5
law 1663
subst 337 5 179 462 1664
+ 1 107
+ 51 1666
+ 107 179
+ 122 6
= 1 1669
= 1669 1
+ 107 202
+ 51 5
+ 122 1673
= 1674 1
+ 51 108
+ 122 5
+ 51 1677
= 1678 202
= 123 1118
spec 15 107 462
spec 1680 1 1681
refl 1676
law 1683
subst 1679 108 1666 1682 1684
+ 122 202
+ 51 123
= 1686 1687
+ 218 8
+ 5 976
= 1689 1690
all 1691
spec 34 107 462
spec 1692 51 1693
spec 1688 1 1694
subst 1675 1676 1667 1685 1695
= 1669 123
= 6 1
+ 1 51
spec 15 1 462
spec 14 51 1700
+ 5 51
= 1 1702
= 1702 1
+ 1 0
s 1705
+ 5 0
s 1707
= 1708 179
add0 1
law 1710
refl 1706
law 1712
subst 1709 1705 1 1711 1713
addS 1 0
law 1715
subst 1704 1706 179 1714 1716
refl 1699
law 1718
subst 1703 1699 179 1717 1719
subst 1698 1699 202 1701 1720
refl 1668
law 1722
subst 1697 179 202 1721 1723
subst 1671 1672 1667 1696 1724
subst 1670 1668 1667 1725 1723
+ 51 107
+ 1727 1
+ 51 122
+ 1729 5
= 1730 1
+ 1729 1
= 1732 1687
+ 1673 1
+ 51 8
= 1734 1735
all 1736
spec 23 51 462
spec 1737 107 1738
spec 1733 1 1739
subst 1731 1676 1667 1685 1740
= 1653 13
= 216 1
+ 107 51
spec 1680 51 1681
+ 122 51
= 1 1746
= 1746 1
+ 107 0
s 1749
+ 122 0
s 1751
= 1752 179
add0 107
law 1754
refl 1750
law 1756
subst 1753 1749 107 1755 1757
addS 107 0
law 1759
subst 1748 1750 239 1758 1760
refl 1744
law 1762
subst 1747 1744 239 1761 1763
subst 1743 1744 1727 1745 1764
refl 240
law 1766
subst 1742 239 1727 1765 1767
subst 1654 1728 1667 1741 1768
subst 1654 1667 1668 1726 1769
subst 1662 179 5 1665 1770
subst 1654 130 17 1661 1771
mp 1614 1652 1772
intro 1773
mp 1651 462 1774
intro 1775
gen 1776
mp 182 1647 1777
intro 1778
dne 1779
mp 1617 462 1780
intro 1781
= 107 108
= 1 1749
+ 17 0
add0 17
law 1786
refl 1785
law 1788
subst 1784 1785 17 1787 1789
subst 1783 0 1 1601 1790
subst 690 25 5 462 1791
mp 37 462 1792
intro 1793
dne 1794
mp 1617 462 1795
intro 1796
mp 178 1782 1797
intro 1798
dne 1799
mp 1617 462 1800
intro 1801
gen 1802
mp 102 462 1803
intro 1804
dne 1805
intro 1806
intro 1807
gen 1808
gen 1809
mp 197 1646 1810
intro 1811
imp 172 89
= 8 154
imp 1814 89
all 1815
imp 1816 89
imp 1813 1817
all 1818
imp 192 1819
all 1820
imp 97 89
= 8 0
imp 1823 89
all 1824
imp 1825 89
imp 1822 1826
all 1827
ind 192
spec 97 1 462
mp 97 462 1830
intro 1831
dne 1832
intro 1833
gen 1834
mp 1828 1829 1835
= 25 239
imp 1837 89
all 1838
imp 1839 89
= 8 216
imp 1841 89
all 1842
imp 1843 89
spec 161 1 462
spec 160 17 1845
= 123 5
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
imp 1851 1007
spec 1852 1 462
imp 1850 959
spec 161 17 462
spec 1854 1 1855
mp 116 1856 462
subst 923 179 5 1665 1857
mp 1617 462 1858
intro 1859
mp 1571 1853 1860
mp 1575 1846 1861
subst 1844 179 5 1665 1862
mp 1840 462 1863
intro 1864
gen 1865
mp 182 1647 1866
intro 1867
dne 1868
mp 1817 462 1869
intro 1870
= 8 239
imp 1872 89
all 1873
imp 1874 89
spec 97 6 462
subst 1875 0 1 1601 1876
mp 1817 462 1877
intro 1878
mp 178 1871 1879
intro 1880
dne 1881
intro 1882
gen 1883
intro 1884
gen 1885
mp 1821 1836 1886
mp 193 1812 1887
intro 1888
= 179 0
imp 1890 89
= 6 179
imp 1892 89
all 1893
imp 1894 89
imp 1891 1895
imp 184 1896
all 1897
= 0 0
imp 1899 89
= 0 179
imp 1901 89
all 1902
imp 1903 89
imp 1900 1904
ind 184
mp 1899 462 605
intro 1907
dne 1908
intro 1909
mp 1905 1906 1910
= 179 179
spec 1893 1 462
refl 179
law 1914
mp 1912 1913 1915
intro 1916
intro 1917
intro 1918
gen 1919
mp 1898 1911 1920
mp 185 1889 1921
intro 1922
mp 172 1629 462
spec 105 1 462
spec 104 5 1925
subst 337 5 1 462 1664
mp 1567 1926 1927
mp 190 1924 1928
mp 1612 1613 1929
intro 1930
intro 1931
gen 1932
gen 1933
mp 176 1923 1934
intro 1935
nz 1
law 1937
+ 5 179
= 1939 1707
+ 1 6
= 1941 1705
= 6 0
imp 1942 1943
+ 1 154
= 1945 13
= 154 5
imp 1946 1947
all 1948
spec 46 179 462
spec 1949 0 1950
spec 1944 5 1951
+ 17 6
= 1953 1
+ 154 5
= 1955 1
= 1 1785
add0 5
law 1958
refl 1707
law 1960
subst 1957 1707 5 1959 1961
subst 1956 5 1707 1962 462
+ 51 13
= 1 1955
+ 51 17
+ 1966 5
= 1967 1
+ 51 18
= 1969 202
= 25 42
spec 15 5 462
spec 1971 1 1972
refl 1735
law 1974
subst 1970 8 13 1973 1975
+ 1966 1
+ 51 25
= 1977 1978
spec 1737 5 1738
spec 1979 1 1980
subst 1968 1735 1964 1976 1981
= 1955 13
= 154 1
spec 1971 51 1972
+ 17 51
= 1 1986
= 1986 1
s 1785
= 1989 179
refl 1708
law 1991
subst 1990 1707 5 1959 1992
addS 5 0
law 1994
subst 1988 1708 6 1993 1995
refl 1702
law 1997
subst 1987 1702 6 1996 1998
subst 1984 1702 1673 1985 1999
refl 7
law 2001
subst 1983 6 1673 2000 2002
subst 1956 1734 1964 1982 2003
subst 1965 7 1964 2004 2002
+ 5 202
+ 17 1673
= 2007 1
+ 17 202
= 2009 1978
+ 107 8
+ 5 108
= 2011 2012
all 2013
spec 34 5 462
spec 2014 51 2015
spec 2010 1 2016
subst 2008 1735 1964 1976 2017
= 1953 25
refl 1939
law 2020
subst 2019 179 202 1721 2021
subst 1954 2006 1964 2018 2022
subst 1954 1964 7 2005 2023
subst 1954 7 1707 1963 2024
mp 1940 1952 2025
mp 1890 1938 2026
mp 89 462 2027
intro 2028
gen 2029
mp 165 462 2030
intro 2031
dne 2032
intro 2033
gen 2034
mp 168 1936 2035
intro 2036
spec 996 1 462
+ 239 5
= 2039 179
= 1 130
refl 25
law 2042
subst 2041 25 5 462 2043
subst 337 5 25 2044 1664
= 2039 1
+ 51 42
s 25
s 130
= 1 2049
= 2049 1
+ 42 51
+ 5 107
+ 2053 51
= 2054 1
+ 1 1966
= 2006 1735
spec 34 1 462
spec 33 51 2058
spec 2057 17 2059
+ 1 1986
+ 5 1744
= 2062 8
= 108 1666
spec 15 17 462
spec 2064 51 2065
refl 2061
law 2067
subst 2063 1986 1966 2066 2068
+ 2053 1
= 2070 2012
spec 23 1 462
spec 22 17 2072
spec 2071 51 2073
subst 2055 2061 2056 2069 2074
subst 2055 2056 2047 2060 2075
s 42
= 1 2054
+ 42 0
s 2079
+ 2053 0
s 2081
= 2082 179
add0 42
law 2084
refl 2080
law 2086
subst 2083 2079 42 2085 2087
addS 42 0
law 2089
subst 2055 2080 2077 2088 2090
refl 2052
law 2092
subst 2078 2052 2077 2091 2093
= 2049 179
spec 2064 1 2065
refl 2048
law 2097
subst 2095 25 42 2096 2098
subst 2051 2077 2052 2094 2099
subst 2051 2052 2047 2076 2100
subst 2050 2048 2047 2101 2098
+ 1727 5
= 2103 1
+ 51 130
= 2105 202
refl 1978
law 2107
subst 2106 25 42 2096 2108
= 1728 1676
spec 1737 17 1738
spec 2110 1 2111
subst 2104 1978 2047 2109 2112
= 2039 13
= 239 1
= 1 1744
= 1744 1
= 1750 179
refl 1989
law 2119
subst 2118 1785 17 1787 2120
addS 17 0
law 2122
subst 2117 1989 154 2121 2123
refl 1986
law 2125
subst 2116 1986 154 2124 2126
subst 2115 1986 1966 2066 2127
refl 155
law 2129
subst 2114 154 1966 2128 2130
subst 2046 1977 2047 2113 2131
subst 2046 2047 2048 2102 2132
subst 2040 25 5 2045 2133
mp 156 2038 2134
intro 2135
mp 998 462 2136
intro 2137
gen 2138
mp 102 462 2139
intro 2140
dne 2141
intro 2142
gen 2143
gen 2144
mp 162 2037 2145
intro 2146
* 218 107
+ 2148 1
= 2149 141
imp 2150 89
all 2151
imp 2152 89
* 432 122
+ 2154 1
= 2155 2148
imp 2156 89
all 2157
imp 2158 89
* 5 107
+ 2160 495
+ 2148 2161
= 2162 141
spec 2157 2161 462
* 17 122
+ 2165 64
+ 2154 2166
= 2167 1165
+ 218 5
+ 432 17
= 1 2170
refl 2169
law 2172
subst 2171 2169 122 462 2173
subst 444 122 2169 2174 1132
* 2170 5
+ 2165 2176
+ 2154 2177
* 2170 1
= 2178 2179
= 1 1677
refl 108
law 2182
subst 2181 108 17 462 2183
subst 298 17 108 2184 1660
= 2178 1
* 107 218
+ 2160 2187
+ 1194 2188
+ 64 2189
* 2169 108
* 2170 1677
= 1 2192
= 2192 1
+ 5 218
* 2195 1666
+ 17 432
+ 5 122
* 2197 2198
= 2199 1
+ 64 2160
+ 1194 2187
+ 2201 2202
* 5 17
+ 2204 2165
* 5 432
* 122 432
+ 2206 2207
+ 2205 2208
= 2209 1
+ 2160 2202
+ 64 2211
+ 2165 2208
+ 2204 2213
+ 2204 1
= 2214 2215
+ 2206 1
+ 2165 2217
+ 2165 1
+ 2206 2219
= 2218 2220
+ 2187 8
+ 2187 1
+ 5 2223
= 2222 2224
all 2225
spec 34 2160 462
spec 2226 1194 2227
spec 2221 2187 2228
refl 2212
law 2230
subst 2216 2211 2189 2229 2231
+ 2205 1
+ 2204 2219
= 2233 2234
* 17 107
+ 2236 5
+ 2237 1
+ 2236 8
= 2238 2239
all 2240
spec 23 64 462
spec 2241 2160 2242
spec 2235 2202 2243
subst 2210 2212 2190 2232 2244
* 5 1666
* 218 1666
+ 2246 2247
* 17 2198
* 432 2198
+ 2249 2250
= 2251 1
+ 2201 2247
+ 2205 2250
= 2254 2233
= 2250 1
+ 535 2148
+ 737 2154
= 2258 1
+ 1194 2148
+ 2206 2154
= 2261 2217
* 432 1
* 1 432
= 2263 2264
spec 66 218 462
spec 2265 107 2266
refl 2260
law 2268
subst 2262 2148 2187 2267 2269
+ 1 2154
= 2258 2271
spec 2265 1 2266
refl 2257
law 2274
subst 2272 535 1194 2273 2275
subst 2259 2260 2202 2270 2276
* 432 8
+ 737 2263
= 2278 2279
* 552 8
* 552 1
+ 765 2282
= 2281 2283
all 2284
spec 74 218 462
spec 2285 1 2286
spec 2280 107 2287
subst 2256 2257 2202 2277 2288
refl 2253
law 2290
subst 2255 2247 2202 2289 2291
+ 1 2250
= 2251 2293
= 2249 1
+ 59 2160
+ 69 2165
+ 1 2165
= 2297 2298
= 70 635
spec 66 5 462
spec 2300 1 2301
refl 2296
law 2303
subst 2299 59 64 2302 2304
* 107 8
+ 143 304
= 2306 2307
all 2308
spec 74 5 462
spec 2309 1 2310
spec 72 107 2311
subst 2295 2296 2201 2305 2312
refl 2248
law 2314
subst 2294 2246 2201 2313 2315
subst 2252 2253 2203 2292 2316
* 2197 1
+ 70 2263
= 2318 2319
* 130 1
+ 304 59
= 2321 2322
all 2323
spec 80 5 462
spec 2324 218 2325
spec 2320 1666 2326
subst 2200 2248 2203 2317 2327
subst 2200 2203 2190 2245 2328
* 2195 108
* 2197 1677
= 2331 2318
refl 2330
law 2333
subst 2332 108 1666 1682 2334
* 1 1677
= 2192 2336
+ 1 432
= 981 2338
spec 15 218 462
spec 2339 5 2340
refl 2191
law 2342
subst 2337 2169 2195 2341 2343
subst 2194 2330 2196 2335 2344
subst 2194 2196 2190 2329 2345
subst 2193 2191 2190 2346 2343
+ 1194 2160
+ 64 2348
+ 2187 2349
+ 2206 2165
+ 2204 2351
+ 2207 2352
= 2353 1
+ 2187 2348
+ 64 2355
+ 2207 2351
+ 2204 2357
= 2358 2215
= 2357 1
+ 2187 2160
+ 1194 2361
+ 2207 2165
+ 2206 2363
= 2364 2217
+ 2207 1
+ 1 2207
= 2366 2367
spec 15 2187 462
spec 2368 2160 2369
refl 2362
law 2371
subst 2365 2361 2188 2370 2372
+ 2207 2217
+ 2206 2366
= 2374 2375
* 218 552
+ 2377 8
+ 2377 1
+ 5 2379
= 2378 2380
all 2381
spec 34 2187 462
spec 2382 1194 2383
spec 2376 2160 2384
subst 2360 2362 2189 2373 2385
refl 2356
law 2387
subst 2359 2355 2189 2386 2388
+ 2207 2215
+ 2204 2366
= 2390 2391
spec 2382 64 2383
spec 2392 2348 2393
subst 2354 2356 2190 2389 2394
* 2169 1
+ 2160 2396
+ 2187 2397
+ 2207 2177
= 2399 2366
= 2177 1
+ 64 1194
+ 2160 2402
+ 2204 2206
+ 2165 2404
= 2405 1
+ 2160 1194
+ 64 2407
+ 2165 2206
+ 2204 2409
= 2410 2215
= 2219 2298
spec 15 2160 462
spec 2412 1194 2413
refl 2408
law 2415
subst 2411 2407 2348 2414 2416
+ 2165 2215
= 2418 2234
spec 2226 64 2227
spec 2419 1194 2420
subst 2406 2408 2349 2417 2421
= 2177 2219
= 2176 1
* 2195 1
* 2197 5
= 2426 1
+ 59 535
+ 69 737
= 2429 1
+ 64 535
+ 2204 737
= 2432 2215
refl 2431
law 2434
subst 2433 535 1194 2273 2435
+ 1 737
= 2429 2437
refl 2428
law 2439
subst 2438 59 64 2302 2440
subst 2430 2431 2402 2436 2441
spec 2320 1 2326
subst 2427 2428 2402 2442 2443
= 2176 64
refl 2396
law 2446
subst 2445 2169 2195 2341 2447
subst 2424 2425 2402 2444 2448
refl 2397
law 2450
subst 2423 2396 2402 2449 2451
subst 2401 2403 2349 2422 2452
refl 2398
law 2454
subst 2400 2397 2349 2453 2455
+ 1 2177
= 2178 2457
+ 2148 2397
refl 2459
law 2460
subst 2458 2148 2187 2267 2461
subst 2186 2398 2350 2456 2462
subst 2186 2350 2190 2395 2463
subst 2186 2190 2191 2347 2464
subst 2180 108 17 2185 2465
subst 2168 2169 122 2175 2466
mp 2163 2164 2467
intro 2468
mp 2159 462 2469
intro 2470
gen 2471
mp 111 462 2472
intro 2473
dne 2474
mp 2153 462 2475
intro 2476
gen 2477
mp 126 462 2478
intro 2479
dne 2480
intro 2481
intro 2482
gen 2483
gen 2484
gen 2485
gen 2486
mp 153 2147 2487
intro 2488
+ 218 107
+ 2490 1
= 2491 128
imp 2492 89
all 2493
imp 2494 89
+ 432 122
+ 2496 1
= 2497 2490
imp 2498 89
all 2499
imp 2500 89
+ 2490 8
= 2502 128
spec 2499 8 462
+ 2496 18
= 2505 1666
+ 2170 1
= 2505 2507
= 2505 1
+ 107 218
+ 5 2510
+ 1 2511
+ 2169 108
+ 2170 1677
= 1 2514
= 2514 1
+ 2195 1666
+ 2197 2198
= 2518 1
+ 1 2510
+ 5 2520
spec 2014 1 2015
spec 32 2510 2522
+ 218 1666
+ 5 2524
+ 432 2198
+ 17 2526
= 2527 25
= 2526 1
+ 1 2490
+ 5 2496
= 2531 8
spec 2339 107 2340
refl 2530
law 2534
subst 2532 2490 2510 2533 2535
+ 432 8
+ 5 981
= 2537 2538
+ 552 8
+ 552 1
+ 5 2541
= 2540 2542
all 2543
spec 34 218 462
spec 2544 1 2545
spec 2539 107 2546
subst 2529 2530 2520 2536 2547
refl 2525
law 2549
subst 2528 2524 2520 2548 2550
+ 2197 1
+ 17 981
= 2552 2553
+ 130 1
= 2555 2011
all 2556
spec 23 5 462
spec 2557 218 2558
spec 2554 1666 2559
subst 2519 2525 2521 2551 2560
subst 2519 2521 2512 2523 2561
+ 2195 108
+ 2197 1677
= 2564 2552
refl 2563
law 2566
subst 2565 108 1666 1682 2567
+ 1 1677
= 2514 2569
refl 2513
law 2571
subst 2570 2169 2195 2341 2572
subst 2516 2563 2517 2568 2573
subst 2516 2517 2512 2562 2574
subst 2515 2513 2512 2575 2572
+ 2510 13
+ 122 432
+ 5 17
+ 2578 2579
= 2580 1
+ 1 2195
+ 107 2582
+ 5 2197
+ 122 2584
= 2585 1
+ 107 2195
+ 1 2587
+ 122 2197
+ 5 2589
= 2590 8
+ 122 25
+ 17 123
= 2592 2593
spec 1692 5 1693
spec 2594 218 2595
refl 2588
law 2597
subst 2591 2587 2511 2596 2598
+ 122 8
+ 5 123
= 2600 2601
spec 1692 1 1693
spec 2602 2195 2603
subst 2586 2588 2512 2599 2604
+ 218 13
+ 107 2606
+ 432 2579
+ 122 2608
= 2609 123
= 2608 1
+ 1 2169
+ 5 2170
= 2613 8
refl 2612
law 2615
subst 2614 2169 2195 2341 2616
spec 2539 5 2546
subst 2611 2612 2582 2617 2618
refl 2607
law 2620
subst 2610 2606 2582 2619 2621
+ 2578 1
+ 122 981
= 2623 2624
+ 2169 1
= 2626 1689
all 2627
spec 23 107 462
spec 2628 218 2629
spec 2625 13 2630
subst 2581 2607 2583 2622 2631
subst 2581 2583 2512 2605 2632
+ 2510 8
+ 2578 18
= 2635 2623
refl 2634
law 2637
subst 2636 8 13 1973 2638
+ 1 18
= 2505 2640
refl 2502
law 2642
subst 2641 2490 2510 2533 2643
subst 2509 2634 2577 2639 2644
subst 2509 2577 2512 2633 2645
subst 2509 2512 2513 2576 2646
subst 2508 108 17 2185 2647
subst 2506 2169 122 2175 2648
mp 2503 2504 2649
intro 2650
mp 2501 462 2651
intro 2652
gen 2653
mp 111 462 2654
intro 2655
dne 2656
mp 2495 462 2657
intro 2658
gen 2659
mp 126 462 2660
intro 2661
dne 2662
intro 2663
intro 2664
gen 2665
gen 2666
gen 2667
gen 2668
mp 140 2489 2669
intro 2670
= 123 17
imp 2672 89
all 2673
imp 2674 89
= 2600 17
spec 978 8 462
+ 218 18
= 2678 1
= 2678 13
+ 218 17
= 1 2681
refl 1677
law 2683
subst 2682 1677 107 462 2684
refl 107
law 2686
subst 413 107 1677 2685 2687
+ 1 2198
+ 1677 1
+ 2681 5
= 1 2691
= 2691 1
+ 2198 1
+ 17 218
+ 2695 5
= 2696 1
+ 5 1118
spec 32 122 2522
+ 17 2169
= 2700 25
= 976 1121
spec 15 122 462
spec 2702 1 2703
refl 2601
law 2705
subst 2701 123 1118 2704 2706
+ 2695 1
+ 17 976
= 2708 2709
spec 2557 122 2558
spec 2710 1 2711
subst 2697 2601 2698 2707 2712
subst 2697 2698 2689 2699 2713
= 2691 13
spec 2702 5 2703
refl 2690
law 2717
subst 2715 1677 2198 2716 2718
subst 2693 2694 2689 2714 2719
subst 2692 2690 2689 2720 2718
+ 122 13
+ 218 2579
= 2723 1
+ 5 2681
= 2725 8
refl 2569
law 2727
subst 2726 1677 2198 2716 2728
all 2539
spec 34 122 462
spec 2730 1 2731
spec 1691 5 2732
subst 2724 2569 2689 2729 2733
= 2678 976
refl 2600
law 2736
subst 2735 8 13 1973 2737
subst 2679 2722 2689 2734 2738
subst 2679 2689 2690 2721 2739
subst 2680 1677 107 2688 2740
subst 2679 108 17 2185 2741
mp 2676 2677 2742
intro 2743
mp 980 462 2744
intro 2745
gen 2746
mp 111 462 2747
intro 2748
dne 2749
mp 2675 462 2750
intro 2751
gen 2752
mp 111 462 2753
intro 2754
dne 2755
intro 2756
intro 2757
gen 2758
gen 2759
gen 2760
mp 121 2671 2761
intro 2762
= 1707 1
spec 101 0 462
= 1785 1
subst 2766 5 1 462 1959
mp 2764 2765 2767
intro 2768
intro 2769
gen 2770
gen 2771
mp 106 2763 2772
intro 2773
spec 95 1 462
mp 3 2775 630
intro 2776
gen 2777
mp 98 2774 2778
intro 2779
= 1705 1
spec 90 0 462
mp 2781 2782 1711
intro 2783
gen 2784
mp 93 2780 2785
intro 2786
* 69 179
* 5 179
* 17 2789
= 2788 2790
imp 84 2791
all 2792
* 59 0
* 1 0
* 5 2795
= 2794 2796
ind 84
* 69 0
= 2799 1
* 5 0
* 17 0
= 2802 70
= 1 2801
mul0 1
law 2805
refl 2795
law 2807
subst 2804 2795 0 2806 2808
refl 2801
law 2810
subst 2803 0 2795 2809 2811
= 1 2802
mul0 5
law 2814
subst 2813 2801 0 2815 2811
subst 596 2801 2796 2812 2816
mul0 59
law 2818
subst 2800 0 2796 2817 2819
mp 2797 2798 2820
* 285 6
= 2822 1
+ 82 69
* 285 5
+ 2825 285
= 2826 1
+ 83 69
* 107 69
+ 2829 285
= 2830 1
+ 59 5
* 17 2832
+ 69 17
* 107 2834
= 2835 304
* 17 6
= 1 2837
mulS 5 1
law 2839
refl 2789
law 2841
subst 2838 2789 2832 2840 2842
refl 2833
law 2844
subst 2836 2832 2789 2843 2845
= 1 2835
* 107 317
+ 2829 304
= 2848 2849
* 122 8
+ 255 495
= 2851 2852
all 2853
spec 74 17 462
spec 2854 59 2855
spec 2850 5 2856
subst 2847 2833 2828 2857 2845
subst 2831 2833 2790 2846 2858
+ 1 285
= 2826 2860
refl 2824
law 2862
subst 2861 82 83 462 2863
subst 2827 2828 2790 2859 2864
mulS 69 1
law 2866
subst 2823 2824 2790 2865 2867
intro 2868
gen 2869
mp 2793 2821 2870
gen 2871
gen 2872
mp 87 2787 2873
intro 2874
+ 107 17
* 2876 5
= 2877 1
* 1 18
* 5 2876
= 2880 1
+ 635 64
+ 2160 2204
= 2883 1
+ 70 64
+ 143 2204
+ 143 1
= 2886 2887
spec 66 1 462
spec 65 5 2889
refl 2885
law 2891
subst 2888 64 59 2890 2892
+ 1 2204
= 2883 2894
spec 65 17 2889
refl 2882
law 2897
subst 2895 635 70 2896 2898
subst 2884 2885 77 2893 2899
* 5 108
+ 2160 59
= 2901 2902
spec 74 1 462
spec 73 17 2904
spec 2903 5 2905
subst 2881 2882 77 2900 2906
* 2876 1
* 1 2876
= 2908 2909
spec 66 18 462
spec 2910 1 2911
subst 2878 2879 77 2907 2912
gen 2913
gen 2914
gen 2915
mp 81 2875 2916
intro 2917
* 17 1939
* 17 179
+ 69 2920
= 2919 2921
imp 72 2922
all 2923
* 5 1705
+ 59 2801
= 2925 2926
ind 72
* 17 1707
= 2929 1
= 69 1
+ 59 0
+ 69 0
= 2933 317
refl 2932
law 2935
subst 2934 0 2801 2816 2936
= 1 2933
add0 59
law 2939
subst 2938 2932 59 2940 2936
subst 2931 2932 2926 2937 2941
= 2929 70
refl 2925
law 2944
subst 2943 1705 1 1711 2945
subst 2930 59 2926 2942 2946
mp 2927 2928 2947
* 107 1953
= 2949 1
* 17 9
s 18
* 107 2952
= 2953 1
+ 68 17
* 107 18
+ 2956 107
= 2957 1
+ 71 17
+ 285 143
+ 2960 107
= 2961 1
+ 70 17
+ 69 2963
+ 143 107
+ 285 2965
= 2966 286
* 107 6
= 1 2968
mulS 17 1
law 2970
refl 2920
law 2972
subst 2969 2920 2963 2971 2973
refl 2964
law 2975
subst 2967 2963 2920 2974 2976
+ 2960 1
+ 285 2887
= 2978 2979
+ 698 1
+ 245 8
= 2981 2982
all 2983
spec 23 69 462
spec 2984 70 2985
spec 2980 17 2986
subst 2962 2964 2921 2977 2987
= 2957 1666
refl 2955
law 2990
subst 2989 68 71 462 2991
subst 2958 2959 2921 2988 2992
mulS 17 8
law 2994
subst 2954 2955 2921 2993 2995
= 2949 304
addS 5 1
law 2998
refl 2919
law 3000
subst 2997 1939 9 2999 3001
subst 2950 2951 2921 2996 3002
intro 3003
gen 3004
mp 2924 2948 3005
gen 3006
gen 3007
mp 75 2918 3008
intro 3009
* 179 5
= 2789 3011
imp 65 3012
all 3013
= 2795 48
ind 65
= 2801 1
= 1 633
spec 49 1 462
refl 48
law 3020
subst 3018 48 0 3019 3021
subst 3017 0 48 3022 2806
mp 3015 3016 3023
= 2837 1
= 2834 1
+ 64 5
* 6 17
= 1 3028
spec 62 1 462
spec 61 5 3030
refl 3011
law 3032
subst 3029 3011 3027 3031 3033
= 2834 42
refl 2832
law 3036
subst 3035 59 64 462 3037
subst 3026 3027 3011 3034 3038
subst 3025 2832 3011 3039 2840
intro 3040
gen 3041
mp 3014 3024 3042
gen 3043
mp 67 3010 3044
intro 3045
* 6 179
+ 2789 179
= 3047 3048
imp 61 3049
all 3050
* 179 0
+ 2795 0
= 3052 3053
ind 61
* 6 0
= 3056 1
+ 2801 0
= 1 3058
add0 2795
law 3060
refl 3053
law 3062
subst 3059 3053 2795 3061 3063
subst 596 2795 3053 3064 2809
mul0 179
law 3066
subst 3057 0 3053 3065 3067
mp 3054 3055 3068
* 154 6
= 3070 1
+ 58 6
+ 1015 154
= 3073 1
+ 60 6
+ 69 5
+ 3076 154
= 3077 1
+ 60 5
s 3079
+ 3076 17
s 3081
= 3082 1
+ 2832 1
s 3084
+ 2834 5
s 3086
= 3087 1
+ 2832 179
+ 2834 6
= 3090 1941
refl 3089
law 3092
subst 3091 2832 2789 2843 3093
= 1 3090
addS 2832 1
law 3096
subst 3095 3089 3085 3097 3093
subst 3088 3089 3048 3094 3098
= 3082 179
+ 3076 1
+ 317 5
= 3101 3102
+ 621 1
+ 286 5
= 3104 3105
all 3106
spec 29 59 462
spec 3107 1 3108
spec 3103 5 3109
refl 3080
law 3111
subst 3100 3079 3084 3110 3112
subst 3083 3085 3048 3099 3113
addS 60 5
law 3115
subst 3078 3080 3048 3114 3116
= 3073 1945
refl 3072
law 3119
subst 3118 58 60 462 3120
subst 3074 3075 3048 3117 3121
mulS 6 1
law 3123
subst 3071 3072 3048 3122 3124
intro 3125
gen 3126
mp 3051 3069 3127
gen 3128
mp 63 3046 3129
intro 3130
* 51 179
= 3132 179
imp 56 3133
all 3134
* 51 0
= 3136 0
ind 56
mul0 51
law 3139
mp 3137 3138 3140
* 51 6
= 3142 1
+ 55 51
* 51 5
+ 3145 51
= 3146 1
+ 55 0
s 3148
+ 3145 0
s 3150
= 3151 1
s 55
s 3145
= 3154 179
refl 3153
law 3156
subst 3155 55 1 462 3157
= 3151 179
add0 55
law 3160
refl 3149
law 3162
subst 3159 3148 55 3161 3163
subst 3152 3153 179 3158 3164
addS 55 0
law 3166
subst 3147 3149 179 3165 3167
mulS 51 1
law 3169
subst 3143 3144 179 3168 3170
intro 3171
gen 3172
mp 3135 3141 3173
mp 57 3131 3174
intro 3175
* 5 51
= 3177 1
+ 2795 1
+ 2801 5
= 3180 1
= 3180 13
refl 3179
law 3183
subst 3182 2795 0 2806 3184
subst 3181 2 1 630 3185
mulS 1 0
law 3187
subst 3178 3179 1 3186 3188
gen 3189
mp 54 3176 3190
intro 3191
* 0 179
= 3193 0
imp 49 3194
all 3195
* 0 0
= 3197 0
ind 49
mul0 0
law 3200
mp 3198 3199 3201
* 0 6
= 3203 1
+ 48 0
+ 633 0
= 3206 1
add0 48
law 3208
subst 3207 48 0 462 3209
mulS 0 1
law 3211
subst 3204 3205 0 3210 3212
intro 3213
gen 3214
mp 3196 3202 3215
mp 50 3192 3216
intro 3217
= 108 25
= 107 17
imp 3219 3220
= 123 8
imp 3222 718
all 3223
spec 40 17 462
spec 3224 5 3225
spec 3221 1 3226
= 130 1
= 2053 1
spec 14 5 1700
subst 3229 13 8 3230 462
subst 3228 42 8 3231 2096
mp 36 3227 3232
intro 3233
gen 3234
gen 3235
gen 3236
mp 47 3218 3237
intro 3238
+ 17 179
= 3240 1939
imp 3241 37
imp 38 3242
all 3243
= 1707 1705
imp 3245 99
ind 38
subst 2766 1705 1 1711 462
subst 262 1707 1 3248 1962
intro 3249
mp 3246 3247 3250
= 2048 9
inj 25 8
law 3253
+ 107 6
= 3255 1
subst 3256 1939 9 2999 462
= 1 3255
addS 17 1
law 3259
refl 3240
law 3261
subst 3258 3240 2048 3260 3262
subst 2051 3240 9 3257 3263
mp 3252 3254 3264
mp 36 462 3265
intro 3266
intro 3267
gen 3268
mp 3244 3251 3269
gen 3270
gen 3271
mp 41 3239 3272
intro 3273
+ 107 18
= 3275 1
+ 2876 5
= 3277 1
+ 2579 1
+ 17 107
+ 3280 1
+ 17 108
= 3281 3282
spec 2557 17 2558
spec 3283 1 3284
= 3277 13
spec 2064 5 2065
refl 19
law 3288
subst 3286 18 2579 3287 3289
subst 3278 3279 31 3285 3290
= 1 3277
+ 2876 1
+ 107 25
= 3293 3294
= 2690 2600
all 3296
spec 23 17 462
spec 3297 5 3298
spec 3295 1 3299
subst 3292 19 20 3300 3289
subst 3276 19 31 3291 3301
gen 3302
gen 3303
gen 3304
mp 35 3274 3305
intro 3306
+ 17 13
+ 130 17
= 1 3309
spec 3297 1 3298
spec 2556 5 3311
refl 26
law 3313
subst 3310 26 3308 3312 3314
= 3275 108
refl 20
law 3317
subst 3316 8 13 1973 3318
subst 3276 3308 26 3315 3319
subst 3278 20 26 3320 3300
gen 3321
gen 3322
gen 3323
mp 30 3307 3324
intro 3325
+ 18 179
+ 17 1939
= 3327 3328
imp 21 3329
all 3330
+ 8 0
+ 5 1705
= 3332 3333
ind 21
+ 18 0
= 3336 1
= 18 25
= 1 1707
refl 1705
law 3340
subst 3339 1705 1 1711 3341
refl 8
law 3343
subst 3338 1 1705 3342 3344
add0 8
law 3346
subst 3337 8 3333 3345 3347
mp 3334 3335 3348
+ 2876 6
= 3350 1
s 19
s 3277
= 3353 1
s 20
s 3275
= 3356 1
+ 17 9
+ 107 2952
= 3359 108
= 1 1953
subst 3361 1939 9 2999 2021
refl 3358
law 3363
subst 3360 9 1939 3362 3364
= 1 3359
addS 17 8
law 3367
subst 3366 3358 3355 3368 3364
subst 3357 3358 3328 3365 3369
= 3353 179
refl 3352
law 3372
subst 3371 19 20 462 3373
subst 3354 3355 3328 3370 3374
addS 18 1
law 3376
subst 3351 3352 3328 3375 3377
intro 3378
gen 3379
mp 3331 3349 3380
gen 3381
gen 3382
mp 24 3326 3383
intro 3384
+ 179 5
= 1939 3386
imp 14 3387
all 3388
= 1705 2
ind 14
+ 0 5
= 1 3392
refl 2
law 3394
subst 3393 2 1 630 3395
subst 2764 1 2 3396 1711
mp 3390 3391 3397
= 2952 1
s 13
+ 6 17
= 1 3401
spec 11 1 462
spec 10 5 3403
refl 3386
law 3405
subst 3402 3386 3400 3404 3406
= 2952 179
refl 9
law 3409
subst 3408 8 13 462 3410
subst 3399 3400 3386 3407 3411
subst 1954 9 3386 3412 2999
intro 3413
gen 3414
mp 3389 3398 3415
gen 3416
mp 16 3385 3417
intro 3418
+ 6 179
s 1939
= 3420 3421
imp 10 3422
all 3423
+ 179 0
= 3425 1706
ind 10
+ 6 0
= 3428 1
subst 1892 1 1705 3342 1915
add0 179
law 3431
subst 3429 179 1706 3430 3432
mp 3426 3427 3433
+ 154 6
= 3435 1
s 7
s 1955
= 3438 1
s 9
s 2952
= 3441 179
refl 3440
law 3443
subst 3442 9 1939 3362 3444
= 3438 179
refl 3437
law 3447
subst 3446 7 9 462 3448
subst 3439 3440 3421 3445 3449
addS 6 1
law 3451
subst 3436 3437 3421 3450 3452
intro 3453
gen 3454
mp 3424 3434 3455
gen 3456
mp 12 3419 3457
intro 3458
+ 0 179
= 3460 179
imp 3 3461
all 3462
+ 0 0
= 3464 0
ind 3
add0 0
law 3467
mp 3465 3466 3468
+ 0 6
= 3470 1
s 2
s 3392
= 3473 179
refl 3472
law 3475
subst 3474 2 1 462 3476
addS 0 1
law 3478
subst 3471 3472 179 3477 3479
intro 3480
gen 3481
mp 3463 3469 3482
mp 4 3459 3483"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 2 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0))))) → ((((Nat.succ (Nat.succ 0)) * n1) + n2) = n0)))))) :=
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
