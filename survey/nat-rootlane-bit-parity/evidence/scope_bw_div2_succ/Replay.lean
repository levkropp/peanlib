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
v n2
= 4 0
imp 3 5
v n0
+ 1 7
= 8 2
bot
imp 9 10
all 11
imp 12 10
v n1
s 14
+ 15 7
= 16 2
imp 17 10
all 18
imp 19 10
v n3
* 2 21
+ 22 7
v n4
s 24
= 23 25
imp 26 10
imp 20 27
imp 28 10
imp 29 10
all 30
imp 31 10
imp 13 32
imp 33 10
imp 6 34
imp 35 10
= 14 0
imp 3 37
* 2 4
+ 39 7
= 40 24
imp 41 10
imp 20 42
imp 43 10
imp 44 10
all 45
imp 46 10
imp 13 47
imp 48 10
imp 38 49
imp 50 10
= 7 21
imp 3 52
* 2 7
+ 54 14
= 55 24
imp 56 10
all 57
imp 58 10
imp 59 10
imp 20 60
imp 61 10
imp 13 62
imp 63 10
imp 53 64
imp 65 10
+ 14 7
= 4 67
imp 66 68
imp 51 69
imp 36 70
all 71
all 72
all 73
all 74"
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 8 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 2 5
imp 85 80
all 86
imp 87 80
all 88
= 5 1
= 25 5
imp 91 80
all 92
imp 93 80
imp 90 94
all 95
all 96
v n3
+ 98 1
= 99 17
imp 100 80
all 101
imp 102 80
= 99 5
imp 104 80
all 105
imp 106 80
imp 94 107
imp 103 108
all 109
all 110
all 111
v n4
+ 113 1
= 114 98
imp 115 80
all 116
imp 117 80
+ 113 17
+ 119 1
+ 98 5
= 120 121
imp 122 80
all 123
imp 124 80
imp 94 125
imp 118 126
all 127
all 128
all 129
all 130
* 113 17
+ 132 1
* 98 5
= 133 134
imp 135 80
all 136
imp 137 80
imp 94 138
imp 118 139
all 140
all 141
all 142
all 143
+ 121 1
= 145 18
imp 146 80
all 147
imp 148 80
imp 149 103
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 80
all 157
imp 158 80
imp 94 159
all 160
all 161
= 7 5
imp 163 80
all 164
imp 165 80
imp 166 80
all 167
= 155 5
imp 169 80
all 170
imp 171 80
imp 90 80
imp 172 173
all 174
all 175
= 1 0
imp 177 80
s 1
= 5 179
imp 180 80
all 181
imp 182 80
imp 178 183
all 184
imp 94 80
= 8 17
imp 187 80
all 188
imp 189 80
imp 186 190
all 191
all 192
imp 173 172
imp 94 194
all 195
all 196
imp 190 90
imp 94 198
all 199
all 200
imp 159 94
all 202
all 203
+ 51 1
= 205 6
imp 206 80
all 207
imp 208 80
all 209
= 205 5
imp 211 80
all 212
imp 213 80
imp 214 183
all 215
= 7 17
imp 217 80
all 218
imp 219 80
imp 186 220
all 221
all 222
s 113
+ 224 1
v n5
s 226
= 225 227
imp 228 80
all 229
imp 230 80
* 224 5
+ 232 98
= 233 226
* 224 1
+ 235 17
= 236 226
imp 237 190
imp 234 238
imp 231 239
all 240
all 241
all 242
all 243
all 244
all 245
s 98
+ 247 1
= 248 226
imp 249 80
all 250
imp 251 80
* 113 98
+ 253 17
= 254 226
imp 255 80
imp 252 256
imp 257 80
= 7 226
imp 259 80
all 260
imp 261 80
* 113 5
+ 263 1
= 264 226
imp 265 80
imp 262 266
imp 267 80
= 98 5
= 17 1
imp 270 80
imp 269 271
imp 272 80
imp 268 273
imp 258 274
all 275
all 276
all 277
all 278
all 279
all 280
= 17 0
= 5 0
imp 282 283
= 205 98
imp 285 80
all 286
imp 287 80
= 7 113
imp 289 80
all 290
imp 291 80
* 98 17
+ 293 1
= 294 113
imp 295 80
imp 292 296
imp 297 80
imp 298 80
all 299
imp 300 80
imp 288 301
imp 302 80
imp 284 303
imp 304 80
imp 282 177
+ 134 1
= 307 113
imp 308 80
imp 292 309
imp 310 80
imp 311 80
all 312
imp 313 80
imp 288 314
imp 315 80
imp 306 316
imp 317 80
imp 318 90
imp 305 319
all 320
all 321
all 322
all 323
= 7 98
imp 325 80
all 326
imp 327 80
+ 66 1
= 329 98
imp 330 80
imp 328 331
imp 332 80
imp 333 305
all 334
all 335
all 336
all 337
= 1 98
imp 282 339
* 98 1
+ 341 5
= 342 113
imp 343 80
all 344
imp 345 80
imp 346 80
imp 328 347
imp 348 80
imp 288 349
imp 350 80
imp 340 351
imp 352 80
imp 353 333
imp 305 354
imp 288 355
all 356
all 357
all 358
all 359
imp 353 330
imp 305 361
all 362
all 363
all 364
all 365
= 17 8
hyp
= 1 51
= 98 1
= 154 25
= 1 5
refl 1
law 373
subst 372 1 51 368 374
= 154 1
+ 51 5
+ 5 51
+ 17 51
= 1 379
= 25 42
spec 15 5 368
spec 381 51 382
refl 378
law 384
subst 380 378 377 383 385
= 379 1
+ 5 0
s 388
+ 17 0
s 390
= 391 179
add0 5
law 393
refl 389
law 395
subst 392 388 5 394 396
addS 5 0
law 398
subst 387 389 6 397 399
subst 380 378 6 400 385
subst 376 378 377 383 401
subst 376 377 378 386 402
subst 371 51 1 375 403
s 51
= 405 0
= 6 0
imp 406 407
= 205 405
imp 409 80
all 410
imp 411 80
= 7 405
imp 413 80
all 414
imp 415 80
* 405 154
+ 417 1
= 418 224
imp 419 80
imp 416 420
imp 421 80
imp 422 80
all 423
imp 424 80
imp 412 425
imp 426 80
imp 408 427
imp 428 80
imp 406 282
* 405 98
+ 431 1
= 432 224
imp 433 80
imp 416 434
imp 435 80
imp 436 80
all 437
imp 438 80
imp 412 439
imp 440 80
imp 430 441
imp 442 80
= 98 0
imp 406 444
* 405 113
+ 446 1
= 447 227
imp 448 80
imp 416 449
imp 450 80
imp 451 80
all 452
imp 453 80
imp 412 454
imp 455 80
imp 445 456
imp 457 80
imp 406 177
* 405 5
+ 460 1
= 461 227
imp 462 80
imp 416 463
imp 464 80
imp 465 80
all 466
imp 467 80
imp 412 468
imp 469 80
imp 459 470
imp 471 80
imp 472 370
imp 458 473
imp 406 283
* 405 17
+ 476 1
v n6
s 478
= 477 479
imp 480 80
imp 416 481
imp 482 80
imp 483 80
all 484
imp 485 80
imp 412 486
imp 487 80
imp 475 488
imp 489 80
= 461 479
imp 491 80
imp 416 492
imp 493 80
imp 494 80
all 495
imp 496 80
imp 412 497
imp 498 80
imp 459 499
imp 500 80
imp 501 90
imp 490 502
all 503
v n7
s 505
= 294 506
imp 507 80
imp 292 508
imp 509 80
imp 510 80
all 511
imp 512 80
imp 288 513
imp 514 80
imp 284 515
imp 516 80
= 307 506
imp 518 80
imp 292 519
imp 520 80
imp 521 80
all 522
imp 523 80
imp 288 524
imp 525 80
imp 306 526
imp 527 80
imp 528 90
imp 517 529
all 530
all 531
spec 323 247 368
spec 532 405 533
spec 504 17 534
spec 474 6 535
mp 443 536 368
* 405 6
+ 538 0
= 539 247
imp 540 80
imp 412 541
imp 542 80
= 154 0
imp 406 544
* 405 247
+ 546 1
= 547 227
imp 548 80
imp 416 549
imp 550 80
imp 551 80
all 552
imp 553 80
imp 412 554
imp 555 80
imp 545 556
imp 557 80
imp 422 558
imp 465 490
all 560
= 329 479
imp 562 80
imp 328 563
imp 564 80
imp 565 517
all 566
all 567
spec 337 247 368
spec 568 405 569
spec 561 6 570
spec 559 0 571
spec 209 51 368
mp 412 368 573
+ 417 0
= 575 1
s 461
+ 476 5
s 578
= 579 179
imp 406 339
* 405 1
+ 582 5
= 583 113
imp 584 80
all 585
imp 586 80
imp 587 80
imp 416 588
imp 589 80
imp 412 590
imp 591 80
imp 581 592
imp 593 80
= 477 113
imp 595 80
imp 416 596
imp 597 80
imp 598 80
all 599
imp 600 80
imp 412 601
imp 602 80
imp 475 603
imp 604 80
= 432 226
imp 606 80
imp 416 607
imp 608 80
imp 609 80
all 610
imp 611 80
imp 412 612
imp 613 80
imp 430 614
imp 615 80
= 1 113
imp 406 617
= 583 226
imp 619 80
all 620
imp 621 80
imp 622 80
imp 416 623
imp 624 80
imp 412 625
imp 626 80
imp 618 627
imp 628 80
imp 629 595
imp 616 630
= 477 478
imp 632 80
imp 416 633
imp 634 80
imp 635 80
all 636
imp 637 80
imp 412 638
imp 639 80
imp 475 640
imp 641 80
= 1 226
imp 406 643
= 583 478
imp 645 80
all 646
imp 647 80
imp 648 80
imp 416 649
imp 650 80
imp 412 651
imp 652 80
imp 644 653
imp 654 80
= 461 226
imp 655 656
imp 642 657
all 658
= 294 505
imp 660 80
imp 292 661
imp 662 80
imp 663 80
all 664
imp 665 80
imp 288 666
imp 667 80
imp 284 668
imp 669 80
= 1 478
imp 282 671
= 342 505
imp 673 80
all 674
imp 675 80
imp 676 80
imp 328 677
imp 678 80
imp 288 679
imp 680 80
imp 672 681
imp 682 80
= 329 478
imp 683 684
imp 670 685
all 686
all 687
spec 365 98 368
spec 688 405 689
spec 659 5 690
spec 631 1 691
mp 605 692 368
mp 594 693 368
refl 577
law 695
subst 580 461 98 694 696
s 477
= 575 698
+ 5 5
+ 51 700
+ 51 701
+ 460 51
s 703
+ 476 51
s 705
= 1 706
= 706 1
+ 701 51
+ 17 17
+ 51 710
+ 711 51
= 712 1
+ 700 51
+ 51 714
+ 710 51
+ 51 716
= 717 205
= 716 1
+ 5 377
+ 17 205
+ 51 25
= 721 722
+ 98 8
+ 5 99
= 724 725
all 726
spec 34 5 368
spec 727 51 728
spec 723 5 729
+ 5 378
+ 17 379
= 732 25
refl 731
law 734
subst 733 378 377 383 735
+ 710 1
+ 17 25
= 737 738
= 145 724
all 740
spec 23 5 368
spec 741 5 742
spec 739 51 743
subst 719 731 720 736 744
subst 719 720 701 730 745
refl 715
law 747
subst 718 714 701 746 748
+ 711 1
+ 51 737
= 750 751
+ 377 1
+ 51 8
= 753 754
all 755
spec 23 51 368
spec 756 700 757
spec 752 51 758
subst 713 715 702 749 759
s 701
= 1 712
+ 701 0
s 763
+ 711 0
s 765
= 766 179
add0 701
law 768
refl 764
law 770
subst 767 763 701 769 771
addS 701 0
law 773
subst 713 764 761 772 774
refl 709
law 776
subst 762 709 761 775 777
= 706 179
= 705 1
+ 1 51
= 705 781
= 476 1
+ 51 51
* 784 5
* 784 17
= 786 1
* 51 5
+ 788 788
* 51 17
+ 790 790
= 791 1
+ 5 788
+ 17 790
= 794 25
spec 53 5 368
refl 793
law 797
subst 795 788 5 796 798
+ 1 790
= 791 800
refl 789
law 802
subst 801 788 5 796 803
subst 792 793 700 799 804
* 784 1
+ 52 52
= 806 807
* 377 1
+ 52 56
= 809 810
all 811
spec 77 51 368
spec 812 51 813
spec 808 5 814
subst 787 789 700 805 815
* 1 17
= 476 817
= 1 784
= 784 1
+ 51 0
s 821
= 822 179
add0 51
law 824
refl 822
law 826
subst 823 821 51 825 827
addS 51 0
law 829
subst 820 822 405 828 830
refl 784
law 832
subst 819 784 405 831 833
refl 460
law 835
subst 818 405 784 834 836
subst 783 785 700 816 837
refl 703
law 839
subst 782 460 700 838 840
subst 780 714 701 746 841
refl 704
law 843
subst 779 703 701 842 844
subst 708 761 709 778 845
subst 708 709 702 760 846
subst 707 704 702 847 844
+ 702 0
add0 702
law 850
+ 1 0
= 575 852
= 417 1
* 784 377
+ 51 17
* 784 856
= 857 1
+ 377 377
+ 856 856
= 860 1
+ 51 720
+ 17 856
+ 51 863
= 864 205
refl 862
law 866
subst 865 720 701 730 867
+ 856 1
= 869 722
spec 756 5 757
spec 870 377 871
subst 861 862 702 868 872
* 51 377
+ 874 874
* 51 856
+ 876 876
= 877 1
+ 377 874
+ 856 876
= 880 869
= 876 1
* 51 51
+ 883 788
+ 883 790
= 885 1
+ 51 788
+ 51 790
= 888 205
refl 887
law 890
subst 889 788 5 796 891
= 885 800
spec 53 51 368
refl 884
law 895
subst 893 883 51 894 896
subst 886 887 377 892 897
* 51 205
+ 883 52
= 899 900
* 51 8
+ 788 52
= 902 903
all 904
spec 71 51 368
spec 905 51 906
spec 901 5 907
subst 882 884 377 898 908
refl 879
law 910
subst 881 874 377 909 911
+ 1 876
= 877 913
refl 875
law 915
subst 914 874 377 909 916
subst 878 879 859 912 917
spec 808 377 814
subst 858 875 859 918 919
subst 858 859 702 873 920
* 784 6
* 784 154
= 923 806
refl 922
law 925
subst 924 6 377 402 926
* 1 154
= 417 928
refl 538
law 930
subst 929 405 784 834 931
subst 854 922 855 927 932
subst 854 855 702 921 933
refl 539
law 935
subst 853 538 702 934 936
subst 576 849 702 851 937
subst 576 702 704 848 938
subst 699 51 1 375 939
subst 576 577 247 697 940
mp 540 574 941
intro 942
mp 543 572 943
mp 429 537 944
subst 370 6 8 404 945
intro 946
= 8 51
imp 948 80
all 949
imp 950 80
spec 200 1 368
spec 199 51 952
spec 203 1 368
spec 202 51 954
mp 591 368 368
intro 956
intro 957
mp 593 368 958
intro 959
dne 960
mp 412 961 573
mp 416 368 368
intro 963
intro 964
mp 589 962 965
intro 966
dne 967
mp 416 955 968
mp 951 953 969
= 0 1
imp 971 80
imp 972 214
imp 88 973
spec 196 0 368
spec 974 1 975
spec 88 1 368
mp 88 976 977
refl 0
law 979
subst 177 0 1 368 980
mp 177 368 981
intro 982
mp 972 978 983
mp 214 970 984
mp 369 947 985
mp 367 368 986
intro 987
= 17 25
subst 372 1 0 368 374
= 1 390
refl 388
law 992
subst 991 388 5 394 993
subst 989 0 1 990 994
= 477 224
imp 996 80
imp 416 997
imp 998 80
imp 999 80
all 1000
imp 1001 80
imp 412 1002
imp 1003 80
imp 475 1004
imp 1005 80
spec 474 5 535
mp 443 1007 368
+ 405 1
= 1009 405
imp 1010 80
all 1011
imp 1012 80
= 703 247
imp 1014 80
imp 1013 1015
imp 1016 80
= 432 227
imp 1018 80
imp 416 1019
imp 1020 80
imp 1021 80
all 1022
imp 1023 80
imp 412 1024
imp 1025 80
imp 430 1026
imp 1027 80
imp 999 1028
spec 561 5 570
spec 1029 51 1030
spec 83 405 368
mp 1013 368 1032
= 705 698
+ 460 0
s 1035
+ 476 0
s 1037
= 1 1038
= 1038 1
s 700
= 1 716
+ 700 0
s 1043
+ 710 0
s 1045
= 1046 179
add0 700
law 1048
refl 1044
law 1050
subst 1047 1043 700 1049 1051
addS 700 0
law 1053
subst 719 1044 1041 1052 1054
refl 714
law 1056
subst 1042 714 1041 1055 1057
= 1038 179
= 1037 1
= 1037 852
refl 1035
law 1062
subst 1061 460 700 838 1063
subst 1060 1043 700 1049 1064
refl 1036
law 1066
subst 1059 1035 700 1065 1067
subst 1040 1041 714 1058 1068
subst 1040 714 701 746 1069
subst 1039 1036 701 1070 1067
subst 780 701 1036 1071 842
subst 1034 0 1 990 1072
subst 780 577 247 697 1073
mp 1014 1033 1074
intro 1075
mp 1017 1031 1076
mp 1006 1008 1077
subst 370 5 8 995 1078
mp 367 368 1079
intro 1080
mp 178 988 1081
intro 1082
dne 1083
intro 1084
intro 1085
intro 1086
gen 1087
gen 1088
gen 1089
gen 1090
intro 1091
imp 282 80
= 205 113
imp 1094 80
all 1095
imp 1096 80
imp 444 282
+ 253 1
= 1099 226
imp 1100 80
imp 262 1101
imp 1102 80
imp 1103 80
all 1104
imp 1105 80
imp 1097 1106
imp 1107 80
imp 1098 1108
imp 1109 80
imp 444 617
* 113 1
+ 1112 5
= 1113 226
imp 1114 80
all 1115
imp 1116 80
imp 1117 80
imp 292 1118
imp 1119 80
imp 1097 1120
imp 1121 80
imp 1111 1122
imp 1123 80
imp 1124 298
imp 1110 1125
imp 1097 1126
= 205 226
imp 1128 80
all 1129
imp 1130 80
= 113 0
imp 1132 283
= 7 478
imp 1134 80
all 1135
imp 1136 80
* 226 17
+ 1138 1
= 1139 478
imp 1140 80
imp 1137 1141
imp 1142 80
imp 1143 80
all 1144
imp 1145 80
imp 1131 1146
imp 1147 80
imp 1133 1148
imp 1149 80
imp 1132 643
* 226 1
+ 1152 5
= 1153 478
imp 1154 80
all 1155
imp 1156 80
imp 1157 80
imp 262 1158
imp 1159 80
imp 1131 1160
imp 1161 80
imp 1151 1162
imp 1163 80
imp 1164 268
imp 1150 1165
imp 1131 1166
all 1167
imp 684 80
imp 328 1169
imp 1170 80
imp 683 1171
imp 670 1172
imp 288 1173
all 1174
all 1175
spec 359 98 368
spec 1176 17 1177
spec 1168 5 1178
spec 1127 1 1179
= 0 17
imp 1181 80
= 2 98
imp 1183 80
all 1184
imp 1185 80
spec 974 17 975
spec 88 17 368
mp 1186 1187 1188
subst 177 0 17 368 980
mp 282 368 1190
intro 1191
mp 1182 1189 1192
mp 288 1180 1193
mp 305 1194 368
mp 353 1195 368
mp 330 368 368
intro 1197
intro 1198
mp 332 1196 1199
intro 1200
dne 1201
mp 330 368 1202
intro 1203
+ 293 5
= 1205 1
mp 340 368 368
intro 1207
intro 1208
mp 352 368 1209
intro 1210
dne 1211
mp 282 1212 368
spec 3 1 368
= 1205 13
= 293 1
* 0 5
spec 49 5 368
= 293 817
refl 66
law 1220
subst 1219 17 0 368 1221
subst 1216 1217 0 1218 1222
refl 329
law 1224
subst 1215 66 0 1223 1225
subst 1206 2 1 1214 1226
subst 1206 1 98 1213 1227
mp 330 368 1228
intro 1229
mp 1093 1204 1230
intro 1231
dne 1232
intro 1233
intro 1234
gen 1235
gen 1236
gen 1237
gen 1238
mp 366 1092 1239
intro 1240
mp 302 368 368
intro 1242
intro 1243
mp 304 368 1244
intro 1245
dne 1246
mp 288 1247 368
= 155 113
imp 1249 80
all 1250
imp 1251 80
= 1205 113
imp 1253 80
imp 1252 1254
imp 1255 80
+ 1112 17
= 1257 226
imp 1258 80
all 1259
imp 1260 80
imp 1261 80
imp 1252 1262
imp 1263 80
imp 252 1259
imp 1265 80
* 226 113
+ 1267 1
= 1268 478
imp 1269 80
imp 1137 1270
imp 1271 80
= 5 17
imp 1273 80
imp 370 1274
= 155 226
imp 1276 80
all 1277
imp 1278 80
+ 253 5
= 1280 226
imp 1281 80
imp 1279 1282
imp 1283 80
= 248 478
imp 1285 80
all 1286
imp 1287 80
+ 1267 17
= 1289 478
imp 1290 80
imp 1288 1291
imp 1292 80
* 226 5
+ 1294 1
= 1295 478
imp 1296 80
imp 1137 1297
imp 1298 80
= 113 5
imp 1300 271
imp 1301 80
imp 1299 1302
imp 1293 1303
= 225 505
imp 1305 80
all 1306
imp 1307 80
* 478 226
+ 1309 98
= 1310 505
imp 1311 80
imp 1308 1312
imp 1313 80
= 7 505
imp 1315 80
all 1316
imp 1317 80
* 478 5
+ 1319 1
= 1320 505
imp 1321 80
imp 1318 1322
imp 1323 80
= 226 5
imp 370 80
imp 1325 1326
imp 1327 80
imp 1324 1328
imp 1314 1329
all 1330
v n8
= 248 1332
imp 1333 80
all 1334
imp 1335 80
* 505 478
+ 1337 17
= 1338 1332
imp 1339 80
imp 1336 1340
imp 1341 80
= 7 1332
imp 1343 80
all 1344
imp 1345 80
* 505 5
+ 1347 1
= 1348 1332
imp 1349 80
imp 1346 1350
imp 1351 80
= 478 5
imp 1353 271
imp 1354 80
imp 1352 1355
imp 1342 1356
all 1357
all 1358
v n9
= 248 1360
imp 1361 80
all 1362
imp 1363 80
* 1332 98
+ 1365 17
= 1366 1360
imp 1367 80
imp 1364 1368
imp 1369 80
= 7 1360
imp 1371 80
all 1372
imp 1373 80
* 1332 5
+ 1375 1
= 1376 1360
imp 1377 80
imp 1374 1378
imp 1379 80
imp 1380 273
imp 1370 1381
all 1382
all 1383
all 1384
v n10
= 254 1386
imp 1387 80
imp 252 1388
imp 1389 80
= 264 1386
imp 1391 80
imp 262 1392
imp 1393 80
imp 1394 273
imp 1390 1395
all 1396
all 1397
all 1398
all 1399
spec 280 226 368
spec 1400 113 1401
spec 1385 98 1402
spec 1359 5 1403
spec 1331 1 1404
spec 1304 17 1405
mp 1284 1406 368
mp 1266 1407 368
mp 1273 368 368
intro 1409
intro 1410
mp 1275 1408 1411
intro 1412
dne 1413
subst 1272 5 17 1414 368
intro 1415
mp 252 368 368
mp 1258 1417 368
intro 1418
mp 1266 1416 1419
mp 258 368 1420
intro 1421
gen 1422
mp 1260 368 1423
intro 1424
dne 1425
intro 1426
mp 1261 368 368
intro 1428
intro 1429
mp 1263 368 1430
intro 1431
dne 1432
mp 1261 1427 1433
intro 1434
mp 1252 368 368
intro 1436
intro 1437
mp 1263 368 1438
intro 1439
dne 1440
mp 1252 1435 1441
intro 1442
= 5 113
imp 444 1444
imp 1097 1264
imp 1446 80
imp 1445 1447
mp 1446 368 368
intro 1449
intro 1450
mp 1448 368 1451
intro 1452
dne 1453
mp 1097 1454 368
mp 1264 1443 1455
intro 1456
mp 295 368 368
intro 1458
intro 1459
mp 297 368 1460
intro 1461
dne 1462
mp 295 1457 1463
intro 1464
mp 292 368 368
intro 1466
intro 1467
mp 297 368 1468
intro 1469
dne 1470
mp 292 1465 1471
intro 1472
mp 298 1473 368
mp 1256 368 1474
intro 1475
gen 1476
mp 300 1248 1477
intro 1478
dne 1479
intro 1480
intro 1481
intro 1482
gen 1483
gen 1484
gen 1485
gen 1486
mp 360 1241 1487
intro 1488
imp 214 972
spec 175 0 368
spec 1490 17 1491
= 205 154
imp 1493 80
all 1494
imp 1495 80
imp 172 214
imp 1496 1497
= 205 17
imp 1499 80
all 1500
imp 1501 80
imp 94 214
imp 1502 1503
all 1504
spec 111 51 368
spec 1505 179 1506
spec 1498 17 1507
imp 88 209
spec 161 0 368
spec 1509 1 1510
mp 88 1511 977
mp 209 1508 1512
mp 328 368 368
intro 1514
intro 1515
mp 332 368 1516
intro 1517
dne 1518
mp 328 1513 1519
mp 288 1492 1520
refl 17
law 1522
subst 339 17 0 368 1523
mp 1181 1521 1524
intro 1525
dne 1526
intro 1527
mp 284 368 1528
spec 299 1 368
mp 333 1530 368
intro 1531
intro 1532
mp 302 1529 1533
intro 1534
intro 1535
gen 1536
gen 1537
gen 1538
gen 1539
mp 338 1489 1540
intro 1541
mp 288 1247 1193
= 133 226
imp 1544 80
imp 262 1545
imp 1546 80
imp 1547 80
all 1548
imp 444 283
imp 1549 80
imp 1097 1551
imp 1552 80
imp 1550 1553
mp 1552 368 368
intro 1555
intro 1556
mp 1554 368 1557
intro 1558
dne 1559
= 0 98
imp 1561 80
= 2 113
imp 1563 80
all 1564
imp 1565 80
spec 974 98 975
spec 88 98 368
mp 1566 1567 1568
subst 177 0 98 368 980
mp 444 368 1570
intro 1571
mp 1562 1569 1572
mp 1097 1560 1573
= 98 17
imp 1575 173
* 226 98
+ 1577 1
= 1578 478
imp 1579 80
imp 1137 1580
imp 1581 80
= 113 98
imp 1583 271
imp 1584 80
imp 1582 1585
imp 1293 1586
spec 1331 17 1404
spec 1587 1 1588
mp 1284 1589 368
mp 1547 1590 368
mp 1575 368 368
intro 1592
intro 1593
mp 1576 1591 1594
intro 1595
dne 1596
intro 1597
mp 1544 368 368
intro 1599
intro 1600
mp 1546 368 1601
intro 1602
dne 1603
mp 1544 1598 1604
intro 1605
mp 262 368 368
intro 1607
intro 1608
mp 1546 368 1609
intro 1610
dne 1611
mp 262 1606 1612
intro 1613
mp 1547 1614 368
mp 1575 368 1615
intro 1616
gen 1617
mp 1549 1574 1618
intro 1619
dne 1620
intro 1621
mp 295 1622 1463
intro 1623
mp 292 1624 1471
intro 1625
mp 298 1626 368
mp 37 368 1627
intro 1628
gen 1629
mp 300 1543 1630
intro 1631
dne 1632
mp 90 368 1633
intro 1634
mp 306 368 368
intro 1636
intro 1637
mp 317 368 1638
intro 1639
dne 1640
mp 282 1641 368
subst 372 1 0 1642 374
mp 284 368 368
intro 1644
intro 1645
mp 304 368 1646
intro 1647
dne 1648
mp 282 1649 368
subst 270 0 1 1643 1650
mp 90 368 1651
intro 1652
mp 1093 1635 1653
intro 1654
dne 1655
intro 1656
intro 1657
gen 1658
gen 1659
gen 1660
gen 1661
mp 324 1542 1662
intro 1663
= 226 179
imp 1665 80
all 1666
spec 215 113 368
= 205 247
imp 1669 80
all 1670
imp 1671 80
= 205 224
imp 1673 80
all 1674
imp 1675 80
= 225 5
imp 1677 80
all 1678
imp 1679 80
imp 1680 214
imp 1676 1681
spec 1505 154 1506
spec 1682 113 1683
spec 1509 17 1510
mp 1186 1685 1188
mp 1672 1684 1686
intro 1417
intro 1688
mp 257 368 1689
intro 1690
dne 1691
mp 252 1687 1692
mp 1131 1668 1693
= 113 17
imp 269 80
imp 1695 1696
imp 1697 80
= 225 6
imp 1699 80
all 1700
imp 1701 80
* 179 113
+ 1703 98
= 1704 478
imp 1705 80
imp 1702 1706
imp 1707 80
* 179 17
+ 1709 5
= 1710 478
imp 1711 80
imp 159 1712
imp 1713 80
= 99 226
imp 1715 80
all 1716
imp 1717 80
+ 226 1
= 1719 98
imp 1720 80
all 1721
imp 1722 80
+ 478 1
= 1724 5
imp 1725 80
all 1726
imp 1727 80
= 8 478
imp 1729 80
all 1730
imp 1731 80
= 226 1
imp 1732 1733
imp 1728 1734
spec 200 113 368
spec 1735 17 1736
= 248 154
imp 1738 80
all 1739
imp 1740 80
* 6 98
+ 1742 17
= 1743 505
+ 55 113
= 1745 505
= 8 113
imp 1747 80
all 1748
imp 1749 80
imp 1746 1750
imp 1744 1751
imp 1741 1752
= 225 247
imp 1754 80
all 1755
imp 1756 80
* 154 5
+ 1758 98
= 1759 1332
* 154 1
+ 1761 226
= 1762 1332
imp 1763 190
imp 1760 1764
imp 1757 1765
all 1766
+ 227 1
= 1768 224
imp 1769 80
all 1770
imp 1771 80
* 247 5
+ 1773 113
= 1774 1360
* 247 1
+ 1776 17
= 1777 1360
imp 1778 190
imp 1775 1779
imp 1772 1780
all 1781
all 1782
= 233 1386
= 236 1386
imp 1785 190
imp 1784 1786
imp 231 1787
all 1788
all 1789
all 1790
v n11
= 233 1792
= 236 1792
imp 1794 190
imp 1793 1795
imp 231 1796
all 1797
all 1798
all 1799
all 1800
spec 245 478 368
spec 1801 1 1802
spec 1791 5 1803
spec 1783 98 1804
spec 1767 17 1805
spec 1753 113 1806
mp 159 1807 368
mp 1711 1808 368
mp 1705 1809 368
mp 1723 1737 1810
= 1768 154
imp 1812 80
all 1813
imp 1814 80
* 6 226
+ 1816 113
= 1817 505
+ 55 17
= 1819 505
imp 1820 1732
imp 1818 1821
imp 1815 1822
+ 479 1
= 1824 247
imp 1825 80
all 1826
imp 1827 80
+ 1758 226
= 1829 1332
+ 1761 98
= 1831 1332
imp 1832 190
imp 1830 1833
imp 1828 1834
all 1835
+ 506 1
= 1837 224
imp 1838 80
all 1839
imp 1840 80
+ 1773 478
= 1842 1360
imp 1843 1779
imp 1841 1844
all 1845
all 1846
spec 1791 98 1803
spec 1847 5 1848
spec 1836 113 1849
spec 1823 17 1850
mp 1702 1851 368
mp 1705 1852 368
mp 1711 1853 368
mp 1718 1811 1854
mp 1695 368 1855
+ 1703 5
= 1704 1857
+ 1 113
= 1859 42
imp 1860 1695
+ 1 226
= 1862 13
imp 1863 1325
all 1864
spec 46 98 368
spec 1865 5 1866
spec 1861 1703 1867
= 1817 1
= 505 1
= 1743 1819
refl 113
law 1872
subst 643 113 17 1855 1873
refl 1710
law 1875
subst 1871 17 113 1874 1876
= 1 1743
subst 1878 1710 478 368 1876
subst 1870 1710 1857 1877 1879
subst 1869 478 1857 1880 368
mp 1858 1868 1881
mp 269 1856 1882
intro 1883
intro 1884
mp 1711 368 368
intro 1886
intro 1887
mp 1713 368 1888
intro 1889
dne 1890
mp 1711 1885 1891
intro 1892
mp 159 368 368
intro 1894
intro 1895
mp 1713 368 1896
intro 1897
dne 1898
mp 159 1893 1899
intro 1900
= 248 5
imp 1902 80
all 1903
imp 1904 80
* 1 98
+ 1906 17
= 1907 505
imp 1908 80
imp 1905 1909
imp 1910 80
subst 1911 226 179 368 368
mp 1714 1901 1912
intro 1913
mp 1705 368 368
intro 1915
intro 1916
mp 1707 368 1917
intro 1918
dne 1919
mp 1705 1914 1920
intro 1921
mp 1702 368 368
intro 1923
intro 1924
mp 1707 368 1925
intro 1926
dne 1927
mp 1702 1922 1928
intro 1929
= 1768 5
imp 1931 80
all 1932
imp 1933 80
* 1 226
+ 1935 113
= 1936 505
imp 1937 80
imp 1934 1938
imp 1939 80
subst 1940 226 179 368 368
mp 1708 1930 1941
mp 1698 368 1942
intro 1943
gen 1944
mp 1667 1694 1945
intro 1946
dne 1947
intro 1948
intro 1949
gen 1950
gen 1951
gen 1952
gen 1953
gen 1954
gen 1955
mp 281 1664 1956
intro 1957
* 227 17
+ 1959 113
s 1960
+ 1961 1
= 1962 1960
imp 1963 80
all 1964
imp 1965 80
spec 167 233 368
* 227 5
+ 1968 98
+ 1969 1
= 1970 1960
imp 1971 80
all 1972
imp 1973 80
= 1962 1969
imp 1975 80
all 1976
imp 1977 80
* 479 98
+ 1979 226
s 1980
+ 1981 1
* 479 17
+ 1983 113
= 1982 1984
imp 1985 80
all 1986
imp 1987 80
+ 1984 1
= 1989 5
imp 1990 80
all 1991
imp 1992 80
= 1982 5
imp 1994 80
all 1995
imp 1996 80
imp 1993 1997
imp 1988 1998
* 506 113
+ 2000 478
s 2001
+ 2002 1
= 2003 17
imp 2004 80
all 2005
imp 2006 80
= 2003 5
imp 2008 80
all 2009
imp 2010 80
imp 94 2011
imp 2007 2012
all 2013
s 233
spec 111 2015 368
spec 2014 236 2016
spec 1999 233 2017
+ 1959 227
+ 2019 1
= 2020 1969
imp 2021 80
all 2022
imp 2023 80
= 1962 2019
imp 2025 80
all 2026
imp 2027 80
+ 1979 479
= 1982 2029
imp 2030 80
all 2031
imp 2032 80
+ 2029 1
= 2034 5
imp 2035 80
all 2036
imp 2037 80
imp 2038 1997
imp 2033 2039
+ 232 224
spec 2014 2041 2016
spec 2040 236 2042
+ 1959 224
+ 2044 1
= 2045 2019
imp 2046 80
all 2047
imp 2048 80
= 1962 2044
imp 2050 80
all 2051
imp 2052 80
+ 1979 227
= 1982 2054
imp 2055 80
all 2056
imp 2057 80
+ 2054 1
= 2059 5
imp 2060 80
all 2061
imp 2062 80
imp 2063 1997
imp 2058 2064
+ 232 247
spec 2014 2066 2016
spec 2065 2041 2067
= 2015 2066
= 1961 1
imp 2070 1997
spec 96 2015 368
spec 2071 2066 2072
= 1 2044
addS 232 98
law 2075
refl 2066
law 2077
subst 2074 2066 2015 2076 2078
mp 2069 2073 2079
mp 2053 2068 2080
+ 1959 1
= 2082 1959
imp 2083 80
all 2084
imp 2085 80
+ 1979 1
= 2087 1979
imp 2088 80
all 2089
imp 2090 80
+ 1979 5
= 2059 2092
imp 2093 80
all 2094
imp 2095 80
imp 1934 2096
imp 2091 2097
+ 2000 1
= 2099 2000
imp 2100 80
all 2101
imp 2102 80
+ 2000 17
+ 2104 1
+ 2000 5
= 2105 2106
imp 2107 80
all 2108
imp 2109 80
imp 94 2110
imp 2103 2111
all 2112
s 1332
* 2114 226
+ 2115 1
= 2116 98
imp 2117 80
all 2118
imp 2119 80
+ 2115 17
+ 2121 1
= 2122 121
imp 2123 80
all 2124
imp 2125 80
imp 94 2126
imp 2120 2127
all 2128
all 2129
spec 130 232 368
spec 2130 232 2131
spec 2113 247 2132
spec 2098 224 2133
spec 83 232 368
mp 2086 2134 2135
mp 231 2136 368
mp 2049 2081 2137
mp 2028 2043 2138
+ 1968 1
= 2140 1969
imp 2141 80
all 2142
imp 2143 80
= 2020 1968
imp 2145 80
all 2146
imp 2147 80
= 2034 1983
imp 2149 80
all 2150
imp 2151 80
+ 1983 1
= 2153 5
imp 2154 80
all 2155
imp 2156 80
imp 2157 2038
imp 2152 2158
+ 2000 506
+ 2160 1
= 2161 17
imp 2162 80
all 2163
imp 2164 80
= 2161 5
imp 2166 80
all 2167
imp 2168 80
imp 94 2169
imp 2165 2170
all 2171
spec 111 2041 368
spec 2172 235 2173
spec 2159 236 2174
* 227 154
+ 2176 1
= 2177 1968
imp 2178 80
all 2179
imp 2180 80
= 2020 2176
imp 2182 80
all 2183
imp 2184 80
* 479 247
= 2034 2186
imp 2187 80
all 2188
imp 2189 80
+ 2186 1
= 2191 5
imp 2192 80
all 2193
imp 2194 80
imp 2195 2038
imp 2190 2196
* 224 6
spec 2172 2198 2173
spec 2197 235 2199
= 2041 2198
= 2019 1
imp 2202 2038
spec 96 2041 368
spec 2203 2198 2204
= 1 2176
mulS 224 5
law 2207
refl 2198
law 2209
subst 2206 2198 2041 2208 2210
mp 2201 2205 2211
mp 2185 2200 2212
= 1768 227
imp 2214 80
all 2215
imp 2216 80
= 1824 479
imp 2218 80
all 2219
imp 2220 80
* 479 5
= 2191 2222
imp 2223 80
all 2224
imp 2225 80
imp 1905 2226
imp 2221 2227
= 1837 506
imp 2229 80
all 2230
imp 2231 80
* 506 17
+ 2233 1
* 506 5
= 2234 2235
imp 2236 80
all 2237
imp 2238 80
imp 94 2239
imp 2232 2240
all 2241
+ 2114 1
= 2243 98
imp 2244 80
all 2245
imp 2246 80
* 2114 17
+ 2248 1
= 2249 134
imp 2250 80
all 2251
imp 2252 80
imp 94 2253
imp 2247 2254
all 2255
all 2256
spec 143 224 368
spec 2257 224 2258
spec 2242 6 2259
spec 2228 1 2260
spec 83 224 368
mp 2217 2261 2262
mp 172 2263 368
mp 2181 2213 2264
mp 2148 2175 2265
= 236 236
spec 2142 17 368
refl 236
law 2269
mp 2267 2268 2270
intro 2271
mp 2144 2266 2272
mp 2024 2139 2273
mp 1978 2018 2274
= 236 233
= 1969 1
imp 2277 1993
spec 96 236 368
spec 2278 233 2279
= 1 1960
refl 233
law 2282
subst 2281 233 226 368 2283
subst 2277 226 233 2284 368
mp 2276 2280 2285
mp 1974 2275 2286
mp 1966 1967 2287
intro 2288
imp 190 80
spec 222 1 368
spec 221 5 2291
mp 2290 2292 368
mp 172 2289 2293
intro 2294
dne 2295
intro 2296
intro 2297
intro 2298
gen 2299
gen 2300
gen 2301
gen 2302
gen 2303
gen 2304
mp 246 1958 2305
intro 2306
imp 372 80
spec 196 1 368
spec 195 5 2309
imp 107 80
= 8 98
imp 2312 80
all 2313
imp 2314 80
imp 2311 2315
spec 192 5 368
spec 2316 1 2317
mp 186 2318 368
mp 190 2310 2319
imp 270 107
spec 96 5 368
spec 2321 1 2322
subst 372 1 5 368 374
mp 90 2323 2324
mp 94 368 2325
intro 2326
mp 2308 2320 2327
intro 2328
gen 2329
gen 2330
mp 223 2307 2331
intro 2332
spec 184 1 368
spec 1490 1 1491
mp 214 2335 368
mp 971 2336 990
intro 2337
mp 178 2334 2338
intro 2339
gen 2340
mp 216 2333 2341
intro 2342
gen 1512
mp 210 2343 2344
intro 2345
+ 379 1
= 2347 378
imp 2348 80
all 2349
imp 2350 80
+ 113 5
+ 2352 1
= 2353 18
imp 2354 80
all 2355
imp 2356 80
= 114 17
imp 2358 80
all 2359
imp 2360 80
imp 2357 2361
all 2362
spec 152 5 368
spec 2363 1 2364
spec 150 51 2365
= 155 378
imp 2367 80
all 2368
imp 2369 80
= 2347 154
imp 2371 80
all 2372
imp 2373 80
+ 98 51
+ 2375 1
= 2376 247
imp 2377 80
all 2378
imp 2379 80
= 2376 5
imp 2381 80
all 2382
imp 2383 80
imp 1905 2384
imp 2380 2385
+ 113 51
+ 2387 1
= 2388 17
imp 2389 80
all 2390
imp 2391 80
= 2388 5
imp 2393 80
all 2394
imp 2395 80
imp 94 2396
imp 2392 2397
all 2398
spec 111 378 368
spec 2399 6 2400
spec 2386 781 2401
= 378 6
imp 387 2384
spec 96 378 368
spec 2404 6 2405
= 1 154
refl 6
law 2408
subst 2407 6 377 402 2409
subst 387 377 6 2410 383
mp 2403 2406 2411
mp 2374 2402 2412
= 7 378
imp 2414 80
all 2415
imp 2416 80
imp 172 1905
imp 1741 2418
= 225 17
imp 2420 80
all 2421
imp 2422 80
imp 94 1680
imp 2423 2424
all 2425
spec 111 6 368
spec 2426 179 2427
spec 2419 781 2428
mp 159 2429 368
= 179 781
= 6 1
imp 2432 172
spec 96 179 368
spec 2433 781 2434
= 1 378
spec 15 1 368
spec 14 51 2437
refl 781
law 2439
subst 2436 781 205 2438 2440
= 378 1
s 852
= 389 179
add0 1
law 2445
refl 2443
law 2447
subst 2444 852 1 2446 2448
addS 1 0
law 2450
subst 2442 2443 179 2449 2451
subst 2436 781 179 2452 2440
subst 2432 781 205 2438 2453
subst 2432 205 781 2441 2454
mp 2431 2435 2455
mp 2417 2430 2456
mp 2370 2413 2457
mp 2351 2366 2458
intro 2459
gen 2460
gen 2461
mp 204 2346 2462
intro 2463
= 155 17
imp 2465 80
all 2466
imp 2467 80
spec 167 5 368
= 248 17
imp 2470 80
all 2471
imp 2472 80
imp 94 1905
imp 2473 2474
spec 2426 1 2427
spec 2475 5 2476
imp 271 1905
imp 107 2478
spec 196 5 368
spec 2479 1 2480
mp 94 2481 368
mp 173 2482 368
mp 172 2477 2483
mp 190 2484 368
mp 2468 2469 2485
intro 2486
dne 2487
intro 2488
intro 2489
gen 2490
gen 2491
mp 201 2464 2492
intro 2493
mp 178 2334 368
= 225 98
imp 2496 80
all 2497
imp 2498 80
spec 2497 1 368
+ 224 5
= 2501 1
= 1 119
refl 121
law 2504
subst 2503 121 17 368 2505
subst 339 17 121 2506 1523
= 2501 114
= 1 17
refl 5
law 2510
subst 2509 5 179 368 2511
+ 1 98
+ 51 2513
+ 98 179
+ 113 6
= 1 2516
= 2516 1
+ 98 205
+ 113 377
= 2520 1
+ 51 99
+ 51 2352
= 2523 205
= 114 1859
spec 15 98 368
spec 2525 1 2526
refl 2522
law 2528
subst 2524 99 2513 2527 2529
+ 113 205
+ 51 114
= 2531 2532
+ 226 8
+ 5 1719
= 2534 2535
all 2536
spec 34 98 368
spec 2537 51 2538
spec 2533 1 2539
subst 2521 2522 2514 2530 2540
= 2516 114
refl 2515
law 2543
subst 2542 179 205 2454 2544
subst 2518 2519 2514 2541 2545
subst 2517 2515 2514 2546 2544
+ 51 98
+ 2548 1
+ 51 113
+ 2550 5
= 2551 1
+ 2550 1
= 2553 2532
spec 756 98 757
spec 2554 1 2555
subst 2552 2522 2514 2530 2556
= 2501 13
= 224 1
spec 2525 51 2526
= 1 2387
= 2387 1
+ 98 0
s 2563
+ 113 0
s 2565
= 2566 179
add0 98
law 2568
refl 2564
law 2570
subst 2567 2563 98 2569 2571
addS 98 0
law 2573
subst 2562 2564 247 2572 2574
refl 2375
law 2576
subst 2561 2375 247 2575 2577
subst 2559 2375 2548 2560 2578
refl 248
law 2580
subst 2558 247 2548 2579 2581
subst 2502 2549 2514 2557 2582
subst 2502 2514 2515 2547 2583
subst 2508 179 5 2512 2584
subst 2502 121 17 2507 2585
mp 2470 2500 2586
intro 2587
mp 2499 368 2588
intro 2589
gen 2590
mp 182 2495 2591
intro 2592
dne 2593
mp 2473 368 2594
intro 2595
= 98 99
= 1 2563
add0 17
law 2599
refl 390
law 2601
subst 2598 390 17 2600 2602
subst 2597 0 1 990 2603
subst 370 25 5 368 2604
mp 37 368 2605
intro 2606
dne 2607
mp 2473 368 2608
intro 2609
mp 178 2596 2610
intro 2611
dne 2612
mp 2473 368 2613
intro 2614
gen 2615
mp 93 368 2616
intro 2617
dne 2618
intro 2619
intro 2620
gen 2621
gen 2622
mp 197 2494 2623
intro 2624
imp 172 80
= 8 154
imp 2627 80
all 2628
imp 2629 80
imp 2626 2630
all 2631
imp 192 2632
all 2633
imp 88 80
= 8 0
imp 2636 80
all 2637
imp 2638 80
imp 2635 2639
all 2640
ind 192
mp 88 368 977
intro 2643
dne 2644
intro 2645
gen 2646
mp 2641 2642 2647
= 25 247
imp 2649 80
all 2650
imp 2651 80
= 8 224
imp 2653 80
all 2654
imp 2655 80
spec 161 1 368
spec 160 17 2657
= 114 5
imp 2659 80
all 2660
imp 2661 80
imp 2662 80
imp 2663 1750
spec 2664 1 368
imp 2662 1702
spec 161 17 368
spec 2666 1 2667
mp 107 2668 368
subst 1680 179 5 2512 2669
mp 2473 368 2670
intro 2671
mp 2311 2665 2672
mp 2315 2658 2673
subst 2656 179 5 2512 2674
mp 2652 368 2675
intro 2676
gen 2677
mp 182 2495 2678
intro 2679
dne 2680
mp 2630 368 2681
intro 2682
= 8 247
imp 2684 80
all 2685
imp 2686 80
spec 88 6 368
subst 2687 0 1 990 2688
mp 2630 368 2689
intro 2690
mp 178 2683 2691
intro 2692
dne 2693
intro 2694
gen 2695
intro 2696
gen 2697
mp 2634 2648 2698
mp 193 2625 2699
intro 2700
= 179 0
imp 2702 80
= 6 179
imp 2704 80
all 2705
imp 2706 80
imp 2703 2707
imp 184 2708
all 2709
= 0 0
imp 2711 80
= 0 179
imp 2713 80
all 2714
imp 2715 80
imp 2712 2716
ind 184
mp 2711 368 980
intro 2719
dne 2720
intro 2721
mp 2717 2718 2722
= 179 179
spec 2705 1 368
refl 179
law 2726
mp 2724 2725 2727
intro 2728
intro 2729
intro 2730
gen 2731
mp 2710 2723 2732
mp 185 2701 2733
intro 2734
mp 172 2477 368
spec 96 1 368
spec 95 5 2737
subst 2509 5 1 368 2511
mp 372 2738 2739
mp 190 2736 2740
mp 2468 2469 2741
intro 2742
intro 2743
gen 2744
gen 2745
mp 176 2735 2746
intro 2747
nz 1
law 2749
+ 5 179
= 2751 388
+ 1 6
= 2753 852
imp 2754 407
+ 1 154
= 2756 13
= 154 5
imp 2757 2758
all 2759
spec 46 179 368
spec 2760 0 2761
spec 2755 5 2762
+ 17 6
= 2764 1
+ 154 5
= 2766 1
subst 2767 5 388 994 368
+ 51 13
= 1 2766
+ 856 5
= 2771 1
+ 51 18
= 2773 205
spec 381 1 382
refl 754
law 2776
subst 2774 8 13 2775 2777
spec 870 1 871
subst 2772 754 2769 2778 2779
= 2766 13
refl 7
law 2782
subst 2781 6 377 402 2783
subst 2767 753 2769 2780 2784
subst 2770 7 2769 2785 2783
+ 5 205
+ 17 377
= 2788 1
spec 723 1 729
subst 2789 754 2769 2778 2790
= 2764 25
refl 2751
law 2793
subst 2792 179 205 2454 2794
subst 2765 2787 2769 2791 2795
subst 2765 2769 7 2786 2796
subst 2765 7 388 2768 2797
mp 2752 2763 2798
mp 2702 2750 2799
mp 80 368 2800
intro 2801
gen 2802
mp 165 368 2803
intro 2804
dne 2805
intro 2806
gen 2807
mp 168 2748 2808
intro 2809
spec 1739 1 368
+ 247 5
= 2812 179
= 1 121
refl 25
law 2815
subst 2814 25 5 368 2816
subst 2509 5 25 2817 2511
= 2812 1
+ 51 42
s 25
s 121
= 1 2822
= 2822 1
+ 42 51
+ 5 98
+ 2826 51
= 2827 1
+ 1 856
= 2787 754
spec 34 1 368
spec 33 51 2831
spec 2830 17 2832
+ 1 379
+ 5 2375
= 2835 8
= 99 2513
spec 15 17 368
spec 2837 51 2838
refl 2834
law 2840
subst 2836 379 856 2839 2841
+ 2826 1
= 2843 725
spec 23 1 368
spec 22 17 2845
spec 2844 51 2846
subst 2828 2834 2829 2842 2847
subst 2828 2829 2820 2833 2848
s 42
= 1 2827
+ 42 0
s 2852
+ 2826 0
s 2854
= 2855 179
add0 42
law 2857
refl 2853
law 2859
subst 2856 2852 42 2858 2860
addS 42 0
law 2862
subst 2828 2853 2850 2861 2863
refl 2825
law 2865
subst 2851 2825 2850 2864 2866
= 2822 179
spec 2837 1 2838
refl 2821
law 2870
subst 2868 25 42 2869 2871
subst 2824 2850 2825 2867 2872
subst 2824 2825 2820 2849 2873
subst 2823 2821 2820 2874 2871
+ 2548 5
= 2876 1
+ 51 121
= 2878 205
refl 722
law 2880
subst 2879 25 42 2869 2881
= 2549 2522
spec 756 17 757
spec 2883 1 2884
subst 2877 722 2820 2882 2885
= 2812 13
= 247 1
= 1 2375
= 2375 1
= 2564 179
refl 391
law 2892
subst 2891 390 17 2600 2893
addS 17 0
law 2895
subst 2890 391 154 2894 2896
refl 379
law 2898
subst 2889 379 154 2897 2899
subst 2888 379 856 2839 2900
refl 155
law 2902
subst 2887 154 856 2901 2903
subst 2819 869 2820 2886 2904
subst 2819 2820 2821 2875 2905
subst 2813 25 5 2818 2906
mp 156 2811 2907
intro 2908
mp 1741 368 2909
intro 2910
gen 2911
mp 93 368 2912
intro 2913
dne 2914
intro 2915
gen 2916
gen 2917
mp 162 2810 2918
intro 2919
spec 116 1 368
+ 99 5
= 2922 18
= 2353 99
= 2352 98
imp 2924 2925
+ 226 17
+ 2927 1
= 2928 8
= 2927 5
imp 2929 2930
all 2931
spec 40 99 368
spec 2932 17 2933
spec 2926 5 2934
+ 2352 17
= 2936 1
+ 1 2826
+ 119 5
= 1 2939
= 2939 1
+ 17 113
+ 2942 5
= 2943 1
+ 5 2513
spec 727 1 728
spec 32 98 2946
+ 17 2352
= 2948 25
refl 725
law 2950
subst 2949 99 2513 2527 2951
+ 2942 1
+ 17 114
= 2953 2954
spec 741 98 742
spec 2955 1 2956
subst 2944 725 2945 2952 2957
subst 2944 2945 2938 2947 2958
= 2939 13
spec 2525 5 2526
refl 145
law 2962
subst 2960 121 2826 2961 2963
subst 2941 2843 2938 2959 2964
subst 2940 145 2938 2965 2963
+ 2513 5
+ 5 113
+ 2968 17
= 2969 1
+ 1 121
+ 5 119
= 2972 8
refl 2971
law 2974
subst 2973 121 2826 2961 2975
+ 2968 1
+ 5 114
= 2977 2978
spec 22 98 2845
spec 2979 5 2980
subst 2970 2971 2938 2976 2981
= 2936 42
refl 2922
law 2984
subst 2983 99 2513 2527 2985
subst 2937 2967 2938 2982 2986
subst 2937 2938 145 2966 2987
subst 2937 145 18 368 2988
mp 2923 2935 2989
mp 100 2921 2990
intro 2991
mp 118 368 2992
intro 2993
gen 2994
mp 148 368 2995
intro 2996
dne 2997
intro 2998
gen 2999
gen 3000
gen 3001
mp 153 2920 3002
intro 3003
= 1578 132
imp 3005 80
all 3006
imp 3007 80
* 478 113
+ 3009 1
= 3010 1577
imp 3011 80
all 3012
imp 3013 80
* 5 98
+ 3015 1112
+ 1577 3016
= 3017 132
spec 3012 3016 368
* 17 113
+ 3020 61
+ 3009 3021
= 3022 1906
+ 226 5
+ 478 17
= 1 3025
refl 3024
law 3027
subst 3026 3024 113 368 3028
subst 643 113 3024 3029 1873
* 3025 5
+ 3020 3031
+ 3009 3032
* 3025 1
= 3033 3034
= 1 2352
refl 99
law 3037
subst 3036 99 17 368 3038
subst 339 17 99 3039 1523
= 3033 1
* 98 226
+ 3015 3042
+ 1935 3043
+ 61 3044
* 3024 99
* 3025 2352
= 1 3047
= 3047 1
+ 5 226
* 3050 2513
+ 17 478
* 3052 2968
= 3053 1
+ 61 3015
+ 1935 3042
+ 3055 3056
* 5 17
+ 3058 3020
* 5 478
* 113 478
+ 3060 3061
+ 3059 3062
= 3063 1
+ 3015 3056
+ 61 3065
+ 3020 3062
+ 3058 3067
+ 3058 1
= 3068 3069
+ 3060 1
+ 3020 3071
+ 3020 1
+ 3060 3073
= 3072 3074
+ 3042 8
+ 3042 1
+ 5 3077
= 3076 3078
all 3079
spec 34 3015 368
spec 3080 1935 3081
spec 3075 3042 3082
refl 3066
law 3084
subst 3070 3065 3044 3083 3085
+ 3059 1
+ 3058 3073
= 3087 3088
* 17 98
+ 3090 5
+ 3091 1
+ 3090 8
= 3092 3093
all 3094
spec 23 61 368
spec 3095 3015 3096
spec 3089 3056 3097
subst 3064 3066 3045 3086 3098
* 5 2513
* 226 2513
+ 3100 3101
* 17 2968
* 478 2968
+ 3103 3104
= 3105 1
+ 3055 3101
+ 3059 3104
= 3108 3087
= 3104 1
+ 1152 1577
+ 1319 3009
= 3112 1
+ 1935 1577
+ 3060 3009
= 3115 3071
* 478 1
* 1 478
= 3117 3118
spec 63 226 368
spec 3119 98 3120
refl 3114
law 3122
subst 3116 1577 3042 3121 3123
+ 1 3009
= 3112 3125
spec 3119 1 3120
refl 3111
law 3128
subst 3126 1152 1935 3127 3129
subst 3113 3114 3056 3124 3130
* 478 8
+ 1319 3117
= 3132 3133
* 505 8
* 505 1
+ 1347 3136
= 3135 3137
all 3138
spec 71 226 368
spec 3139 1 3140
spec 3134 98 3141
subst 3110 3111 3056 3131 3142
refl 3107
law 3144
subst 3109 3101 3056 3143 3145
+ 1 3104
= 3105 3147
= 3103 1
+ 56 3015
+ 66 3020
+ 1 3020
= 3151 3152
= 67 817
spec 63 5 368
spec 3154 1 3155
refl 3150
law 3157
subst 3153 56 61 3156 3158
* 98 8
+ 134 341
= 3160 3161
all 3162
spec 71 5 368
spec 3163 1 3164
spec 69 98 3165
subst 3149 3150 3055 3159 3166
refl 3102
law 3168
subst 3148 3100 3055 3167 3169
subst 3106 3107 3057 3146 3170
* 3052 1
+ 67 3117
= 3172 3173
* 121 1
+ 341 56
= 3175 3176
all 3177
spec 77 5 368
spec 3178 226 3179
spec 3174 2513 3180
subst 3054 3102 3057 3171 3181
subst 3054 3057 3045 3099 3182
* 3050 99
* 3052 2352
= 3185 3172
refl 3184
law 3187
subst 3186 99 2513 2527 3188
* 1 2352
= 3047 3190
+ 1 478
= 1724 3192
spec 15 226 368
spec 3193 5 3194
refl 3046
law 3196
subst 3191 3024 3050 3195 3197
subst 3049 3184 3051 3189 3198
subst 3049 3051 3045 3183 3199
subst 3048 3046 3045 3200 3197
+ 1935 3015
+ 61 3202
+ 3042 3203
+ 3060 3020
+ 3058 3205
+ 3061 3206
= 3207 1
+ 3042 3202
+ 61 3209
+ 3061 3205
+ 3058 3211
= 3212 3069
= 3211 1
+ 3042 3015
+ 1935 3215
+ 3061 3020
+ 3060 3217
= 3218 3071
+ 3061 1
+ 1 3061
= 3220 3221
spec 15 3042 368
spec 3222 3015 3223
refl 3216
law 3225
subst 3219 3215 3043 3224 3226
+ 3061 3071
+ 3060 3220
= 3228 3229
* 226 505
+ 3231 8
+ 3231 1
+ 5 3233
= 3232 3234
all 3235
spec 34 3042 368
spec 3236 1935 3237
spec 3230 3015 3238
subst 3214 3216 3044 3227 3239
refl 3210
law 3241
subst 3213 3209 3044 3240 3242
+ 3061 3069
+ 3058 3220
= 3244 3245
spec 3236 61 3237
spec 3246 3202 3247
subst 3208 3210 3045 3243 3248
* 3024 1
+ 3015 3250
+ 3042 3251
+ 3061 3032
= 3253 3220
= 3032 1
+ 61 1935
+ 3015 3256
+ 3058 3060
+ 3020 3258
= 3259 1
+ 3015 1935
+ 61 3261
+ 3020 3060
+ 3058 3263
= 3264 3069
= 3073 3152
spec 15 3015 368
spec 3266 1935 3267
refl 3262
law 3269
subst 3265 3261 3202 3268 3270
+ 3020 3069
= 3272 3088
spec 3080 61 3081
spec 3273 1935 3274
subst 3260 3262 3203 3271 3275
= 3032 3073
= 3031 1
* 3050 1
* 3052 5
= 3280 1
+ 56 1152
+ 66 1319
= 3283 1
+ 61 1152
+ 3058 1319
= 3286 3069
refl 3285
law 3288
subst 3287 1152 1935 3127 3289
+ 1 1319
= 3283 3291
refl 3282
law 3293
subst 3292 56 61 3156 3294
subst 3284 3285 3256 3290 3295
spec 3174 1 3180
subst 3281 3282 3256 3296 3297
= 3031 61
refl 3250
law 3300
subst 3299 3024 3050 3195 3301
subst 3278 3279 3256 3298 3302
refl 3251
law 3304
subst 3277 3250 3256 3303 3305
subst 3255 3257 3203 3276 3306
refl 3252
law 3308
subst 3254 3251 3203 3307 3309
+ 1 3032
= 3033 3311
+ 1577 3251
refl 3313
law 3314
subst 3312 1577 3042 3121 3315
subst 3041 3252 3204 3310 3316
subst 3041 3204 3045 3249 3317
subst 3041 3045 3046 3201 3318
subst 3035 99 17 3040 3319
subst 3023 3024 113 3030 3320
mp 3018 3019 3321
intro 3322
mp 3014 368 3323
intro 3324
gen 3325
mp 102 368 3326
intro 3327
dne 3328
mp 3008 368 3329
intro 3330
gen 3331
mp 117 368 3332
intro 3333
dne 3334
intro 3335
intro 3336
gen 3337
gen 3338
gen 3339
gen 3340
mp 144 3004 3341
intro 3342
+ 226 98
+ 3344 1
= 3345 119
imp 3346 80
all 3347
imp 3348 80
+ 478 113
+ 3350 1
= 3351 3344
imp 3352 80
all 3353
imp 3354 80
+ 3344 8
= 3356 119
spec 3353 8 368
+ 3350 18
= 3359 2513
+ 3025 1
= 3359 3361
= 3359 1
+ 98 226
+ 5 3364
+ 1 3365
+ 3024 99
+ 3025 2352
= 1 3368
= 3368 1
+ 3050 2513
+ 3052 2968
= 3372 1
+ 1 3364
+ 5 3374
spec 32 3364 2946
+ 226 2513
+ 5 3377
+ 478 2968
+ 17 3379
= 3380 25
= 3379 1
+ 1 3344
+ 5 3350
= 3384 8
spec 3193 98 3194
refl 3383
law 3387
subst 3385 3344 3364 3386 3388
+ 478 8
+ 5 1724
= 3390 3391
+ 505 8
+ 505 1
+ 5 3394
= 3393 3395
all 3396
spec 34 226 368
spec 3397 1 3398
spec 3392 98 3399
subst 3382 3383 3374 3389 3400
refl 3378
law 3402
subst 3381 3377 3374 3401 3403
+ 3052 1
+ 17 1724
= 3405 3406
spec 741 226 742
spec 3407 2513 3408
subst 3373 3378 3375 3404 3409
subst 3373 3375 3366 3376 3410
+ 3050 99
+ 3052 2352
= 3413 3405
refl 3412
law 3415
subst 3414 99 2513 2527 3416
+ 1 2352
= 3368 3418
refl 3367
law 3420
subst 3419 3024 3050 3195 3421
subst 3370 3412 3371 3417 3422
subst 3370 3371 3366 3411 3423
subst 3369 3367 3366 3424 3421
+ 3364 13
+ 113 478
+ 5 17
+ 3427 3428
= 3429 1
+ 1 3050
+ 98 3431
+ 5 3052
+ 113 3433
= 3434 1
+ 98 3050
+ 1 3436
+ 113 3052
+ 5 3438
= 3439 8
+ 113 25
= 3441 2954
spec 2537 5 2538
spec 3442 226 3443
refl 3437
law 3445
subst 3440 3436 3365 3444 3446
+ 113 8
= 3448 2978
spec 2537 1 2538
spec 3449 3050 3450
subst 3435 3437 3366 3447 3451
+ 226 13
+ 98 3453
+ 478 3428
+ 113 3455
= 3456 114
= 3455 1
+ 1 3024
+ 5 3025
= 3460 8
refl 3459
law 3462
subst 3461 3024 3050 3195 3463
spec 3392 5 3399
subst 3458 3459 3431 3464 3465
refl 3454
law 3467
subst 3457 3453 3431 3466 3468
+ 3427 1
+ 113 1724
= 3470 3471
+ 3024 1
= 3473 2534
all 3474
spec 23 98 368
spec 3475 226 3476
spec 3472 13 3477
subst 3430 3454 3432 3469 3478
subst 3430 3432 3366 3452 3479
+ 3364 8
+ 3427 18
= 3482 3470
refl 3481
law 3484
subst 3483 8 13 2775 3485
+ 1 18
= 3359 3487
refl 3356
law 3489
subst 3488 3344 3364 3386 3490
subst 3363 3481 3426 3486 3491
subst 3363 3426 3366 3480 3492
subst 3363 3366 3367 3425 3493
subst 3362 99 17 3040 3494
subst 3360 3024 113 3030 3495
mp 3357 3358 3496
intro 3497
mp 3355 368 3498
intro 3499
gen 3500
mp 102 368 3501
intro 3502
dne 3503
mp 3349 368 3504
intro 3505
gen 3506
mp 117 368 3507
intro 3508
dne 3509
intro 3510
intro 3511
gen 3512
gen 3513
gen 3514
gen 3515
mp 131 3343 3516
intro 3517
= 3448 17
spec 1721 8 368
+ 226 18
= 3521 1
= 3521 13
= 1 2927
refl 2352
law 3525
subst 3524 2352 98 368 3526
refl 98
law 3528
subst 617 98 2352 3527 3529
+ 1 2968
+ 2927 5
= 1 3532
= 3532 1
+ 17 226
+ 3535 5
= 3536 1
+ 5 1859
spec 32 113 2946
+ 17 3024
= 3540 25
= 1719 1862
spec 15 113 368
spec 3542 1 3543
refl 2978
law 3545
subst 3541 114 1859 3544 3546
+ 3535 1
+ 17 1719
= 3548 3549
spec 741 113 742
spec 3550 1 3551
subst 3537 2978 3538 3547 3552
subst 3537 3538 3531 3539 3553
= 3532 13
spec 3542 5 3543
refl 2353
law 3557
subst 3555 2352 2968 3556 3558
subst 3534 2977 3531 3554 3559
subst 3533 2353 3531 3560 3558
+ 113 13
+ 226 3428
= 3563 1
+ 5 2927
= 3565 8
refl 3418
law 3567
subst 3566 2352 2968 3556 3568
all 3392
spec 34 113 368
spec 3570 1 3571
spec 2536 5 3572
subst 3564 3418 3531 3569 3573
= 3521 1719
refl 3448
law 3576
subst 3575 8 13 2775 3577
subst 3522 3562 3531 3574 3578
subst 3522 3531 2353 3561 3579
subst 3523 2352 98 3530 3580
subst 3522 99 17 3040 3581
mp 3519 3520 3582
intro 3583
mp 1723 368 3584
intro 3585
gen 3586
mp 102 368 3587
intro 3588
dne 3589
mp 2361 368 3590
intro 3591
gen 3592
mp 102 368 3593
intro 3594
dne 3595
intro 3596
intro 3597
gen 3598
gen 3599
gen 3600
mp 112 3518 3601
intro 3602
= 388 1
spec 92 0 368
= 390 1
subst 3606 5 1 368 394
mp 3604 3605 3607
intro 3608
intro 3609
gen 3610
gen 3611
mp 97 3603 3612
intro 3613
spec 86 1 368
mp 3 3615 1214
intro 3616
gen 3617
mp 89 3614 3618
intro 3619
= 852 1
spec 81 0 368
mp 3621 3622 2446
intro 3623
gen 3624
mp 84 3620 3625
intro 3626
+ 98 17
* 3628 5
= 3629 1
* 1 18
* 5 3628
= 3632 1
+ 817 61
+ 3015 3058
= 3635 1
+ 67 61
+ 134 3058
= 3638 307
spec 63 1 368
spec 62 5 3640
refl 3637
law 3642
subst 3639 61 56 3641 3643
+ 1 3058
= 3635 3645
spec 62 17 3640
refl 3634
law 3648
subst 3646 817 67 3647 3649
subst 3636 3637 74 3644 3650
* 5 99
+ 3015 56
= 3652 3653
spec 71 1 368
spec 70 17 3655
spec 3654 5 3656
subst 3633 3634 74 3651 3657
* 3628 1
* 1 3628
= 3659 3660
spec 63 18 368
spec 3661 1 3662
subst 3630 3631 74 3658 3663
gen 3664
gen 3665
gen 3666
mp 78 3627 3667
intro 3668
* 17 2751
* 17 179
+ 66 3671
= 3670 3672
imp 69 3673
all 3674
* 5 852
* 5 0
+ 56 3677
= 3676 3678
ind 69
* 17 388
= 3681 1
= 66 1
+ 56 0
+ 66 0
= 3685 329
* 17 0
= 1 3687
mul0 5
law 3689
refl 3677
law 3691
subst 3688 3677 0 3690 3692
refl 3684
law 3694
subst 3686 0 3677 3693 3695
= 1 3685
add0 56
law 3698
subst 3697 3684 56 3699 3695
subst 3683 3684 3678 3696 3700
= 3681 67
refl 3676
law 3703
subst 3702 852 1 2446 3704
subst 3682 56 3678 3701 3705
mp 3679 3680 3706
* 98 2764
= 3708 1
* 17 9
s 18
* 98 3711
= 3712 1
+ 65 17
* 98 18
+ 3715 98
= 3716 1
+ 68 17
+ 293 134
+ 3719 98
= 3720 1
+ 67 17
+ 66 3722
+ 134 98
+ 293 3724
= 3725 294
* 98 6
= 1 3727
mulS 17 1
law 3729
refl 3671
law 3731
subst 3728 3671 3722 3730 3732
refl 3723
law 3734
subst 3726 3722 3671 3733 3735
+ 3719 1
+ 293 307
= 3737 3738
+ 1280 1
+ 253 8
= 3740 3741
all 3742
spec 23 66 368
spec 3743 67 3744
spec 3739 17 3745
subst 3721 3723 3672 3736 3746
= 3716 2513
refl 3714
law 3749
subst 3748 65 68 368 3750
subst 3717 3718 3672 3747 3751
mulS 17 8
law 3753
subst 3713 3714 3672 3752 3754
= 3708 341
addS 5 1
law 3757
refl 3670
law 3759
subst 3756 2751 9 3758 3760
subst 3709 3710 3672 3755 3761
intro 3762
gen 3763
mp 3675 3707 3764
gen 3765
gen 3766
mp 72 3669 3767
intro 3768
* 5 179
* 179 5
= 3770 3771
imp 62 3772
all 3773
* 1 0
= 3775 48
ind 62
= 3677 1
= 1 1217
spec 49 1 368
refl 48
law 3781
subst 3779 48 0 3780 3782
mul0 1
law 3784
subst 3778 0 48 3783 3785
mp 3776 3777 3786
* 17 6
= 3788 1
+ 56 5
+ 66 17
= 3791 1
+ 61 5
* 6 17
= 1 3794
spec 59 1 368
spec 58 5 3796
refl 3771
law 3798
subst 3795 3771 3793 3797 3799
= 3791 42
refl 3790
law 3802
subst 3801 56 61 368 3803
subst 3792 3793 3771 3800 3804
mulS 5 1
law 3806
subst 3789 3790 3771 3805 3807
intro 3808
gen 3809
mp 3774 3787 3810
gen 3811
mp 64 3769 3812
intro 3813
* 6 179
+ 3770 179
= 3815 3816
imp 58 3817
all 3818
* 179 0
+ 3775 0
= 3820 3821
ind 58
* 6 0
= 3824 1
+ 3677 0
= 1 3826
add0 3775
law 3828
refl 3821
law 3830
subst 3827 3821 3775 3829 3831
= 1 3677
refl 3775
law 3834
subst 3833 3775 0 3785 3835
subst 971 3775 3821 3832 3836
mul0 179
law 3838
subst 3825 0 3821 3837 3839
mp 3822 3823 3840
* 154 6
= 3842 1
+ 55 6
+ 1758 154
= 3845 1
+ 57 6
+ 66 5
+ 3848 154
= 3849 1
+ 57 5
s 3851
+ 3848 17
s 3853
= 3854 1
+ 3790 1
s 3856
+ 3791 5
s 3858
= 3859 1
+ 3790 179
+ 3791 6
= 3862 2753
= 1 3788
refl 3770
law 3865
subst 3864 3770 3790 3807 3866
refl 3861
law 3868
subst 3863 3790 3770 3867 3869
= 1 3862
addS 3790 1
law 3872
subst 3871 3861 3857 3873 3869
subst 3860 3861 3816 3870 3874
= 3854 179
+ 3848 1
+ 329 5
= 3877 3878
+ 1205 1
+ 294 5
= 3880 3881
all 3882
spec 29 56 368
spec 3883 1 3884
spec 3879 5 3885
refl 3852
law 3887
subst 3876 3851 3856 3886 3888
subst 3855 3857 3816 3875 3889
addS 57 5
law 3891
subst 3850 3852 3816 3890 3892
= 3845 2756
refl 3844
law 3895
subst 3894 55 57 368 3896
subst 3846 3847 3816 3893 3897
mulS 6 1
law 3899
subst 3843 3844 3816 3898 3900
intro 3901
gen 3902
mp 3819 3841 3903
gen 3904
mp 60 3814 3905
intro 3906
* 51 179
= 3908 179
imp 53 3909
all 3910
* 51 0
= 3912 0
ind 53
mul0 51
law 3915
mp 3913 3914 3916
* 51 6
= 3918 1
+ 52 51
+ 788 51
= 3921 1
+ 52 0
s 3923
+ 788 0
s 3925
= 3926 1
s 52
s 788
= 3929 179
refl 3928
law 3931
subst 3930 52 1 368 3932
= 3926 179
add0 52
law 3935
refl 3924
law 3937
subst 3934 3923 52 3936 3938
subst 3927 3928 179 3933 3939
addS 52 0
law 3941
subst 3922 3924 179 3940 3942
mulS 51 1
law 3944
subst 3919 3920 179 3943 3945
intro 3946
gen 3947
mp 3911 3917 3948
mp 54 3907 3949
intro 3950
* 0 179
= 3952 0
imp 49 3953
all 3954
* 0 0
= 3956 0
ind 49
mul0 0
law 3959
mp 3957 3958 3960
* 0 6
= 3962 1
+ 48 0
+ 1217 0
= 3965 1
add0 48
law 3967
subst 3966 48 0 368 3968
mulS 0 1
law 3970
subst 3963 3964 0 3969 3971
intro 3972
gen 3973
mp 3955 3961 3974
mp 50 3951 3975
intro 3976
= 99 25
imp 3978 1575
= 114 8
imp 3980 1300
all 3981
spec 40 17 368
spec 3982 5 3983
spec 3979 1 3984
= 121 1
= 2826 1
spec 14 5 2437
subst 3987 13 8 3988 368
subst 3986 42 8 3989 2869
mp 36 3985 3990
intro 3991
gen 3992
gen 3993
gen 3994
mp 47 3977 3995
intro 3996
+ 17 179
= 3998 2751
imp 3999 37
imp 38 4000
all 4001
= 388 852
imp 4003 90
ind 38
subst 3606 852 1 2446 368
subst 270 388 1 4006 994
intro 4007
mp 4004 4005 4008
= 2821 9
inj 25 8
law 4011
+ 98 6
= 4013 1
subst 4014 2751 9 3758 368
= 1 4013
addS 17 1
law 4017
refl 3998
law 4019
subst 4016 3998 2821 4018 4020
subst 2824 3998 9 4015 4021
mp 4010 4012 4022
mp 36 368 4023
intro 4024
intro 4025
gen 4026
mp 4002 4009 4027
gen 4028
gen 4029
mp 41 3997 4030
intro 4031
+ 98 18
= 4033 1
+ 3628 5
= 4035 1
+ 3428 1
+ 17 98
+ 4038 1
+ 17 99
= 4039 4040
spec 741 17 742
spec 4041 1 4042
= 4035 13
spec 2837 5 2838
refl 19
law 4046
subst 4044 18 3428 4045 4047
subst 4036 4037 31 4043 4048
= 1 4035
+ 3628 1
+ 98 25
= 4051 4052
= 2353 3448
all 4054
spec 23 17 368
spec 4055 5 4056
spec 4053 1 4057
subst 4050 19 20 4058 4047
subst 4034 19 31 4049 4059
gen 4060
gen 4061
gen 4062
mp 35 4032 4063
intro 4064
+ 17 13
+ 121 17
= 1 4067
spec 4055 1 4056
spec 740 5 4069
refl 26
law 4071
subst 4068 26 4066 4070 4072
= 4033 99
refl 20
law 4075
subst 4074 8 13 2775 4076
subst 4034 4066 26 4073 4077
subst 4036 20 26 4078 4058
gen 4079
gen 4080
gen 4081
mp 30 4065 4082
intro 4083
+ 18 179
+ 17 2751
= 4085 4086
imp 21 4087
all 4088
+ 8 0
+ 5 852
= 4090 4091
ind 21
+ 18 0
= 4094 1
= 18 25
= 1 388
refl 852
law 4098
subst 4097 852 1 2446 4099
refl 8
law 4101
subst 4096 1 852 4100 4102
add0 8
law 4104
subst 4095 8 4091 4103 4105
mp 4092 4093 4106
+ 3628 6
= 4108 1
s 19
s 4035
= 4111 1
s 20
s 4033
= 4114 1
+ 17 9
+ 98 3711
= 4117 99
= 1 2764
subst 4119 2751 9 3758 2794
refl 4116
law 4121
subst 4118 9 2751 4120 4122
= 1 4117
addS 17 8
law 4125
subst 4124 4116 4113 4126 4122
subst 4115 4116 4086 4123 4127
= 4111 179
refl 4110
law 4130
subst 4129 19 20 368 4131
subst 4112 4113 4086 4128 4132
addS 18 1
law 4134
subst 4109 4110 4086 4133 4135
intro 4136
gen 4137
mp 4089 4107 4138
gen 4139
gen 4140
mp 24 4084 4141
intro 4142
+ 179 5
= 2751 4144
imp 14 4145
all 4146
= 852 2
ind 14
+ 0 5
= 1 4150
refl 2
law 4152
subst 4151 2 1 1214 4153
subst 3604 1 2 4154 2446
mp 4148 4149 4155
= 3711 1
s 13
+ 6 17
= 1 4159
spec 11 1 368
spec 10 5 4161
refl 4144
law 4163
subst 4160 4144 4158 4162 4164
= 3711 179
refl 9
law 4167
subst 4166 8 13 368 4168
subst 4157 4158 4144 4165 4169
subst 2765 9 4144 4170 3758
intro 4171
gen 4172
mp 4147 4156 4173
gen 4174
mp 16 4143 4175
intro 4176
+ 6 179
s 2751
= 4178 4179
imp 10 4180
all 4181
+ 179 0
= 4183 2443
ind 10
+ 6 0
= 4186 1
subst 2704 1 852 4100 2727
add0 179
law 4189
subst 4187 179 2443 4188 4190
mp 4184 4185 4191
+ 154 6
= 4193 1
s 7
s 2766
= 4196 1
s 9
s 3711
= 4199 179
refl 4198
law 4201
subst 4200 9 2751 4120 4202
= 4196 179
refl 4195
law 4205
subst 4204 7 9 368 4206
subst 4197 4198 4179 4203 4207
addS 6 1
law 4209
subst 4194 4195 4179 4208 4210
intro 4211
gen 4212
mp 4182 4192 4213
gen 4214
mp 12 4177 4215
intro 4216
+ 0 179
= 4218 179
imp 3 4219
all 4220
+ 0 0
= 4222 0
ind 3
add0 0
law 4225
mp 4223 4224 4226
+ 0 6
= 4228 1
s 2
s 4150
= 4231 179
refl 4230
law 4233
subst 4232 2 1 368 4234
addS 0 1
law 4236
subst 4229 4230 179 4235 4237
intro 4238
gen 4239
mp 4221 4227 4240
mp 4 4217 4241"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 4 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n1) + n4) = (Nat.succ n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((Nat.succ (Nat.succ 0)) * n4) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (n2 + n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n1) + n4) = (Nat.succ n0)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n4) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((Nat.succ (Nat.succ 0)) * n4) + n3) = n0))))) → (n1 = (n2 + n3))))))))) :=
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
