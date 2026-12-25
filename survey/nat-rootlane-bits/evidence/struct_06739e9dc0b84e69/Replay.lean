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
= 24 1
imp 25 9
all 26
imp 27 9
s 5
+ 29 3
v n3
* 23 31
s 32
= 30 33
imp 34 9
all 35
imp 36 9
v n4
* 3 33
+ 39 5
= 38 40
imp 41 9
all 42
imp 43 9
imp 44 9
imp 37 45
imp 46 9
* 5 2
s 48
+ 49 3
s 23
* 51 31
s 52
= 50 53
imp 54 9
all 55
imp 56 9
* 3 53
+ 58 48
= 38 59
imp 60 9
all 61
imp 62 9
imp 63 9
imp 57 64
imp 65 9
imp 47 66
imp 28 67
all 68
all 69
v n7
s 71
+ 72 3
* 2 5
s 74
= 73 75
imp 76 9
all 77
imp 78 9
* 3 75
+ 80 71
= 13 81
imp 82 9
all 83
imp 84 9
imp 85 9
imp 79 86
imp 87 9
imp 88 9
imp 70 89
imp 90 9
imp 91 9
imp 22 92
imp 93 9
imp 94 9
all 95
imp 96 9
imp 97 9
all 98
imp 99 9
= 38 0
= 31 0
imp 101 102
+ 1 3
v n5
= 104 105
imp 106 9
all 107
imp 108 9
v n6
= 30 110
imp 111 9
all 112
imp 113 9
* 105 38
+ 115 3
= 116 110
imp 117 9
imp 114 118
imp 119 9
imp 120 9
all 121
imp 122 9
imp 109 123
imp 124 9
imp 103 125
imp 126 9
= 24 0
imp 128 9
all 129
imp 130 9
imp 131 67
all 132
all 133
s 105
+ 135 3
= 136 7
imp 137 9
all 138
imp 139 9
+ 14 105
= 13 141
imp 142 9
all 143
imp 144 9
imp 145 9
imp 140 146
imp 147 9
imp 148 9
imp 134 149
imp 150 9
imp 151 9
imp 22 152
imp 153 9
imp 154 9
all 155
imp 156 9
imp 157 9
all 158
imp 159 9
= 13 0
= 5 0
imp 161 162
= 104 31
imp 164 9
all 165
imp 166 9
= 30 38
imp 168 9
all 169
imp 170 9
* 31 13
+ 172 3
= 173 110
imp 174 9
imp 171 175
imp 176 9
imp 177 9
all 178
imp 179 9
imp 167 180
imp 181 9
imp 163 182
imp 183 9
= 2 0
= 3 5
imp 185 186
= 104 2
imp 188 9
all 189
imp 190 9
= 30 2
imp 192 9
all 193
imp 194 9
* 2 3
+ 196 5
= 197 13
imp 198 9
all 199
imp 200 9
imp 201 9
imp 195 202
imp 203 9
imp 191 204
imp 205 9
imp 187 206
imp 207 9
* 2 31
+ 209 3
= 210 105
imp 208 211
imp 184 212
imp 160 213
imp 127 214
imp 100 215
all 216
all 217
all 218
all 219
all 220
all 221"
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
= 216 112
imp 288 89
all 289
imp 290 89
= 17 0
= 5 0
imp 292 293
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
imp 291 307
imp 308 89
imp 294 309
imp 310 89
= 1 112
imp 292 312
= 7 112
imp 314 89
all 315
imp 316 89
* 112 1
+ 318 5
= 319 127
imp 320 89
all 321
imp 322 89
imp 323 89
imp 317 324
imp 325 89
imp 291 326
imp 327 89
imp 313 328
imp 329 89
+ 69 1
= 331 112
imp 332 89
imp 317 333
imp 334 89
imp 330 335
imp 311 336
imp 291 337
all 338
all 339
all 340
all 341
imp 330 332
imp 311 343
all 344
all 345
all 346
all 347
= 169 253
imp 349 89
all 350
imp 351 89
* 253 1
+ 353 17
= 354 127
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 7 253
imp 362 89
all 363
imp 364 89
+ 353 5
= 366 127
imp 367 89
all 368
imp 369 89
imp 370 89
imp 365 371
imp 372 89
imp 373 104
imp 361 374
all 375
all 376
all 377
all 378
* 168 112
s 380
= 7 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 5
= 127 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
* 381 1
+ 395 5
= 396 127
imp 397 89
all 398
imp 399 89
imp 400 89
imp 385 401
imp 402 89
imp 394 403
all 404
all 405
all 406
all 407
* 253 127
s 409
= 169 410
imp 411 89
all 412
imp 413 89
* 1 410
+ 415 17
= 232 416
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
= 7 410
imp 424 89
all 425
imp 426 89
+ 415 5
= 232 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 427 433
imp 434 89
imp 435 104
imp 423 436
all 437
all 438
all 439
all 440
all 441
s 51
+ 443 1
* 51 5
s 445
= 444 446
imp 447 89
all 448
imp 449 89
* 1 446
+ 451 51
= 17 452
imp 453 89
all 454
imp 455 89
imp 456 89
imp 450 457
imp 458 89
= 169 0
imp 460 89
all 461
imp 462 89
v n6
* 5 464
s 465
+ 466 1
s 168
* 468 112
s 469
= 467 470
imp 471 89
all 472
imp 473 89
* 1 470
+ 475 465
= 127 476
imp 477 89
all 478
imp 479 89
imp 480 89
imp 474 481
imp 482 89
imp 394 483
imp 463 484
all 485
all 486
= 254 446
imp 488 89
all 489
imp 490 89
+ 451 112
= 17 492
imp 493 89
all 494
imp 495 89
imp 496 89
imp 491 497
imp 498 89
imp 499 89
imp 487 500
imp 501 89
imp 502 89
imp 459 503
imp 504 89
imp 505 89
all 506
imp 507 89
imp 508 89
all 509
imp 510 89
= 1 51
imp 511 512
all 513
all 514
= 216 6
imp 516 89
all 517
imp 518 89
all 519
= 366 17
imp 521 89
all 522
imp 523 89
imp 524 89
imp 365 525
imp 526 89
imp 527 89
all 528
imp 529 89
all 530
all 531
imp 403 394
all 533
all 534
all 535
all 536
imp 394 89
all 538
imp 539 89
all 540
all 541
all 542
s 464
= 169 544
imp 545 89
all 546
imp 547 89
v n7
* 5 549
s 550
+ 551 1
= 552 470
imp 553 89
all 554
imp 555 89
+ 475 550
= 127 557
imp 558 89
all 559
imp 560 89
imp 561 89
imp 556 562
imp 563 89
imp 394 564
imp 548 565
all 566
all 567
s 230
* 569 5
s 570
= 254 571
imp 572 89
all 573
imp 574 89
* 1 571
+ 576 112
= 17 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 575 582
imp 583 89
imp 584 89
imp 568 585
imp 586 89
imp 587 89
imp 459 588
imp 589 89
imp 590 89
all 591
imp 592 89
imp 593 89
all 594
imp 595 89
= 169 549
imp 597 89
all 598
imp 599 89
v n8
* 5 601
s 602
+ 603 1
= 604 470
imp 605 89
all 606
imp 607 89
+ 475 602
= 127 609
imp 610 89
all 611
imp 612 89
imp 613 89
imp 608 614
imp 615 89
imp 394 616
imp 600 617
all 618
all 619
* 233 5
s 621
= 254 622
imp 623 89
all 624
imp 625 89
* 1 622
+ 627 112
= 17 628
imp 629 89
all 630
imp 631 89
imp 632 89
imp 626 633
imp 634 89
imp 635 89
imp 620 636
imp 637 89
imp 638 89
imp 459 639
imp 640 89
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
* 1 112
= 5 648
imp 649 89
imp 647 650
imp 651 89
imp 652 89
all 653
imp 654 89
imp 596 655
all 656
all 657
all 658
= 231 622
imp 660 89
all 661
imp 662 89
+ 627 127
= 17 664
imp 665 89
all 666
imp 667 89
imp 668 89
imp 663 669
imp 670 89
imp 671 89
imp 620 672
imp 673 89
imp 674 89
imp 459 675
imp 676 89
imp 677 89
all 678
imp 679 89
imp 680 89
all 681
imp 682 89
imp 647 104
imp 683 684
all 685
all 686
all 687
all 688
= 216 17
imp 690 89
all 691
imp 692 89
= 216 69
imp 694 89
all 695
imp 696 89
imp 220 697
imp 693 698
all 699
all 700
= 318 17
imp 702 89
all 703
imp 704 89
= 318 69
imp 706 89
all 707
imp 708 89
imp 705 709
all 710
all 711
all 712
imp 173 108
all 714
all 715
= 25 69
imp 717 89
all 718
imp 719 89
imp 220 720
all 721
all 722
= 8 112
imp 724 89
all 725
imp 726 89
= 59 17
imp 728 89
all 729
imp 730 89
imp 727 731
imp 220 732
all 733
imp 121 89
imp 734 735
imp 736 89
imp 737 89
imp 220 738
imp 739 89
imp 740 89
all 741
imp 742 89
all 743
all 744
* 5 5
* 5 746
s 747
= 58 748
imp 749 89
all 750
imp 751 89
imp 220 752
all 753
* 299 59
* 148 70
= 755 756
all 757
all 758
all 759
all 760
= 216 127
imp 762 89
all 763
imp 764 89
= 8 127
imp 766 89
all 767
imp 768 89
= 59 232
imp 770 89
all 771
imp 772 89
imp 769 773
imp 220 774
all 775
= 25 112
imp 777 89
all 778
imp 779 89
* 168 232
s 781
* 782 5
* 253 232
s 784
* 785 1
s 786
= 783 787
imp 788 89
all 789
imp 790 89
imp 791 89
all 792
imp 793 89
imp 226 794
imp 780 795
imp 776 796
imp 765 797
all 798
all 799
all 800
all 801
s 70
* 5 803
+ 804 1
* 17 805
s 806
s 69
* 808 803
= 807 809
all 810
all 811
all 812
= 59 112
imp 814 89
all 815
imp 816 89
imp 204 817
imp 220 818
all 819
* 6 127
s 821
* 822 1
* 410 17
s 824
= 823 825
imp 826 89
all 827
imp 828 89
imp 317 829
all 830
imp 831 89
all 832
imp 833 89
imp 820 834
imp 693 835
all 836
all 837
s 353
+ 299 5
* 839 840
+ 17 841
* 1 840
+ 843 17
* 844 253
+ 845 5
= 842 846
all 847
all 848
all 849
all 850
* 410 1
= 852 5
imp 853 89
all 854
imp 855 89
+ 232 5
= 857 416
imp 858 89
all 859
imp 860 89
imp 861 89
imp 414 862
imp 863 89
imp 856 864
imp 423 865
all 866
all 867
all 868
all 869
all 870
= 59 127
imp 872 89
all 873
imp 874 89
imp 727 875
imp 220 876
all 877
= 5 416
imp 879 89
all 880
imp 881 89
imp 882 89
imp 414 883
imp 884 89
= 169 232
imp 886 89
all 887
imp 888 89
* 168 464
s 890
= 7 891
imp 892 89
all 893
imp 894 89
* 1 891
+ 896 5
= 549 897
imp 898 89
all 899
imp 900 89
imp 901 89
imp 895 902
imp 903 89
= 112 897
imp 905 89
all 906
imp 907 89
imp 908 89
imp 895 909
imp 910 89
imp 904 911
imp 889 912
all 913
all 914
imp 915 89
imp 885 916
imp 917 89
imp 918 89
all 919
imp 920 89
imp 727 921
imp 878 922
imp 291 923
all 924
all 925
all 926
all 927
imp 394 769
all 929
all 930
all 931
all 932
= 128 5
imp 934 89
all 935
imp 936 89
* 168 127
s 938
= 7 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 5
= 112 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
imp 904 952
imp 889 953
all 954
all 955
imp 956 89
all 957
imp 958 89
imp 937 959
imp 734 960
imp 220 961
all 962
all 963
all 964
all 965
s 238
= 254 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
= 169 464
imp 981 89
all 982
imp 983 89
* 168 549
s 985
= 7 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 5
= 601 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
imp 999 394
imp 984 1000
all 1001
all 1002
imp 1003 89
imp 980 1004
imp 1005 89
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
all 1010
imp 1011 89
all 1012
all 1013
all 1014
all 1015
* 168 601
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
v n9
* 1 1018
+ 1024 5
= 1023 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1022 1030
imp 1031 89
imp 1032 904
imp 889 1033
all 1034
all 1035
= 169 112
imp 1037 89
all 1038
imp 1039 89
= 232 945
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 943 1045
imp 1046 89
imp 1047 904
imp 1040 1048
imp 1036 1049
all 1050
all 1051
all 1052
all 1053
all 1054
all 1055
all 1056
imp 984 565
all 1058
all 1059
imp 980 89
imp 1060 1061
imp 1062 89
imp 1063 89
imp 459 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
* 112 232
s 1073
+ 1074 1
= 1075 571
imp 1076 89
all 1077
imp 1078 89
+ 576 1073
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 1087 89
imp 568 1088
imp 1089 89
imp 1090 89
imp 459 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
imp 1072 1099
all 1100
all 1101
all 1102
* 5 232
s 1104
+ 1105 1
= 1106 470
imp 1107 89
all 1108
imp 1109 89
+ 475 1104
= 127 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 89
imp 1110 1116
imp 1117 89
imp 394 1118
imp 463 1119
all 1120
all 1121
imp 459 89
imp 1122 1123
imp 1124 89
imp 1125 89
imp 459 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
all 1134
= 169 51
imp 1136 89
all 1137
imp 1138 89
imp 1139 1119
all 1140
all 1141
* 443 5
s 1143
= 254 1144
imp 1145 89
all 1146
imp 1147 89
* 1 1144
+ 1149 112
= 17 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1148 1155
imp 1156 89
imp 1157 89
imp 1142 1158
imp 1159 89
imp 1160 89
imp 459 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
all 1169
imp 292 191
+ 148 1
= 1172 127
imp 1173 89
imp 298 1174
imp 1175 89
imp 1176 89
all 1177
imp 1178 89
imp 291 1179
imp 1180 89
imp 1171 1181
imp 1182 89
imp 1183 104
imp 311 1184
all 1185
all 1186
all 1187
all 1188
imp 335 311
all 1190
all 1191
all 1192
all 1193
= 51 0
imp 1195 191
= 216 51
imp 1197 89
all 1198
imp 1199 89
= 7 51
imp 1201 89
all 1202
imp 1203 89
+ 445 1
= 1205 17
imp 1206 89
imp 1204 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1200 1212
imp 1213 89
imp 1196 1214
imp 1215 89
= 1 5
imp 1216 1217
all 1218
all 1219
= 443 0
= 1 232
imp 1221 1222
= 216 443
imp 1224 89
all 1225
imp 1226 89
= 7 443
imp 1228 89
all 1229
imp 1230 89
* 443 1
+ 1232 5
= 1233 464
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1231 1238
imp 1239 89
imp 1227 1240
imp 1241 89
imp 1223 1242
imp 1243 89
= 112 0
imp 1221 1245
* 443 127
+ 1247 1
= 1248 464
imp 1249 89
imp 1231 1250
imp 1251 89
imp 1252 89
all 1253
imp 1254 89
imp 1227 1255
imp 1256 89
imp 1246 1257
imp 1258 89
= 127 0
imp 1221 1260
* 443 232
+ 1262 1
= 1263 549
imp 1264 89
imp 1231 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1227 1270
imp 1271 89
imp 1261 1272
imp 1273 89
= 1 464
imp 1221 1275
= 1233 549
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1231 1281
imp 1282 89
imp 1227 1283
imp 1284 89
imp 1276 1285
imp 1286 89
imp 1287 1249
imp 1274 1288
imp 1221 293
* 443 17
+ 1291 1
= 1292 601
imp 1293 89
imp 1231 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1227 1299
imp 1300 89
imp 1290 1301
imp 1302 89
= 1 549
imp 1221 1304
= 1233 601
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1231 1310
imp 1311 89
imp 1227 1312
imp 1313 89
imp 1305 1314
imp 1315 89
+ 1143 1
= 1317 549
imp 1316 1318
imp 1303 1319
all 1320
= 300 1023
imp 1322 89
imp 298 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
imp 291 1328
imp 1329 89
imp 294 1330
imp 1331 89
= 1 601
imp 292 1333
= 319 1023
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
imp 317 1339
imp 1340 89
imp 291 1341
imp 1342 89
imp 1334 1343
imp 1344 89
= 331 601
imp 1345 1346
imp 1332 1347
all 1348
all 1349
hyp
spec 347 232 1351
spec 1350 443 1352
spec 1321 112 1353
spec 1289 1 1354
imp 191 1260
+ 1104 1
= 1357 549
imp 1358 89
imp 226 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 220 1364
imp 1365 89
imp 1356 1366
imp 1367 89
* 5 443
s 1369
+ 1370 1
= 1371 470
imp 1372 89
all 1373
imp 1374 89
+ 475 1369
= 127 1376
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
imp 1375 1381
imp 1382 89
imp 394 1383
imp 1139 1384
all 1385
all 1386
s 443
+ 1388 1
= 1389 1144
imp 1390 89
all 1391
imp 1392 89
+ 1149 443
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1393 1399
imp 1400 89
imp 1401 89
imp 1387 1402
imp 1403 89
imp 1404 89
imp 459 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
s 549
+ 1414 1
= 1415 1144
imp 1416 89
all 1417
imp 1418 89
+ 1149 549
= 17 1420
imp 1421 89
all 1422
imp 1423 89
imp 1424 89
imp 1419 1425
imp 1426 89
imp 1427 89
imp 1387 1428
imp 1429 89
imp 1430 89
imp 459 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
s 601
+ 1440 1
= 1441 1144
imp 1442 89
all 1443
imp 1444 89
+ 1149 601
= 17 1446
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 1445 1451
imp 1452 89
imp 1453 89
imp 1387 1454
imp 1455 89
imp 1456 89
imp 459 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1387 1158
imp 1466 89
imp 1467 89
imp 459 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
= 232 1
imp 1476 1477
imp 1465 1478
= 231 1144
imp 1480 89
all 1481
imp 1482 89
+ 1149 127
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1483 1489
imp 1490 89
imp 1491 89
imp 1387 1492
imp 1493 89
imp 1494 89
imp 459 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1476 104
imp 1503 1504
all 1505
imp 600 1384
all 1507
all 1508
imp 1509 672
imp 1510 89
imp 1511 89
imp 459 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1509 636
imp 1521 89
imp 1522 89
imp 459 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 104
imp 1520 1532
all 1533
all 1534
spec 688 443 1351
spec 1535 51 1536
spec 1506 127 1537
spec 1479 443 1538
mp 1439 1539 1351
spec 1169 443 1351
mp 1413 1540 1541
subst 1368 127 443 1542 1351
mp 1259 1355 1543
imp 1221 104
= 169 443
imp 1546 89
all 1547
imp 1548 89
+ 1232 17
= 1550 5
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1549 1555
imp 1556 89
imp 1227 1557
imp 1558 89
imp 1545 1559
imp 1560 89
imp 1195 293
* 51 17
+ 1563 1
= 1564 464
imp 1565 89
imp 1204 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1200 1571
imp 1572 89
imp 1562 1573
imp 1574 89
= 1205 549
imp 1576 89
imp 1204 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1200 1582
imp 1583 89
imp 1196 1584
imp 1585 89
imp 1586 1275
spec 1219 232 1351
spec 1587 5 1588
imp 191 292
* 5 112
+ 1591 1
= 1592 549
imp 1593 89
imp 226 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 220 1599
imp 1600 89
imp 1590 1601
imp 1602 89
imp 463 1384
all 1604
all 1605
+ 233 1
= 1607 446
imp 1608 89
all 1609
imp 1610 89
+ 451 232
= 17 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 1619 89
imp 1606 1620
imp 1621 89
imp 1622 89
imp 459 1623
imp 1624 89
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
all 1629
imp 1630 89
imp 1606 500
imp 1632 89
imp 1633 89
imp 459 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 512
spec 514 443 1351
spec 1643 17 1644
mp 1631 1645 1351
subst 1603 17 51 1646 1351
mp 1575 1589 1647
subst 1561 5 232 1648 1351
mp 1244 1544 1649
intro 1650
intro 1651
intro 1652
intro 1653
intro 1654
gen 1655
gen 1656
gen 1657
gen 1658
gen 1659
gen 1660
intro 1661
= 1564 17
imp 1663 89
imp 1204 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1200 1669
imp 1670 89
imp 1562 1671
imp 1672 89
= 1564 112
imp 1674 89
imp 1204 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1200 1680
imp 1681 89
imp 1562 1682
imp 1683 89
= 1205 112
imp 1685 89
imp 1204 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1200 1691
imp 1692 89
imp 1196 1693
imp 1694 89
imp 1695 104
imp 1684 1696
= 1564 127
imp 1698 89
imp 1204 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1200 1704
imp 1705 89
imp 1562 1706
imp 1707 89
= 1205 127
imp 1709 89
imp 1204 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1200 1715
imp 1716 89
imp 1196 1717
imp 1718 89
imp 1719 104
imp 1708 1720
all 1721
= 300 232
imp 1723 89
imp 298 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
imp 291 1729
imp 1730 89
imp 294 1731
imp 1732 89
= 1172 232
imp 1734 89
imp 298 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 291 1740
imp 1741 89
imp 1171 1742
imp 1743 89
imp 1744 104
imp 1733 1745
all 1746
all 1747
spec 1188 5 1351
spec 1748 51 1749
spec 1722 1 1750
spec 1697 5 1751
mp 1216 1752 1351
+ 445 0
= 1754 5
imp 1755 89
imp 1200 1756
imp 1757 89
imp 1195 292
* 51 112
+ 1760 1
= 1761 112
imp 1762 89
imp 1204 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1200 1768
imp 1769 89
imp 1759 1770
imp 1771 89
imp 1666 1772
imp 1688 1708
all 1774
= 331 127
imp 1776 89
imp 317 1777
imp 1778 89
imp 1779 1733
all 1780
all 1781
spec 1193 5 1351
spec 1782 51 1783
spec 1775 5 1784
spec 1773 0 1785
spec 519 0 1351
mp 1200 1351 1787
+ 1563 0
= 1789 1
+ 5 0
add0 5
law 1792
+ 1 0
= 1789 1794
spec 56 5 1351
refl 1754
law 1797
subst 1795 445 5 1796 1798
subst 1790 1791 5 1793 1799
mp 1755 1788 1800
intro 1801
mp 1758 1786 1802
mp 1673 1753 1803
intro 1804
gen 1805
gen 1806
mp 1220 1662 1807
intro 1808
= 0 17
= 0 1
imp 1811 89
imp 220 1812
spec 189 0 1351
spec 1813 17 1814
= 216 168
imp 1816 89
all 1817
imp 1818 89
imp 186 220
imp 1819 1820
imp 108 220
imp 693 1822
all 1823
spec 125 51 1351
spec 1824 193 1825
spec 1821 17 1826
imp 97 519
spec 175 0 1351
spec 1828 1 1829
spec 97 1 1351
mp 97 1830 1831
mp 519 1827 1832
mp 317 1351 1351
intro 1834
intro 1835
mp 334 1351 1836
intro 1837
dne 1838
mp 317 1833 1839
mp 291 1815 1840
refl 17
law 1842
subst 312 17 0 1351 1843
mp 1810 1841 1844
intro 1845
dne 1846
intro 1847
mp 294 1351 1848
spec 305 1 1351
mp 335 1850 1351
intro 1851
intro 1852
mp 308 1849 1853
intro 1854
intro 1855
gen 1856
gen 1857
gen 1858
gen 1859
mp 1194 1809 1860
intro 1861
imp 292 89
mp 308 1351 1351
intro 1864
intro 1865
mp 310 1351 1866
intro 1867
dne 1868
imp 1810 89
= 2 112
imp 1871 89
all 1872
imp 1873 89
imp 1812 220
imp 97 1875
spec 210 0 1351
spec 1876 17 1877
spec 97 17 1351
mp 1874 1878 1879
refl 0
law 1881
subst 191 0 17 1351 1882
mp 292 1351 1883
intro 1884
mp 1870 1880 1885
mp 291 1869 1886
= 147 232
imp 1888 89
imp 268 1889
imp 1890 89
imp 1891 89
all 1892
imp 1245 293
imp 1893 89
imp 765 1895
imp 1896 89
imp 1894 1897
mp 1896 1351 1351
intro 1899
intro 1900
mp 1898 1351 1901
intro 1902
dne 1903
= 0 112
imp 1905 89
= 2 127
imp 1907 89
all 1908
imp 1909 89
spec 1876 112 1877
spec 97 112 1351
mp 1910 1911 1912
subst 191 0 112 1351 1882
mp 1245 1351 1914
intro 1915
mp 1906 1913 1916
mp 765 1904 1917
= 112 17
imp 1919 187
+ 259 5
= 1921 232
imp 1922 89
imp 889 1923
imp 1924 89
= 254 464
imp 1926 89
all 1927
imp 1928 89
* 232 127
+ 1930 17
= 1931 464
imp 1932 89
imp 1929 1933
imp 1934 89
= 7 464
imp 1936 89
all 1937
imp 1938 89
* 232 112
+ 1940 1
= 1941 464
imp 1942 89
imp 1939 1943
imp 1944 89
= 127 112
imp 1946 277
imp 1947 89
imp 1945 1948
imp 1935 1949
= 231 549
imp 1951 89
all 1952
imp 1953 89
* 464 232
+ 1955 112
= 1956 549
imp 1957 89
imp 1954 1958
imp 1959 89
= 7 549
imp 1961 89
all 1962
imp 1963 89
* 464 5
+ 1965 1
= 1966 549
imp 1967 89
imp 1964 1968
imp 1969 89
= 232 5
= 112 1
imp 1972 89
imp 1971 1973
imp 1974 89
imp 1970 1975
imp 1960 1976
all 1977
= 254 601
imp 1979 89
all 1980
imp 1981 89
* 549 464
+ 1983 17
= 1984 601
imp 1985 89
imp 1982 1986
imp 1987 89
= 7 601
imp 1989 89
all 1990
imp 1991 89
* 549 5
+ 1993 1
= 1994 601
imp 1995 89
imp 1992 1996
imp 1997 89
= 464 5
imp 1999 277
imp 2000 89
imp 1998 2001
imp 1988 2002
all 2003
all 2004
= 254 1023
imp 2006 89
all 2007
imp 2008 89
* 601 112
+ 2010 17
= 2011 1023
imp 2012 89
imp 2009 2013
imp 2014 89
= 7 1023
imp 2016 89
all 2017
imp 2018 89
* 601 5
+ 2020 1
= 2021 1023
imp 2022 89
imp 2019 2023
imp 2024 89
imp 2025 279
imp 2015 2026
all 2027
all 2028
all 2029
v n10
= 260 2031
imp 2032 89
imp 258 2033
imp 2034 89
= 270 2031
imp 2036 89
imp 268 2037
imp 2038 89
imp 2039 279
imp 2035 2040
all 2041
all 2042
all 2043
all 2044
spec 286 232 1351
spec 2045 127 2046
spec 2030 112 2047
spec 2005 5 2048
spec 1978 17 2049
spec 1950 1 2050
mp 1925 2051 1351
mp 1891 2052 1351
mp 1919 1351 1351
intro 2054
intro 2055
mp 1920 2053 2056
intro 2057
dne 2058
intro 2059
mp 1888 1351 1351
intro 2061
intro 2062
mp 1890 1351 2063
intro 2064
dne 2065
mp 1888 2060 2066
intro 2067
mp 268 1351 1351
intro 2069
intro 2070
mp 1890 1351 2071
intro 2072
dne 2073
mp 268 2068 2074
intro 2075
mp 1891 2076 1351
mp 1919 1351 2077
intro 2078
gen 2079
mp 1893 1918 2080
intro 2081
dne 2082
intro 2083
mp 301 1351 1351
intro 2085
intro 2086
mp 303 1351 2087
intro 2088
dne 2089
mp 301 2084 2090
intro 2091
mp 298 1351 1351
intro 2093
intro 2094
mp 303 1351 2095
intro 2096
dne 2097
mp 298 2092 2098
intro 2099
mp 304 2100 1351
mp 37 1351 2101
intro 2102
gen 2103
mp 306 1887 2104
intro 2105
dne 2106
mp 104 1351 2107
intro 2108
mp 1171 1351 1351
intro 2110
intro 2111
mp 1182 1351 2112
intro 2113
dne 2114
mp 292 2115 1351
refl 1
law 2117
subst 1217 1 0 2116 2118
mp 294 1351 1351
intro 2120
intro 2121
mp 310 1351 2122
intro 2123
dne 2124
mp 292 2125 1351
subst 276 0 1 2119 2126
mp 104 1351 2127
intro 2128
mp 1863 2109 2129
intro 2130
dne 2131
intro 2132
intro 2133
gen 2134
gen 2135
gen 2136
gen 2137
mp 1189 1862 2138
intro 2139
imp 1139 484
all 2141
all 2142
imp 2143 1158
imp 2144 89
imp 2145 89
imp 459 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
spec 56 1 1351
* 112 127
s 2156
+ 2157 1
= 2158 1144
imp 2159 89
all 2160
imp 2161 89
+ 1149 2156
= 17 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2162 2168
imp 2169 89
imp 2170 89
imp 2143 2171
imp 2172 89
imp 2173 89
imp 459 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 511 2182
spec 1102 1 1351
spec 1101 0 2184
spec 2183 51 2185
spec 1134 1 1351
mp 1134 2186 2187
subst 2154 55 1 2155 2188
gen 2189
mp 1170 2140 2190
intro 2191
= 51 452
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
imp 450 2197
imp 2198 89
= 51 387
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 385 2204
imp 2205 89
* 5 127
s 2207
+ 2208 1
= 2209 470
imp 2210 89
all 2211
imp 2212 89
+ 475 2207
= 51 2214
imp 2215 89
all 2216
imp 2217 89
imp 2218 89
imp 2213 2219
imp 2220 89
imp 2206 2221
imp 463 2222
all 2223
all 2224
imp 2199 89
imp 2225 2226
imp 2227 89
imp 2228 89
imp 2199 2229
imp 2230 89
imp 2231 89
all 2232
imp 2233 89
spec 1132 51 1351
* 51 51
s 2236
= 444 2237
imp 2238 89
all 2239
imp 2240 89
* 1 2237
+ 2242 51
= 51 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2241 2248
imp 2249 89
* 168 51
s 2251
= 7 2252
imp 2253 89
all 2254
imp 2255 89
* 1 2252
+ 2257 5
= 51 2258
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
imp 2256 2263
imp 2264 89
s 1591
+ 2266 1
* 468 51
s 2268
= 2267 2269
imp 2270 89
all 2271
imp 2272 89
* 1 2269
+ 2274 1591
= 51 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2273 2280
imp 2281 89
imp 2265 2282
imp 463 2283
all 2284
all 2285
imp 2250 89
imp 2286 2287
imp 2288 89
imp 2289 89
imp 2250 2290
imp 2291 89
spec 2232 51 1351
+ 443 0
= 2294 2237
spec 2239 0 1351
= 2294 1
+ 51 51
= 1 2237
= 2237 1
= 1 2298
= 2298 1
+ 51 0
s 2303
= 2304 193
add0 51
law 2306
refl 2304
law 2308
subst 2305 2303 51 2307 2309
addS 51 0
law 2311
subst 2302 2304 443 2310 2312
refl 2298
law 2314
subst 2301 2298 443 2313 2315
= 2237 193
spec 56 51 1351
refl 2237
law 2319
subst 2317 2236 51 2318 2320
subst 2300 443 2298 2316 2321
subst 2299 2237 2298 2322 2320
+ 2298 0
add0 2298
law 2325
= 2294 1794
refl 2294
law 2328
subst 2327 443 2298 2316 2329
subst 2297 2324 2298 2326 2330
subst 2297 2298 2237 2323 2331
mp 2295 2296 2332
intro 2333
mp 2241 1351 2334
* 0 2237
+ 2336 51
= 51 2337
spec 2245 0 1351
= 1 2337
= 2337 1
+ 0 51
spec 3 51 1351
+ 1 51
= 2337 2344
= 2336 1
* 0 2298
spec 49 2298 1351
= 2336 48
refl 2336
law 2350
subst 2349 2237 2298 2322 2351
subst 2346 2347 0 2348 2352
refl 2337
law 2354
subst 2345 2336 0 2353 2355
subst 2341 2342 51 2343 2356
subst 2340 2337 51 2357 2355
mp 2338 2339 2358
intro 2359
mp 2247 2335 2360
intro 2361
mp 2250 1351 2362
= 169 17
imp 2364 89
all 2365
imp 2366 89
spec 181 5 1351
= 2 17
imp 2369 89
all 2370
imp 2371 89
= 254 0
imp 2373 89
all 2374
imp 2375 89
= 254 5
imp 2377 89
all 2378
imp 2379 89
imp 97 2380
imp 2376 2381
= 231 17
imp 2383 89
all 2384
imp 2385 89
= 231 5
imp 2387 89
all 2388
imp 2389 89
imp 108 2390
imp 2386 2391
all 2392
spec 125 6 1351
spec 2393 0 2394
spec 2382 5 2395
mp 463 2396 1351
spec 97 5 1351
mp 2372 2397 2398
mp 2367 2368 2399
intro 2400
dne 2401
intro 2402
intro 2403
gen 2404
gen 2405
mp 2286 1351 2406
mp 2250 2407 2362
intro 2408
mp 2289 2363 2409
intro 2410
mp 2292 2293 2411
intro 2412
mp 2234 2235 2413
intro 2414
gen 2415
mp 1135 2192 2416
intro 2417
= 169 1414
imp 2419 89
all 2420
imp 2421 89
imp 2422 617
all 2423
all 2424
* 127 464
s 2426
+ 2427 1
s 233
* 2429 5
s 2430
= 2428 2431
imp 2432 89
all 2433
imp 2434 89
* 1 2431
+ 2436 2426
= 17 2437
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
imp 2435 2442
imp 2443 89
imp 2444 89
imp 2425 2445
imp 2446 89
imp 2447 89
imp 459 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
= 169 1440
imp 2457 89
all 2458
imp 2459 89
* 5 1023
s 2461
+ 2462 1
= 2463 470
imp 2464 89
all 2465
imp 2466 89
+ 475 2461
= 127 2468
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
imp 2467 2473
imp 2474 89
imp 394 2475
imp 2460 2476
all 2477
all 2478
* 232 549
s 2480
+ 2481 1
s 544
* 2483 5
s 2484
= 2482 2485
imp 2486 89
all 2487
imp 2488 89
* 1 2485
+ 2490 2480
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 89
imp 2479 2499
imp 2500 89
imp 2501 89
imp 459 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
= 7 782
imp 2511 89
all 2512
imp 2513 89
* 1 782
+ 2515 5
= 464 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2514 2521
imp 2522 89
imp 2523 394
imp 2460 2524
all 2525
all 2526
imp 2527 89
imp 2498 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
s 1414
* 2536 5
s 2537
= 254 2538
imp 2539 89
all 2540
imp 2541 89
* 1 2538
+ 2543 112
= 17 2544
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
imp 2542 2549
imp 2550 89
s 1023
= 169 2552
imp 2553 89
all 2554
imp 2555 89
imp 904 394
imp 2556 2557
all 2558
all 2559
imp 2560 89
imp 2551 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
* 17 127
= 1023 992
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
imp 990 2575
imp 2576 89
imp 2577 394
imp 984 2578
all 2579
all 2580
imp 2581 89
imp 980 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
all 2590
all 2591
spec 1015 5 1351
spec 2592 1 2593
spec 1013 253 2594
spec 2569 2570 2595
* 5 2031
s 2597
+ 2598 1
= 2599 470
imp 2600 89
all 2601
imp 2602 89
+ 475 2597
= 127 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2603 2609
imp 2610 89
imp 394 2611
imp 2556 2612
all 2613
all 2614
* 464 601
s 2616
+ 2617 1
= 2618 2538
imp 2619 89
all 2620
imp 2621 89
+ 2543 2616
= 17 2623
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
imp 2622 2628
imp 2629 89
imp 2630 89
imp 2615 2631
imp 2632 89
imp 2633 89
imp 459 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
s 2031
= 169 2643
imp 2644 89
all 2645
imp 2646 89
v n11
* 5 2648
s 2649
+ 2650 1
= 2651 470
imp 2652 89
all 2653
imp 2654 89
+ 475 2649
= 127 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2655 2661
imp 2662 89
imp 394 2663
imp 2647 2664
all 2665
all 2666
* 549 1023
s 2668
+ 2669 1
s 1440
* 2671 5
s 2672
= 2670 2673
imp 2674 89
all 2675
imp 2676 89
* 1 2673
+ 2678 2668
= 17 2679
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2686 89
imp 2667 2687
imp 2688 89
imp 2689 89
imp 459 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
= 112 452
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 450 2703
imp 2704 89
= 232 387
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 385 2710
imp 2711 89
= 232 2604
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2603 2717
imp 2718 89
imp 2712 2719
imp 2556 2720
all 2721
all 2722
= 112 2623
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2622 2728
imp 2729 89
imp 2730 89
imp 2723 2731
imp 2732 89
imp 2733 89
imp 2705 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
spec 2696 5 1351
spec 2737 1 1351
s 1760
= 444 2742
imp 2743 89
all 2744
imp 2745 89
* 1 2742
+ 2747 51
= 127 2748
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
imp 2746 2753
imp 2754 89
= 216 544
imp 2756 89
all 2757
imp 2758 89
= 216 1414
imp 2760 89
all 2761
imp 2762 89
* 51 127
s 2764
= 7 2765
imp 2766 89
all 2767
imp 2768 89
* 1 2765
+ 2770 5
= 232 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
s 1563
= 7 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 5
= 112 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
imp 2778 2792
imp 2763 2793
spec 2526 0 1351
spec 2794 51 2795
spec 519 232 1351
mp 2759 2796 2797
mp 2755 2798 1351
mp 459 1351 2799
= 5 549
imp 2801 89
= 169 601
imp 2803 89
all 2804
imp 2805 89
* 468 232
s 2807
= 2463 2808
imp 2809 89
all 2810
imp 2811 89
* 1 2808
+ 2813 2461
= 464 2814
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
imp 2812 2819
imp 2820 89
+ 468 1
= 2822 1440
imp 2823 89
all 2824
imp 2825 89
s 253
+ 2827 1
= 2828 2552
imp 2829 89
all 2830
imp 2831 89
* 2827 464
s 2833
= 7 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 5
= 549 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
* 2827 127
s 2848
= 7 2849
imp 2850 89
all 2851
imp 2852 89
* 1 2849
+ 2854 5
= 232 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2853 2860
imp 2861 89
imp 2847 2862
imp 2832 2863
* 1 601
imp 999 2523
imp 2647 2866
all 2867
spec 2868 6 1351
spec 2864 2865 2869
= 2828 6
imp 2871 89
all 2872
imp 2873 89
imp 2380 2874
spec 175 6 1351
spec 2875 549 2876
mp 2806 2877 1351
mp 2826 2870 2878
* 253 464
s 2880
= 7 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 5
= 549 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
= 2599 2834
imp 2895 89
all 2896
imp 2897 89
+ 2839 2597
= 549 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2898 2904
imp 2905 89
imp 2894 2906
imp 2009 2907
= 169 2031
imp 2909 89
all 2910
imp 2911 89
* 468 549
s 2913
= 2651 2914
imp 2915 89
all 2916
imp 2917 89
* 1 2914
+ 2919 2649
= 601 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2918 2925
imp 2926 89
imp 999 2927
imp 2912 2928
all 2929
spec 2930 5 1351
spec 2908 1 2931
mp 2806 2932 1351
all 2868
s 2648
= 169 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 1033
all 2940
all 2941
= 254 2552
imp 2943 89
all 2944
imp 2945 89
imp 435 2894
imp 2946 2947
imp 2942 2948
v n12
s 2950
= 169 2951
imp 2952 89
all 2953
imp 2954 89
* 168 1023
s 2956
= 7 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 5
= 2031 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 2970 999
imp 2955 2971
all 2972
all 2973
imp 2523 999
imp 2647 2975
imp 2974 2976
all 2977
* 168 2031
s 2979
= 7 2980
imp 2981 89
all 2982
imp 2983 89
* 1 2980
+ 2985 5
= 2648 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
imp 2984 2991
imp 2992 89
imp 2993 1032
imp 889 2994
all 2995
all 2996
imp 904 1032
imp 1040 2998
imp 2997 2999
all 3000
all 3001
* 168 2648
s 3003
= 7 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 5
= 2950 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
= 2031 897
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 895 3022
imp 3023 89
imp 3017 3024
imp 889 3025
all 3026
all 3027
= 601 945
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 943 3033
imp 3034 89
imp 3035 2970
imp 1040 3036
imp 3028 3037
all 3038
all 3039
all 3040
* 168 2950
s 3042
= 7 3043
imp 3044 89
all 3045
imp 3046 89
v n13
* 1 3043
+ 3049 5
= 3048 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3047 3055
imp 3056 89
imp 3057 904
imp 889 3058
all 3059
all 3060
imp 1047 2993
imp 1040 3062
imp 3061 3063
all 3064
all 3065
all 3066
all 3067
v n14
= 3069 1025
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 1022 3074
imp 3075 89
imp 3076 904
imp 889 3077
all 3078
all 3079
= 2950 897
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
imp 895 3085
imp 3086 89
imp 1047 3087
imp 1040 3088
imp 3080 3089
all 3090
all 3091
all 3092
all 3093
all 3094
spec 1056 232 1351
spec 3095 127 3096
spec 3068 112 3097
spec 3041 17 3098
spec 3002 1414 3099
spec 2978 5 3100
spec 2949 1 3101
mp 2934 3102 1351
mp 2460 3103 1351
mp 394 3104 1351
mp 2523 2933 3105
mp 2821 2879 3106
intro 3107
= 25 601
imp 3109 89
all 3110
imp 3111 89
imp 277 2380
imp 121 3113
spec 210 5 1351
spec 3114 549 3115
= 254 6
imp 3117 89
all 3118
imp 3119 89
imp 3120 121
spec 715 5 1351
spec 3121 549 3122
mp 2460 3123 1351
mp 3112 3116 3124
mp 2802 3125 1351
mp 2806 3108 3126
mp 2475 1351 3127
intro 3128
* 17 2031
s 3130
+ 3131 1
s 6
* 3133 127
s 3134
= 3132 3135
imp 3136 89
all 3137
imp 3138 89
* 1 3135
+ 3140 3130
= 232 3141
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
imp 3139 3146
imp 3147 89
= 1 17
refl 5
law 3150
subst 3149 5 549 1351 3151
s 2552
* 3153 127
s 3154
= 2599 3155
imp 3156 89
all 3157
imp 3158 89
* 1 3155
+ 3160 2597
= 232 3161
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
imp 3159 3166
imp 3167 89
* 1440 112
s 3169
= 7 3170
imp 3171 89
all 3172
imp 3173 89
* 1 3170
+ 3175 5
= 127 3176
imp 3177 89
all 3178
imp 3179 89
imp 3180 89
imp 3174 3181
imp 3182 89
= 1415 3170
imp 3184 89
all 3185
imp 3186 89
+ 3175 549
= 127 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3187 3193
imp 3194 89
* 2552 127
s 3196
= 1441 3197
imp 3198 89
all 3199
imp 3200 89
* 1 3197
+ 3202 601
= 232 3203
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
imp 3201 3208
imp 3209 89
= 7 3197
imp 3211 89
all 3212
imp 3213 89
+ 3202 5
= 232 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3214 3220
imp 3221 89
= 549 1
imp 3222 3223
imp 3210 3224
* 2643 232
s 3226
= 169 3227
imp 3228 89
all 3229
imp 3230 89
* 1 3227
+ 3232 17
= 464 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3231 3238
imp 3239 89
= 7 3227
imp 3241 89
all 3242
imp 3243 89
+ 3232 5
= 464 3245
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
imp 3244 3250
imp 3251 89
imp 3252 104
imp 3240 3253
all 3254
= 169 2881
imp 3256 89
all 3257
imp 3258 89
+ 2886 17
= 549 3260
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
imp 3259 3265
imp 3266 89
imp 2894 104
imp 3267 3268
all 3269
all 3270
= 601 416
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
imp 414 3276
imp 3277 89
= 601 428
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 427 3283
imp 3284 89
imp 3285 104
imp 3278 3286
all 3287
all 3288
all 3289
spec 441 112 1351
spec 3290 17 3291
spec 3271 549 3292
spec 3255 464 3293
spec 3225 1 3294
* 1440 232
s 3296
= 1415 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 549
= 464 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
= 1441 1440
imp 3311 89
all 3312
imp 3313 89
+ 2552 1
= 3315 2552
imp 3316 89
all 3317
imp 3318 89
* 2552 464
s 3320
= 7 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 5
= 549 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
imp 3334 3222
imp 3319 3335
spec 2868 549 1351
spec 3336 464 3337
spec 92 1414 1351
mp 3314 3338 3339
mp 3310 3340 1351
mp 3195 3295 3341
= 169 822
imp 3343 89
all 3344
imp 3345 89
* 1 822
+ 3347 17
= 232 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
subst 3355 5 549 1351 1351
mp 3183 3342 3356
subst 3168 464 1 3357 1351
subst 3148 549 5 3152 3358
mp 2475 1351 3359
intro 3360
mp 2802 3129 3361
intro 3362
dne 3363
intro 3364
intro 3365
gen 3366
gen 3367
mp 2479 1351 3368
mp 2498 3369 1351
intro 3370
mp 2501 2800 3371
intro 3372
mp 2504 2741 3373
intro 3374
mp 2739 2740 3375
intro 3376
intro 3377
mp 2527 1351 1351
intro 3379
intro 3380
mp 2529 1351 3381
intro 3382
dne 3383
mp 2527 3378 3384
intro 3385
mp 2498 1351 1351
intro 3387
intro 3388
mp 2529 1351 3389
intro 3390
dne 3391
mp 2498 3386 3392
intro 3393
mp 2530 3394 1351
mp 2698 1351 3395
intro 3396
gen 3397
mp 2532 1351 3398
intro 3399
dne 3400
mp 2642 1351 3401
intro 3402
gen 3403
mp 2535 2596 3404
intro 3405
dne 3406
intro 3407
mp 980 1351 1351
intro 3409
intro 3410
mp 1062 1351 3411
intro 3412
dne 3413
mp 980 3408 3414
intro 3415
mp 1060 1351 1351
intro 3417
intro 3418
mp 1062 1351 3419
intro 3420
dne 3421
mp 1060 3416 3422
intro 3423
mp 1063 1351 1351
intro 3425
intro 3426
mp 1065 1351 3427
intro 3428
dne 3429
mp 1063 3424 3430
intro 3431
mp 459 1351 1351
intro 3433
intro 3434
mp 1065 1351 3435
intro 3436
dne 3437
mp 459 3432 3438
intro 3439
mp 1066 3440 1351
mp 2510 1351 3441
intro 3442
gen 3443
mp 1068 1351 3444
intro 3445
dne 3446
mp 2456 1351 3447
intro 3448
gen 3449
mp 1071 1351 3450
intro 3451
dne 3452
intro 3453
gen 3454
gen 3455
gen 3456
mp 1103 2418 3457
intro 3458
* 253 549
s 3460
= 7 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 5
= 601 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 89
all 3475
imp 1032 89
all 3477
imp 3478 89
= 2031 387
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 385 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
all 3489
spec 542 464 1351
spec 3490 232 3491
spec 3479 5 3492
= 169 3461
imp 3494 89
all 3495
imp 3496 89
+ 3466 17
= 601 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3497 3503
imp 3504 89
* 230 601
s 3506
= 7 3507
imp 3508 89
all 3509
imp 3510 89
* 1 3507
+ 3512 5
= 1023 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3511 3518
imp 3519 89
= 169 785
imp 3521 89
all 3522
imp 3523 89
* 1 785
+ 3525 17
= 464 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
= 7 785
imp 3534 89
all 3535
imp 3536 89
+ 3525 5
= 464 3538
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
imp 3537 3543
imp 3544 89
* 230 464
s 3546
= 169 3547
imp 3548 89
all 3549
imp 3550 89
* 1 3547
+ 3552 17
= 549 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
imp 3551 3558
imp 3559 89
= 7 3547
imp 3561 89
all 3562
imp 3563 89
+ 3552 5
= 549 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3572 104
imp 3560 3573
* 233 549
s 3575
= 169 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 17
= 601 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
= 7 3576
imp 3590 89
all 3591
imp 3592 89
+ 3581 5
= 601 3594
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
imp 3593 3599
imp 3600 89
imp 3601 104
imp 3589 3602
all 3603
* 253 601
s 3605
= 169 3606
imp 3607 89
all 3608
imp 3609 89
* 1 3606
+ 3611 17
= 1023 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3610 3617
imp 3618 89
= 7 3606
imp 3620 89
all 3621
imp 3622 89
+ 3611 5
= 1023 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3623 3629
imp 3630 89
imp 3631 104
imp 3619 3632
all 3633
all 3634
= 2031 416
imp 3636 89
all 3637
imp 3638 89
imp 3639 89
imp 414 3640
imp 3641 89
= 2031 428
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
imp 427 3647
imp 3648 89
imp 3649 104
imp 3642 3650
all 3651
all 3652
all 3653
spec 441 232 1351
spec 3654 127 3655
spec 3635 17 3656
spec 3604 1 3657
spec 3574 5 3658
= 254 127
imp 3660 89
all 3661
imp 3662 89
= 231 232
imp 3664 89
all 3665
imp 3666 89
imp 3520 3572
imp 3667 3668
imp 984 2971
all 3670
spec 3671 17 1351
spec 3669 1 3672
mp 3663 3673 1351
mp 3474 3674 1351
mp 3545 3659 3675
mp 3533 3676 1351
subst 3520 1 5 3677 1351
mp 3505 1351 3678
intro 3679
gen 3680
mp 3476 3493 3681
intro 3682
dne 3683
intro 3684
intro 3685
intro 3686
gen 3687
gen 3688
gen 3689
gen 3690
gen 3691
gen 3692
gen 3693
mp 1057 3459 3694
intro 3695
imp 769 731
imp 220 3697
all 3698
+ 232 17
+ 3700 1
= 3701 5
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
imp 3699 3706
imp 3707 89
imp 3708 89
imp 220 3709
imp 3710 89
imp 3711 89
all 3712
+ 464 112
+ 3714 1
= 3715 5
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
imp 734 3720
imp 3721 89
imp 3722 89
imp 220 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
spec 744 113 1351
spec 3728 5 3729
imp 1032 394
imp 600 3731
all 3732
all 3733
imp 3734 89
imp 671 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 999 952
imp 984 3744
all 3745
all 3746
imp 3747 89
all 3748
+ 232 1
= 3750 5
imp 3751 89
all 3752
imp 3753 89
= 8 232
imp 3755 89
all 3756
imp 3757 89
imp 3758 731
imp 220 3759
all 3760
+ 464 1
= 3762 5
imp 3763 89
all 3764
imp 3765 89
imp 1032 952
imp 600 3767
all 3768
all 3769
imp 3770 89
all 3771
imp 3772 89
imp 3766 3773
imp 3761 3774
imp 220 3775
+ 549 1
= 3777 5
imp 3778 89
all 3779
imp 3780 89
imp 2970 952
imp 889 3782
all 3783
all 3784
imp 3785 89
all 3786
imp 3787 89
imp 3781 3788
imp 734 3789
imp 220 3790
all 3791
+ 601 1
= 3793 5
imp 3794 89
all 3795
imp 3796 89
= 2648 897
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 895 3802
imp 3803 89
imp 3804 952
imp 889 3805
all 3806
all 3807
imp 3808 89
all 3809
imp 3810 89
imp 3797 3811
imp 734 3812
imp 220 3813
all 3814
all 3815
spec 965 127 1351
spec 3816 112 3817
spec 3792 17 3818
spec 3776 1 3819
mp 220 3820 1351
mp 3699 3821 1351
= 3750 3700
imp 3823 89
all 3824
imp 3825 89
= 3762 3714
imp 3827 89
all 3828
imp 3829 89
imp 3719 3766
imp 3830 3831
= 3777 17
imp 3833 89
all 3834
imp 3835 89
imp 108 3781
imp 3836 3837
all 3838
+ 127 5
spec 125 127 1351
spec 3839 3840 3841
spec 3832 1 3842
= 3840 3840
spec 3824 5 1351
refl 3840
law 3846
mp 3844 3845 3847
intro 3848
mp 3826 3843 3849
mp 3705 3850 1351
mp 3754 3822 3851
* 544 5
s 3853
= 1607 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 232
= 17 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
imp 2970 394
imp 2806 3868
all 3869
all 3870
imp 3871 89
imp 3867 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
* 233 112
s 3881
= 231 3882
imp 3883 89
all 3884
imp 3885 89
* 1 3882
+ 3887 127
= 5 3888
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
imp 3886 3893
imp 3894 89
= 127 2516
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
imp 2514 3900
imp 3901 89
= 112 2516
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
imp 2514 3907
imp 3908 89
imp 3902 3909
imp 600 3910
all 3911
all 3912
imp 3913 89
imp 3895 3914
imp 3915 89
imp 3916 89
all 3917
imp 3758 817
imp 220 3919
all 3920
= 8 464
imp 3922 89
all 3923
imp 3924 89
imp 3925 875
imp 220 3926
all 3927
* 544 127
s 3929
= 169 3930
imp 3931 89
all 3932
imp 3933 89
* 1 3930
+ 3935 17
= 5 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
imp 3934 3941
imp 3942 89
= 232 897
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
imp 895 3948
imp 3949 89
imp 3950 911
imp 2806 3951
all 3952
all 3953
imp 3954 89
imp 3943 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 727 3960
imp 3928 3961
imp 291 3962
imp 727 773
imp 220 3964
all 3965
= 5 3526
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
imp 3524 3971
imp 3972 89
= 464 992
imp 3974 89
all 3975
imp 3976 89
imp 3977 89
imp 990 3978
imp 3979 89
= 112 992
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 990 3985
imp 3986 89
imp 3980 3987
imp 889 3988
all 3989
all 3990
imp 3991 89
imp 3973 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 769 3997
imp 3966 3998
imp 765 3999
all 4000
spec 927 1 1351
spec 926 5 4002
spec 4001 112 4003
spec 3963 17 4004
mp 693 4005 1351
mp 3921 4006 1351
= 3715 17
imp 4008 89
all 4009
imp 4010 89
= 113 3714
imp 4012 89
all 4013
imp 4014 89
+ 549 127
= 128 4016
imp 4017 89
all 4018
imp 4019 89
+ 4016 1
= 4021 5
imp 4022 89
all 4023
imp 4024 89
imp 4025 937
imp 4020 4026
= 3750 17
imp 4028 89
all 4029
imp 4030 89
imp 108 3754
imp 4031 4032
all 4033
spec 125 17 1351
spec 4034 3700 4035
spec 4027 5 4036
+ 17 232
= 4038 3700
spec 4013 232 1351
+ 1 112
= 113 4041
spec 15 17 1351
spec 4042 232 4043
mp 4039 4040 4044
intro 4045
mp 4015 4037 4046
mp 4011 4047 1351
mp 117 4007 4048
+ 544 1
* 1414 5
s 4051
= 4050 4052
imp 4053 89
all 4054
imp 4055 89
* 1 4052
+ 4057 464
= 17 4058
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
imp 4056 4063
imp 4064 89
= 169 1023
imp 4066 89
all 4067
imp 4068 89
imp 2993 394
imp 4069 4070
all 4071
all 4072
imp 4073 89
imp 4065 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
spec 4080 1 1351
imp 1032 3909
imp 600 4084
all 4085
all 4086
imp 4087 89
imp 3895 4088
imp 4089 89
spec 3875 17 1351
mp 3895 1351 1351
= 232 2887
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 2885 4097
imp 4098 89
= 127 2887
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 2885 4104
imp 4105 89
imp 4099 4106
imp 1982 4107
= 232 992
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 990 4113
imp 4114 89
imp 3980 4115
imp 4069 4116
all 4117
spec 4118 5 1351
spec 4108 1 4119
mp 600 4120 1351
* 253 1023
s 4122
= 7 4123
imp 4124 89
all 4125
imp 4126 89
* 1 4123
+ 4128 5
= 2031 4129
imp 4130 89
all 4131
imp 4132 89
imp 4133 89
imp 4127 4134
imp 4135 89
imp 4136 4099
imp 1982 4137
imp 2993 3980
imp 4069 4139
all 4140
spec 4141 5 1351
spec 4138 1 4142
mp 600 4143 1351
mp 1032 4144 1351
mp 3902 4121 4145
intro 4146
intro 4147
gen 4148
gen 4149
mp 4087 4092 4150
intro 4151
mp 4090 4091 4152
intro 4153
mp 3877 4083 4154
intro 4155
intro 4156
mp 3913 1351 1351
intro 4158
intro 4159
mp 3915 1351 4160
intro 4161
dne 4162
mp 3913 4157 4163
intro 4164
intro 4092
intro 4166
mp 3915 1351 4167
intro 4168
dne 4169
mp 3895 4165 4170
intro 4171
mp 3916 4172 1351
mp 4082 1351 4173
intro 4174
gen 4175
mp 3918 4049 4176
intro 4177
dne 4178
mp 3880 1351 4179
intro 4180
gen 4181
mp 3749 3852 4182
intro 4183
dne 4184
intro 4185
mp 3705 1351 1351
intro 4187
intro 4188
mp 3707 1351 4189
intro 4190
dne 4191
mp 3705 4186 4192
intro 4193
mp 3699 1351 1351
intro 4195
intro 4196
mp 3707 1351 4197
intro 4198
dne 4199
mp 3699 4194 4200
intro 4201
mp 3708 1351 1351
intro 4203
intro 4204
mp 3710 1351 4205
intro 4206
dne 4207
mp 3708 4202 4208
intro 4209
mp 220 1351 1351
intro 4211
intro 4212
mp 3710 1351 4213
intro 4214
dne 4215
mp 220 4210 4216
intro 4217
mp 3711 4218 1351
mp 3743 1351 4219
intro 4220
gen 4221
mp 3713 3730 4222
intro 4223
dne 4224
gen 4225
gen 4226
gen 4227
gen 4228
mp 1016 3696 4229
intro 4230
= 169 127
imp 4232 89
all 4233
imp 4234 89
imp 999 3909
imp 4235 4236
all 4237
all 4238
imp 4239 89
all 4240
imp 4241 89
imp 727 4242
all 4243
= 25 17
imp 4245 89
all 4246
imp 4247 89
spec 4243 5 1351
spec 92 5 1351
mp 4248 4249 4250
intro 4251
= 169 230
imp 4253 89
all 4254
imp 4255 89
imp 4256 4236
all 4257
all 4258
imp 4259 89
all 4260
imp 4261 89
imp 317 4262
imp 4243 4263
all 4264
imp 463 953
all 4266
all 4267
imp 4268 89
all 4269
imp 4270 89
imp 2372 4271
ind 4243
= 0 387
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
imp 385 4278
imp 4279 89
imp 2523 4280
imp 463 4281
all 4282
all 4283
spec 4269 0 1351
mp 4284 4285 2406
intro 4286
intro 4287
mp 4272 4273 4288
mp 727 1351 1351
= 169 233
imp 4291 89
all 4292
imp 4293 89
imp 1032 911
imp 4294 4295
all 4296
all 4297
imp 4298 89
all 4299
imp 4300 89
imp 2894 89
all 4302
imp 999 89
all 4304
imp 4305 89
= 1023 387
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
imp 385 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
all 4316
spec 542 232 1351
spec 4317 127 4318
spec 4306 5 4319
imp 2970 3987
imp 548 4321
all 4322
all 4323
imp 4324 89
all 4325
imp 4326 89
* 230 232
s 4328
= 169 4329
imp 4330 89
all 4331
imp 4332 89
* 1 4329
+ 4334 17
= 5 4335
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
imp 4333 4340
imp 4341 89
imp 4115 3987
imp 984 4343
all 4344
all 4345
imp 4346 89
imp 4342 4347
imp 4348 89
imp 4349 89
all 4350
= 216 232
imp 4352 89
all 4353
imp 4354 89
= 59 464
imp 4356 89
all 4357
imp 4358 89
imp 3758 4359
imp 220 4360
all 4361
* 233 464
s 4363
= 169 4364
imp 4365 89
all 4366
imp 4367 89
* 1 4364
+ 4369 17
= 5 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4368 4375
imp 4376 89
= 464 1025
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 1022 4382
imp 4383 89
= 112 1025
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 1022 4389
imp 4390 89
imp 4384 4391
imp 600 4392
all 4393
all 4394
imp 4395 89
imp 4377 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 3758 4401
imp 4362 4402
imp 4355 4403
= 216 464
imp 4405 89
all 4406
imp 4407 89
= 59 549
imp 4409 89
all 4410
imp 4411 89
imp 727 4412
imp 220 4413
all 4414
= 5 3498
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 3497 4420
imp 4421 89
= 549 2963
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 2961 4427
imp 4428 89
= 112 2963
imp 4430 89
all 4431
imp 4432 89
imp 4433 89
imp 2961 4434
imp 4435 89
imp 4429 4436
imp 889 4437
all 4438
all 4439
imp 4440 89
imp 4422 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 3925 4446
imp 4415 4447
imp 4408 4448
all 4449
= 601 897
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
imp 895 4455
imp 4456 89
imp 4457 911
imp 889 4458
all 4459
all 4460
imp 4461 89
imp 885 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 727 4467
imp 878 4468
imp 291 4469
all 4470
all 4471
spec 927 5 1351
spec 4472 112 4473
spec 4450 17 4474
spec 4404 1 4475
mp 765 4476 1351
= 8 549
imp 4478 89
all 4479
imp 4480 89
imp 4481 4359
imp 220 4482
spec 4483 1 1351
mp 220 4484 1351
= 128 464
imp 4486 89
all 4487
imp 4488 89
= 25 232
imp 4490 89
all 4491
imp 4492 89
imp 3754 108
imp 4493 4494
spec 125 1 1351
spec 124 112 4496
spec 4495 232 4497
mp 769 4498 1351
mp 4489 4499 1351
mp 3925 4485 4500
intro 4501
intro 4502
gen 4503
mp 776 4477 4504
= 3777 127
imp 4506 89
all 4507
imp 4508 89
imp 3797 108
imp 3112 4510
spec 124 464 4496
spec 4511 112 4512
* 230 549
s 4514
= 7 4515
imp 4516 89
all 4517
imp 4518 89
* 1 4515
+ 4520 5
= 601 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4519 4526
imp 4527 89
= 8 601
imp 4529 89
all 4530
imp 4531 89
imp 4528 4532
= 8 1023
imp 4534 89
all 4535
imp 4536 89
imp 1032 4537
all 4538
= 8 2031
imp 4540 89
all 4541
imp 4542 89
imp 3486 4543
all 4544
all 4545
spec 932 464 1351
spec 4546 232 4547
spec 4539 17 4548
spec 4533 1 4549
mp 2894 4550 1351
mp 4481 4513 4551
mp 4509 4552 1351
mp 769 4505 4553
imp 2993 4391
imp 2422 4555
all 4556
all 4557
imp 4558 89
all 4559
imp 4560 89
spec 4559 1 1351
= 5 232
imp 4563 89
= 254 549
imp 4565 89
all 4566
imp 4567 89
= 464 3624
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
imp 3623 4573
imp 4574 89
= 127 3624
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 3623 4580
imp 4581 89
imp 4575 4582
imp 4568 4583
= 232 2963
imp 4585 89
all 4586
imp 4587 89
imp 4588 89
imp 2961 4589
imp 4590 89
imp 4429 4591
imp 2806 4592
all 4593
spec 4594 5 1351
spec 4584 1 4595
mp 984 4596 1351
* 253 2031
s 4598
= 7 4599
imp 4600 89
all 4601
imp 4602 89
* 1 4599
+ 4604 5
= 2648 4605
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
imp 4603 4610
imp 4611 89
imp 4612 4575
imp 4568 4613
imp 3017 4429
imp 2806 4615
all 4616
spec 4617 5 1351
spec 4614 1 4618
mp 984 4619 1351
mp 2970 4620 1351
mp 4115 4597 4621
intro 4622
= 25 464
imp 4624 89
all 4625
imp 4626 89
spec 3114 232 3115
spec 3121 232 3122
mp 548 4629 1351
mp 4627 4628 4630
mp 4564 4631 1351
mp 984 4623 4632
mp 3987 1351 4633
intro 4634
* 6 601
s 4636
= 169 4637
imp 4638 89
all 4639
imp 4640 89
* 1 4637
+ 4642 17
= 127 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4641 4648
imp 4649 89
subst 3149 5 232 1351 3151
* 544 1023
s 4652
= 7 4653
imp 4654 89
all 4655
imp 4656 89
* 1 4653
+ 4658 5
= 2031 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4657 4664
imp 4665 89
* 1414 601
s 4667
= 7 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 5
= 127 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
= 231 4653
imp 4682 89
all 4683
imp 4684 89
+ 4658 127
= 2031 4686
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
imp 4685 4691
imp 4692 89
* 1414 2031
s 4694
= 1607 4695
imp 4696 89
all 4697
imp 4698 89
* 1 4695
+ 4700 232
= 2648 4701
imp 4702 89
all 4703
imp 4704 89
imp 4705 89
imp 4699 4706
imp 4707 89
= 7 4695
imp 4709 89
all 4710
imp 4711 89
+ 4700 5
= 2648 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
= 127 1
imp 4720 4721
imp 4708 4722
* 1440 2648
s 4724
= 169 4725
imp 4726 89
all 4727
imp 4728 89
* 1 4725
+ 4730 17
= 2950 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4729 4736
imp 4737 89
= 7 4725
imp 4739 89
all 4740
imp 4741 89
+ 4730 5
= 2950 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4742 4748
imp 4749 89
imp 4750 104
imp 4738 4751
all 4752
* 253 2950
s 4754
= 169 4755
imp 4756 89
all 4757
imp 4758 89
* 1 4755
+ 4760 17
= 3048 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 89
imp 4759 4766
imp 4767 89
= 7 4755
imp 4769 89
all 4770
imp 4771 89
+ 4760 5
= 3048 4773
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
imp 4772 4778
imp 4779 89
imp 4780 104
imp 4768 4781
all 4782
all 4783
= 3069 416
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 414 4789
imp 4790 89
= 3069 428
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 427 4796
imp 4797 89
imp 4798 104
imp 4791 4799
all 4800
all 4801
all 4802
spec 441 1023 1351
spec 4803 601 4804
spec 4784 232 4805
spec 4753 112 4806
spec 4723 1 4807
mp 4693 4808 1351
mp 4666 4809 1351
subst 4681 112 1 4810 1351
intro 4811
* 6 2031
s 4813
= 169 4814
imp 4815 89
all 4816
imp 4817 89
* 1 4814
+ 4819 17
= 2648 4820
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
imp 4818 4825
imp 4826 89
refl 232
law 4828
subst 1275 232 5 4651 4829
subst 4827 5 232 4830 1351
mp 4666 4812 4831
subst 4650 232 5 4651 4832
mp 3987 1351 4833
intro 4834
mp 4564 4635 4835
intro 4836
dne 4837
intro 4838
intro 4839
gen 4840
gen 4841
mp 4324 4562 4842
intro 4843
intro 4844
mp 4346 1351 1351
intro 4846
intro 4847
mp 4348 1351 4848
intro 4849
dne 4850
mp 4346 4845 4851
intro 4852
mp 4342 1351 1351
intro 4854
intro 4855
mp 4348 1351 4856
intro 4857
dne 4858
mp 4342 4853 4859
intro 4860
mp 4349 4861 1351
mp 4561 1351 4862
intro 4863
gen 4864
mp 4351 4554 4865
intro 4866
dne 4867
mp 4327 1351 4868
intro 4869
gen 4870
mp 4303 4320 4871
intro 4872
dne 4873
mp 4301 1351 4874
intro 4875
gen 4876
mp 4241 4290 4877
intro 4878
dne 4879
intro 4880
= 25 168
imp 4882 89
all 4883
imp 4884 89
imp 186 108
imp 4885 4886
spec 124 193 4496
spec 4887 17 4888
spec 102 1 1351
mp 102 4889 4890
mp 317 4891 1351
mp 727 4881 4892
intro 4893
intro 4894
gen 4895
mp 4265 4289 4896
mp 4244 4252 4897
intro 4898
intro 4899
intro 4900
gen 4901
gen 4902
gen 4903
gen 4904
mp 966 4231 4905
intro 4906
mp 391 1351 1351
intro 4908
intro 4909
mp 393 1351 4910
intro 4911
dne 4912
+ 5 386
= 4914 127
spec 4491 386 1351
* 5 410
+ 17 4917
= 4918 1
refl 127
law 4920
subst 1222 127 387 1351 4921
= 25 42
spec 15 5 1351
spec 4923 386 4924
subst 4919 387 127 4922 4925
mp 4915 4916 4926
intro 4927
mp 4493 1351 4928
intro 4929
gen 4930
mp 390 4913 4931
intro 4932
dne 4933
intro 4934
gen 4935
gen 4936
gen 4937
gen 4938
mp 933 4907 4939
intro 4940
* 6 232
s 4942
* 4943 1
* 4329 17
s 4945
= 4944 4946
imp 4947 89
all 4948
imp 4949 89
imp 298 4950
all 4951
imp 4952 89
all 4953
imp 204 773
imp 220 4955
all 4956
* 6 464
s 4958
* 4959 1
* 2881 17
s 4961
= 4960 4962
imp 4963 89
all 4964
imp 4965 89
imp 317 4966
all 4967
imp 4968 89
all 4969
imp 4970 89
imp 4957 4971
imp 765 4972
spec 837 17 1351
spec 4973 5 4974
mp 291 4975 1351
mp 878 4976 1351
= 254 4329
imp 4978 89
all 4979
imp 4980 89
+ 4334 112
= 5 4982
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
imp 4981 4987
imp 4988 89
imp 999 3987
imp 984 4990
all 4991
all 4992
imp 4993 89
imp 4989 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
* 410 5
s 5000
* 409 232
+ 5002 17
* 5001 5003
+ 232 5004
= 5005 416
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 414 5010
imp 5011 89
* 4364 112
s 5013
* 4363 549
+ 5015 127
* 5014 5016
+ 549 5017
= 5018 897
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 895 5023
imp 5024 89
imp 904 5025
imp 889 5026
all 5027
all 5028
imp 5029 89
imp 5012 5030
imp 5031 89
s 395
* 380 127
+ 5034 5
* 5033 5035
+ 127 5036
spec 4997 5037 1351
= 25 409
imp 5039 89
all 5040
imp 5041 89
imp 121 3120
spec 175 5 1351
spec 5043 380 5044
= 128 409
imp 5046 89
all 5047
imp 5048 89
= 25 127
imp 5050 89
all 5051
imp 5052 89
= 113 232
imp 5054 89
all 5055
imp 5056 89
imp 3754 121
imp 5057 5058
= 128 17
imp 5060 89
all 5061
imp 5062 89
imp 108 937
imp 5063 5064
all 5065
spec 125 5 1351
spec 5066 112 5067
spec 5059 380 5068
mp 5053 5069 1351
+ 2764 1
= 5071 409
imp 5072 89
all 5073
imp 5074 89
= 128 2764
imp 5076 89
all 5077
imp 5078 89
* 51 232
= 3750 5080
imp 5081 89
all 5082
imp 5083 89
+ 5080 1
= 5085 5
imp 5086 89
all 5087
imp 5088 89
imp 5089 3754
imp 5084 5090
= 3762 17
imp 5092 89
all 5093
imp 5094 89
imp 108 3766
imp 5095 5096
all 5097
spec 125 112 1351
spec 5098 1760 5099
spec 5091 380 5100
= 112 1760
imp 4721 3754
spec 110 112 1351
spec 5103 1760 5104
= 1 2764
spec 56 112 1351
refl 1760
law 5108
subst 5106 1760 112 5107 5109
mp 5102 5105 5110
mp 5079 5101 5111
= 128 127
imp 5113 89
all 5114
imp 5115 89
= 216 253
imp 5117 89
all 5118
imp 5119 89
= 216 230
imp 5121 89
all 5122
imp 5123 89
= 5085 238
imp 5125 89
all 5126
imp 5127 89
imp 3754 5128
imp 5124 5129
= 216 233
imp 5131 89
all 5132
imp 5133 89
= 1564 621
imp 5135 89
all 5136
imp 5137 89
imp 108 5138
imp 5134 5139
all 5140
= 1564 148
imp 5142 89
all 5143
imp 5144 89
imp 108 5145
imp 291 5146
all 5147
all 5148
spec 157 51 1351
spec 5149 168 5150
spec 5141 112 5151
spec 5130 112 5152
spec 519 17 1351
mp 5120 5153 5154
spec 92 112 1351
mp 5116 5155 5156
mp 5075 5112 5157
mp 5049 5070 5158
mp 5042 5045 5159
mp 414 1351 5160
* 1 5035
+ 5162 127
* 5163 381
+ 5164 5
= 5037 5165
spec 5007 5163 1351
s 852
* 5168 5003
+ 232 5169
* 1 5003
+ 5171 232
* 5172 410
+ 5173 17
= 5170 5174
* 4329 1
s 5176
* 4328 464
+ 5178 5
* 5177 5179
+ 464 5180
* 1 5179
+ 5182 464
* 5183 4329
+ 5184 5
= 5181 5185
all 5186
* 4364 1
s 5188
* 4363 17
+ 5190 5
* 5189 5191
+ 17 5192
* 1 5191
+ 5194 17
* 5195 4364
+ 5196 5
= 5193 5197
all 5198
all 5199
spec 850 380 1351
spec 5200 127 5201
spec 5187 5 5202
spec 5175 1 5203
mp 5166 5167 5204
intro 5205
mp 5009 5161 5206
intro 5207
mp 5012 1351 5208
* 891 1
= 5210 5017
imp 5211 89
all 5212
imp 5213 89
* 3461 1
= 5215 5
imp 5216 89
all 5217
imp 5218 89
+ 601 5
= 5220 3498
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 3497 5225
imp 5226 89
imp 5219 5227
imp 3505 5228
+ 5178 112
* 4946 5230
= 169 3507
imp 5232 89
all 5233
imp 5234 89
+ 3512 17
= 1023 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
* 3507 1
= 5244 5
imp 5245 89
all 5246
imp 5247 89
+ 1023 5
= 5249 5236
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5235 5254
imp 5255 89
imp 5248 5256
imp 5243 5257
all 5258
= 169 4123
imp 5260 89
all 5261
imp 5262 89
+ 4128 17
= 2031 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
* 4123 1
= 5272 5
imp 5273 89
all 5274
imp 5275 89
+ 2031 5
= 5277 5264
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5263 5282
imp 5283 89
imp 5276 5284
imp 5271 5285
all 5286
all 5287
= 2648 416
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 414 5293
imp 5294 89
+ 2648 5
= 5296 416
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 414 5301
imp 5302 89
imp 856 5303
imp 5295 5304
all 5305
all 5306
all 5307
spec 870 464 1351
spec 5308 232 5309
spec 5288 5 5310
spec 5259 1 5311
spec 5229 5231 5312
mp 904 5313 1351
= 5210 5014
imp 5315 89
all 5316
imp 5317 89
* 544 549
s 5319
* 5320 127
s 5321
= 5215 5322
imp 5323 89
all 5324
imp 5325 89
* 5322 5
= 5215 5327
imp 5328 89
all 5329
imp 5330 89
imp 5326 5331
= 5244 17
imp 5333 89
all 5334
imp 5335 89
= 5244 69
imp 5337 89
all 5338
imp 5339 89
imp 5336 5340
all 5341
spec 712 4943 1351
spec 5342 4946 5343
spec 5332 5230 5344
* 6 549
s 5346
* 5347 1
= 5348 5322
imp 5349 89
all 5350
imp 5351 89
imp 1939 5352
spec 5353 5 1351
mp 889 5354 1351
mp 5318 5345 5355
mp 5214 5314 5356
intro 5357
intro 5358
gen 5359
gen 5360
mp 5029 5209 5361
intro 5362
mp 5032 5038 5363
intro 5364
mp 4999 1351 5365
intro 5366
gen 5367
mp 4954 4977 5368
intro 5369
dne 5370
intro 5371
intro 5372
intro 5373
gen 5374
gen 5375
gen 5376
gen 5377
mp 928 4941 5378
intro 5379
mp 414 1351 1351
intro 5381
intro 5382
mp 422 1351 5383
intro 5384
dne 5385
mp 414 1351 5386
mp 420 1351 1351
intro 5388
intro 5389
mp 422 1351 5390
intro 5391
dne 5392
+ 464 17
= 5394 4982
imp 5395 89
all 5396
imp 5397 89
= 5176 17
imp 5399 89
all 5400
+ 549 112
+ 4369 127
= 5402 5403
imp 5404 89
all 5405
imp 5406 89
* 8 4329
+ 5408 112
= 5394 5409
spec 5405 8 1351
* 18 4364
+ 5412 127
= 4041 5413
* 5 4329
+ 5415 112
refl 464
law 5417
subst 1304 464 5416 1351 5418
* 17 4364
+ 5420 127
+ 5421 1
= 5422 5413
* 4364 5
= 1 5424
refl 5176
law 5426
subst 5425 5176 17 1351 5427
subst 312 17 5176 5428 1843
+ 5421 5424
= 5430 1
* 127 232
* 1 5432
* 1 232
* 5 5432
+ 1104 112
+ 5435 5436
+ 5 5437
+ 5434 5438
+ 5433 5439
+ 1 5440
= 1 5413
= 5413 1
+ 5435 1104
+ 5 5444
+ 5434 5445
+ 5433 5446
+ 1 5447
+ 5448 112
* 232 464
* 5 5450
* 17 5450
* 17 464
+ 5452 5453
+ 17 5454
+ 465 5455
+ 5451 5456
+ 5 5457
+ 5458 127
= 5459 1
+ 5447 112
+ 1 5461
+ 5457 127
+ 5 5463
= 5464 8
= 5463 1
+ 5446 112
+ 5433 5467
+ 5456 127
+ 5451 5469
+ 5451 1
= 5470 5471
= 5469 1
+ 5445 112
+ 5434 5474
+ 5455 127
+ 465 5476
+ 465 1
= 5477 5478
= 5476 1
+ 5444 112
+ 5 5481
+ 5454 127
+ 17 5483
= 5484 25
+ 5454 1
+ 5453 1
+ 5452 5487
= 5486 5488
* 464 549
* 112 5490
+ 5491 5
+ 5492 1
+ 5491 8
= 5493 5494
all 5495
spec 23 5435 1351
spec 5496 1104 5497
spec 5489 112 5498
refl 5482
law 5500
subst 5485 5481 5437 5499 5501
+ 5455 1
+ 17 5486
= 5503 5504
+ 112 8
= 159 5506
all 5507
spec 23 5 1351
spec 5508 5444 5509
spec 5505 112 5510
subst 5480 5482 5438 5502 5511
refl 5475
law 5513
subst 5479 5474 5438 5512 5514
+ 5456 1
+ 465 5503
= 5516 5517
* 17 549
+ 5519 5
+ 5520 1
+ 5519 8
= 5521 5522
all 5523
spec 23 5434 1351
spec 5524 5445 5525
spec 5518 112 5526
subst 5473 5475 5439 5515 5527
refl 5468
law 5529
subst 5472 5467 5439 5528 5530
+ 5457 1
+ 5451 5516
= 5532 5533
* 17 5490
+ 5535 5
+ 5536 1
+ 5535 8
= 5537 5538
all 5539
spec 23 5433 1351
spec 5540 5446 5541
spec 5534 112 5542
subst 5466 5468 5440 5531 5543
refl 5462
law 5545
subst 5465 5461 5440 5544 5546
+ 5458 1
+ 5 5532
= 5548 5549
spec 23 1 1351
spec 22 5447 5551
spec 5550 112 5552
subst 5460 5462 5441 5547 5553
+ 1 127
= 5413 5555
= 5412 1
+ 5432 232
+ 51 5558
* 13 5559
+ 5 17
+ 5450 464
+ 51 5562
* 5561 5563
= 5564 1
+ 5433 5434
+ 1 5566
+ 5567 5445
+ 5451 465
+ 5 5569
+ 5570 5455
= 5571 1
+ 5566 5445
+ 1 5573
+ 5569 5455
+ 5 5575
= 5576 8
+ 5569 1
+ 5451 5478
= 5578 5579
spec 5540 5434 5541
spec 5580 5445 5581
refl 5574
law 5583
subst 5577 5573 5447 5582 5584
+ 5570 1
+ 5 5578
= 5586 5587
spec 22 5566 5551
spec 5588 5445 5589
subst 5572 5574 5448 5585 5590
* 1 5559
* 5 5559
+ 5592 5593
* 5 5563
* 17 5563
+ 5595 5596
= 5597 1
+ 5567 5593
+ 5570 5596
= 5600 5586
= 5596 1
* 5 51
* 5 5558
+ 5603 5604
* 17 51
* 17 5562
+ 5606 5607
= 5608 1
+ 5 5604
+ 17 5607
= 5611 25
+ 5450 1
* 17 5613
+ 5452 70
= 5614 5615
* 112 8
+ 148 318
= 5617 5618
all 5619
spec 74 5 1351
spec 5620 5432 5621
spec 5616 232 5622
refl 5610
law 5624
subst 5612 5604 5444 5623 5625
+ 1 5607
= 5608 5627
spec 53 5 1351
refl 5605
law 5630
subst 5628 5603 5 5629 5631
subst 5609 5610 5445 5626 5632
* 17 216
+ 5606 70
= 5634 5635
spec 5620 51 5621
spec 5636 5558 5637
subst 5602 5605 5445 5633 5638
refl 5599
law 5640
subst 5601 5593 5445 5639 5641
+ 1 5596
= 5597 5643
= 5595 1
* 1 5558
+ 52 5646
* 5 5562
+ 5603 5648
= 5649 1
+ 1 5646
+ 5 5648
= 5652 8
* 5 5613
+ 5451 59
= 5654 5655
spec 74 1 1351
spec 73 5432 5657
spec 5656 232 5658
refl 5651
law 5660
subst 5653 5646 5566 5659 5661
+ 1 5648
= 5649 5663
spec 53 1 1351
refl 5647
law 5666
subst 5664 52 1 5665 5667
subst 5650 5651 5567 5662 5668
* 5 216
+ 5603 59
= 5670 5671
spec 73 51 5657
spec 5672 5558 5673
subst 5645 5647 5567 5669 5674
refl 5594
law 5676
subst 5644 5592 5567 5675 5677
subst 5598 5599 5568 5642 5678
* 5561 1
+ 59 70
= 5680 5681
spec 80 1 1351
spec 79 5 5683
spec 5682 5559 5684
subst 5565 5594 5568 5679 5685
subst 5565 5568 5448 5591 5686
* 13 4329
* 5561 4364
= 5689 5680
= 4364 1
+ 5558 51
+ 5562 51
= 5693 1
+ 51 232
+ 5432 5695
+ 5450 216
+ 51 5613
= 5697 5698
+ 5490 8
+ 5490 1
+ 5 5701
= 5700 5702
all 5703
spec 34 5432 1351
spec 5704 51 5705
spec 5699 232 5706
+ 232 51
+ 5432 5708
+ 464 51
+ 5450 5710
= 5711 5613
+ 1 464
= 3762 5713
spec 15 232 1351
spec 5714 51 5715
refl 5709
law 5717
subst 5712 5708 5695 5716 5718
+ 5562 1
+ 5450 3762
= 5720 5721
+ 5490 5
+ 5723 1
= 5724 5700
all 5725
spec 23 5432 1351
spec 5726 232 5727
spec 5722 51 5728
subst 5694 5709 5696 5719 5729
subst 5694 5696 5559 5707 5730
s 5558
= 1 5693
+ 5558 0
s 5734
+ 5562 0
s 5736
= 5737 193
add0 5558
law 5739
refl 5735
law 5741
subst 5738 5734 5558 5740 5742
addS 5558 0
law 5744
subst 5694 5735 5732 5743 5745
refl 5692
law 5747
subst 5733 5692 5732 5746 5748
= 4364 193
= 4363 1
+ 51 127
* 5752 232
* 5695 464
= 5754 1
+ 232 5432
spec 5714 5432 5715
+ 5080 5432
* 51 464
+ 5759 5450
+ 1 5450
= 5760 5761
spec 56 232 1351
refl 5758
law 5764
subst 5762 5080 232 5763 5765
* 5695 1
* 232 1
+ 55 5768
= 5767 5769
+ 51 5
* 5771 1
+ 55 59
= 5772 5773
all 5774
spec 80 51 1351
spec 5775 127 5776
spec 5770 232 5777
subst 5755 5758 5756 5766 5778
subst 5755 5756 5558 5757 5779
* 1 464
= 4363 5781
= 233 1
+ 127 51
+ 1 232
= 3750 5785
spec 15 127 1351
spec 5786 51 5787
= 1 5708
= 5708 1
+ 127 0
s 5791
+ 232 0
s 5793
= 5794 193
add0 127
law 5796
refl 5792
law 5798
subst 5795 5791 127 5797 5799
addS 127 0
law 5801
subst 5790 5792 230 5800 5802
refl 5784
law 5804
subst 5789 5784 230 5803 5805
subst 5783 5784 5752 5788 5806
refl 4328
law 5808
subst 5782 230 5752 5807 5809
subst 5751 5753 5558 5780 5810
refl 4329
law 5812
subst 5750 4328 5558 5811 5813
subst 5691 5732 5692 5749 5814
subst 5691 5692 5559 5731 5815
refl 5688
law 5817
subst 5690 4329 5559 5816 5818
= 5412 4369
spec 4923 1 4924
refl 5408
law 5822
subst 5820 8 13 5821 5823
subst 5557 5688 5560 5819 5824
subst 5557 5560 5448 5687 5825
refl 5409
law 5827
subst 5556 5408 5448 5826 5828
subst 5443 5449 5441 5554 5829
subst 5442 5409 5441 5830 5828
+ 5438 5567
+ 5453 127
+ 5452 5833
+ 17 5834
+ 5835 5570
= 5836 1
+ 5434 5437
+ 5433 5838
+ 1 5839
+ 5 5840
+ 465 5834
+ 5451 5842
+ 5 5843
+ 17 5844
= 5845 1
+ 5 5839
+ 1 5847
+ 17 5843
+ 5 5849
= 5850 8
= 5849 1
+ 5 5838
+ 5433 5853
+ 17 5842
+ 5451 5855
= 5856 5471
+ 17 5478
+ 465 25
= 5858 5859
+ 5 113
= 5506 5861
all 5862
spec 34 5 1351
spec 5863 5434 5864
spec 5860 5437 5865
refl 5854
law 5867
subst 5857 5853 5439 5866 5868
+ 17 5471
+ 5451 25
= 5870 5871
spec 5863 5433 5864
spec 5872 5838 5873
subst 5852 5854 5440 5869 5874
refl 5848
law 5876
subst 5851 5847 5440 5875 5877
spec 5863 1 5864
spec 32 5839 5879
subst 5846 5848 5441 5878 5880
+ 5437 5567
+ 5 5882
+ 5834 5570
+ 17 5884
= 5885 25
= 5884 1
+ 5434 5436
+ 5433 5888
+ 1 5889
+ 5435 5890
+ 465 5833
+ 5451 5892
+ 5 5893
+ 5452 5894
= 5895 1
+ 5435 5889
+ 1 5897
+ 5452 5893
+ 5 5899
= 5900 8
= 5899 1
+ 5435 5888
+ 5433 5903
+ 5452 5892
+ 5451 5905
= 5906 5471
+ 5452 5478
+ 5452 1
+ 465 5909
= 5908 5910
+ 5491 1
+ 5 5912
= 5494 5913
all 5914
spec 34 5435 1351
spec 5915 5434 5916
spec 5911 5436 5917
refl 5904
law 5919
subst 5907 5903 5838 5918 5920
+ 5452 5471
+ 5451 5909
= 5922 5923
spec 5915 5433 5916
spec 5924 5888 5925
subst 5902 5904 5839 5921 5926
refl 5898
law 5928
subst 5901 5897 5839 5927 5929
+ 5452 8
+ 5 5909
= 5931 5932
spec 5915 1 5916
spec 5933 5889 5934
subst 5896 5898 5840 5930 5935
+ 5436 5567
+ 5435 5937
+ 5833 5570
+ 5452 5939
= 5940 5909
= 5939 1
+ 5434 112
+ 5433 5943
+ 1 5944
+ 1104 5945
+ 465 127
+ 5451 5947
+ 5 5948
+ 5453 5949
= 5950 1
+ 1104 5944
+ 1 5952
+ 5453 5948
+ 5 5954
= 5955 8
= 5954 1
+ 1104 5943
+ 5433 5958
+ 5453 5947
+ 5451 5960
= 5961 5471
+ 5453 5478
+ 465 5487
= 5963 5964
* 112 549
+ 5966 8
+ 5966 1
+ 5 5968
= 5967 5969
all 5970
spec 34 1104 1351
spec 5971 5434 5972
spec 5965 112 5973
refl 5959
law 5975
subst 5962 5958 5888 5974 5976
+ 5453 5471
+ 5451 5487
= 5978 5979
spec 5971 5433 5972
spec 5980 5943 5981
subst 5957 5959 5889 5977 5982
refl 5953
law 5984
subst 5956 5952 5889 5983 5985
+ 5453 8
+ 5 5487
= 5987 5988
spec 5971 1 5972
spec 5989 5944 5990
subst 5951 5953 5890 5986 5991
+ 112 5567
+ 1104 5993
+ 127 5570
+ 5453 5995
= 5996 5487
= 5995 1
+ 112 5566
+ 1 5999
+ 127 5569
+ 5 6001
= 6002 8
= 6001 1
+ 112 5434
+ 5433 6005
+ 127 465
+ 5451 6007
= 6008 5471
= 128 5555
spec 15 112 1351
spec 6010 5434 6011
refl 6006
law 6013
subst 6009 6005 5943 6012 6014
+ 127 5471
+ 5451 128
= 6016 6017
+ 232 8
+ 5 3750
= 6019 6020
all 6021
spec 34 112 1351
spec 6022 5433 6023
spec 6018 5434 6024
subst 6004 6006 5944 6015 6025
refl 6000
law 6027
subst 6003 5999 5944 6026 6028
+ 127 8
+ 5 128
= 6030 6031
spec 6022 1 6023
spec 6032 5566 6033
subst 5998 6000 5945 6029 6034
refl 5994
law 6036
subst 5997 5993 5945 6035 6037
+ 5833 1
+ 5453 128
= 6039 6040
+ 5966 5
+ 6042 1
= 6043 5967
all 6044
spec 23 1104 1351
spec 6045 112 6046
spec 6041 5567 6047
subst 5942 5994 5946 6038 6048
subst 5942 5946 5890 5992 6049
refl 5938
law 6051
subst 5941 5937 5890 6050 6052
+ 5834 1
+ 5452 6039
= 6054 6055
spec 5496 5436 5497
spec 6056 5567 6057
subst 5887 5938 5891 6053 6058
subst 5887 5891 5840 5936 6059
refl 5883
law 6061
subst 5886 5882 5840 6060 6062
+ 5835 1
+ 17 6054
= 6064 6065
spec 5508 5437 5509
spec 6066 5567 6067
subst 5837 5883 5841 6063 6068
subst 5837 5841 5441 5881 6069
+ 5438 5176
+ 5835 5424
= 6072 6064
= 5424 1
* 5559 1
* 5563 5
= 6076 1
* 5558 1
+ 55 6078
* 5562 5
+ 445 6080
= 6081 1
+ 1 6078
+ 5 6080
= 6084 8
= 6080 1
* 5432 1
+ 6087 5768
* 5450 5
+ 6089 1965
= 6090 1
+ 5433 5768
+ 5451 1965
= 6093 5471
* 464 1
= 6095 5781
spec 66 232 1351
spec 6096 1 6097
refl 6092
law 6099
subst 6094 5768 5434 6098 6100
+ 1 1965
= 6090 6102
= 6089 1
* 127 5434
* 232 465
= 6106 1
* 1 127
* 6108 232
* 1104 1
* 5 5768
= 6110 6111
spec 86 1 1351
spec 85 127 6113
spec 6112 232 6114
* 127 1
* 6116 232
* 232 5
* 6118 464
= 6119 5781
= 5768 5434
spec 66 127 1351
spec 6121 1 6122
refl 6117
law 6124
subst 6120 6116 6108 6123 6125
= 1 6119
* 6118 1
* 232 59
= 6128 6129
* 1965 1
* 464 59
= 6131 6132
all 6133
spec 86 127 1351
spec 6134 1 6135
spec 6130 232 6136
subst 6127 6117 6105 6137 6125
subst 6107 6117 6109 6126 6138
subst 6107 6109 5433 6115 6139
* 127 5768
* 232 1965
= 6142 5768
refl 6141
law 6144
subst 6143 5768 5434 6098 6145
* 5450 1
* 232 6095
= 6147 6148
spec 6134 232 6135
spec 6149 1 6150
subst 6104 6141 6105 6146 6151
subst 6104 6105 5433 6140 6152
refl 6088
law 6154
subst 6103 6087 5433 6153 6155
subst 6091 6092 5566 6101 6156
* 5562 1
+ 6147 6095
= 6158 6159
* 5723 1
* 5490 1
+ 6162 59
= 6161 6163
all 6164
spec 80 5432 1351
spec 6165 232 6166
spec 6160 1 6167
subst 6086 6088 5566 6157 6168
refl 6083
law 6170
subst 6085 6078 5566 6169 6171
+ 1 6080
= 6081 6173
refl 6079
law 6175
subst 6174 55 1 2155 6176
subst 6082 6083 5567 6172 6177
* 5563 1
+ 55 6158
= 6179 6180
spec 5775 5558 5776
spec 6181 1 6182
subst 6077 6079 5567 6178 6183
= 5424 64
subst 6185 4329 5559 5816 5427
subst 6074 6075 5567 6184 6186
refl 6071
law 6188
subst 6073 5176 5567 6187 6189
+ 1 5424
= 5430 6191
= 5421 1
= 5421 5555
= 5420 1
= 5420 70
refl 5415
law 6197
subst 6196 4329 5559 5816 6198
subst 6195 5593 5445 5639 6199
refl 5416
law 6201
subst 6194 5415 5445 6200 6202
subst 6193 5474 5438 5512 6203
+ 5416 5176
refl 6205
law 6206
subst 6192 5416 5438 6204 6207
subst 5431 6071 5832 6190 6208
subst 5431 5832 5441 6070 6209
subst 5431 5441 5409 5831 6210
subst 5423 5176 17 5429 6211
subst 5414 5416 464 5419 6212
mp 5410 5411 6213
intro 6214
mp 5407 1351 6215
intro 6216
gen 6217
mp 5401 1351 6218
intro 6219
dne 6220
mp 5398 1351 6221
intro 6222
gen 6223
mp 419 5393 6224
intro 6225
dne 6226
mp 861 5387 6227
intro 6228
intro 6229
intro 6230
gen 6231
gen 6232
gen 6233
gen 6234
gen 6235
mp 871 5380 6236
intro 6237
* 967 260
+ 112 6239
= 6240 1
* 1 1591
* 17 112
* 1 6243
* 112 112
* 17 6245
* 1 6246
+ 17 6243
+ 5 6248
+ 6247 6249
+ 6244 6250
+ 6242 6251
+ 64 6252
* 5 260
+ 6254 112
* 6255 230
+ 6256 17
= 1 6257
= 6257 1
+ 6247 6248
+ 6244 6260
+ 6242 6261
+ 64 6262
+ 6263 5
* 5 17
* 5 2570
* 5 2156
* 127 127
* 112 6268
* 5 6269
+ 112 2156
+ 6270 6271
+ 6267 6272
+ 6266 6273
+ 6265 6274
+ 6275 17
= 6276 1
+ 6262 5
+ 64 6278
+ 6274 17
+ 6265 6280
+ 6265 1
= 6281 6282
= 6280 1
+ 6261 5
+ 6242 6285
+ 6273 17
+ 6266 6287
+ 6266 1
= 6288 6289
= 6287 1
+ 6260 5
+ 6244 6292
+ 6272 17
+ 6267 6294
+ 6267 1
= 6295 6296
= 6294 1
+ 6248 5
+ 6247 6299
+ 6271 17
+ 6270 6301
+ 6270 1
= 6302 6303
= 6301 1
+ 5 6243
+ 17 6306
+ 112 25
+ 17 113
= 6308 6309
all 6032
spec 34 17 1351
spec 6311 5 6312
spec 6310 6243 6313
+ 6243 5
+ 17 6315
+ 2156 17
+ 112 6317
= 6318 113
+ 2156 1
+ 1 2156
= 6320 6321
spec 15 6243 1351
spec 6322 5 6323
refl 6316
law 6325
subst 6319 6315 6306 6324 6326
+ 6271 1
+ 112 6320
= 6328 6329
+ 3840 1
= 6331 6030
all 6332
spec 23 17 1351
spec 6333 6243 6334
spec 6330 5 6335
subst 6305 6316 6307 6327 6336
subst 6305 6307 6249 6314 6337
refl 6300
law 6339
subst 6304 6299 6249 6338 6340
+ 6272 1
+ 6270 6328
= 6342 6343
* 232 232
* 127 6345
* 17 6346
+ 6347 5
+ 6348 1
+ 6347 8
= 6349 6350
all 6351
spec 23 6247 1351
spec 6352 6248 6353
spec 6344 5 6354
subst 6298 6300 6250 6341 6355
refl 6293
law 6357
subst 6297 6292 6250 6356 6358
+ 6273 1
+ 6267 6342
= 6360 6361
* 17 5432
+ 6363 5
+ 6364 1
+ 6363 8
= 6365 6366
all 6367
spec 23 6244 1351
spec 6368 6260 6369
spec 6362 5 6370
subst 6291 6293 6251 6359 6371
refl 6286
law 6373
subst 6290 6285 6251 6372 6374
+ 6274 1
+ 6266 6360
= 6376 6377
* 17 1073
+ 6379 5
+ 6380 1
+ 6379 8
= 6381 6382
all 6383
spec 23 6242 1351
spec 6384 6261 6385
spec 6378 5 6386
subst 6284 6286 6252 6375 6387
refl 6279
law 6389
subst 6283 6278 6252 6388 6390
+ 6275 1
+ 6265 6376
= 6392 6393
+ 6315 1
+ 6243 8
= 6395 6396
all 6397
spec 23 64 1351
spec 6398 6262 6399
spec 6394 5 6400
subst 6277 6279 6253 6391 6401
= 6257 42
= 6256 1
+ 6244 17
+ 64 6405
+ 51 112
* 6406 6407
+ 6267 112
+ 6265 6409
* 6410 5752
= 6411 1
+ 64 6242
+ 6413 6261
+ 6265 6266
+ 6415 1
+ 6265 6289
= 6416 6417
spec 6398 6242 6399
spec 6418 6261 6419
* 64 6407
* 6405 6407
+ 6421 6422
* 6265 5752
* 6409 5752
+ 6424 6425
= 6426 1
+ 6413 6422
+ 6415 6425
= 6429 6416
= 6425 1
+ 6244 6247
+ 6432 6248
+ 6267 6270
+ 6434 1
+ 6267 6303
= 6435 6436
spec 6368 6247 6369
spec 6437 6248 6438
* 6244 6407
* 17 6407
+ 6440 6441
* 6267 5752
* 112 5752
+ 6443 6444
= 6445 1
+ 6432 6441
+ 6434 6444
= 6448 6435
= 6444 1
+ 5606 6243
* 112 51
+ 6452 2156
= 6453 6321
spec 53 17 1351
refl 6451
law 6456
subst 6454 5606 17 6455 6457
* 112 216
+ 6452 318
= 6459 6460
* 127 8
+ 269 6116
= 6462 6463
all 6464
spec 74 17 1351
spec 6465 51 6466
spec 6461 112 6467
subst 6450 6451 6248 6458 6468
refl 6447
law 6470
subst 6449 6441 6248 6469 6471
+ 1 6444
= 6445 6473
= 6443 1
* 6244 51
* 6244 112
+ 6476 6477
* 6267 51
* 6267 127
+ 6479 6480
= 6481 1
+ 6244 6477
+ 6267 6480
= 6484 6296
= 6480 1
* 6243 112
* 1 6487
* 2156 127
* 5 6489
= 6490 59
* 2156 1
* 112 6116
= 6492 6493
* 269 1
* 127 59
= 6495 6496
all 6497
spec 86 17 1351
spec 6498 112 6499
spec 6494 112 6500
refl 6488
law 6502
subst 6491 6487 6246 6501 6503
* 6267 1
* 5 6492
= 6505 6506
spec 85 6243 6113
spec 6507 112 6508
subst 6486 6488 6247 6504 6509
refl 6483
law 6511
subst 6485 6477 6247 6510 6512
+ 1 6480
= 6481 6514
spec 53 6244 1351
refl 6478
law 6517
subst 6515 6476 6244 6516 6518
subst 6482 6483 6432 6513 6519
* 6267 216
+ 6479 6505
= 6521 6522
* 6363 8
* 6363 5
* 6363 1
+ 6525 6526
= 6524 6527
all 6528
spec 74 6244 1351
spec 6529 51 6530
spec 6523 112 6531
subst 6475 6478 6432 6520 6532
refl 6442
law 6534
subst 6474 6440 6432 6533 6535
subst 6446 6447 6433 6472 6536
* 6409 1
+ 6505 318
= 6538 6539
* 6364 1
+ 6526 59
= 6541 6542
all 6543
spec 80 6244 1351
spec 6544 17 6545
spec 6540 6407 6546
subst 6431 6442 6433 6537 6547
subst 6431 6433 6261 6439 6548
refl 6428
law 6550
subst 6430 6422 6261 6549 6551
+ 1 6425
= 6426 6553
= 6424 1
* 64 51
* 64 112
+ 6556 6557
* 6265 51
* 6265 127
+ 6559 6560
= 6561 1
+ 64 6557
+ 6265 6560
= 6564 6282
* 6265 1
* 5 70
= 6566 6567
spec 85 5 6113
spec 6568 112 6569
refl 6563
law 6571
subst 6565 6557 6242 6570 6572
+ 1 6560
= 6561 6574
spec 53 64 1351
refl 6558
law 6577
subst 6575 6556 64 6576 6578
subst 6562 6563 6413 6573 6579
* 6265 216
+ 6559 6566
= 6581 6582
* 6243 8
* 6243 5
* 6243 1
+ 6585 6586
= 6584 6587
all 6588
spec 74 64 1351
spec 6589 51 6590
spec 6583 112 6591
subst 6555 6558 6413 6580 6592
refl 6423
law 6594
subst 6554 6421 6413 6593 6595
subst 6427 6428 6414 6552 6596
* 6410 1
+ 6566 6538
= 6598 6599
* 6315 1
+ 6586 59
= 6601 6602
all 6603
spec 80 64 1351
spec 6604 6405 6605
spec 6600 6407 6606
subst 6412 6423 6414 6597 6607
subst 6412 6414 6263 6420 6608
* 6406 253
* 6410 230
= 6611 6598
= 230 1
+ 112 51
spec 6010 51 6011
= 1 5784
= 5784 1
+ 112 0
s 6618
= 5792 193
add0 112
law 6621
refl 6619
law 6623
subst 6620 6618 112 6622 6624
addS 112 0
law 6626
subst 6617 6619 253 6625 6627
refl 6614
law 6629
subst 6616 6614 253 6628 6630
subst 6613 6614 6407 6615 6631
refl 6610
law 6633
subst 6612 253 6407 6632 6634
* 1 230
= 6256 6636
= 6255 1
+ 64 6244
+ 6639 17
+ 6265 6267
+ 6641 1
+ 6265 6296
= 6642 6643
spec 6398 6244 6399
spec 6644 17 6645
= 6255 4041
= 6254 1
* 1 6306
* 5 25
+ 6265 59
= 6650 6651
spec 73 5 5657
spec 6652 6243 6653
= 6254 59
= 260 1
= 260 42
= 6116 6108
spec 66 112 1351
spec 6658 17 6659
refl 840
law 6661
subst 6657 299 6243 6660 6662
subst 6656 6315 6306 6324 6663
refl 843
law 6665
subst 6655 840 6306 6664 6666
subst 6648 6649 6639 6654 6667
refl 844
law 6669
subst 6647 843 6639 6668 6670
subst 6638 6640 6406 6646 6671
refl 845
law 6673
subst 6637 844 6406 6672 6674
subst 6404 6610 6408 6635 6675
subst 6404 6408 6263 6609 6676
refl 846
law 6678
subst 6403 845 6263 6677 6679
subst 6259 6264 6253 6402 6680
subst 6258 846 6253 6681 6679
+ 6247 6306
+ 6244 6683
+ 6242 6684
+ 64 6685
+ 17 6686
+ 17 2156
+ 6270 6688
+ 6267 6689
+ 6266 6690
+ 6265 6691
+ 112 6692
= 6693 1
+ 17 6685
+ 64 6695
+ 112 6691
+ 6265 6697
= 6698 6282
= 6697 1
+ 17 6684
+ 6242 6701
+ 112 6690
+ 6266 6703
= 6704 6289
= 6703 1
+ 17 6683
+ 6244 6707
+ 112 6689
+ 6267 6709
= 6710 6296
= 6709 1
+ 6247 6307
+ 112 6688
+ 6270 6714
= 6715 6303
refl 6713
law 6717
subst 6716 6307 6249 6314 6718
+ 112 6303
+ 6270 113
= 6720 6721
spec 6311 6247 6312
spec 6722 6306 6723
subst 6712 6713 6250 6719 6724
refl 6708
law 6726
subst 6711 6707 6250 6725 6727
+ 112 6296
+ 6267 113
= 6729 6730
spec 6311 6244 6312
spec 6731 6683 6732
subst 6706 6708 6251 6728 6733
refl 6702
law 6735
subst 6705 6701 6251 6734 6736
+ 112 6289
+ 6266 113
= 6738 6739
spec 6311 6242 6312
spec 6740 6684 6741
subst 6700 6702 6252 6737 6742
refl 6696
law 6744
subst 6699 6695 6252 6743 6745
+ 112 6282
+ 6265 113
= 6747 6748
spec 6311 64 6312
spec 6749 6685 6750
subst 6694 6696 6253 6746 6751
= 6240 113
= 6239 1
+ 1 648
+ 51 6755
* 6756 6306
+ 5 2207
+ 51 6758
* 6759 6688
= 6760 1
+ 6242 6432
+ 64 6762
+ 6306 6763
+ 6266 6434
+ 6265 6765
+ 6688 6766
= 6767 1
+ 6247 6243
+ 6244 6769
+ 6242 6770
+ 64 6771
+ 5 6772
+ 6270 2156
+ 6267 6774
+ 6266 6775
+ 6265 6776
+ 17 6777
= 6778 1
+ 5 6771
+ 64 6780
+ 17 6776
+ 6265 6782
= 6783 6282
= 6782 1
+ 5 6770
+ 6242 6786
+ 17 6775
+ 6266 6788
= 6789 6289
= 6788 1
+ 5 6769
+ 6244 6792
+ 17 6774
+ 6267 6794
= 6795 6296
+ 17 6303
+ 6270 25
= 6797 6798
spec 5863 6247 5864
spec 6799 6243 6800
refl 6793
law 6802
subst 6796 6792 6683 6801 6803
+ 17 6296
+ 6267 25
= 6805 6806
spec 5863 6244 5864
spec 6807 6769 6808
subst 6791 6793 6684 6804 6809
refl 6787
law 6811
subst 6790 6786 6684 6810 6812
+ 17 6289
+ 6266 25
= 6814 6815
spec 5863 6242 5864
spec 6816 6770 6817
subst 6785 6787 6685 6813 6818
refl 6781
law 6820
subst 6784 6780 6685 6819 6821
+ 17 6282
+ 6265 25
= 6823 6824
spec 5863 64 5864
spec 6825 6771 6826
subst 6779 6781 6686 6822 6827
+ 6243 6763
+ 5 6829
+ 2156 6766
+ 17 6831
= 6832 25
= 6831 1
+ 6243 6762
+ 64 6835
+ 2156 6765
+ 6265 6837
= 6838 6282
= 6837 1
+ 6243 6432
+ 6242 6841
+ 2156 6434
+ 6266 6843
= 6844 6289
= 6843 1
+ 6243 6247
+ 6244 6847
+ 2156 6270
+ 6267 6849
= 6850 6296
spec 6322 6247 6323
refl 6848
law 6853
subst 6851 6847 6769 6852 6854
+ 2156 6296
+ 6267 6320
= 6856 6857
+ 5432 8
+ 5432 1
+ 5 6860
= 6859 6861
all 6862
spec 34 6243 1351
spec 6863 6244 6864
spec 6858 6247 6865
subst 6846 6848 6770 6855 6866
refl 6842
law 6868
subst 6845 6841 6770 6867 6869
+ 2156 6289
+ 6266 6320
= 6871 6872
spec 6863 6242 6864
spec 6873 6432 6874
subst 6840 6842 6771 6870 6875
refl 6836
law 6877
subst 6839 6835 6771 6876 6878
+ 2156 6282
+ 6265 6320
= 6880 6881
spec 6863 64 6864
spec 6882 6762 6883
subst 6834 6836 6772 6879 6884
refl 6830
law 6886
subst 6833 6829 6772 6885 6887
+ 6688 1
+ 17 6320
= 6889 6890
spec 5508 6243 5509
spec 6891 6763 6892
subst 6768 6830 6773 6888 6893
subst 6768 6773 6686 6828 6894
* 51 6306
* 6755 6306
+ 6896 6897
* 51 6688
* 6758 6688
+ 6899 6900
= 6901 1
+ 6306 6897
+ 6688 6900
= 6904 6889
= 6900 1
+ 6242 6247
+ 6639 6907
+ 6266 6270
+ 6641 6909
= 6910 1
+ 6244 6907
+ 64 6912
+ 6267 6909
+ 6265 6914
= 6915 6282
+ 6267 6289
+ 6266 6296
= 6917 6918
+ 6363 1
+ 5 6920
= 6366 6921
all 6922
spec 34 6244 1351
spec 6923 6242 6924
spec 6919 6247 6925
refl 6913
law 6927
subst 6916 6912 6762 6926 6928
spec 6644 6907 6645
subst 6911 6913 6763 6929 6930
* 648 6306
+ 6649 6932
* 5 6688
* 2207 6688
+ 6934 6935
= 6936 1
+ 6639 6932
+ 6641 6935
= 6939 6642
= 6935 1
* 648 5
* 648 6243
+ 6942 6943
* 2207 17
* 2207 2156
+ 6945 6946
= 6947 1
+ 6242 6943
+ 6266 6946
= 6950 6289
= 6946 1
* 112 6243
* 1 6953
* 127 2156
* 5 6955
= 6956 59
= 6955 1
* 299 112
* 259 127
= 6960 6108
refl 6959
law 6962
subst 6961 299 6243 6660 6963
= 1 6960
* 259 1
* 127 318
= 6966 6967
all 6130
spec 86 112 1351
spec 6969 17 6970
spec 6968 112 6971
subst 6965 6959 6953 6972 6963
subst 6958 6959 6487 6964 6973
subst 6958 6487 6246 6501 6974
refl 6954
law 6976
subst 6957 6953 6246 6975 6977
* 2207 1
* 5 6116
= 6979 6980
spec 85 112 6113
spec 6981 6243 6982
subst 6952 6954 6247 6978 6983
refl 6949
law 6985
subst 6951 6943 6247 6984 6986
+ 1 6946
= 6947 6988
= 6945 1
* 1 148
* 5 146
= 6992 59
spec 6658 5 6659
refl 6991
law 6995
subst 6993 148 1591 6994 6996
spec 6981 5 6982
subst 6990 6991 6242 6997 6998
refl 6944
law 7000
subst 6989 6942 6242 6999 7001
subst 6948 6949 6907 6987 7002
* 2207 25
+ 6945 6979
= 7004 7005
* 17 232
* 7007 8
* 7007 5
* 7007 1
+ 7009 7010
= 7008 7011
all 7012
spec 74 648 1351
spec 7013 5 7014
spec 7006 6243 7015
subst 6941 6944 6907 7003 7016
refl 6938
law 7018
subst 6940 6932 6907 7017 7019
+ 1 6935
= 6936 7021
refl 6933
law 7023
subst 7022 6649 6639 6654 7024
subst 6937 6938 6908 7020 7025
* 6758 1
+ 59 6979
= 7027 7028
spec 79 648 5683
spec 7029 6306 7030
subst 6906 6933 6908 7026 7031
subst 6906 6908 6763 6931 7032
refl 6903
law 7034
subst 6905 6897 6763 7033 7035
+ 1 6900
= 6901 7037
= 6899 1
* 51 6243
+ 445 7040
* 51 2156
+ 1563 7042
= 7043 1
+ 5 7040
+ 17 7042
= 7046 25
spec 56 6243 1351
refl 7045
law 7049
subst 7047 7040 6243 7048 7050
+ 1 7042
= 7043 7052
refl 7041
law 7054
subst 7053 445 5 1796 7055
subst 7044 7045 6306 7051 7056
* 51 25
+ 1563 55
= 7058 7059
* 51 8
+ 445 55
= 7061 7062
all 7063
spec 74 51 1351
spec 7064 5 7065
spec 7060 6243 7066
subst 7039 7041 6306 7057 7067
refl 6898
law 7069
subst 7038 6896 6306 7068 7070
subst 6902 6903 6764 7036 7071
* 6759 1
+ 55 7027
= 7073 7074
spec 5775 6755 5776
spec 7075 6306 7076
subst 6761 6898 6764 7072 7077
subst 6761 6764 6686 6895 7078
* 6756 840
* 6759 260
= 7081 7073
refl 7080
law 7083
subst 7082 840 6306 6664 7084
* 1 260
= 6239 7086
= 967 1
+ 6755 51
+ 6758 51
= 7090 1
+ 51 648
+ 1 7092
+ 5 216
+ 51 8
= 7094 7095
spec 34 1 1351
spec 33 51 7097
spec 7096 648 7098
+ 648 51
+ 1 7100
+ 2207 51
+ 5 7102
= 7103 8
+ 2207 1
+ 1 2207
= 7105 7106
spec 15 648 1351
spec 7107 51 7108
refl 7101
law 7110
subst 7104 7100 7092 7109 7111
+ 6758 1
+ 5 7105
= 7113 7114
spec 22 648 5551
spec 7115 51 7116
subst 7091 7101 7093 7112 7117
subst 7091 7093 6756 7099 7118
s 6755
= 1 7090
+ 6755 0
s 7122
+ 6758 0
s 7124
= 7125 193
add0 6755
law 7127
refl 7123
law 7129
subst 7126 7122 6755 7128 7130
addS 6755 0
law 7132
subst 7091 7123 7120 7131 7133
refl 7089
law 7135
subst 7121 7089 7120 7134 7136
= 967 193
= 238 1
* 6407 1
* 5752 5
= 7141 1
+ 55 318
+ 445 269
= 7144 1
+ 1 318
+ 5 269
= 7147 8
spec 6658 1 6659
refl 7146
law 7150
subst 7148 318 648 7149 7151
+ 1 269
= 7144 7153
refl 7143
law 7155
subst 7154 55 1 2155 7156
subst 7145 7146 6755 7152 7157
* 5752 1
+ 55 6116
= 7159 7160
spec 5775 112 5776
spec 7161 1 7162
subst 7142 7143 6755 7158 7163
= 238 64
refl 353
law 7166
subst 7165 253 6407 6632 7167
subst 7139 7140 6755 7164 7168
refl 839
law 7170
subst 7138 353 6755 7169 7171
subst 7088 7120 7089 7137 7172
subst 7088 7089 6756 7119 7173
refl 841
law 7175
subst 7087 839 6756 7174 7176
subst 6754 7080 6757 7085 7177
subst 6754 6757 6686 7079 7178
refl 842
law 7180
subst 6753 841 6686 7179 7181
subst 6241 6687 6253 6752 7182
subst 6241 6253 846 6682 7183
gen 7184
gen 7185
gen 7186
gen 7187
mp 851 6238 7188
intro 7189
imp 317 4950
all 7191
imp 7192 89
all 7193
imp 7194 89
imp 204 7195
all 7196
spec 7196 1 1351
spec 92 1 1351
mp 92 7198 7199
intro 7200
imp 365 4950
all 7202
imp 7203 89
all 7204
imp 7205 89
imp 226 7206
imp 7196 7207
all 7208
= 7 0
imp 7210 89
all 7211
imp 7212 89
imp 7213 829
all 7214
imp 7215 89
all 7216
imp 7217 89
imp 97 7218
ind 7196
* 6 112
s 7221
* 7222 1
* 381 0
s 7224
= 7223 7225
imp 7226 89
all 7227
imp 7228 89
imp 7213 7229
all 7230
spec 7216 0 1351
spec 181 1 1351
imp 97 186
imp 463 7234
= 254 17
imp 7236 89
all 7237
imp 7238 89
imp 108 2380
imp 7239 7240
all 7241
spec 125 193 1351
spec 7242 0 7243
spec 7235 1 7244
mp 7213 7245 1351
mp 97 7246 1831
mp 180 7233 7247
intro 7248
dne 7249
intro 7250
gen 7251
mp 7231 7232 7252
intro 7253
intro 7254
mp 7219 7220 7255
spec 4887 5 4888
mp 102 7257 4890
mp 226 7258 1351
mp 204 1351 7259
= 7 230
imp 7261 89
all 7262
imp 7263 89
* 4364 17
s 7265
= 4960 7266
imp 7267 89
all 7268
imp 7269 89
imp 7264 7270
all 7271
imp 7272 89
all 7273
imp 7274 89
* 785 5
= 7276 5177
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
all 7281
= 113 112
imp 7283 89
all 7284
imp 7285 89
* 891 5
= 7287 5189
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 298 7294
imp 5116 7295
imp 4362 7296
imp 4355 7297
imp 3925 4412
imp 220 7299
all 7300
* 986 5
s 5215
= 7302 7303
imp 7304 89
all 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 226 7310
imp 4493 7311
imp 7301 7312
imp 4408 7313
all 7314
= 216 549
imp 7316 89
all 7317
imp 7318 89
= 59 601
imp 7320 89
all 7321
imp 7322 89
imp 769 7323
imp 220 7324
all 7325
* 1018 5
* 3606 1
s 7328
= 7327 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
all 7334
imp 7335 89
imp 226 7336
imp 780 7337
imp 7326 7338
imp 7319 7339
all 7340
all 7341
spec 801 112 1351
spec 7342 17 7343
spec 7315 17 7344
spec 7298 5 7345
mp 765 7346 1351
mp 776 7347 1351
spec 92 17 1351
mp 7286 7348 7349
mp 1040 7350 1351
= 7 233
imp 7352 89
all 7353
imp 7354 89
* 5320 17
s 7356
= 5348 7357
imp 7358 89
all 7359
imp 7360 89
imp 7355 7361
all 7362
imp 7363 89
all 7364
imp 7365 89
= 7 544
imp 7367 89
all 7368
imp 7369 89
* 4637 1
* 4668 17
s 7372
= 7371 7373
imp 7374 89
all 7375
imp 7376 89
imp 7370 7377
all 7378
imp 7379 89
all 7380
imp 7381 89
* 127 7357
+ 7383 17
* 5320 7384
s 7385
= 5348 7386
imp 7387 89
all 7388
imp 7389 89
imp 7355 7390
all 7391
* 17 5177
+ 7393 1
spec 7380 7394 1351
* 1018 1
= 7396 5
imp 7397 89
all 7398
imp 7399 89
s 5424
* 5014 7401
* 112 7401
+ 7403 5
* 4364 7404
s 7405
= 1 7386
* 5320 1
s 7408
* 127 7409
+ 7410 1
* 5320 7411
s 7412
* 5322 7409
= 7413 7414
* 4668 1
s 7416
* 5 7417
+ 7418 1
* 4668 7419
s 7420
* 4668 5
s 7422
* 7423 7417
= 7421 7424
all 7425
spec 812 4364 1351
spec 7426 112 7427
spec 7415 5 7428
refl 7406
law 7430
subst 7407 7406 7402 7429 7431
= 1 127
imp 7433 89
* 5322 7357
= 5348 7435
imp 7436 89
all 7437
imp 7438 89
* 4668 232
s 7440
= 7396 7441
imp 7442 89
all 7443
imp 7444 89
* 7441 5
= 7396 7446
imp 7447 89
all 7448
imp 7449 89
imp 7445 7450
= 5272 17
imp 7452 89
all 7453
imp 7454 89
= 5272 69
imp 7456 89
all 7457
imp 7458 89
imp 7455 7459
all 7460
* 193 464
s 7462
spec 712 7463 1351
spec 7461 5014 7464
spec 7451 7401 7465
= 7371 7441
imp 7467 89
all 7468
imp 7469 89
imp 1939 7470
spec 7471 1 1351
spec 210 1 1351
spec 209 127 7473
spec 715 1 1351
spec 714 127 7475
mp 7355 7476 1351
mp 3758 7474 7477
mp 7434 7478 1351
mp 268 7472 7479
mp 5352 7466 7480
mp 7439 1351 7481
intro 7482
* 4668 112
s 7484
* 7441 7485
= 7371 7486
imp 7487 89
all 7488
imp 7489 89
subst 1217 1 127 1351 2118
* 544 601
s 7492
* 7493 1
= 7494 5
imp 7495 89
all 7496
imp 7497 89
* 7401 5014
= 1 7435
* 5322 1
* 1 5322
= 7501 7502
spec 66 5014 1351
spec 7503 7401 7504
refl 7402
law 7506
subst 7500 7402 7499 7505 7507
* 3576 1
= 7509 7357
imp 7510 89
all 7511
imp 7512 89
= 7494 7485
imp 7514 89
all 7515
imp 7516 89
* 7485 5
= 7494 7518
imp 7519 89
all 7520
imp 7521 89
imp 7517 7522
* 1414 1023
s 7524
* 7525 1
= 7526 17
imp 7527 89
all 7528
imp 7529 89
= 7526 69
imp 7531 89
all 7532
imp 7533 89
imp 7530 7534
all 7535
spec 712 3547 1351
spec 7536 7401 7537
spec 7523 5014 7538
* 3547 17
= 7540 7401
spec 7511 17 1351
mp 7541 7542 1351
intro 7543
mp 7513 7539 7544
subst 7498 7499 7402 7508 7545
subst 7490 127 1 7491 7546
mp 7439 1351 7547
intro 7548
mp 7434 7483 7549
intro 7550
dne 7551
subst 7400 7402 7406 7432 7552
intro 7553
gen 7554
mp 7392 7395 7555
intro 7556
mp 7382 1351 7557
intro 7558
gen 7559
mp 7279 1351 7560
intro 7561
dne 7562
mp 7366 1351 7563
intro 7564
gen 7565
mp 7282 7351 7566
intro 7567
dne 7568
mp 7275 1351 7569
intro 7570
gen 7571
mp 7194 7260 7572
intro 7573
dne 7574
intro 7575
intro 7576
gen 7577
mp 7209 7256 7578
mp 7197 7201 7579
intro 7580
intro 7581
gen 7582
gen 7583
mp 838 7190 7584
intro 7585
s 148
* 17 7587
+ 7588 5
* 112 7589
s 7590
= 7591 1
* 17 17
* 5 7593
* 1 7594
* 1 17
+ 7596 6265
+ 7595 7597
+ 51 7598
s 299
* 7600 7587
= 1 7601
= 7601 1
+ 51 6265
+ 51 7596
* 7604 7605
+ 51 6243
+ 51 1591
* 7607 7608
= 7609 1
+ 7595 6265
+ 7605 7611
* 5 6246
+ 7613 6243
+ 7608 7614
= 7615 1
+ 7596 7611
+ 51 7617
+ 1591 7614
+ 51 7619
= 7620 216
+ 7613 1
+ 1591 7622
+ 7613 1592
= 7623 7624
+ 2570 8
+ 2570 1
+ 5 7627
= 7626 7628
all 7629
spec 34 7596 1351
spec 7630 7595 7631
spec 7625 6265 7632
refl 7618
law 7634
subst 7621 7617 7598 7633 7635
+ 7608 1
+ 51 1592
= 7637 7638
+ 5771 1
= 7640 7095
all 7641
spec 23 51 1351
spec 7642 7596 7643
spec 7639 7611 7644
subst 7616 7618 7599 7636 7645
* 51 7605
* 6265 7605
+ 7647 7648
* 51 7608
* 6243 7608
+ 7650 7651
= 7652 1
+ 7605 7648
+ 7608 7651
= 7655 7637
= 7651 1
+ 6265 7595
+ 6243 1
+ 1 6243
= 7659 7660
spec 15 6265 1351
spec 7661 7595 7662
* 6265 7596
+ 6559 7664
* 6243 51
* 6243 1591
+ 7666 7667
= 7668 1
+ 6265 7664
+ 6243 7667
= 7671 7659
= 7667 1
* 1 7593
* 5 7674
* 5 6245
* 17 7676
= 7677 1
* 64 7593
spec 6568 7593 6569
* 59 7593
* 69 6245
* 1 6245
= 7682 7683
= 70 7596
spec 66 5 1351
spec 7685 1 7686
refl 7681
law 7688
subst 7684 59 64 7687 7689
= 1 7682
* 148 1
* 112 59
= 7692 7693
all 7694
spec 86 5 1351
spec 7695 1 7696
spec 84 7593 7697
subst 7691 7681 7675 7698 7689
subst 7678 7681 7679 7690 7699
subst 7678 7679 7595 7680 7700
* 17 7596
* 5 7702
* 112 1591
* 17 7704
= 7705 70
= 7704 1
* 7596 17
* 1591 1
* 5 318
= 7709 7710
spec 85 17 6113
spec 7711 17 7712
* 70 17
* 148 112
= 7715 648
= 318 648
spec 66 17 1351
spec 7717 1 7718
refl 7714
law 7720
subst 7716 70 7596 7719 7721
= 1 7715
spec 6498 1 6499
spec 7694 17 7724
subst 7723 7714 7702 7725 7721
subst 7707 7714 7708 7722 7726
subst 7707 7708 7674 7713 7727
refl 7703
law 7729
subst 7706 7702 7674 7728 7730
* 17 318
= 6586 7732
spec 7695 17 7696
spec 7733 7596 7734
subst 7673 7703 7675 7731 7735
subst 7673 7675 7595 7701 7736
refl 7670
law 7738
subst 7672 7664 7595 7737 7739
+ 1 7667
= 7668 7741
spec 53 6265 1351
refl 7665
law 7744
subst 7742 6559 6265 7743 7745
subst 7669 7670 7658 7740 7746
* 6243 216
+ 7666 6586
= 7748 7749
* 2156 8
* 2156 5
+ 7752 6492
= 7751 7753
all 7754
spec 74 6265 1351
spec 7755 51 7756
spec 7750 7596 7757
subst 7657 7665 7658 7747 7758
subst 7657 7658 7611 7663 7759
refl 7654
law 7761
subst 7656 7648 7611 7760 7762
+ 1 7651
= 7652 7764
= 7650 1
* 51 7596
+ 2236 7767
* 51 1591
+ 2236 7769
= 7770 1
+ 51 7767
+ 51 7769
= 7773 216
spec 56 7596 1351
refl 7772
law 7776
subst 7774 7767 7596 7775 7777
+ 1 7769
= 7770 7779
refl 7768
law 7781
subst 7780 2236 51 2318 7782
subst 7771 7772 7605 7778 7783
* 51 216
+ 2236 55
= 7785 7786
spec 7064 51 7065
spec 7787 7596 7788
subst 7766 7768 7605 7784 7789
refl 7649
law 7791
subst 7765 7647 7605 7790 7792
subst 7653 7654 7612 7763 7793
* 7607 1
+ 55 6586
= 7795 7796
spec 5775 6265 5776
spec 7797 7605 7798
subst 7610 7649 7612 7794 7799
subst 7610 7612 7599 7646 7800
* 7604 803
* 7607 7587
= 7803 7795
= 7587 1
+ 7596 51
+ 1 1591
= 1592 7807
spec 15 7596 1351
spec 7808 51 7809
s 7596
+ 1591 51
= 1 7812
= 7812 1
+ 7596 0
s 7815
+ 1591 0
s 7817
= 7818 193
add0 7596
law 7820
refl 7816
law 7822
subst 7819 7815 7596 7821 7823
addS 7596 0
law 7825
subst 7814 7816 7811 7824 7826
refl 7806
law 7828
subst 7813 7806 7811 7827 7829
= 7587 193
refl 803
law 7832
subst 7831 70 7596 7719 7833
subst 7805 7811 7806 7830 7834
subst 7805 7806 7605 7810 7835
refl 7802
law 7837
subst 7804 803 7605 7836 7838
* 1 7587
= 7601 7840
= 7600 1
+ 6265 51
spec 7661 51 7662
s 6265
+ 6243 51
= 1 7846
= 7846 1
+ 6265 0
s 7849
+ 6243 0
s 7851
= 7852 193
add0 6265
law 7854
refl 7850
law 7856
subst 7853 7849 6265 7855 7857
addS 6265 0
law 7859
subst 7848 7850 7845 7858 7860
refl 7843
law 7862
subst 7847 7843 7845 7861 7863
= 7600 193
spec 7717 5 7718
refl 808
law 7867
subst 7865 69 6265 7866 7868
subst 7842 7845 7843 7864 7869
subst 7842 7843 7604 7844 7870
refl 809
law 7872
subst 7841 808 7604 7871 7873
subst 7603 7802 7606 7839 7874
subst 7603 7606 7599 7801 7875
subst 7602 809 7599 7876 7873
+ 7598 51
+ 1591 6243
+ 7613 7879
+ 7880 51
= 7881 1
+ 51 7597
+ 7595 7883
+ 7613 216
+ 51 7622
= 7885 7886
* 17 6269
+ 7888 8
+ 7888 1
+ 5 7890
= 7889 7891
all 7892
spec 34 7595 1351
spec 7893 51 7894
spec 7887 7597 7895
+ 7597 51
+ 7595 7897
+ 7879 51
+ 7613 7899
= 7900 7622
= 7899 1
+ 7596 7604
+ 1591 216
= 7904 7638
spec 7630 51 7631
spec 7905 6265 7906
+ 7596 7843
+ 1591 7846
= 7909 1592
refl 7908
law 7911
subst 7910 7843 7604 7844 7912
+ 7879 1
+ 1591 7659
= 7914 7915
+ 2570 5
+ 7917 1
= 7918 7626
all 7919
spec 23 7596 1351
spec 7920 6265 7921
spec 7916 51 7922
subst 7902 7908 7903 7913 7923
subst 7902 7903 7883 7907 7924
refl 7898
law 7926
subst 7901 7897 7883 7925 7927
+ 7880 1
+ 7613 7914
= 7929 7930
+ 7888 5
+ 7932 1
= 7933 7889
all 7934
spec 23 7595 1351
spec 7935 7597 7936
spec 7931 51 7937
subst 7882 7898 7884 7928 7938
subst 7882 7884 7599 7896 7939
s 7598
= 1 7881
+ 7598 0
s 7943
+ 7880 0
s 7945
= 7946 193
add0 7598
law 7948
refl 7944
law 7950
subst 7947 7943 7598 7949 7951
addS 7598 0
law 7953
subst 7882 7944 7941 7952 7954
refl 7878
law 7956
subst 7942 7878 7941 7955 7957
= 7591 193
= 7590 1
* 1 6265
+ 7961 5
+ 1 7962
* 17 7963
* 5 6243
+ 7965 17
+ 5 7966
* 112 7967
= 7968 1
* 17 7962
+ 70 7970
* 112 7966
+ 148 7972
= 7973 1
+ 7596 7970
+ 1591 7972
= 7976 1592
= 7972 1
* 17 7961
+ 7979 69
* 112 7965
+ 7981 299
= 7982 1
+ 7595 69
+ 7613 299
= 7985 7622
refl 7984
law 7987
subst 7986 69 6265 7866 7988
+ 1 299
= 7982 7990
= 7981 1
* 17 6265
* 1 7993
* 5 6953
= 7995 59
= 6953 1
* 6265 17
spec 7733 17 7734
* 69 17
= 6959 648
refl 8000
law 8002
subst 8001 69 6265 7866 8003
= 1 6959
* 299 1
* 112 70
= 8006 8007
spec 6498 5 6499
spec 8008 17 8009
subst 8005 8000 7993 8010 8003
subst 7997 8000 7998 8004 8011
subst 7997 7998 7594 7999 8012
refl 7994
law 8014
subst 7996 7993 7594 8013 8015
* 7596 6265
spec 7711 6265 7712
* 70 6265
* 148 6243
= 8020 6244
refl 8019
law 8022
subst 8021 70 7596 7719 8023
= 1 8020
spec 7694 6265 7724
subst 8025 8019 7979 8026 8023
subst 7992 8019 8017 8024 8027
subst 7992 8017 7994 8018 8028
subst 7992 7994 7595 8016 8029
refl 7980
law 8031
subst 7991 7979 7595 8030 8032
subst 7983 7984 7611 7989 8033
+ 7965 1
* 112 8035
+ 7981 318
= 8036 8037
spec 6465 7961 6466
spec 8038 5 8039
subst 7978 7980 7611 8034 8040
refl 7975
law 8042
subst 7977 7970 7611 8041 8043
+ 1 7972
= 7973 8045
refl 7971
law 8047
subst 8046 70 7596 7719 8048
subst 7974 7975 7617 8044 8049
spec 6465 1 6466
spec 5619 7962 8051
subst 7969 7971 7617 8050 8052
subst 7969 7617 7598 7633 8053
= 7590 318
= 7589 1
+ 7962 1
+ 7966 5
= 8058 1
+ 7961 13
+ 7965 8
+ 5 8035
= 8061 8062
* 17 2156
+ 8064 8
+ 8064 1
+ 5 8066
= 8065 8067
all 8068
spec 34 7961 1351
spec 8069 1 8070
spec 8063 5 8071
+ 7961 8
+ 7965 18
= 8074 8035
refl 8073
law 8076
subst 8075 8 13 5821 8077
+ 7966 1
+ 7965 25
= 8079 8080
+ 8064 5
+ 8082 1
= 8083 8065
all 8084
spec 23 7961 1351
spec 8085 5 8086
spec 8081 1 8087
subst 8059 8073 8060 8078 8088
subst 8059 8060 7963 8072 8089
= 7589 13
= 7588 1
* 5 7605
* 17 7608
= 8094 1
+ 5 7961
spec 4923 7961 4924
* 5 7596
+ 5603 8098
* 17 1591
+ 5606 8100
= 8101 1
+ 5 8098
+ 17 8100
= 8104 25
= 8100 1
* 64 17
spec 6568 17 6569
* 59 17
* 69 112
= 8110 648
refl 8109
law 8112
subst 8111 59 64 7687 8113
= 1 8110
spec 84 17 7697
subst 8115 8109 8098 8116 8113
subst 8106 8109 8107 8114 8117
subst 8106 8107 7961 8108 8118
refl 8103
law 8120
subst 8105 8098 7961 8119 8121
+ 1 8100
= 8101 8123
refl 8099
law 8125
subst 8124 5603 5 5629 8126
subst 8102 8103 8096 8122 8127
spec 5636 7596 5637
subst 8095 8099 8096 8128 8129
subst 8095 8096 7962 8097 8130
= 7588 70
refl 804
law 8133
subst 8132 803 7605 7836 8134
subst 8092 8093 7962 8131 8135
refl 805
law 8137
subst 8091 804 7962 8136 8138
subst 8056 8057 7963 8090 8139
refl 806
law 8141
subst 8055 805 7963 8140 8142
subst 7960 7964 7598 8054 8143
refl 807
law 8145
subst 7959 806 7598 8144 8146
subst 7592 7941 7878 7958 8147
subst 7592 7878 7599 7940 8148
subst 7592 7599 809 7877 8149
gen 8150
gen 8151
gen 8152
mp 813 7586 8153
intro 8154
* 2881 5
* 3547 1
s 8157
= 8156 8158
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
= 58 232
imp 8166 89
all 8167
spec 4361 193 1351
spec 519 1 1351
mp 519 8169 8170
= 113 127
imp 8172 89
all 8173
imp 8174 89
imp 937 186
imp 4235 8176
spec 7242 17 7243
spec 8177 112 8178
+ 193 5
= 8180 17
spec 315 5 1351
+ 6 17
= 8183 1
+ 51 13
+ 168 5
= 1 8186
= 8186 1
+ 51 17
+ 8189 5
= 8190 1
+ 51 18
= 8192 216
refl 7095
law 8194
subst 8193 8 13 5821 8195
+ 8189 1
+ 51 25
= 8197 8198
spec 7642 5 7643
spec 8199 1 8200
subst 8191 7095 8185 8196 8201
= 8186 13
= 168 1
+ 5 51
spec 4923 51 4924
+ 17 51
= 1 8207
= 8207 1
s 1791
+ 17 0
s 8211
= 8212 193
refl 8210
law 8214
subst 8213 1791 5 1793 8215
addS 5 0
law 8217
subst 8209 8210 6 8216 8218
refl 8205
law 8220
subst 8208 8205 6 8219 8221
subst 8204 8205 5771 8206 8222
refl 7
law 8224
subst 8203 6 5771 8223 8225
subst 8188 7640 8185 8202 8226
subst 8187 7 8185 8227 8225
+ 216 5
spec 7642 1 7643
spec 7641 5 8230
= 8183 42
= 6 1
spec 15 1 1351
spec 14 51 8234
= 1 8205
= 8205 1
s 1794
= 8210 193
add0 1
law 8240
refl 8238
law 8242
subst 8239 1794 1 8241 8243
addS 1 0
law 8245
subst 8237 8238 193 8244 8246
refl 2344
law 8248
subst 8236 2344 193 8247 8249
subst 8233 2344 216 8235 8250
refl 8180
law 8252
subst 8232 193 216 8251 8253
subst 8184 8229 8185 8231 8254
subst 8184 8185 7 8228 8255
subst 8184 7 17 1351 8256
mp 8181 8182 8257
intro 8258
mp 317 8179 8259
mp 8175 8260 1351
mp 298 8171 8261
* 4515 5
s 7509
= 8263 8264
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
* 2881 1
* 2880 2880
* 2880 8273
s 8274
= 8272 8275
imp 8276 89
all 8277
= 216 2880
imp 8279 89
all 8280
imp 8281 89
spec 753 781 1351
= 216 238
imp 8284 89
all 8285
imp 8286 89
imp 220 8287
imp 5124 8288
spec 700 168 1351
spec 8289 232 8290
mp 5120 8291 5154
mp 4408 8292 1351
mp 8282 8283 8293
* 233 601
s 8295
* 8296 5
s 7494
= 8297 8298
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
* 230 17
* 230 4514
* 8306 8307
+ 8308 5
* 4515 8309
= 8310 8264
imp 8311 89
all 8312
imp 8313 89
* 253 5
* 253 2880
* 8315 8316
+ 8317 1
spec 8303 8318 1351
* 2881 8318
* 3547 8317
s 8321
= 8320 8322
spec 8312 8317 1351
= 8310 1
* 2881 8317
+ 8326 8272
* 4515 8308
+ 8328 8263
= 8329 1
+ 8326 8275
* 4514 4514
* 4514 8332
s 8333
+ 8328 8334
= 8335 1
* 890 8317
s 8337
+ 8326 8338
* 3460 8308
s 8340
+ 8328 8341
= 8342 1
+ 2881 890
* 8344 8317
s 8345
+ 4515 3460
* 8347 8308
s 8348
* 1 8308
s 8350
= 8349 8351
= 1 3576
= 3576 1
+ 253 168
* 8355 464
s 8356
+ 230 253
* 8358 549
s 8359
= 8360 1
+ 2880 890
s 8362
= 1 8347
+ 4515 1
+ 4514 1
s 8366
= 8365 8367
spec 11 2880 1351
spec 8368 890 8369
refl 8344
law 8371
subst 8364 8344 8363 8370 8372
= 8360 193
* 8358 1
+ 241 353
= 8375 8376
+ 233 5
* 8378 1
* 233 1
+ 8380 59
= 8379 8381
all 8382
spec 80 253 1351
spec 8383 168 8384
spec 8377 464 8385
refl 8357
law 8387
subst 8374 8356 8362 8386 8388
subst 8361 8363 8344 8373 8389
* 1 549
s 8391
= 3576 8392
+ 253 17
s 8394
= 1 8358
addS 253 17
law 8397
refl 8355
law 8399
subst 8396 8355 8395 8398 8400
= 233 193
+ 230 112
= 1 8403
refl 8394
law 8405
subst 8404 8394 127 1351 8406
refl 230
law 8408
subst 8402 127 8394 8407 8409
subst 5783 8395 8355 8401 8410
refl 3547
law 8412
subst 8393 230 8355 8411 8413
subst 8354 8357 8344 8390 8414
subst 8353 3547 8344 8415 8413
refl 8346
law 8417
subst 8352 8344 3547 8416 8418
+ 8326 8337
s 8420
+ 8328 8340
s 8422
= 8423 193
= 1 8348
* 8347 1
* 4515 1
* 3460 1
+ 8427 8428
= 8426 8429
+ 8296 5
* 8431 1
* 8296 1
+ 8433 59
= 8432 8434
all 8435
spec 80 2881 1351
spec 8436 890 8437
spec 8430 8317 8438
refl 8345
law 8440
subst 8425 8345 8420 8439 8441
refl 8421
law 8443
subst 8424 8420 8345 8442 8444
addS 8326 8337
law 8446
subst 8343 8421 8346 8445 8447
subst 8343 8346 8322 8419 8448
+ 8328 193
= 8335 8450
= 1 8340
= 8340 1
* 168 8315
* 464 8316
* 8454 8455
* 549 8307
* 1 8457
= 8458 8333
* 253 8306
= 1 8460
= 8460 1
* 168 5
* 253 8463
* 253 17
* 230 8465
= 8466 241
refl 8464
law 8468
subst 8467 8463 464 1351 8469
+ 7965 1591
+ 6265 8471
+ 5 8472
= 1 8466
= 8466 1
+ 5 6265
* 6407 8476
* 5752 6248
= 8478 1
+ 8476 8471
+ 6248 1
+ 17 7659
= 8481 8482
spec 5508 6265 5509
spec 8483 8471 8484
* 51 8476
* 112 8476
+ 8486 8487
* 51 6248
* 127 6248
+ 8489 8490
= 8491 1
+ 8476 8487
+ 6248 8490
= 8494 8481
= 8490 1
+ 1591 7965
+ 1 2570
= 7627 8498
spec 15 1591 1351
spec 8499 7965 8500
* 112 6265
+ 148 8502
* 127 6243
+ 146 8504
= 8505 1
+ 1591 8502
+ 2570 8504
= 8508 7627
= 8504 1
* 5 299
* 17 259
= 8512 70
refl 8511
law 8514
subst 8513 299 6243 6660 8515
* 1591 17
* 2570 1
* 17 6116
= 8518 8519
spec 7695 112 7696
spec 8520 17 8521
* 148 17
* 146 112
= 8524 648
refl 8523
law 8526
subst 8525 148 1591 6994 8527
= 1 8524
* 146 1
* 127 70
= 8530 8531
spec 6969 5 6970
spec 8532 17 8533
subst 8529 8523 8502 8534 8527
subst 8510 8523 8517 8528 8535
subst 8510 8517 8511 8522 8536
subst 8510 8511 7965 8516 8537
refl 8507
law 8539
subst 8509 8502 7965 8538 8540
+ 1 8504
= 8505 8542
refl 8503
law 8544
subst 8543 148 1591 6994 8545
subst 8506 8507 8497 8541 8546
* 127 25
+ 146 6116
= 8548 8549
* 232 8
+ 6118 5768
= 8551 8552
all 8553
spec 74 112 1351
spec 8554 5 8555
spec 8550 6265 8556
subst 8496 8503 8497 8547 8557
subst 8496 8497 8471 8501 8558
refl 8493
law 8560
subst 8495 8487 8471 8559 8561
+ 1 8490
= 8491 8563
= 8489 1
* 51 6265
+ 445 8566
+ 1563 7040
= 8568 1
+ 5 8566
+ 17 7040
= 8571 25
spec 56 6265 1351
refl 8570
law 8574
subst 8572 8566 6265 8573 8575
+ 1 7040
= 8568 8577
refl 8567
law 8579
subst 8578 445 5 1796 8580
subst 8569 8570 8476 8576 8581
spec 7060 6265 7066
subst 8565 8567 8476 8582 8583
refl 8488
law 8585
subst 8564 8486 8476 8584 8586
subst 8492 8493 8480 8562 8587
spec 7161 8476 7162
subst 8479 8488 8480 8588 8589
subst 8479 8480 8473 8485 8590
* 6407 8463
* 5752 8465
= 8593 7159
= 8465 1
* 8189 5
* 6407 17
= 8597 1
+ 445 69
+ 1563 299
= 8600 1
+ 5 69
+ 17 299
= 8603 25
refl 8602
law 8605
subst 8604 69 6265 7866 8606
= 8600 7990
refl 8599
law 8609
subst 8608 445 5 1796 8610
subst 8601 8602 8476 8607 8611
= 7140 7143
spec 5775 17 5776
spec 8613 5 8614
subst 8598 8599 8476 8612 8615
= 8465 7596
= 253 1
spec 4042 51 4043
= 1 6614
= 6614 1
= 6619 193
add0 17
law 8623
refl 8212
law 8625
subst 8622 8211 17 8624 8626
addS 17 0
law 8628
subst 8621 8212 168 8627 8629
refl 8207
law 8631
subst 8620 8207 168 8630 8632
subst 8618 8207 8189 8619 8633
refl 8463
law 8635
subst 8617 168 8189 8634 8636
subst 8595 8596 8476 8616 8637
refl 8592
law 8639
subst 8594 8463 8476 8638 8640
* 1 8465
= 8466 8642
subst 8643 253 6407 6632 8469
subst 8475 8592 8477 8641 8644
subst 8475 8477 8473 8591 8645
subst 8474 8464 8473 8646 8469
+ 5 1591
* 8189 8648
+ 17 2570
* 6407 8650
= 8651 1
+ 6265 7965
+ 8648 8653
+ 6243 8064
+ 8650 8655
= 8656 1
+ 1591 8653
+ 5 8658
+ 2570 8655
+ 17 8660
= 8661 25
= 8660 1
+ 6265 8497
+ 2570 8064
+ 6243 8665
= 8666 7659
refl 8664
law 8668
subst 8667 8497 8471 8501 8669
+ 2570 7659
+ 6243 7627
= 8671 8672
+ 1073 8
+ 1073 1
+ 5 8675
= 8674 8676
all 8677
spec 34 1591 1351
spec 8678 6265 8679
spec 8673 7965 8680
subst 8663 8664 8472 8670 8681
refl 8659
law 8683
subst 8662 8658 8472 8682 8684
+ 8650 1
+ 17 7627
= 8686 8687
spec 5508 1591 5509
spec 8688 8653 8689
subst 8657 8659 8473 8685 8690
* 51 8648
* 17 8648
+ 8692 8693
* 51 8650
* 112 8650
+ 8695 8696
= 8697 1
+ 8648 8693
+ 8650 8696
= 8700 8686
= 8696 1
+ 69 8100
* 112 2570
+ 299 8704
= 8705 1
+ 6265 8100
+ 6243 8704
= 8708 7659
= 8704 1
* 6265 112
spec 7733 112 7734
* 299 127
= 8713 6108
refl 8110
law 8715
subst 8714 69 6265 7866 8716
= 1 8713
spec 8008 112 8009
subst 8718 8110 8100 8719 8716
subst 8710 8110 8711 8717 8720
subst 8710 8711 7965 8712 8721
refl 8707
law 8723
subst 8709 8100 7965 8722 8724
+ 1 8704
= 8705 8726
refl 8703
law 8728
subst 8727 69 6265 7866 8729
subst 8706 8707 8653 8725 8730
* 112 25
+ 299 318
= 8732 8733
spec 6465 5 6466
spec 8734 1591 8735
subst 8702 8703 8653 8731 8736
refl 8699
law 8738
subst 8701 8693 8653 8737 8739
+ 1 8696
= 8697 8741
= 8695 1
+ 445 7769
* 51 2570
+ 1563 8745
= 8746 1
+ 5 7769
+ 17 8745
= 8749 25
spec 56 1591 1351
refl 8748
law 8752
subst 8750 7769 1591 8751 8753
+ 1 8745
= 8746 8755
refl 8744
law 8757
subst 8756 445 5 1796 8758
subst 8747 8748 8648 8754 8759
spec 7060 1591 7066
subst 8743 8744 8648 8760 8761
refl 8694
law 8763
subst 8742 8692 8648 8762 8764
subst 8698 8699 8654 8740 8765
spec 8613 8648 8614
subst 8652 8694 8654 8766 8767
subst 8652 8654 8473 8691 8768
* 8189 8315
* 6407 8306
= 8771 7140
= 8306 1
* 6407 5
* 5752 17
= 8775 1
+ 445 148
+ 1563 146
= 8778 1
+ 5 148
+ 17 146
= 8781 25
refl 8780
law 8783
subst 8782 148 1591 6994 8784
+ 1 146
= 8778 8786
refl 8777
law 8788
subst 8787 445 5 1796 8789
subst 8779 8780 8648 8785 8790
spec 7161 5 7162
subst 8776 8777 8648 8791 8792
= 8306 7596
refl 8315
law 8795
subst 8794 253 6407 6632 8796
subst 8773 8774 8648 8793 8797
refl 8770
law 8799
subst 8772 8315 8648 8798 8800
* 1 8306
= 8460 8802
refl 8454
law 8804
subst 8803 168 8189 8634 8805
subst 8462 8770 8649 8801 8806
subst 8462 8649 8473 8769 8807
subst 8462 8473 8464 8647 8808
subst 8462 8464 2880 8470 8809
subst 8461 8454 2880 8810 8805
* 4514 1
= 8812 8333
= 1 8457
= 8457 1
* 464 253
* 8816 2880
* 549 230
* 8818 4514
* 1 4514
= 8819 8820
* 549 1
= 8822 8391
spec 66 464 1351
spec 8823 253 8824
refl 8817
law 8826
subst 8821 8816 2880 8825 8827
= 1 8819
* 8818 1
* 549 241
= 8830 8831
* 2020 1
* 601 59
= 8833 8834
all 8835
spec 86 464 1351
spec 8836 253 8837
spec 8832 2880 8838
subst 8829 8817 8455 8839 8827
subst 8815 8817 8273 8828 8840
refl 8455
law 8842
subst 8814 8455 8273 8841 8843
refl 8274
law 8845
subst 8813 8273 8455 8844 8846
subst 8459 2880 8454 8811 8847
* 8306 1
* 3460 8849
* 8460 8822
= 8850 8851
* 3506 59
* 601 1
* 238 8854
= 8853 8855
all 8856
* 233 17
* 8858 59
* 621 70
= 8859 8860
all 8861
all 8862
spec 760 168 1351
spec 8863 464 8864
spec 8857 8315 8865
spec 8852 8316 8866
subst 8453 8456 8274 8848 8867
refl 8337
law 8869
subst 8452 8337 8274 8868 8870
refl 8331
law 8872
subst 8451 8274 8337 8871 8873
subst 8336 8339 8322 8449 8874
+ 8328 1
= 8329 8876
refl 8327
law 8878
subst 8877 8272 8275 1351 8879
subst 8330 8331 8322 8875 8880
+ 8308 1
* 4515 8882
+ 8328 8427
= 8883 8884
* 8296 8
+ 8297 8433
= 8886 8887
all 8888
spec 74 2881 1351
spec 8889 8317 8890
spec 8885 1 8891
subst 8325 8327 8322 8881 8892
mp 8323 8324 8893
intro 8894
mp 8314 8319 8895
intro 8896
mp 8305 1351 8897
intro 8898
gen 8899
mp 8278 8294 8900
intro 8901
dne 8902
mp 8271 1351 8903
intro 8904
gen 8905
mp 8168 8262 8906
intro 8907
dne 8908
mp 8165 1351 8909
intro 8910
gen 8911
mp 225 1351 8912
intro 8913
dne 8914
intro 8915
intro 8916
intro 8917
intro 8918
gen 8919
gen 8920
gen 8921
gen 8922
mp 802 8155 8923
intro 8924
* 259 69
= 8926 1
* 112 83
* 112 69
* 127 8929
= 8930 1
* 112 6567
* 146 148
= 1 8933
spec 8532 70 8533
refl 756
law 8936
subst 8934 756 8932 8935 8937
= 8930 6116
= 8929 1
* 17 148
= 1 8941
= 8941 1
= 8941 70
refl 6567
law 8945
subst 8944 70 7596 7719 8946
subst 8943 8098 7961 8119 8947
subst 8942 6567 7961 8948 8946
* 17 64
= 8502 1
* 1 69
= 8511 59
refl 8952
law 8954
subst 8953 69 6265 7866 8955
* 7596 5
spec 7711 5 7712
* 70 5
= 8523 7596
refl 8959
law 8961
subst 8960 70 7596 7719 8962
= 1 8523
spec 7694 5 7724
subst 8964 8959 8950 8965 8962
subst 8951 8959 8957 8963 8966
subst 8951 8957 8952 8958 8967
subst 8951 8952 7961 8956 8968
= 8929 318
refl 83
law 8971
subst 8970 59 64 7687 8972
subst 8940 8950 7961 8969 8973
subst 8940 7961 6567 8949 8974
refl 8928
law 8976
subst 8939 83 6567 8975 8977
subst 8931 8932 756 8938 8978
spec 6968 59 6971
subst 8927 8928 756 8979 8980
gen 8981
gen 8982
gen 8983
gen 8984
mp 761 8925 8985
intro 8986
spec 221 1 1351
mp 220 8988 1351
* 168 1
* 17 7593
s 8991
= 8990 8992
imp 8993 89
all 8994
imp 8995 89
s 59
* 6 8997
= 8998 748
spec 8994 8997 1351
s 64
* 193 9001
* 1 1
* 1 9003
s 9004
= 9002 9005
subst 3149 5 193 1351 3151
* 6 5
s 9008
* 3133 9009
= 9010 1
+ 9003 9004
+ 9003 9012
+ 9003 9013
+ 1 9014
+ 1 9015
+ 1 9016
+ 51 9017
+ 51 9018
* 193 193
* 193 9020
s 9021
* 6 6
* 6 9023
s 9024
= 1 9025
= 9025 1
+ 9018 51
+ 746 747
+ 746 9029
+ 746 9030
+ 5 9031
+ 5 9032
+ 5 9033
+ 51 9034
+ 9035 51
= 9036 1
+ 9017 51
+ 51 9038
+ 9034 51
+ 51 9040
= 9041 216
= 9040 1
+ 51 9016
+ 1 9044
spec 7096 9016 7098
+ 9016 51
+ 1 9047
+ 9033 51
+ 5 9049
= 9050 8
= 9049 1
+ 51 9015
+ 1 9053
spec 7096 9015 7098
+ 9015 51
+ 1 9056
+ 9032 51
+ 5 9058
= 9059 8
= 9058 1
+ 51 9014
+ 1 9062
spec 7096 9014 7098
+ 9014 51
+ 1 9065
+ 9031 51
+ 5 9067
= 9068 8
= 9067 1
+ 51 9013
+ 9003 9071
+ 746 216
+ 746 1
+ 51 9074
= 9073 9075
+ 7593 8
+ 7593 1
+ 5 9078
= 9077 9079
all 9080
spec 34 9003 1351
spec 9081 51 9082
spec 9076 9013 9083
+ 9013 51
+ 9003 9085
+ 9030 51
+ 746 9087
= 9088 9074
= 9087 1
+ 51 9012
+ 9003 9091
spec 9076 9012 9083
+ 9012 51
+ 9003 9094
+ 9029 51
+ 746 9096
= 9097 9074
= 9096 1
+ 51 9004
+ 9003 9100
spec 9076 9004 9083
+ 9004 51
+ 9003 9103
+ 747 51
+ 746 9105
= 9106 9074
+ 747 1
+ 1 747
= 9108 9109
spec 15 9004 1351
spec 9110 51 9111
refl 9104
law 9113
subst 9107 9103 9100 9112 9114
+ 9029 1
+ 746 9108
= 9116 9117
+ 7593 5
+ 9119 1
= 9120 9077
all 9121
spec 23 9003 1351
spec 9122 9004 9123
spec 9118 51 9124
subst 9099 9104 9101 9115 9125
subst 9099 9101 9091 9102 9126
refl 9095
law 9128
subst 9098 9094 9091 9127 9129
+ 9030 1
+ 746 9116
= 9131 9132
spec 9122 9012 9123
spec 9133 51 9134
subst 9090 9095 9092 9130 9135
subst 9090 9092 9071 9093 9136
refl 9086
law 9138
subst 9089 9085 9071 9137 9139
+ 9031 1
+ 746 9131
= 9141 9142
spec 9122 9013 9123
spec 9143 51 9144
subst 9070 9086 9072 9140 9145
subst 9070 9072 9062 9084 9146
refl 9066
law 9148
subst 9069 9065 9062 9147 9149
+ 9032 1
+ 5 9141
= 9151 9152
spec 22 9014 5551
spec 9153 51 9154
subst 9061 9066 9063 9150 9155
subst 9061 9063 9053 9064 9156
refl 9057
law 9158
subst 9060 9056 9053 9157 9159
+ 9033 1
+ 5 9151
= 9161 9162
spec 22 9015 5551
spec 9163 51 9164
subst 9052 9057 9054 9160 9165
subst 9052 9054 9044 9055 9166
refl 9048
law 9168
subst 9051 9047 9044 9167 9169
+ 9034 1
+ 5 9161
= 9171 9172
spec 22 9016 5551
spec 9173 51 9174
subst 9043 9048 9045 9170 9175
subst 9043 9045 9018 9046 9176
refl 9039
law 9178
subst 9042 9038 9018 9177 9179
+ 9035 1
+ 51 9171
= 9181 9182
spec 7642 9017 7643
spec 9183 51 9184
subst 9037 9039 9019 9180 9185
s 9018
= 1 9036
+ 9018 0
s 9189
+ 9035 0
s 9191
= 9192 193
add0 9018
law 9194
refl 9190
law 9196
subst 9193 9189 9018 9195 9197
addS 9018 0
law 9199
subst 9037 9190 9187 9198 9200
refl 9028
law 9202
subst 9188 9028 9187 9201 9203
= 9025 193
= 9024 1
+ 1 9003
+ 1 9207
+ 51 9208
* 216 9209
+ 5 746
+ 5 9211
+ 51 9212
* 5771 9213
= 9214 1
+ 1 9013
+ 9209 9216
+ 5 9030
+ 9213 9218
= 9219 1
+ 9208 9216
+ 51 9221
+ 9212 9218
+ 51 9223
= 9224 216
= 9223 1
+ 9207 9216
+ 1 9227
+ 9211 9218
+ 5 9229
= 9230 8
= 9229 1
+ 9003 9216
+ 1 9233
+ 746 9218
+ 5 9235
= 9236 8
+ 746 8
+ 5 9074
= 9238 9239
spec 9081 1 9082
spec 9240 9013 9241
refl 9234
law 9243
subst 9237 9233 9015 9242 9244
+ 9211 1
= 9246 9239
spec 22 9003 5551
spec 9247 9216 9248
subst 9232 9234 9016 9245 9249
refl 9228
law 9251
subst 9231 9227 9016 9250 9252
+ 9212 1
+ 5 9246
= 9254 9255
spec 22 9207 5551
spec 9256 9216 9257
subst 9226 9228 9017 9253 9258
refl 9222
law 9260
subst 9225 9221 9017 9259 9261
+ 9213 1
+ 51 9254
= 9263 9264
spec 7642 9208 7643
spec 9265 9216 9266
subst 9220 9222 9018 9262 9267
* 51 9209
* 1 9209
+ 9269 9270
* 51 9213
* 5 9213
+ 9272 9273
= 9274 1
+ 9209 9270
+ 9213 9273
= 9277 9263
= 9273 1
* 1 9208
+ 52 9280
* 5 9212
+ 5603 9282
= 9283 1
+ 1 9280
+ 5 9282
= 9286 8
= 9282 1
* 1 9207
+ 9003 9289
* 5 9211
+ 746 9291
= 9292 9074
* 5 8
+ 746 59
= 9294 9295
spec 73 1 5657
spec 9296 9003 9297
refl 9290
law 9299
subst 9293 9289 9012 9298 9300
spec 9296 9207 9297
subst 9288 9290 9013 9301 9302
refl 9285
law 9304
subst 9287 9280 9013 9303 9305
+ 1 9282
= 9283 9307
refl 9281
law 9309
subst 9308 52 1 5665 9310
subst 9284 9285 9216 9306 9311
spec 5672 9208 5673
subst 9279 9281 9216 9312 9313
refl 9276
law 9315
subst 9278 9270 9216 9314 9316
+ 1 9273
= 9274 9318
= 9272 1
* 51 9208
+ 2236 9321
* 51 9212
+ 2236 9323
= 9324 1
+ 51 9321
+ 51 9323
= 9327 216
= 9323 1
* 51 9207
+ 55 9330
* 51 9211
+ 445 9332
= 9333 1
+ 1 9330
+ 5 9332
= 9336 8
= 9332 1
* 51 9003
+ 55 9339
* 51 746
+ 445 9341
= 9342 1
+ 1 9339
+ 5 9341
= 9345 8
spec 56 9003 1351
refl 9344
law 9348
subst 9346 9339 9003 9347 9349
+ 1 9341
= 9342 9351
refl 9340
law 9353
subst 9352 55 1 2155 9354
subst 9343 9344 9207 9350 9355
spec 7064 1 7065
spec 7063 9003 9357
subst 9338 9340 9207 9356 9358
refl 9335
law 9360
subst 9337 9330 9207 9359 9361
+ 1 9332
= 9333 9363
refl 9331
law 9365
subst 9364 55 1 2155 9366
subst 9334 9335 9208 9362 9367
spec 7063 9207 9357
subst 9329 9331 9208 9368 9369
refl 9326
law 9371
subst 9328 9321 9208 9370 9372
+ 1 9323
= 9324 9374
refl 9322
law 9376
subst 9375 2236 51 2318 9377
subst 9325 9326 9209 9373 9378
spec 7787 9208 7788
subst 9320 9322 9209 9379 9380
refl 9271
law 9382
subst 9319 9269 9209 9381 9383
subst 9275 9276 9217 9317 9384
spec 5775 1 5776
spec 5774 9209 9386
subst 9215 9271 9217 9385 9387
subst 9215 9217 9018 9268 9388
* 216 9020
* 5771 9023
= 9391 5772
= 9023 1
* 216 216
* 5771 5771
= 9395 1
+ 216 9207
spec 7641 9207 8230
* 1 216
+ 7785 9399
* 51 5771
* 5 5771
+ 9401 9402
= 9403 1
+ 216 9399
+ 5771 9402
= 9406 7640
= 9402 1
+ 52 9003
+ 5603 746
+ 1 746
= 9410 9411
refl 9409
law 9413
subst 9412 52 1 5665 9414
spec 5672 1 5673
subst 9408 9409 9207 9415 9416
refl 9405
law 9418
subst 9407 9399 9207 9417 9419
+ 1 9402
= 9403 9421
= 9401 1
+ 2236 445
= 9424 1
+ 51 55
+ 51 445
= 9427 216
refl 9426
law 9429
subst 9428 55 1 2155 9430
+ 1 445
= 9424 9432
refl 7786
law 9434
subst 9433 2236 51 2318 9435
subst 9425 9426 216 9431 9436
spec 7787 1 7788
subst 9423 7786 216 9437 9438
refl 9400
law 9440
subst 9422 7785 216 9439 9441
subst 9404 9405 9397 9420 9442
spec 5774 216 9386
subst 9396 9400 9397 9443 9444
subst 9396 9397 9209 9398 9445
* 216 193
* 5771 6
= 9448 5772
refl 9447
law 9450
subst 9449 193 216 8251 9451
* 1 6
= 9023 9453
refl 9020
law 9455
subst 9454 193 216 8251 9456
subst 9393 9447 9394 9452 9457
subst 9393 9394 9209 9446 9458
refl 9390
law 9460
subst 9392 9020 9209 9459 9461
* 1 9023
= 9024 9463
refl 9021
law 9465
subst 9464 193 216 8251 9466
subst 9206 9390 9210 9462 9467
subst 9206 9210 9018 9389 9468
refl 9022
law 9470
subst 9205 9021 9018 9469 9471
subst 9027 9187 9028 9204 9472
subst 9027 9028 9019 9186 9473
subst 9026 9022 9019 9474 9471
+ 51 216
+ 51 9207
* 9476 9477
+ 51 5771
+ 51 9211
* 9479 9480
= 9481 1
+ 1 9216
+ 51 9483
+ 9477 9484
+ 5 9218
+ 51 9486
+ 9480 9487
= 9488 1
+ 9207 9484
+ 51 9490
+ 9211 9487
+ 51 9492
= 9493 216
= 9492 1
+ 9003 9484
+ 1 9496
+ 746 9487
+ 5 9498
= 9499 8
= 9498 1
+ 9003 9483
+ 51 9502
+ 746 9486
+ 51 9504
= 9505 216
= 9504 1
spec 9240 9216 9241
subst 9507 9234 9016 9245 9508
refl 9503
law 9510
subst 9506 9502 9016 9509 9511
spec 9076 9483 9083
subst 9501 9503 9044 9512 9513
refl 9497
law 9515
subst 9500 9496 9044 9514 9516
spec 9247 9484 9248
subst 9495 9497 9045 9517 9518
subst 9495 9045 9018 9046 9519
refl 9491
law 9521
subst 9494 9490 9018 9520 9522
+ 9480 1
+ 51 9246
= 9524 9525
spec 7642 9207 7643
spec 9526 9484 9527
subst 9489 9491 9019 9523 9528
* 51 9477
* 216 9477
+ 9530 9531
* 51 9480
* 5771 9480
+ 9533 9534
= 9535 1
+ 9477 9531
+ 9480 9534
= 9538 9524
= 9534 1
+ 1 9012
+ 9477 9541
+ 5 9029
+ 9480 9543
= 9544 1
+ 9207 9541
+ 51 9546
+ 9211 9543
+ 51 9548
= 9549 216
= 9548 1
+ 9003 9541
+ 1 9552
+ 746 9543
+ 5 9554
= 9555 8
spec 9240 9012 9241
refl 9553
law 9558
subst 9556 9552 9216 9557 9559
spec 9247 9541 9248
subst 9551 9553 9483 9560 9561
refl 9547
law 9563
subst 9550 9546 9483 9562 9564
spec 9526 9541 9527
subst 9545 9547 9484 9565 9566
* 1 9477
+ 9530 9568
* 5 9480
+ 9533 9570
= 9571 1
+ 9477 9568
+ 9480 9570
= 9574 9524
= 9570 1
+ 52 9289
+ 5603 9291
= 9578 1
+ 1 9289
+ 5 9291
= 9581 8
refl 9580
law 9583
subst 9582 9289 9012 9298 9584
+ 1 9291
= 9578 9586
refl 9577
law 9588
subst 9587 52 1 5665 9589
subst 9579 9580 9541 9585 9590
spec 5672 9207 5673
subst 9576 9577 9541 9591 9592
refl 9573
law 9594
subst 9575 9568 9541 9593 9595
+ 1 9570
= 9571 9597
= 9533 1
+ 2236 9330
+ 2236 9332
= 9601 1
+ 51 9330
+ 51 9332
= 9604 216
refl 9603
law 9606
subst 9605 9330 9207 9359 9607
= 9601 9363
refl 9600
law 9610
subst 9609 2236 51 2318 9611
subst 9602 9603 9477 9608 9612
spec 7787 9207 7788
subst 9599 9600 9477 9613 9614
refl 9569
law 9616
subst 9598 9530 9477 9615 9617
subst 9572 9573 9542 9596 9618
spec 5774 9477 9386
subst 9540 9569 9542 9619 9620
subst 9540 9542 9484 9567 9621
refl 9537
law 9623
subst 9539 9531 9484 9622 9624
+ 1 9534
= 9535 9626
refl 9532
law 9628
subst 9627 9530 9477 9615 9629
subst 9536 9537 9485 9625 9630
* 9479 1
+ 55 5772
= 9632 9633
spec 5775 216 5776
spec 9634 9477 9635
subst 9482 9532 9485 9631 9636
subst 9482 9485 9019 9529 9637
* 193 1
s 9639
* 9476 9640
* 9479 9009
= 9642 9632
= 9009 1
+ 9207 51
+ 9211 51
= 9646 1
+ 51 9003
+ 1 9648
spec 7096 9003 7098
+ 9003 51
+ 1 9651
+ 746 51
+ 5 9653
= 9654 8
= 9074 9411
spec 15 9003 1351
spec 9656 51 9657
refl 9652
law 9659
subst 9655 9651 9648 9658 9660
spec 9247 51 9248
subst 9647 9652 9649 9661 9662
subst 9647 9649 9477 9650 9663
s 9207
= 1 9646
+ 9207 0
s 9667
+ 9211 0
s 9669
= 9670 193
add0 9207
law 9672
refl 9668
law 9674
subst 9671 9667 9207 9673 9675
addS 9207 0
law 9677
subst 9647 9668 9665 9676 9678
refl 9645
law 9680
subst 9666 9645 9665 9679 9681
= 9009 193
= 9008 1
* 216 1
* 5771 5
= 9686 1
+ 55 9003
+ 445 746
= 9689 9411
refl 9688
law 9691
subst 9690 55 1 2155 9692
spec 5774 1 9386
subst 9687 9688 9207 9693 9694
= 9008 64
refl 9639
law 9697
subst 9696 193 216 8251 9698
subst 9684 9685 9207 9695 9699
refl 9640
law 9701
subst 9683 9639 9207 9700 9702
subst 9644 9665 9645 9682 9703
subst 9644 9645 9477 9664 9704
refl 9641
law 9706
subst 9643 9640 9477 9705 9707
* 1 9009
= 9010 9709
s 193
= 3133 1
+ 216 51
+ 5771 51
= 9714 1
+ 51 2344
+ 51 8205
= 9717 216
refl 9716
law 9719
subst 9718 2344 216 8235 9720
spec 7641 51 8230
subst 9715 9716 9476 9721 9722
s 216
= 1 9714
+ 216 0
s 9726
+ 5771 0
s 9728
= 9729 193
add0 216
law 9731
refl 9727
law 9733
subst 9730 9726 216 9732 9734
addS 216 0
law 9736
subst 9715 9727 9724 9735 9737
refl 9713
law 9739
subst 9725 9713 9724 9738 9740
= 3133 193
refl 9711
law 9743
subst 9742 193 216 8251 9744
subst 9712 9724 9713 9741 9745
subst 9712 9713 9476 9723 9746
* 9711 9640
refl 9748
law 9749
subst 9710 9711 9476 9747 9750
subst 9011 9641 9478 9708 9751
subst 9011 9478 9019 9638 9752
subst 9011 9019 9022 9475 9753
subst 9006 193 5 9007 9754
mp 8999 9000 9755
intro 9756
mp 8996 1351 9757
intro 9758
gen 9759
mp 196 8989 9760
intro 9761
dne 9762
intro 9763
gen 9764
mp 754 8987 9765
intro 9766
= 8 253
imp 9768 89
all 9769
imp 9770 89
imp 9771 731
imp 220 9772
all 9773
imp 9774 735
imp 9775 89
imp 9776 89
imp 220 9777
imp 9778 89
imp 9779 89
all 9780
imp 9781 89
imp 743 9782
all 9783
= 8 0
imp 9785 89
all 9786
imp 9787 89
imp 9788 731
imp 220 9789
all 9790
imp 9791 200
imp 9792 89
imp 9793 89
imp 220 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
ind 743
= 59 168
imp 9801 89
all 9802
imp 9803 89
imp 9788 9804
imp 220 9805
all 9806
imp 102 89
imp 9807 9808
imp 9809 89
imp 9810 89
imp 519 9811
imp 9812 89
spec 9797 193 1351
mp 519 1351 8170
= 216 0
imp 9816 89
all 9817
imp 9818 89
spec 181 0 1351
spec 1824 1 1825
spec 1823 0 9821
mp 220 9822 1351
mp 9788 9823 1351
mp 9819 9820 9824
intro 9825
dne 9826
intro 9827
intro 9828
gen 9829
mp 9807 1351 9830
mp 102 9831 4890
intro 9832
mp 9810 9815 9833
intro 9834
mp 9813 9814 9835
intro 9836
mp 9799 9800 9837
= 8 230
imp 9839 89
all 9840
imp 9841 89
imp 9842 731
imp 220 9843
all 9844
imp 937 89
imp 9845 9846
imp 9847 89
imp 9848 89
imp 220 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
* 5 168
= 216 9855
imp 9856 89
all 9857
imp 9858 89
* 17 253
= 59 9860
imp 9861 89
all 9862
imp 9863 89
imp 9771 9864
imp 220 9865
all 9866
= 113 9855
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9867 9872
imp 9873 89
imp 9874 89
imp 9859 9875
imp 9876 89
spec 9852 9453 1351
spec 700 1 1351
spec 699 6 9879
mp 220 9880 1351
spec 519 5 1351
mp 1819 9881 9882
mp 9859 1351 9883
= 1 168
imp 9885 89
= 70 112
imp 9887 89
all 9888
imp 9889 89
= 70 148
imp 9891 89
all 9892
imp 9893 89
imp 9890 9894
spec 712 1 1351
spec 711 5 9896
spec 9895 168 9897
imp 769 817
imp 220 9899
spec 9900 1 1351
mp 220 9901 1351
spec 714 17 7475
spec 209 168 7473
mp 9771 9904 1351
mp 9886 9905 1351
mp 365 9903 9906
mp 727 9902 9907
mp 731 9898 9908
mp 9864 1351 9909
intro 9910
= 64 9855
spec 9862 5 1351
= 7596 9860
subst 1217 1 168 1351 2118
* 1 253
= 353 9916
spec 66 168 1351
spec 9917 5 9918
subst 9914 168 1 9915 9919
mp 9912 9913 9920
intro 9921
mp 9864 1351 9922
intro 9923
mp 9886 9911 9924
intro 9925
dne 9926
intro 9927
intro 9928
gen 9929
mp 9867 1351 9930
= 8 9855
imp 9932 89
all 9933
imp 9934 89
spec 4034 1 4035
spec 5065 9453 9936
mp 121 9937 1351
spec 722 1 1351
spec 721 6 9939
mp 1819 9940 9882
mp 9935 9938 9941
mp 9871 9931 9942
intro 9943
mp 9874 9884 9944
intro 9945
mp 9877 9878 9946
intro 9947
intro 9948
mp 121 1351 1351
intro 9950
intro 9951
mp 736 1351 9952
intro 9953
dne 9954
mp 121 9949 9955
intro 9956
mp 734 1351 1351
intro 9958
intro 9959
mp 736 1351 9960
intro 9961
dne 9962
mp 734 9957 9963
intro 9964
mp 737 1351 1351
intro 9966
intro 9967
mp 739 1351 9968
intro 9969
dne 9970
mp 737 9965 9971
intro 9972
mp 739 1351 4213
intro 9974
dne 9975
mp 220 9973 9976
intro 9977
mp 740 9978 1351
mp 9854 1351 9979
intro 9980
gen 9981
mp 742 1351 9982
intro 9983
dne 9984
intro 9985
gen 9986
mp 9784 9838 9987
gen 9988
mp 745 9767 9989
intro 9990
+ 5606 1
= 9992 69
imp 9993 89
all 9994
imp 9995 89
= 25 5606
imp 9997 89
all 9998
imp 9999 89
= 113 6452
imp 10001 89
all 10002
imp 10003 89
+ 6452 1
= 10005 5
imp 10006 89
all 10007
imp 10008 89
imp 10009 121
imp 10004 10010
spec 5066 5603 5067
spec 10011 59 10012
= 5 5603
imp 276 121
spec 110 5 1351
spec 10015 5603 10016
= 1 5606
refl 5603
law 10019
subst 10018 5603 5 5629 10020
mp 10014 10017 10021
mp 10000 10013 10022
= 10005 148
imp 10024 89
all 10025
imp 10026 89
imp 220 10027
imp 7286 10028
= 147 269
imp 10030 89
all 10031
imp 10032 89
imp 108 10033
imp 5116 10034
all 10035
= 3750 112
imp 10037 89
all 10038
imp 10039 89
* 232 17
+ 10041 1
= 10042 148
imp 10043 89
all 10044
imp 10045 89
imp 108 10046
imp 10040 10047
all 10048
all 10049
spec 157 5 1351
spec 10050 5 10051
spec 10036 51 10052
spec 10029 1 10053
mp 4248 10054 4250
mp 220 10055 1351
mp 9996 10023 10056
intro 10057
gen 10058
gen 10059
mp 723 9991 10060
intro 10061
+ 8207 1
= 10063 8205
imp 10064 89
all 10065
imp 10066 89
= 6331 18
imp 10068 89
all 10069
imp 10070 89
imp 10071 5063
all 10072
spec 166 5 1351
spec 10073 1 10074
spec 164 51 10075
= 169 8205
imp 10077 89
all 10078
imp 10079 89
= 10063 168
imp 10081 89
all 10082
imp 10083 89
+ 6614 1
= 10085 253
imp 10086 89
all 10087
imp 10088 89
= 10085 5
imp 10090 89
all 10091
imp 10092 89
imp 2380 10093
imp 10089 10094
+ 5784 1
= 10096 17
imp 10097 89
all 10098
imp 10099 89
= 10096 5
imp 10101 89
all 10102
imp 10103 89
imp 108 10104
imp 10100 10105
all 10106
spec 125 8205 1351
spec 10107 6 10108
spec 10095 2344 10109
= 8205 6
imp 8209 10093
spec 110 8205 1351
spec 10112 6 10113
refl 6
law 10115
subst 9885 6 5771 8223 10116
subst 8209 5771 6 10117 8206
mp 10111 10114 10118
mp 10084 10110 10119
= 7 8205
imp 10121 89
all 10122
imp 10123 89
= 254 168
imp 10125 89
all 10126
imp 10127 89
imp 186 2380
imp 10128 10129
spec 2393 193 2394
spec 10130 2344 10131
mp 173 10132 1351
= 193 2344
imp 8233 186
spec 110 193 1351
spec 10135 2344 10136
subst 8236 2344 216 8235 8249
subst 8233 216 2344 10138 8251
mp 10134 10137 10139
mp 10124 10133 10140
mp 10080 10120 10141
mp 10067 10076 10142
intro 10143
gen 10144
gen 10145
mp 716 10062 10146
intro 10147
= 6116 299
imp 10149 89
all 10150
imp 10151 89
* 112 64
= 10153 69
spec 10150 64 1351
* 127 6265
= 10156 1
* 318 5
* 269 17
= 10159 7596
refl 10158
law 10161
subst 10160 318 17 1351 10162
= 1 10159
spec 6969 1 6970
spec 6497 5 10165
subst 10164 10158 10153 10166 10162
subst 10157 10158 69 10163 10167
mp 10154 10155 10168
intro 10169
mp 10152 1351 10170
intro 10171
gen 10172
mp 704 1351 10173
intro 10174
dne 10175
intro 10176
gen 10177
gen 10178
gen 10179
mp 713 10148 10180
intro 10181
+ 2236 1
= 10183 69
imp 10184 89
all 10185
imp 10186 89
= 216 2236
imp 10188 89
all 10189
imp 10190 89
= 10183 5
imp 10192 89
all 10193
imp 10194 89
imp 10195 220
imp 10191 10196
spec 1824 2236 1825
spec 10197 59 10198
= 51 2236
= 51 1
imp 10201 220
spec 110 51 1351
spec 10202 2236 10203
= 1 2236
refl 2236
law 10206
subst 10205 2236 51 2318 10207
mp 10200 10204 10208
mp 10191 10199 10209
= 10183 148
imp 10211 89
all 10212
imp 10213 89
imp 220 10214
imp 291 10215
= 1564 269
imp 10217 89
all 10218
imp 10219 89
imp 108 10220
imp 765 10221
all 10222
spec 5149 5 5150
spec 10223 51 10224
spec 10216 1 10225
mp 693 10226 1351
mp 220 10227 1351
mp 10187 10210 10228
intro 10229
intro 10230
gen 10231
gen 10232
mp 701 10182 10233
intro 10234
= 231 2431
imp 10236 89
all 10237
imp 10238 89
+ 2436 127
= 17 10240
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
imp 10239 10245
imp 10246 89
imp 10247 89
imp 2425 10248
imp 10249 89
imp 10250 89
imp 459 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
= 254 2431
imp 10260 89
all 10261
imp 10262 89
+ 2436 112
= 17 10264
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
imp 10263 10269
imp 10270 89
imp 10271 89
imp 2425 10272
imp 10273 89
imp 10274 89
imp 459 10275
imp 10276 89
imp 10277 89
all 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 104
imp 10259 10284
all 10285
all 10286
imp 687 10287
all 10288
imp 463 565
all 10290
all 10291
= 231 446
imp 10293 89
all 10294
imp 10295 89
+ 451 127
= 17 10297
imp 10298 89
all 10299
imp 10300 89
imp 10301 89
imp 10296 10302
imp 10303 89
imp 10304 89
imp 10292 10305
imp 10306 89
imp 10307 89
imp 459 10308
imp 10309 89
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
all 10314
imp 10315 89
imp 10292 500
imp 10317 89
imp 10318 89
imp 459 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
imp 10327 104
imp 10316 10328
all 10329
all 10330
ind 687
imp 463 617
all 10333
all 10334
imp 10335 500
imp 10336 89
imp 10337 89
imp 459 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
imp 10346 512
spec 514 17 1351
spec 10347 1 10348
mp 10327 10349 1351
subst 1217 1 51 10350 2118
spec 10347 5 10348
mp 10316 10352 1351
subst 276 51 1 10351 10353
intro 10354
intro 10355
gen 10356
gen 10357
mp 10331 10332 10358
imp 2806 2476
all 10360
all 10361
= 254 3854
imp 10363 89
all 10364
imp 10365 89
+ 3859 112
= 17 10367
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
imp 10366 10372
imp 10373 89
imp 10374 89
imp 10362 10375
imp 10376 89
imp 10377 89
imp 459 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
imp 10383 89
all 10384
imp 10385 89
= 17 6108
imp 10387 89
imp 10386 10388
imp 10389 89
imp 10390 89
all 10391
= 254 2485
imp 10393 89
all 10394
imp 10395 89
+ 2490 112
= 17 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10396 10402
imp 10403 89
imp 10404 89
imp 2479 10405
imp 10406 89
imp 10407 89
imp 459 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 4069 2612
all 10417
all 10418
= 254 4052
imp 10420 89
all 10421
imp 10422 89
+ 4057 112
= 17 10424
imp 10425 89
all 10426
imp 10427 89
imp 10428 89
imp 10423 10429
imp 10430 89
imp 10431 89
imp 10419 10432
imp 10433 89
imp 10434 89
imp 459 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
= 5 5434
imp 10444 89
imp 10443 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10416 10450
imp 548 2612
all 10452
all 10453
imp 10454 585
imp 10455 89
imp 10456 89
imp 459 10457
imp 10458 89
imp 10459 89
all 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 600 2664
all 10466
all 10467
imp 10468 636
imp 10469 89
imp 10470 89
imp 459 10471
imp 10472 89
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
= 5 5781
imp 10480 89
imp 10479 10481
imp 10482 89
imp 10483 89
all 10484
imp 10485 89
imp 10465 10486
all 10487
spec 658 112 1351
spec 10488 17 10489
spec 10451 5 10490
mp 10259 10491 1351
= 17 5434
imp 10493 89
imp 10443 10494
imp 10495 89
imp 10496 89
all 10497
= 231 2485
imp 10499 89
all 10500
imp 10501 89
+ 2490 127
= 17 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
imp 10502 10508
imp 10509 89
imp 10510 89
imp 2479 10511
imp 10512 89
imp 10513 89
imp 459 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
all 10520
imp 10521 89
imp 2551 89
imp 2615 10523
imp 10524 89
imp 10525 89
imp 459 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 2912 2664
all 10535
all 10536
* 1440 5
s 10538
= 254 10539
imp 10540 89
all 10541
imp 10542 89
* 1 10539
+ 10544 112
= 17 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10543 10550
imp 10551 89
imp 10552 89
imp 10537 10553
imp 10554 89
imp 10555 89
imp 459 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 10481
imp 10565 89
imp 10566 89
all 10567
imp 10568 89
imp 10534 10569
imp 548 2664
all 10571
all 10572
imp 10573 585
imp 10574 89
imp 10575 89
imp 459 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
* 5 2950
s 10585
+ 10586 1
= 10587 470
imp 10588 89
all 10589
imp 10590 89
+ 475 10585
= 127 10592
imp 10593 89
all 10594
imp 10595 89
imp 10596 89
imp 10591 10597
imp 10598 89
imp 394 10599
imp 600 10600
all 10601
all 10602
imp 10603 636
imp 10604 89
imp 10605 89
imp 459 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
= 5 8391
imp 10615 89
imp 10614 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10584 10621
all 10622
spec 658 127 1351
spec 10623 112 10624
spec 10570 5 10625
mp 10522 10626 1351
= 5453 1
mp 10493 1351 1351
intro 10629
intro 10630
mp 10495 1351 10631
intro 10632
dne 10633
subst 312 17 5434 10634 1843
= 5453 5781
= 231 4052
imp 10637 89
all 10638
imp 10639 89
+ 4057 127
= 17 10641
imp 10642 89
all 10643
imp 10644 89
imp 10645 89
imp 10640 10646
imp 10647 89
imp 10648 89
imp 10419 10649
imp 10650 89
imp 10651 89
imp 459 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
= 1607 10539
imp 10661 89
all 10662
imp 10663 89
+ 10544 232
= 17 10665
imp 10666 89
all 10667
imp 10668 89
imp 10669 89
imp 10664 10670
imp 10671 89
imp 10672 89
imp 10537 10673
imp 10674 89
imp 10675 89
imp 459 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 10564 276
imp 10684 10685
= 169 2648
imp 10687 89
all 10688
imp 10689 89
imp 10690 10600
all 10691
all 10692
* 2552 5
s 10694
= 231 10695
imp 10696 89
all 10697
imp 10698 89
* 1 10695
+ 10700 127
= 17 10701
imp 10702 89
all 10703
imp 10704 89
imp 10705 89
imp 10699 10706
imp 10707 89
imp 10708 89
imp 10693 10709
imp 10710 89
imp 10711 89
imp 459 10712
imp 10713 89
imp 10714 89
all 10715
imp 10716 89
imp 10717 89
all 10718
imp 10719 89
= 254 10695
imp 10721 89
all 10722
imp 10723 89
+ 10700 112
= 17 10725
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
imp 10724 10730
imp 10731 89
imp 10732 89
imp 10693 10733
imp 10734 89
imp 10735 89
imp 459 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
imp 10744 104
imp 10720 10745
all 10746
spec 10747 5 1351
spec 10686 1 10748
= 112 1104
imp 10750 89
imp 10660 10751
mp 10660 1351 1351
intro 10753
intro 10754
mp 10752 1351 10755
intro 10756
dne 10757
mp 10660 10749 10758
mp 10443 1351 1351
intro 10760
intro 10761
mp 10495 1351 10762
intro 10763
dne 10764
mp 10443 10759 10765
refl 1104
law 10767
subst 10636 5 1 10766 10768
subst 10628 5434 17 10635 10769
mp 10750 1351 1351
intro 10771
intro 10772
mp 10752 1351 10773
intro 10774
dne 10775
subst 4721 1104 17 10770 10776
mp 1919 1351 10777
intro 10778
gen 10779
mp 10498 10627 10780
intro 10781
dne 10782
mp 37 1351 10783
intro 10784
gen 10785
mp 10392 10492 10786
intro 10787
dne 10788
intro 10789
intro 10790
gen 10791
gen 10792
intro 10793
gen 10794
mp 10289 10359 10795
gen 10796
mp 689 10235 10797
intro 10798
imp 10392 89
= 112 5434
imp 10801 89
imp 10443 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
s 8858
= 7 10808
imp 10809 89
all 10810
imp 10811 89
* 1 10808
+ 10813 5
= 112 10814
imp 10815 89
all 10816
imp 10817 89
imp 10818 89
imp 10812 10819
imp 10820 89
imp 10821 89
all 10822
imp 2712 89
all 10824
imp 10825 89
all 10826
spec 542 5 1351
spec 10827 1 10828
spec 540 112 10829
= 127 5781
imp 10831 89
imp 10564 10832
imp 10833 89
imp 10834 89
all 10835
imp 10836 89
spec 10835 1 1351
= 127 452
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 450 10843
imp 10844 89
= 464 387
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 385 10850
imp 10851 89
= 464 2468
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 2467 10857
imp 10858 89
imp 10852 10859
imp 2806 10860
all 10861
all 10862
= 169 3854
imp 10864 89
all 10865
imp 10866 89
+ 3859 17
= 127 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 10867 10873
imp 10874 89
imp 10875 89
imp 10863 10876
imp 10877 89
imp 10878 89
imp 10845 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
spec 10441 17 1351
= 444 2779
imp 10886 89
all 10887
imp 10888 89
+ 2784 51
= 112 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 10889 10895
imp 10896 89
* 468 127
s 10898
= 604 10899
imp 10900 89
all 10901
imp 10902 89
* 1 10899
+ 10904 602
= 232 10905
imp 10906 89
all 10907
imp 10908 89
imp 10909 89
imp 10903 10910
imp 10911 89
imp 1047 10912
imp 600 10913
all 10914
all 10915
imp 10916 10822
imp 10917 89
imp 10918 89
imp 10897 10919
imp 10920 89
spec 10882 5 1351
mp 10897 1351 1351
= 254 1440
imp 10924 89
all 10925
imp 10926 89
* 2827 232
s 10928
= 2463 10929
imp 10930 89
all 10931
imp 10932 89
* 1 10929
+ 10934 2461
= 464 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10933 10940
imp 10941 89
imp 3545 10942
imp 10927 10943
* 468 464
s 10945
= 2599 10946
imp 10947 89
all 10948
imp 10949 89
* 1 10946
+ 10951 2597
= 549 10952
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
imp 10950 10957
imp 10958 89
imp 904 10959
imp 2556 10960
all 10961
spec 10962 5 1351
spec 10944 1 10963
= 3777 1414
imp 10965 89
all 10966
imp 10967 89
imp 3797 2380
imp 1982 10969
spec 2393 464 2394
spec 10970 544 10971
mp 600 10972 1351
spec 102 464 1351
mp 10968 10973 10974
mp 2422 10964 10975
mp 1047 10976 1351
intro 10977
intro 10978
gen 10979
gen 10980
mp 10916 1351 10981
mp 10821 10982 1351
intro 10983
mp 10918 10923 10984
intro 10985
mp 10921 10922 10986
intro 10987
mp 10884 10885 10988
intro 10989
mp 10443 1351 10990
* 2429 17
s 10992
= 467 10993
imp 10994 89
all 10995
imp 10996 89
* 1 10993
+ 10998 465
= 112 10999
imp 11000 89
all 11001
imp 11002 89
imp 11003 89
imp 10997 11004
imp 11005 89
= 231 10993
imp 11007 89
all 11008
imp 11009 89
+ 10998 127
= 112 11011
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
imp 11010 11016
imp 11017 89
* 2483 112
s 11019
= 1607 11020
imp 11021 89
all 11022
imp 11023 89
* 1 11020
+ 11025 232
= 127 11026
imp 11027 89
all 11028
imp 11029 89
imp 11030 89
imp 11024 11031
imp 11032 89
= 7 11020
imp 11034 89
all 11035
imp 11036 89
+ 11025 5
= 127 11038
imp 11039 89
all 11040
imp 11041 89
imp 11042 89
imp 11037 11043
imp 11044 89
imp 11045 4721
imp 11033 11046
* 2536 127
s 11048
= 169 11049
imp 11050 89
all 11051
imp 11052 89
* 1 11049
+ 11054 17
= 232 11055
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 11053 11060
imp 11061 89
= 7 11049
imp 11063 89
all 11064
imp 11065 89
+ 11054 5
= 232 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 11066 11072
imp 11073 89
imp 11074 104
imp 11062 11075
all 11076
imp 3545 104
imp 3533 11078
all 11079
all 11080
= 549 416
imp 11082 89
all 11083
imp 11084 89
imp 11085 89
imp 414 11086
imp 11087 89
= 549 428
imp 11089 89
all 11090
imp 11091 89
imp 11092 89
imp 427 11093
imp 11094 89
imp 11095 104
imp 11088 11096
all 11097
all 11098
all 11099
spec 441 17 1351
spec 11100 5 11101
spec 11081 230 11102
spec 11077 112 11103
spec 11047 5434 11104
mp 11018 11105 1351
= 1607 233
imp 11107 89
all 11108
imp 11109 89
= 4050 544
imp 11111 89
all 11112
imp 11113 89
* 544 112
s 11115
= 7 11116
imp 11117 89
all 11118
imp 11119 89
* 1 11116
+ 11121 5
= 127 11122
imp 11123 89
all 11124
imp 11125 89
imp 11126 89
imp 11120 11127
imp 11128 89
= 552 11020
imp 11130 89
all 11131
imp 11132 89
+ 11025 550
= 127 11134
imp 11135 89
all 11136
imp 11137 89
imp 11138 89
imp 11133 11139
imp 11140 89
imp 11129 11141
imp 11114 11142
imp 2422 10913
all 11144
spec 11145 127 1351
spec 11143 1 11146
spec 92 230 1351
mp 11110 11147 11148
mp 10821 11149 1351
mp 11006 11106 11150
mp 10801 10991 11151
intro 11152
mp 10804 10838 11153
intro 11154
mp 10837 1351 11155
intro 11156
gen 11157
mp 10823 10830 11158
intro 11159
dne 11160
intro 11161
mp 584 1351 1351
intro 11163
intro 11164
mp 586 1351 11165
intro 11166
dne 11167
mp 584 11162 11168
intro 11169
mp 568 1351 1351
intro 11171
intro 11172
mp 586 1351 11173
intro 11174
dne 11175
mp 568 11170 11176
intro 11177
mp 587 1351 1351
intro 11179
intro 11180
mp 589 1351 11181
intro 11182
dne 11183
mp 587 11178 11184
intro 11185
mp 589 1351 3435
intro 11187
dne 11188
mp 459 11186 11189
intro 11190
mp 590 11191 1351
mp 10807 1351 11192
intro 11193
gen 11194
mp 592 1351 11195
intro 11196
dne 11197
mp 10800 1351 11198
intro 11199
gen 11200
mp 595 1351 11201
intro 11202
dne 11203
intro 11204
gen 11205
gen 11206
gen 11207
mp 659 10799 11208
intro 11209
imp 403 89
all 11211
+ 852 5
= 11213 17
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 427 11218
imp 11219 89
imp 11220 89
all 11221
imp 11222 89
* 193 5
spec 531 11224 1351
spec 11223 17 11225
imp 435 89
all 11227
imp 11228 89
spec 11227 1 1351
= 11213 232
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
imp 427 11235
imp 11236 89
imp 11237 435
* 782 1
+ 11239 5
= 11240 464
imp 11241 89
all 11242
imp 11243 89
imp 11244 89
imp 2514 11245
imp 11246 89
imp 11247 2523
all 11248
= 396 549
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 385 11254
imp 11255 89
= 549 387
imp 11257 89
all 11258
imp 11259 89
imp 11260 89
imp 385 11261
imp 11262 89
imp 11256 11263
all 11264
all 11265
spec 536 112 1351
spec 11266 17 11267
spec 11249 5 11268
spec 11238 1 11269
mp 403 11270 1351
mp 394 11230 11271
intro 11272
mp 11229 1351 11273
intro 11274
gen 11275
mp 11212 11226 11276
intro 11277
dne 11278
gen 11279
gen 11280
gen 11281
mp 543 11210 11282
intro 11283
mp 385 1351 1351
intro 11285
intro 11286
mp 402 1351 11287
intro 11288
dne 11289
mp 385 1351 11290
mp 400 1351 1351
intro 11292
intro 11293
mp 402 1351 11294
intro 11295
dne 11296
spec 418 1 1351
+ 5000 17
= 11299 42
= 852 415
spec 66 381 1351
spec 11301 1 11302
refl 396
law 11304
subst 11300 395 386 11303 11305
= 1 11299
subst 11307 396 127 1351 11305
subst 1477 396 387 11306 11308
mp 388 11298 11309
intro 11310
mp 420 1351 11311
intro 11312
gen 11313
mp 399 11297 11314
intro 11315
dne 11316
mp 391 11291 11317
intro 11318
intro 11319
gen 11320
gen 11321
gen 11322
gen 11323
mp 537 11284 11324
intro 11325
= 366 168
imp 11327 89
all 11328
imp 11329 89
imp 11330 89
imp 365 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
imp 530 11336
all 11337
= 7 168
imp 11339 89
all 11340
imp 11341 89
+ 8990 5
= 11343 0
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 11342 11348
imp 11349 89
imp 11350 89
all 11351
imp 11352 89
ind 530
+ 58 0
= 11355 0
imp 11356 89
all 11357
imp 11358 89
imp 11359 89
imp 519 11360
imp 11361 89
spec 11351 0 1351
* 193 0
+ 11364 0
= 11365 0
spec 11357 0 1351
* 6 0
+ 11368 0
= 11369 1
mul0 193
law 11371
add0 11364
law 11373
subst 11370 11364 0 11372 11374
mp 11366 11367 11375
intro 11376
mp 11359 9815 11377
intro 11378
mp 11362 11363 11379
intro 11380
mp 11353 11354 11381
+ 241 5
= 11383 253
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 7264 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
mp 524 1351 1351
intro 11394
intro 11395
mp 526 1351 11396
intro 11397
dne 11398
+ 8380 5
= 11400 230
imp 11401 89
all 11402
imp 11403 89
imp 11404 89
imp 7355 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
= 6 253
imp 11411 89
= 2822 230
imp 11413 89
all 11414
imp 11415 89
+ 241 168
= 11417 253
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 11416 11422
imp 11423 89
spec 11408 6 1351
imp 8204 89
= 2828 5
imp 11427 89
all 11428
imp 11429 89
imp 11426 11430
imp 2380 11431
spec 210 6 1351
spec 11432 253 11433
mp 4256 11434 1351
mp 11412 11435 1351
mp 11416 1351 11436
+ 353 6
= 11438 168
spec 11419 1 1351
+ 238 168
= 11441 1
s 366
+ 238 17
s 11444
= 11445 193
refl 11443
law 11447
subst 11446 366 17 1351 11448
addS 353 5
law 11450
subst 11442 11443 168 11449 11451
mp 11439 11440 11452
intro 11453
mp 11421 11437 11454
intro 11455
mp 11424 11425 11456
intro 11457
mp 11410 1351 11458
intro 11459
+ 241 0
= 11461 253
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 5124 11466
imp 11467 89
spec 11408 0 1351
spec 519 112 1351
mp 5124 1351 11470
* 253 193
+ 11472 0
= 11473 168
spec 11463 193 1351
* 230 6
+ 11476 0
= 11477 1
+ 353 253
+ 238 230
= 11480 1
+ 64 1
+ 64 168
= 11482 11483
= 1 230
subst 9885 6 253 1351 10116
refl 253
law 11487
subst 11485 253 6 11486 11488
+ 58 6
refl 11490
law 11491
subst 11484 6 253 11489 11492
subst 11481 11438 168 11452 11493
mulS 253 1
law 11495
add0 11472
law 11497
subst 11478 11472 11479 11496 11498
subst 11478 11479 168 11494 11499
mp 11474 11475 11500
intro 11501
mp 11465 11471 11502
intro 11503
mp 11468 11469 11504
intro 11505
mp 11410 1351 11506
intro 11507
mp 11412 11460 11508
intro 11509
dne 11510
mp 11410 1351 11511
intro 11512
gen 11513
mp 523 11399 11514
intro 11515
dne 11516
intro 11517
mp 365 1351 1351
intro 11519
intro 11520
mp 526 1351 11521
intro 11522
dne 11523
mp 365 11518 11524
mp 11393 1351 11525
intro 11526
gen 11527
mp 529 1351 11528
intro 11529
dne 11530
intro 11531
gen 11532
mp 11338 11382 11533
gen 11534
mp 532 11326 11535
intro 11536
gen 1832
mp 520 11537 11538
intro 11539
= 5 51
= 17 51
= 231 2779
imp 11543 89
all 11544
imp 11545 89
+ 2784 127
= 112 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11546 11552
imp 11553 89
imp 2792 1972
imp 11554 11555
= 169 2742
imp 11557 89
all 11558
imp 11559 89
+ 2747 17
= 127 11561
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11560 11566
imp 11567 89
= 7 2742
imp 11569 89
all 11570
imp 11571 89
+ 2747 5
= 127 11573
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 11572 11578
imp 11579 89
imp 11580 104
imp 11568 11581
all 11582
= 464 416
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
imp 414 11588
imp 11589 89
= 464 428
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 427 11595
imp 11596 89
imp 11597 104
imp 11590 11598
all 11599
all 11600
all 11601
spec 441 5 1351
spec 11602 1 11603
spec 439 0 11604
spec 11583 17 11605
spec 11556 51 11606
mp 499 11607 1351
mp 459 11608 1351
intro 11609
mp 499 1351 1351
intro 11611
intro 11612
mp 501 1351 11613
intro 11614
dne 11615
mp 499 11610 11616
intro 11617
mp 487 1351 1351
intro 11619
intro 11620
mp 501 1351 11621
intro 11622
dne 11623
mp 487 11618 11624
intro 11625
mp 502 1351 1351
intro 11627
intro 11628
mp 504 1351 11629
intro 11630
dne 11631
mp 502 11626 11632
intro 11633
mp 504 1351 3435
intro 11635
dne 11636
mp 459 11634 11637
intro 11638
mp 505 11639 1351
mp 11542 1351 11640
intro 11641
gen 11642
mp 507 1351 11643
intro 11644
dne 11645
mp 11541 1351 11646
intro 11647
gen 11648
mp 510 1351 11649
intro 11650
dne 11651
intro 11652
gen 11653
gen 11654
mp 515 11540 11655
intro 11656
+ 852 17
= 11658 232
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 414 11663
imp 11664 89
+ 5176 112
= 11666 464
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 4981 11671
imp 11672 89
= 7 4329
imp 11674 89
all 11675
imp 11676 89
+ 5176 5
= 11678 464
imp 11679 89
all 11680
imp 11681 89
imp 11682 89
imp 11677 11683
imp 11684 89
imp 11685 276
imp 11673 11686
+ 5188 17
= 11688 549
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 4368 11693
imp 11694 89
= 7 4364
imp 11696 89
all 11697
imp 11698 89
+ 5188 5
= 11700 549
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 11699 11705
imp 11706 89
imp 11707 104
imp 11695 11708
all 11709
= 354 601
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
imp 352 11715
imp 11716 89
= 366 601
imp 11718 89
all 11719
imp 11720 89
imp 11721 89
imp 365 11722
imp 11723 89
imp 11724 104
imp 11717 11725
all 11726
all 11727
spec 378 127 1351
spec 11728 380 11729
spec 11710 5 11730
spec 11687 1 11731
+ 4334 5
= 464 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 11677 11738
imp 11739 89
imp 11740 11685
+ 5210 5
= 11742 549
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 895 11747
imp 11748 89
imp 904 11749
all 11750
= 601 387
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 385 11756
imp 11757 89
= 396 601
imp 11759 89
all 11760
imp 11761 89
imp 11762 89
imp 385 11763
imp 11764 89
imp 11758 11765
all 11766
all 11767
spec 407 127 1351
spec 11768 112 11769
spec 11751 17 11770
spec 11741 5 11771
mp 423 11772 1351
mp 11665 11732 11773
spec 11741 1 11771
mp 435 11775 1351
mp 11237 11774 11776
intro 11777
intro 11778
gen 11779
gen 11780
gen 11781
gen 11782
gen 11783
mp 442 11657 11784
intro 11785
mp 393 1351 11287
intro 11787
dne 11788
mp 385 1351 11789
spec 11660 1 1351
= 11299 1
subst 11792 387 127 4922 11306
mp 397 11791 11793
intro 11794
mp 11662 1351 11795
intro 11796
gen 11797
mp 390 4913 11798
intro 11799
dne 11800
mp 400 11790 11801
intro 11802
intro 11803
gen 11804
gen 11805
gen 11806
gen 11807
mp 408 11786 11808
intro 11809
imp 243 89
all 11811
= 239 11444
= 5555 4041
imp 11814 1946
= 5785 13
imp 11816 1971
all 11817
spec 46 112 1351
spec 11818 17 11819
spec 11815 238 11820
+ 8858 127
= 11822 1
= 464 1
+ 8380 112
+ 8858 112
= 11825 11826
imp 727 276
imp 121 11828
spec 214 5 1351
spec 11829 1 11830
= 254 233
imp 11832 89
all 11833
imp 11834 89
= 231 544
imp 11836 89
all 11837
imp 11838 89
+ 621 112
= 11840 464
+ 8380 127
= 11842 464
imp 11843 204
imp 11841 11844
imp 11839 11845
= 1607 1414
imp 11847 89
all 11848
imp 11849 89
+ 3853 127
= 11851 549
* 544 1
+ 11853 232
= 11854 549
imp 11855 204
imp 11852 11856
imp 11850 11857
all 11858
= 4050 1440
imp 11860 89
all 11861
imp 11862 89
+ 4051 232
= 11864 601
* 1414 1
+ 11866 17
= 11867 601
imp 11868 204
imp 11865 11869
imp 11863 11870
all 11871
all 11872
= 231 2552
imp 11874 89
all 11875
imp 11876 89
+ 10538 112
= 11878 1023
* 1440 1
+ 11880 17
= 11881 1023
imp 11882 204
imp 11879 11883
imp 11877 11884
all 11885
all 11886
all 11887
= 239 2031
= 242 2031
imp 11890 204
imp 11889 11891
imp 237 11892
all 11893
all 11894
all 11895
all 11896
spec 251 232 1351
spec 11897 127 11898
spec 11888 17 11899
spec 11873 112 11900
spec 11859 1 11901
spec 11846 5 11902
mp 11835 11903 1351
mp 243 11904 1351
mp 240 11905 1351
mp 108 11831 11906
= 1607 544
imp 11908 89
all 11909
imp 11910 89
= 11822 464
= 11825 464
imp 11913 727
imp 11912 11914
imp 11911 11915
= 4050 1414
imp 11917 89
all 11918
imp 11919 89
+ 3853 232
= 11921 549
+ 11853 127
= 11923 549
imp 11924 204
imp 11922 11925
imp 11920 11926
all 11927
= 1415 1440
imp 11929 89
all 11930
imp 11931 89
+ 4051 464
= 11933 601
imp 11934 11869
imp 11932 11935
all 11936
all 11937
spec 11888 112 11899
spec 11938 17 11939
spec 11928 5 11940
spec 11916 1 11941
mp 237 11942 1351
mp 240 11943 1351
mp 243 11944 1351
mp 204 11907 11945
subst 3149 5 1 11946 3151
subst 1217 1 5 11947 2118
refl 11444
law 11949
subst 11827 5 1 11948 11950
= 1 11840
refl 242
law 11953
subst 11952 242 232 1351 11954
subst 11824 242 11444 11951 11955
subst 11823 232 11444 11956 1351
mp 11813 11821 11957
mp 1919 1351 11958
intro 11959
gen 11960
mp 11812 1351 11961
intro 11962
dne 11963
mp 37 1351 11964
intro 11965
gen 11966
mp 357 1351 11967
intro 11968
dne 11969
intro 11970
mp 370 1351 1351
intro 11972
intro 11973
mp 372 1351 11974
intro 11975
dne 11976
mp 370 11971 11977
intro 11978
mp 372 1351 11521
intro 11980
dne 11981
mp 365 11979 11982
intro 11983
mp 373 11984 1351
intro 11985
mp 358 1351 1351
intro 11987
intro 11988
mp 360 1351 11989
intro 11990
dne 11991
mp 358 11986 11992
intro 11993
mp 352 1351 1351
intro 11995
intro 11996
mp 360 1351 11997
intro 11998
dne 11999
mp 352 11994 12000
intro 12001
mp 361 12002 1351
intro 12003
intro 12004
gen 12005
gen 12006
gen 12007
gen 12008
mp 379 11810 12009
intro 12010
imp 1245 292
+ 259 1
= 12013 232
imp 12014 89
imp 268 12015
imp 12016 89
imp 12017 89
all 12018
imp 12019 89
imp 765 12020
imp 12021 89
imp 12012 12022
imp 12023 89
imp 1245 7433
+ 6116 5
= 12026 232
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 298 12031
imp 12032 89
imp 765 12033
imp 12034 89
imp 12025 12035
imp 12036 89
imp 12037 304
imp 12024 12038
imp 765 12039
imp 1260 293
= 10042 464
imp 12042 89
imp 1939 12043
imp 12044 89
imp 12045 89
all 12046
imp 12047 89
imp 4355 12048
imp 12049 89
imp 12041 12050
imp 12051 89
imp 1260 1222
+ 5768 5
= 12054 464
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 268 12059
imp 12060 89
imp 4355 12061
imp 12062 89
imp 12053 12063
imp 12064 89
imp 12065 274
imp 12052 12066
imp 4355 12067
all 12068
= 300 549
imp 12070 89
imp 298 12071
imp 12072 89
imp 12073 89
all 12074
imp 12075 89
imp 291 12076
imp 12077 89
imp 294 12078
imp 12079 89
imp 292 1275
= 319 549
imp 12082 89
all 12083
imp 12084 89
imp 12085 89
imp 317 12086
imp 12087 89
imp 291 12088
imp 12089 89
imp 12081 12090
imp 12091 89
= 331 464
imp 12093 89
imp 317 12094
imp 12095 89
imp 12092 12096
imp 12080 12097
imp 291 12098
all 12099
all 12100
spec 341 112 1351
spec 12101 17 12102
spec 12069 5 12103
spec 12040 1 12104
mp 291 12105 1886
mp 311 12106 1351
mp 330 12107 1351
mp 332 1351 1351
intro 12109
intro 12110
mp 334 12108 12111
intro 12112
dne 12113
mp 332 1351 12114
intro 12115
= 840 1
mp 313 1351 1351
intro 12118
intro 12119
mp 329 1351 12120
intro 12121
dne 12122
mp 292 12123 1351
spec 3 1 1351
= 840 13
= 299 1
* 0 5
spec 49 5 1351
= 299 7596
refl 69
law 12131
subst 12130 17 0 1351 12132
subst 12127 12128 0 12129 12133
refl 331
law 12135
subst 12126 69 0 12134 12136
subst 12117 2 1 12125 12137
subst 12117 1 112 12124 12138
mp 332 1351 12139
intro 12140
mp 1863 12116 12141
intro 12142
dne 12143
intro 12144
intro 12145
gen 12146
gen 12147
gen 12148
gen 12149
mp 348 12011 12150
intro 12151
mp 291 1869 1351
= 840 127
imp 12154 89
imp 4235 12155
imp 12156 89
+ 6116 17
= 12158 232
imp 12159 89
all 12160
imp 12161 89
imp 12162 89
imp 4235 12163
imp 12164 89
imp 258 12160
imp 12166 89
+ 1930 1
= 12168 464
imp 12169 89
imp 1939 12170
imp 12171 89
= 5 17
imp 12173 89
imp 1972 12174
+ 6118 1
= 12176 464
imp 12177 89
imp 1939 12178
imp 12179 89
= 127 5
imp 12181 277
imp 12182 89
imp 12180 12183
imp 1935 12184
spec 1978 1 2049
spec 12185 17 12186
mp 1925 12187 1351
mp 12167 12188 1351
mp 12173 1351 1351
intro 12190
intro 12191
mp 12175 12189 12192
intro 12193
dne 12194
subst 12172 5 17 12195 1351
intro 12196
mp 258 1351 1351
mp 12159 12198 1351
intro 12199
mp 12167 12197 12200
mp 264 1351 12201
intro 12202
gen 12203
mp 12161 1351 12204
intro 12205
dne 12206
intro 12207
mp 12162 1351 1351
intro 12209
intro 12210
mp 12164 1351 12211
intro 12212
dne 12213
mp 12162 12208 12214
intro 12215
mp 4235 1351 1351
intro 12217
intro 12218
mp 12164 1351 12219
intro 12220
dne 12221
mp 4235 12216 12222
intro 12223
= 5 127
imp 1245 12225
imp 765 12165
imp 12227 89
imp 12226 12228
mp 12227 1351 1351
intro 12230
intro 12231
mp 12229 1351 12232
intro 12233
dne 12234
mp 765 12235 1351
mp 12165 12224 12236
intro 12237
mp 301 12238 2090
intro 12239
mp 298 12240 2098
intro 12241
mp 304 12242 1351
mp 12157 1351 12243
intro 12244
gen 12245
mp 306 12153 12246
intro 12247
dne 12248
intro 12249
intro 12250
intro 12251
gen 12252
gen 12253
gen 12254
gen 12255
mp 342 12152 12256
intro 12257
= 232 193
imp 12259 89
all 12260
spec 221 127 1351
imp 2390 220
imp 5124 12263
spec 1824 168 1825
spec 12264 127 12265
spec 1828 17 1829
mp 1874 12267 1879
mp 5120 12266 12268
intro 12198
intro 12270
mp 263 1351 12271
intro 12272
dne 12273
mp 258 12269 12274
mp 4355 12262 12275
= 127 17
imp 275 89
imp 12277 12278
imp 12279 89
= 231 6
imp 12281 89
all 12282
imp 12283 89
* 193 127
+ 12285 112
= 12286 464
imp 12287 89
imp 12284 12288
imp 12289 89
* 193 17
+ 12291 5
= 12292 464
imp 12293 89
imp 173 12294
imp 12295 89
imp 3925 1477
imp 3766 12297
spec 214 127 1351
spec 12298 17 12299
+ 7221 17
= 12301 549
+ 58 127
= 12303 549
imp 12304 769
imp 12302 12305
imp 10128 12306
= 231 253
imp 12308 89
all 12309
imp 12310 89
+ 8463 112
= 12312 601
+ 8990 232
= 12314 601
imp 12315 204
imp 12313 12316
imp 12311 12317
all 12318
= 1607 230
imp 12320 89
all 12321
imp 12322 89
+ 8315 127
= 12324 1023
= 354 1023
imp 12326 204
imp 12325 12327
imp 12323 12328
all 12329
all 12330
= 239 2648
= 242 2648
imp 12333 204
imp 12332 12334
imp 237 12335
all 12336
all 12337
all 12338
all 12339
spec 251 464 1351
spec 12340 1 12341
spec 11896 5 12342
spec 12331 112 12343
spec 12319 17 12344
spec 12307 127 12345
mp 173 12346 1351
mp 12293 12347 1351
mp 12287 12348 1351
mp 10040 12300 12349
= 1607 168
imp 12351 89
all 12352
imp 12353 89
+ 4942 127
= 12355 549
+ 58 17
= 12357 549
imp 12358 3925
imp 12356 12359
imp 12354 12360
= 4050 253
imp 12362 89
all 12363
imp 12364 89
+ 8463 232
= 12366 601
+ 8990 112
= 12368 601
imp 12369 204
imp 12367 12370
imp 12365 12371
all 12372
= 1415 230
imp 12374 89
all 12375
imp 12376 89
+ 8315 464
= 12378 1023
imp 12379 12327
imp 12377 12380
all 12381
all 12382
spec 11896 112 12342
spec 12383 5 12384
spec 12373 127 12385
spec 12361 17 12386
mp 12284 12387 1351
mp 12287 12388 1351
mp 12293 12389 1351
mp 5057 12350 12390
mp 12277 1351 12391
+ 12285 5
= 12286 12393
= 5555 42
imp 12395 12277
spec 11818 5 11819
spec 12396 12285 12397
= 12355 1
= 12301 12357
subst 1222 127 17 12391 4921
refl 12292
law 12402
subst 12400 17 127 12401 12403
= 1 12301
subst 12405 12292 464 1351 12403
subst 3223 12292 12393 12404 12406
subst 12399 464 12393 12407 1351
mp 12394 12398 12408
mp 275 12392 12409
intro 12410
intro 12411
mp 12293 1351 1351
intro 12413
intro 12414
mp 12295 1351 12415
intro 12416
dne 12417
mp 12293 12412 12418
intro 12419
mp 173 1351 1351
intro 12421
intro 12422
mp 12295 1351 12423
intro 12424
dne 12425
mp 173 12420 12426
intro 12427
+ 648 17
= 12429 549
imp 12430 89
imp 2380 12431
imp 12432 89
subst 12433 232 193 1351 1351
mp 12296 12428 12434
intro 12435
mp 12287 1351 1351
intro 12437
intro 12438
mp 12289 1351 12439
intro 12440
dne 12441
mp 12287 12436 12442
intro 12443
mp 12284 1351 1351
intro 12445
intro 12446
mp 12289 1351 12447
intro 12448
dne 12449
mp 12284 12444 12450
intro 12451
= 1607 5
imp 12453 89
all 12454
imp 12455 89
+ 5434 127
= 12457 549
imp 12458 89
imp 12456 12459
imp 12460 89
subst 12461 232 193 1351 1351
mp 12290 12452 12462
mp 12280 1351 12463
intro 12464
gen 12465
mp 12261 12276 12466
intro 12467
dne 12468
intro 12469
intro 12470
gen 12471
gen 12472
gen 12473
gen 12474
gen 12475
gen 12476
mp 287 12258 12477
intro 12478
s 11822
+ 12480 1
= 12481 11822
imp 12482 89
all 12483
imp 12484 89
spec 181 239 1351
+ 11840 1
= 12487 11822
imp 12488 89
all 12489
imp 12490 89
= 12481 11840
imp 12492 89
all 12493
imp 12494 89
+ 11115 232
s 12496
+ 12497 1
* 544 17
+ 12499 127
= 12498 12500
imp 12501 89
all 12502
imp 12503 89
+ 12500 1
= 12505 5
imp 12506 89
all 12507
imp 12508 89
= 12498 5
imp 12510 89
all 12511
imp 12512 89
imp 12509 12513
imp 12504 12514
* 1414 127
+ 12516 464
s 12517
+ 12518 1
= 12519 17
imp 12520 89
all 12521
imp 12522 89
= 12519 5
imp 12524 89
all 12525
imp 12526 89
imp 108 12527
imp 12523 12528
all 12529
s 239
spec 125 12531 1351
spec 12530 242 12532
spec 12515 239 12533
+ 8858 233
+ 12535 1
= 12536 11840
imp 12537 89
all 12538
imp 12539 89
= 12481 12535
imp 12541 89
all 12542
imp 12543 89
+ 11115 544
= 12498 12545
imp 12546 89
all 12547
imp 12548 89
+ 12545 1
= 12550 5
imp 12551 89
all 12552
imp 12553 89
imp 12554 12513
imp 12549 12555
spec 12530 11480 12532
spec 12556 242 12557
+ 8858 230
+ 12559 1
= 12560 12535
imp 12561 89
all 12562
imp 12563 89
= 12481 12559
imp 12565 89
all 12566
imp 12567 89
+ 11115 233
= 12498 12569
imp 12570 89
all 12571
imp 12572 89
+ 12569 1
= 12574 5
imp 12575 89
all 12576
imp 12577 89
imp 12578 12513
imp 12573 12579
+ 238 253
spec 12530 12581 12532
spec 12580 11480 12582
= 12531 12581
= 12480 1
imp 12585 12513
spec 110 12531 1351
spec 12586 12581 12587
= 1 12559
addS 238 112
law 12590
refl 12581
law 12592
subst 12589 12581 12531 12591 12593
mp 12584 12588 12594
mp 12568 12583 12595
+ 8858 1
= 12597 8858
imp 12598 89
all 12599
imp 12600 89
+ 11115 1
= 12602 11115
imp 12603 89
all 12604
imp 12605 89
+ 11115 5
= 12574 12607
imp 12608 89
all 12609
imp 12610 89
imp 12456 12611
imp 12606 12612
+ 12516 1
= 12614 12516
imp 12615 89
all 12616
imp 12617 89
+ 12516 17
+ 12619 1
+ 12516 5
= 12620 12621
imp 12622 89
all 12623
imp 12624 89
imp 108 12625
imp 12618 12626
all 12627
+ 3296 1
= 12629 112
imp 12630 89
all 12631
imp 12632 89
+ 3296 17
+ 12634 1
= 12635 135
imp 12636 89
all 12637
imp 12638 89
imp 108 12639
imp 12633 12640
all 12641
all 12642
spec 144 238 1351
spec 12643 238 12644
spec 12628 253 12645
spec 12613 230 12646
spec 92 238 1351
mp 12601 12647 12648
mp 237 12649 1351
mp 12564 12596 12650
mp 12544 12558 12651
+ 621 1
= 12653 11840
imp 12654 89
all 12655
imp 12656 89
= 12536 621
imp 12658 89
all 12659
imp 12660 89
= 12550 12499
imp 12662 89
all 12663
imp 12664 89
+ 12499 1
= 12666 5
imp 12667 89
all 12668
imp 12669 89
imp 12670 12554
imp 12665 12671
+ 12516 1414
+ 12673 1
= 12674 17
imp 12675 89
all 12676
imp 12677 89
= 12674 5
imp 12679 89
all 12680
imp 12681 89
imp 108 12682
imp 12678 12683
all 12684
spec 125 11480 1351
spec 12685 241 12686
spec 12672 242 12687
* 233 168
+ 12689 1
= 12690 621
imp 12691 89
all 12692
imp 12693 89
= 12536 12689
imp 12695 89
all 12696
imp 12697 89
* 544 253
= 12550 12699
imp 12700 89
all 12701
imp 12702 89
+ 12699 1
= 12704 5
imp 12705 89
all 12706
imp 12707 89
imp 12708 12554
imp 12703 12709
spec 12685 11476 12686
spec 12710 241 12711
= 11480 11476
= 12535 1
imp 12714 12554
spec 110 11480 1351
spec 12715 11476 12716
= 1 12689
mulS 230 5
law 12719
refl 11476
law 12721
subst 12718 11476 11480 12720 12722
mp 12713 12717 12723
mp 12698 12712 12724
= 12704 3853
imp 12726 89
all 12727
imp 12728 89
imp 2380 12729
imp 11114 12730
= 1415 1414
imp 12732 89
all 12733
imp 12734 89
* 1414 17
+ 12736 1
= 12737 4051
imp 12738 89
all 12739
imp 12740 89
imp 108 12741
imp 12735 12742
all 12743
= 1441 112
imp 12745 89
all 12746
imp 12747 89
* 1440 17
+ 12749 1
= 12750 148
imp 12751 89
all 12752
imp 12753 89
imp 108 12754
imp 12748 12755
all 12756
all 12757
spec 157 230 1351
spec 12758 230 12759
spec 12744 6 12760
spec 12731 1 12761
mp 11110 12762 11148
mp 186 12763 1351
mp 12694 12725 12764
mp 12661 12688 12765
= 242 242
spec 12655 17 1351
mp 12767 12768 11954
intro 12769
mp 12657 12766 12770
mp 12540 12652 12771
mp 12495 12534 12772
= 242 239
= 11840 1
imp 12775 12509
spec 110 242 1351
spec 12776 239 12777
= 1 11822
refl 239
law 12780
subst 12779 239 232 1351 12781
subst 12775 232 239 12782 1351
mp 12774 12778 12783
mp 12491 12773 12784
mp 12485 12486 12785
intro 12786
imp 204 89
spec 228 1 1351
spec 227 5 12789
mp 12788 12790 1351
mp 186 12787 12791
intro 12792
dne 12793
intro 12794
intro 12795
intro 12796
gen 12797
gen 12798
gen 12799
gen 12800
gen 12801
gen 12802
mp 252 12479 12803
intro 12804
imp 1217 89
spec 209 5 7473
imp 735 727
spec 206 5 1351
spec 12808 1 12809
mp 200 12810 1351
mp 204 12807 12811
spec 10015 1 10016
subst 1217 1 5 1351 2118
mp 104 12813 12814
mp 108 1351 12815
intro 12816
mp 12806 12812 12817
intro 12818
gen 12819
gen 12820
mp 229 12805 12821
intro 12822
spec 198 1 1351
spec 1813 1 1814
mp 220 12825 1351
subst 1217 1 0 1351 2118
mp 1811 12826 12827
intro 12828
mp 192 12824 12829
intro 12830
gen 12831
mp 222 12823 12832
intro 12833
spec 2393 1 2394
spec 7241 5 12835
spec 3114 1 3115
mp 108 12837 1351
mp 187 12838 1351
mp 186 12836 12839
mp 204 12840 1351
mp 2367 2368 12841
intro 12842
dne 12843
intro 12844
intro 12845
gen 12846
gen 12847
mp 215 12834 12848
intro 12849
mp 192 12824 1351
= 231 112
imp 12852 89
all 12853
imp 12854 89
spec 12853 1 1351
+ 230 5
= 12857 1
= 1 133
refl 135
law 12860
subst 12859 135 17 1351 12861
subst 312 17 135 12862 1843
= 12857 128
+ 51 4041
+ 112 193
+ 127 6
= 1 12867
= 12867 1
+ 112 216
+ 127 5771
= 12871 1
+ 51 113
+ 51 3840
= 12874 216
spec 6010 1 6011
refl 12873
law 12877
subst 12875 113 4041 12876 12878
+ 127 216
+ 51 128
= 12880 12881
spec 6022 51 6023
spec 12882 1 12883
subst 12872 12873 12865 12879 12884
= 12867 128
refl 12866
law 12887
subst 12886 193 216 8251 12888
subst 12869 12870 12865 12885 12889
subst 12868 12866 12865 12890 12888
+ 6407 1
+ 5752 5
= 12893 1
+ 5752 1
= 12895 12881
spec 7642 112 7643
spec 12896 1 12897
subst 12894 12873 12865 12879 12898
= 12857 13
refl 254
law 12901
subst 12900 253 6407 6632 12902
subst 12858 12892 12865 12899 12903
subst 12858 12865 12866 12891 12904
subst 12864 193 5 9007 12905
subst 12858 135 17 12863 12906
mp 7236 12856 12907
intro 12908
mp 12855 1351 12909
intro 12910
gen 12911
mp 196 12851 12912
intro 12913
dne 12914
mp 7239 1351 12915
intro 12916
= 112 113
= 1 6618
refl 8211
law 12920
subst 12919 8211 17 8624 12921
subst 12918 0 1 12827 12922
subst 1972 25 5 1351 12923
mp 37 1351 12924
intro 12925
dne 12926
mp 7239 1351 12927
intro 12928
mp 192 12917 12929
intro 12930
dne 12931
mp 7239 1351 12932
intro 12933
gen 12934
mp 107 1351 12935
intro 12936
dne 12937
intro 12938
intro 12939
gen 12940
gen 12941
mp 211 12850 12942
intro 12943
imp 186 89
= 8 168
imp 12946 89
all 12947
imp 12948 89
imp 12945 12949
all 12950
imp 206 12951
all 12952
imp 97 89
imp 12954 9788
all 12955
ind 206
mp 97 1351 1831
intro 12958
dne 12959
intro 12960
gen 12961
mp 12956 12957 12962
= 25 253
imp 12964 89
all 12965
imp 12966 89
spec 175 1 1351
spec 174 17 12968
imp 9846 769
spec 12970 1 1351
imp 937 12284
spec 175 17 1351
spec 12972 1 12973
mp 121 12974 1351
subst 2390 193 5 9007 12975
mp 7239 1351 12976
intro 12977
mp 735 12971 12978
mp 727 12969 12979
subst 9842 193 5 9007 12980
mp 12967 1351 12981
intro 12982
gen 12983
mp 196 12851 12984
intro 12985
dne 12986
mp 12949 1351 12987
intro 12988
spec 97 6 1351
subst 9771 0 1 12827 12990
mp 12949 1351 12991
intro 12992
mp 192 12989 12993
intro 12994
dne 12995
intro 12996
gen 12997
intro 12998
gen 12999
mp 12953 12963 13000
mp 207 12944 13001
intro 13002
= 193 0
imp 13004 89
= 6 193
imp 13006 89
all 13007
imp 13008 89
imp 13005 13009
imp 198 13010
all 13011
= 0 0
imp 13013 89
= 0 193
imp 13015 89
all 13016
imp 13017 89
imp 13014 13018
ind 198
mp 13013 1351 1882
intro 13021
dne 13022
intro 13023
mp 13019 13020 13024
= 193 193
spec 13007 1 1351
refl 193
law 13028
mp 13026 13027 13029
intro 13030
intro 13031
intro 13032
gen 13033
mp 13012 13025 13034
mp 199 13003 13035
intro 13036
mp 186 12836 1351
spec 110 1 1351
spec 109 5 13039
subst 3149 5 1 1351 3151
mp 1217 13040 13041
mp 204 13038 13042
mp 2367 2368 13043
intro 13044
intro 13045
gen 13046
gen 13047
mp 190 13037 13048
intro 13049
nz 1
law 13051
+ 5 193
= 13053 1791
+ 1 6
= 13055 1794
= 6 0
imp 13056 13057
+ 1 168
= 13059 13
= 168 5
imp 13060 13061
all 13062
spec 46 193 1351
spec 13063 0 13064
spec 13058 5 13065
+ 17 6
= 13067 1
= 1 8211
refl 1791
law 13070
subst 13069 1791 5 1793 13071
subst 8188 5 1791 13072 1351
+ 17 5771
= 13074 1
+ 17 216
= 13076 8198
spec 5863 51 5864
spec 13077 1 13078
subst 13075 7095 8185 8196 13079
= 13067 25
refl 13053
law 13082
subst 13081 193 216 8251 13083
subst 13068 7094 8185 13080 13084
subst 13068 8185 7 8228 13085
subst 13068 7 1791 13073 13086
mp 13054 13066 13087
mp 13004 13052 13088
mp 89 1351 13089
intro 13090
gen 13091
mp 179 1351 13092
intro 13093
dne 13094
intro 13095
gen 13096
mp 182 13050 13097
intro 13098
spec 10126 1 1351
+ 253 5
= 13101 193
= 1 135
refl 25
law 13104
subst 13103 25 5 1351 13105
subst 3149 5 25 13106 3151
= 13101 1
+ 51 42
s 25
s 135
= 1 13111
= 13111 1
+ 42 51
+ 5 112
+ 13115 51
= 13116 1
+ 1 8189
spec 7096 17 7098
+ 1 8207
+ 5 6614
= 13121 8
refl 13120
law 13123
subst 13122 8207 8189 8619 13124
+ 13115 1
= 13126 5861
spec 22 17 5551
spec 13127 51 13128
subst 13117 13120 13118 13125 13129
subst 13117 13118 13109 13119 13130
s 42
= 1 13116
+ 42 0
s 13134
+ 13115 0
s 13136
= 13137 193
add0 42
law 13139
refl 13135
law 13141
subst 13138 13134 42 13140 13142
addS 42 0
law 13144
subst 13117 13135 13132 13143 13145
refl 13114
law 13147
subst 13133 13114 13132 13146 13148
= 13111 193
spec 4042 1 4043
refl 13110
law 13152
subst 13150 25 42 13151 13153
subst 13113 13132 13114 13149 13154
subst 13113 13114 13109 13131 13155
subst 13112 13110 13109 13156 13153
+ 6407 5
= 13158 1
+ 51 135
= 13160 216
refl 8198
law 13162
subst 13161 25 42 13151 13163
= 12892 12873
spec 7642 17 7643
spec 13165 1 13166
subst 13159 8198 13109 13164 13167
= 13101 13
refl 169
law 13170
subst 13169 168 8189 8634 13171
subst 13108 8197 13109 13168 13172
subst 13108 13109 13110 13157 13173
subst 13102 25 5 13107 13174
mp 170 13100 13175
intro 13176
mp 10128 1351 13177
intro 13178
gen 13179
mp 107 1351 13180
intro 13181
dne 13182
intro 13183
gen 13184
gen 13185
mp 176 13099 13186
intro 13187
spec 130 1 1351
+ 113 5
= 13190 18
= 6331 113
= 3840 112
imp 13192 13193
= 3701 8
= 3700 5
imp 13195 13196
all 13197
spec 40 113 1351
spec 13198 17 13199
spec 13194 5 13200
+ 3840 17
= 13202 1
+ 1 13115
+ 133 5
= 1 13205
= 13205 1
+ 17 127
+ 13208 5
= 13209 1
+ 5 4041
spec 32 112 5879
+ 17 3840
= 13213 25
refl 5861
law 13215
subst 13214 113 4041 12876 13216
+ 13208 1
+ 17 128
= 13218 13219
spec 5508 112 5509
spec 13220 1 13221
subst 13210 5861 13211 13217 13222
subst 13210 13211 13204 13212 13223
= 13205 13
spec 6010 5 6011
refl 159
law 13227
subst 13225 135 13115 13226 13228
subst 13207 13126 13204 13224 13229
subst 13206 159 13204 13230 13228
+ 4041 5
+ 5 127
+ 13233 17
= 13234 1
+ 1 135
+ 5 133
= 13237 8
refl 13236
law 13239
subst 13238 135 13115 13226 13240
+ 13233 1
= 13242 6031
spec 22 112 5551
spec 13243 5 13244
subst 13235 13236 13204 13241 13245
= 13202 42
refl 13190
law 13248
subst 13247 113 4041 12876 13249
subst 13203 13232 13204 13246 13250
subst 13203 13204 159 13231 13251
subst 13203 159 18 1351 13252
mp 13191 13201 13253
mp 114 13189 13254
intro 13255
mp 132 1351 13256
intro 13257
gen 13258
mp 162 1351 13259
intro 13260
dne 13261
intro 13262
gen 13263
gen 13264
gen 13265
mp 167 13188 13266
intro 13267
= 1941 146
imp 13269 89
all 13270
imp 13271 89
* 464 127
+ 13273 1
= 13274 1940
imp 13275 89
all 13276
imp 13277 89
+ 1591 6116
+ 1940 13279
= 13280 146
spec 13276 13279 1351
+ 2570 64
+ 13273 13283
= 13284 648
= 1 5394
refl 857
law 13287
subst 13286 857 127 1351 13288
subst 1222 127 857 13289 4921
* 5394 5
+ 2570 13291
+ 13273 13292
* 5394 1
= 13293 13294
= 1 3840
refl 113
law 13297
subst 13296 113 17 1351 13298
subst 312 17 113 13299 1843
= 13293 1
+ 1591 1073
+ 5434 13302
+ 64 13303
* 857 113
* 5394 3840
= 1 13306
= 13306 1
+ 5 232
* 13309 4041
+ 17 464
* 13311 13233
= 13312 1
+ 64 1591
+ 5434 1073
+ 13314 13315
+ 6265 2570
+ 465 2426
+ 13317 13318
= 13319 1
+ 1591 13315
+ 64 13321
+ 2570 13318
+ 6265 13323
= 13324 6282
+ 2570 5478
+ 465 7627
= 13326 13327
spec 8678 5434 8679
spec 13328 1073 13329
refl 13322
law 13331
subst 13325 13321 13303 13330 13332
+ 13317 1
+ 6265 7627
= 13334 13335
spec 6398 1591 6399
spec 13336 13315 13337
subst 13320 13322 13304 13333 13338
* 5 4041
* 232 4041
+ 13340 13341
* 17 13233
* 464 13233
+ 13343 13344
= 13345 1
+ 13314 13341
+ 13317 13344
= 13348 13334
= 13344 1
+ 5768 1940
+ 1965 13273
= 13352 1
+ 5434 1940
+ 465 13273
= 13355 5478
spec 6096 112 6097
refl 13354
law 13358
subst 13356 1940 1073 13357 13359
+ 1 13273
= 13352 13361
refl 13351
law 13363
subst 13362 5768 5434 6098 13364
subst 13353 13354 13315 13360 13365
* 464 8
+ 1965 6095
= 13367 13368
* 549 8
+ 1993 8822
= 13370 13371
all 13372
spec 74 232 1351
spec 13373 1 13374
spec 13369 112 13375
subst 13350 13351 13315 13366 13376
refl 13347
law 13378
subst 13349 13341 13315 13377 13379
+ 1 13344
= 13345 13381
= 13343 1
+ 59 1591
+ 69 2570
= 13385 8498
refl 13384
law 13387
subst 13386 59 64 7687 13388
spec 5620 1 5621
spec 72 112 13390
subst 13383 13384 13314 13389 13391
refl 13342
law 13393
subst 13382 13340 13314 13392 13394
subst 13346 13347 13316 13380 13395
* 13311 1
+ 70 6095
= 13397 13398
* 135 1
+ 318 59
= 13400 13401
all 13402
spec 80 5 1351
spec 13403 232 13404
spec 13399 4041 13405
subst 13313 13342 13316 13396 13406
subst 13313 13316 13304 13339 13407
* 13309 113
* 13311 3840
= 13410 13397
refl 13409
law 13412
subst 13411 113 4041 12876 13413
* 1 3840
= 13306 13415
spec 5714 5 5715
refl 13305
law 13418
subst 13416 857 13309 13417 13419
subst 13308 13409 13310 13414 13420
subst 13308 13310 13304 13408 13421
subst 13307 13305 13304 13422 13419
+ 5434 1591
+ 64 13424
+ 1073 13425
+ 465 2570
+ 6265 13427
+ 2426 13428
= 13429 1
+ 1073 13424
+ 64 13431
+ 2426 13427
+ 6265 13433
= 13434 6282
= 13433 1
+ 1073 1591
+ 5434 13437
+ 2426 2570
+ 465 13439
= 13440 5478
+ 2426 1
+ 1 2426
= 13442 13443
spec 15 1073 1351
spec 13444 1591 13445
refl 13438
law 13447
subst 13441 13437 13302 13446 13448
+ 2426 5478
+ 465 13442
= 13450 13451
+ 2480 8
+ 2480 1
+ 5 13454
= 13453 13455
all 13456
spec 34 1073 1351
spec 13457 5434 13458
spec 13452 1591 13459
subst 13436 13438 13303 13449 13460
refl 13432
law 13462
subst 13435 13431 13303 13461 13463
+ 2426 6282
+ 6265 13442
= 13465 13466
spec 13457 64 13458
spec 13467 13424 13468
subst 13430 13432 13304 13464 13469
* 857 1
+ 1591 13471
+ 1073 13472
+ 2426 13292
= 13474 13442
= 13292 1
+ 64 5434
+ 1591 13477
+ 6265 465
+ 2570 13479
= 13480 1
+ 1591 5434
+ 64 13482
+ 2570 465
+ 6265 13484
= 13485 6282
spec 8499 5434 8500
refl 13483
law 13488
subst 13486 13482 13424 13487 13489
+ 2570 6282
= 13491 13335
spec 8678 64 8679
spec 13492 5434 13493
subst 13481 13483 13425 13490 13494
= 13292 7627
= 13291 1
* 13309 1
* 13311 5
= 13499 1
+ 59 5768
+ 69 1965
= 13502 1
+ 64 5768
+ 6265 1965
= 13505 6282
refl 13504
law 13507
subst 13506 5768 5434 6098 13508
= 13502 6102
refl 13501
law 13511
subst 13510 59 64 7687 13512
subst 13503 13504 13477 13509 13513
spec 13399 1 13405
subst 13500 13501 13477 13514 13515
= 13291 64
refl 13471
law 13518
subst 13517 857 13309 13417 13519
subst 13497 13498 13477 13516 13520
refl 13472
law 13522
subst 13496 13471 13477 13521 13523
subst 13476 13478 13425 13495 13524
refl 13473
law 13526
subst 13475 13472 13425 13525 13527
+ 1 13292
= 13293 13529
+ 1940 13472
refl 13531
law 13532
subst 13530 1940 1073 13357 13533
subst 13301 13473 13426 13528 13534
subst 13301 13426 13304 13470 13535
subst 13301 13304 13305 13423 13536
subst 13295 113 17 13300 13537
subst 13285 857 127 13290 13538
mp 13281 13282 13539
intro 13540
mp 13278 1351 13541
intro 13542
gen 13543
mp 116 1351 13544
intro 13545
dne 13546
mp 13272 1351 13547
intro 13548
gen 13549
mp 131 1351 13550
intro 13551
dne 13552
intro 13553
intro 13554
gen 13555
gen 13556
gen 13557
gen 13558
mp 158 13268 13559
intro 13560
+ 232 112
+ 13562 1
= 13563 133
imp 13564 89
all 13565
imp 13566 89
+ 464 127
+ 13568 1
= 13569 13562
imp 13570 89
all 13571
imp 13572 89
+ 13562 8
= 13574 133
spec 13571 8 1351
+ 13568 18
= 13577 4041
+ 5394 1
= 13577 13579
= 13577 1
+ 112 232
+ 5 13582
+ 1 13583
+ 857 113
+ 5394 3840
= 1 13586
= 13586 1
+ 13309 4041
+ 13311 13233
= 13590 1
+ 1 13582
+ 5 13592
spec 32 13582 5879
+ 232 4041
+ 5 13595
+ 464 13233
+ 17 13597
= 13598 25
= 13597 1
+ 1 13562
+ 5 13568
= 13602 8
spec 5714 112 5715
refl 13601
law 13605
subst 13603 13562 13582 13604 13606
+ 464 8
+ 5 3762
= 13608 13609
+ 549 8
+ 5 3777
= 13611 13612
all 13613
spec 34 232 1351
spec 13614 1 13615
spec 13610 112 13616
subst 13600 13601 13592 13607 13617
refl 13596
law 13619
subst 13599 13595 13592 13618 13620
+ 13311 1
+ 17 3762
= 13622 13623
spec 5508 232 5509
spec 13624 4041 13625
subst 13591 13596 13593 13621 13626
subst 13591 13593 13584 13594 13627
+ 13309 113
+ 13311 3840
= 13630 13622
refl 13629
law 13632
subst 13631 113 4041 12876 13633
+ 1 3840
= 13586 13635
refl 13585
law 13637
subst 13636 857 13309 13417 13638
subst 13588 13629 13589 13634 13639
subst 13588 13589 13584 13628 13640
subst 13587 13585 13584 13641 13638
+ 13582 13
+ 127 464
+ 13644 5561
= 13645 1
+ 1 13309
+ 112 13647
+ 5 13311
+ 127 13649
= 13650 1
+ 112 13309
+ 1 13652
+ 127 13311
+ 5 13654
= 13655 8
+ 127 25
= 13657 13219
spec 6022 5 6023
spec 13658 232 13659
refl 13653
law 13661
subst 13656 13652 13583 13660 13662
spec 6032 13309 6033
subst 13651 13653 13584 13663 13664
+ 232 13
+ 112 13666
+ 464 5561
+ 127 13668
= 13669 128
= 13668 1
+ 1 857
+ 5 5394
= 13673 8
refl 13672
law 13675
subst 13674 857 13309 13417 13676
spec 13610 5 13616
subst 13671 13672 13647 13677 13678
refl 13667
law 13680
subst 13670 13666 13647 13679 13681
+ 13644 1
+ 127 3762
= 13683 13684
+ 857 1
= 13686 6019
all 13687
spec 23 112 1351
spec 13688 232 13689
spec 13685 13 13690
subst 13646 13667 13648 13682 13691
subst 13646 13648 13584 13665 13692
+ 13582 8
+ 13644 18
= 13695 13683
refl 13694
law 13697
subst 13696 8 13 5821 13698
+ 1 18
= 13577 13700
refl 13574
law 13702
subst 13701 13562 13582 13604 13703
subst 13581 13694 13643 13699 13704
subst 13581 13643 13584 13693 13705
subst 13581 13584 13585 13642 13706
subst 13580 113 17 13300 13707
subst 13578 857 127 13290 13708
mp 13575 13576 13709
intro 13710
mp 13573 1351 13711
intro 13712
gen 13713
mp 116 1351 13714
intro 13715
dne 13716
mp 13567 1351 13717
intro 13718
gen 13719
mp 131 1351 13720
intro 13721
dne 13722
intro 13723
intro 13724
gen 13725
gen 13726
gen 13727
gen 13728
mp 145 13561 13729
intro 13730
= 6030 17
spec 10038 8 1351
+ 232 18
= 13734 1
= 13734 13
= 1 3700
subst 13737 3840 112 1351 3847
refl 112
law 13739
subst 7433 112 3840 13738 13740
+ 1 13233
+ 3700 5
= 1 13743
= 13743 1
+ 4038 5
= 13746 1
+ 5 5555
spec 32 127 5879
+ 17 857
= 13750 25
spec 5786 1 5787
refl 6031
law 13753
subst 13751 128 5555 13752 13754
+ 4038 1
+ 17 3750
= 13756 13757
spec 5508 127 5509
spec 13758 1 13759
subst 13747 6031 13748 13755 13760
subst 13747 13748 13742 13749 13761
= 13743 13
spec 5786 5 5787
refl 6331
law 13765
subst 13763 3840 13233 13764 13766
subst 13745 13242 13742 13762 13767
subst 13744 6331 13742 13768 13766
+ 127 13
+ 232 5561
= 13771 1
+ 5 3700
= 13773 8
refl 13635
law 13775
subst 13774 3840 13233 13764 13776
all 13610
spec 34 127 1351
spec 13778 1 13779
spec 6021 5 13780
subst 13772 13635 13742 13777 13781
= 13734 3750
refl 6030
law 13784
subst 13783 8 13 5821 13785
subst 13735 13770 13742 13782 13786
subst 13735 13742 6331 13769 13787
subst 13736 3840 112 13741 13788
subst 13735 113 17 13300 13789
mp 13732 13733 13790
intro 13791
mp 10040 1351 13792
intro 13793
gen 13794
mp 116 1351 13795
intro 13796
dne 13797
mp 5063 1351 13798
intro 13799
gen 13800
mp 116 1351 13801
intro 13802
dne 13803
intro 13804
intro 13805
gen 13806
gen 13807
gen 13808
mp 126 13731 13809
intro 13810
= 1791 1
spec 106 0 1351
= 8211 1
subst 13814 5 1 1351 1793
mp 13812 13813 13815
intro 13816
intro 13817
gen 13818
gen 13819
mp 111 13811 13820
intro 13821
= 2344 193
spec 100 51 1351
= 1 6
subst 13825 193 216 8251 13029
subst 8237 216 193 13826 8235
mp 13823 13824 13827
intro 13828
gen 13829
mp 103 13822 13830
intro 13831
spec 95 1 1351
mp 3 13833 12125
intro 13834
gen 13835
mp 98 13832 13836
intro 13837
= 1794 1
spec 90 0 1351
mp 13839 13840 8241
intro 13841
gen 13842
mp 93 13838 13843
intro 13844
* 69 193
* 5 193
* 17 13847
= 13846 13848
imp 84 13849
all 13850
* 59 0
* 1 0
* 5 13853
= 13852 13854
ind 84
* 69 0
= 13857 1
* 5 0
* 17 0
= 13860 70
= 1 13859
mul0 1
law 13863
refl 13853
law 13865
subst 13862 13853 0 13864 13866
refl 13859
law 13868
subst 13861 0 13853 13867 13869
= 1 13860
mul0 5
law 13872
subst 13871 13859 0 13873 13869
subst 1811 13859 13854 13870 13874
mul0 59
law 13876
subst 13858 0 13854 13875 13877
mp 13855 13856 13878
* 299 6
= 13880 1
+ 82 69
* 299 5
+ 13883 299
= 13884 1
+ 83 69
+ 8929 299
= 13887 1
+ 59 5
* 17 13889
+ 69 17
* 112 13891
= 13892 318
* 17 6
= 1 13894
mulS 5 1
law 13896
refl 13847
law 13898
subst 13895 13847 13889 13897 13899
refl 13890
law 13901
subst 13893 13889 13847 13900 13902
= 1 13892
* 112 331
+ 8929 318
= 13905 13906
spec 6465 59 6466
spec 13907 5 13908
subst 13904 13890 13886 13909 13902
subst 13888 13890 13848 13903 13910
= 13884 7990
refl 13882
law 13913
subst 13912 82 83 1351 13914
subst 13885 13886 13848 13911 13915
mulS 69 1
law 13917
subst 13881 13882 13848 13916 13918
intro 13919
gen 13920
mp 13851 13879 13921
gen 13922
gen 13923
mp 87 13845 13924
intro 13925
+ 112 17
* 13927 5
= 13928 1
* 1 18
* 5 13927
= 13931 1
+ 7596 64
+ 1591 6265
= 13934 1
+ 70 64
+ 148 6265
= 13937 1172
spec 66 1 1351
spec 65 5 13939
refl 13936
law 13941
subst 13938 64 59 13940 13942
+ 1 6265
= 13934 13944
spec 65 17 13939
refl 13933
law 13947
subst 13945 7596 70 13946 13948
subst 13935 13936 77 13943 13949
* 5 113
+ 1591 59
= 13951 13952
spec 73 17 5657
spec 13953 5 13954
subst 13932 13933 77 13950 13955
* 13927 1
* 1 13927
= 13957 13958
spec 66 18 1351
spec 13959 1 13960
subst 13929 13930 77 13956 13961
gen 13962
gen 13963
gen 13964
mp 81 13926 13965
intro 13966
* 17 13053
* 17 193
+ 69 13969
= 13968 13970
imp 72 13971
all 13972
* 5 1794
+ 59 13859
= 13974 13975
ind 72
* 17 1791
= 13978 1
= 69 1
+ 59 0
+ 69 0
= 13982 331
refl 13981
law 13984
subst 13983 0 13859 13874 13985
= 1 13982
add0 59
law 13988
subst 13987 13981 59 13989 13985
subst 13980 13981 13975 13986 13990
= 13978 70
refl 13974
law 13993
subst 13992 1794 1 8241 13994
subst 13979 59 13975 13991 13995
mp 13976 13977 13996
* 112 13067
= 13998 1
* 17 9
s 18
* 112 14001
= 14002 1
+ 68 17
* 112 18
+ 14005 112
= 14006 1
+ 71 17
+ 299 148
+ 14009 112
= 14010 1
+ 70 17
+ 69 14012
+ 148 112
+ 299 14014
= 14015 300
* 112 6
= 1 14017
mulS 17 1
law 14019
refl 13969
law 14021
subst 14018 13969 14012 14020 14022
refl 14013
law 14024
subst 14016 14012 13969 14023 14025
+ 14009 1
+ 299 1172
= 14027 14028
+ 1921 1
+ 259 8
= 14030 14031
all 14032
spec 23 69 1351
spec 14033 70 14034
spec 14029 17 14035
subst 14011 14013 13970 14026 14036
= 14006 4041
refl 14004
law 14039
subst 14038 68 71 1351 14040
subst 14007 14008 13970 14037 14041
mulS 17 8
law 14043
subst 14003 14004 13970 14042 14044
= 13998 318
addS 5 1
law 14047
refl 13968
law 14049
subst 14046 13053 9 14048 14050
subst 13999 14000 13970 14045 14051
intro 14052
gen 14053
mp 13973 13997 14054
gen 14055
gen 14056
mp 75 13967 14057
intro 14058
= 13847 11224
imp 65 14060
all 14061
= 13853 48
ind 65
= 13859 1
= 1 12128
spec 49 1 1351
refl 48
law 14068
subst 14066 48 0 14067 14069
subst 14065 0 48 14070 13864
mp 14063 14064 14071
= 13894 1
= 13891 1
+ 64 5
* 6 17
= 1 14076
spec 62 1 1351
spec 61 5 14078
refl 11224
law 14080
subst 14077 11224 14075 14079 14081
= 13891 42
refl 13889
law 14084
subst 14083 59 64 1351 14085
subst 14074 14075 11224 14082 14086
subst 14073 13889 11224 14087 13897
intro 14088
gen 14089
mp 14062 14072 14090
gen 14091
mp 67 14059 14092
intro 14093
* 6 193
+ 13847 193
= 14095 14096
imp 61 14097
all 14098
+ 13853 0
= 11364 14100
ind 61
= 11368 1
+ 13859 0
= 1 14104
add0 13853
law 14106
refl 14100
law 14108
subst 14105 14100 13853 14107 14109
subst 1811 13853 14100 14110 13867
subst 14103 0 14100 14111 11372
mp 14101 14102 14112
* 168 6
= 14114 1
+ 8463 168
= 14116 1
+ 60 6
+ 69 5
+ 14119 168
= 14120 1
+ 60 5
s 14122
+ 14119 17
s 14124
= 14125 1
+ 13889 1
s 14127
+ 13891 5
s 14129
= 14130 1
+ 13889 193
+ 13891 6
= 14133 13055
refl 14132
law 14135
subst 14134 13889 13847 13900 14136
= 1 14133
addS 13889 1
law 14139
subst 14138 14132 14128 14140 14136
subst 14131 14132 14096 14137 14141
= 14125 193
+ 14119 1
+ 331 5
= 14144 14145
+ 840 1
+ 300 5
= 14147 14148
all 14149
spec 29 59 1351
spec 14150 1 14151
spec 14146 5 14152
refl 14123
law 14154
subst 14143 14122 14127 14153 14155
subst 14126 14128 14096 14142 14156
addS 60 5
law 14158
subst 14121 14123 14096 14157 14159
= 14116 13059
subst 14161 58 60 1351 11492
subst 14117 14118 14096 14160 14162
mulS 6 1
law 14164
subst 14115 11490 14096 14163 14165
intro 14166
gen 14167
mp 14099 14113 14168
gen 14169
mp 63 14094 14170
intro 14171
* 51 193
= 14173 193
imp 56 14174
all 14175
* 51 0
= 14177 0
ind 56
mul0 51
law 14180
mp 14178 14179 14181
* 51 6
= 14183 1
+ 55 51
+ 445 51
= 14186 1
+ 55 0
s 14188
s 1754
= 14190 1
s 55
= 446 193
refl 14192
law 14194
subst 14193 55 1 1351 14195
= 14190 193
add0 55
law 14198
refl 14189
law 14200
subst 14197 14188 55 14199 14201
subst 14191 14192 193 14196 14202
addS 55 0
law 14204
subst 14187 14189 193 14203 14205
mulS 51 1
law 14207
subst 14184 14185 193 14206 14208
intro 14209
gen 14210
mp 14176 14182 14211
mp 57 14172 14212
intro 14213
= 5603 1
+ 13853 1
+ 13859 5
= 14217 1
= 14217 13
refl 14216
law 14220
subst 14219 13853 0 13864 14221
subst 14218 2 1 12125 14222
mulS 1 0
law 14224
subst 14215 14216 1 14223 14225
gen 14226
mp 54 14214 14227
intro 14228
* 0 193
= 14230 0
imp 49 14231
all 14232
* 0 0
= 14234 0
ind 49
mul0 0
law 14237
mp 14235 14236 14238
* 0 6
= 14240 1
+ 48 0
+ 12128 0
= 14243 1
add0 48
law 14245
subst 14244 48 0 1351 14246
mulS 0 1
law 14248
subst 14241 14242 0 14247 14249
intro 14250
gen 14251
mp 14233 14239 14252
mp 50 14229 14253
intro 14254
= 113 25
imp 14256 1919
= 128 8
imp 14258 12181
all 14259
spec 40 17 1351
spec 14260 5 14261
spec 14257 1 14262
= 135 1
= 13115 1
spec 14 5 8234
subst 14265 13 8 14266 1351
subst 14264 42 8 14267 13151
mp 36 14263 14268
intro 14269
gen 14270
gen 14271
gen 14272
mp 47 14255 14273
intro 14274
+ 17 193
= 14276 13053
imp 14277 37
imp 38 14278
all 14279
= 1791 1794
imp 14281 104
ind 38
subst 13814 1794 1 8241 1351
subst 276 1791 1 14284 13072
intro 14285
mp 14282 14283 14286
= 13110 9
inj 25 8
law 14289
+ 112 6
= 14291 1
subst 14292 13053 9 14048 1351
= 1 14291
addS 17 1
law 14295
refl 14276
law 14297
subst 14294 14276 13110 14296 14298
subst 13113 14276 9 14293 14299
mp 14288 14290 14300
mp 36 1351 14301
intro 14302
intro 14303
gen 14304
mp 14280 14287 14305
gen 14306
gen 14307
mp 41 14275 14308
intro 14309
+ 112 18
= 14311 1
+ 13927 5
= 14313 1
+ 5561 1
+ 17 112
+ 14316 1
= 14317 6309
spec 5508 17 5509
spec 14318 1 14319
= 14313 13
spec 4042 5 4043
refl 19
law 14323
subst 14321 18 5561 14322 14324
subst 14314 14315 31 14320 14325
= 1 14313
+ 13927 1
= 14328 6308
spec 6333 5 6334
spec 14329 1 14330
subst 14327 19 20 14331 14324
subst 14312 19 31 14326 14332
gen 14333
gen 14334
gen 14335
mp 35 14310 14336
intro 14337
+ 17 13
+ 135 17
= 1 14340
spec 6333 1 6334
spec 5507 5 14342
refl 26
law 14344
subst 14341 26 14339 14343 14345
= 14311 113
refl 20
law 14348
subst 14347 8 13 5821 14349
subst 14312 14339 26 14346 14350
subst 14314 20 26 14351 14331
gen 14352
gen 14353
gen 14354
mp 30 14338 14355
intro 14356
+ 18 193
+ 17 13053
= 14358 14359
imp 21 14360
all 14361
+ 8 0
+ 5 1794
= 14363 14364
ind 21
+ 18 0
= 14367 1
= 18 25
= 1 1791
refl 1794
law 14371
subst 14370 1794 1 8241 14372
refl 8
law 14374
subst 14369 1 1794 14373 14375
add0 8
law 14377
subst 14368 8 14364 14376 14378
mp 14365 14366 14379
+ 13927 6
= 14381 1
s 19
s 14313
= 14384 1
s 20
s 14311
= 14387 1
+ 17 9
+ 112 14001
= 14390 113
= 1 13067
subst 14392 13053 9 14048 13083
refl 14389
law 14394
subst 14391 9 13053 14393 14395
= 1 14390
addS 17 8
law 14398
subst 14397 14389 14386 14399 14395
subst 14388 14389 14359 14396 14400
= 14384 193
refl 14383
law 14403
subst 14402 19 20 1351 14404
subst 14385 14386 14359 14401 14405
addS 18 1
law 14407
subst 14382 14383 14359 14406 14408
intro 14409
gen 14410
mp 14362 14380 14411
gen 14412
gen 14413
mp 24 14357 14414
intro 14415
= 13053 8180
imp 14 14417
all 14418
= 1794 2
ind 14
+ 0 5
= 1 14422
refl 2
law 14424
subst 14423 2 1 12125 14425
subst 13812 1 2 14426 8241
mp 14420 14421 14427
= 14001 1
s 13
= 1 8183
spec 11 1 1351
spec 10 5 14432
subst 14431 8180 14430 14433 8253
= 14001 193
refl 9
law 14436
subst 14435 8 13 1351 14437
subst 14429 14430 8180 14434 14438
subst 13068 9 8180 14439 14048
intro 14440
gen 14441
mp 14419 14428 14442
gen 14443
mp 16 14416 14444
intro 14445
+ 6 193
s 13053
= 14447 14448
imp 10 14449
all 14450
+ 193 0
= 14452 8238
ind 10
+ 6 0
= 14455 1
subst 13006 1 1794 14373 13029
add0 193
law 14458
subst 14456 193 8238 14457 14459
mp 14453 14454 14460
+ 168 6
= 14462 1
s 7
s 8186
= 14465 1
s 9
s 14001
= 14468 193
refl 14467
law 14470
subst 14469 9 13053 14393 14471
= 14465 193
refl 14464
law 14474
subst 14473 7 9 1351 14475
subst 14466 14467 14448 14472 14476
addS 6 1
law 14478
subst 14463 14464 14448 14477 14479
intro 14480
gen 14481
mp 14451 14461 14482
gen 14483
mp 12 14446 14484
intro 14485
+ 0 193
= 14487 193
imp 3 14488
all 14489
+ 0 0
= 14491 0
ind 3
add0 0
law 14494
mp 14492 14493 14495
+ 0 6
= 14497 1
s 2
s 14422
= 14500 193
refl 14499
law 14502
subst 14501 2 1 1351 14503
addS 0 1
law 14505
subst 14498 14499 193 14504 14506
intro 14507
gen 14508
mp 14490 14496 14509
mp 4 14486 14510"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ 0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → ((((n1 * n2) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = 0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n3) → False)) → False) → ((((n3 * n4) + n6) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n6) + n5) = n4) → False)) → False) → False)) → False)) → False)) → False) → ((((Nat.succ (Nat.succ 0)) * n2) + n5) = n0)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n1) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (((n1 * n2) + n6) = n0))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = 0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n3)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n3)) ∧ (((n3 * n4) + n6) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n5 = n4)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) + n5) = n4))))) → ((((Nat.succ (Nat.succ 0)) * n2) + n5) = n0)))))))))))) :=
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
