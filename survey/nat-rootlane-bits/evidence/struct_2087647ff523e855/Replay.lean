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
  peanis_table% "v n2
v n0
+ 0 1
z
s 3
= 2 4
bot
imp 5 6
all 7
imp 8 6
v n1
+ 10 1
= 11 4
imp 12 6
all 13
imp 14 6
v n4
s 16
+ 17 1
v n3
= 18 19
imp 20 6
all 21
imp 22 6
s 4
* 24 16
+ 25 0
s 26
+ 27 1
* 24 19
+ 29 10
= 28 30
imp 31 6
all 32
imp 33 6
imp 23 34
imp 15 35
imp 9 36
all 37
all 38
all 39
all 40"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
= 10 20
imp 201 95
all 202
imp 203 95
imp 184 204
all 205
all 206
= 113 8
= 20 0
+ 113 20
= 210 11
imp 209 211
imp 208 212
all 213
all 214
all 215
all 216
+ 57 0
= 177 218
all 219
* 1 20
+ 221 0
= 8 222
imp 105 223
all 224
all 225
all 226
* 113 20
= 228 65
imp 209 229
imp 208 230
all 231
all 232
all 233
all 234
v n5
* 236 128
= 237 20
* 236 113
= 239 8
* 128 0
+ 241 113
* 236 242
+ 76 8
= 243 244
imp 240 245
imp 238 246
all 247
all 248
all 249
all 250
all 251
all 252
v n6
+ 254 236
= 255 20
+ 128 113
= 257 8
* 254 0
+ 259 128
* 236 0
+ 261 113
+ 260 262
= 263 244
imp 258 264
imp 256 265
all 266
all 267
all 268
all 269
all 270
all 271
all 272
s 57
* 274 113
+ 275 8
+ 276 0
* 274 128
+ 278 20
= 277 279
imp 280 95
all 281
imp 282 95
imp 283 95
+ 279 0
= 285 8
imp 286 95
all 287
imp 288 95
imp 289 95
= 10 279
imp 291 95
all 292
imp 293 95
imp 290 294
* 274 20
+ 296 0
hyp
spec 206 297 298
spec 295 276 299
* 113 274
+ 57 301
+ 302 279
s 303
+ 304 0
= 305 303
imp 306 95
all 307
imp 308 95
* 20 274
+ 57 310
+ 311 276
spec 173 312 298
s 128
* 314 274
+ 20 315
+ 316 276
+ 317 0
= 318 303
imp 319 95
all 320
imp 321 95
= 305 317
imp 323 95
all 324
imp 325 95
* 128 274
+ 57 327
* 274 236
+ 329 113
+ 328 330
s 331
+ 332 0
s 236
* 334 274
+ 113 335
+ 336 279
= 333 337
imp 338 95
all 339
imp 340 95
+ 337 0
= 342 8
imp 343 95
all 344
imp 345 95
= 333 8
imp 347 95
all 348
imp 349 95
imp 346 350
imp 341 351
* 236 274
+ 57 353
* 274 254
+ 355 128
+ 354 356
s 357
+ 358 0
= 359 20
imp 360 95
all 361
imp 362 95
= 359 8
imp 364 95
all 365
imp 366 95
imp 109 367
imp 363 368
all 369
s 113
* 371 274
+ 8 372
+ 373 297
s 312
spec 126 375 298
spec 370 374 376
spec 352 312 377
+ 375 0
= 379 374
spec 324 0 298
+ 304 8
= 382 0
* 57 8
+ 275 274
+ 296 385
+ 384 386
+ 61 387
= 0 317
= 317 0
+ 221 385
+ 384 391
+ 54 392
* 1 8
* 1 113
+ 395 1
+ 296 396
+ 394 397
+ 61 398
+ 393 399
+ 392 398
= 401 387
+ 1 57
= 403 57
* 57 20
+ 278 274
+ 395 406
+ 405 407
* 1 128
+ 409 1
+ 275 410
+ 221 411
+ 408 412
+ 275 406
+ 405 414
= 413 415
+ 54 408
+ 61 412
+ 417 418
+ 61 415
= 419 420
imp 416 421
imp 404 422
* 57 113
+ 329 274
+ 409 425
+ 424 426
* 1 236
+ 428 1
+ 278 429
+ 395 430
+ 427 431
= 432 8
+ 54 427
+ 61 431
+ 434 435
+ 61 8
= 436 437
imp 433 438
imp 404 439
all 440
= 403 20
* 57 128
+ 355 274
+ 428 444
+ 443 445
* 1 254
+ 447 1
+ 329 448
+ 409 449
+ 446 450
= 451 8
+ 54 446
+ 61 450
+ 453 454
= 455 244
imp 452 456
imp 442 457
all 458
all 459
* 57 236
v n7
* 274 462
+ 463 274
+ 447 464
+ 461 465
+ 466 113
= 467 8
+ 54 466
+ 61 113
+ 469 470
= 471 244
imp 468 472
imp 442 473
all 474
all 475
all 476
+ 54 128
+ 478 470
= 479 244
imp 258 480
imp 442 481
all 482
all 483
all 484
all 485
+ 1 236
= 487 20
+ 478 262
= 489 244
imp 258 490
imp 488 491
all 492
all 493
all 494
all 495
all 496
spec 272 1 298
spec 497 57 498
spec 486 392 499
spec 477 398 500
spec 460 57 501
spec 441 387 502
spec 423 0 503
spec 6 57 298
mp 404 504 505
+ 391 397
= 507 386
+ 57 1
= 509 57
+ 407 411
= 511 414
+ 61 407
+ 54 411
+ 513 514
+ 61 414
= 515 516
imp 512 517
imp 510 518
+ 426 430
= 520 8
+ 61 426
+ 54 430
+ 522 523
= 524 437
imp 521 525
imp 510 526
all 527
= 509 20
+ 445 449
= 530 8
+ 61 445
+ 54 449
+ 532 533
= 534 244
imp 531 535
imp 529 536
all 537
all 538
+ 465 113
= 540 8
+ 61 465
+ 54 113
+ 542 543
= 544 244
imp 541 545
imp 529 546
all 547
all 548
all 549
+ 61 128
+ 551 543
= 552 244
imp 258 553
imp 529 554
all 555
all 556
all 557
all 558
+ 57 236
= 560 20
+ 551 262
= 562 244
imp 258 563
imp 561 564
all 565
all 566
all 567
all 568
all 569
spec 272 57 298
spec 570 1 571
spec 559 391 572
spec 550 397 573
spec 539 57 574
spec 528 386 575
spec 519 8 576
spec 3 57 298
mp 510 577 578
+ 385 396
= 580 385
+ 1 274
= 582 274
+ 406 410
= 584 406
+ 54 406
* 274 0
+ 587 410
+ 586 588
+ 587 406
= 589 590
imp 585 591
imp 583 592
+ 425 429
= 594 8
+ 54 425
+ 587 429
+ 596 597
+ 587 8
= 598 599
imp 595 600
imp 583 601
all 602
= 582 20
+ 444 448
= 605 8
+ 54 444
+ 587 448
+ 607 608
= 609 244
imp 606 610
imp 604 611
all 612
all 613
+ 464 113
= 615 8
+ 54 464
+ 587 113
+ 617 618
= 619 244
imp 616 620
imp 604 621
all 622
all 623
all 624
+ 478 618
= 626 244
imp 258 627
imp 604 628
all 629
all 630
all 631
all 632
spec 497 274 498
spec 633 385 634
spec 625 396 635
spec 614 274 636
spec 603 385 637
spec 593 20 638
spec 6 274 298
mp 583 639 640
+ 274 1
= 642 274
+ 587 274
+ 54 1
+ 644 645
= 646 644
imp 643 647
imp 643 648
= 642 8
= 646 599
imp 650 651
imp 643 652
all 653
= 642 20
= 646 244
imp 650 656
imp 655 657
all 658
all 659
+ 274 113
= 661 8
+ 644 543
= 663 244
imp 662 664
imp 655 665
all 666
all 667
all 668
+ 587 128
+ 670 543
= 671 244
imp 258 672
imp 655 673
all 674
all 675
all 676
all 677
+ 274 236
= 679 20
+ 670 262
= 681 244
imp 258 682
imp 680 683
all 684
all 685
all 686
all 687
all 688
spec 272 274 298
spec 689 1 690
spec 678 274 691
spec 669 1 692
spec 660 274 693
spec 654 274 694
spec 649 113 695
spec 3 274 298
mp 643 696 697
mp 643 698 697
mp 581 641 699
mp 508 579 700
mp 402 506 701
= 297 399
= 373 393
+ 394 408
= 316 705
= 276 0
+ 705 0
= 317 708
imp 707 709
imp 706 710
= 336 8
= 279 0
= 337 11
imp 713 714
imp 712 715
all 716
s 254
* 718 274
+ 128 719
= 720 8
+ 720 20
= 722 11
imp 209 723
imp 721 724
all 725
all 726
spec 216 373 298
spec 727 297 728
spec 717 393 729
spec 711 399 730
= 316 0
+ 221 396
+ 384 733
+ 54 734
+ 394 391
+ 54 736
+ 735 737
+ 734 736
= 739 392
+ 1 1
= 741 1
+ 395 410
+ 405 743
+ 221 407
+ 744 745
= 746 408
+ 54 744
+ 54 745
+ 748 749
= 750 417
imp 747 751
imp 742 752
+ 409 429
+ 424 754
+ 395 426
+ 755 756
= 757 8
+ 54 755
+ 54 756
+ 759 760
+ 54 8
= 761 762
imp 758 763
imp 742 764
all 765
= 741 20
+ 428 448
+ 443 768
+ 409 445
+ 769 770
= 771 8
+ 54 769
+ 54 770
+ 773 774
= 775 244
imp 772 776
imp 767 777
all 778
all 779
* 1 462
+ 781 1
+ 447 782
+ 461 783
+ 784 113
= 785 8
+ 54 784
+ 787 543
= 788 244
imp 786 789
imp 767 790
all 791
all 792
all 793
+ 478 543
= 795 244
imp 258 796
imp 767 797
all 798
all 799
all 800
all 801
spec 497 1 498
spec 802 734 803
spec 794 736 804
spec 780 1 805
spec 766 392 806
spec 753 0 807
spec 3 1 298
mp 742 808 809
+ 733 391
= 811 391
+ 743 407
= 813 407
+ 61 743
+ 54 407
+ 815 816
= 817 513
imp 814 818
imp 510 819
+ 754 426
= 821 8
+ 61 754
+ 54 426
+ 823 824
= 825 437
imp 822 826
imp 510 827
all 828
+ 768 445
= 830 8
+ 61 768
+ 54 445
+ 832 833
= 834 244
imp 831 835
imp 529 836
all 837
all 838
+ 783 113
= 840 8
+ 61 783
+ 842 543
= 843 244
imp 841 844
imp 529 845
all 846
all 847
all 848
spec 559 733 572
spec 849 391 850
spec 839 57 851
spec 829 391 852
spec 820 8 853
mp 510 854 578
+ 396 385
= 856 385
+ 410 406
= 858 406
+ 54 410
+ 860 586
= 861 586
imp 859 862
imp 742 863
+ 429 425
= 865 8
+ 54 429
+ 867 596
= 868 762
imp 866 869
imp 742 870
all 871
+ 448 444
= 873 8
+ 54 448
+ 875 607
= 876 244
imp 874 877
imp 767 878
all 879
all 880
+ 782 113
= 882 8
+ 54 782
+ 884 543
= 885 244
imp 883 886
imp 767 887
all 888
all 889
all 890
spec 802 396 803
spec 891 385 892
spec 881 1 893
spec 872 385 894
spec 864 20 895
mp 742 896 809
+ 645 644
= 898 644
imp 583 899
imp 583 900
= 582 8
= 898 599
imp 902 903
imp 583 904
all 905
= 898 244
imp 902 907
imp 604 908
all 909
all 910
+ 1 113
= 912 8
+ 645 618
= 914 244
imp 913 915
imp 604 916
all 917
all 918
all 919
spec 633 1 634
spec 920 274 921
spec 911 274 922
spec 906 274 923
spec 901 113 924
mp 583 925 640
mp 583 926 640
mp 857 897 927
mp 812 855 928
mp 740 810 929
= 372 737
= 8 735
+ 394 744
= 20 933
= 315 0
+ 933 0
= 316 936
imp 935 937
imp 934 938
= 335 0
= 336 11
imp 940 941
imp 208 942
all 943
= 128 8
= 134 11
imp 209 946
imp 945 947
all 948
all 949
spec 216 8 298
spec 950 372 951
spec 944 735 952
spec 939 737 953
= 0 933
= 933 0
+ 1 8
spec 6 8 298
+ 1 734
+ 1 744
= 960 5
= 744 0
+ 8 1
add0 8
law 964
+ 8 733
+ 20 743
= 967 28
= 743 0
add0 1
law 970
+ 1 396
+ 1 410
= 973 5
= 410 0
= 410 2
spec 55 113 298
refl 396
law 978
subst 976 395 1 977 979
subst 975 741 1 971 980
refl 972
law 982
subst 974 396 1 981 983
+ 0 410
= 743 985
spec 55 20 298
refl 733
law 988
subst 986 221 1 987 989
subst 969 972 741 984 990
subst 969 741 1 971 991
refl 966
law 993
subst 968 733 1 992 994
+ 0 743
= 744 996
spec 62 8 298
refl 734
law 999
subst 997 384 8 998 1000
subst 962 966 963 995 1001
subst 962 963 8 965 1002
refl 959
law 1004
subst 961 734 8 1003 1005
+ 0 744
= 933 1007
spec 55 0 298
refl 735
law 1010
subst 1008 54 1 1009 1011
subst 956 959 957 1006 1012
subst 956 957 8 958 1013
subst 955 735 8 1014 1011
mp 932 954 1015
* 274 371
* 274 314
= 1018 0
+ 424 57
+ 221 1020
+ 394 1021
+ 54 1022
* 274 1023
* 274 1022
= 1025 736
* 274 1
= 1027 1
+ 443 57
+ 395 1029
+ 221 1030
* 274 1031
= 1032 745
+ 54 1031
* 274 1034
= 1035 749
imp 1033 1036
imp 1028 1037
+ 461 57
+ 409 1039
+ 395 1040
* 274 1041
= 1042 8
+ 54 1041
* 274 1044
= 1045 762
imp 1043 1046
imp 1028 1047
all 1048
= 1027 20
* 57 254
+ 1051 57
+ 428 1052
+ 409 1053
* 274 1054
= 1055 8
+ 54 1054
* 274 1057
= 1058 244
imp 1056 1059
imp 1050 1060
all 1061
all 1062
= 275 8
* 274 543
= 1065 244
imp 1064 1066
imp 1050 1067
all 1068
all 1069
all 1070
= 278 20
* 274 242
= 1073 244
imp 1064 1074
imp 1072 1075
all 1076
all 1077
all 1078
all 1079
spec 252 274 298
spec 1080 1 1081
spec 1071 1022 1082
spec 1063 1 1083
spec 1049 736 1084
spec 1038 0 1085
spec 52 274 298
mp 1028 1086 1087
* 274 1021
= 1089 391
* 274 1030
= 1091 407
+ 54 1030
* 274 1093
= 1094 816
imp 1092 1095
imp 1028 1096
* 274 1040
= 1098 8
+ 54 1040
* 274 1100
= 1101 762
imp 1099 1102
imp 1028 1103
all 1104
* 274 1053
= 1106 8
+ 54 1053
* 274 1108
= 1109 244
imp 1107 1110
imp 1050 1111
all 1112
all 1113
spec 1071 1021 1082
spec 1114 1 1115
spec 1105 391 1116
spec 1097 8 1117
mp 1028 1118 1087
* 274 1020
= 1120 385
* 274 1029
= 1122 406
+ 54 1029
* 274 1124
= 1125 586
imp 1123 1126
imp 1028 1127
* 274 1039
= 1129 8
+ 54 1039
* 274 1131
= 1132 762
imp 1130 1133
imp 1028 1134
all 1135
* 274 1052
= 1137 8
+ 54 1052
* 274 1139
= 1140 244
imp 1138 1141
imp 1050 1142
all 1143
all 1144
spec 1071 1020 1082
spec 1145 1 1146
spec 1136 385 1147
spec 1128 20 1148
mp 1028 1149 1087
* 274 57
= 1151 274
+ 61 57
* 274 1153
= 1154 644
imp 1152 1155
imp 1152 1156
= 1151 8
= 1154 599
imp 1158 1159
imp 1152 1160
all 1161
= 1151 20
= 1154 244
imp 1158 1164
imp 1163 1165
all 1166
all 1167
* 274 470
= 1169 244
imp 1064 1170
imp 1163 1171
all 1172
all 1173
all 1174
spec 1080 57 1081
spec 1175 57 1176
spec 1168 274 1177
spec 1162 274 1178
spec 1157 113 1179
spec 59 274 298
mp 1152 1180 1181
mp 1152 1182 1181
mp 1121 1150 1183
mp 1090 1119 1184
mp 1026 1088 1185
= 371 1023
= 274 274
= 314 0
= 1018 587
imp 1189 1190
imp 1188 1191
= 274 8
= 334 0
* 274 334
= 1195 65
imp 1194 1196
imp 1193 1197
all 1198
= 296 65
imp 209 1200
imp 1193 1201
all 1202
all 1203
spec 234 274 298
spec 1204 371 1205
spec 1199 274 1206
spec 1192 1023 1207
refl 274
law 1209
mp 1188 1208 1210
+ 57 113
+ 57 128
= 1213 0
+ 395 57
+ 221 1215
+ 394 1216
+ 54 1217
+ 424 1
+ 221 1219
+ 394 1220
+ 54 1221
+ 1218 1222
+ 1217 1221
= 1224 1022
+ 409 57
+ 395 1226
+ 221 1227
+ 443 1
+ 395 1229
+ 221 1230
+ 1228 1231
= 1232 1031
+ 54 1228
+ 54 1231
+ 1234 1235
= 1236 1034
imp 1233 1237
imp 742 1238
+ 428 57
+ 409 1240
+ 395 1241
+ 461 1
+ 409 1243
+ 395 1244
+ 1242 1245
= 1246 8
+ 54 1242
+ 54 1245
+ 1248 1249
= 1250 762
imp 1247 1251
imp 742 1252
all 1253
+ 447 57
+ 428 1255
+ 409 1256
+ 1051 1
+ 428 1258
+ 409 1259
+ 1257 1260
= 1261 8
+ 54 1257
+ 54 1260
+ 1263 1264
= 1265 244
imp 1262 1266
imp 767 1267
all 1268
all 1269
+ 781 57
+ 447 1271
+ 428 1272
+ 1273 113
= 1274 8
+ 54 1273
+ 1276 543
= 1277 244
imp 1275 1278
imp 767 1279
all 1280
all 1281
all 1282
spec 802 1217 803
spec 1283 1221 1284
spec 1270 1 1285
spec 1254 1022 1286
spec 1239 0 1287
mp 742 1288 809
+ 1216 1220
= 1290 1021
+ 1227 1230
= 1292 1030
+ 54 1227
+ 54 1230
+ 1294 1295
= 1296 1093
imp 1293 1297
imp 742 1298
+ 1241 1244
= 1300 8
+ 54 1241
+ 54 1244
+ 1302 1303
= 1304 762
imp 1301 1305
imp 742 1306
all 1307
+ 1256 1259
= 1309 8
+ 54 1256
+ 54 1259
+ 1311 1312
= 1313 244
imp 1310 1314
imp 767 1315
all 1316
all 1317
+ 1272 113
= 1319 8
+ 54 1272
+ 1321 543
= 1322 244
imp 1320 1323
imp 767 1324
all 1325
all 1326
all 1327
spec 802 1216 803
spec 1328 1220 1329
spec 1318 1 1330
spec 1308 1021 1331
spec 1299 8 1332
mp 742 1333 809
+ 1215 1219
= 1335 1020
+ 1226 1229
= 1337 1029
+ 54 1226
+ 54 1229
+ 1339 1340
= 1341 1124
imp 1338 1342
imp 742 1343
+ 1240 1243
= 1345 8
+ 54 1240
+ 54 1243
+ 1347 1348
= 1349 762
imp 1346 1350
imp 742 1351
all 1352
+ 1255 1258
= 1354 8
+ 54 1255
+ 54 1258
+ 1356 1357
= 1358 244
imp 1355 1359
imp 767 1360
all 1361
all 1362
+ 1271 113
= 1364 8
+ 54 1271
+ 1366 543
= 1367 244
imp 1365 1368
imp 767 1369
all 1370
all 1371
all 1372
spec 802 1215 803
spec 1373 1219 1374
spec 1363 1 1375
spec 1353 1020 1376
spec 1344 20 1377
mp 742 1378 809
+ 54 57
+ 61 1
+ 1380 1381
= 1382 1153
imp 510 1383
imp 404 1384
= 509 8
= 1382 437
imp 1386 1387
imp 404 1388
all 1389
= 1382 244
imp 1386 1391
imp 442 1392
all 1393
all 1394
= 1212 8
+ 1380 470
= 1397 244
imp 1396 1398
imp 442 1399
all 1400
all 1401
all 1402
spec 486 57 499
spec 1403 1 1404
spec 1395 57 1405
spec 1390 57 1406
spec 1385 113 1407
mp 404 1408 505
mp 510 1409 578
mp 1336 1379 1410
mp 1291 1334 1411
mp 1225 1289 1412
= 113 1222
= 57 1218
+ 394 1228
= 57 1416
= 128 0
+ 1416 0
= 1213 1419
imp 1418 1420
imp 1417 1421
= 57 8
= 236 0
= 560 11
imp 1424 1425
imp 1423 1426
all 1427
+ 57 20
= 1429 11
imp 209 1430
imp 1423 1431
all 1432
all 1433
spec 216 57 298
spec 1434 113 1435
spec 1428 1218 1436
spec 1422 1222 1437
= 57 1217
= 57 0
+ 394 0
= 57 1441
imp 1440 1442
spec 226 0 298
spec 225 57 1444
spec 1443 1217 1445
= 57 1216
= 57 222
imp 1440 1448
+ 395 0
= 8 1450
imp 105 1451
all 1452
spec 226 8 298
spec 1453 57 1454
spec 1449 1216 1455
= 57 1215
= 57 1450
imp 1440 1458
+ 409 0
= 8 1460
imp 105 1461
all 1462
spec 226 20 298
spec 1463 57 1464
spec 1459 1215 1465
= 57 57
= 57 1460
imp 1440 1468
+ 428 0
= 8 1470
imp 105 1471
all 1472
spec 226 113 298
spec 1473 57 1474
spec 1469 57 1475
refl 57
law 1477
mp 1467 1476 1478
mp 1457 1466 1479
mp 1447 1456 1480
mp 1439 1446 1481
mp 1415 1438 1482
+ 394 1231
= 0 1484
= 1484 0
spec 6 113 298
+ 1 1221
+ 1 1231
= 1489 5
= 1231 0
+ 1 1220
+ 1 1230
= 1493 5
= 1230 0
+ 1 1219
+ 1 1229
= 1497 5
= 1229 0
+ 113 1
add0 113
law 1501
= 1229 2
spec 62 113 298
refl 1219
law 1505
subst 1503 424 113 1504 1506
subst 1499 1500 113 1502 1507
refl 1496
law 1509
subst 1498 1219 113 1508 1510
+ 0 1229
= 1230 1512
refl 1220
law 1514
subst 1513 221 1 987 1515
subst 1495 1496 912 1511 1516
subst 1495 912 113 1487 1517
refl 1492
law 1519
subst 1494 1220 113 1518 1520
+ 0 1230
= 1231 1522
spec 55 8 298
refl 1221
law 1525
subst 1523 394 1 1524 1526
subst 1491 1492 912 1521 1527
subst 1491 912 113 1487 1528
refl 1488
law 1530
subst 1490 1221 113 1529 1531
+ 0 1231
= 1484 1533
refl 1222
law 1535
subst 1534 54 1 1009 1536
subst 1486 1488 912 1532 1537
subst 1486 912 113 1487 1538
subst 1485 1222 113 1539 1536
mp 1414 1483 1540
subst 1214 1223 1023 1413 1541
spec 219 113 298
subst 1189 1212 1023 1542 1543
mp 1187 1211 1544
subst 1019 1024 737 1186 1545
* 314 0
* 0 314
= 1547 1548
spec 72 371 298
spec 1549 274 1550
subst 935 1017 737 1546 1551
mp 931 1016 1552
subst 732 738 393 930 1553
mp 704 731 1554
+ 54 398
+ 394 733
+ 61 1557
+ 1556 1558
+ 398 1557
= 1560 398
+ 221 743
+ 412 1562
= 1563 412
+ 54 412
+ 61 1562
+ 1565 1566
= 1567 418
imp 1564 1568
imp 404 1569
+ 395 754
+ 431 1571
= 1572 8
+ 54 431
+ 61 1571
+ 1574 1575
= 1576 437
imp 1573 1577
imp 404 1578
all 1579
+ 409 768
+ 450 1581
= 1582 8
+ 54 450
+ 61 1581
+ 1584 1585
= 1586 244
imp 1583 1587
imp 442 1588
all 1589
all 1590
+ 355 782
+ 428 1592
+ 1593 113
= 1594 8
+ 54 1593
+ 1596 470
= 1597 244
imp 1595 1598
imp 442 1599
all 1600
all 1601
all 1602
spec 486 398 499
spec 1603 1557 1604
spec 1591 57 1605
spec 1580 398 1606
spec 1570 0 1607
mp 404 1608 505
+ 397 733
= 1610 397
+ 411 743
= 1612 411
+ 54 743
+ 514 1614
= 1615 514
imp 1613 1616
imp 742 1617
+ 430 754
= 1619 8
+ 54 754
+ 523 1621
= 1622 762
imp 1620 1623
imp 742 1624
all 1625
+ 449 768
= 1627 8
+ 54 768
+ 533 1629
= 1630 244
imp 1628 1631
imp 767 1632
all 1633
all 1634
+ 1592 113
= 1636 8
+ 54 1592
+ 1638 543
= 1639 244
imp 1637 1640
imp 767 1641
all 1642
all 1643
all 1644
spec 802 397 803
spec 1645 733 1646
spec 1635 1 1647
spec 1626 397 1648
spec 1618 8 1649
mp 742 1650 809
+ 396 396
= 1652 396
+ 410 410
= 1654 410
+ 588 860
= 1656 588
imp 1655 1657
imp 643 1658
+ 429 429
= 1660 8
+ 597 867
= 1662 599
imp 1661 1663
imp 643 1664
all 1665
+ 448 448
= 1667 8
+ 608 875
= 1669 244
imp 1668 1670
imp 655 1671
all 1672
all 1673
+ 587 782
+ 1675 543
= 1676 244
imp 883 1677
imp 655 1678
all 1679
all 1680
all 1681
spec 678 396 691
spec 1682 396 1683
spec 1674 274 1684
spec 1666 396 1685
spec 1659 20 1686
mp 643 1687 697
+ 645 645
= 1689 645
imp 742 1690
imp 742 1691
= 741 8
= 1689 762
imp 1693 1694
imp 742 1695
all 1696
= 1689 244
imp 1693 1698
imp 767 1699
all 1700
all 1701
+ 645 543
= 1703 244
imp 913 1704
imp 767 1705
all 1706
all 1707
all 1708
spec 802 1 803
spec 1709 1 1710
spec 1702 1 1711
spec 1697 1 1712
spec 1692 113 1713
mp 742 1714 809
mp 742 1715 809
mp 1653 1688 1716
mp 1611 1651 1717
mp 1561 1609 1718
= 0 1558
= 296 1556
+ 394 412
= 275 1722
+ 1722 0
= 276 1724
imp 105 1725
imp 1723 1726
= 278 8
= 279 11
imp 209 1729
imp 1728 1730
all 1731
= 329 8
+ 329 20
= 1734 11
imp 209 1735
imp 1733 1736
all 1737
all 1738
spec 216 296 298
spec 1739 0 1740
spec 1732 1556 1741
spec 1727 1558 1742
= 275 0
+ 405 396
+ 394 1745
+ 54 1746
* 274 1747
* 274 1746
= 1749 398
+ 424 410
+ 221 1751
* 274 1752
= 1753 412
+ 54 1752
* 274 1755
= 1756 1565
imp 1754 1757
imp 1028 1758
+ 443 429
+ 395 1760
* 274 1761
= 1762 8
+ 54 1761
* 274 1764
= 1765 762
imp 1763 1766
imp 1028 1767
all 1768
+ 461 448
+ 409 1770
* 274 1771
= 1772 8
+ 54 1771
* 274 1774
= 1775 244
imp 1773 1776
imp 1050 1777
all 1778
all 1779
spec 1071 1746 1082
spec 1780 1 1781
spec 1769 398 1782
spec 1759 0 1783
mp 1028 1784 1087
* 274 1745
= 1786 397
* 274 1751
= 1788 411
+ 54 1751
* 274 1790
= 1791 514
imp 1789 1792
imp 1028 1793
* 274 1760
= 1795 8
+ 54 1760
* 274 1797
= 1798 762
imp 1796 1799
imp 1028 1800
all 1801
* 274 1770
= 1803 8
+ 54 1770
* 274 1805
= 1806 244
imp 1804 1807
imp 1050 1808
all 1809
all 1810
spec 1071 1745 1082
spec 1811 1 1812
spec 1802 397 1813
spec 1794 8 1814
mp 1028 1815 1087
* 274 396
= 1817 396
* 274 410
= 1819 410
+ 61 410
* 274 1821
= 1822 588
imp 1820 1823
imp 1152 1824
* 274 429
= 1826 8
+ 61 429
* 274 1828
= 1829 599
imp 1827 1830
imp 1152 1831
all 1832
* 274 448
= 1834 8
+ 61 448
* 274 1836
= 1837 244
imp 1835 1838
imp 1163 1839
all 1840
all 1841
spec 1175 396 1176
spec 1842 274 1843
spec 1833 396 1844
spec 1825 20 1845
mp 1152 1846 1181
* 274 645
= 1848 645
imp 1028 1849
imp 1028 1850
= 1027 8
= 1848 762
imp 1852 1853
imp 1028 1854
all 1855
= 1848 244
imp 1852 1857
imp 1050 1858
all 1859
all 1860
spec 1071 1 1082
spec 1861 1 1862
spec 1856 1 1863
spec 1851 113 1864
mp 1028 1865 1087
mp 1028 1866 1087
mp 1818 1847 1867
mp 1787 1816 1868
mp 1750 1785 1869
= 20 1747
= 113 0
= 275 587
imp 1872 1873
imp 1188 1874
= 278 65
imp 1418 1876
imp 1193 1877
all 1878
spec 1204 20 1205
spec 1879 274 1880
spec 1875 1747 1881
mp 1188 1882 1210
+ 394 1752
= 0 1884
= 1884 0
+ 1 20
spec 6 20 298
+ 1 1746
+ 1 1752
= 1890 5
= 1752 0
+ 1 1745
+ 1 1751
= 1894 5
= 1751 0
+ 20 1
add0 20
law 1898
+ 20 396
+ 113 410
= 1901 114
refl 1900
law 1903
subst 1902 396 1 981 1904
= 1751 985
spec 62 20 298
refl 1745
law 1908
subst 1906 405 20 1907 1909
subst 1896 1900 1897 1905 1910
subst 1896 1897 20 1899 1911
refl 1893
law 1913
subst 1895 1745 20 1912 1914
+ 0 1751
= 1752 1916
refl 1746
law 1918
subst 1917 394 1 1524 1919
subst 1892 1893 1887 1915 1920
subst 1892 1887 20 1888 1921
refl 1889
law 1923
subst 1891 1746 20 1922 1924
+ 0 1752
= 1884 1926
refl 1747
law 1928
subst 1927 54 1 1009 1929
subst 1886 1889 1887 1925 1930
subst 1886 1887 20 1888 1931
subst 1885 1747 20 1932 1929
mp 1871 1883 1933
subst 1744 1748 1556 1870 1934
mp 1721 1743 1935
+ 384 1562
= 0 1937
= 1937 0
add0 0
law 1940
+ 0 1557
+ 8 1562
= 1943 11
= 1562 0
+ 1 733
+ 1 743
= 1947 5
refl 1946
law 1949
subst 1948 733 1 992 1950
= 1562 996
refl 1557
law 1953
subst 1952 394 1 1524 1954
subst 1945 1946 741 1951 1955
subst 1945 741 1 971 1956
refl 1942
law 1958
subst 1944 1557 1 1957 1959
+ 0 1562
= 1937 1961
spec 62 0 298
refl 1558
law 1964
subst 1962 61 0 1963 1965
subst 1939 1942 2 1960 1966
subst 1939 2 0 1941 1967
subst 1938 1558 0 1968 1965
mp 1720 1936 1969
subst 707 1559 399 1719 1970
mp 703 1555 1971
subst 390 400 388 702 1972
refl 374
law 1974
subst 389 374 388 1973 1975
+ 54 387
+ 1977 1558
+ 387 1557
= 1979 387
+ 415 1562
= 1981 415
+ 54 415
+ 1983 1566
= 1984 420
imp 1982 1985
imp 404 1986
+ 278 425
+ 424 1988
+ 1989 1571
= 1990 8
+ 54 1989
+ 1992 1575
= 1993 437
imp 1991 1994
imp 404 1995
all 1996
+ 329 444
+ 443 1998
+ 1999 1581
= 2000 8
+ 54 1999
+ 2002 1585
= 2003 244
imp 2001 2004
imp 442 2005
all 2006
all 2007
+ 355 464
+ 461 2009
+ 2010 113
= 2011 8
+ 54 2010
+ 2013 470
= 2014 244
imp 2012 2015
imp 442 2016
all 2017
all 2018
all 2019
spec 486 387 499
spec 2020 1557 2021
spec 2008 57 2022
spec 1997 387 2023
spec 1987 0 2024
mp 404 2025 505
+ 386 733
= 2027 386
+ 414 743
= 2029 414
+ 516 1614
= 2031 516
imp 2030 2032
imp 510 2033
+ 1988 754
= 2035 8
+ 61 1988
+ 2037 1621
= 2038 437
imp 2036 2039
imp 510 2040
all 2041
+ 1998 768
= 2043 8
+ 61 1998
+ 2045 1629
= 2046 244
imp 2044 2047
imp 529 2048
all 2049
all 2050
+ 2009 113
= 2052 8
+ 61 2009
+ 2054 543
= 2055 244
imp 2053 2056
imp 529 2057
all 2058
all 2059
all 2060
spec 559 386 572
spec 2061 733 2062
spec 2051 57 2063
spec 2042 386 2064
spec 2034 8 2065
mp 510 2066 578
+ 590 860
= 2068 590
imp 585 2069
imp 643 2070
+ 587 425
+ 2072 867
= 2073 599
imp 595 2074
imp 643 2075
all 2076
+ 587 444
+ 2078 875
= 2079 244
imp 606 2080
imp 655 2081
all 2082
all 2083
+ 587 464
+ 2085 543
= 2086 244
imp 616 2087
imp 655 2088
all 2089
all 2090
all 2091
spec 678 385 691
spec 2092 396 2093
spec 2084 274 2094
spec 2077 385 2095
spec 2071 20 2096
mp 643 2097 697
mp 581 2098 699
mp 2028 2067 2099
mp 1980 2026 2100
= 375 1977
+ 394 415
= 304 2103
+ 2103 0
= 382 2105
imp 105 2106
imp 2104 2107
= 332 8
+ 332 20
= 2110 11
imp 209 2111
imp 2109 2112
all 2113
= 358 8
+ 358 20
= 2116 11
imp 209 2117
imp 2115 2118
all 2119
all 2120
spec 216 375 298
spec 2121 0 2122
spec 2114 1977 2123
spec 2108 1558 2124
= 304 0
+ 57 312
+ 57 303
= 2128 0
+ 275 57
+ 296 2130
+ 384 2131
+ 54 2132
+ 1218 2133
+ 1217 2132
= 2135 387
+ 278 57
+ 275 2137
+ 405 2138
+ 1228 2139
= 2140 415
+ 54 2139
+ 1234 2142
= 2143 1983
imp 2141 2144
imp 742 2145
+ 329 57
+ 278 2147
+ 424 2148
+ 1242 2149
= 2150 8
+ 54 2149
+ 1248 2152
= 2153 762
imp 2151 2154
imp 742 2155
all 2156
+ 355 57
+ 329 2158
+ 443 2159
+ 1257 2160
= 2161 8
+ 54 2160
+ 1263 2163
= 2164 244
imp 2162 2165
imp 767 2166
all 2167
all 2168
spec 1283 2132 1284
spec 2169 1 2170
spec 2157 387 2171
spec 2146 0 2172
mp 742 2173 809
+ 1216 2131
= 2175 386
+ 1227 2138
= 2177 414
+ 61 2138
+ 1294 2179
= 2180 516
imp 2178 2181
imp 404 2182
+ 1241 2148
= 2184 8
+ 61 2148
+ 1302 2186
= 2187 437
imp 2185 2188
imp 404 2189
all 2190
+ 1256 2159
= 2192 8
+ 61 2159
+ 1311 2194
= 2195 244
imp 2193 2196
imp 442 2197
all 2198
all 2199
+ 1321 470
= 2201 244
imp 1320 2202
imp 442 2203
all 2204
all 2205
all 2206
spec 486 1216 499
spec 2207 2131 2208
spec 2200 57 2209
spec 2191 386 2210
spec 2183 8 2211
mp 404 2212 505
+ 1215 2130
= 2214 385
+ 1226 2137
= 2216 406
+ 587 2137
+ 1339 2218
= 2219 590
imp 2217 2220
imp 583 2221
+ 1240 2147
= 2223 8
+ 587 2147
+ 1347 2225
= 2226 599
imp 2224 2227
imp 583 2228
all 2229
+ 1255 2158
= 2231 8
+ 587 2158
+ 1356 2233
= 2234 244
imp 2232 2235
imp 604 2236
all 2237
all 2238
+ 1366 618
= 2240 244
imp 1365 2241
imp 604 2242
all 2243
all 2244
all 2245
spec 633 1215 634
spec 2246 2130 2247
spec 2239 274 2248
spec 2230 385 2249
spec 2222 20 2250
mp 583 2251 640
+ 57 57
= 2253 274
+ 587 57
+ 1380 2255
= 2256 644
imp 2254 2257
imp 583 2258
= 2253 8
= 2256 599
imp 2260 2261
imp 583 2262
all 2263
= 2256 244
imp 2260 2265
imp 604 2266
all 2267
all 2268
+ 1380 618
= 2270 244
imp 1396 2271
imp 604 2272
all 2273
all 2274
all 2275
spec 633 57 634
spec 2276 57 2277
spec 2269 274 2278
spec 2264 274 2279
spec 2259 113 2280
mp 583 2281 640
= 2253 0
s 509
= 2284 177
refl 2284
law 2286
subst 2285 509 57 578 2287
addS 57 1
law 2289
subst 2283 2284 274 2288 2290
mp 2254 2282 2291
mp 2215 2252 2292
mp 2176 2213 2293
mp 2136 2174 2294
= 312 2133
= 303 0
= 2128 1419
imp 2297 2298
imp 1417 2299
= 331 0
+ 57 331
= 2302 11
imp 2301 2303
imp 1423 2304
all 2305
spec 1434 312 1435
spec 2306 1218 2307
spec 2300 2133 2308
mp 1415 2309 1482
+ 296 1215
+ 394 2311
+ 54 2312
+ 275 1
+ 221 2314
+ 384 2315
+ 54 2316
+ 2313 2317
+ 2312 2316
= 2319 2132
+ 275 1226
+ 221 2321
+ 278 1
+ 395 2323
+ 405 2324
+ 2322 2325
= 2326 2139
+ 54 2322
+ 54 2325
+ 2328 2329
= 2330 2142
imp 2327 2331
imp 742 2332
+ 278 1240
+ 395 2334
+ 329 1
+ 409 2336
+ 424 2337
+ 2335 2338
= 2339 8
+ 54 2335
+ 54 2338
+ 2341 2342
= 2343 762
imp 2340 2344
imp 742 2345
all 2346
+ 329 1255
+ 409 2348
+ 355 1
+ 428 2350
+ 443 2351
+ 2349 2352
= 2353 8
+ 54 2349
+ 54 2352
+ 2355 2356
= 2357 244
imp 2354 2358
imp 767 2359
all 2360
all 2361
+ 355 1271
+ 428 2363
+ 2364 113
= 2365 8
+ 54 2364
+ 2367 543
= 2368 244
imp 2366 2369
imp 767 2370
all 2371
all 2372
all 2373
spec 802 2312 803
spec 2374 2316 2375
spec 2362 1 2376
spec 2347 2132 2377
spec 2333 0 2378
mp 742 2379 809
+ 2311 2315
= 2381 2131
+ 2321 2324
= 2383 2138
+ 54 2321
+ 61 2324
+ 2385 2386
= 2387 2179
imp 2384 2388
imp 404 2389
+ 2334 2337
= 2391 8
+ 54 2334
+ 61 2337
+ 2393 2394
= 2395 437
imp 2392 2396
imp 404 2397
all 2398
+ 2348 2351
= 2400 8
+ 54 2348
+ 61 2351
+ 2402 2403
= 2404 244
imp 2401 2405
imp 442 2406
all 2407
all 2408
+ 2363 113
= 2410 8
+ 54 2363
+ 2412 470
= 2413 244
imp 2411 2414
imp 442 2415
all 2416
all 2417
all 2418
spec 486 2311 499
spec 2419 2315 2420
spec 2409 57 2421
spec 2399 2131 2422
spec 2390 8 2423
mp 404 2424 505
+ 1215 2314
= 2426 2130
+ 1226 2323
= 2428 2137
+ 587 1226
+ 54 2323
+ 2430 2431
= 2432 2218
imp 2429 2433
imp 643 2434
+ 1240 2336
= 2436 8
+ 587 1240
+ 54 2336
+ 2438 2439
= 2440 599
imp 2437 2441
imp 643 2442
all 2443
+ 1255 2350
= 2445 8
+ 587 1255
+ 54 2350
+ 2447 2448
= 2449 244
imp 2446 2450
imp 655 2451
all 2452
all 2453
+ 587 1271
+ 2455 543
= 2456 244
imp 1365 2457
imp 655 2458
all 2459
all 2460
all 2461
spec 678 1215 691
spec 2462 2314 2463
spec 2454 274 2464
spec 2444 2130 2465
spec 2435 20 2466
mp 643 2467 697
+ 587 1
+ 1380 2469
= 2470 2255
imp 510 2471
imp 583 2472
= 2470 599
imp 1386 2474
imp 583 2475
all 2476
= 2470 244
imp 1386 2478
imp 604 2479
all 2480
all 2481
spec 2276 1 2277
spec 2482 274 2483
spec 2477 57 2484
spec 2473 113 2485
mp 583 2486 640
mp 510 2487 578
mp 2427 2468 2488
mp 2382 2425 2489
mp 2320 2380 2490
= 276 2317
= 311 2313
+ 394 2322
= 302 2494
+ 2494 0
= 303 2496
imp 713 2497
imp 2495 2498
= 328 8
= 330 0
= 331 11
imp 2501 2502
imp 2500 2503
all 2504
= 354 8
+ 354 20
= 2507 11
imp 209 2508
imp 2506 2509
all 2510
all 2511
spec 216 311 298
spec 2512 276 2513
spec 2505 2313 2514
spec 2499 2317 2515
= 302 0
+ 1218 1556
+ 1217 398
= 2519 2312
+ 1228 412
= 2521 2322
+ 1234 1565
= 2523 2328
imp 2522 2524
imp 742 2525
+ 1242 431
= 2527 8
+ 1248 1574
= 2529 762
imp 2528 2530
imp 742 2531
all 2532
+ 1257 450
= 2534 8
+ 1263 1584
= 2536 244
imp 2535 2537
imp 767 2538
all 2539
all 2540
spec 1283 398 1284
spec 2541 1 2542
spec 2533 2312 2543
spec 2526 0 2544
mp 742 2545 809
+ 1216 397
= 2547 2311
+ 1227 411
= 2549 2321
+ 1294 514
= 2551 2385
imp 2550 2552
imp 742 2553
+ 1241 430
= 2555 8
+ 1302 523
= 2557 762
imp 2556 2558
imp 742 2559
all 2560
+ 1256 449
= 2562 8
+ 1311 533
= 2564 244
imp 2563 2565
imp 767 2566
all 2567
all 2568
spec 1328 397 1329
spec 2569 1 2570
spec 2561 2311 2571
spec 2554 8 2572
mp 742 2573 809
+ 1215 396
= 2575 1215
+ 1226 410
= 2577 1226
+ 1339 588
= 2579 2430
imp 2578 2580
imp 583 2581
+ 1240 429
= 2583 8
+ 1347 597
= 2585 599
imp 2584 2586
imp 583 2587
all 2588
+ 1255 448
= 2590 8
+ 1356 608
= 2592 244
imp 2591 2593
imp 604 2594
all 2595
all 2596
spec 2246 396 2247
spec 2597 274 2598
spec 2589 1215 2599
spec 2582 20 2600
mp 583 2601 640
+ 1380 645
= 2603 1380
imp 510 2604
imp 742 2605
= 2603 762
imp 1386 2607
imp 742 2608
all 2609
= 2603 244
imp 1386 2611
imp 767 2612
all 2613
all 2614
+ 1380 543
= 2616 244
imp 1396 2617
imp 767 2618
all 2619
all 2620
all 2621
spec 802 57 803
spec 2622 1 2623
spec 2615 1 2624
spec 2610 57 2625
spec 2606 113 2626
mp 742 2627 809
mp 510 2628 578
mp 2576 2602 2629
mp 2548 2574 2630
mp 2520 2546 2631
= 310 1556
= 301 0
= 302 1419
imp 2634 2635
imp 1417 2636
= 327 0
= 328 11
imp 2638 2639
imp 1423 2640
all 2641
spec 1434 310 1435
spec 2642 1218 2643
spec 2637 1556 2644
mp 1415 2645 1482
* 113 0
* 0 113
= 2647 2648
spec 72 20 298
spec 2649 274 2650
subst 2634 296 1556 1935 2651
mp 2633 2646 2652
subst 2517 2518 2313 2632 2653
mp 2493 2516 2654
+ 394 2315
+ 54 2656
+ 2657 735
+ 2656 734
= 2659 2316
+ 221 2324
+ 2661 744
= 2662 2325
+ 54 2661
+ 2664 748
= 2665 2329
imp 2663 2666
imp 742 2667
+ 395 2337
+ 2669 755
= 2670 8
+ 54 2669
+ 2672 759
= 2673 762
imp 2671 2674
imp 742 2675
all 2676
+ 409 2351
+ 2678 769
= 2679 8
+ 54 2678
+ 2681 773
= 2682 244
imp 2680 2683
imp 767 2684
all 2685
all 2686
+ 463 1
+ 447 2688
+ 428 2689
+ 2690 113
= 2691 8
+ 54 2690
+ 2693 543
= 2694 244
imp 2692 2695
imp 767 2696
all 2697
all 2698
all 2699
spec 802 2656 803
spec 2700 734 2701
spec 2687 1 2702
spec 2677 2316 2703
spec 2668 0 2704
mp 742 2705 809
+ 2315 733
= 2707 2315
+ 2324 743
= 2709 2324
+ 54 2324
+ 2711 815
= 2712 2386
imp 2710 2713
imp 404 2714
+ 2337 754
= 2716 8
+ 54 2337
+ 2718 823
= 2719 437
imp 2717 2720
imp 404 2721
all 2722
+ 2351 768
= 2724 8
+ 54 2351
+ 2726 832
= 2727 244
imp 2725 2728
imp 442 2729
all 2730
all 2731
+ 2689 113
= 2733 8
+ 54 2689
+ 2735 470
= 2736 244
imp 2734 2737
imp 442 2738
all 2739
all 2740
all 2741
spec 486 2315 499
spec 2742 733 2743
spec 2732 57 2744
spec 2723 2315 2745
spec 2715 8 2746
mp 404 2747 505
+ 2314 396
= 2749 2314
+ 2323 410
= 2751 2323
+ 2431 860
= 2753 2431
imp 2752 2754
imp 742 2755
+ 2336 429
= 2757 8
+ 2439 867
= 2759 762
imp 2758 2760
imp 742 2761
all 2762
+ 2350 448
= 2764 8
+ 2448 875
= 2766 244
imp 2765 2767
imp 767 2768
all 2769
all 2770
+ 2688 113
= 2772 8
+ 54 2688
+ 2774 543
= 2775 244
imp 2773 2776
imp 767 2777
all 2778
all 2779
all 2780
spec 802 2314 803
spec 2781 396 2782
spec 2771 1 2783
spec 2763 2314 2784
spec 2756 20 2785
mp 742 2786 809
+ 2469 645
= 2788 2469
imp 742 2789
imp 643 2790
= 2788 599
imp 1693 2792
imp 643 2793
all 2794
= 2788 244
imp 1693 2796
imp 655 2797
all 2798
all 2799
+ 2469 543
= 2801 244
imp 913 2802
imp 655 2803
all 2804
all 2805
all 2806
spec 678 1 691
spec 2807 1 2808
spec 2800 274 2809
spec 2795 1 2810
spec 2791 113 2811
mp 643 2812 697
mp 742 2813 809
mp 2750 2787 2814
mp 2708 2748 2815
mp 2660 2706 2816
= 275 2657
+ 394 2661
= 278 2819
+ 2819 0
= 279 2821
imp 209 2822
imp 2820 2823
= 330 11
imp 1872 2825
imp 1733 2826
all 2827
= 355 8
+ 355 20
= 2830 11
imp 209 2831
imp 2829 2832
all 2833
all 2834
spec 216 275 298
spec 2835 8 2836
spec 2828 2657 2837
spec 2824 735 2838
= 278 0
* 274 1222
* 274 1221
= 2842 2656
* 274 1231
= 2844 2661
* 274 1235
= 2846 2664
imp 2845 2847
imp 1028 2848
* 274 1245
= 2850 8
* 274 1249
= 2852 762
imp 2851 2853
imp 1028 2854
all 2855
* 274 1260
= 2857 8
* 274 1264
= 2859 244
imp 2858 2860
imp 1050 2861
all 2862
all 2863
spec 1071 1221 1082
spec 2864 1 2865
spec 2856 2656 2866
spec 2849 0 2867
mp 1028 2868 1087
* 274 1220
= 2870 2315
* 274 1230
= 2872 2324
* 274 1295
= 2874 2711
imp 2873 2875
imp 1028 2876
* 274 1244
= 2878 8
* 274 1303
= 2880 762
imp 2879 2881
imp 1028 2882
all 2883
* 274 1259
= 2885 8
* 274 1312
= 2887 244
imp 2886 2888
imp 1050 2889
all 2890
all 2891
spec 1071 1220 1082
spec 2892 1 2893
spec 2884 2315 2894
spec 2877 8 2895
mp 1028 2896 1087
* 274 1219
= 2898 2314
* 274 1229
= 2900 2323
* 274 1340
= 2902 2431
imp 2901 2903
imp 1028 2904
* 274 1243
= 2906 8
* 274 1348
= 2908 762
imp 2907 2909
imp 1028 2910
all 2911
* 274 1258
= 2913 8
* 274 1357
= 2915 244
imp 2914 2916
imp 1050 2917
all 2918
all 2919
spec 1071 1219 1082
spec 2920 1 2921
spec 2912 2314 2922
spec 2905 20 2923
mp 1028 2924 1087
* 274 1381
= 2926 2469
imp 1028 2927
imp 1152 2928
= 2926 599
imp 1852 2930
imp 1152 2931
all 2932
= 2926 244
imp 1852 2934
imp 1163 2935
all 2936
all 2937
spec 1175 1 1176
spec 2938 274 2939
spec 2933 1 2940
spec 2929 113 2941
mp 1152 2942 1181
mp 1028 2943 1087
mp 2899 2925 2944
mp 2871 2897 2945
mp 2843 2869 2946
= 278 587
imp 1418 2948
imp 1188 2949
= 329 65
imp 1424 2951
imp 1193 2952
all 2953
spec 1204 113 1205
spec 2954 274 2955
spec 2950 1222 2956
mp 1188 2957 1210
mp 1414 2958 1540
subst 2840 2841 2657 2947 2959
mp 2818 2839 2960
mp 932 2961 1015
subst 713 2658 2317 2817 2962
mp 2492 2655 2963
subst 2297 2318 2133 2491 2964
mp 2296 2310 2965
subst 2129 2134 1977 2295 2966
spec 219 312 298
subst 2126 2127 1977 2967 2968
mp 2102 2125 2969
mp 1720 2970 1969
subst 383 1978 388 2101 2971
subst 383 388 374 1976 2972
mp 380 381 2973
intro 2974
mp 326 378 2975
+ 316 0
= 2977 302
imp 2978 95
all 2979
imp 2980 95
+ 336 0
= 2982 328
imp 2983 95
all 2984
imp 2985 95
+ 328 8
= 342 2987
imp 2988 95
all 2989
imp 2990 95
imp 289 2991
imp 2986 2992
+ 720 0
= 2994 354
imp 2995 95
all 2996
imp 2997 95
+ 722 0
+ 354 8
= 2999 3000
imp 3001 95
all 3002
imp 3003 95
imp 109 3004
imp 2998 3005
all 3006
s 462
* 3008 274
+ 236 3009
+ 3010 0
= 3011 113
imp 3012 95
all 3013
imp 3014 95
+ 3010 20
+ 3016 0
= 3017 136
imp 3018 95
all 3019
imp 3020 95
imp 109 3021
imp 3015 3022
all 3023
all 3024
spec 145 373 298
spec 3025 311 3026
spec 3007 297 3027
spec 2993 276 3028
+ 315 0
= 3030 301
imp 3031 95
all 3032
imp 3033 95
= 28 57
imp 3035 95
all 3036
imp 3037 95
= 114 57
imp 3039 95
all 3040
imp 3041 95
+ 335 0
= 3043 8
imp 3044 95
all 3045
imp 3046 95
+ 57 8
= 2982 3048
imp 3049 95
all 3050
imp 3051 95
imp 3047 3052
imp 3042 3053
= 129 57
imp 3055 95
all 3056
imp 3057 95
= 135 3048
imp 3059 95
all 3060
imp 3061 95
imp 109 3062
imp 3058 3063
all 3064
+ 236 0
= 3066 113
imp 3067 95
all 3068
imp 3069 95
+ 236 20
+ 3071 0
= 3072 136
imp 3073 95
all 3074
imp 3075 95
imp 109 3076
imp 3070 3077
all 3078
all 3079
spec 145 8 298
spec 3080 57 3081
spec 3065 372 3082
spec 3054 310 3083
mp 3038 3084 298
+ 274 0
= 3086 274
imp 3087 95
all 3088
imp 3089 95
+ 314 0
= 3091 113
imp 3092 95
all 3093
imp 3094 95
+ 334 0
= 3096 128
imp 3097 95
all 3098
imp 3099 95
= 3086 8
imp 3101 95
all 3102
imp 3103 95
* 128 8
= 3043 3105
imp 3106 95
all 3107
imp 3108 95
imp 3104 3109
imp 3100 3110
+ 718 0
= 3112 236
imp 3113 95
all 3114
imp 3115 95
* 718 20
+ 3117 0
* 236 8
= 3118 3119
imp 3120 95
all 3121
imp 3122 95
imp 109 3123
imp 3116 3124
all 3125
+ 3008 0
= 3127 113
imp 3128 95
all 3129
imp 3130 95
* 3008 20
+ 3132 0
= 3133 149
imp 3134 95
all 3135
imp 3136 95
imp 109 3137
imp 3131 3138
all 3139
all 3140
spec 158 371 298
spec 3141 20 3142
spec 3126 274 3143
spec 3111 274 3144
mp 3095 3145 298
spec 98 274 298
mp 3090 3146 3147
mp 3034 3085 3148
mp 2981 3029 3149
mp 283 3150 298
mp 322 2976 3151
mp 309 313 3152
intro 3153
mp 284 300 3154
intro 3155
intro 3156
intro 3157
gen 3158
gen 3159
gen 3160
gen 3161
intro 3162
* 462 8
+ 3164 236
* 254 8
+ 3166 128
+ 3165 3167
= 3168 0
* 255 0
+ 3170 257
+ 462 254
* 3172 8
+ 236 128
+ 3173 3174
= 3175 0
+ 76 257
+ 149 3174
+ 149 0
= 3178 3179
refl 3177
law 3181
subst 3180 257 8 298 3182
+ 70 3174
= 3175 3184
refl 3171
law 3186
subst 3185 255 20 298 3187
subst 3176 3177 244 3183 3188
* 0 236
* 0 254
+ 113 128
+ 3191 3192
+ 3190 3193
= 0 3175
+ 3190 3191
+ 3196 3192
* 8 254
* 8 462
+ 3198 3199
+ 3200 0
+ 3199 0
+ 3198 3202
= 3201 3203
* 20 462
+ 3205 8
+ 3206 0
+ 3205 11
= 3207 3208
all 3209
spec 26 3190 298
spec 3210 3191 3211
spec 3204 3192 3212
+ 3196 257
+ 3200 3174
= 3215 3201
+ 0 236
= 3066 3217
spec 18 128 298
spec 3218 113 3219
refl 3214
law 3221
subst 3216 257 3192 3220 3222
+ 0 3174
= 3175 3224
= 3173 0
+ 236 254
* 3227 0
+ 254 462
* 3229 8
= 3230 0
+ 261 259
+ 3166 3164
= 3233 0
+ 3190 259
+ 3198 3164
+ 3198 0
= 3236 3237
* 462 0
* 0 462
= 3239 3240
spec 72 254 298
spec 3241 0 3242
refl 3235
law 3244
subst 3238 259 3191 3243 3245
+ 0 3164
= 3233 3247
= 259 3191
spec 72 236 298
spec 3249 0 3250
refl 3232
law 3252
subst 3248 261 3190 3251 3253
subst 3234 3235 3196 3246 3254
* 3229 0
+ 259 3239
= 3256 3257
+ 462 8
* 3259 0
+ 3239 65
= 3260 3261
all 3262
spec 86 236 298
spec 3263 254 3264
spec 3258 0 3265
subst 3231 3232 3196 3255 3266
= 3173 70
+ 462 0
+ 0 462
= 3269 3270
spec 18 254 298
spec 3271 236 3272
refl 3170
law 3274
subst 3268 255 3227 3273 3275
subst 3226 3228 3196 3267 3276
subst 3225 3170 3196 3277 3187
subst 3176 3214 3197 3223 3278
subst 3176 3197 3194 3213 3279
subst 3195 3171 3194 3280 3187
+ 3191 128
+ 3190 113
+ 3282 3283
+ 3199 236
+ 3198 128
+ 3285 3286
= 3287 0
+ 3190 3192
+ 3191 3289
+ 3199 3237
= 3291 3203
v n8
* 20 3293
+ 3294 11
+ 3294 0
+ 8 3296
= 3295 3297
all 3298
spec 37 3191 298
spec 3299 3190 3300
spec 3292 3192 3301
+ 128 3283
+ 3191 3303
+ 236 3286
+ 3199 3305
= 3306 3202
= 3305 0
+ 3190 257
+ 3198 3174
= 3310 3237
refl 3309
law 3312
subst 3311 257 3192 3220 3313
+ 236 3237
+ 3198 3066
= 3315 3316
+ 254 11
+ 254 0
+ 8 3319
= 3318 3320
all 3321
spec 37 128 298
spec 3322 3190 3323
spec 3317 113 3324
subst 3308 3309 3289 3314 3325
refl 3304
law 3327
subst 3307 3303 3289 3326 3328
+ 3285 0
+ 3199 3066
= 3330 3331
+ 3294 8
+ 3333 0
= 3334 3295
all 3335
spec 26 3191 298
spec 3336 128 3337
spec 3332 3283 3338
subst 3288 3304 3290 3329 3339
subst 3288 3290 3194 3302 3340
+ 3282 262
+ 3285 3167
= 3343 3330
+ 0 128
= 3167 3345
refl 262
law 3347
subst 3346 261 3190 3251 3348
refl 3342
law 3350
subst 3344 262 3283 3349 3351
+ 0 3167
= 3168 3353
= 3165 3217
refl 260
law 3356
subst 3355 259 3191 3243 3357
refl 263
law 3359
subst 3354 260 3282 3358 3360
subst 3169 3342 3284 3352 3361
subst 3169 3284 3194 3341 3362
subst 3169 3194 3171 3281 3363
subst 3169 3171 244 3189 3364
intro 3365
intro 3366
gen 3367
gen 3368
gen 3369
gen 3370
gen 3371
gen 3372
gen 3373
mp 273 3163 3374
intro 3375
+ 3119 128
* 254 3377
= 3378 0
* 237 0
+ 3380 239
* 254 236
* 3382 8
* 254 128
+ 3383 3384
= 3385 0
+ 76 239
+ 149 3384
= 3388 3179
refl 3387
law 3390
subst 3389 239 8 298 3391
+ 70 3384
= 3385 3393
refl 3381
law 3395
subst 3394 237 20 298 3396
subst 3386 3387 244 3392 3397
* 128 236
* 0 3399
* 113 236
+ 3400 3401
= 0 3385
+ 3400 239
* 236 254
* 8 3405
+ 3406 3384
+ 3406 0
= 3407 3408
spec 3249 113 3250
refl 3404
law 3411
subst 3409 239 3401 3410 3412
+ 0 3384
= 3385 3414
= 3383 0
* 3399 0
* 3405 8
= 3418 0
* 128 3190
* 236 3198
= 3421 0
* 0 128
* 3423 236
* 8 236
* 3425 0
* 8 261
= 3426 3427
spec 92 0 298
spec 91 128 3429
spec 3428 236 3430
* 241 236
* 3119 254
= 3433 3191
= 261 3190
spec 72 128 298
spec 3435 0 3436
refl 3432
law 3438
subst 3434 241 3423 3437 3439
= 0 3433
* 3119 0
* 236 65
= 3442 3443
* 3166 0
* 254 65
= 3445 3446
all 3447
spec 92 128 298
spec 3448 0 3449
spec 3444 236 3450
subst 3441 3432 3420 3451 3439
subst 3422 3432 3424 3440 3452
subst 3422 3424 3400 3431 3453
* 128 261
* 236 3166
= 3456 261
refl 3455
law 3458
subst 3457 261 3190 3251 3459
* 3405 0
* 236 259
= 3461 3462
spec 3448 236 3449
spec 3463 0 3464
subst 3419 3455 3420 3460 3465
subst 3419 3420 3400 3454 3466
= 3383 70
spec 3249 128 3250
refl 3380
law 3470
subst 3468 237 3399 3469 3471
subst 3416 3417 3400 3467 3472
subst 3415 3380 3400 3473 3396
subst 3386 3404 3402 3413 3474
subst 3403 3381 3402 3475 3396
+ 3423 113
* 236 3477
+ 3425 128
* 254 3479
= 3480 0
* 236 3423
+ 3482 239
* 254 3425
+ 3484 3384
= 3485 0
= 3485 3414
= 3484 0
* 0 237
* 8 3382
= 3490 65
refl 3489
law 3492
subst 3491 237 3399 3469 3493
* 3190 128
* 3198 0
* 8 259
= 3496 3497
spec 91 236 3429
spec 3498 128 3499
* 261 128
* 3166 236
= 3502 3190
refl 3501
law 3504
subst 3503 261 3190 3251 3505
= 0 3502
* 3164 0
* 462 65
= 3508 3509
all 3510
spec 92 236 298
spec 3511 0 3512
spec 3447 128 3513
subst 3507 3501 3482 3514 3505
subst 3488 3501 3495 3506 3515
subst 3488 3495 3489 3500 3516
subst 3488 3489 3400 3494 3517
refl 3483
law 3519
subst 3487 3482 3400 3518 3520
subst 3486 3404 3402 3413 3521
+ 3425 0
* 254 3523
+ 3484 259
= 3524 3525
* 462 11
+ 3164 3239
= 3527 3528
all 3529
spec 80 236 298
spec 3530 3423 3531
spec 3526 113 3532
subst 3481 3483 3402 3522 3533
= 3378 259
= 3377 3345
refl 242
law 3537
subst 3536 241 3423 3437 3538
refl 243
law 3540
subst 3535 242 3477 3539 3541
subst 3379 3478 3402 3534 3542
subst 3379 3402 3381 3476 3543
subst 3379 3381 244 3398 3544
intro 3545
intro 3546
gen 3547
gen 3548
gen 3549
gen 3550
gen 3551
gen 3552
mp 253 3376 3553
intro 3554
* 128 113
= 3556 0
* 8 20
* 20 113
= 3559 76
refl 3558
law 3561
subst 3560 20 0 298 3562
= 3556 2648
refl 228
law 3565
subst 3564 113 8 298 3566
subst 3557 3558 65 3563 3567
intro 3568
intro 3569
gen 3570
gen 3571
gen 3572
gen 3573
mp 235 3555 3574
intro 3575
+ 395 8
= 0 3577
= 3577 0
spec 6 0 298
= 3577 16
refl 222
law 3582
subst 3581 221 1 987 3583
subst 3579 5 0 3580 3584
subst 3578 222 0 3585 3583
subst 209 0 222 3586 298
intro 3587
gen 3588
gen 3589
gen 3590
mp 227 3576 3591
intro 3592
= 9 0
+ 0 57
spec 18 0 298
spec 17 57 3596
+ 8 57
= 0 3598
= 3598 0
s 2
s 963
= 3602 177
refl 3601
law 3604
subst 3603 2 0 1941 3605
addS 0 1
law 3607
subst 3600 3601 177 3606 3608
refl 3595
law 3610
subst 3599 3595 177 3609 3611
subst 3594 3595 218 3597 3612
gen 3613
mp 220 3593 3614
intro 3615
= 257 0
+ 8 20
+ 20 113
= 3619 28
refl 3618
law 3621
subst 3620 20 0 298 3622
+ 0 113
= 257 3624
refl 210
law 3626
subst 3625 113 8 298 3627
subst 3617 3618 11 3623 3628
intro 3629
intro 3630
gen 3631
gen 3632
gen 3633
gen 3634
mp 217 3616 3635
intro 3636
= 0 8
imp 3638 95
spec 199 0 298
spec 198 8 3640
imp 122 95
= 11 113
imp 3643 95
all 3644
imp 3645 95
imp 3642 3646
spec 190 8 298
spec 3647 0 3648
mp 184 3649 298
mp 188 3641 3650
imp 209 122
spec 111 8 298
spec 3652 0 3653
refl 0
law 3655
subst 3638 0 8 298 3656
mp 105 3654 3657
mp 109 298 3658
intro 3659
mp 3639 3651 3660
intro 3661
gen 3662
gen 3663
mp 207 3637 3664
intro 3665
+ 371 0
= 3667 20
imp 3668 95
all 3669
imp 3670 95
spec 182 0 298
mp 176 3672 298
spec 3093 0 298
+ 314 8
= 3675 0
= 0 113
= 0 134
refl 136
law 3679
subst 3678 136 20 298 3680
refl 20
law 3682
subst 3677 20 136 3681 3683
= 3675 129
= 0 20
refl 8
law 3687
subst 3686 8 177 298 3688
+ 57 3624
+ 113 177
+ 128 9
= 0 3692
= 3692 0
+ 113 218
+ 128 3048
= 3696 0
+ 57 114
+ 128 8
+ 57 3699
= 3700 218
= 129 3345
spec 18 113 298
spec 3702 0 3703
refl 3698
law 3705
subst 3701 114 3624 3704 3706
+ 128 218
+ 57 129
= 3708 3709
+ 236 11
+ 8 3066
= 3711 3712
all 3713
spec 37 113 298
spec 3714 57 3715
spec 3710 0 3716
subst 3697 3698 3690 3707 3717
= 3692 129
refl 3691
law 3720
subst 3719 177 218 3613 3721
subst 3694 3695 3690 3718 3722
subst 3693 3691 3690 3723 3721
+ 1212 0
+ 1213 8
= 3726 0
+ 1213 0
= 3728 3709
+ 3048 0
+ 57 11
= 3730 3731
all 3732
spec 26 57 298
spec 3733 113 3734
spec 3729 0 3735
subst 3727 3698 3690 3707 3736
= 3675 16
+ 113 57
spec 3702 57 3703
+ 128 57
= 0 3741
= 3741 0
s 1500
+ 128 1
s 3745
= 3746 177
refl 3744
law 3748
subst 3747 1500 113 1502 3749
addS 113 1
law 3751
subst 3743 3744 371 3750 3752
refl 3739
law 3754
subst 3742 3739 371 3753 3755
subst 1189 3739 1212 3740 3756
refl 3667
law 3758
subst 3738 371 1212 3757 3759
subst 3676 3725 3690 3737 3760
subst 3676 3690 3691 3724 3761
subst 3685 177 8 3689 3762
subst 3676 136 20 3684 3763
mp 3668 3674 3764
intro 3765
mp 3095 298 3766
intro 3767
gen 3768
mp 180 3673 3769
intro 3770
dne 3771
mp 3671 298 3772
intro 3773
= 113 114
subst 3638 0 1 298 3656
= 0 1500
refl 1897
law 3778
subst 3777 1897 20 1899 3779
subst 3775 1 0 3776 3780
subst 1872 28 8 298 3781
mp 40 298 3782
intro 3783
dne 3784
mp 3671 298 3785
intro 3786
mp 176 3774 3787
intro 3788
dne 3789
mp 3671 298 3790
intro 3791
gen 3792
mp 108 298 3793
intro 3794
dne 3795
intro 3796
intro 3797
gen 3798
gen 3799
mp 200 3666 3800
intro 3801
imp 196 95
= 11 160
imp 3804 95
all 3805
imp 3806 95
imp 3803 3807
all 3808
imp 190 3809
all 3810
imp 103 95
= 11 1
imp 3813 95
all 3814
imp 3815 95
imp 3812 3816
all 3817
ind 190
spec 103 0 298
mp 103 298 3820
intro 3821
dne 3822
intro 3823
gen 3824
mp 3818 3819 3825
= 28 371
imp 3827 95
all 3828
imp 3829 95
= 11 314
imp 3831 95
all 3832
imp 3833 95
spec 167 0 298
spec 166 20 3835
= 129 8
imp 3837 95
all 3838
imp 3839 95
imp 3840 95
= 11 128
imp 3842 95
all 3843
imp 3844 95
imp 3841 3845
spec 3846 0 298
= 3091 8
imp 3848 95
all 3849
imp 3850 95
= 3091 9
imp 3852 95
all 3853
imp 3854 95
imp 3840 3855
spec 167 20 298
spec 3856 0 3857
mp 122 3858 298
subst 3851 177 8 3689 3859
mp 3671 298 3860
intro 3861
mp 3642 3847 3862
mp 3646 3836 3863
subst 3834 177 8 3689 3864
mp 3830 298 3865
intro 3866
gen 3867
mp 180 3673 3868
intro 3869
dne 3870
mp 3807 298 3871
intro 3872
= 11 371
imp 3874 95
all 3875
imp 3876 95
spec 103 9 298
subst 3877 1 0 3776 3878
mp 3807 298 3879
intro 3880
mp 176 3873 3881
intro 3882
dne 3883
intro 3884
gen 3885
intro 3886
gen 3887
mp 3811 3826 3888
mp 191 3802 3889
intro 3890
= 177 1
imp 3892 95
= 9 177
imp 3894 95
all 3895
imp 3896 95
imp 3893 3897
imp 182 3898
all 3899
= 1 1
imp 3901 95
= 1 177
imp 3903 95
all 3904
imp 3905 95
imp 3902 3906
ind 182
refl 1
law 3909
mp 3901 298 3910
intro 3911
dne 3912
intro 3913
mp 3907 3908 3914
= 177 177
spec 3895 0 298
refl 177
law 3918
mp 3916 3917 3919
intro 3920
intro 3921
intro 3922
gen 3923
mp 3900 3915 3924
mp 183 3891 3925
intro 3926
nz 0
law 3928
+ 8 177
= 3930 963
+ 0 9
= 3932 2
= 9 1
imp 3933 3934
+ 0 160
= 3936 16
= 160 8
imp 3937 3938
all 3939
spec 49 177 298
spec 3940 1 3941
spec 3935 8 3942
+ 20 9
= 3944 0
+ 160 8
= 3946 0
= 0 1897
refl 963
law 3949
subst 3948 963 8 965 3950
subst 3947 8 963 3951 298
+ 57 16
= 0 3946
+ 1429 8
= 3955 0
+ 57 21
= 3957 218
= 28 45
spec 18 8 298
spec 3959 0 3960
refl 3731
law 3962
subst 3958 11 16 3961 3963
+ 1429 0
+ 57 28
= 3965 3966
spec 3733 8 3734
spec 3967 0 3968
subst 3956 3731 3953 3964 3969
= 3946 16
= 160 0
spec 3959 57 3960
+ 20 57
= 0 3974
= 3974 0
s 1897
= 3977 177
refl 3602
law 3979
subst 3978 963 8 965 3980
addS 8 1
law 3982
subst 3976 3602 9 3981 3983
refl 3598
law 3985
subst 3975 3598 9 3984 3986
subst 3972 3598 3048 3973 3987
refl 10
law 3989
subst 3971 9 3048 3988 3990
subst 3947 3730 3953 3970 3991
subst 3954 10 3953 3992 3990
+ 8 218
+ 20 3048
= 3995 0
+ 20 218
= 3997 3966
+ 113 11
+ 8 114
= 3999 4000
all 4001
spec 37 8 298
spec 4002 57 4003
spec 3998 0 4004
subst 3996 3731 3953 3964 4005
= 3944 28
refl 3930
law 4008
subst 4007 177 218 3613 4009
subst 3945 3994 3953 4006 4010
subst 3945 3953 10 3993 4011
subst 3945 10 963 3952 4012
mp 3931 3943 4013
mp 3892 3929 4014
mp 95 298 4015
intro 4016
gen 4017
mp 171 298 4018
intro 4019
dne 4020
intro 4021
gen 4022
mp 174 3927 4023
intro 4024
= 3667 160
imp 4026 95
all 4027
imp 4028 95
spec 4027 0 298
+ 371 8
= 4031 177
= 0 136
refl 28
law 4034
subst 4033 28 8 298 4035
subst 3686 8 28 4036 3688
= 4031 0
+ 57 45
s 28
s 136
= 0 4041
= 4041 0
+ 45 57
+ 8 113
+ 4045 57
= 4046 0
+ 0 1429
= 3994 3731
spec 37 0 298
spec 36 57 4050
spec 4049 20 4051
+ 0 3974
+ 8 3739
= 4054 11
= 114 3624
spec 18 20 298
spec 4056 57 4057
refl 4053
law 4059
subst 4055 3974 1429 4058 4060
+ 4045 0
= 4062 4000
spec 26 0 298
spec 25 20 4064
spec 4063 57 4065
subst 4047 4053 4048 4061 4066
subst 4047 4048 4039 4052 4067
s 45
= 0 4046
+ 45 1
s 4071
+ 4045 1
s 4073
= 4074 177
add0 45
law 4076
refl 4072
law 4078
subst 4075 4071 45 4077 4079
addS 45 1
law 4081
subst 4047 4072 4069 4080 4082
refl 4044
law 4084
subst 4070 4044 4069 4083 4085
= 4041 177
spec 4056 0 4057
refl 4040
law 4089
subst 4087 28 45 4088 4090
subst 4043 4069 4044 4086 4091
subst 4043 4044 4039 4068 4092
subst 4042 4040 4039 4093 4090
+ 1212 8
= 4095 0
+ 57 136
= 4097 218
refl 3966
law 4099
subst 4098 28 45 4088 4100
= 3725 3698
spec 3733 20 3734
spec 4102 0 4103
subst 4096 3966 4039 4101 4104
= 4031 16
= 371 0
= 0 3739
= 3739 0
= 3744 177
refl 3977
law 4111
subst 4110 1897 20 1899 4112
addS 20 1
law 4114
subst 4109 3977 160 4113 4115
refl 3974
law 4117
subst 4108 3974 160 4116 4118
subst 4107 3974 1429 4058 4119
refl 161
law 4121
subst 4106 160 1429 4120 4122
subst 4038 3965 4039 4105 4123
subst 4038 4039 4040 4094 4124
subst 4032 28 8 4037 4125
mp 162 4030 4126
intro 4127
mp 4029 298 4128
intro 4129
gen 4130
mp 108 298 4131
intro 4132
dne 4133
intro 4134
gen 4135
gen 4136
mp 168 4025 4137
intro 4138
+ 239 0
= 4140 147
imp 4141 95
all 4142
imp 4143 95
+ 3384 0
= 4145 239
imp 4146 95
all 4147
imp 4148 95
* 8 113
+ 4150 241
+ 239 4151
= 4152 147
spec 4147 4151 298
* 20 128
+ 4155 70
+ 3384 4156
= 4157 2648
+ 236 8
= 0 236
+ 254 20
= 0 4161
refl 4159
law 4163
subst 4162 4159 128 298 4164
refl 128
law 4166
subst 4160 128 4159 4165 4167
* 4161 8
+ 4155 4169
+ 3384 4170
* 4161 0
= 4171 4172
= 0 3699
refl 114
law 4175
subst 4174 114 20 298 4176
subst 3677 20 114 4177 3683
= 4171 0
+ 4150 3401
+ 3190 4180
+ 70 4181
* 4159 114
* 4161 3699
= 0 4184
= 4184 0
+ 8 236
* 4187 3624
+ 20 254
+ 8 128
* 4189 4190
= 4191 0
+ 70 4150
+ 3190 3401
+ 4193 4194
+ 3558 4155
* 128 254
+ 3198 4197
+ 4196 4198
= 4199 0
+ 4150 4194
+ 70 4201
+ 4155 4198
+ 3558 4203
+ 3558 0
= 4204 4205
+ 4155 3237
+ 4155 0
+ 3198 4208
= 4207 4209
+ 3401 11
+ 3401 0
+ 8 4212
= 4211 4213
all 4214
spec 37 4150 298
spec 4215 3190 4216
spec 4210 3401 4217
refl 4202
law 4219
subst 4206 4201 4181 4218 4220
+ 4196 0
+ 3558 4208
= 4222 4223
+ 3559 8
+ 4225 0
+ 3559 11
= 4226 4227
all 4228
spec 26 70 298
spec 4229 4150 4230
spec 4224 4194 4231
subst 4200 4202 4182 4221 4232
* 8 3624
* 236 3624
+ 4234 4235
* 20 4190
* 254 4190
+ 4237 4238
= 4239 0
+ 4193 4235
+ 4196 4238
= 4242 4222
= 4238 0
+ 261 239
+ 3166 3384
= 4246 0
+ 3190 239
+ 3198 3384
= 4249 3237
refl 4248
law 4251
subst 4250 239 3401 3410 4252
= 4246 3414
refl 4245
law 4255
subst 4254 261 3190 3251 4256
subst 4247 4248 4194 4253 4257
* 254 11
+ 3166 259
= 4259 4260
spec 3530 0 3531
spec 4261 113 4262
subst 4244 4245 4194 4258 4263
refl 4241
law 4265
subst 4243 4235 4194 4264 4266
+ 0 4238
= 4239 4268
= 4237 0
+ 65 4150
+ 75 4155
+ 0 4155
= 4272 4273
* 0 20
= 76 4275
spec 72 8 298
spec 4276 0 4277
refl 4271
law 4279
subst 4274 65 70 4278 4280
* 113 11
+ 149 2647
= 4282 4283
all 4284
spec 80 8 298
spec 4285 0 4286
spec 78 113 4287
subst 4270 4271 4193 4281 4288
refl 4236
law 4290
subst 4269 4234 4193 4289 4291
subst 4240 4241 4195 4267 4292
* 4189 0
+ 76 259
= 4294 4295
* 136 0
+ 2647 65
= 4297 4298
all 4299
spec 86 8 298
spec 4300 236 4301
spec 4296 3624 4302
subst 4192 4236 4195 4293 4303
subst 4192 4195 4182 4233 4304
* 4187 114
* 4189 3699
= 4307 4294
refl 4306
law 4309
subst 4308 114 3624 3704 4310
* 0 3699
= 4184 4312
+ 0 254
= 3319 4314
spec 18 236 298
spec 4315 8 4316
refl 4183
law 4318
subst 4313 4159 4187 4317 4319
subst 4186 4306 4188 4311 4320
subst 4186 4188 4182 4305 4321
subst 4185 4183 4182 4322 4319
+ 3190 4150
+ 70 4324
+ 3401 4325
+ 3198 4155
+ 3558 4327
+ 4197 4328
= 4329 0
+ 3401 4324
+ 70 4331
+ 4197 4327
+ 3558 4333
= 4334 4205
= 4333 0
+ 3401 4150
+ 3190 4337
+ 4197 4155
+ 3198 4339
= 4340 3237
+ 4197 0
+ 0 4197
= 4342 4343
spec 18 3401 298
spec 4344 4150 4345
refl 4338
law 4347
subst 4341 4337 4180 4346 4348
+ 4197 3237
+ 3198 4342
= 4350 4351
* 236 462
+ 4353 11
+ 4353 0
+ 8 4355
= 4354 4356
all 4357
spec 37 3401 298
spec 4358 3190 4359
spec 4352 4150 4360
subst 4336 4338 4181 4349 4361
refl 4332
law 4363
subst 4335 4331 4181 4362 4364
+ 4197 4205
+ 3558 4342
= 4366 4367
spec 4358 70 4359
spec 4368 4324 4369
subst 4330 4332 4182 4365 4370
* 4159 0
+ 4150 4372
+ 3401 4373
+ 4197 4170
= 4375 4342
= 4170 0
+ 70 3190
+ 4150 4378
+ 3558 3198
+ 4155 4380
= 4381 0
+ 4150 3190
+ 70 4383
+ 4155 3198
+ 3558 4385
= 4386 4205
= 4208 4273
spec 18 4150 298
spec 4388 3190 4389
refl 4384
law 4391
subst 4387 4383 4324 4390 4392
+ 4155 4205
= 4394 4223
spec 4215 70 4216
spec 4395 3190 4396
subst 4382 4384 4325 4393 4397
= 4170 4208
= 4169 0
* 4187 0
* 4189 8
= 4402 0
+ 65 261
+ 75 3166
= 4405 0
+ 70 261
+ 3558 3166
= 4408 4205
refl 4407
law 4410
subst 4409 261 3190 3251 4411
+ 0 3166
= 4405 4413
refl 4404
law 4415
subst 4414 65 70 4278 4416
subst 4406 4407 4378 4412 4417
spec 4296 0 4302
subst 4403 4404 4378 4418 4419
= 4169 70
refl 4372
law 4422
subst 4421 4159 4187 4317 4423
subst 4400 4401 4378 4420 4424
refl 4373
law 4426
subst 4399 4372 4378 4425 4427
subst 4377 4379 4325 4398 4428
refl 4374
law 4430
subst 4376 4373 4325 4429 4431
+ 0 4170
= 4171 4433
+ 239 4373
refl 4435
law 4436
subst 4434 239 3401 3410 4437
subst 4179 4374 4326 4432 4438
subst 4179 4326 4182 4371 4439
subst 4179 4182 4183 4323 4440
subst 4173 114 20 4178 4441
subst 4158 4159 128 4168 4442
mp 4153 4154 4443
intro 4444
mp 4149 298 4445
intro 4446
gen 4447
mp 117 298 4448
intro 4449
dne 4450
mp 4144 298 4451
intro 4452
gen 4453
mp 132 298 4454
intro 4455
dne 4456
intro 4457
intro 4458
gen 4459
gen 4460
gen 4461
gen 4462
mp 159 4139 4463
intro 4464
+ 236 113
+ 4466 0
= 4467 134
imp 4468 95
all 4469
imp 4470 95
+ 254 128
+ 4472 0
= 4473 4466
imp 4474 95
all 4475
imp 4476 95
+ 4466 11
= 4478 134
spec 4475 11 298
+ 4472 21
= 4481 3624
+ 4161 0
= 4481 4483
= 4481 0
+ 113 236
+ 8 4486
+ 0 4487
+ 4159 114
+ 4161 3699
= 0 4490
= 4490 0
+ 4187 3624
+ 4189 4190
= 4494 0
+ 0 4486
+ 8 4496
spec 4002 0 4003
spec 35 4486 4498
+ 236 3624
+ 8 4500
+ 254 4190
+ 20 4502
= 4503 28
= 4502 0
+ 0 4466
+ 8 4472
= 4507 11
spec 4315 113 4316
refl 4506
law 4510
subst 4508 4466 4486 4509 4511
+ 462 11
+ 8 3269
= 4513 4514
all 4515
spec 37 236 298
spec 4516 0 4517
spec 3321 113 4518
subst 4505 4506 4496 4512 4519
refl 4501
law 4521
subst 4504 4500 4496 4520 4522
+ 4189 0
+ 20 3319
= 4524 4525
+ 136 0
= 4527 3999
all 4528
spec 26 8 298
spec 4529 236 4530
spec 4526 3624 4531
subst 4495 4501 4497 4523 4532
subst 4495 4497 4488 4499 4533
+ 4187 114
+ 4189 3699
= 4536 4524
refl 4535
law 4538
subst 4537 114 3624 3704 4539
+ 0 3699
= 4490 4541
refl 4489
law 4543
subst 4542 4159 4187 4317 4544
subst 4492 4535 4493 4540 4545
subst 4492 4493 4488 4534 4546
subst 4491 4489 4488 4547 4544
+ 4486 16
+ 128 254
+ 4550 3618
= 4551 0
+ 0 4187
+ 113 4553
+ 8 4189
+ 128 4555
= 4556 0
+ 113 4187
+ 0 4558
+ 128 4189
+ 8 4560
= 4561 11
+ 128 28
+ 20 129
= 4563 4564
spec 3714 8 3715
spec 4565 236 4566
refl 4559
law 4568
subst 4562 4558 4487 4567 4569
+ 128 11
+ 8 129
= 4571 4572
spec 3714 0 3715
spec 4573 4187 4574
subst 4557 4559 4488 4570 4575
+ 236 16
+ 113 4577
+ 254 3618
+ 128 4579
= 4580 129
= 4579 0
+ 0 4159
+ 8 4161
= 4584 11
refl 4583
law 4586
subst 4585 4159 4187 4317 4587
spec 3321 8 4518
subst 4582 4583 4553 4588 4589
refl 4578
law 4591
subst 4581 4577 4553 4590 4592
+ 4550 0
+ 128 3319
= 4594 4595
+ 4159 0
= 4597 3711
all 4598
spec 26 113 298
spec 4599 236 4600
spec 4596 16 4601
subst 4552 4578 4554 4593 4602
subst 4552 4554 4488 4576 4603
+ 4486 11
+ 4550 21
= 4606 4594
refl 4605
law 4608
subst 4607 11 16 3961 4609
+ 0 21
= 4481 4611
refl 4478
law 4613
subst 4612 4466 4486 4509 4614
subst 4485 4605 4549 4610 4615
subst 4485 4549 4488 4604 4616
subst 4485 4488 4489 4548 4617
subst 4484 114 20 4178 4618
subst 4482 4159 128 4168 4619
mp 4479 4480 4620
intro 4621
mp 4477 298 4622
intro 4623
gen 4624
mp 117 298 4625
intro 4626
dne 4627
mp 4471 298 4628
intro 4629
gen 4630
mp 132 298 4631
intro 4632
dne 4633
intro 4634
intro 4635
gen 4636
gen 4637
gen 4638
gen 4639
mp 146 4465 4640
intro 4641
= 129 20
imp 4643 95
all 4644
imp 4645 95
= 4571 20
spec 3068 11 298
+ 236 21
= 4649 0
= 4649 16
= 0 128
= 0 3071
refl 3699
law 4654
subst 4653 3699 113 298 4655
refl 113
law 4657
subst 4652 113 3699 4656 4658
+ 0 4190
+ 3699 0
+ 3071 8
= 0 4662
= 4662 0
+ 4190 0
+ 20 236
+ 4666 8
= 4667 0
+ 8 3345
spec 35 128 4498
+ 20 4159
= 4671 28
spec 3218 0 3219
refl 4572
law 4674
subst 4672 129 3345 4673 4675
+ 4666 0
+ 20 3066
= 4677 4678
spec 4529 128 4530
spec 4679 0 4680
subst 4668 4572 4669 4676 4681
subst 4668 4669 4660 4670 4682
= 4662 16
spec 3218 8 3219
refl 4661
law 4686
subst 4684 3699 4190 4685 4687
subst 4664 4665 4660 4683 4688
subst 4663 4661 4660 4689 4687
+ 128 16
+ 236 3618
= 4692 0
+ 8 3071
= 4694 11
refl 4541
law 4696
subst 4695 3699 4190 4685 4697
spec 3322 0 3323
spec 3713 8 4699
subst 4693 4541 4660 4698 4700
= 4649 3066
refl 4571
law 4703
subst 4702 11 16 3961 4704
subst 4650 4691 4660 4701 4705
subst 4650 4660 4661 4690 4706
subst 4651 3699 113 4659 4707
subst 4650 114 20 4178 4708
mp 4647 4648 4709
intro 4710
mp 3070 298 4711
intro 4712
gen 4713
mp 117 298 4714
intro 4715
dne 4716
mp 4646 298 4717
intro 4718
gen 4719
mp 117 298 4720
intro 4721
dne 4722
intro 4723
intro 4724
gen 4725
gen 4726
gen 4727
mp 127 4642 4728
intro 4729
= 963 0
spec 107 1 298
= 1897 0
subst 4733 8 0 298 965
mp 4731 4732 4734
intro 4735
intro 4736
gen 4737
gen 4738
mp 112 4730 4739
intro 4740
spec 101 0 298
mp 6 4742 3580
intro 4743
gen 4744
mp 104 4741 4745
intro 4746
spec 96 1 298
mp 3 4748 1941
intro 4749
gen 4750
mp 99 4747 4751
intro 4752
* 75 177
* 8 177
* 20 4755
= 4754 4756
imp 90 4757
all 4758
* 65 1
* 8 51
= 4760 4761
ind 90
* 75 1
= 4764 0
= 1 0
* 8 1
* 20 1
= 4768 76
= 0 4767
mul0 0
law 4771
refl 51
law 4773
subst 4770 51 1 4772 4774
refl 4767
law 4776
subst 4769 1 51 4775 4777
= 0 4768
mul0 8
law 4780
subst 4779 4767 1 4781 4777
subst 4766 4767 4761 4778 4782
mul0 65
law 4784
subst 4765 1 4761 4783 4785
mp 4762 4763 4786
* 228 9
= 4788 0
+ 88 75
* 228 8
+ 4791 228
= 4792 0
+ 89 75
* 113 75
+ 4795 228
= 4796 0
+ 65 8
* 20 4798
+ 75 20
* 113 4800
= 4801 2647
* 20 9
= 0 4803
mulS 8 0
law 4805
refl 4755
law 4807
subst 4804 4755 4798 4806 4808
refl 4799
law 4810
subst 4802 4798 4755 4809 4811
= 0 4801
+ 75 0
* 113 4814
+ 4795 2647
= 4815 4816
* 128 11
+ 3105 241
= 4818 4819
all 4820
spec 80 20 298
spec 4821 65 4822
spec 4817 8 4823
subst 4813 4799 4794 4824 4811
subst 4797 4799 4756 4812 4825
+ 0 228
= 4792 4827
refl 4790
law 4829
subst 4828 88 89 298 4830
subst 4793 4794 4756 4826 4831
mulS 75 0
law 4833
subst 4789 4790 4756 4832 4834
intro 4835
gen 4836
mp 4759 4787 4837
gen 4838
gen 4839
mp 93 4753 4840
intro 4841
* 210 8
= 4843 0
* 0 21
* 8 210
= 4846 0
+ 4275 70
+ 4150 3558
= 4849 0
+ 76 70
+ 149 3558
= 4852 3179
spec 72 0 298
spec 71 8 4854
refl 4851
law 4856
subst 4853 70 65 4855 4857
+ 0 3558
= 4849 4859
spec 71 20 4854
refl 4848
law 4862
subst 4860 4275 76 4861 4863
subst 4850 4851 83 4858 4864
* 8 114
+ 4150 65
= 4866 4867
spec 80 0 298
spec 79 20 4869
spec 4868 8 4870
subst 4847 4848 83 4865 4871
* 210 0
* 0 210
= 4873 4874
spec 72 21 298
spec 4875 0 4876
subst 4844 4845 83 4872 4877
gen 4878
gen 4879
gen 4880
mp 87 4842 4881
intro 4882
* 20 3930
* 20 177
+ 75 4885
= 4884 4886
imp 78 4887
all 4888
* 8 2
+ 65 4767
= 4890 4891
ind 78
* 20 963
= 4894 0
= 75 0
+ 65 1
+ 75 1
= 4898 4814
refl 4897
law 4900
subst 4899 1 4767 4782 4901
= 0 4898
add0 65
law 4904
subst 4903 4897 65 4905 4901
subst 4896 4897 4891 4902 4906
= 4894 76
refl 4890
law 4909
subst 4908 2 0 1941 4910
subst 4895 65 4891 4907 4911
mp 4892 4893 4912
* 113 3944
= 4914 0
* 20 12
s 21
* 113 4917
= 4918 0
+ 74 20
* 113 21
+ 4921 113
= 4922 0
+ 77 20
+ 228 149
+ 4925 113
= 4926 0
+ 76 20
+ 75 4928
+ 149 113
+ 228 4930
+ 228 0
= 4931 4932
* 113 9
= 0 4934
mulS 20 0
law 4936
refl 4885
law 4938
subst 4935 4885 4928 4937 4939
refl 4929
law 4941
subst 4933 4928 4885 4940 4942
+ 4925 0
+ 228 3179
= 4944 4945
+ 3556 8
+ 4947 0
+ 3556 11
= 4948 4949
all 4950
spec 26 75 298
spec 4951 76 4952
spec 4946 20 4953
subst 4927 4929 4886 4943 4954
= 4922 3624
refl 4920
law 4957
subst 4956 74 77 298 4958
subst 4923 4924 4886 4955 4959
mulS 20 11
law 4961
subst 4919 4920 4886 4960 4962
= 4914 2647
addS 8 0
law 4965
refl 4884
law 4967
subst 4964 3930 12 4966 4968
subst 4915 4916 4886 4963 4969
intro 4970
gen 4971
mp 4889 4913 4972
gen 4973
gen 4974
mp 81 4883 4975
intro 4976
* 177 8
= 4755 4978
imp 71 4979
all 4980
= 51 54
ind 71
= 4767 0
= 0 394
refl 54
law 4986
subst 4985 54 1 1009 4987
subst 4984 1 54 4988 4772
mp 4982 4983 4989
= 4803 0
= 4800 0
+ 70 8
* 9 20
= 0 4994
spec 68 0 298
spec 67 8 4996
refl 4978
law 4998
subst 4995 4978 4993 4997 4999
= 4800 45
refl 4798
law 5002
subst 5001 65 70 298 5003
subst 4992 4993 4978 5000 5004
subst 4991 4798 4978 5005 4806
intro 5006
gen 5007
mp 4981 4990 5008
gen 5009
mp 73 4977 5010
intro 5011
* 9 177
+ 4755 177
= 5013 5014
imp 67 5015
all 5016
* 177 1
+ 51 1
= 5018 5019
ind 67
* 9 1
= 5022 0
+ 4767 1
= 0 5024
add0 51
law 5026
refl 5019
law 5028
subst 5025 5019 51 5027 5029
subst 4766 51 5019 5030 4775
mul0 177
law 5032
subst 5023 1 5019 5031 5033
mp 5020 5021 5034
* 160 9
= 5036 0
+ 64 9
* 160 8
+ 5039 160
= 5040 0
+ 66 9
+ 75 8
+ 5043 160
= 5044 0
+ 66 8
s 5046
+ 5043 20
s 5048
= 5049 0
+ 4798 0
s 5051
+ 4800 8
s 5053
= 5054 0
+ 4798 177
+ 4800 9
= 5057 3932
refl 5056
law 5059
subst 5058 4798 4755 4809 5060
= 0 5057
addS 4798 0
law 5063
subst 5062 5056 5052 5064 5060
subst 5055 5056 5014 5061 5065
= 5049 177
+ 5043 0
+ 4814 8
= 5068 5069
+ 228 8
+ 5071 0
+ 4932 8
= 5072 5073
all 5074
spec 32 65 298
spec 5075 0 5076
spec 5070 8 5077
refl 5047
law 5079
subst 5067 5046 5051 5078 5080
subst 5050 5052 5014 5066 5081
addS 66 8
law 5083
subst 5045 5047 5014 5082 5084
= 5040 3936
refl 5038
law 5087
subst 5086 64 66 298 5088
subst 5041 5042 5014 5085 5089
mulS 9 0
law 5091
subst 5037 5038 5014 5090 5092
intro 5093
gen 5094
mp 5017 5035 5095
gen 5096
mp 69 5012 5097
intro 5098
* 57 177
= 5100 177
imp 62 5101
all 5102
* 57 1
= 5104 1
ind 62
mul0 57
law 5107
mp 5105 5106 5108
* 57 9
= 5110 0
+ 384 57
= 5112 0
s 1381
+ 384 1
s 5115
= 5116 0
s 61
s 384
= 5119 177
refl 5118
law 5121
subst 5120 61 0 298 5122
= 5116 177
add0 61
law 5125
refl 5114
law 5127
subst 5124 1381 61 5126 5128
subst 5117 5118 177 5123 5129
addS 61 1
law 5131
subst 5113 5114 177 5130 5132
mulS 57 0
law 5134
subst 5111 1153 177 5133 5135
intro 5136
gen 5137
mp 5103 5109 5138
mp 63 5099 5139
intro 5140
* 8 57
= 5142 0
+ 51 0
+ 4767 8
= 5145 0
= 5145 16
refl 5144
law 5148
subst 5147 51 1 4772 5149
subst 5146 5 0 3580 5150
mulS 0 1
law 5152
subst 5143 5144 0 5151 5153
gen 5154
mp 60 5141 5155
intro 5156
* 1 177
= 5158 1
imp 55 5159
all 5160
* 1 1
= 5162 1
ind 55
mul0 1
law 5165
mp 5163 5164 5166
* 1 9
= 5168 0
+ 394 1
= 5170 0
add0 54
law 5172
subst 5171 54 1 298 5173
mulS 1 0
law 5175
subst 5169 645 1 5174 5176
intro 5177
gen 5178
mp 5161 5167 5179
mp 56 5157 5180
intro 5181
gen 4772
mp 53 5182 5183
intro 5184
= 114 28
= 113 20
imp 5186 5187
= 129 11
imp 5189 945
all 5190
spec 43 20 298
spec 5191 8 5192
spec 5188 0 5193
= 136 0
= 4045 0
spec 17 8 3596
subst 5196 16 11 5197 298
subst 5195 45 11 5198 4088
mp 39 5194 5199
intro 5200
gen 5201
gen 5202
gen 5203
mp 50 5185 5204
intro 5205
+ 20 177
= 5207 3930
imp 5208 40
imp 41 5209
all 5210
= 963 2
imp 5212 105
ind 41
subst 4733 2 0 1941 298
subst 209 963 0 5215 3951
intro 5216
mp 5213 5214 5217
= 4040 12
inj 28 11
law 5220
+ 113 9
= 5222 0
subst 5223 3930 12 4966 298
= 0 5222
addS 20 0
law 5226
refl 5207
law 5228
subst 5225 5207 4040 5227 5229
subst 4043 5207 12 5224 5230
mp 5219 5221 5231
mp 39 298 5232
intro 5233
intro 5234
gen 5235
mp 5211 5218 5236
gen 5237
gen 5238
mp 44 5206 5239
intro 5240
+ 113 21
= 5242 0
+ 210 8
= 5244 0
+ 3618 0
+ 3619 0
+ 20 114
= 5247 5248
spec 4529 20 4530
spec 5249 0 5250
= 5244 16
spec 4056 8 4057
refl 22
law 5254
subst 5252 21 3618 5253 5255
subst 5245 5246 34 5251 5256
= 0 5244
+ 210 0
+ 113 28
= 5259 5260
= 4661 4571
all 5262
spec 26 20 298
spec 5263 8 5264
spec 5261 0 5265
subst 5258 22 23 5266 5255
subst 5243 22 34 5257 5267
gen 5268
gen 5269
gen 5270
mp 38 5241 5271
intro 5272
+ 20 16
+ 136 20
= 0 5275
spec 5263 0 5264
spec 4528 8 5277
refl 29
law 5279
subst 5276 29 5274 5278 5280
= 5242 114
refl 23
law 5283
subst 5282 11 16 3961 5284
subst 5243 5274 29 5281 5285
subst 5245 23 29 5286 5266
gen 5287
gen 5288
gen 5289
mp 33 5273 5290
intro 5291
+ 21 177
+ 20 3930
= 5293 5294
imp 24 5295
all 5296
+ 11 1
+ 8 2
= 5298 5299
ind 24
+ 21 1
= 5302 0
= 21 28
= 0 963
refl 2
law 5306
subst 5305 2 0 1941 5307
refl 11
law 5309
subst 5304 0 2 5308 5310
add0 11
law 5312
subst 5303 11 5299 5311 5313
mp 5300 5301 5314
+ 210 9
= 5316 0
s 22
s 5244
= 5319 0
s 23
s 5242
= 5322 0
+ 20 12
+ 113 4917
= 5325 114
= 0 3944
subst 5327 3930 12 4966 4009
refl 5324
law 5329
subst 5326 12 3930 5328 5330
= 0 5325
addS 20 11
law 5333
subst 5332 5324 5321 5334 5330
subst 5323 5324 5294 5331 5335
= 5319 177
refl 5318
law 5338
subst 5337 22 23 298 5339
subst 5320 5321 5294 5336 5340
addS 21 0
law 5342
subst 5317 5318 5294 5341 5343
intro 5344
gen 5345
mp 5297 5315 5346
gen 5347
gen 5348
mp 27 5292 5349
intro 5350
+ 177 8
= 3930 5352
imp 17 5353
all 5354
= 2 5
ind 17
= 0 957
refl 5
law 5359
subst 5358 5 0 3580 5360
subst 4731 0 5 5361 1941
mp 5356 5357 5362
= 4917 0
s 16
+ 9 20
= 0 5366
spec 14 0 298
spec 13 8 5368
refl 5352
law 5370
subst 5367 5352 5365 5369 5371
= 4917 177
refl 12
law 5374
subst 5373 11 16 298 5375
subst 5364 5365 5352 5372 5376
subst 3945 12 5352 5377 4966
intro 5378
gen 5379
mp 5355 5363 5380
gen 5381
mp 19 5351 5382
intro 5383
+ 9 177
s 3930
= 5385 5386
imp 13 5387
all 5388
+ 177 1
= 5390 3601
ind 13
+ 9 1
= 5393 0
subst 3894 0 2 5308 3919
add0 177
law 5396
subst 5394 177 3601 5395 5397
mp 5391 5392 5398
+ 160 9
= 5400 0
s 10
s 3946
= 5403 0
s 12
s 4917
= 5406 177
refl 5405
law 5408
subst 5407 12 3930 5328 5409
= 5403 177
refl 5402
law 5412
subst 5411 10 12 298 5413
subst 5404 5405 5386 5410 5414
addS 9 0
law 5416
subst 5401 5402 5386 5415 5417
intro 5418
gen 5419
mp 5389 5399 5420
gen 5421
mp 15 5384 5422
intro 5423
+ 1 177
= 5425 177
imp 6 5426
all 5427
ind 6
mp 742 5429 971
+ 1 9
= 5431 0
s 5
s 957
= 5434 177
refl 5433
law 5436
subst 5435 5 0 298 5437
addS 1 0
law 5439
subst 5432 5433 177 5438 5440
intro 5441
gen 5442
mp 5428 5430 5443
mp 7 5424 5444
intro 5445
gen 1941
mp 4 5446 5447"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, (((n3 + n4) = (Nat.succ 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + n2)) + n4) = (((Nat.succ (Nat.succ 0)) * n1) + n3)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → ((∃ n4 : Nat, ((n3 + n4) = (Nat.succ 0))) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (∃ n4 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + n2)) + n4) = (((Nat.succ (Nat.succ 0)) * n1) + n3)))))))))) :=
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
