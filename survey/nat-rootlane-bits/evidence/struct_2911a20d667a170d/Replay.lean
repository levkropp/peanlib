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
s 4
+ 10 1
v n1
* 4 12
s 13
= 11 14
imp 15 6
all 16
imp 17 6
* 1 14
+ 19 4
= 0 20
imp 21 6
all 22
imp 23 6
imp 24 6
imp 18 25
imp 26 6
s 0
+ 28 1
= 29 3
imp 30 6
all 31
imp 32 6
s 12
+ 34 1
v n3
* 28 36
s 37
= 35 38
imp 39 6
all 40
imp 41 6
v n4
* 1 38
+ 44 12
= 43 45
imp 46 6
all 47
imp 48 6
imp 49 6
imp 42 50
imp 51 6
* 12 10
s 53
+ 54 1
s 28
* 56 36
s 57
= 55 58
imp 59 6
all 60
imp 61 6
* 1 58
+ 63 53
= 43 64
imp 65 6
all 66
imp 67 6
imp 68 6
imp 62 69
imp 70 6
imp 52 71
imp 33 72
all 73
all 74
v n5
s 76
+ 77 1
= 78 14
imp 79 6
all 80
imp 81 6
+ 19 76
= 0 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 82 88
imp 89 6
imp 90 6
imp 75 91
imp 92 6
imp 93 6
imp 27 94
imp 95 6
imp 96 6
all 97
imp 98 6
imp 99 6
all 100
imp 101 6
= 0 3
= 12 3
imp 103 104
+ 4 1
= 106 36
imp 107 6
all 108
imp 109 6
= 35 43
imp 111 6
all 112
imp 113 6
* 36 0
+ 115 1
* 10 43
+ 117 76
= 116 118
imp 119 6
imp 114 120
imp 121 6
imp 122 6
all 123
imp 124 6
imp 110 125
imp 126 6
imp 105 127
imp 128 6
= 10 3
= 1 12
imp 130 131
= 106 10
imp 133 6
all 134
imp 135 6
= 35 10
imp 137 6
all 138
imp 139 6
* 10 1
+ 141 12
= 142 0
imp 143 6
all 144
imp 145 6
imp 146 6
imp 140 147
imp 148 6
imp 136 149
imp 150 6
imp 132 151
imp 152 6
= 1 43
imp 153 154
imp 129 155
imp 102 156
all 157
all 158
all 159
imp 9 160
all 161
all 162"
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
s 17
+ 145 1
= 146 6
imp 147 80
all 148
imp 149 80
imp 94 150
all 151
all 152
= 7 5
imp 154 80
all 155
imp 156 80
imp 157 80
all 158
= 146 5
imp 160 80
all 161
imp 162 80
imp 90 80
imp 163 164
all 165
all 166
= 1 0
imp 168 80
s 1
= 5 170
imp 171 80
all 172
imp 173 80
imp 169 174
all 175
imp 94 80
= 8 17
imp 178 80
all 179
imp 180 80
imp 177 181
all 182
all 183
imp 164 163
imp 94 185
all 186
all 187
imp 181 90
imp 94 189
all 190
all 191
+ 51 1
= 193 5
imp 194 80
all 195
imp 196 80
imp 197 174
all 198
= 7 17
imp 200 80
all 201
imp 202 80
imp 177 203
all 204
all 205
s 113
+ 207 1
v n5
s 209
= 208 210
imp 211 80
all 212
imp 213 80
* 207 5
+ 215 98
= 216 209
* 207 1
+ 218 17
= 219 209
imp 220 181
imp 217 221
imp 214 222
all 223
all 224
all 225
all 226
all 227
all 228
s 98
+ 230 1
= 231 209
imp 232 80
all 233
imp 234 80
* 113 98
+ 236 17
= 237 209
imp 238 80
imp 235 239
imp 240 80
= 7 209
imp 242 80
all 243
imp 244 80
* 113 5
+ 246 1
= 247 209
imp 248 80
imp 245 249
imp 250 80
= 98 5
= 17 1
imp 253 80
imp 252 254
imp 255 80
imp 251 256
imp 241 257
all 258
all 259
all 260
all 261
all 262
all 263
= 17 0
= 5 0
imp 265 266
= 193 98
imp 268 80
all 269
imp 270 80
= 7 113
imp 272 80
all 273
imp 274 80
* 98 17
+ 276 1
= 277 113
imp 278 80
imp 275 279
imp 280 80
imp 281 80
all 282
imp 283 80
imp 271 284
imp 285 80
imp 267 286
imp 287 80
imp 265 168
+ 134 1
= 290 113
imp 291 80
imp 275 292
imp 293 80
imp 294 80
all 295
imp 296 80
imp 271 297
imp 298 80
imp 289 299
imp 300 80
imp 301 90
imp 288 302
all 303
all 304
all 305
all 306
= 7 98
imp 308 80
all 309
imp 310 80
+ 66 1
= 312 98
imp 313 80
imp 311 314
imp 315 80
imp 316 288
all 317
all 318
all 319
all 320
= 193 6
imp 322 80
all 323
imp 324 80
all 325
= 51 0
imp 327 168
= 193 51
imp 329 80
all 330
imp 331 80
= 7 51
imp 333 80
all 334
imp 335 80
* 51 5
+ 337 1
= 338 17
imp 339 80
imp 336 340
imp 341 80
imp 342 80
all 343
imp 344 80
imp 332 345
imp 346 80
imp 328 347
imp 348 80
= 1 5
imp 349 350
all 351
all 352
= 146 230
imp 354 80
all 355
imp 356 80
* 230 1
+ 358 17
= 359 113
imp 360 80
all 361
imp 362 80
imp 363 80
imp 357 364
imp 365 80
= 7 230
imp 367 80
all 368
imp 369 80
+ 358 5
= 371 113
imp 372 80
all 373
imp 374 80
imp 375 80
imp 370 376
imp 377 80
imp 378 90
imp 366 379
all 380
all 381
all 382
all 383
* 145 98
s 385
= 7 386
imp 387 80
all 388
imp 389 80
* 1 386
+ 391 5
= 113 392
imp 393 80
all 394
imp 395 80
imp 396 80
imp 390 397
imp 398 80
* 386 1
+ 400 5
= 401 113
imp 402 80
all 403
imp 404 80
imp 405 80
imp 390 406
imp 407 80
imp 399 408
all 409
all 410
all 411
all 412
* 230 113
s 414
= 146 415
imp 416 80
all 417
imp 418 80
* 1 415
+ 420 17
= 209 421
imp 422 80
all 423
imp 424 80
imp 425 80
imp 419 426
imp 427 80
= 7 415
imp 429 80
all 430
imp 431 80
+ 420 5
= 209 433
imp 434 80
all 435
imp 436 80
imp 437 80
imp 432 438
imp 439 80
imp 440 90
imp 428 441
all 442
all 443
all 444
all 445
all 446
s 51
+ 448 1
s 337
= 449 450
imp 451 80
all 452
imp 453 80
* 1 450
+ 455 51
= 17 456
imp 457 80
all 458
imp 459 80
imp 460 80
imp 454 461
imp 462 80
= 146 0
imp 464 80
all 465
imp 466 80
v n6
* 5 468
s 469
+ 470 1
s 145
* 472 98
s 473
= 471 474
imp 475 80
all 476
imp 477 80
* 1 474
+ 479 469
= 113 480
imp 481 80
all 482
imp 483 80
imp 484 80
imp 478 485
imp 486 80
imp 399 487
imp 467 488
all 489
all 490
= 231 450
imp 492 80
all 493
imp 494 80
+ 455 98
= 17 496
imp 497 80
all 498
imp 499 80
imp 500 80
imp 495 501
imp 502 80
imp 503 80
imp 491 504
imp 505 80
imp 506 80
imp 463 507
imp 508 80
imp 509 80
all 510
imp 511 80
imp 512 80
all 513
imp 514 80
= 1 51
imp 515 516
all 517
all 518
= 5 98
imp 265 520
= 146 98
imp 522 80
all 523
imp 524 80
* 98 1
+ 526 17
= 527 113
imp 528 80
all 529
imp 530 80
imp 531 80
imp 525 532
imp 533 80
imp 271 534
imp 535 80
imp 521 536
imp 537 80
= 1 98
imp 265 539
+ 526 5
= 541 113
imp 542 80
all 543
imp 544 80
imp 545 80
imp 311 546
imp 547 80
imp 271 548
imp 549 80
imp 540 550
imp 551 80
imp 552 90
imp 538 553
all 554
all 555
all 556
all 557
imp 316 552
all 559
all 560
all 561
all 562
= 448 0
* 448 98
+ 565 113
= 1 566
imp 564 567
= 193 448
imp 569 80
all 570
imp 571 80
= 7 448
imp 573 80
all 574
imp 575 80
* 448 1
+ 577 5
* 448 113
+ 579 209
= 578 580
imp 581 80
all 582
imp 583 80
imp 584 80
imp 576 585
imp 586 80
imp 572 587
imp 588 80
imp 568 589
imp 590 80
= 113 566
imp 564 592
+ 210 1
= 594 448
imp 595 80
all 596
imp 597 80
+ 577 209
= 599 580
imp 600 80
all 601
imp 602 80
imp 603 80
imp 598 604
imp 605 80
imp 572 606
imp 607 80
imp 593 608
imp 609 80
= 5 580
imp 564 611
= 146 448
imp 613 80
all 614
imp 615 80
+ 577 17
* 448 209
+ 618 468
= 617 619
imp 620 80
all 621
imp 622 80
imp 623 80
imp 616 624
imp 625 80
imp 572 626
imp 627 80
imp 612 628
imp 629 80
= 1 580
imp 564 631
= 578 619
imp 633 80
all 634
imp 635 80
imp 636 80
imp 576 637
imp 638 80
imp 572 639
imp 640 80
imp 632 641
imp 642 80
imp 643 90
imp 630 644
= 5 619
imp 564 646
* 448 468
v n7
+ 648 649
= 617 650
imp 651 80
all 652
imp 653 80
imp 654 80
imp 616 655
imp 656 80
imp 572 657
imp 658 80
imp 647 659
imp 660 80
= 1 619
imp 564 662
= 578 650
imp 664 80
all 665
imp 666 80
imp 667 80
imp 576 668
imp 669 80
imp 572 670
imp 671 80
imp 663 672
imp 673 80
imp 674 90
imp 661 675
all 676
= 5 650
imp 265 678
* 448 649
v n8
+ 680 681
= 527 682
imp 683 80
all 684
imp 685 80
imp 686 80
imp 525 687
imp 688 80
imp 271 689
imp 690 80
imp 679 691
imp 692 80
= 1 650
imp 265 694
= 541 682
imp 696 80
all 697
imp 698 80
imp 699 80
imp 311 700
imp 701 80
imp 271 702
imp 703 80
imp 695 704
imp 705 80
imp 706 90
imp 693 707
all 708
all 709
hyp
spec 557 566 711
spec 710 448 712
spec 677 1 713
spec 645 113 714
mp 591 715 711
= 566 566
imp 717 80
imp 598 718
imp 719 80
+ 579 1
= 721 580
imp 722 80
imp 576 723
imp 724 80
imp 725 643
* 448 5
+ 727 1
= 728 619
imp 729 80
imp 576 730
imp 731 80
imp 732 674
all 733
= 312 650
imp 735 80
imp 311 736
imp 737 80
imp 738 706
all 739
all 740
spec 562 566 711
spec 741 448 742
spec 734 98 743
spec 726 113 744
+ 209 1
= 746 51
imp 747 80
all 748
imp 749 80
+ 468 1
= 751 5
imp 752 80
all 753
imp 754 80
s 468
+ 756 1
= 757 6
imp 758 80
all 759
imp 760 80
imp 755 761
spec 152 113 711
spec 762 51 763
mp 750 764 711
mp 598 711 765
refl 566
law 767
mp 717 766 768
intro 769
mp 720 745 770
mp 610 716 771
intro 772
imp 564 90
= 617 5
imp 775 80
all 776
imp 777 80
imp 778 80
imp 616 779
imp 780 80
imp 572 781
imp 782 80
imp 774 783
imp 784 80
imp 327 266
* 51 17
+ 787 1
= 788 580
imp 789 80
imp 336 790
imp 791 80
imp 792 80
all 793
imp 794 80
imp 332 795
imp 796 80
imp 786 797
imp 798 80
= 338 619
imp 800 80
imp 336 801
imp 802 80
imp 803 80
all 804
imp 805 80
imp 332 806
imp 807 80
imp 328 808
imp 809 80
imp 810 631
spec 352 566 711
spec 811 5 812
imp 168 265
* 5 98
+ 815 1
= 816 619
imp 817 80
imp 203 818
imp 819 80
imp 820 80
all 821
imp 822 80
imp 197 823
imp 824 80
imp 814 825
imp 826 80
* 5 448
s 828
+ 829 1
= 830 474
imp 831 80
all 832
imp 833 80
+ 479 828
= 113 835
imp 836 80
all 837
imp 838 80
imp 839 80
imp 834 840
imp 841 80
imp 399 842
imp 467 843
all 844
all 845
= 594 450
imp 847 80
all 848
imp 849 80
+ 455 209
= 17 851
imp 852 80
all 853
imp 854 80
imp 855 80
imp 850 856
imp 857 80
imp 858 80
imp 846 859
imp 860 80
imp 861 80
imp 463 862
imp 863 80
imp 864 80
all 865
imp 866 80
imp 867 80
all 868
imp 869 80
imp 846 504
imp 871 80
imp 872 80
imp 463 873
imp 874 80
imp 875 80
all 876
imp 877 80
imp 878 80
all 879
imp 880 80
imp 881 516
spec 518 448 711
spec 882 17 883
mp 870 884 711
subst 827 17 51 885 711
mp 799 813 886
subst 785 5 566 887 711
mp 591 773 888
intro 889
intro 890
intro 891
gen 892
gen 893
gen 894
intro 895
gen 896
gen 897
intro 898
= 0 17
= 0 1
imp 901 80
imp 197 902
spec 166 0 711
spec 903 17 904
= 193 145
imp 906 80
all 907
imp 908 80
imp 163 197
imp 909 910
= 193 17
imp 912 80
all 913
imp 914 80
imp 94 197
imp 915 916
all 917
spec 111 51 711
spec 918 170 919
spec 911 17 920
imp 88 325
spec 152 0 711
spec 922 1 923
spec 88 1 711
mp 88 924 925
mp 325 921 926
mp 311 711 711
intro 928
intro 929
mp 315 711 930
intro 931
dne 932
mp 311 927 933
mp 271 905 934
refl 17
law 936
subst 539 17 0 711 937
mp 900 935 938
intro 939
dne 940
intro 941
mp 540 711 942
mp 311 711 933
spec 543 5 711
mp 313 711 711
intro 946
intro 947
mp 315 711 948
intro 949
dne 950
mp 313 945 951
intro 952
mp 545 944 953
intro 954
intro 955
mp 549 943 956
intro 957
intro 958
gen 959
gen 960
gen 961
gen 962
mp 563 899 963
intro 964
imp 265 80
= 231 113
imp 967 80
all 968
imp 969 80
imp 970 529
imp 971 80
= 146 113
imp 973 80
all 974
imp 975 80
* 113 1
+ 977 17
= 978 209
imp 979 80
all 980
imp 981 80
imp 982 80
imp 976 983
imp 984 80
= 98 17
imp 235 980
imp 987 80
imp 986 80
imp 90 989
= 208 209
imp 991 80
all 992
imp 993 80
+ 246 98
= 995 209
imp 996 80
imp 994 997
imp 998 80
= 594 468
imp 1000 80
all 1001
imp 1002 80
* 209 17
+ 1004 113
= 1005 468
imp 1006 80
imp 1003 1007
imp 1008 80
= 7 468
imp 1010 80
all 1011
imp 1012 80
* 209 5
+ 1014 1
= 1015 468
imp 1016 80
imp 1013 1017
imp 1018 80
= 113 1
imp 1020 80
imp 37 1021
imp 1022 80
imp 1019 1023
imp 1009 1024
= 757 649
imp 1026 80
all 1027
imp 1028 80
* 468 98
+ 1030 209
= 1031 649
imp 1032 80
imp 1029 1033
imp 1034 80
= 7 649
imp 1036 80
all 1037
imp 1038 80
* 468 5
+ 1040 1
= 1041 649
imp 1042 80
imp 1039 1043
imp 1044 80
= 209 1
imp 1046 80
imp 252 1047
imp 1048 80
imp 1045 1049
imp 1035 1050
all 1051
= 231 681
imp 1053 80
all 1054
imp 1055 80
* 649 113
+ 1057 17
= 1058 681
imp 1059 80
imp 1056 1060
imp 1061 80
= 7 681
imp 1063 80
all 1064
imp 1065 80
* 649 5
+ 1067 1
= 1068 681
imp 1069 80
imp 1066 1070
imp 1071 80
= 113 5
imp 1073 254
imp 1074 80
imp 1072 1075
imp 1062 1076
all 1077
all 1078
v n9
= 231 1080
imp 1081 80
all 1082
imp 1083 80
* 681 98
+ 1085 17
= 1086 1080
imp 1087 80
imp 1084 1088
imp 1089 80
= 7 1080
imp 1091 80
all 1092
imp 1093 80
* 681 5
+ 1095 1
= 1096 1080
imp 1097 80
imp 1094 1098
imp 1099 80
imp 1100 256
imp 1090 1101
all 1102
all 1103
all 1104
v n10
= 237 1106
imp 1107 80
imp 235 1108
imp 1109 80
= 247 1106
imp 1111 80
imp 245 1112
imp 1113 80
imp 1114 256
imp 1110 1115
all 1116
all 1117
all 1118
all 1119
spec 263 209 711
spec 1120 113 1121
spec 1105 5 1122
spec 1079 98 1123
spec 1052 1 1124
spec 1025 17 1125
mp 999 1126 711
mp 988 1127 711
mp 986 711 711
intro 1129
intro 1130
mp 990 1128 1131
intro 1132
dne 1133
intro 1134
mp 235 711 711
mp 979 1136 711
intro 1137
mp 988 1135 1138
mp 986 711 1139
intro 1140
gen 1141
mp 981 711 1142
intro 1143
dne 1144
intro 1145
mp 982 711 711
intro 1147
intro 1148
mp 984 711 1149
intro 1150
dne 1151
mp 982 1146 1152
intro 1153
mp 976 711 711
intro 1155
intro 1156
mp 984 711 1157
intro 1158
dne 1159
mp 976 1154 1160
intro 1161
= 193 113
imp 1163 80
all 1164
imp 1165 80
= 98 0
= 5 113
imp 1167 1168
imp 1166 985
imp 1170 80
imp 1169 1171
mp 1170 711 711
intro 1173
intro 1174
mp 1172 711 1175
intro 1176
dne 1177
= 0 98
imp 1179 80
= 2 113
imp 1181 80
all 1182
imp 1183 80
imp 902 197
imp 88 1185
spec 187 0 711
spec 1186 98 1187
spec 88 98 711
mp 1184 1188 1189
refl 0
law 1191
subst 168 0 98 711 1192
mp 1167 711 1193
intro 1194
mp 1180 1190 1195
mp 1166 1178 1196
mp 985 1162 1197
intro 1198
mp 970 711 711
mp 528 1200 711
intro 1201
mp 972 1199 1202
mp 37 711 1203
intro 1204
gen 1205
mp 530 711 1206
intro 1207
dne 1208
intro 1209
mp 531 711 711
intro 1211
intro 1212
mp 533 711 1213
intro 1214
dne 1215
mp 531 1210 1216
intro 1217
mp 525 711 711
intro 1219
intro 1220
mp 533 711 1221
intro 1222
dne 1223
mp 525 1218 1224
intro 1225
mp 535 711 711
intro 1227
intro 1228
mp 537 711 1229
intro 1230
dne 1231
imp 900 80
= 2 98
imp 1234 80
all 1235
imp 1236 80
spec 1186 17 1187
spec 88 17 711
mp 1237 1238 1239
subst 168 0 17 711 1192
mp 265 711 1241
intro 1242
mp 1233 1240 1243
mp 271 1232 1244
mp 534 1226 1245
mp 90 711 1246
intro 1247
mp 540 711 711
intro 1249
intro 1250
mp 551 711 1251
intro 1252
dne 1253
mp 265 1254 711
refl 1
law 1256
subst 350 1 98 1255 1257
mp 521 711 711
intro 1259
intro 1260
mp 537 711 1261
intro 1262
dne 1263
mp 265 1264 711
subst 253 98 1 1258 1265
mp 90 711 1266
intro 1267
mp 966 1248 1268
intro 1269
dne 1270
intro 1271
intro 1272
gen 1273
gen 1274
gen 1275
gen 1276
mp 558 965 1277
intro 1278
= 5 51
= 17 51
s 787
= 208 1282
imp 1283 80
all 1284
imp 1285 80
* 1 1282
+ 1287 113
= 98 1288
imp 1289 80
all 1290
imp 1291 80
imp 1292 80
imp 1286 1293
imp 1294 80
= 7 1282
imp 1296 80
all 1297
imp 1298 80
+ 1287 5
= 98 1300
imp 1301 80
all 1302
imp 1303 80
imp 1304 80
imp 1299 1305
imp 1306 80
= 98 1
imp 1307 1308
imp 1295 1309
* 51 98
s 1311
= 146 1312
imp 1313 80
all 1314
imp 1315 80
* 1 1312
+ 1317 17
= 113 1318
imp 1319 80
all 1320
imp 1321 80
imp 1322 80
imp 1316 1323
imp 1324 80
= 7 1312
imp 1326 80
all 1327
imp 1328 80
+ 1317 5
= 113 1330
imp 1331 80
all 1332
imp 1333 80
imp 1334 80
imp 1329 1335
imp 1336 80
imp 1337 90
imp 1325 1338
all 1339
= 468 421
imp 1341 80
all 1342
imp 1343 80
imp 1344 80
imp 419 1345
imp 1346 80
= 468 433
imp 1348 80
all 1349
imp 1350 80
imp 1351 80
imp 432 1352
imp 1353 80
imp 1354 90
imp 1347 1355
all 1356
all 1357
all 1358
spec 446 5 711
spec 1359 1 1360
spec 444 0 1361
spec 1340 17 1362
spec 1310 51 1363
mp 503 1364 711
mp 463 1365 711
intro 1366
mp 503 711 711
intro 1368
intro 1369
mp 505 711 1370
intro 1371
dne 1372
mp 503 1367 1373
intro 1374
mp 491 711 711
intro 1376
intro 1377
mp 505 711 1378
intro 1379
dne 1380
mp 491 1375 1381
intro 1382
mp 506 711 711
intro 1384
intro 1385
mp 508 711 1386
intro 1387
dne 1388
mp 506 1383 1389
intro 1390
mp 463 711 711
intro 1392
intro 1393
mp 508 711 1394
intro 1395
dne 1396
mp 463 1391 1397
intro 1398
mp 509 1399 711
mp 1281 711 1400
intro 1401
gen 1402
mp 511 711 1403
intro 1404
dne 1405
mp 1280 711 1406
intro 1407
gen 1408
mp 514 711 1409
intro 1410
dne 1411
intro 1412
gen 1413
gen 1414
mp 519 1279 1415
intro 1416
* 415 1
+ 1418 5
= 1419 209
imp 1420 80
all 1421
imp 1422 80
imp 1423 80
imp 432 1424
imp 1425 80
+ 1418 17
= 1427 209
imp 1428 80
all 1429
imp 1430 80
imp 1431 80
imp 419 1432
imp 1433 80
* 207 209
s 1435
= 231 1436
imp 1437 80
all 1438
imp 1439 80
* 1436 1
+ 1441 98
= 1442 468
imp 1443 80
all 1444
imp 1445 80
imp 1446 80
imp 1440 1447
imp 1448 80
= 7 1436
imp 1450 80
all 1451
imp 1452 80
+ 1441 5
= 1454 468
imp 1455 80
all 1456
imp 1457 80
imp 1458 80
imp 1453 1459
imp 1460 80
imp 1461 253
imp 1449 1462
* 210 468
s 1464
= 146 1465
imp 1466 80
all 1467
imp 1468 80
* 1465 1
+ 1470 17
= 1471 649
imp 1472 80
all 1473
imp 1474 80
imp 1475 80
imp 1469 1476
imp 1477 80
= 7 1465
imp 1479 80
all 1480
imp 1481 80
+ 1470 5
= 1483 649
imp 1484 80
all 1485
imp 1486 80
imp 1487 80
imp 1482 1488
imp 1489 80
imp 1490 90
imp 1478 1491
all 1492
= 359 681
imp 1494 80
all 1495
imp 1496 80
imp 1497 80
imp 357 1498
imp 1499 80
= 371 681
imp 1501 80
all 1502
imp 1503 80
imp 1504 80
imp 370 1505
imp 1506 80
imp 1507 90
imp 1500 1508
all 1509
all 1510
spec 383 113 711
spec 1511 385 1512
spec 1493 5 1513
spec 1463 1 1514
* 1 1436
+ 1516 5
= 468 1517
imp 1518 80
all 1519
imp 1520 80
imp 1521 80
imp 1453 1522
imp 1523 80
imp 1524 1461
* 145 468
s 1526
= 7 1527
imp 1528 80
all 1529
imp 1530 80
* 1 1527
+ 1532 5
= 649 1533
imp 1534 80
all 1535
imp 1536 80
imp 1537 80
imp 1531 1538
imp 1539 80
* 1527 1
+ 1541 5
= 1542 649
imp 1543 80
all 1544
imp 1545 80
imp 1546 80
imp 1531 1547
imp 1548 80
imp 1540 1549
all 1550
= 681 392
imp 1552 80
all 1553
imp 1554 80
imp 1555 80
imp 390 1556
imp 1557 80
= 401 681
imp 1559 80
all 1560
imp 1561 80
imp 1562 80
imp 390 1563
imp 1564 80
imp 1558 1565
all 1566
all 1567
spec 412 113 711
spec 1568 98 1569
spec 1551 17 1570
spec 1525 5 1571
mp 428 1572 711
mp 1434 1515 1573
spec 1525 1 1571
mp 440 1575 711
mp 1426 1574 1576
intro 1577
intro 1578
gen 1579
gen 1580
gen 1581
gen 1582
gen 1583
mp 447 1417 1584
intro 1585
mp 390 711 711
intro 1587
intro 1588
mp 398 711 1589
intro 1590
dne 1591
mp 390 711 1592
mp 396 711 711
intro 1594
intro 1595
mp 398 711 1596
intro 1597
dne 1598
spec 1429 1 711
* 415 5
+ 1601 17
= 1602 1
= 1 209
refl 113
law 1605
subst 1604 113 392 711 1606
= 1602 42
= 1418 420
spec 63 386 711
spec 1609 1 1610
refl 401
law 1612
subst 1608 400 391 1611 1613
subst 1603 392 113 1607 1614
mp 402 1600 1615
intro 1616
mp 1431 711 1617
intro 1618
gen 1619
mp 395 1599 1620
intro 1621
dne 1622
mp 405 1593 1623
intro 1624
intro 1625
gen 1626
gen 1627
gen 1628
gen 1629
mp 413 1586 1630
intro 1631
imp 220 80
all 1633
+ 215 17
= 216 1635
+ 1 113
+ 1 98
= 1637 1638
= 113 98
imp 1639 1640
+ 1 209
= 1642 13
= 209 5
imp 1643 1644
all 1645
spec 46 98 711
spec 1646 17 1647
spec 1641 215 1648
* 210 17
+ 1650 113
= 1651 1
= 468 1
* 210 1
+ 1654 98
+ 1650 98
= 1655 1656
= 1 17
= 8 98
imp 1659 80
all 1660
imp 1661 80
imp 1662 253
imp 107 1663
spec 191 5 711
spec 1664 1 1665
= 231 210
imp 1667 80
all 1668
imp 1669 80
= 208 756
imp 1671 80
all 1672
imp 1673 80
* 210 5
+ 1675 98
= 1676 468
+ 1654 113
= 1678 468
imp 1679 181
imp 1677 1680
imp 1674 1681
s 649
= 594 1683
imp 1684 80
all 1685
imp 1686 80
* 756 5
+ 1688 113
= 1689 649
* 756 1
+ 1691 209
= 1692 649
imp 1693 181
imp 1690 1694
imp 1687 1695
all 1696
s 681
= 757 1698
imp 1699 80
all 1700
imp 1701 80
* 1683 5
+ 1703 209
= 1704 681
* 1683 1
+ 1706 17
= 1707 681
imp 1708 181
imp 1705 1709
imp 1702 1710
all 1711
all 1712
s 1080
= 208 1714
imp 1715 80
all 1716
imp 1717 80
* 1698 5
+ 1719 98
= 1720 1080
* 1698 1
+ 1722 17
= 1723 1080
imp 1724 181
imp 1721 1725
imp 1718 1726
all 1727
all 1728
all 1729
= 216 1106
= 219 1106
imp 1732 181
imp 1731 1733
imp 214 1734
all 1735
all 1736
all 1737
all 1738
spec 228 209 711
spec 1739 113 1740
spec 1730 17 1741
spec 1713 98 1742
spec 1697 1 1743
spec 1682 5 1744
mp 1670 1745 711
mp 220 1746 711
mp 217 1747 711
mp 94 1666 1748
= 594 756
imp 1750 80
all 1751
imp 1752 80
= 1651 468
= 1655 468
imp 1755 1662
imp 1754 1756
imp 1753 1757
= 757 1683
imp 1759 80
all 1760
imp 1761 80
+ 1688 209
= 1763 649
+ 1691 113
= 1765 649
imp 1766 181
imp 1764 1767
imp 1762 1768
all 1769
+ 1683 1
= 1771 1698
imp 1772 80
all 1773
imp 1774 80
+ 1703 468
= 1776 681
imp 1777 1709
imp 1775 1778
all 1779
all 1780
spec 1730 98 1741
spec 1781 17 1782
spec 1770 5 1783
spec 1758 1 1784
mp 214 1785 711
mp 217 1786 711
mp 220 1787 711
mp 181 1749 1788
refl 5
law 1790
subst 1658 5 1 1789 1791
subst 350 1 5 1792 1257
refl 1635
law 1794
subst 1657 5 1 1793 1795
= 1 1676
refl 219
law 1798
subst 1797 219 209 711 1799
subst 1653 219 1635 1796 1800
subst 1652 209 1635 1801 711
mp 1636 1649 1802
mp 986 711 1803
intro 1804
gen 1805
mp 1634 711 1806
intro 1807
dne 1808
mp 37 711 1809
intro 1810
gen 1811
mp 362 711 1812
intro 1813
dne 1814
intro 1815
mp 375 711 711
intro 1817
intro 1818
mp 377 711 1819
intro 1820
dne 1821
mp 375 1816 1822
intro 1823
mp 370 711 711
intro 1825
intro 1826
mp 377 711 1827
intro 1828
dne 1829
mp 370 1824 1830
intro 1831
mp 378 1832 711
intro 1833
mp 363 711 711
intro 1835
intro 1836
mp 365 711 1837
intro 1838
dne 1839
mp 363 1834 1840
intro 1841
mp 357 711 711
intro 1843
intro 1844
mp 365 711 1845
intro 1846
dne 1847
mp 357 1842 1848
intro 1849
mp 366 1850 711
intro 1851
intro 1852
gen 1853
gen 1854
gen 1855
gen 1856
mp 384 1632 1857
intro 1858
= 788 17
imp 1860 80
imp 336 1861
imp 1862 80
imp 1863 80
all 1864
imp 1865 80
imp 332 1866
imp 1867 80
imp 786 1868
imp 1869 80
= 788 98
imp 1871 80
imp 336 1872
imp 1873 80
imp 1874 80
all 1875
imp 1876 80
imp 332 1877
imp 1878 80
imp 786 1879
imp 1880 80
= 338 98
imp 1882 80
imp 336 1883
imp 1884 80
imp 1885 80
all 1886
imp 1887 80
imp 332 1888
imp 1889 80
imp 328 1890
imp 1891 80
imp 1892 90
imp 1881 1893
= 788 113
imp 1895 80
imp 336 1896
imp 1897 80
imp 1898 80
all 1899
imp 1900 80
imp 332 1901
imp 1902 80
imp 786 1903
imp 1904 80
= 338 113
imp 1906 80
imp 336 1907
imp 1908 80
imp 1909 80
all 1910
imp 1911 80
imp 332 1912
imp 1913 80
imp 328 1914
imp 1915 80
imp 1916 90
imp 1905 1917
all 1918
= 277 209
imp 1920 80
imp 275 1921
imp 1922 80
imp 1923 80
all 1924
imp 1925 80
imp 271 1926
imp 1927 80
imp 267 1928
imp 1929 80
= 290 209
imp 1931 80
imp 275 1932
imp 1933 80
imp 1934 80
all 1935
imp 1936 80
imp 271 1937
imp 1938 80
imp 289 1939
imp 1940 80
imp 1941 90
imp 1930 1942
all 1943
all 1944
spec 306 5 711
spec 1945 51 1946
spec 1919 1 1947
spec 1894 5 1948
mp 349 1949 711
+ 337 0
= 1951 5
imp 1952 80
imp 332 1953
imp 1954 80
imp 327 265
+ 1311 1
= 1957 98
imp 1958 80
imp 336 1959
imp 1960 80
imp 1961 80
all 1962
imp 1963 80
imp 332 1964
imp 1965 80
imp 1956 1966
imp 1967 80
imp 1863 1968
imp 1885 1905
all 1970
= 312 113
imp 1972 80
imp 311 1973
imp 1974 80
imp 1975 1930
all 1976
all 1977
spec 320 5 711
spec 1978 51 1979
spec 1971 5 1980
spec 1969 0 1981
spec 325 0 711
mp 332 711 1983
+ 787 0
= 1985 1
+ 5 0
add0 5
law 1988
+ 1 0
= 1985 1990
spec 53 5 711
refl 1951
law 1993
subst 1991 337 5 1992 1994
subst 1986 1987 5 1989 1995
mp 1952 1984 1996
intro 1997
mp 1955 1982 1998
mp 1870 1950 1999
intro 2000
gen 2001
gen 2002
mp 353 1859 2003
intro 2004
gen 926
mp 326 2005 2006
intro 2007
mp 267 711 942
spec 282 1 711
mp 316 2010 711
intro 2011
intro 2012
mp 285 2009 2013
intro 2014
intro 2015
gen 2016
gen 2017
gen 2018
gen 2019
mp 321 2008 2020
intro 2021
mp 285 711 711
intro 2023
intro 2024
mp 287 711 2025
intro 2026
dne 2027
mp 271 2028 1244
= 133 209
imp 2030 80
imp 245 2031
imp 2032 80
imp 2033 80
all 2034
imp 1167 266
imp 2035 80
imp 1166 2037
imp 2038 80
imp 2036 2039
mp 2038 711 711
intro 2041
intro 2042
mp 2040 711 2043
intro 2044
dne 2045
mp 1166 2046 1196
imp 986 164
= 146 209
imp 2049 80
all 2050
imp 2051 80
+ 236 5
= 2053 209
imp 2054 80
imp 2052 2055
imp 2056 80
= 231 468
imp 2058 80
all 2059
imp 2060 80
* 209 113
+ 2062 17
= 2063 468
imp 2064 80
imp 2061 2065
imp 2066 80
* 209 98
+ 2068 1
= 2069 468
imp 2070 80
imp 1013 2071
imp 2072 80
imp 1640 254
imp 2074 80
imp 2073 2075
imp 2067 2076
= 208 649
imp 2078 80
all 2079
imp 2080 80
* 468 209
+ 2082 98
= 2083 649
imp 2084 80
imp 2081 2085
imp 2086 80
imp 1308 80
imp 1644 2088
imp 2089 80
imp 1045 2090
imp 2087 2091
all 2092
* 649 468
+ 2094 17
= 2095 681
imp 2096 80
imp 1056 2097
imp 2098 80
= 468 5
imp 2100 254
imp 2101 80
imp 1072 2102
imp 2099 2103
all 2104
all 2105
spec 1105 98 1122
spec 2106 5 2107
spec 2093 17 2108
spec 2077 1 2109
mp 2057 2110 711
mp 2033 2111 711
mp 2048 2112 1131
intro 2113
dne 2114
intro 2115
mp 2030 711 711
intro 2117
intro 2118
mp 2032 711 2119
intro 2120
dne 2121
mp 2030 2116 2122
intro 2123
mp 245 711 711
intro 2125
intro 2126
mp 2032 711 2127
intro 2128
dne 2129
mp 245 2124 2130
intro 2131
mp 2033 2132 711
mp 986 711 2133
intro 2134
gen 2135
mp 2035 2047 2136
intro 2137
dne 2138
intro 2139
mp 278 711 711
intro 2141
intro 2142
mp 280 711 2143
intro 2144
dne 2145
mp 278 2140 2146
intro 2147
mp 275 711 711
intro 2149
intro 2150
mp 280 711 2151
intro 2152
dne 2153
mp 275 2148 2154
intro 2155
mp 281 2156 711
mp 37 711 2157
intro 2158
gen 2159
mp 283 2029 2160
intro 2161
dne 2162
mp 90 711 2163
intro 2164
mp 289 711 711
intro 2166
intro 2167
mp 300 711 2168
intro 2169
dne 2170
mp 265 2171 711
subst 350 1 0 2172 1257
mp 267 711 711
intro 2174
intro 2175
mp 287 711 2176
intro 2177
dne 2178
mp 265 2179 711
subst 253 0 1 2173 2180
mp 90 711 2181
intro 2182
mp 966 2165 2183
intro 2184
dne 2185
intro 2186
intro 2187
gen 2188
gen 2189
gen 2190
gen 2191
mp 307 2022 2192
intro 2193
= 209 170
imp 2195 80
all 2196
= 193 209
imp 2198 80
all 2199
imp 2200 80
spec 198 113 711
= 193 230
imp 2203 80
all 2204
imp 2205 80
= 193 207
imp 2207 80
all 2208
imp 2209 80
= 208 5
imp 2211 80
all 2212
imp 2213 80
imp 2214 197
imp 2210 2215
spec 918 145 919
spec 2216 113 2217
spec 922 17 923
mp 1237 2219 1239
mp 2206 2218 2220
intro 1136
intro 2222
mp 240 711 2223
intro 2224
dne 2225
mp 235 2221 2226
mp 2201 2202 2227
= 113 17
imp 252 80
imp 2229 2230
imp 2231 80
= 208 6
imp 2233 80
all 2234
imp 2235 80
* 170 113
+ 2237 98
= 2238 468
imp 2239 80
imp 2236 2240
imp 2241 80
* 170 17
+ 2243 5
= 2244 468
imp 2245 80
imp 150 2246
imp 2247 80
= 99 209
imp 2249 80
all 2250
imp 2251 80
= 746 98
imp 2253 80
all 2254
imp 2255 80
= 8 468
imp 2257 80
all 2258
imp 2259 80
imp 2260 1046
imp 755 2261
spec 191 113 711
spec 2262 17 2263
= 231 145
imp 2265 80
all 2266
imp 2267 80
* 6 98
+ 2269 17
= 2270 649
+ 55 113
= 2272 649
= 8 113
imp 2274 80
all 2275
imp 2276 80
imp 2273 2277
imp 2271 2278
imp 2268 2279
= 208 230
imp 2281 80
all 2282
imp 2283 80
* 145 5
+ 2285 98
= 2286 681
* 145 1
+ 2288 209
= 2289 681
imp 2290 181
imp 2287 2291
imp 2284 2292
all 2293
= 594 207
imp 2295 80
all 2296
imp 2297 80
* 230 5
+ 2299 113
= 2300 1080
= 359 1080
imp 2302 181
imp 2301 2303
imp 2298 2304
all 2305
all 2306
v n11
= 216 2308
= 219 2308
imp 2310 181
imp 2309 2311
imp 214 2312
all 2313
all 2314
all 2315
all 2316
spec 228 468 711
spec 2317 1 2318
spec 1738 5 2319
spec 2307 98 2320
spec 2294 17 2321
spec 2280 113 2322
mp 150 2323 711
mp 2245 2324 711
mp 2239 2325 711
mp 2256 2264 2326
= 594 145
imp 2328 80
all 2329
imp 2330 80
* 6 209
+ 2332 113
= 2333 649
+ 55 17
= 2335 649
imp 2336 2260
imp 2334 2337
imp 2331 2338
= 757 230
imp 2340 80
all 2341
imp 2342 80
+ 2285 209
= 2344 681
+ 2288 98
= 2346 681
imp 2347 181
imp 2345 2348
imp 2343 2349
all 2350
= 1771 207
imp 2352 80
all 2353
imp 2354 80
+ 2299 468
= 2356 1080
imp 2357 2303
imp 2355 2358
all 2359
all 2360
spec 1738 98 2319
spec 2361 5 2362
spec 2351 113 2363
spec 2339 17 2364
mp 2236 2365 711
mp 2239 2366 711
mp 2245 2367 711
mp 2252 2327 2368
mp 2229 711 2369
+ 2237 5
= 2238 2371
= 1637 42
imp 2373 2229
spec 1646 5 1647
spec 2374 2237 2375
= 2333 1
= 649 1
= 2270 2335
subst 1604 113 17 2369 1606
refl 2244
law 2381
subst 2379 17 113 2380 2382
= 1 2270
subst 2384 2244 468 711 2382
subst 2378 2244 2371 2383 2385
subst 2377 468 2371 2386 711
mp 2372 2376 2387
mp 252 2370 2388
intro 2389
intro 2390
mp 2245 711 711
intro 2392
intro 2393
mp 2247 711 2394
intro 2395
dne 2396
mp 2245 2391 2397
intro 2398
mp 150 711 711
intro 2400
intro 2401
mp 2247 711 2402
intro 2403
dne 2404
mp 150 2399 2405
intro 2406
= 231 5
imp 2408 80
all 2409
imp 2410 80
* 1 98
+ 2412 17
= 2413 649
imp 2414 80
imp 2411 2415
imp 2416 80
subst 2417 209 170 711 711
mp 2248 2407 2418
intro 2419
mp 2239 711 711
intro 2421
intro 2422
mp 2241 711 2423
intro 2424
dne 2425
mp 2239 2420 2426
intro 2427
mp 2236 711 711
intro 2429
intro 2430
mp 2241 711 2431
intro 2432
dne 2433
mp 2236 2428 2434
intro 2435
= 594 5
imp 2437 80
all 2438
imp 2439 80
* 1 209
+ 2441 113
= 2442 649
imp 2443 80
imp 2440 2444
imp 2445 80
subst 2446 209 170 711 711
mp 2242 2436 2447
mp 2232 711 2448
intro 2449
gen 2450
mp 2197 2228 2451
intro 2452
dne 2453
intro 2454
intro 2455
gen 2456
gen 2457
gen 2458
gen 2459
gen 2460
gen 2461
mp 264 2194 2462
intro 2463
s 1651
+ 2465 1
= 2466 1651
imp 2467 80
all 2468
imp 2469 80
spec 158 216 711
+ 1676 1
= 2472 1651
imp 2473 80
all 2474
imp 2475 80
= 2466 1676
imp 2477 80
all 2478
imp 2479 80
* 756 98
+ 2481 209
s 2482
+ 2483 1
* 756 17
+ 2485 113
= 2484 2486
imp 2487 80
all 2488
imp 2489 80
+ 2486 1
= 2491 5
imp 2492 80
all 2493
imp 2494 80
= 2484 5
imp 2496 80
all 2497
imp 2498 80
imp 2495 2499
imp 2490 2500
* 1683 113
+ 2502 468
s 2503
+ 2504 1
= 2505 17
imp 2506 80
all 2507
imp 2508 80
= 2505 5
imp 2510 80
all 2511
imp 2512 80
imp 94 2513
imp 2509 2514
all 2515
s 216
spec 111 2517 711
spec 2516 219 2518
spec 2501 216 2519
+ 1650 210
+ 2521 1
= 2522 1676
imp 2523 80
all 2524
imp 2525 80
= 2466 2521
imp 2527 80
all 2528
imp 2529 80
+ 2481 756
= 2484 2531
imp 2532 80
all 2533
imp 2534 80
+ 2531 1
= 2536 5
imp 2537 80
all 2538
imp 2539 80
imp 2540 2499
imp 2535 2541
+ 215 207
spec 2516 2543 2518
spec 2542 219 2544
+ 1650 207
+ 2546 1
= 2547 2521
imp 2548 80
all 2549
imp 2550 80
= 2466 2546
imp 2552 80
all 2553
imp 2554 80
+ 2481 210
= 2484 2556
imp 2557 80
all 2558
imp 2559 80
+ 2556 1
= 2561 5
imp 2562 80
all 2563
imp 2564 80
imp 2565 2499
imp 2560 2566
+ 215 230
spec 2516 2568 2518
spec 2567 2543 2569
= 2517 2568
= 2465 1
imp 2572 2499
spec 96 2517 711
spec 2573 2568 2574
= 1 2546
addS 215 98
law 2577
refl 2568
law 2579
subst 2576 2568 2517 2578 2580
mp 2571 2575 2581
mp 2555 2570 2582
+ 1650 1
= 2584 1650
imp 2585 80
all 2586
imp 2587 80
+ 2481 1
= 2589 2481
imp 2590 80
all 2591
imp 2592 80
+ 2481 5
= 2561 2594
imp 2595 80
all 2596
imp 2597 80
imp 2440 2598
imp 2593 2599
+ 2502 1
= 2601 2502
imp 2602 80
all 2603
imp 2604 80
+ 2502 17
+ 2606 1
+ 2502 5
= 2607 2608
imp 2609 80
all 2610
imp 2611 80
imp 94 2612
imp 2605 2613
all 2614
* 1698 209
+ 2616 1
= 2617 98
imp 2618 80
all 2619
imp 2620 80
+ 2616 17
+ 2622 1
= 2623 121
imp 2624 80
all 2625
imp 2626 80
imp 94 2627
imp 2621 2628
all 2629
all 2630
spec 130 215 711
spec 2631 215 2632
spec 2615 230 2633
spec 2600 207 2634
spec 83 215 711
mp 2588 2635 2636
mp 214 2637 711
mp 2551 2583 2638
mp 2530 2545 2639
+ 1675 1
= 2641 1676
imp 2642 80
all 2643
imp 2644 80
= 2522 1675
imp 2646 80
all 2647
imp 2648 80
= 2536 2485
imp 2650 80
all 2651
imp 2652 80
+ 2485 1
= 2654 5
imp 2655 80
all 2656
imp 2657 80
imp 2658 2540
imp 2653 2659
+ 2502 1683
+ 2661 1
= 2662 17
imp 2663 80
all 2664
imp 2665 80
= 2662 5
imp 2667 80
all 2668
imp 2669 80
imp 94 2670
imp 2666 2671
all 2672
spec 111 2543 711
spec 2673 218 2674
spec 2660 219 2675
* 210 145
+ 2677 1
= 2678 1675
imp 2679 80
all 2680
imp 2681 80
= 2522 2677
imp 2683 80
all 2684
imp 2685 80
* 756 230
= 2536 2687
imp 2688 80
all 2689
imp 2690 80
+ 2687 1
= 2692 5
imp 2693 80
all 2694
imp 2695 80
imp 2696 2540
imp 2691 2697
* 207 6
spec 2673 2699 2674
spec 2698 218 2700
= 2543 2699
= 2521 1
imp 2703 2540
spec 96 2543 711
spec 2704 2699 2705
= 1 2677
mulS 207 5
law 2708
refl 2699
law 2710
subst 2707 2699 2543 2709 2711
mp 2702 2706 2712
mp 2686 2701 2713
= 594 210
imp 2715 80
all 2716
imp 2717 80
= 757 756
imp 2719 80
all 2720
imp 2721 80
= 2692 1688
imp 2723 80
all 2724
imp 2725 80
imp 2411 2726
imp 2722 2727
= 1771 1683
imp 2729 80
all 2730
imp 2731 80
* 1683 17
+ 2733 1
= 2734 1703
imp 2735 80
all 2736
imp 2737 80
imp 94 2738
imp 2732 2739
all 2740
+ 1698 1
= 2742 98
imp 2743 80
all 2744
imp 2745 80
* 1698 17
+ 2747 1
= 2748 134
imp 2749 80
all 2750
imp 2751 80
imp 94 2752
imp 2746 2753
all 2754
all 2755
spec 143 207 711
spec 2756 207 2757
spec 2741 6 2758
spec 2728 1 2759
spec 83 207 711
mp 2718 2760 2761
mp 163 2762 711
mp 2682 2714 2763
mp 2649 2676 2764
= 219 219
spec 2643 17 711
mp 2766 2767 1799
intro 2768
mp 2645 2765 2769
mp 2526 2640 2770
mp 2480 2520 2771
= 219 216
= 1676 1
imp 2774 2495
spec 96 219 711
spec 2775 216 2776
= 1 1651
refl 216
law 2779
subst 2778 216 209 711 2780
subst 2774 209 216 2781 711
mp 2773 2777 2782
mp 2476 2772 2783
mp 2470 2471 2784
intro 2785
imp 181 80
spec 205 1 711
spec 204 5 2788
mp 2787 2789 711
mp 163 2786 2790
intro 2791
dne 2792
intro 2793
intro 2794
intro 2795
gen 2796
gen 2797
gen 2798
gen 2799
gen 2800
gen 2801
mp 229 2464 2802
intro 2803
imp 350 80
spec 187 1 711
spec 186 5 2806
imp 107 80
imp 2808 1662
spec 183 5 711
spec 2809 1 2810
mp 177 2811 711
mp 181 2807 2812
imp 253 107
spec 96 5 711
spec 2814 1 2815
subst 350 1 5 711 1257
mp 90 2816 2817
mp 94 711 2818
intro 2819
mp 2805 2813 2820
intro 2821
gen 2822
gen 2823
mp 206 2804 2824
intro 2825
spec 175 1 711
spec 903 1 904
mp 197 2828 711
subst 350 1 0 711 1257
mp 901 2829 2830
intro 2831
mp 169 2827 2832
intro 2833
gen 2834
mp 199 2826 2835
intro 2836
= 146 17
imp 2838 80
all 2839
imp 2840 80
spec 158 5 711
= 231 17
imp 2843 80
all 2844
imp 2845 80
imp 94 2411
imp 2846 2847
= 208 17
imp 2849 80
all 2850
imp 2851 80
imp 94 2214
imp 2852 2853
all 2854
spec 111 6 711
spec 2855 1 2856
spec 2848 5 2857
imp 254 2411
imp 107 2859
spec 187 5 711
spec 2860 1 2861
mp 94 2862 711
mp 164 2863 711
mp 163 2858 2864
mp 181 2865 711
mp 2841 2842 2866
intro 2867
dne 2868
intro 2869
intro 2870
gen 2871
gen 2872
mp 192 2837 2873
intro 2874
mp 169 2827 711
= 208 98
imp 2877 80
all 2878
imp 2879 80
spec 2878 1 711
+ 207 5
= 2882 1
= 1 119
refl 121
law 2885
subst 2884 121 17 711 2886
subst 539 17 121 2887 937
= 2882 114
subst 1658 5 170 711 1791
+ 51 1638
+ 98 170
+ 113 6
= 1 2893
= 2893 1
+ 98 193
+ 51 5
+ 113 2897
= 2898 1
+ 51 99
+ 113 5
+ 51 2901
= 2902 193
= 114 1637
spec 15 98 711
spec 2904 1 2905
refl 2900
law 2907
subst 2903 99 1638 2906 2908
+ 113 193
+ 51 114
= 2910 2911
+ 209 8
+ 5 746
= 2913 2914
all 2915
spec 34 98 711
spec 2916 51 2917
spec 2912 1 2918
subst 2899 2900 2891 2909 2919
= 2893 114
= 6 1
+ 1 51
spec 15 1 711
spec 14 51 2924
+ 5 51
= 1 2926
= 2926 1
s 1990
s 1987
= 2930 170
add0 1
law 2932
refl 2929
law 2934
subst 2931 1990 1 2933 2935
addS 1 0
law 2937
subst 2928 2929 170 2936 2938
refl 2923
law 2940
subst 2927 2923 170 2939 2941
subst 2922 2923 193 2925 2942
refl 2892
law 2944
subst 2921 170 193 2943 2945
subst 2895 2896 2891 2920 2946
subst 2894 2892 2891 2947 2945
+ 51 98
+ 2949 1
+ 51 113
+ 2951 5
= 2952 1
+ 2951 1
= 2954 2911
+ 2897 1
+ 51 8
= 2956 2957
all 2958
spec 23 51 711
spec 2959 98 2960
spec 2955 1 2961
subst 2953 2900 2891 2909 2962
= 2882 13
= 207 1
+ 98 51
spec 2904 51 2905
+ 113 51
= 1 2968
= 2968 1
+ 98 0
s 2971
+ 113 0
s 2973
= 2974 170
add0 98
law 2976
refl 2972
law 2978
subst 2975 2971 98 2977 2979
addS 98 0
law 2981
subst 2970 2972 230 2980 2982
refl 2966
law 2984
subst 2969 2966 230 2983 2985
subst 2965 2966 2949 2967 2986
refl 231
law 2988
subst 2964 230 2949 2987 2989
subst 2883 2950 2891 2963 2990
subst 2883 2891 2892 2948 2991
subst 2889 170 5 2890 2992
subst 2883 121 17 2888 2993
mp 2843 2881 2994
intro 2995
mp 2880 711 2996
intro 2997
gen 2998
mp 173 2876 2999
intro 3000
dne 3001
mp 2846 711 3002
intro 3003
= 98 99
= 1 2971
+ 17 0
add0 17
law 3008
refl 3007
law 3010
subst 3006 3007 17 3009 3011
subst 3005 0 1 2830 3012
subst 1308 25 5 711 3013
mp 37 711 3014
intro 3015
dne 3016
mp 2846 711 3017
intro 3018
mp 169 3004 3019
intro 3020
dne 3021
mp 2846 711 3022
intro 3023
gen 3024
mp 93 711 3025
intro 3026
dne 3027
intro 3028
intro 3029
gen 3030
gen 3031
mp 188 2875 3032
intro 3033
imp 163 80
= 8 145
imp 3036 80
all 3037
imp 3038 80
imp 3035 3039
all 3040
imp 183 3041
all 3042
imp 88 80
= 8 0
imp 3045 80
all 3046
imp 3047 80
imp 3044 3048
all 3049
ind 183
mp 88 711 925
intro 3052
dne 3053
intro 3054
gen 3055
mp 3050 3051 3056
= 25 230
imp 3058 80
all 3059
imp 3060 80
= 8 207
imp 3062 80
all 3063
imp 3064 80
spec 152 1 711
spec 151 17 3066
= 114 5
imp 3068 80
all 3069
imp 3070 80
imp 3071 80
imp 3072 2277
spec 3073 1 711
imp 3071 2236
spec 152 17 711
spec 3075 1 3076
mp 107 3077 711
subst 2214 170 5 2890 3078
mp 2846 711 3079
intro 3080
mp 2808 3074 3081
mp 1662 3067 3082
subst 3065 170 5 2890 3083
mp 3061 711 3084
intro 3085
gen 3086
mp 173 2876 3087
intro 3088
dne 3089
mp 3039 711 3090
intro 3091
= 8 230
imp 3093 80
all 3094
imp 3095 80
spec 88 6 711
subst 3096 0 1 2830 3097
mp 3039 711 3098
intro 3099
mp 169 3092 3100
intro 3101
dne 3102
intro 3103
gen 3104
intro 3105
gen 3106
mp 3043 3057 3107
mp 184 3034 3108
intro 3109
= 170 0
imp 3111 80
= 6 170
imp 3113 80
all 3114
imp 3115 80
imp 3112 3116
imp 175 3117
all 3118
= 0 0
imp 3120 80
= 0 170
imp 3122 80
all 3123
imp 3124 80
imp 3121 3125
ind 175
mp 3120 711 1192
intro 3128
dne 3129
intro 3130
mp 3126 3127 3131
= 170 170
spec 3114 1 711
refl 170
law 3135
mp 3133 3134 3136
intro 3137
intro 3138
intro 3139
gen 3140
mp 3119 3132 3141
mp 176 3110 3142
intro 3143
mp 163 2858 711
spec 96 1 711
spec 95 5 3146
subst 1658 5 1 711 1791
mp 350 3147 3148
mp 181 3145 3149
mp 2841 2842 3150
intro 3151
intro 3152
gen 3153
gen 3154
mp 167 3144 3155
intro 3156
nz 1
law 3158
+ 5 170
= 3160 1987
+ 1 6
= 3162 1990
= 6 0
imp 3163 3164
+ 1 145
= 3166 13
= 145 5
imp 3167 3168
all 3169
spec 46 170 711
spec 3170 0 3171
spec 3165 5 3172
+ 17 6
= 3174 1
+ 145 5
= 3176 1
= 1 3007
refl 1987
law 3179
subst 3178 1987 5 1989 3180
subst 3177 5 1987 3181 711
+ 51 13
= 1 3176
+ 51 17
+ 3185 5
= 3186 1
+ 51 18
= 3188 193
= 25 42
spec 15 5 711
spec 3190 1 3191
refl 2957
law 3193
subst 3189 8 13 3192 3194
+ 3185 1
+ 51 25
= 3196 3197
spec 2959 5 2960
spec 3198 1 3199
subst 3187 2957 3183 3195 3200
= 3176 13
= 145 1
spec 3190 51 3191
+ 17 51
= 1 3205
= 3205 1
s 3007
= 3208 170
refl 2930
law 3210
subst 3209 1987 5 1989 3211
addS 5 0
law 3213
subst 3207 2930 6 3212 3214
refl 2926
law 3216
subst 3206 2926 6 3215 3217
subst 3203 2926 2897 3204 3218
refl 7
law 3220
subst 3202 6 2897 3219 3221
subst 3177 2956 3183 3201 3222
subst 3184 7 3183 3223 3221
+ 5 193
+ 17 2897
= 3226 1
+ 17 193
= 3228 3197
+ 98 8
+ 5 99
= 3230 3231
all 3232
spec 34 5 711
spec 3233 51 3234
spec 3229 1 3235
subst 3227 2957 3183 3195 3236
= 3174 25
refl 3160
law 3239
subst 3238 170 193 2943 3240
subst 3175 3225 3183 3237 3241
subst 3175 3183 7 3224 3242
subst 3175 7 1987 3182 3243
mp 3161 3173 3244
mp 3111 3159 3245
mp 80 711 3246
intro 3247
gen 3248
mp 156 711 3249
intro 3250
dne 3251
intro 3252
gen 3253
mp 159 3157 3254
intro 3255
spec 2266 1 711
+ 230 5
= 3258 170
= 1 121
refl 25
law 3261
subst 3260 25 5 711 3262
subst 1658 5 25 3263 1791
= 3258 1
+ 51 42
s 25
s 121
= 1 3268
= 3268 1
+ 42 51
+ 5 98
+ 3272 51
= 3273 1
+ 1 3185
= 3225 2957
spec 34 1 711
spec 33 51 3277
spec 3276 17 3278
+ 1 3205
+ 5 2966
= 3281 8
= 99 1638
spec 15 17 711
spec 3283 51 3284
refl 3280
law 3286
subst 3282 3205 3185 3285 3287
+ 3272 1
= 3289 3231
spec 23 1 711
spec 22 17 3291
spec 3290 51 3292
subst 3274 3280 3275 3288 3293
subst 3274 3275 3266 3279 3294
s 42
= 1 3273
+ 42 0
s 3298
+ 3272 0
s 3300
= 3301 170
add0 42
law 3303
refl 3299
law 3305
subst 3302 3298 42 3304 3306
addS 42 0
law 3308
subst 3274 3299 3296 3307 3309
refl 3271
law 3311
subst 3297 3271 3296 3310 3312
= 3268 170
spec 3283 1 3284
refl 3267
law 3316
subst 3314 25 42 3315 3317
subst 3270 3296 3271 3313 3318
subst 3270 3271 3266 3295 3319
subst 3269 3267 3266 3320 3317
+ 2949 5
= 3322 1
+ 51 121
= 3324 193
refl 3197
law 3326
subst 3325 25 42 3315 3327
= 2950 2900
spec 2959 17 2960
spec 3329 1 3330
subst 3323 3197 3266 3328 3331
= 3258 13
= 230 1
= 1 2966
= 2966 1
= 2972 170
refl 3208
law 3338
subst 3337 3007 17 3009 3339
addS 17 0
law 3341
subst 3336 3208 145 3340 3342
refl 3205
law 3344
subst 3335 3205 145 3343 3345
subst 3334 3205 3185 3285 3346
refl 146
law 3348
subst 3333 145 3185 3347 3349
subst 3265 3196 3266 3332 3350
subst 3265 3266 3267 3321 3351
subst 3259 25 5 3264 3352
mp 147 3257 3353
intro 3354
mp 2268 711 3355
intro 3356
gen 3357
mp 93 711 3358
intro 3359
dne 3360
intro 3361
gen 3362
gen 3363
mp 153 3256 3364
intro 3365
= 2069 132
imp 3367 80
all 3368
imp 3369 80
* 468 113
+ 3371 1
= 3372 2068
imp 3373 80
all 3374
imp 3375 80
+ 815 977
+ 2068 3377
= 3378 132
spec 3374 3377 711
* 17 113
+ 3381 61
+ 3371 3382
= 3383 2412
+ 209 5
+ 468 17
= 1 3386
refl 3385
law 3388
subst 3387 3385 113 711 3389
subst 1604 113 3385 3390 1606
* 3386 5
+ 3381 3392
+ 3371 3393
* 3386 1
= 3394 3395
= 1 2901
refl 99
law 3398
subst 3397 99 17 711 3399
subst 539 17 99 3400 937
= 3394 1
* 98 209
+ 815 3403
+ 2441 3404
+ 61 3405
* 3385 99
* 3386 2901
= 1 3408
= 3408 1
+ 5 209
* 3411 1638
+ 17 468
+ 5 113
* 3413 3414
= 3415 1
+ 61 815
+ 2441 3403
+ 3417 3418
* 5 17
+ 3420 3381
* 113 468
+ 469 3422
+ 3421 3423
= 3424 1
+ 815 3418
+ 61 3426
+ 3381 3423
+ 3420 3428
+ 3420 1
= 3429 3430
+ 469 1
+ 3381 3432
+ 3381 1
+ 469 3434
= 3433 3435
+ 3403 8
+ 3403 1
+ 5 3438
= 3437 3439
all 3440
spec 34 815 711
spec 3441 2441 3442
spec 3436 3403 3443
refl 3427
law 3445
subst 3431 3426 3405 3444 3446
+ 3421 1
+ 3420 3434
= 3448 3449
* 17 98
+ 3451 5
+ 3452 1
+ 3451 8
= 3453 3454
all 3455
spec 23 61 711
spec 3456 815 3457
spec 3450 3418 3458
subst 3425 3427 3406 3447 3459
* 5 1638
* 209 1638
+ 3461 3462
* 17 3414
* 468 3414
+ 3464 3465
= 3466 1
+ 3417 3462
+ 3421 3465
= 3469 3448
= 3465 1
* 209 1
+ 3472 2068
+ 1040 3371
= 3474 1
+ 2441 2068
+ 469 3371
= 3477 3432
* 468 1
* 1 468
= 3479 3480
spec 63 209 711
spec 3481 98 3482
refl 3476
law 3484
subst 3478 2068 3403 3483 3485
+ 1 3371
= 3474 3487
spec 3481 1 3482
refl 3473
law 3490
subst 3488 3472 2441 3489 3491
subst 3475 3476 3418 3486 3492
* 468 8
+ 1040 3479
= 3494 3495
* 649 8
* 649 1
+ 1067 3498
= 3497 3499
all 3500
spec 71 209 711
spec 3501 1 3502
spec 3496 98 3503
subst 3471 3473 3418 3493 3504
refl 3468
law 3506
subst 3470 3462 3418 3505 3507
+ 1 3465
= 3466 3509
= 3464 1
+ 56 815
+ 66 3381
+ 1 3381
= 3513 3514
* 1 17
= 67 3516
spec 63 5 711
spec 3517 1 3518
refl 3512
law 3520
subst 3515 56 61 3519 3521
* 98 8
+ 134 526
= 3523 3524
all 3525
spec 71 5 711
spec 3526 1 3527
spec 69 98 3528
subst 3511 3512 3417 3522 3529
refl 3463
law 3531
subst 3510 3461 3417 3530 3532
subst 3467 3468 3419 3508 3533
* 3413 1
+ 67 3479
= 3535 3536
* 121 1
+ 526 56
= 3538 3539
all 3540
spec 77 5 711
spec 3541 209 3542
spec 3537 1638 3543
subst 3416 3463 3419 3534 3544
subst 3416 3419 3406 3460 3545
* 3411 99
* 3413 2901
= 3548 3535
refl 3547
law 3550
subst 3549 99 1638 2906 3551
* 1 2901
= 3408 3553
+ 1 468
= 751 3555
spec 15 209 711
spec 3556 5 3557
refl 3407
law 3559
subst 3554 3385 3411 3558 3560
subst 3410 3547 3412 3552 3561
subst 3410 3412 3406 3546 3562
subst 3409 3407 3406 3563 3560
+ 2441 815
+ 61 3565
+ 3403 3566
+ 469 3381
+ 3420 3568
+ 3422 3569
= 3570 1
+ 3403 3565
+ 61 3572
+ 3422 3568
+ 3420 3574
= 3575 3430
= 3574 1
+ 3403 815
+ 2441 3578
+ 3422 3381
+ 469 3580
= 3581 3432
+ 3422 1
+ 1 3422
= 3583 3584
spec 15 3403 711
spec 3585 815 3586
refl 3579
law 3588
subst 3582 3578 3404 3587 3589
+ 3422 3432
+ 469 3583
= 3591 3592
* 209 649
+ 3594 8
+ 3594 1
+ 5 3596
= 3595 3597
all 3598
spec 34 3403 711
spec 3599 2441 3600
spec 3593 815 3601
subst 3577 3579 3405 3590 3602
refl 3573
law 3604
subst 3576 3572 3405 3603 3605
+ 3422 3430
+ 3420 3583
= 3607 3608
spec 3599 61 3600
spec 3609 3565 3610
subst 3571 3573 3406 3606 3611
* 3385 1
+ 815 3613
+ 3403 3614
+ 3422 3393
= 3616 3583
= 3393 1
+ 61 2441
+ 815 3619
+ 3420 469
+ 3381 3621
= 3622 1
+ 815 2441
+ 61 3624
+ 3381 469
+ 3420 3626
= 3627 3430
= 3434 3514
spec 15 815 711
spec 3629 2441 3630
refl 3625
law 3632
subst 3628 3624 3565 3631 3633
+ 3381 3430
= 3635 3449
spec 3441 61 3442
spec 3636 2441 3637
subst 3623 3625 3566 3634 3638
= 3393 3434
= 3392 1
* 3411 1
* 3413 5
= 3643 1
+ 56 3472
+ 66 1040
= 3646 1
+ 61 3472
+ 3420 1040
= 3649 3430
refl 3648
law 3651
subst 3650 3472 2441 3489 3652
+ 1 1040
= 3646 3654
refl 3645
law 3656
subst 3655 56 61 3519 3657
subst 3647 3648 3619 3653 3658
spec 3537 1 3543
subst 3644 3645 3619 3659 3660
= 3392 61
refl 3613
law 3663
subst 3662 3385 3411 3558 3664
subst 3641 3642 3619 3661 3665
refl 3614
law 3667
subst 3640 3613 3619 3666 3668
subst 3618 3620 3566 3639 3669
refl 3615
law 3671
subst 3617 3614 3566 3670 3672
+ 1 3393
= 3394 3674
+ 2068 3614
refl 3676
law 3677
subst 3675 2068 3403 3483 3678
subst 3402 3615 3567 3673 3679
subst 3402 3567 3406 3612 3680
subst 3402 3406 3407 3564 3681
subst 3396 99 17 3401 3682
subst 3384 3385 113 3391 3683
mp 3379 3380 3684
intro 3685
mp 3376 711 3686
intro 3687
gen 3688
mp 102 711 3689
intro 3690
dne 3691
mp 3370 711 3692
intro 3693
gen 3694
mp 117 711 3695
intro 3696
dne 3697
intro 3698
intro 3699
gen 3700
gen 3701
gen 3702
gen 3703
mp 144 3366 3704
intro 3705
+ 209 98
+ 3707 1
= 3708 119
imp 3709 80
all 3710
imp 3711 80
+ 468 113
+ 3713 1
= 3714 3707
imp 3715 80
all 3716
imp 3717 80
+ 3707 8
= 3719 119
spec 3716 8 711
+ 3713 18
= 3722 1638
+ 3386 1
= 3722 3724
= 3722 1
+ 98 209
+ 5 3727
+ 1 3728
+ 3385 99
+ 3386 2901
= 1 3731
= 3731 1
+ 3411 1638
+ 3413 3414
= 3735 1
+ 1 3727
+ 5 3737
spec 3233 1 3234
spec 32 3727 3739
+ 209 1638
+ 5 3741
+ 468 3414
+ 17 3743
= 3744 25
= 3743 1
+ 1 3707
+ 5 3713
= 3748 8
spec 3556 98 3557
refl 3747
law 3751
subst 3749 3707 3727 3750 3752
+ 468 8
+ 5 751
= 3754 3755
+ 649 8
+ 649 1
+ 5 3758
= 3757 3759
all 3760
spec 34 209 711
spec 3761 1 3762
spec 3756 98 3763
subst 3746 3747 3737 3753 3764
refl 3742
law 3766
subst 3745 3741 3737 3765 3767
+ 3413 1
+ 17 751
= 3769 3770
+ 121 1
= 3772 3230
all 3773
spec 23 5 711
spec 3774 209 3775
spec 3771 1638 3776
subst 3736 3742 3738 3768 3777
subst 3736 3738 3729 3740 3778
+ 3411 99
+ 3413 2901
= 3781 3769
refl 3780
law 3783
subst 3782 99 1638 2906 3784
+ 1 2901
= 3731 3786
refl 3730
law 3788
subst 3787 3385 3411 3558 3789
subst 3733 3780 3734 3785 3790
subst 3733 3734 3729 3779 3791
subst 3732 3730 3729 3792 3789
+ 3727 13
+ 113 468
+ 5 17
+ 3795 3796
= 3797 1
+ 1 3411
+ 98 3799
+ 5 3413
+ 113 3801
= 3802 1
+ 98 3411
+ 1 3804
+ 113 3413
+ 5 3806
= 3807 8
+ 113 25
+ 17 114
= 3809 3810
spec 2916 5 2917
spec 3811 209 3812
refl 3805
law 3814
subst 3808 3804 3728 3813 3815
+ 113 8
+ 5 114
= 3817 3818
spec 2916 1 2917
spec 3819 3411 3820
subst 3803 3805 3729 3816 3821
+ 209 13
+ 98 3823
+ 468 3796
+ 113 3825
= 3826 114
= 3825 1
+ 1 3385
+ 5 3386
= 3830 8
refl 3829
law 3832
subst 3831 3385 3411 3558 3833
spec 3756 5 3763
subst 3828 3829 3799 3834 3835
refl 3824
law 3837
subst 3827 3823 3799 3836 3838
+ 3795 1
+ 113 751
= 3840 3841
+ 3385 1
= 3843 2913
all 3844
spec 23 98 711
spec 3845 209 3846
spec 3842 13 3847
subst 3798 3824 3800 3839 3848
subst 3798 3800 3729 3822 3849
+ 3727 8
+ 3795 18
= 3852 3840
refl 3851
law 3854
subst 3853 8 13 3192 3855
+ 1 18
= 3722 3857
refl 3719
law 3859
subst 3858 3707 3727 3750 3860
subst 3726 3851 3794 3856 3861
subst 3726 3794 3729 3850 3862
subst 3726 3729 3730 3793 3863
subst 3725 99 17 3401 3864
subst 3723 3385 113 3391 3865
mp 3720 3721 3866
intro 3867
mp 3718 711 3868
intro 3869
gen 3870
mp 102 711 3871
intro 3872
dne 3873
mp 3712 711 3874
intro 3875
gen 3876
mp 117 711 3877
intro 3878
dne 3879
intro 3880
intro 3881
gen 3882
gen 3883
gen 3884
gen 3885
mp 131 3706 3886
intro 3887
= 114 17
imp 3889 80
all 3890
imp 3891 80
= 3817 17
spec 2254 8 711
+ 209 18
= 3895 1
= 3895 13
= 1 113
+ 209 17
= 1 3899
refl 2901
law 3901
subst 3900 2901 98 711 3902
refl 98
law 3904
subst 3898 98 2901 3903 3905
+ 1 3414
+ 2901 1
+ 3899 5
= 1 3909
= 3909 1
+ 3414 1
+ 17 209
+ 3913 5
= 3914 1
+ 5 1637
spec 32 113 3739
+ 17 3385
= 3918 25
= 746 1642
spec 15 113 711
spec 3920 1 3921
refl 3818
law 3923
subst 3919 114 1637 3922 3924
+ 3913 1
+ 17 746
= 3926 3927
spec 3774 113 3775
spec 3928 1 3929
subst 3915 3818 3916 3925 3930
subst 3915 3916 3907 3917 3931
= 3909 13
spec 3920 5 3921
refl 3908
law 3935
subst 3933 2901 3414 3934 3936
subst 3911 3912 3907 3932 3937
subst 3910 3908 3907 3938 3936
+ 113 13
+ 209 3796
= 3941 1
+ 5 3899
= 3943 8
refl 3786
law 3945
subst 3944 2901 3414 3934 3946
all 3756
spec 34 113 711
spec 3948 1 3949
spec 2915 5 3950
subst 3942 3786 3907 3947 3951
= 3895 746
refl 3817
law 3954
subst 3953 8 13 3192 3955
subst 3896 3940 3907 3952 3956
subst 3896 3907 3908 3939 3957
subst 3897 2901 98 3906 3958
subst 3896 99 17 3401 3959
mp 3893 3894 3960
intro 3961
mp 2256 711 3962
intro 3963
gen 3964
mp 102 711 3965
intro 3966
dne 3967
mp 3892 711 3968
intro 3969
gen 3970
mp 102 711 3971
intro 3972
dne 3973
intro 3974
intro 3975
gen 3976
gen 3977
gen 3978
mp 112 3888 3979
intro 3980
= 1987 1
spec 92 0 711
= 3007 1
subst 3984 5 1 711 1989
mp 3982 3983 3985
intro 3986
intro 3987
gen 3988
gen 3989
mp 97 3981 3990
intro 3991
spec 86 1 711
spec 3 1 711
mp 3 3993 3994
intro 3995
gen 3996
mp 89 3992 3997
intro 3998
= 1990 1
spec 81 0 711
mp 4000 4001 2933
intro 4002
gen 4003
mp 84 3999 4004
intro 4005
+ 98 17
* 4007 5
= 4008 1
* 1 18
* 5 4007
= 4011 1
+ 3516 61
+ 815 3420
= 4014 1
+ 67 61
+ 134 3420
= 4017 290
spec 63 1 711
spec 62 5 4019
refl 4016
law 4021
subst 4018 61 56 4020 4022
+ 1 3420
= 4014 4024
spec 62 17 4019
refl 4013
law 4027
subst 4025 3516 67 4026 4028
subst 4015 4016 74 4023 4029
* 5 99
+ 815 56
= 4031 4032
spec 71 1 711
spec 70 17 4034
spec 4033 5 4035
subst 4012 4013 74 4030 4036
* 4007 1
* 1 4007
= 4038 4039
spec 63 18 711
spec 4040 1 4041
subst 4009 4010 74 4037 4042
gen 4043
gen 4044
gen 4045
mp 78 4006 4046
intro 4047
* 17 3160
* 17 170
+ 66 4050
= 4049 4051
imp 69 4052
all 4053
* 5 1990
* 5 0
+ 56 4056
= 4055 4057
ind 69
* 17 1987
= 4060 1
= 66 1
+ 56 0
+ 66 0
= 4064 312
* 17 0
= 1 4066
mul0 5
law 4068
refl 4056
law 4070
subst 4067 4056 0 4069 4071
refl 4063
law 4073
subst 4065 0 4056 4072 4074
= 1 4064
add0 56
law 4077
subst 4076 4063 56 4078 4074
subst 4062 4063 4057 4075 4079
= 4060 67
refl 4055
law 4082
subst 4081 1990 1 2933 4083
subst 4061 56 4057 4080 4084
mp 4058 4059 4085
* 98 3174
= 4087 1
* 17 9
s 18
* 98 4090
= 4091 1
+ 65 17
* 98 18
+ 4094 98
= 4095 1
+ 68 17
+ 276 134
+ 4098 98
= 4099 1
+ 67 17
+ 66 4101
+ 134 98
+ 276 4103
= 4104 277
* 98 6
= 1 4106
mulS 17 1
law 4108
refl 4050
law 4110
subst 4107 4050 4101 4109 4111
refl 4102
law 4113
subst 4105 4101 4050 4112 4114
+ 4098 1
+ 276 290
= 4116 4117
+ 2053 1
+ 236 8
= 4119 4120
all 4121
spec 23 66 711
spec 4122 67 4123
spec 4118 17 4124
subst 4100 4102 4051 4115 4125
= 4095 1638
refl 4093
law 4128
subst 4127 65 68 711 4129
subst 4096 4097 4051 4126 4130
mulS 17 8
law 4132
subst 4092 4093 4051 4131 4133
= 4087 526
addS 5 1
law 4136
refl 4049
law 4138
subst 4135 3160 9 4137 4139
subst 4088 4089 4051 4134 4140
intro 4141
gen 4142
mp 4054 4086 4143
gen 4144
gen 4145
mp 72 4048 4146
intro 4147
* 5 170
* 170 5
= 4149 4150
imp 62 4151
all 4152
* 1 0
= 4154 48
ind 62
= 4056 1
* 0 5
= 1 4158
spec 49 1 711
refl 48
law 4161
subst 4159 48 0 4160 4162
mul0 1
law 4164
subst 4157 0 48 4163 4165
mp 4155 4156 4166
* 17 6
= 4168 1
+ 56 5
+ 66 17
= 4171 1
+ 61 5
* 6 17
= 1 4174
spec 59 1 711
spec 58 5 4176
refl 4150
law 4178
subst 4175 4150 4173 4177 4179
= 4171 42
refl 4170
law 4182
subst 4181 56 61 711 4183
subst 4172 4173 4150 4180 4184
mulS 5 1
law 4186
subst 4169 4170 4150 4185 4187
intro 4188
gen 4189
mp 4153 4167 4190
gen 4191
mp 64 4148 4192
intro 4193
* 6 170
+ 4149 170
= 4195 4196
imp 58 4197
all 4198
* 170 0
+ 4154 0
= 4200 4201
ind 58
* 6 0
= 4204 1
+ 4056 0
= 1 4206
add0 4154
law 4208
refl 4201
law 4210
subst 4207 4201 4154 4209 4211
= 1 4056
refl 4154
law 4214
subst 4213 4154 0 4165 4215
subst 901 4154 4201 4212 4216
mul0 170
law 4218
subst 4205 0 4201 4217 4219
mp 4202 4203 4220
* 145 6
= 4222 1
+ 55 6
+ 2285 145
= 4225 1
+ 57 6
+ 66 5
+ 4228 145
= 4229 1
+ 57 5
s 4231
+ 4228 17
s 4233
= 4234 1
+ 4170 1
s 4236
+ 4171 5
s 4238
= 4239 1
+ 4170 170
+ 4171 6
= 4242 3162
= 1 4168
refl 4149
law 4245
subst 4244 4149 4170 4187 4246
refl 4241
law 4248
subst 4243 4170 4149 4247 4249
= 1 4242
addS 4170 1
law 4252
subst 4251 4241 4237 4253 4249
subst 4240 4241 4196 4250 4254
= 4234 170
+ 4228 1
+ 312 5
= 4257 4258
+ 276 5
+ 4260 1
+ 277 5
= 4261 4262
all 4263
spec 29 56 711
spec 4264 1 4265
spec 4259 5 4266
refl 4232
law 4268
subst 4256 4231 4236 4267 4269
subst 4235 4237 4196 4255 4270
addS 57 5
law 4272
subst 4230 4232 4196 4271 4273
= 4225 3166
refl 4224
law 4276
subst 4275 55 57 711 4277
subst 4226 4227 4196 4274 4278
mulS 6 1
law 4280
subst 4223 4224 4196 4279 4281
intro 4282
gen 4283
mp 4199 4221 4284
gen 4285
mp 60 4194 4286
intro 4287
* 51 170
= 4289 170
imp 53 4290
all 4291
* 51 0
= 4293 0
ind 53
mul0 51
law 4296
mp 4294 4295 4297
* 51 6
= 4299 1
+ 52 51
+ 337 51
= 4302 1
+ 52 0
s 4304
s 1951
= 4306 1
s 52
= 450 170
refl 4308
law 4310
subst 4309 52 1 711 4311
= 4306 170
add0 52
law 4314
refl 4305
law 4316
subst 4313 4304 52 4315 4317
subst 4307 4308 170 4312 4318
addS 52 0
law 4320
subst 4303 4305 170 4319 4321
mulS 51 1
law 4323
subst 4300 4301 170 4322 4324
intro 4325
gen 4326
mp 4292 4298 4327
mp 54 4288 4328
intro 4329
* 0 170
= 4331 0
imp 49 4332
all 4333
* 0 0
= 4335 0
ind 49
mul0 0
law 4338
mp 4336 4337 4339
* 0 6
= 4341 1
+ 48 0
+ 4158 0
= 4344 1
add0 48
law 4346
subst 4345 48 0 711 4347
mulS 0 1
law 4349
subst 4342 4343 0 4348 4350
intro 4351
gen 4352
mp 4334 4340 4353
mp 50 4330 4354
intro 4355
= 99 25
imp 4357 986
= 114 8
imp 4359 1073
all 4360
spec 40 17 711
spec 4361 5 4362
spec 4358 1 4363
= 121 1
= 3272 1
spec 14 5 2924
subst 4366 13 8 4367 711
subst 4365 42 8 4368 3315
mp 36 4364 4369
intro 4370
gen 4371
gen 4372
gen 4373
mp 47 4356 4374
intro 4375
+ 17 170
= 4377 3160
imp 4378 37
imp 38 4379
all 4380
= 1987 1990
imp 4382 90
ind 38
subst 3984 1990 1 2933 711
subst 253 1987 1 4385 3181
intro 4386
mp 4383 4384 4387
= 3267 9
inj 25 8
law 4390
+ 98 6
= 4392 1
subst 4393 3160 9 4137 711
= 1 4392
addS 17 1
law 4396
refl 4377
law 4398
subst 4395 4377 3267 4397 4399
subst 3270 4377 9 4394 4400
mp 4389 4391 4401
mp 36 711 4402
intro 4403
intro 4404
gen 4405
mp 4381 4388 4406
gen 4407
gen 4408
mp 41 4376 4409
intro 4410
+ 98 18
= 4412 1
+ 4007 5
= 4414 1
+ 3796 1
+ 17 98
+ 4417 1
+ 17 99
= 4418 4419
spec 3774 17 3775
spec 4420 1 4421
= 4414 13
spec 3283 5 3284
refl 19
law 4425
subst 4423 18 3796 4424 4426
subst 4415 4416 31 4422 4427
= 1 4414
+ 4007 1
+ 98 25
= 4430 4431
= 3908 3817
all 4433
spec 23 17 711
spec 4434 5 4435
spec 4432 1 4436
subst 4429 19 20 4437 4426
subst 4413 19 31 4428 4438
gen 4439
gen 4440
gen 4441
mp 35 4411 4442
intro 4443
+ 17 13
+ 121 17
= 1 4446
spec 4434 1 4435
spec 3773 5 4448
refl 26
law 4450
subst 4447 26 4445 4449 4451
= 4412 99
refl 20
law 4454
subst 4453 8 13 3192 4455
subst 4413 4445 26 4452 4456
subst 4415 20 26 4457 4437
gen 4458
gen 4459
gen 4460
mp 30 4444 4461
intro 4462
+ 18 170
+ 17 3160
= 4464 4465
imp 21 4466
all 4467
+ 8 0
+ 5 1990
= 4469 4470
ind 21
+ 18 0
= 4473 1
= 18 25
= 1 1987
refl 1990
law 4477
subst 4476 1990 1 2933 4478
refl 8
law 4480
subst 4475 1 1990 4479 4481
add0 8
law 4483
subst 4474 8 4470 4482 4484
mp 4471 4472 4485
+ 4007 6
= 4487 1
s 19
s 4414
= 4490 1
s 20
s 4412
= 4493 1
+ 17 9
+ 98 4090
= 4496 99
= 1 3174
subst 4498 3160 9 4137 3240
refl 4495
law 4500
subst 4497 9 3160 4499 4501
= 1 4496
addS 17 8
law 4504
subst 4503 4495 4492 4505 4501
subst 4494 4495 4465 4502 4506
= 4490 170
refl 4489
law 4509
subst 4508 19 20 711 4510
subst 4491 4492 4465 4507 4511
addS 18 1
law 4513
subst 4488 4489 4465 4512 4514
intro 4515
gen 4516
mp 4468 4486 4517
gen 4518
gen 4519
mp 24 4463 4520
intro 4521
+ 170 5
= 3160 4523
imp 14 4524
all 4525
= 1990 2
ind 14
+ 0 5
= 1 4529
refl 2
law 4531
subst 4530 2 1 3994 4532
subst 3982 1 2 4533 2933
mp 4527 4528 4534
= 4090 1
s 13
+ 6 17
= 1 4538
spec 11 1 711
spec 10 5 4540
refl 4523
law 4542
subst 4539 4523 4537 4541 4543
= 4090 170
refl 9
law 4546
subst 4545 8 13 711 4547
subst 4536 4537 4523 4544 4548
subst 3175 9 4523 4549 4137
intro 4550
gen 4551
mp 4526 4535 4552
gen 4553
mp 16 4522 4554
intro 4555
+ 6 170
s 3160
= 4557 4558
imp 10 4559
all 4560
+ 170 0
= 4562 2929
ind 10
+ 6 0
= 4565 1
subst 3113 1 1990 4479 3136
add0 170
law 4568
subst 4566 170 2929 4567 4569
mp 4563 4564 4570
+ 145 6
= 4572 1
s 7
s 3176
= 4575 1
s 9
s 4090
= 4578 170
refl 4577
law 4580
subst 4579 9 3160 4499 4581
= 4575 170
refl 4574
law 4584
subst 4583 7 9 711 4585
subst 4576 4577 4558 4582 4586
addS 6 1
law 4588
subst 4573 4574 4558 4587 4589
intro 4590
gen 4591
mp 4561 4571 4592
gen 4593
mp 12 4556 4594
intro 4595
+ 0 170
= 4597 170
imp 3 4598
all 4599
+ 0 0
= 4601 0
ind 3
add0 0
law 4604
mp 4602 4603 4605
+ 0 6
= 4607 1
s 2
s 4529
= 4610 170
refl 4609
law 4612
subst 4611 2 1 711 4613
addS 0 1
law 4615
subst 4608 4609 170 4614 4616
intro 4617
gen 4618
mp 4600 4606 4619
mp 4 4596 4620"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 + n2) = (Nat.succ 0)) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = 0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n3) + n5) = (((Nat.succ (Nat.succ 0)) * n1) + n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n3)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) * n5) + n4) = n3) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n0 + n2) = (Nat.succ 0))) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = 0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n3) + n5) = (((Nat.succ (Nat.succ 0)) * n1) + n0)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n3)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n5 : Nat, ((((Nat.succ (Nat.succ 0)) * n5) + n4) = n3))))) → (n4 = n0)))))))))) :=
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
