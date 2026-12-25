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
v n2
= 4 5
imp 3 6
v n0
+ 1 8
= 9 2
bot
imp 10 11
all 12
imp 13 11
s 5
+ 15 8
= 16 2
imp 17 11
all 18
imp 19 11
* 2 8
+ 21 5
v n3
= 22 23
imp 24 11
all 25
imp 26 11
imp 27 11
imp 20 28
imp 29 11
imp 14 30
imp 31 11
imp 7 32
imp 33 11
= 8 5
imp 3 35
s 4
+ 37 8
= 38 2
imp 39 11
all 40
imp 41 11
+ 21 4
= 43 23
imp 44 11
all 45
imp 46 11
imp 47 11
imp 42 48
imp 49 11
imp 14 50
imp 51 11
imp 36 52
imp 53 11
= 4 8
imp 54 55
imp 34 56
all 57
all 58
all 59"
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
= 17 0
= 5 107
imp 274 275
= 202 107
imp 277 89
all 278
imp 279 89
= 155 107
imp 281 89
all 282
imp 283 89
* 107 1
+ 285 17
= 286 122
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
imp 280 293
imp 294 89
imp 276 295
imp 296 89
= 1 107
imp 274 298
= 7 107
imp 300 89
all 301
imp 302 89
+ 285 5
= 304 122
imp 305 89
all 306
imp 307 89
imp 308 89
imp 303 309
imp 310 89
imp 280 311
imp 312 89
imp 299 313
imp 314 89
imp 315 99
imp 297 316
all 317
all 318
all 319
all 320
s 51
= 322 0
= 1 17
imp 323 324
= 202 322
imp 326 89
all 327
imp 328 89
= 7 322
imp 330 89
all 331
imp 332 89
* 322 1
+ 334 5
= 335 107
imp 336 89
all 337
imp 338 89
imp 339 89
imp 333 340
imp 341 89
imp 329 342
imp 343 89
imp 325 344
imp 345 89
= 5 17
imp 323 347
= 155 322
imp 349 89
all 350
imp 351 89
+ 334 17
= 353 107
imp 354 89
all 355
imp 356 89
imp 357 89
imp 352 358
imp 359 89
imp 329 360
imp 361 89
imp 348 362
imp 363 89
= 17 107
imp 323 365
= 240 322
imp 367 89
all 368
imp 369 89
+ 334 107
= 371 122
imp 372 89
all 373
imp 374 89
imp 375 89
imp 370 376
imp 377 89
imp 329 378
imp 379 89
imp 366 380
imp 381 89
imp 323 298
= 335 122
imp 384 89
all 385
imp 386 89
imp 387 89
imp 333 388
imp 389 89
imp 329 390
imp 391 89
imp 383 392
imp 393 89
imp 394 262
imp 382 395
= 5 122
imp 323 397
= 353 218
imp 399 89
all 400
imp 401 89
imp 402 89
imp 352 403
imp 404 89
imp 329 405
imp 406 89
imp 398 407
imp 408 89
= 1 122
imp 323 410
= 335 218
imp 412 89
all 413
imp 414 89
imp 415 89
imp 333 416
imp 417 89
imp 329 418
imp 419 89
imp 411 420
imp 421 89
imp 422 99
imp 409 423
all 424
= 5 218
imp 274 426
v n6
= 286 428
imp 429 89
all 430
imp 431 89
imp 432 89
imp 284 433
imp 434 89
imp 280 435
imp 436 89
imp 427 437
imp 438 89
= 1 218
imp 274 440
= 304 428
imp 442 89
all 443
imp 444 89
imp 445 89
imp 303 446
imp 447 89
imp 280 448
imp 449 89
imp 441 450
imp 451 89
imp 452 99
imp 439 453
all 454
all 455
hyp
spec 320 17 457
spec 456 322 458
spec 425 5 459
spec 396 1 460
mp 364 461 457
mp 346 462 457
intro 463
intro 464
gen 465
gen 466
gen 467
intro 468
imp 274 89
= 240 122
imp 471 89
all 472
imp 473 89
imp 474 288
imp 475 89
= 155 122
imp 477 89
all 478
imp 479 89
* 122 1
+ 481 17
= 482 218
imp 483 89
all 484
imp 485 89
imp 486 89
imp 480 487
imp 488 89
= 107 17
imp 244 484
imp 491 89
imp 490 89
imp 99 493
= 217 218
imp 495 89
all 496
imp 497 89
+ 255 107
= 499 218
imp 500 89
imp 498 501
imp 502 89
+ 219 1
= 504 428
imp 505 89
all 506
imp 507 89
* 218 17
+ 509 122
= 510 428
imp 511 89
imp 508 512
imp 513 89
= 7 428
imp 515 89
all 516
imp 517 89
* 218 5
+ 519 1
= 520 428
imp 521 89
imp 518 522
imp 523 89
= 122 1
imp 525 89
imp 37 526
imp 527 89
imp 524 528
imp 514 529
s 428
+ 531 1
v n7
= 532 533
imp 534 89
all 535
imp 536 89
* 428 107
+ 538 218
= 539 533
imp 540 89
imp 537 541
imp 542 89
= 7 533
imp 544 89
all 545
imp 546 89
* 428 5
+ 548 1
= 549 533
imp 550 89
imp 547 551
imp 552 89
= 218 1
imp 554 89
imp 261 555
imp 556 89
imp 553 557
imp 543 558
all 559
v n8
= 240 561
imp 562 89
all 563
imp 564 89
* 533 122
+ 566 17
= 567 561
imp 568 89
imp 565 569
imp 570 89
= 7 561
imp 572 89
all 573
imp 574 89
* 533 5
+ 576 1
= 577 561
imp 578 89
imp 575 579
imp 580 89
= 122 5
imp 582 263
imp 583 89
imp 581 584
imp 571 585
all 586
all 587
v n9
= 240 589
imp 590 89
all 591
imp 592 89
* 561 107
+ 594 17
= 595 589
imp 596 89
imp 593 597
imp 598 89
= 7 589
imp 600 89
all 601
imp 602 89
* 561 5
+ 604 1
= 605 589
imp 606 89
imp 603 607
imp 608 89
imp 609 265
imp 599 610
all 611
all 612
all 613
v n10
= 246 615
imp 616 89
imp 244 617
imp 618 89
= 256 615
imp 620 89
imp 254 621
imp 622 89
imp 623 265
imp 619 624
all 625
all 626
all 627
all 628
spec 272 218 457
spec 629 122 630
spec 614 5 631
spec 588 107 632
spec 560 1 633
spec 530 17 634
mp 503 635 457
mp 492 636 457
mp 490 457 457
intro 638
intro 639
mp 494 637 640
intro 641
dne 642
intro 643
mp 244 457 457
mp 483 645 457
intro 646
mp 492 644 647
mp 490 457 648
intro 649
gen 650
mp 485 457 651
intro 652
dne 653
intro 654
mp 486 457 457
intro 656
intro 657
mp 488 457 658
intro 659
dne 660
mp 486 655 661
intro 662
mp 480 457 457
intro 664
intro 665
mp 488 457 666
intro 667
dne 668
mp 480 663 669
intro 670
= 202 122
imp 672 89
all 673
imp 674 89
= 107 0
imp 676 397
imp 675 489
imp 678 89
imp 677 679
mp 678 457 457
intro 681
intro 682
mp 680 457 683
intro 684
dne 685
= 0 107
imp 687 89
= 2 122
imp 689 89
all 690
imp 691 89
= 0 1
imp 693 89
imp 694 206
imp 97 695
spec 196 0 457
spec 696 107 697
spec 97 107 457
mp 692 698 699
refl 0
law 701
subst 177 0 107 457 702
mp 676 457 703
intro 704
mp 688 700 705
mp 675 686 706
mp 489 671 707
intro 708
mp 474 457 457
mp 287 710 457
intro 711
mp 476 709 712
mp 37 457 713
intro 714
gen 715
mp 289 457 716
intro 717
dne 718
intro 719
mp 290 457 457
intro 721
intro 722
mp 292 457 723
intro 724
dne 725
mp 290 720 726
intro 727
mp 284 457 457
intro 729
intro 730
mp 292 457 731
intro 732
dne 733
mp 284 728 734
intro 735
mp 294 457 457
intro 737
intro 738
mp 296 457 739
intro 740
dne 741
= 0 17
imp 743 89
= 2 107
imp 745 89
all 746
imp 747 89
spec 696 17 697
spec 97 17 457
mp 748 749 750
subst 177 0 17 457 702
mp 274 457 752
intro 753
mp 744 751 754
mp 280 742 755
mp 293 736 756
mp 99 457 757
intro 758
= 1 5
mp 299 457 457
intro 761
intro 762
mp 314 457 763
intro 764
dne 765
mp 274 766 457
refl 1
law 768
subst 760 1 107 767 769
mp 276 457 457
intro 771
intro 772
mp 296 457 773
intro 774
dne 775
mp 274 776 457
subst 262 107 1 770 777
mp 99 457 778
intro 779
mp 470 759 780
intro 781
dne 782
intro 783
intro 784
gen 785
gen 786
gen 787
gen 788
mp 321 469 789
intro 790
= 218 179
imp 792 89
all 793
= 202 218
imp 795 89
all 796
imp 797 89
spec 207 122 457
= 202 239
imp 800 89
all 801
imp 802 89
= 202 216
imp 804 89
all 805
imp 806 89
= 217 5
imp 808 89
all 809
imp 810 89
imp 811 206
imp 807 812
= 202 17
imp 814 89
all 815
imp 816 89
imp 103 206
imp 817 818
all 819
spec 120 51 457
spec 820 154 821
spec 813 122 822
= 202 6
imp 824 89
all 825
imp 826 89
imp 97 827
spec 161 0 457
spec 828 17 829
mp 748 830 750
mp 803 823 831
intro 645
intro 833
mp 249 457 834
intro 835
dne 836
mp 244 832 837
mp 798 799 838
= 122 17
imp 261 89
imp 840 841
imp 842 89
= 217 6
imp 844 89
all 845
imp 846 89
* 179 122
+ 848 107
= 849 428
imp 850 89
imp 847 851
imp 852 89
* 179 17
+ 854 5
= 855 428
imp 856 89
imp 159 857
imp 858 89
= 108 218
imp 860 89
all 861
imp 862 89
+ 218 1
= 864 107
imp 865 89
all 866
imp 867 89
+ 428 1
= 869 5
imp 870 89
all 871
imp 872 89
= 8 428
imp 874 89
all 875
imp 876 89
imp 877 554
imp 873 878
spec 200 122 457
spec 879 17 880
= 240 154
imp 882 89
all 883
imp 884 89
* 6 107
+ 886 17
= 887 533
+ 58 122
= 889 533
= 8 122
imp 891 89
all 892
imp 893 89
imp 890 894
imp 888 895
imp 885 896
= 217 239
imp 898 89
all 899
imp 900 89
* 154 5
+ 902 107
= 903 561
* 154 1
+ 905 218
= 906 561
imp 907 190
imp 904 908
imp 901 909
all 910
= 504 216
imp 912 89
all 913
imp 914 89
* 239 5
+ 916 122
= 917 589
* 239 1
+ 919 17
= 920 589
imp 921 190
imp 918 922
imp 915 923
all 924
all 925
= 225 615
= 228 615
imp 928 190
imp 927 929
imp 223 930
all 931
all 932
all 933
v n11
= 225 935
= 228 935
imp 937 190
imp 936 938
imp 223 939
all 940
all 941
all 942
all 943
spec 237 428 457
spec 944 1 945
spec 934 5 946
spec 926 107 947
spec 911 17 948
spec 897 122 949
mp 159 950 457
mp 856 951 457
mp 850 952 457
mp 868 881 953
= 504 154
imp 955 89
all 956
imp 957 89
* 6 218
+ 959 122
= 960 533
+ 58 17
= 962 533
imp 963 877
imp 961 964
imp 958 965
= 532 239
imp 967 89
all 968
imp 969 89
+ 902 218
= 971 561
+ 905 107
= 973 561
imp 974 190
imp 972 975
imp 970 976
all 977
s 533
+ 979 1
= 980 216
imp 981 89
all 982
imp 983 89
+ 916 428
= 985 589
imp 986 922
imp 984 987
all 988
all 989
spec 934 107 946
spec 990 5 991
spec 978 122 992
spec 966 17 993
mp 847 994 457
mp 850 995 457
mp 856 996 457
mp 863 954 997
mp 840 457 998
+ 848 5
= 849 1000
+ 1 122
= 1002 42
imp 1003 840
+ 1 218
= 1005 13
= 218 5
imp 1006 1007
all 1008
spec 46 107 457
spec 1009 5 1010
spec 1004 848 1011
= 960 1
= 533 1
= 887 962
refl 122
law 1016
subst 440 122 17 998 1017
refl 855
law 1019
subst 1015 17 122 1018 1020
= 1 887
subst 1022 855 428 457 1020
subst 1014 855 1000 1021 1023
subst 1013 428 1000 1024 457
mp 1001 1012 1025
mp 261 999 1026
intro 1027
intro 1028
mp 856 457 457
intro 1030
intro 1031
mp 858 457 1032
intro 1033
dne 1034
mp 856 1029 1035
intro 1036
mp 159 457 457
intro 1038
intro 1039
mp 858 457 1040
intro 1041
dne 1042
mp 159 1037 1043
intro 1044
= 240 5
imp 1046 89
all 1047
imp 1048 89
* 1 107
+ 1050 17
= 1051 533
imp 1052 89
imp 1049 1053
imp 1054 89
subst 1055 218 179 457 457
mp 859 1045 1056
intro 1057
mp 850 457 457
intro 1059
intro 1060
mp 852 457 1061
intro 1062
dne 1063
mp 850 1058 1064
intro 1065
mp 847 457 457
intro 1067
intro 1068
mp 852 457 1069
intro 1070
dne 1071
mp 847 1066 1072
intro 1073
= 504 5
imp 1075 89
all 1076
imp 1077 89
* 1 218
+ 1079 122
= 1080 533
imp 1081 89
imp 1078 1082
imp 1083 89
subst 1084 218 179 457 457
mp 853 1074 1085
mp 843 457 1086
intro 1087
gen 1088
mp 794 839 1089
intro 1090
dne 1091
intro 1092
intro 1093
gen 1094
gen 1095
gen 1096
gen 1097
gen 1098
gen 1099
mp 273 791 1100
intro 1101
* 219 17
+ 1103 122
s 1104
+ 1105 1
= 1106 1104
imp 1107 89
all 1108
imp 1109 89
spec 167 225 457
* 219 5
+ 1112 107
+ 1113 1
= 1114 1104
imp 1115 89
all 1116
imp 1117 89
= 1106 1113
imp 1119 89
all 1120
imp 1121 89
* 531 107
+ 1123 218
s 1124
+ 1125 1
* 531 17
+ 1127 122
= 1126 1128
imp 1129 89
all 1130
imp 1131 89
+ 1128 1
= 1133 5
imp 1134 89
all 1135
imp 1136 89
= 1126 5
imp 1138 89
all 1139
imp 1140 89
imp 1137 1141
imp 1132 1142
* 979 122
+ 1144 428
s 1145
+ 1146 1
= 1147 17
imp 1148 89
all 1149
imp 1150 89
= 1147 5
imp 1152 89
all 1153
imp 1154 89
imp 103 1155
imp 1151 1156
all 1157
s 225
spec 120 1159 457
spec 1158 228 1160
spec 1143 225 1161
+ 1103 219
+ 1163 1
= 1164 1113
imp 1165 89
all 1166
imp 1167 89
= 1106 1163
imp 1169 89
all 1170
imp 1171 89
+ 1123 531
= 1126 1173
imp 1174 89
all 1175
imp 1176 89
+ 1173 1
= 1178 5
imp 1179 89
all 1180
imp 1181 89
imp 1182 1141
imp 1177 1183
+ 224 216
spec 1158 1185 1160
spec 1184 228 1186
+ 1103 216
+ 1188 1
= 1189 1163
imp 1190 89
all 1191
imp 1192 89
= 1106 1188
imp 1194 89
all 1195
imp 1196 89
+ 1123 219
= 1126 1198
imp 1199 89
all 1200
imp 1201 89
+ 1198 1
= 1203 5
imp 1204 89
all 1205
imp 1206 89
imp 1207 1141
imp 1202 1208
+ 224 239
spec 1158 1210 1160
spec 1209 1185 1211
= 1159 1210
= 1105 1
imp 1214 1141
spec 105 1159 457
spec 1215 1210 1216
= 1 1188
addS 224 107
law 1219
refl 1210
law 1221
subst 1218 1210 1159 1220 1222
mp 1213 1217 1223
mp 1197 1212 1224
+ 1103 1
= 1226 1103
imp 1227 89
all 1228
imp 1229 89
+ 1123 1
= 1231 1123
imp 1232 89
all 1233
imp 1234 89
+ 1123 5
= 1203 1236
imp 1237 89
all 1238
imp 1239 89
imp 1078 1240
imp 1235 1241
+ 1144 1
= 1243 1144
imp 1244 89
all 1245
imp 1246 89
+ 1144 17
+ 1248 1
+ 1144 5
= 1249 1250
imp 1251 89
all 1252
imp 1253 89
imp 103 1254
imp 1247 1255
all 1256
s 561
* 1258 218
+ 1259 1
= 1260 107
imp 1261 89
all 1262
imp 1263 89
+ 1259 17
+ 1265 1
= 1266 130
imp 1267 89
all 1268
imp 1269 89
imp 103 1270
imp 1264 1271
all 1272
all 1273
spec 139 224 457
spec 1274 224 1275
spec 1257 239 1276
spec 1242 216 1277
spec 92 224 457
mp 1230 1278 1279
mp 223 1280 457
mp 1193 1225 1281
mp 1172 1187 1282
+ 1112 1
= 1284 1113
imp 1285 89
all 1286
imp 1287 89
= 1164 1112
imp 1289 89
all 1290
imp 1291 89
= 1178 1127
imp 1293 89
all 1294
imp 1295 89
+ 1127 1
= 1297 5
imp 1298 89
all 1299
imp 1300 89
imp 1301 1182
imp 1296 1302
+ 1144 979
+ 1304 1
= 1305 17
imp 1306 89
all 1307
imp 1308 89
= 1305 5
imp 1310 89
all 1311
imp 1312 89
imp 103 1313
imp 1309 1314
all 1315
spec 120 1185 457
spec 1316 227 1317
spec 1303 228 1318
* 219 154
+ 1320 1
= 1321 1112
imp 1322 89
all 1323
imp 1324 89
= 1164 1320
imp 1326 89
all 1327
imp 1328 89
* 531 239
= 1178 1330
imp 1331 89
all 1332
imp 1333 89
+ 1330 1
= 1335 5
imp 1336 89
all 1337
imp 1338 89
imp 1339 1182
imp 1334 1340
* 216 6
spec 1316 1342 1317
spec 1341 227 1343
= 1185 1342
= 1163 1
imp 1346 1182
spec 105 1185 457
spec 1347 1342 1348
= 1 1320
mulS 216 5
law 1351
refl 1342
law 1353
subst 1350 1342 1185 1352 1354
mp 1345 1349 1355
mp 1329 1344 1356
= 504 219
imp 1358 89
all 1359
imp 1360 89
= 532 531
imp 1362 89
all 1363
imp 1364 89
* 531 5
= 1335 1366
imp 1367 89
all 1368
imp 1369 89
imp 1049 1370
imp 1365 1371
= 980 979
imp 1373 89
all 1374
imp 1375 89
* 979 17
+ 1377 1
* 979 5
= 1378 1379
imp 1380 89
all 1381
imp 1382 89
imp 103 1383
imp 1376 1384
all 1385
+ 1258 1
= 1387 107
imp 1388 89
all 1389
imp 1390 89
* 1258 17
+ 1392 1
= 1393 143
imp 1394 89
all 1395
imp 1396 89
imp 103 1397
imp 1391 1398
all 1399
all 1400
spec 152 216 457
spec 1401 216 1402
spec 1386 6 1403
spec 1372 1 1404
spec 92 216 457
mp 1361 1405 1406
mp 172 1407 457
mp 1325 1357 1408
mp 1292 1319 1409
= 228 228
spec 1286 17 457
refl 228
law 1413
mp 1411 1412 1414
intro 1415
mp 1288 1410 1416
mp 1168 1283 1417
mp 1122 1162 1418
= 228 225
= 1113 1
imp 1421 1137
spec 105 228 457
spec 1422 225 1423
= 1 1104
refl 225
law 1426
subst 1425 225 218 457 1427
subst 1421 218 225 1428 457
mp 1420 1424 1429
mp 1118 1419 1430
mp 1110 1111 1431
intro 1432
imp 190 89
spec 214 1 457
spec 213 5 1435
mp 1434 1436 457
mp 172 1433 1437
intro 1438
dne 1439
intro 1440
intro 1441
intro 1442
gen 1443
gen 1444
gen 1445
gen 1446
gen 1447
gen 1448
mp 238 1102 1449
intro 1450
imp 760 89
spec 196 1 457
spec 195 5 1453
imp 116 89
= 8 107
imp 1456 89
all 1457
imp 1458 89
imp 1455 1459
spec 192 5 457
spec 1460 1 1461
mp 186 1462 457
mp 190 1454 1463
imp 262 116
spec 105 5 457
spec 1465 1 1466
subst 760 1 5 457 769
mp 99 1467 1468
mp 103 457 1469
intro 1470
mp 1452 1464 1471
intro 1472
gen 1473
gen 1474
mp 215 1451 1475
intro 1476
spec 184 1 457
imp 206 694
spec 175 0 457
spec 1479 1 1480
mp 206 1481 457
subst 760 1 0 457 769
mp 693 1482 1483
intro 1484
mp 178 1478 1485
intro 1486
gen 1487
mp 208 1477 1488
intro 1489
= 155 17
imp 1491 89
all 1492
imp 1493 89
spec 167 5 457
= 240 17
imp 1496 89
all 1497
imp 1498 89
imp 103 1049
imp 1499 1500
= 217 17
imp 1502 89
all 1503
imp 1504 89
imp 103 811
imp 1505 1506
all 1507
spec 120 6 457
spec 1508 1 1509
spec 1501 5 1510
imp 263 1049
imp 116 1512
spec 196 5 457
spec 1513 1 1514
mp 103 1515 457
mp 173 1516 457
mp 172 1511 1517
mp 190 1518 457
mp 1494 1495 1519
intro 1520
dne 1521
intro 1522
intro 1523
gen 1524
gen 1525
mp 201 1490 1526
intro 1527
mp 178 1478 457
= 217 107
imp 1530 89
all 1531
imp 1532 89
spec 1531 1 457
+ 216 5
= 1535 1
= 1 128
refl 130
law 1538
subst 1537 130 17 457 1539
refl 17
law 1541
subst 298 17 130 1540 1542
= 1535 123
refl 5
law 1545
subst 324 5 179 457 1546
+ 1 107
+ 51 1548
+ 107 179
+ 122 6
= 1 1551
= 1551 1
+ 107 202
+ 51 5
+ 122 1555
= 1556 1
+ 51 108
+ 122 5
+ 51 1559
= 1560 202
= 123 1002
spec 15 107 457
spec 1562 1 1563
refl 1558
law 1565
subst 1561 108 1548 1564 1566
+ 122 202
+ 51 123
= 1568 1569
+ 218 8
+ 5 864
= 1571 1572
all 1573
spec 34 107 457
spec 1574 51 1575
spec 1570 1 1576
subst 1557 1558 1549 1567 1577
= 1551 123
= 6 1
+ 1 51
spec 15 1 457
spec 14 51 1582
+ 5 51
= 1 1584
= 1584 1
+ 1 0
s 1587
+ 5 0
s 1589
= 1590 179
add0 1
law 1592
refl 1588
law 1594
subst 1591 1587 1 1593 1595
addS 1 0
law 1597
subst 1586 1588 179 1596 1598
refl 1581
law 1600
subst 1585 1581 179 1599 1601
subst 1580 1581 202 1583 1602
refl 1550
law 1604
subst 1579 179 202 1603 1605
subst 1553 1554 1549 1578 1606
subst 1552 1550 1549 1607 1605
+ 51 107
+ 1609 1
+ 51 122
+ 1611 5
= 1612 1
+ 1611 1
= 1614 1569
+ 1555 1
+ 51 8
= 1616 1617
all 1618
spec 23 51 457
spec 1619 107 1620
spec 1615 1 1621
subst 1613 1558 1549 1567 1622
= 1535 13
= 216 1
+ 107 51
spec 1562 51 1563
+ 122 51
= 1 1628
= 1628 1
+ 107 0
s 1631
+ 122 0
s 1633
= 1634 179
add0 107
law 1636
refl 1632
law 1638
subst 1635 1631 107 1637 1639
addS 107 0
law 1641
subst 1630 1632 239 1640 1642
refl 1626
law 1644
subst 1629 1626 239 1643 1645
subst 1625 1626 1609 1627 1646
refl 240
law 1648
subst 1624 239 1609 1647 1649
subst 1536 1610 1549 1623 1650
subst 1536 1549 1550 1608 1651
subst 1544 179 5 1547 1652
subst 1536 130 17 1543 1653
mp 1496 1534 1654
intro 1655
mp 1533 457 1656
intro 1657
gen 1658
mp 182 1529 1659
intro 1660
dne 1661
mp 1499 457 1662
intro 1663
= 107 1
= 107 108
= 1 1631
+ 17 0
add0 17
law 1669
refl 1668
law 1671
subst 1667 1668 17 1670 1672
subst 1666 0 1 1483 1673
subst 1665 25 5 457 1674
mp 37 457 1675
intro 1676
dne 1677
mp 1499 457 1678
intro 1679
mp 178 1664 1680
intro 1681
dne 1682
mp 1499 457 1683
intro 1684
gen 1685
mp 102 457 1686
intro 1687
dne 1688
intro 1689
intro 1690
gen 1691
gen 1692
mp 197 1528 1693
intro 1694
imp 172 89
= 8 154
imp 1697 89
all 1698
imp 1699 89
imp 1696 1700
all 1701
imp 192 1702
all 1703
imp 97 89
= 8 0
imp 1706 89
all 1707
imp 1708 89
imp 1705 1709
all 1710
ind 192
spec 97 1 457
mp 97 457 1713
intro 1714
dne 1715
intro 1716
gen 1717
mp 1711 1712 1718
= 25 239
imp 1720 89
all 1721
imp 1722 89
= 8 216
imp 1724 89
all 1725
imp 1726 89
spec 161 1 457
spec 160 17 1728
= 123 5
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1734 894
spec 1735 1 457
imp 1733 847
spec 161 17 457
spec 1737 1 1738
mp 116 1739 457
subst 811 179 5 1547 1740
mp 1499 457 1741
intro 1742
mp 1455 1736 1743
mp 1459 1729 1744
subst 1727 179 5 1547 1745
mp 1723 457 1746
intro 1747
gen 1748
mp 182 1529 1749
intro 1750
dne 1751
mp 1700 457 1752
intro 1753
= 8 239
imp 1755 89
all 1756
imp 1757 89
spec 97 6 457
subst 1758 0 1 1483 1759
mp 1700 457 1760
intro 1761
mp 178 1754 1762
intro 1763
dne 1764
intro 1765
gen 1766
intro 1767
gen 1768
mp 1704 1719 1769
mp 193 1695 1770
intro 1771
= 179 0
imp 1773 89
= 6 179
imp 1775 89
all 1776
imp 1777 89
imp 1774 1778
imp 184 1779
all 1780
= 0 0
imp 1782 89
= 0 179
imp 1784 89
all 1785
imp 1786 89
imp 1783 1787
ind 184
mp 1782 457 702
intro 1790
dne 1791
intro 1792
mp 1788 1789 1793
= 179 179
spec 1776 1 457
refl 179
law 1797
mp 1795 1796 1798
intro 1799
intro 1800
intro 1801
gen 1802
mp 1781 1794 1803
mp 185 1772 1804
intro 1805
mp 172 1511 457
spec 105 1 457
spec 104 5 1808
subst 324 5 1 457 1546
mp 760 1809 1810
mp 190 1807 1811
mp 1494 1495 1812
intro 1813
intro 1814
gen 1815
gen 1816
mp 176 1806 1817
intro 1818
nz 1
law 1820
+ 5 179
= 1822 1589
+ 1 6
= 1824 1587
= 6 0
imp 1825 1826
+ 1 154
= 1828 13
= 154 5
imp 1829 1830
all 1831
spec 46 179 457
spec 1832 0 1833
spec 1827 5 1834
+ 17 6
= 1836 1
+ 154 5
= 1838 1
= 1 1668
add0 5
law 1841
refl 1589
law 1843
subst 1840 1589 5 1842 1844
subst 1839 5 1589 1845 457
+ 51 13
= 1 1838
+ 51 17
+ 1849 5
= 1850 1
+ 51 18
= 1852 202
= 25 42
spec 15 5 457
spec 1854 1 1855
refl 1617
law 1857
subst 1853 8 13 1856 1858
+ 1849 1
+ 51 25
= 1860 1861
spec 1619 5 1620
spec 1862 1 1863
subst 1851 1617 1847 1859 1864
= 1838 13
= 154 1
spec 1854 51 1855
+ 17 51
= 1 1869
= 1869 1
s 1668
= 1872 179
refl 1590
law 1874
subst 1873 1589 5 1842 1875
addS 5 0
law 1877
subst 1871 1590 6 1876 1878
refl 1584
law 1880
subst 1870 1584 6 1879 1881
subst 1867 1584 1555 1868 1882
refl 7
law 1884
subst 1866 6 1555 1883 1885
subst 1839 1616 1847 1865 1886
subst 1848 7 1847 1887 1885
+ 5 202
+ 17 1555
= 1890 1
+ 17 202
= 1892 1861
+ 107 8
+ 5 108
= 1894 1895
all 1896
spec 34 5 457
spec 1897 51 1898
spec 1893 1 1899
subst 1891 1617 1847 1859 1900
= 1836 25
refl 1822
law 1903
subst 1902 179 202 1603 1904
subst 1837 1889 1847 1901 1905
subst 1837 1847 7 1888 1906
subst 1837 7 1589 1846 1907
mp 1823 1835 1908
mp 1773 1821 1909
mp 89 457 1910
intro 1911
gen 1912
mp 165 457 1913
intro 1914
dne 1915
intro 1916
gen 1917
mp 168 1819 1918
intro 1919
spec 883 1 457
+ 239 5
= 1922 179
= 1 130
refl 25
law 1925
subst 1924 25 5 457 1926
subst 324 5 25 1927 1546
= 1922 1
+ 51 42
s 25
s 130
= 1 1932
= 1932 1
+ 42 51
+ 5 107
+ 1936 51
= 1937 1
+ 1 1849
= 1889 1617
spec 34 1 457
spec 33 51 1941
spec 1940 17 1942
+ 1 1869
+ 5 1626
= 1945 8
= 108 1548
spec 15 17 457
spec 1947 51 1948
refl 1944
law 1950
subst 1946 1869 1849 1949 1951
+ 1936 1
= 1953 1895
spec 23 1 457
spec 22 17 1955
spec 1954 51 1956
subst 1938 1944 1939 1952 1957
subst 1938 1939 1930 1943 1958
s 42
= 1 1937
+ 42 0
s 1962
+ 1936 0
s 1964
= 1965 179
add0 42
law 1967
refl 1963
law 1969
subst 1966 1962 42 1968 1970
addS 42 0
law 1972
subst 1938 1963 1960 1971 1973
refl 1935
law 1975
subst 1961 1935 1960 1974 1976
= 1932 179
spec 1947 1 1948
refl 1931
law 1980
subst 1978 25 42 1979 1981
subst 1934 1960 1935 1977 1982
subst 1934 1935 1930 1959 1983
subst 1933 1931 1930 1984 1981
+ 1609 5
= 1986 1
+ 51 130
= 1988 202
refl 1861
law 1990
subst 1989 25 42 1979 1991
= 1610 1558
spec 1619 17 1620
spec 1993 1 1994
subst 1987 1861 1930 1992 1995
= 1922 13
= 239 1
= 1 1626
= 1626 1
= 1632 179
refl 1872
law 2002
subst 2001 1668 17 1670 2003
addS 17 0
law 2005
subst 2000 1872 154 2004 2006
refl 1869
law 2008
subst 1999 1869 154 2007 2009
subst 1998 1869 1849 1949 2010
refl 155
law 2012
subst 1997 154 1849 2011 2013
subst 1929 1860 1930 1996 2014
subst 1929 1930 1931 1985 2015
subst 1923 25 5 1928 2016
mp 156 1921 2017
intro 2018
mp 885 457 2019
intro 2020
gen 2021
mp 102 457 2022
intro 2023
dne 2024
intro 2025
gen 2026
gen 2027
mp 162 1920 2028
intro 2029
* 218 107
+ 2031 1
= 2032 141
imp 2033 89
all 2034
imp 2035 89
* 428 122
+ 2037 1
= 2038 2031
imp 2039 89
all 2040
imp 2041 89
* 5 107
+ 2043 481
+ 2031 2044
= 2045 141
spec 2040 2044 457
* 17 122
+ 2048 64
+ 2037 2049
= 2050 1050
+ 218 5
+ 428 17
= 1 2053
refl 2052
law 2055
subst 2054 2052 122 457 2056
subst 440 122 2052 2057 1017
* 2053 5
+ 2048 2059
+ 2037 2060
* 2053 1
= 2061 2062
= 1 1559
refl 108
law 2065
subst 2064 108 17 457 2066
subst 298 17 108 2067 1542
= 2061 1
* 107 218
+ 2043 2070
+ 1079 2071
+ 64 2072
* 2052 108
* 2053 1559
= 1 2075
= 2075 1
+ 5 218
* 2078 1548
+ 17 428
+ 5 122
* 2080 2081
= 2082 1
+ 64 2043
+ 1079 2070
+ 2084 2085
* 5 17
+ 2087 2048
* 5 428
* 122 428
+ 2089 2090
+ 2088 2091
= 2092 1
+ 2043 2085
+ 64 2094
+ 2048 2091
+ 2087 2096
+ 2087 1
= 2097 2098
+ 2089 1
+ 2048 2100
+ 2048 1
+ 2089 2102
= 2101 2103
+ 2070 8
+ 2070 1
+ 5 2106
= 2105 2107
all 2108
spec 34 2043 457
spec 2109 1079 2110
spec 2104 2070 2111
refl 2095
law 2113
subst 2099 2094 2072 2112 2114
+ 2088 1
+ 2087 2102
= 2116 2117
* 17 107
+ 2119 5
+ 2120 1
+ 2119 8
= 2121 2122
all 2123
spec 23 64 457
spec 2124 2043 2125
spec 2118 2085 2126
subst 2093 2095 2073 2115 2127
* 5 1548
* 218 1548
+ 2129 2130
* 17 2081
* 428 2081
+ 2132 2133
= 2134 1
+ 2084 2130
+ 2088 2133
= 2137 2116
= 2133 1
* 218 1
+ 2140 2031
+ 548 2037
= 2142 1
+ 1079 2031
+ 2089 2037
= 2145 2100
* 428 1
* 1 428
= 2147 2148
spec 66 218 457
spec 2149 107 2150
refl 2144
law 2152
subst 2146 2031 2070 2151 2153
+ 1 2037
= 2142 2155
spec 2149 1 2150
refl 2141
law 2158
subst 2156 2140 1079 2157 2159
subst 2143 2144 2085 2154 2160
* 428 8
+ 548 2147
= 2162 2163
* 533 8
* 533 1
+ 576 2166
= 2165 2167
all 2168
spec 74 218 457
spec 2169 1 2170
spec 2164 107 2171
subst 2139 2141 2085 2161 2172
refl 2136
law 2174
subst 2138 2130 2085 2173 2175
+ 1 2133
= 2134 2177
= 2132 1
+ 59 2043
+ 69 2048
+ 1 2048
= 2181 2182
* 1 17
= 70 2184
spec 66 5 457
spec 2185 1 2186
refl 2180
law 2188
subst 2183 59 64 2187 2189
* 107 8
+ 143 285
= 2191 2192
all 2193
spec 74 5 457
spec 2194 1 2195
spec 72 107 2196
subst 2179 2180 2084 2190 2197
refl 2131
law 2199
subst 2178 2129 2084 2198 2200
subst 2135 2136 2086 2176 2201
* 2080 1
+ 70 2147
= 2203 2204
* 130 1
+ 285 59
= 2206 2207
all 2208
spec 80 5 457
spec 2209 218 2210
spec 2205 1548 2211
subst 2083 2131 2086 2202 2212
subst 2083 2086 2073 2128 2213
* 2078 108
* 2080 1559
= 2216 2203
refl 2215
law 2218
subst 2217 108 1548 1564 2219
* 1 1559
= 2075 2221
+ 1 428
= 869 2223
spec 15 218 457
spec 2224 5 2225
refl 2074
law 2227
subst 2222 2052 2078 2226 2228
subst 2077 2215 2079 2220 2229
subst 2077 2079 2073 2214 2230
subst 2076 2074 2073 2231 2228
+ 1079 2043
+ 64 2233
+ 2070 2234
+ 2089 2048
+ 2087 2236
+ 2090 2237
= 2238 1
+ 2070 2233
+ 64 2240
+ 2090 2236
+ 2087 2242
= 2243 2098
= 2242 1
+ 2070 2043
+ 1079 2246
+ 2090 2048
+ 2089 2248
= 2249 2100
+ 2090 1
+ 1 2090
= 2251 2252
spec 15 2070 457
spec 2253 2043 2254
refl 2247
law 2256
subst 2250 2246 2071 2255 2257
+ 2090 2100
+ 2089 2251
= 2259 2260
* 218 533
+ 2262 8
+ 2262 1
+ 5 2264
= 2263 2265
all 2266
spec 34 2070 457
spec 2267 1079 2268
spec 2261 2043 2269
subst 2245 2247 2072 2258 2270
refl 2241
law 2272
subst 2244 2240 2072 2271 2273
+ 2090 2098
+ 2087 2251
= 2275 2276
spec 2267 64 2268
spec 2277 2233 2278
subst 2239 2241 2073 2274 2279
* 2052 1
+ 2043 2281
+ 2070 2282
+ 2090 2060
= 2284 2251
= 2060 1
+ 64 1079
+ 2043 2287
+ 2087 2089
+ 2048 2289
= 2290 1
+ 2043 1079
+ 64 2292
+ 2048 2089
+ 2087 2294
= 2295 2098
= 2102 2182
spec 15 2043 457
spec 2297 1079 2298
refl 2293
law 2300
subst 2296 2292 2233 2299 2301
+ 2048 2098
= 2303 2117
spec 2109 64 2110
spec 2304 1079 2305
subst 2291 2293 2234 2302 2306
= 2060 2102
= 2059 1
* 2078 1
* 2080 5
= 2311 1
+ 59 2140
+ 69 548
= 2314 1
+ 64 2140
+ 2087 548
= 2317 2098
refl 2316
law 2319
subst 2318 2140 1079 2157 2320
+ 1 548
= 2314 2322
refl 2313
law 2324
subst 2323 59 64 2187 2325
subst 2315 2316 2287 2321 2326
spec 2205 1 2211
subst 2312 2313 2287 2327 2328
= 2059 64
refl 2281
law 2331
subst 2330 2052 2078 2226 2332
subst 2309 2310 2287 2329 2333
refl 2282
law 2335
subst 2308 2281 2287 2334 2336
subst 2286 2288 2234 2307 2337
refl 2283
law 2339
subst 2285 2282 2234 2338 2340
+ 1 2060
= 2061 2342
+ 2031 2282
refl 2344
law 2345
subst 2343 2031 2070 2151 2346
subst 2069 2283 2235 2341 2347
subst 2069 2235 2073 2280 2348
subst 2069 2073 2074 2232 2349
subst 2063 108 17 2068 2350
subst 2051 2052 122 2058 2351
mp 2046 2047 2352
intro 2353
mp 2042 457 2354
intro 2355
gen 2356
mp 111 457 2357
intro 2358
dne 2359
mp 2036 457 2360
intro 2361
gen 2362
mp 126 457 2363
intro 2364
dne 2365
intro 2366
intro 2367
gen 2368
gen 2369
gen 2370
gen 2371
mp 153 2030 2372
intro 2373
+ 218 107
+ 2375 1
= 2376 128
imp 2377 89
all 2378
imp 2379 89
+ 428 122
+ 2381 1
= 2382 2375
imp 2383 89
all 2384
imp 2385 89
+ 2375 8
= 2387 128
spec 2384 8 457
+ 2381 18
= 2390 1548
+ 2053 1
= 2390 2392
= 2390 1
+ 107 218
+ 5 2395
+ 1 2396
+ 2052 108
+ 2053 1559
= 1 2399
= 2399 1
+ 2078 1548
+ 2080 2081
= 2403 1
+ 1 2395
+ 5 2405
spec 1897 1 1898
spec 32 2395 2407
+ 218 1548
+ 5 2409
+ 428 2081
+ 17 2411
= 2412 25
= 2411 1
+ 1 2375
+ 5 2381
= 2416 8
spec 2224 107 2225
refl 2415
law 2419
subst 2417 2375 2395 2418 2420
+ 428 8
+ 5 869
= 2422 2423
+ 533 8
+ 533 1
+ 5 2426
= 2425 2427
all 2428
spec 34 218 457
spec 2429 1 2430
spec 2424 107 2431
subst 2414 2415 2405 2421 2432
refl 2410
law 2434
subst 2413 2409 2405 2433 2435
+ 2080 1
+ 17 869
= 2437 2438
+ 130 1
= 2440 1894
all 2441
spec 23 5 457
spec 2442 218 2443
spec 2439 1548 2444
subst 2404 2410 2406 2436 2445
subst 2404 2406 2397 2408 2446
+ 2078 108
+ 2080 1559
= 2449 2437
refl 2448
law 2451
subst 2450 108 1548 1564 2452
+ 1 1559
= 2399 2454
refl 2398
law 2456
subst 2455 2052 2078 2226 2457
subst 2401 2448 2402 2453 2458
subst 2401 2402 2397 2447 2459
subst 2400 2398 2397 2460 2457
+ 2395 13
+ 122 428
+ 5 17
+ 2463 2464
= 2465 1
+ 1 2078
+ 107 2467
+ 5 2080
+ 122 2469
= 2470 1
+ 107 2078
+ 1 2472
+ 122 2080
+ 5 2474
= 2475 8
+ 122 25
+ 17 123
= 2477 2478
spec 1574 5 1575
spec 2479 218 2480
refl 2473
law 2482
subst 2476 2472 2396 2481 2483
+ 122 8
+ 5 123
= 2485 2486
spec 1574 1 1575
spec 2487 2078 2488
subst 2471 2473 2397 2484 2489
+ 218 13
+ 107 2491
+ 428 2464
+ 122 2493
= 2494 123
= 2493 1
+ 1 2052
+ 5 2053
= 2498 8
refl 2497
law 2500
subst 2499 2052 2078 2226 2501
spec 2424 5 2431
subst 2496 2497 2467 2502 2503
refl 2492
law 2505
subst 2495 2491 2467 2504 2506
+ 2463 1
+ 122 869
= 2508 2509
+ 2052 1
= 2511 1571
all 2512
spec 23 107 457
spec 2513 218 2514
spec 2510 13 2515
subst 2466 2492 2468 2507 2516
subst 2466 2468 2397 2490 2517
+ 2395 8
+ 2463 18
= 2520 2508
refl 2519
law 2522
subst 2521 8 13 1856 2523
+ 1 18
= 2390 2525
refl 2387
law 2527
subst 2526 2375 2395 2418 2528
subst 2394 2519 2462 2524 2529
subst 2394 2462 2397 2518 2530
subst 2394 2397 2398 2461 2531
subst 2393 108 17 2068 2532
subst 2391 2052 122 2058 2533
mp 2388 2389 2534
intro 2535
mp 2386 457 2536
intro 2537
gen 2538
mp 111 457 2539
intro 2540
dne 2541
mp 2380 457 2542
intro 2543
gen 2544
mp 126 457 2545
intro 2546
dne 2547
intro 2548
intro 2549
gen 2550
gen 2551
gen 2552
gen 2553
mp 140 2374 2554
intro 2555
= 123 17
imp 2557 89
all 2558
imp 2559 89
= 2485 17
spec 866 8 457
+ 218 18
= 2563 1
= 2563 13
+ 218 17
= 1 2566
refl 1559
law 2568
subst 2567 1559 107 457 2569
refl 107
law 2571
subst 410 107 1559 2570 2572
+ 1 2081
+ 1559 1
+ 2566 5
= 1 2576
= 2576 1
+ 2081 1
+ 17 218
+ 2580 5
= 2581 1
+ 5 1002
spec 32 122 2407
+ 17 2052
= 2585 25
= 864 1005
spec 15 122 457
spec 2587 1 2588
refl 2486
law 2590
subst 2586 123 1002 2589 2591
+ 2580 1
+ 17 864
= 2593 2594
spec 2442 122 2443
spec 2595 1 2596
subst 2582 2486 2583 2592 2597
subst 2582 2583 2574 2584 2598
= 2576 13
spec 2587 5 2588
refl 2575
law 2602
subst 2600 1559 2081 2601 2603
subst 2578 2579 2574 2599 2604
subst 2577 2575 2574 2605 2603
+ 122 13
+ 218 2464
= 2608 1
+ 5 2566
= 2610 8
refl 2454
law 2612
subst 2611 1559 2081 2601 2613
all 2424
spec 34 122 457
spec 2615 1 2616
spec 1573 5 2617
subst 2609 2454 2574 2614 2618
= 2563 864
refl 2485
law 2621
subst 2620 8 13 1856 2622
subst 2564 2607 2574 2619 2623
subst 2564 2574 2575 2606 2624
subst 2565 1559 107 2573 2625
subst 2564 108 17 2068 2626
mp 2561 2562 2627
intro 2628
mp 868 457 2629
intro 2630
gen 2631
mp 111 457 2632
intro 2633
dne 2634
mp 2560 457 2635
intro 2636
gen 2637
mp 111 457 2638
intro 2639
dne 2640
intro 2641
intro 2642
gen 2643
gen 2644
gen 2645
mp 121 2556 2646
intro 2647
= 1589 1
spec 101 0 457
= 1668 1
subst 2651 5 1 457 1842
mp 2649 2650 2652
intro 2653
intro 2654
gen 2655
gen 2656
mp 106 2648 2657
intro 2658
spec 95 1 457
spec 3 1 457
mp 3 2660 2661
intro 2662
gen 2663
mp 98 2659 2664
intro 2665
= 1587 1
spec 90 0 457
mp 2667 2668 1593
intro 2669
gen 2670
mp 93 2666 2671
intro 2672
* 69 179
* 5 179
* 17 2675
= 2674 2676
imp 84 2677
all 2678
* 59 0
* 1 0
* 5 2681
= 2680 2682
ind 84
* 69 0
= 2685 1
* 5 0
* 17 0
= 2688 70
= 1 2687
mul0 1
law 2691
refl 2681
law 2693
subst 2690 2681 0 2692 2694
refl 2687
law 2696
subst 2689 0 2681 2695 2697
= 1 2688
mul0 5
law 2700
subst 2699 2687 0 2701 2697
subst 693 2687 2682 2698 2702
mul0 59
law 2704
subst 2686 0 2682 2703 2705
mp 2683 2684 2706
* 107 17
* 2708 6
= 2709 1
+ 82 69
* 2708 5
+ 2712 2708
= 2713 1
+ 83 69
* 107 69
+ 2716 2708
= 2717 1
+ 59 5
* 17 2719
+ 69 17
* 107 2721
= 2722 285
* 17 6
= 1 2724
mulS 5 1
law 2726
refl 2675
law 2728
subst 2725 2675 2719 2727 2729
refl 2720
law 2731
subst 2723 2719 2675 2730 2732
= 1 2722
+ 69 1
* 107 2735
+ 2716 285
= 2736 2737
* 122 8
+ 255 481
= 2739 2740
all 2741
spec 74 17 457
spec 2742 59 2743
spec 2738 5 2744
subst 2734 2720 2715 2745 2732
subst 2718 2720 2676 2733 2746
+ 1 2708
= 2713 2748
refl 2711
law 2750
subst 2749 82 83 457 2751
subst 2714 2715 2676 2747 2752
mulS 69 1
law 2754
subst 2710 2711 2676 2753 2755
intro 2756
gen 2757
mp 2679 2707 2758
gen 2759
gen 2760
mp 87 2673 2761
intro 2762
+ 107 17
* 2764 5
= 2765 1
* 1 18
* 5 2764
= 2768 1
+ 2184 64
+ 2043 2087
= 2771 1
+ 70 64
+ 143 2087
+ 143 1
= 2774 2775
spec 66 1 457
spec 65 5 2777
refl 2773
law 2779
subst 2776 64 59 2778 2780
+ 1 2087
= 2771 2782
spec 65 17 2777
refl 2770
law 2785
subst 2783 2184 70 2784 2786
subst 2772 2773 77 2781 2787
* 5 108
+ 2043 59
= 2789 2790
spec 74 1 457
spec 73 17 2792
spec 2791 5 2793
subst 2769 2770 77 2788 2794
* 2764 1
* 1 2764
= 2796 2797
spec 66 18 457
spec 2798 1 2799
subst 2766 2767 77 2795 2800
gen 2801
gen 2802
gen 2803
mp 81 2763 2804
intro 2805
* 17 1822
* 17 179
+ 69 2808
= 2807 2809
imp 72 2810
all 2811
* 5 1587
+ 59 2687
= 2813 2814
ind 72
* 17 1589
= 2817 1
= 69 1
+ 59 0
+ 69 0
= 2821 2735
refl 2820
law 2823
subst 2822 0 2687 2702 2824
= 1 2821
add0 59
law 2827
subst 2826 2820 59 2828 2824
subst 2819 2820 2814 2825 2829
= 2817 70
refl 2813
law 2832
subst 2831 1587 1 1593 2833
subst 2818 59 2814 2830 2834
mp 2815 2816 2835
* 107 1836
= 2837 1
* 17 9
s 18
* 107 2840
= 2841 1
+ 68 17
* 107 18
+ 2844 107
= 2845 1
+ 71 17
+ 2708 143
+ 2848 107
= 2849 1
+ 70 17
+ 69 2851
+ 143 107
+ 2708 2853
+ 2708 1
= 2854 2855
* 107 6
= 1 2857
mulS 17 1
law 2859
refl 2808
law 2861
subst 2858 2808 2851 2860 2862
refl 2852
law 2864
subst 2856 2851 2808 2863 2865
+ 2848 1
+ 2708 2775
= 2867 2868
+ 245 5
+ 2870 1
+ 245 8
= 2871 2872
all 2873
spec 23 69 457
spec 2874 70 2875
spec 2869 17 2876
subst 2850 2852 2809 2866 2877
= 2845 1548
refl 2843
law 2880
subst 2879 68 71 457 2881
subst 2846 2847 2809 2878 2882
mulS 17 8
law 2884
subst 2842 2843 2809 2883 2885
= 2837 285
addS 5 1
law 2888
refl 2807
law 2890
subst 2887 1822 9 2889 2891
subst 2838 2839 2809 2886 2892
intro 2893
gen 2894
mp 2812 2836 2895
gen 2896
gen 2897
mp 75 2806 2898
intro 2899
* 179 5
= 2675 2901
imp 65 2902
all 2903
= 2681 48
ind 65
= 2687 1
* 0 5
= 1 2908
spec 49 1 457
refl 48
law 2911
subst 2909 48 0 2910 2912
subst 2907 0 48 2913 2692
mp 2905 2906 2914
= 2724 1
= 2721 1
+ 64 5
* 6 17
= 1 2919
spec 62 1 457
spec 61 5 2921
refl 2901
law 2923
subst 2920 2901 2918 2922 2924
= 2721 42
refl 2719
law 2927
subst 2926 59 64 457 2928
subst 2917 2918 2901 2925 2929
subst 2916 2719 2901 2930 2727
intro 2931
gen 2932
mp 2904 2915 2933
gen 2934
mp 67 2900 2935
intro 2936
* 6 179
+ 2675 179
= 2938 2939
imp 61 2940
all 2941
* 179 0
+ 2681 0
= 2943 2944
ind 61
* 6 0
= 2947 1
+ 2687 0
= 1 2949
add0 2681
law 2951
refl 2944
law 2953
subst 2950 2944 2681 2952 2954
subst 693 2681 2944 2955 2695
mul0 179
law 2957
subst 2948 0 2944 2956 2958
mp 2945 2946 2959
* 154 6
= 2961 1
+ 58 6
+ 902 154
= 2964 1
+ 60 6
+ 69 5
+ 2967 154
= 2968 1
+ 60 5
s 2970
+ 2967 17
s 2972
= 2973 1
+ 2719 1
s 2975
+ 2721 5
s 2977
= 2978 1
+ 2719 179
+ 2721 6
= 2981 1824
refl 2980
law 2983
subst 2982 2719 2675 2730 2984
= 1 2981
addS 2719 1
law 2987
subst 2986 2980 2976 2988 2984
subst 2979 2980 2939 2985 2989
= 2973 179
+ 2967 1
+ 2735 5
= 2992 2993
+ 2708 5
+ 2995 1
+ 2855 5
= 2996 2997
all 2998
spec 29 59 457
spec 2999 1 3000
spec 2994 5 3001
refl 2971
law 3003
subst 2991 2970 2975 3002 3004
subst 2974 2976 2939 2990 3005
addS 60 5
law 3007
subst 2969 2971 2939 3006 3008
= 2964 1828
refl 2963
law 3011
subst 3010 58 60 457 3012
subst 2965 2966 2939 3009 3013
mulS 6 1
law 3015
subst 2962 2963 2939 3014 3016
intro 3017
gen 3018
mp 2942 2960 3019
gen 3020
mp 63 2937 3021
intro 3022
* 51 179
= 3024 179
imp 56 3025
all 3026
* 51 0
= 3028 0
ind 56
mul0 51
law 3031
mp 3029 3030 3032
* 51 6
= 3034 1
+ 55 51
* 51 5
+ 3037 51
= 3038 1
+ 55 0
s 3040
+ 3037 0
s 3042
= 3043 1
s 55
s 3037
= 3046 179
refl 3045
law 3048
subst 3047 55 1 457 3049
= 3043 179
add0 55
law 3052
refl 3041
law 3054
subst 3051 3040 55 3053 3055
subst 3044 3045 179 3050 3056
addS 55 0
law 3058
subst 3039 3041 179 3057 3059
mulS 51 1
law 3061
subst 3035 3036 179 3060 3062
intro 3063
gen 3064
mp 3027 3033 3065
mp 57 3023 3066
intro 3067
* 5 51
= 3069 1
+ 2681 1
+ 2687 5
= 3072 1
= 3072 13
refl 3071
law 3075
subst 3074 2681 0 2692 3076
subst 3073 2 1 2661 3077
mulS 1 0
law 3079
subst 3070 3071 1 3078 3080
gen 3081
mp 54 3068 3082
intro 3083
* 0 179
= 3085 0
imp 49 3086
all 3087
* 0 0
= 3089 0
ind 49
mul0 0
law 3092
mp 3090 3091 3093
* 0 6
= 3095 1
+ 48 0
+ 2908 0
= 3098 1
add0 48
law 3100
subst 3099 48 0 457 3101
mulS 0 1
law 3103
subst 3096 3097 0 3102 3104
intro 3105
gen 3106
mp 3088 3094 3107
mp 50 3084 3108
intro 3109
= 108 25
imp 3111 490
= 123 8
imp 3113 582
all 3114
spec 40 17 457
spec 3115 5 3116
spec 3112 1 3117
= 130 1
= 1936 1
spec 14 5 1582
subst 3120 13 8 3121 457
subst 3119 42 8 3122 1979
mp 36 3118 3123
intro 3124
gen 3125
gen 3126
gen 3127
mp 47 3110 3128
intro 3129
+ 17 179
= 3131 1822
imp 3132 37
imp 38 3133
all 3134
= 1589 1587
imp 3136 99
ind 38
subst 2651 1587 1 1593 457
subst 262 1589 1 3139 1845
intro 3140
mp 3137 3138 3141
= 1931 9
inj 25 8
law 3144
+ 107 6
= 3146 1
subst 3147 1822 9 2889 457
= 1 3146
addS 17 1
law 3150
refl 3131
law 3152
subst 3149 3131 1931 3151 3153
subst 1934 3131 9 3148 3154
mp 3143 3145 3155
mp 36 457 3156
intro 3157
intro 3158
gen 3159
mp 3135 3142 3160
gen 3161
gen 3162
mp 41 3130 3163
intro 3164
+ 107 18
= 3166 1
+ 2764 5
= 3168 1
+ 2464 1
+ 17 107
+ 3171 1
+ 17 108
= 3172 3173
spec 2442 17 2443
spec 3174 1 3175
= 3168 13
spec 1947 5 1948
refl 19
law 3179
subst 3177 18 2464 3178 3180
subst 3169 3170 31 3176 3181
= 1 3168
+ 2764 1
+ 107 25
= 3184 3185
= 2575 2485
all 3187
spec 23 17 457
spec 3188 5 3189
spec 3186 1 3190
subst 3183 19 20 3191 3180
subst 3167 19 31 3182 3192
gen 3193
gen 3194
gen 3195
mp 35 3165 3196
intro 3197
+ 17 13
+ 130 17
= 1 3200
spec 3188 1 3189
spec 2441 5 3202
refl 26
law 3204
subst 3201 26 3199 3203 3205
= 3166 108
refl 20
law 3208
subst 3207 8 13 1856 3209
subst 3167 3199 26 3206 3210
subst 3169 20 26 3211 3191
gen 3212
gen 3213
gen 3214
mp 30 3198 3215
intro 3216
+ 18 179
+ 17 1822
= 3218 3219
imp 21 3220
all 3221
+ 8 0
+ 5 1587
= 3223 3224
ind 21
+ 18 0
= 3227 1
= 18 25
= 1 1589
refl 1587
law 3231
subst 3230 1587 1 1593 3232
refl 8
law 3234
subst 3229 1 1587 3233 3235
add0 8
law 3237
subst 3228 8 3224 3236 3238
mp 3225 3226 3239
+ 2764 6
= 3241 1
s 19
s 3168
= 3244 1
s 20
s 3166
= 3247 1
+ 17 9
+ 107 2840
= 3250 108
= 1 1836
subst 3252 1822 9 2889 1904
refl 3249
law 3254
subst 3251 9 1822 3253 3255
= 1 3250
addS 17 8
law 3258
subst 3257 3249 3246 3259 3255
subst 3248 3249 3219 3256 3260
= 3244 179
refl 3243
law 3263
subst 3262 19 20 457 3264
subst 3245 3246 3219 3261 3265
addS 18 1
law 3267
subst 3242 3243 3219 3266 3268
intro 3269
gen 3270
mp 3222 3240 3271
gen 3272
gen 3273
mp 24 3217 3274
intro 3275
+ 179 5
= 1822 3277
imp 14 3278
all 3279
= 1587 2
ind 14
+ 0 5
= 1 3283
refl 2
law 3285
subst 3284 2 1 2661 3286
subst 2649 1 2 3287 1593
mp 3281 3282 3288
= 2840 1
s 13
+ 6 17
= 1 3292
spec 11 1 457
spec 10 5 3294
refl 3277
law 3296
subst 3293 3277 3291 3295 3297
= 2840 179
refl 9
law 3300
subst 3299 8 13 457 3301
subst 3290 3291 3277 3298 3302
subst 1837 9 3277 3303 2889
intro 3304
gen 3305
mp 3280 3289 3306
gen 3307
mp 16 3276 3308
intro 3309
+ 6 179
s 1822
= 3311 3312
imp 10 3313
all 3314
+ 179 0
= 3316 1588
ind 10
+ 6 0
= 3319 1
subst 1775 1 1587 3233 1798
add0 179
law 3322
subst 3320 179 1588 3321 3323
mp 3317 3318 3324
+ 154 6
= 3326 1
s 7
s 1838
= 3329 1
s 9
s 2840
= 3332 179
refl 3331
law 3334
subst 3333 9 1822 3253 3335
= 3329 179
refl 3328
law 3338
subst 3337 7 9 457 3339
subst 3330 3331 3312 3336 3340
addS 6 1
law 3342
subst 3327 3328 3312 3341 3343
intro 3344
gen 3345
mp 3315 3325 3346
gen 3347
mp 12 3310 3348
intro 3349
+ 0 179
= 3351 179
imp 3 3352
all 3353
+ 0 0
= 3355 0
ind 3
add0 0
law 3358
mp 3356 3357 3359
+ 0 6
= 3361 1
s 2
s 3283
= 3364 179
refl 3363
law 3366
subst 3365 2 1 457 3367
addS 0 1
law 3369
subst 3362 3363 179 3368 3370
intro 3371
gen 3372
mp 3354 3360 3373
mp 4 3350 3374"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n1) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n3 : Nat, (((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n1 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n1) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n3 : Nat, ((((Nat.succ (Nat.succ 0)) * n3) + n2) = n0))))) → (n1 = n2)))))) :=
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
