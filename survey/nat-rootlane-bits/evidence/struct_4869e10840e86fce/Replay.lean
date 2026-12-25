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
v n3
v n5
v n4
+ 5 6
= 4 7
imp 3 8
v n0
+ 1 10
= 11 2
bot
imp 12 13
all 14
imp 15 13
s 6
+ 17 10
= 18 2
imp 19 13
all 20
imp 21 13
* 2 10
+ 23 6
v n6
+ 25 5
= 24 26
imp 27 13
all 28
imp 29 13
imp 30 13
imp 22 31
imp 32 13
imp 16 33
imp 34 13
imp 9 35
imp 36 13
v n2
= 38 5
imp 3 39
s 4
+ 41 10
= 42 2
imp 43 13
all 44
imp 45 13
+ 23 4
= 47 25
imp 48 13
all 49
imp 50 13
imp 51 13
imp 46 52
imp 53 13
imp 16 54
imp 55 13
imp 40 56
imp 57 13
v n1
= 59 6
imp 3 60
s 38
+ 62 10
= 63 2
imp 64 13
all 65
imp 66 13
+ 23 38
= 68 5
imp 69 13
all 70
imp 71 13
imp 72 13
imp 67 73
imp 74 13
imp 16 75
imp 76 13
imp 61 77
imp 78 13
+ 38 59
= 10 80
imp 3 81
s 59
+ 83 10
= 84 2
imp 85 13
all 86
imp 87 13
+ 23 59
+ 4 38
= 89 90
imp 91 13
all 92
imp 93 13
imp 94 13
imp 88 95
imp 96 13
imp 16 97
imp 98 13
imp 82 99
imp 100 13
= 4 10
imp 101 102
imp 79 103
imp 58 104
imp 37 105
all 106
all 107
all 108
all 109
all 110
all 111"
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
= 56 0
bot
imp 79 80
all 81
imp 82 80
all 83
= 8 5
imp 85 80
all 86
imp 87 80
all 88
= 2 5
imp 90 80
all 91
imp 92 80
all 93
= 8 6
imp 95 80
all 96
imp 97 80
all 98
= 5 1
= 25 5
imp 101 80
all 102
imp 103 80
imp 100 104
all 105
all 106
v n3
+ 108 1
= 109 17
imp 110 80
all 111
imp 112 80
= 109 5
imp 114 80
all 115
imp 116 80
imp 104 117
imp 113 118
all 119
all 120
all 121
v n4
+ 123 1
= 124 108
imp 125 80
all 126
imp 127 80
+ 123 17
+ 129 1
+ 108 5
= 130 131
imp 132 80
all 133
imp 134 80
imp 104 135
imp 128 136
all 137
all 138
all 139
all 140
* 123 17
+ 142 1
* 108 5
= 143 144
imp 145 80
all 146
imp 147 80
imp 104 148
imp 128 149
all 150
all 151
all 152
all 153
+ 131 1
= 155 18
imp 156 80
all 157
imp 158 80
imp 159 113
all 160
all 161
all 162
s 17
+ 164 1
= 165 6
imp 166 80
all 167
imp 168 80
imp 104 169
all 170
all 171
= 7 5
imp 173 80
all 174
imp 175 80
imp 176 80
all 177
= 165 5
imp 179 80
all 180
imp 181 80
imp 100 80
imp 182 183
all 184
all 185
= 1 0
imp 187 80
s 1
= 5 189
imp 190 80
all 191
imp 192 80
imp 188 193
all 194
imp 104 80
= 8 17
imp 197 80
all 198
imp 199 80
imp 196 200
all 201
all 202
imp 183 182
imp 104 204
all 205
all 206
imp 200 100
imp 104 208
all 209
all 210
+ 51 1
= 212 5
imp 213 80
all 214
imp 215 80
= 25 66
imp 217 80
all 218
imp 219 80
imp 216 220
all 221
all 222
= 67 5
imp 224 80
all 225
imp 226 80
imp 188 104
imp 227 228
all 229
all 230
= 8 0
imp 232 80
all 233
imp 234 80
imp 235 187
all 236
* 108 1
= 238 17
imp 239 80
all 240
imp 241 80
= 238 18
imp 243 80
all 244
imp 245 80
= 238 5
imp 247 80
all 248
imp 249 80
imp 246 250
imp 242 251
all 252
all 253
all 254
imp 246 242
imp 250 256
all 257
all 258
all 259
+ 17 144
+ 0 238
= 261 262
imp 263 80
all 264
imp 265 80
imp 266 80
all 267
imp 268 80
imp 269 227
all 270
all 271
+ 17 123
v n5
* 274 5
+ 273 275
+ 17 108
* 274 1
+ 277 278
= 276 279
imp 280 80
all 281
imp 282 80
imp 283 80
all 284
imp 285 80
+ 123 275
+ 108 278
= 287 288
imp 289 80
all 290
imp 291 80
imp 292 80
all 293
imp 294 80
imp 286 295
all 296
all 297
all 298
all 299
* 123 5
+ 108 301
* 123 1
+ 17 303
= 302 304
imp 305 80
all 306
imp 307 80
imp 308 80
all 309
imp 310 80
+ 17 301
+ 108 303
= 312 313
imp 314 80
all 315
imp 316 80
imp 317 80
all 318
imp 319 80
imp 311 320
all 321
all 322
all 323
imp 295 286
all 325
all 326
all 327
all 328
imp 227 269
all 330
all 331
+ 108 17
+ 333 303
= 302 334
imp 335 80
all 336
imp 337 80
imp 338 80
all 339
imp 340 80
imp 341 250
imp 250 341
imp 343 80
imp 342 344
imp 345 80
all 346
all 347
all 348
+ 277 1
= 350 5
imp 351 80
all 352
imp 353 80
imp 182 354
imp 311 355
all 356
all 357
all 358
= 7 17
imp 360 80
all 361
imp 362 80
imp 196 363
all 364
all 365
+ 5 108
= 165 367
imp 368 80
all 369
imp 370 80
imp 371 104
imp 311 372
all 373
all 374
all 375
= 165 108
imp 377 80
all 378
imp 379 80
= 7 108
imp 381 80
all 382
imp 383 80
imp 384 100
imp 380 385
imp 311 386
all 387
all 388
all 389
+ 108 275
+ 17 278
= 391 392
imp 393 80
all 394
imp 395 80
imp 396 80
all 397
imp 398 80
= 287 392
imp 400 80
all 401
imp 402 80
imp 403 80
all 404
imp 405 80
imp 399 406
imp 295 407
all 408
all 409
all 410
all 411
imp 216 193
all 413
= 212 6
imp 415 80
all 416
imp 417 80
all 418
s 108
= 7 420
imp 421 80
all 422
imp 423 80
* 420 1
+ 425 5
= 426 17
imp 427 80
all 428
imp 429 80
imp 430 80
imp 424 431
imp 432 80
imp 433 80
all 434
imp 435 80
all 436
all 437
+ 66 1
= 439 108
imp 440 80
imp 384 441
imp 442 80
imp 443 80
all 444
imp 445 80
imp 446 80
all 447
imp 448 80
imp 216 449
all 450
all 451
= 17 0
= 5 0
imp 453 454
= 212 108
imp 456 80
all 457
imp 458 80
= 7 123
imp 460 80
all 461
imp 462 80
* 108 17
+ 464 1
= 465 123
imp 466 80
imp 463 467
imp 468 80
imp 469 80
all 470
imp 471 80
imp 459 472
imp 473 80
imp 455 474
imp 475 80
imp 443 476
all 477
all 478
all 479
all 480
imp 454 187
= 212 17
imp 483 80
all 484
imp 485 80
imp 486 446
imp 487 80
imp 482 488
imp 489 80
imp 490 80
all 491
imp 492 80
all 493
all 494
s 123
+ 496 1
s 274
= 497 498
imp 499 80
all 500
imp 501 80
* 496 5
+ 503 108
= 504 274
* 496 1
+ 506 17
= 507 274
imp 508 200
imp 505 509
imp 502 510
all 511
all 512
all 513
all 514
all 515
all 516
+ 420 1
= 518 274
imp 519 80
all 520
imp 521 80
* 123 108
+ 523 17
= 524 274
imp 525 80
imp 522 526
imp 527 80
= 7 274
imp 529 80
all 530
imp 531 80
+ 301 1
= 533 274
imp 534 80
imp 532 535
imp 536 80
= 108 5
= 17 1
imp 539 80
imp 538 540
imp 541 80
imp 537 542
imp 528 543
all 544
all 545
all 546
all 547
all 548
all 549
= 1 108
imp 453 551
+ 238 5
= 553 123
imp 554 80
all 555
imp 556 80
imp 557 80
imp 384 558
imp 559 80
imp 459 560
imp 561 80
imp 552 562
imp 563 80
imp 564 443
imp 476 565
imp 459 566
all 567
all 568
all 569
all 570
imp 564 440
imp 476 572
all 573
all 574
all 575
all 576
= 1 17
imp 454 578
+ 67 5
= 580 108
imp 581 80
all 582
imp 583 80
imp 584 80
imp 363 585
imp 586 80
imp 486 587
imp 588 80
imp 579 589
imp 590 80
+ 123 238
= 261 592
imp 593 80
all 594
imp 595 80
imp 596 80
all 597
imp 598 80
imp 591 599
all 600
all 601
all 602
+ 17 238
= 261 604
imp 605 80
all 606
imp 607 80
imp 608 80
all 609
imp 610 80
all 611
all 612
* 0 5
+ 108 614
+ 17 48
= 615 616
imp 617 80
all 618
imp 619 80
imp 620 80
all 621
imp 622 80
imp 623 100
imp 100 623
imp 625 80
imp 624 626
imp 627 80
all 628
all 629
= 123 0
= 5 108
imp 631 632
= 212 274
imp 634 80
all 635
imp 636 80
= 165 274
imp 638 80
all 639
imp 640 80
+ 278 17
= 642 123
imp 643 80
all 644
imp 645 80
imp 646 80
imp 641 647
imp 648 80
imp 637 649
imp 650 80
imp 633 651
imp 652 80
imp 631 578
+ 278 5
= 655 108
imp 656 80
all 657
imp 658 80
imp 659 80
imp 532 660
imp 661 80
imp 637 662
imp 663 80
imp 654 664
imp 665 80
v n6
* 667 5
+ 274 668
* 667 1
+ 123 670
= 669 671
imp 672 80
all 673
imp 674 80
imp 675 80
all 676
imp 677 80
imp 678 100
imp 100 678
imp 680 80
imp 679 681
imp 682 80
imp 666 683
imp 653 684
all 685
all 686
all 687
all 688
all 689
+ 129 275
+ 333 278
= 691 692
imp 693 80
all 694
imp 695 80
imp 696 80
all 697
imp 698 80
imp 295 699
all 700
all 701
all 702
all 703
+ 108 668
+ 17 670
= 705 706
imp 707 80
all 708
imp 709 80
imp 710 80
all 711
imp 712 80
+ 274 108
+ 714 668
+ 129 670
= 715 716
imp 717 80
all 718
imp 719 80
imp 720 80
all 721
imp 722 80
imp 713 723
imp 678 724
all 725
all 726
all 727
all 728
all 729
imp 443 564
all 731
all 732
all 733
all 734
imp 169 104
all 736
all 737
v n7
+ 739 667
s 51
* 741 5
+ 740 742
+ 123 108
* 741 1
+ 744 745
= 743 746
imp 747 80
all 748
imp 749 80
imp 750 80
all 751
imp 752 80
= 108 1
imp 753 754
imp 754 753
imp 756 80
imp 755 757
= 741 0
= 1 18
imp 759 760
= 212 741
imp 762 80
all 763
imp 764 80
= 7 741
imp 766 80
all 767
imp 768 80
+ 745 5
= 770 333
imp 771 80
all 772
imp 773 80
imp 774 80
imp 769 775
imp 776 80
imp 765 777
imp 778 80
imp 761 779
imp 780 80
+ 274 123
= 108 782
imp 759 783
= 497 741
imp 785 80
all 786
imp 787 80
+ 745 123
+ 667 274
= 789 790
imp 791 80
all 792
imp 793 80
imp 794 80
imp 788 795
imp 796 80
imp 765 797
imp 798 80
imp 784 799
imp 800 80
= 123 790
imp 759 802
+ 498 1
= 804 741
imp 805 80
all 806
imp 807 80
+ 745 274
= 809 740
imp 810 80
all 811
imp 812 80
imp 813 80
imp 808 814
imp 815 80
imp 765 816
imp 817 80
imp 803 818
imp 819 80
= 1 333
imp 759 821
= 770 744
imp 823 80
all 824
imp 825 80
imp 826 80
imp 769 827
imp 828 80
imp 765 829
imp 830 80
imp 822 831
imp 832 80
v n8
+ 834 739
+ 835 742
+ 782 745
= 836 837
imp 838 80
all 839
imp 840 80
imp 841 80
all 842
imp 843 80
= 123 1
imp 844 845
imp 845 844
imp 847 80
imp 846 848
imp 849 80
imp 833 850
imp 820 851
= 5 740
imp 759 853
= 165 741
imp 855 80
all 856
imp 857 80
+ 745 17
= 859 835
imp 860 80
all 861
imp 862 80
imp 863 80
imp 858 864
imp 865 80
imp 765 866
imp 867 80
imp 854 868
imp 869 80
= 1 744
imp 759 871
= 770 782
imp 873 80
all 874
imp 875 80
imp 876 80
imp 769 877
imp 878 80
imp 765 879
imp 880 80
imp 872 881
imp 882 80
v n9
+ 884 834
+ 885 742
+ 790 745
= 886 887
imp 888 80
all 889
imp 890 80
imp 891 80
all 892
imp 893 80
imp 894 100
imp 100 894
imp 896 80
imp 895 897
imp 898 80
imp 883 899
imp 870 900
all 901
= 5 835
imp 759 903
= 859 885
imp 905 80
all 906
imp 907 80
imp 908 80
imp 858 909
imp 910 80
imp 765 911
imp 912 80
imp 904 913
imp 914 80
imp 759 578
= 770 108
imp 917 80
all 918
imp 919 80
imp 920 80
imp 769 921
imp 922 80
imp 765 923
imp 924 80
imp 916 925
imp 926 80
v n10
+ 928 884
+ 929 742
+ 123 745
= 930 931
imp 932 80
all 933
imp 934 80
imp 935 80
all 936
imp 937 80
imp 938 100
imp 100 938
imp 940 80
imp 939 941
imp 942 80
imp 927 943
imp 915 944
all 945
all 946
imp 759 632
= 859 123
imp 949 80
all 950
imp 951 80
imp 952 80
imp 858 953
imp 954 80
imp 765 955
imp 956 80
imp 948 957
imp 958 80
+ 274 742
= 960 931
imp 961 80
all 962
imp 963 80
imp 964 80
all 965
imp 966 80
imp 967 100
imp 100 967
imp 969 80
imp 968 970
imp 971 80
imp 927 972
imp 959 973
all 974
all 975
all 976
hyp
spec 689 741 978
spec 977 782 979
spec 947 18 980
spec 902 108 981
spec 852 1 982
mp 801 983 978
mp 781 984 978
mp 755 978 978
intro 986
intro 987
mp 758 985 988
intro 989
dne 990
+ 667 742
+ 108 745
= 992 993
imp 994 80
all 995
imp 996 80
imp 997 80
all 998
imp 999 80
+ 739 742
= 1001 931
imp 1002 80
all 1003
imp 1004 80
imp 1005 80
all 1006
imp 1007 80
+ 834 742
+ 274 745
= 1009 1010
imp 1011 80
all 1012
imp 1013 80
imp 1014 80
all 1015
imp 1016 80
+ 17 745
= 1001 1018
imp 1019 80
all 1020
imp 1021 80
imp 1022 80
all 1023
imp 1024 80
+ 274 17
+ 1026 745
= 836 1027
imp 1028 80
all 1029
imp 1030 80
imp 1031 80
all 1032
imp 1033 80
imp 1025 1034
imp 1017 1035
+ 884 742
+ 667 745
= 1037 1038
imp 1039 80
all 1040
imp 1041 80
imp 1042 80
all 1043
imp 1044 80
+ 108 742
= 1046 1018
imp 1047 80
all 1048
imp 1049 80
imp 1050 80
all 1051
imp 1052 80
+ 884 108
+ 1054 742
+ 667 17
+ 1056 745
= 1055 1057
imp 1058 80
all 1059
imp 1060 80
imp 1061 80
all 1062
imp 1063 80
imp 1053 1064
imp 1045 1065
all 1066
+ 928 742
= 1068 931
imp 1069 80
all 1070
imp 1071 80
imp 1072 80
all 1073
imp 1074 80
+ 928 108
+ 1076 742
+ 129 745
= 1077 1078
imp 1079 80
all 1080
imp 1081 80
imp 1082 80
all 1083
imp 1084 80
imp 1053 1085
imp 1075 1086
all 1087
all 1088
+ 714 742
= 1090 1078
imp 1091 80
all 1092
imp 1093 80
imp 1094 80
all 1095
imp 1096 80
imp 1053 1097
imp 967 1098
all 1099
all 1100
all 1101
spec 729 741 978
spec 1102 274 1103
spec 1089 17 1104
spec 1067 123 1105
spec 1036 5 1106
= 17 17
imp 1008 1108
imp 1108 1008
imp 1110 80
imp 1109 1111
imp 759 1108
= 518 741
imp 1114 80
all 1115
imp 1116 80
+ 745 108
= 1118 108
imp 1119 80
all 1120
imp 1121 80
imp 1122 80
imp 1117 1123
imp 1124 80
imp 765 1125
imp 1126 80
imp 1113 1127
imp 1128 80
= 17 274
imp 759 1130
= 1118 667
imp 1132 80
all 1133
imp 1134 80
imp 1135 80
imp 1117 1136
imp 1137 80
imp 765 1138
imp 1139 80
imp 1131 1140
imp 1141 80
= 108 667
imp 759 1143
= 789 739
imp 1145 80
all 1146
imp 1147 80
imp 1148 80
imp 788 1149
imp 1150 80
imp 765 1151
imp 1152 80
imp 1144 1153
imp 1154 80
imp 759 551
= 770 123
imp 1157 80
all 1158
imp 1159 80
imp 1160 80
imp 769 1161
imp 1162 80
imp 765 1163
imp 1164 80
imp 1156 1165
imp 1166 80
imp 1017 754
imp 754 1017
imp 1169 80
imp 1168 1170
imp 1171 80
imp 1167 1172
imp 1155 1173
= 5 739
imp 759 1175
= 859 834
imp 1177 80
all 1178
imp 1179 80
imp 1180 80
imp 858 1181
imp 1182 80
imp 765 1183
imp 1184 80
imp 1176 1185
imp 1186 80
= 1 123
imp 759 1188
= 770 274
imp 1190 80
all 1191
imp 1192 80
imp 1193 80
imp 769 1194
imp 1195 80
imp 765 1196
imp 1197 80
imp 1189 1198
imp 1199 80
imp 1045 100
imp 100 1045
imp 1202 80
imp 1201 1203
imp 1204 80
imp 1200 1205
imp 1187 1206
all 1207
= 5 834
imp 759 1209
= 859 884
imp 1211 80
all 1212
imp 1213 80
imp 1214 80
imp 858 1215
imp 1216 80
imp 765 1217
imp 1218 80
imp 1210 1219
imp 1220 80
imp 1075 100
imp 100 1075
imp 1223 80
imp 1222 1224
imp 1225 80
imp 927 1226
imp 1221 1227
all 1228
all 1229
spec 977 274 979
spec 1230 17 1231
spec 1208 17 1232
spec 1174 17 1233
mp 1142 1234 978
* 741 0
+ 1236 17
= 1237 17
imp 1238 80
imp 1117 1239
imp 1240 80
+ 1236 1
= 1242 108
imp 1243 80
imp 769 1244
imp 1245 80
imp 1246 1167
+ 742 1
= 1248 123
imp 1249 80
imp 769 1250
imp 1251 80
imp 1252 1200
all 1253
= 439 274
imp 1255 80
imp 384 1256
imp 1257 80
= 1 274
imp 453 1259
= 553 667
imp 1261 80
all 1262
imp 1263 80
imp 1264 80
imp 384 1265
imp 1266 80
imp 459 1267
imp 1268 80
imp 1260 1269
imp 1270 80
imp 1258 1271
all 1272
all 1273
spec 734 17 978
spec 1274 741 1275
spec 1254 0 1276
spec 1247 17 1277
= 109 51
imp 1279 80
all 1280
imp 1281 80
= 124 5
imp 1283 80
all 1284
imp 1285 80
= 497 6
imp 1287 80
all 1288
imp 1289 80
imp 1286 1290
spec 171 17 978
spec 1291 51 1292
imp 1290 1286
spec 737 17 978
spec 1294 51 1295
mp 1139 978 978
intro 1297
intro 1298
mp 1141 978 1299
intro 1300
dne 1301
spec 418 51 978
mp 765 1302 1303
mp 1117 978 978
intro 1305
intro 1306
mp 1137 1304 1307
intro 1308
dne 1309
mp 1117 1296 1310
mp 1282 1293 1311
mp 1117 978 1312
+ 1236 108
= 1314 1
+ 0 17
spec 3 17 978
+ 1 108
= 1314 1318
= 1236 1
+ 51 51
* 1321 0
mul0 1321
law 1323
* 1 0
= 1236 1325
= 1 1321
= 1321 1
+ 51 0
s 1329
= 1330 189
add0 51
law 1332
refl 1330
law 1334
subst 1331 1329 51 1333 1335
addS 51 0
law 1337
subst 1328 1330 741 1336 1338
refl 1321
law 1340
subst 1327 1321 741 1339 1341
refl 1236
law 1343
subst 1326 741 1321 1342 1344
subst 1320 1322 0 1324 1345
refl 1237
law 1347
subst 1319 1236 0 1346 1348
subst 1315 1316 17 1317 1349
mp 1238 1313 1350
intro 1351
mp 1241 1278 1352
mp 1129 1235 1353
mp 1110 978 978
intro 1355
intro 1356
mp 1112 1354 1357
intro 1358
dne 1359
refl 17
law 1361
mp 1108 1360 1362
mp 1008 1107 1363
= 5 5
imp 1000 1365
imp 1365 1000
imp 1367 80
imp 1366 1368
imp 759 1365
= 859 17
imp 1371 80
all 1372
imp 1373 80
imp 1374 80
imp 858 1375
imp 1376 80
imp 765 1377
imp 1378 80
imp 1370 1379
imp 1380 80
= 5 123
imp 759 1382
= 859 274
imp 1384 80
all 1385
imp 1386 80
imp 1387 80
imp 858 1388
imp 1389 80
imp 765 1390
imp 1391 80
imp 1383 1392
imp 1393 80
imp 1008 539
imp 539 1008
imp 1396 80
imp 1395 1397
imp 1398 80
imp 927 1399
imp 1142 1400
= 5 667
imp 759 1402
= 859 739
imp 1404 80
all 1405
imp 1406 80
imp 1407 80
imp 858 1408
imp 1409 80
imp 765 1410
imp 1411 80
imp 1403 1412
imp 1413 80
imp 1017 100
imp 100 1017
imp 1416 80
imp 1415 1417
imp 1418 80
imp 1167 1419
imp 1414 1420
all 1421
= 1037 931
imp 1423 80
all 1424
imp 1425 80
imp 1426 80
all 1427
imp 1428 80
imp 1429 100
imp 100 1429
imp 1431 80
imp 1430 1432
imp 1433 80
imp 927 1434
imp 1187 1435
all 1436
all 1437
spec 977 123 979
spec 1438 5 1439
spec 1422 5 1440
spec 1401 5 1441
mp 1394 1442 978
+ 1236 5
= 1444 5
imp 1445 80
imp 858 1446
imp 1447 80
= 1242 17
imp 1449 80
imp 769 1450
imp 1451 80
imp 1452 927
= 1248 108
imp 1454 80
imp 769 1455
imp 1456 80
imp 1457 1167
all 1458
= 439 123
imp 1460 80
imp 384 1461
imp 1462 80
imp 453 1188
= 553 274
imp 1465 80
all 1466
imp 1467 80
imp 1468 80
imp 384 1469
imp 1470 80
imp 459 1471
imp 1472 80
imp 1464 1473
imp 1474 80
imp 1463 1475
all 1476
all 1477
spec 734 5 978
spec 1478 741 1479
spec 1459 0 1480
spec 1453 5 1481
= 25 51
imp 1483 80
all 1484
imp 1485 80
= 518 6
imp 1487 80
all 1488
imp 1489 80
imp 117 1490
spec 171 5 978
spec 1491 51 1492
imp 1490 117
spec 737 5 978
spec 1494 51 1495
mp 1391 978 978
intro 1497
intro 1498
mp 1393 978 1499
intro 1500
dne 1501
mp 765 1502 1303
mp 858 978 978
intro 1504
intro 1505
mp 1389 1503 1506
intro 1507
dne 1508
mp 858 1496 1509
mp 1486 1493 1510
mp 858 978 1511
= 1237 1
+ 0 5
spec 3 5 978
= 1237 42
refl 1444
law 1517
subst 1516 1236 0 1346 1518
subst 1513 1514 5 1515 1519
mp 1445 1512 1520
intro 1521
mp 1448 1482 1522
mp 1381 1443 1523
mp 1367 978 978
intro 1525
intro 1526
mp 1369 1524 1527
intro 1528
dne 1529
refl 5
law 1531
mp 1365 1530 1532
mp 1000 1364 1533
mp 753 991 1534
intro 1535
intro 1536
intro 1537
intro 1538
gen 1539
gen 1540
gen 1541
gen 1542
gen 1543
gen 1544
intro 1545
+ 17 51
+ 1547 1
+ 5 51
= 1548 1549
imp 1550 80
all 1551
imp 1552 80
+ 123 5
+ 1554 1
= 1555 18
imp 1556 80
all 1557
imp 1558 80
= 124 17
imp 1560 80
all 1561
imp 1562 80
imp 1559 1563
all 1564
spec 162 5 978
spec 1565 1 1566
spec 160 51 1567
= 165 1549
imp 1569 80
all 1570
imp 1571 80
= 1548 164
imp 1573 80
all 1574
imp 1575 80
+ 108 51
+ 1577 1
= 1578 420
imp 1579 80
all 1580
imp 1581 80
= 518 5
imp 1583 80
all 1584
imp 1585 80
= 1578 5
imp 1587 80
all 1588
imp 1589 80
imp 1586 1590
imp 1582 1591
+ 1 51
+ 123 51
+ 1594 1
= 1595 17
imp 1596 80
all 1597
imp 1598 80
= 1595 5
imp 1600 80
all 1601
imp 1602 80
imp 104 1603
imp 1599 1604
all 1605
spec 121 1549 978
spec 1606 6 1607
spec 1592 1593 1608
= 1549 6
= 1547 1
imp 1611 1590
spec 106 1549 978
spec 1612 6 1613
+ 51 5
= 1 164
= 164 1
= 25 42
spec 15 5 978
spec 1618 51 1619
= 1 1547
+ 5 0
s 1622
+ 17 0
s 1624
= 1625 189
add0 5
law 1627
refl 1623
law 1629
subst 1626 1622 5 1628 1630
addS 5 0
law 1632
subst 1611 1623 6 1631 1633
refl 1549
law 1635
subst 1621 1549 6 1634 1636
subst 1617 1549 1615 1620 1637
refl 6
law 1639
subst 1616 6 1615 1638 1640
subst 1611 1615 6 1641 1620
mp 1610 1614 1642
mp 1576 1609 1643
= 7 1549
imp 1645 80
all 1646
imp 1647 80
= 518 164
imp 1649 80
all 1650
imp 1651 80
imp 182 1586
imp 1652 1653
= 497 17
imp 1655 80
all 1656
imp 1657 80
= 497 5
imp 1659 80
all 1660
imp 1661 80
imp 104 1662
imp 1658 1663
all 1664
spec 121 6 978
spec 1665 189 1666
spec 1654 1593 1667
mp 169 1668 978
= 189 1593
= 6 1
imp 1671 182
spec 106 189 978
spec 1672 1593 1673
= 1 1549
spec 15 1 978
spec 14 51 1676
refl 1593
law 1678
subst 1675 1593 212 1677 1679
= 1549 1
+ 1 0
s 1682
= 1623 189
add0 1
law 1685
refl 1683
law 1687
subst 1684 1682 1 1686 1688
addS 1 0
law 1690
subst 1681 1683 189 1689 1691
subst 1675 1593 189 1692 1679
subst 1671 1593 212 1677 1693
subst 1671 212 1593 1680 1694
mp 1670 1674 1695
mp 1648 1669 1696
mp 1572 1644 1697
mp 1553 1568 1698
intro 1699
gen 1700
gen 1701
mp 738 1546 1702
intro 1703
= 0 17
= 0 1
imp 1706 80
imp 216 1707
spec 185 0 978
spec 1708 17 1709
= 212 164
imp 1711 80
all 1712
imp 1713 80
imp 182 216
imp 1714 1715
imp 104 216
imp 486 1717
all 1718
spec 121 51 978
spec 1719 189 1720
spec 1716 17 1721
imp 93 418
spec 171 0 978
spec 1723 1 1724
spec 93 1 978
mp 93 1725 1726
mp 418 1722 1727
mp 384 978 978
intro 1729
intro 1730
mp 442 978 1731
intro 1732
dne 1733
mp 384 1728 1734
mp 459 1710 1735
subst 551 17 0 978 1362
mp 1705 1736 1737
intro 1738
dne 1739
intro 1740
mp 552 978 1741
mp 384 978 1734
spec 555 5 978
mp 440 978 978
intro 1745
intro 1746
mp 442 978 1747
intro 1748
dne 1749
mp 440 1744 1750
intro 1751
mp 557 1743 1752
intro 1753
intro 1754
mp 561 1742 1755
intro 1756
intro 1757
gen 1758
gen 1759
gen 1760
gen 1761
mp 735 1704 1762
intro 1763
+ 744 668
= 1765 716
imp 1766 80
all 1767
imp 1768 80
imp 1769 80
all 1770
imp 1771 80
+ 744 670
= 715 1773
imp 1774 80
all 1775
imp 1776 80
imp 1777 80
all 1778
imp 1779 80
+ 667 123
* 739 5
+ 1781 1782
* 739 1
+ 782 1784
= 1783 1785
imp 1786 80
all 1787
imp 1788 80
imp 1789 80
all 1790
imp 1791 80
+ 782 1782
+ 17 1784
= 1793 1794
imp 1795 80
all 1796
imp 1797 80
imp 1798 80
all 1799
imp 1800 80
= 1783 1794
imp 1802 80
all 1803
imp 1804 80
imp 1805 80
all 1806
imp 1807 80
imp 1801 1808
imp 1792 1809
+ 739 274
* 834 5
+ 1811 1812
* 834 1
+ 108 1814
= 1813 1815
imp 1816 80
all 1817
imp 1818 80
imp 1819 80
all 1820
imp 1821 80
+ 108 1812
+ 17 1814
= 1823 1824
imp 1825 80
all 1826
imp 1827 80
imp 1828 80
all 1829
imp 1830 80
= 1813 1824
imp 1832 80
all 1833
imp 1834 80
imp 1835 80
all 1836
imp 1837 80
imp 1831 1838
imp 1822 1839
all 1840
* 884 5
+ 123 1842
* 884 1
+ 108 1844
= 1843 1845
imp 1846 80
all 1847
imp 1848 80
imp 1849 80
all 1850
imp 1851 80
+ 108 1842
+ 17 1844
= 1853 1854
imp 1855 80
all 1856
imp 1857 80
imp 1858 80
all 1859
imp 1860 80
= 1843 1854
imp 1862 80
all 1863
imp 1864 80
imp 1865 80
all 1866
imp 1867 80
imp 1861 1868
imp 1852 1869
all 1870
all 1871
spec 411 123 978
spec 1872 131 1873
spec 1841 18 1874
spec 1810 25 1875
+ 667 1782
+ 274 1784
= 1877 1878
imp 1879 80
all 1880
imp 1881 80
imp 1882 80
all 1883
imp 1884 80
+ 1056 1782
+ 1026 1784
= 1886 1887
imp 1888 80
all 1889
imp 1890 80
imp 1891 80
all 1892
imp 1893 80
imp 1885 1894
+ 739 1812
= 1896 1815
imp 1897 80
all 1898
imp 1899 80
imp 1900 80
all 1901
imp 1902 80
+ 739 17
+ 1904 1812
+ 333 1814
= 1905 1906
imp 1907 80
all 1908
imp 1909 80
imp 1910 80
all 1911
imp 1912 80
imp 1903 1913
all 1914
+ 129 1842
+ 333 1844
= 1916 1917
imp 1918 80
all 1919
imp 1920 80
imp 1921 80
all 1922
imp 1923 80
imp 1852 1924
all 1925
all 1926
spec 703 123 978
spec 1927 108 1928
spec 1915 17 1929
spec 1895 5 1930
mp 678 1931 978
mp 1780 1876 1932
+ 123 1782
+ 108 1784
= 1934 1935
imp 1936 80
all 1937
imp 1938 80
imp 1939 80
all 1940
imp 1941 80
+ 273 1782
+ 277 1784
= 1943 1944
imp 1945 80
all 1946
imp 1947 80
imp 1948 80
all 1949
imp 1950 80
imp 1942 1951
+ 274 1812
= 1953 1815
imp 1954 80
all 1955
imp 1956 80
imp 1957 80
all 1958
imp 1959 80
+ 17 274
+ 1961 1812
+ 277 1814
= 1962 1963
imp 1964 80
all 1965
imp 1966 80
imp 1967 80
all 1968
imp 1969 80
imp 1960 1970
all 1971
+ 273 1842
+ 277 1844
= 1973 1974
imp 1975 80
all 1976
imp 1977 80
imp 1978 80
all 1979
imp 1980 80
imp 1852 1981
all 1982
all 1983
spec 328 123 978
spec 1984 5 1985
spec 1972 1 1986
spec 1952 17 1987
mp 713 1988 978
mp 1772 1933 1989
intro 1990
intro 1991
gen 1992
gen 1993
gen 1994
gen 1995
gen 1996
mp 730 1764 1997
intro 1998
* 667 17
+ 714 2000
= 2001 1773
imp 2002 80
all 2003
imp 2004 80
spec 1790 5 978
spec 2003 1 978
= 2001 1
+ 287 17
+ 274 2000
+ 2010 108
= 2011 1
+ 288 17
+ 123 668
+ 2014 108
= 2015 1
* 1 274
+ 2017 277
= 1 1765
= 1765 1
+ 277 2017
+ 108 123
* 5 667
+ 2022 2023
= 2024 1
+ 2017 108
+ 17 2026
+ 2023 1
+ 108 2028
+ 2023 109
= 2029 2030
+ 123 8
+ 5 124
= 2032 2033
all 2034
spec 34 17 978
spec 2035 2017 2036
spec 2031 108 2037
+ 108 2017
+ 17 2039
+ 123 2023
+ 108 2041
= 2042 109
+ 1 123
= 124 2044
spec 15 108 978
spec 2045 2017 2046
refl 2040
law 2048
subst 2043 2039 2026 2047 2049
+ 2022 1
+ 108 124
= 2051 2052
= 1555 2032
all 2054
spec 23 17 978
spec 2055 108 2056
spec 2053 2017 2057
subst 2025 2040 2027 2050 2058
subst 2025 2027 2018 2038 2059
+ 2022 668
= 2061 2051
* 1 667
= 670 2063
spec 63 274 978
spec 2064 1 2065
refl 279
law 2067
subst 2062 278 2017 2066 2068
+ 1 668
= 1765 2070
spec 2045 17 2046
refl 692
law 2073
subst 2071 333 277 2072 2074
subst 2020 279 2021 2069 2075
subst 2020 2021 2018 2060 2076
subst 2019 692 2018 2077 2074
+ 2026 17
+ 2023 123
+ 2080 108
= 2081 1
+ 2017 333
+ 2023 744
= 2084 2028
refl 2083
law 2086
subst 2085 333 277 2072 2087
+ 2080 1
+ 2023 124
= 2089 2090
* 17 739
+ 2092 5
+ 2093 1
+ 2092 8
= 2094 2095
all 2096
spec 23 2017 978
spec 2097 108 2098
spec 2091 17 2099
subst 2082 2083 2018 2088 2100
= 2015 1318
= 2014 1
= 2014 124
refl 288
law 2105
subst 2104 278 2017 2066 2106
subst 2103 2039 2026 2047 2107
refl 2013
law 2109
subst 2102 288 2026 2108 2110
subst 2016 2079 2018 2101 2111
subst 2016 2018 692 2078 2112
= 2011 1318
refl 2009
law 2115
subst 2114 287 288 978 2116
subst 2012 2013 692 2113 2117
* 5 274
+ 2119 273
= 1 2011
+ 2119 123
+ 2122 17
* 17 667
+ 2124 274
+ 2125 108
= 2126 1
+ 2119 129
+ 2124 714
+ 2124 1
= 2129 2130
+ 274 1
+ 1 274
= 2132 2133
spec 15 123 978
spec 2134 17 2135
refl 2128
law 2137
subst 2131 129 273 2136 2138
+ 2125 1
+ 2124 2132
= 2140 2141
* 108 739
+ 2143 5
+ 2144 1
+ 2143 8
= 2145 2146
all 2147
spec 23 2119 978
spec 2148 123 2149
spec 2142 17 2150
subst 2127 2128 2120 2139 2151
= 2010 1
+ 123 2119
spec 2134 2119 2135
= 2010 2132
spec 2064 5 2065
refl 287
law 2158
subst 2156 275 2119 2157 2159
subst 2153 2154 2122 2155 2160
subst 2114 287 2122 2161 2116
subst 2012 2123 2120 2152 2162
subst 2121 2009 2120 2163 2116
+ 273 2119
+ 108 274
+ 2166 2124
= 2167 1
+ 17 2122
+ 108 2130
+ 2124 109
= 2170 2171
spec 2035 2119 2036
spec 2172 123 2173
+ 17 2154
+ 274 2124
+ 108 2176
= 2177 109
refl 2175
law 2179
subst 2178 2154 2122 2155 2180
+ 2166 1
+ 108 2132
= 2182 2183
spec 2055 123 2056
spec 2184 2119 2185
subst 2168 2175 2169 2181 2186
subst 2168 2169 2120 2174 2187
+ 2166 2000
= 2189 2182
refl 276
law 2191
subst 2190 275 2119 2157 2192
+ 1 2000
= 2001 2194
refl 691
law 2196
subst 2195 129 273 2136 2197
subst 2008 276 2165 2193 2198
subst 2008 2165 2120 2188 2199
subst 2008 2120 2009 2164 2200
subst 2008 2009 692 2118 2201
mp 693 2007 2202
intro 2203
mp 2005 2006 2204
intro 2205
mp 1792 978 2206
intro 2207
gen 2208
mp 291 978 2209
intro 2210
dne 2211
mp 1780 978 2212
intro 2213
gen 2214
mp 294 978 2215
intro 2216
dne 2217
intro 2218
gen 2219
gen 2220
gen 2221
gen 2222
mp 704 1999 2223
intro 2224
imp 631 80
= 1934 1794
imp 2227 80
all 2228
imp 2229 80
imp 2230 80
all 2231
imp 2232 80
= 518 667
imp 2234 80
all 2235
imp 2236 80
= 7 667
imp 2238 80
all 2239
imp 2240 80
imp 2241 539
imp 2237 2242
imp 2233 2243
= 165 739
imp 2245 80
all 2246
imp 2247 80
= 7 739
imp 2249 80
all 2250
imp 2251 80
imp 2252 100
imp 2248 2253
imp 1831 2254
all 2255
spec 389 123 978
spec 2256 5 2257
spec 2244 1 2258
= 669 706
imp 2260 80
all 2261
imp 2262 80
imp 2263 80
all 2264
imp 2265 80
+ 274 670
= 705 2267
imp 2268 80
all 2269
imp 2270 80
imp 2271 80
all 2272
imp 2273 80
+ 667 1784
= 1934 2275
imp 2276 80
all 2277
imp 2278 80
imp 2279 80
all 2280
imp 2281 80
= 1877 1794
imp 2283 80
all 2284
imp 2285 80
imp 2286 80
all 2287
imp 2288 80
imp 2289 2233
imp 2282 2290
= 1953 1824
imp 2292 80
all 2293
imp 2294 80
imp 2295 80
all 2296
imp 2297 80
imp 1831 2298
imp 1960 2299
all 2300
spec 1872 5 1873
spec 2301 108 2302
spec 2291 1 2303
= 274 0
imp 2305 1188
= 212 667
imp 2307 80
all 2308
imp 2309 80
+ 670 5
= 2311 274
imp 2312 80
all 2313
imp 2314 80
imp 2315 80
imp 2241 2316
imp 2317 80
imp 2310 2318
imp 2319 80
imp 2306 2320
imp 2321 80
+ 17 1782
= 2323 2275
imp 2324 80
all 2325
imp 2326 80
imp 2327 80
all 2328
imp 2329 80
imp 2322 2330
imp 454 1259
= 580 667
imp 2333 80
all 2334
imp 2335 80
imp 2336 80
imp 363 2337
imp 2338 80
imp 486 2339
imp 2340 80
imp 2332 2341
imp 2342 80
+ 739 238
= 261 2344
imp 2345 80
all 2346
imp 2347 80
imp 2348 80
all 2349
imp 2350 80
imp 2343 2351
all 2352
spec 602 108 978
spec 2353 123 2354
spec 2331 5 2355
mp 653 2356 978
mp 2274 2304 2357
= 2014 706
imp 2359 80
all 2360
imp 2361 80
imp 2362 80
all 2363
imp 2364 80
+ 274 1782
= 2366 1794
imp 2367 80
all 2368
imp 2369 80
imp 2370 80
all 2371
imp 2372 80
imp 2373 2289
imp 1885 2374
= 1896 1824
imp 2376 80
all 2377
imp 2378 80
imp 2379 80
all 2380
imp 2381 80
imp 1831 2382
imp 1903 2383
all 2384
spec 1872 108 1873
spec 2385 17 2386
spec 2375 1 2387
mp 678 2388 978
+ 17 668
= 2390 671
imp 2391 80
all 2392
imp 2393 80
imp 2394 80
all 2395
imp 2396 80
+ 108 1782
= 2398 1794
imp 2399 80
all 2400
imp 2401 80
imp 2402 80
all 2403
imp 2404 80
= 2323 1935
imp 2406 80
all 2407
imp 2408 80
imp 2409 80
all 2410
imp 2411 80
imp 2405 2412
+ 17 1812
= 2414 1815
imp 2415 80
all 2416
imp 2417 80
imp 2418 80
all 2419
imp 2420 80
imp 1831 2421
all 2422
spec 323 123 978
spec 2423 1 2424
spec 2413 17 2425
imp 2305 551
= 2311 123
imp 2428 80
all 2429
imp 2430 80
imp 2431 80
imp 2241 2432
imp 2433 80
imp 2310 2434
imp 2435 80
imp 2427 2436
imp 2437 80
= 2323 1878
imp 2439 80
all 2440
imp 2441 80
imp 2442 80
all 2443
imp 2444 80
imp 2438 2445
imp 454 1188
= 580 274
imp 2448 80
all 2449
imp 2450 80
imp 2451 80
imp 363 2452
imp 2453 80
imp 486 2454
imp 2455 80
imp 2447 2456
imp 2457 80
+ 667 238
= 261 2459
imp 2460 80
all 2461
imp 2462 80
imp 2463 80
all 2464
imp 2465 80
imp 2458 2466
all 2467
spec 602 17 978
spec 2468 123 2469
spec 2446 1 2470
mp 666 2471 978
mp 2397 2426 2472
mp 2365 2389 2473
mp 2266 2358 2474
mp 713 2259 2475
mp 650 978 978
intro 2477
intro 2478
mp 652 978 2479
intro 2480
dne 2481
= 0 123
imp 2483 80
= 2 274
imp 2485 80
all 2486
imp 2487 80
imp 1707 216
imp 93 2489
spec 206 0 978
spec 2490 123 2491
spec 93 123 978
mp 2488 2492 2493
refl 0
law 2495
subst 187 0 123 978 2496
mp 631 978 2497
intro 2498
mp 2484 2494 2499
mp 637 2482 2500
mp 641 978 978
intro 2502
intro 2503
mp 648 2501 2504
intro 2505
dne 2506
mp 641 2476 2507
mp 663 978 978
intro 2509
intro 2510
mp 665 978 2511
intro 2512
dne 2513
mp 637 2514 2500
mp 532 978 978
intro 2516
intro 2517
mp 661 2515 2518
intro 2519
dne 2520
mp 532 2508 2521
mp 100 978 2522
intro 2523
= 1 5
mp 654 978 978
intro 2526
intro 2527
mp 665 978 2528
intro 2529
dne 2530
mp 631 2531 978
refl 1
law 2533
subst 2525 1 17 2532 2534
+ 274 614
+ 123 48
= 2536 2537
imp 2538 80
all 2539
imp 2540 80
imp 2541 80
all 2542
imp 2543 80
= 108 17
imp 2544 2545
imp 2545 2544
imp 2547 80
imp 2546 2548
+ 667 614
= 2550 616
imp 2551 80
all 2552
imp 2553 80
imp 2554 80
all 2555
imp 2556 80
imp 2557 845
imp 845 2557
imp 2559 80
imp 2558 2560
imp 2561 80
spec 629 108 978
spec 2562 17 2563
mp 2546 978 978
intro 2565
intro 2566
mp 2549 2564 2567
intro 2568
dne 2569
+ 667 66
+ 274 67
= 2571 2572
imp 2573 80
all 2574
imp 2575 80
imp 2576 80
all 2577
imp 2578 80
subst 2579 123 0 978 978
mp 2544 2570 2580
subst 845 17 1 2535 2581
mp 633 978 978
intro 2583
intro 2584
mp 652 978 2585
intro 2586
dne 2587
mp 631 2588 978
subst 539 108 1 2582 2589
mp 100 978 2590
intro 2591
mp 2226 2524 2592
intro 2593
dne 2594
intro 2595
mp 679 978 2596
= 705 671
imp 2598 80
all 2599
imp 2600 80
imp 2601 80
all 2602
imp 2603 80
+ 108 670
= 669 2605
imp 2606 80
all 2607
imp 2608 80
imp 2609 80
all 2610
imp 2611 80
+ 123 1784
= 1877 2613
imp 2614 80
all 2615
imp 2616 80
imp 2617 80
all 2618
imp 2619 80
imp 2233 2289
imp 2620 2621
spec 2385 5 2386
spec 2622 17 2623
= 2323 2613
imp 2625 80
all 2626
imp 2627 80
imp 2628 80
all 2629
imp 2630 80
imp 2233 2631
spec 2423 5 2424
spec 2632 108 2633
mp 2274 2634 2357
mp 2612 2624 2635
subst 578 5 1 978 1532
subst 2445 1 5 2637 2472
mp 2604 2636 2638
intro 2639
mp 680 2597 2640
intro 2641
intro 2642
intro 2643
gen 2644
gen 2645
gen 2646
gen 2647
gen 2648
mp 690 2225 2649
intro 2650
* 0 17
+ 123 2652
= 2653 1
= 615 1
add0 17
law 2656
= 615 109
spec 49 1 978
refl 616
law 2660
subst 2658 48 0 2659 2661
subst 2655 1624 17 2657 2662
subst 2654 616 17 2663 978
= 1 2653
+ 108 0
add0 108
law 2667
= 2653 124
spec 49 5 978
refl 615
law 2671
subst 2669 614 0 2670 2672
subst 2654 2666 108 2668 2673
subst 2665 615 108 2674 2672
subst 845 615 17 2664 2675
mp 2545 978 2676
intro 2677
gen 2678
mp 619 978 2679
intro 2680
dne 2681
mp 37 978 2682
intro 2683
gen 2684
mp 622 978 2685
intro 2686
dne 2687
intro 2688
mp 624 978 2689
+ 123 614
= 2691 616
imp 2692 80
all 2693
imp 2694 80
imp 2695 80
all 2696
imp 2697 80
+ 17 614
= 2699 616
imp 2700 80
all 2701
imp 2702 80
imp 2703 80
all 2704
imp 2705 80
spec 612 0 978
spec 2706 5 2707
subst 2698 5 1 978 2708
intro 2709
mp 625 2690 2710
intro 2711
gen 2712
gen 2713
mp 630 2651 2714
intro 2715
* 17 0
+ 5 2717
+ 5 67
= 2718 2719
imp 2720 80
all 2721
imp 2722 80
spec 609 0 978
* 5 0
+ 1 2725
= 2726 2726
spec 2721 0 978
refl 2726
law 2729
mp 2727 2728 2730
intro 2731
mp 2723 2724 2732
intro 2733
gen 2734
gen 2735
mp 613 2716 2736
intro 2737
imp 453 187
+ 144 1
= 2740 123
imp 2741 80
imp 463 2742
imp 2743 80
imp 2744 80
all 2745
imp 2746 80
imp 459 2747
imp 2748 80
imp 2739 2749
imp 2750 80
imp 2751 80
all 2752
imp 1258 80
all 2754
imp 2755 80
imp 486 2756
imp 2757 80
imp 482 2758
imp 2759 80
imp 2760 80
all 2761
imp 2762 80
spec 494 17 978
spec 2763 5 2764
+ 274 303
= 302 2766
imp 2767 80
all 2768
imp 2769 80
imp 2770 80
all 2771
imp 2772 80
spec 2771 1 978
+ 108 2717
= 2719 2775
spec 594 0 978
= 261 1
+ 144 17
= 2779 1
* 108 0
+ 123 2781
= 1 2782
= 2782 1
= 2782 124
mul0 17
law 2786
refl 2775
law 2788
subst 2785 2717 0 2787 2789
subst 2784 2666 108 2668 2790
subst 2783 2775 108 2791 2789
imp 453 632
+ 238 17
= 2794 123
imp 2795 80
all 2796
imp 2797 80
imp 2798 80
imp 380 2799
imp 2800 80
imp 459 2801
imp 2802 80
imp 2793 2803
imp 2804 80
= 108 0
imp 2806 454
= 212 123
imp 2808 80
all 2809
imp 2810 80
= 143 274
imp 2812 80
imp 532 2813
imp 2814 80
imp 2815 80
all 2816
imp 2817 80
imp 2811 2818
imp 2819 80
imp 2807 2820
imp 2821 80
imp 2806 1188
+ 303 5
= 2824 274
imp 2825 80
all 2826
imp 2827 80
imp 2828 80
imp 463 2829
imp 2830 80
imp 2811 2831
imp 2832 80
imp 2823 2833
imp 2834 80
imp 2835 2741
imp 2822 2836
imp 631 454
* 274 17
+ 2839 1
= 2840 667
imp 2841 80
imp 2241 2842
imp 2843 80
imp 2844 80
all 2845
imp 2846 80
imp 637 2847
imp 2848 80
imp 2838 2849
imp 2850 80
imp 631 1259
= 655 667
imp 2853 80
all 2854
imp 2855 80
imp 2856 80
imp 532 2857
imp 2858 80
imp 637 2859
imp 2860 80
imp 2852 2861
imp 2862 80
imp 2863 534
imp 2851 2864
all 2865
= 465 739
imp 2867 80
imp 463 2868
imp 2869 80
imp 2870 80
all 2871
imp 2872 80
imp 459 2873
imp 2874 80
imp 455 2875
imp 2876 80
= 1 667
imp 453 2878
= 553 739
imp 2880 80
all 2881
imp 2882 80
imp 2883 80
imp 384 2884
imp 2885 80
imp 459 2886
imp 2887 80
imp 2879 2888
imp 2889 80
= 439 667
imp 2890 2891
imp 2877 2892
all 2893
all 2894
spec 576 108 978
spec 2895 17 2896
spec 2866 1 2897
spec 2837 5 2898
mp 2751 2899 978
mp 2805 2900 978
subst 2780 108 2775 2792 2901
* 1 17
+ 2903 5
= 1 2779
= 2779 42
* 1 108
= 238 2907
spec 63 17 978
spec 2908 1 2909
refl 580
law 2911
subst 2906 67 2903 2910 2912
subst 2905 580 2904 2913 2912
+ 5 2903
spec 1618 2903 1619
= 261 25
refl 2719
law 2918
subst 2917 67 2903 2910 2919
subst 2778 2915 2904 2916 2920
subst 2778 2904 580 2914 2921
subst 2778 580 2775 2902 2922
mp 2776 2777 2923
intro 2924
mp 596 2774 2925
intro 2926
mp 2773 978 2927
intro 2928
gen 2929
mp 2753 2765 2930
intro 2931
dne 2932
intro 2933
gen 2934
gen 2935
gen 2936
mp 603 2738 2937
intro 2938
imp 453 80
imp 2806 453
+ 523 1
= 2942 274
imp 2943 80
imp 532 2944
imp 2945 80
imp 2946 80
all 2947
imp 2948 80
imp 2811 2949
imp 2950 80
imp 2941 2951
imp 2952 80
imp 2835 469
imp 2953 2954
imp 2811 2955
imp 2863 537
imp 2851 2957
imp 637 2958
all 2959
imp 2891 80
imp 384 2961
imp 2962 80
imp 2890 2963
imp 2877 2964
imp 459 2965
all 2966
all 2967
spec 570 108 978
spec 2968 17 2969
spec 2960 5 2970
spec 2956 1 2971
imp 1705 80
= 2 108
imp 2974 80
all 2975
imp 2976 80
spec 2490 17 2491
spec 93 17 978
mp 2977 2978 2979
subst 187 0 17 978 2496
mp 453 978 2981
intro 2982
mp 2973 2980 2983
mp 459 2972 2984
mp 476 2985 978
mp 564 2986 978
mp 442 2987 1747
intro 2988
dne 2989
mp 440 978 2990
intro 2991
+ 464 5
= 2993 1
mp 552 978 978
intro 2995
intro 2996
mp 563 978 2997
intro 2998
dne 2999
mp 453 3000 978
spec 3 1 978
= 2993 13
= 464 1
= 464 2903
refl 66
law 3006
subst 3005 17 0 978 3007
subst 3004 614 0 2670 3008
refl 439
law 3010
subst 3003 66 0 3009 3011
subst 2994 2 1 3002 3012
subst 2994 1 108 3001 3013
mp 440 978 3014
intro 3015
mp 2940 2992 3016
intro 3017
dne 3018
intro 3019
intro 3020
gen 3021
gen 3022
gen 3023
gen 3024
mp 577 2939 3025
intro 3026
mp 473 978 978
intro 3028
intro 3029
mp 475 978 3030
intro 3031
dne 3032
mp 459 3033 978
= 165 123
imp 3035 80
all 3036
imp 3037 80
= 2993 123
imp 3039 80
imp 3038 3040
imp 3041 80
+ 303 17
= 3043 274
imp 3044 80
all 3045
imp 3046 80
imp 3047 80
imp 3038 3048
imp 3049 80
imp 522 3045
imp 3051 80
* 274 123
+ 3053 1
= 3054 667
imp 3055 80
imp 2241 3056
imp 3057 80
= 5 17
imp 3059 80
imp 754 3060
+ 523 5
= 3062 274
imp 3063 80
imp 641 3064
imp 3065 80
+ 3053 17
= 3067 667
imp 3068 80
imp 2237 3069
imp 3070 80
+ 275 1
= 3072 667
imp 3073 80
imp 2241 3074
imp 3075 80
= 123 5
imp 3077 540
imp 3078 80
imp 3076 3079
imp 3071 3080
= 497 739
imp 3082 80
all 3083
imp 3084 80
* 667 274
+ 3086 108
= 3087 739
imp 3088 80
imp 3085 3089
imp 3090 80
+ 668 1
= 3092 739
imp 3093 80
imp 2252 3094
imp 3095 80
= 274 5
imp 754 80
imp 3097 3098
imp 3099 80
imp 3096 3100
imp 3091 3101
all 3102
= 518 834
imp 3104 80
all 3105
imp 3106 80
* 739 667
+ 3108 17
= 3109 834
imp 3110 80
imp 3107 3111
imp 3112 80
= 7 834
imp 3114 80
all 3115
imp 3116 80
+ 1782 1
= 3118 834
imp 3119 80
imp 3117 3120
imp 3121 80
= 667 5
imp 3123 540
imp 3124 80
imp 3122 3125
imp 3113 3126
all 3127
all 3128
= 518 884
imp 3130 80
all 3131
imp 3132 80
* 834 108
+ 3134 17
= 3135 884
imp 3136 80
imp 3133 3137
imp 3138 80
= 7 884
imp 3140 80
all 3141
imp 3142 80
+ 1812 1
= 3144 884
imp 3145 80
imp 3143 3146
imp 3147 80
imp 3148 542
imp 3139 3149
all 3150
all 3151
all 3152
= 524 928
imp 3154 80
imp 522 3155
imp 3156 80
= 533 928
imp 3158 80
imp 532 3159
imp 3160 80
imp 3161 542
imp 3157 3162
all 3163
all 3164
all 3165
all 3166
spec 549 274 978
spec 3167 123 3168
spec 3153 108 3169
spec 3129 5 3170
spec 3103 1 3171
spec 3081 17 3172
mp 3066 3173 978
mp 3052 3174 978
mp 3059 978 978
intro 3176
intro 3177
mp 3061 3175 3178
intro 3179
dne 3180
subst 3058 5 17 3181 978
intro 3182
mp 522 978 978
mp 3044 3184 978
intro 3185
mp 3052 3183 3186
mp 528 978 3187
intro 3188
gen 3189
mp 3046 978 3190
intro 3191
dne 3192
intro 3193
mp 3047 978 978
intro 3195
intro 3196
mp 3049 978 3197
intro 3198
dne 3199
mp 3047 3194 3200
intro 3201
mp 3038 978 978
intro 3203
intro 3204
mp 3049 978 3205
intro 3206
dne 3207
mp 3038 3202 3208
intro 3209
imp 2806 1382
imp 2811 3050
imp 3212 80
imp 3211 3213
mp 3212 978 978
intro 3215
intro 3216
mp 3214 978 3217
intro 3218
dne 3219
mp 2811 3220 978
mp 3050 3210 3221
intro 3222
mp 466 978 978
intro 3224
intro 3225
mp 468 978 3226
intro 3227
dne 3228
mp 466 3223 3229
intro 3230
mp 463 978 978
intro 3232
intro 3233
mp 468 978 3234
intro 3235
dne 3236
mp 463 3231 3237
intro 3238
mp 469 3239 978
mp 3042 978 3240
intro 3241
gen 3242
mp 471 3034 3243
intro 3244
dne 3245
intro 3246
intro 3247
intro 3248
gen 3249
gen 3250
gen 3251
gen 3252
mp 571 3027 3253
intro 3254
= 274 189
imp 3256 80
all 3257
spec 413 123 978
= 212 420
imp 3260 80
all 3261
imp 3262 80
= 212 496
imp 3264 80
all 3265
imp 3266 80
imp 1662 216
imp 3267 3268
spec 1719 164 1720
spec 3269 123 3270
spec 1723 17 1724
mp 2977 3272 2979
mp 3263 3271 3273
intro 3184
intro 3275
mp 527 978 3276
intro 3277
dne 3278
mp 522 3274 3279
mp 637 3259 3280
= 123 17
imp 538 80
imp 3282 3283
imp 3284 80
* 189 123
+ 3286 108
= 3287 667
imp 3288 80
imp 1290 3289
imp 3290 80
* 189 17
+ 3292 5
= 3293 667
imp 3294 80
imp 169 3295
imp 3296 80
= 109 274
imp 3298 80
all 3299
imp 3300 80
= 2132 108
imp 3302 80
all 3303
imp 3304 80
+ 667 1
= 3306 5
imp 3307 80
all 3308
imp 3309 80
= 8 667
imp 3311 80
all 3312
imp 3313 80
= 274 1
imp 3314 3315
imp 3310 3316
spec 210 123 978
spec 3317 17 3318
* 6 108
+ 3320 17
= 3321 739
+ 55 123
= 3323 739
= 8 123
imp 3325 80
all 3326
imp 3327 80
imp 3324 3328
imp 3322 3329
imp 1652 3330
= 497 420
imp 3332 80
all 3333
imp 3334 80
* 164 5
+ 3336 108
= 3337 834
* 164 1
+ 3339 274
= 3340 834
imp 3341 200
imp 3338 3342
imp 3335 3343
all 3344
= 804 496
imp 3346 80
all 3347
imp 3348 80
* 420 5
+ 3350 123
= 3351 884
+ 425 17
= 3353 884
imp 3354 200
imp 3352 3355
imp 3349 3356
all 3357
all 3358
= 504 928
= 507 928
imp 3361 200
imp 3360 3362
imp 502 3363
all 3364
all 3365
all 3366
v n11
= 504 3368
= 507 3368
imp 3370 200
imp 3369 3371
imp 502 3372
all 3373
all 3374
all 3375
all 3376
spec 516 667 978
spec 3377 1 3378
spec 3367 5 3379
spec 3359 108 3380
spec 3345 17 3381
spec 3331 123 3382
mp 169 3383 978
mp 3294 3384 978
mp 3288 3385 978
mp 3305 3319 3386
= 804 164
imp 3388 80
all 3389
imp 3390 80
* 6 274
+ 3392 123
= 3393 739
+ 55 17
= 3395 739
imp 3396 3314
imp 3394 3397
imp 3391 3398
s 667
+ 3400 1
= 3401 420
imp 3402 80
all 3403
imp 3404 80
+ 3336 274
= 3406 834
+ 3339 108
= 3408 834
imp 3409 200
imp 3407 3410
imp 3405 3411
all 3412
s 739
+ 3414 1
= 3415 496
imp 3416 80
all 3417
imp 3418 80
+ 3350 667
= 3420 884
imp 3421 3355
imp 3419 3422
all 3423
all 3424
spec 3367 108 3379
spec 3425 5 3426
spec 3413 123 3427
spec 3399 17 3428
mp 1290 3429 978
mp 3288 3430 978
mp 3294 3431 978
mp 3301 3387 3432
mp 3282 978 3433
+ 3286 5
= 3287 3435
= 2044 42
imp 3437 3282
= 2133 13
imp 3439 3097
all 3440
spec 46 108 978
spec 3441 5 3442
spec 3438 3286 3443
= 3393 1
= 739 1
= 3321 3395
refl 123
law 3448
subst 1259 123 17 3433 3449
refl 3293
law 3451
subst 3447 17 123 3450 3452
= 1 3321
subst 3454 3293 667 978 3452
subst 3446 3293 3435 3453 3455
subst 3445 667 3435 3456 978
mp 3436 3444 3457
mp 538 3434 3458
intro 3459
intro 3460
mp 3294 978 978
intro 3462
intro 3463
mp 3296 978 3464
intro 3465
dne 3466
mp 3294 3461 3467
intro 3468
mp 169 978 978
intro 3470
intro 3471
mp 3296 978 3472
intro 3473
dne 3474
mp 169 3469 3475
intro 3476
+ 2907 17
= 3478 739
imp 3479 80
imp 1586 3480
imp 3481 80
subst 3482 274 189 978 978
mp 3297 3477 3483
intro 3484
mp 3288 978 978
intro 3486
intro 3487
mp 3290 978 3488
intro 3489
dne 3490
mp 3288 3485 3491
intro 3492
mp 1290 978 978
intro 3494
intro 3495
mp 3290 978 3496
intro 3497
dne 3498
mp 1290 3493 3499
intro 3500
= 804 5
imp 3502 80
all 3503
imp 3504 80
+ 2017 123
= 3506 739
imp 3507 80
imp 3505 3508
imp 3509 80
subst 3510 274 189 978 978
mp 3291 3501 3511
mp 3285 978 3512
intro 3513
gen 3514
mp 3258 3281 3515
intro 3516
dne 3517
intro 3518
intro 3519
gen 3520
gen 3521
gen 3522
gen 3523
gen 3524
gen 3525
mp 550 3255 3526
intro 3527
* 498 17
+ 3529 123
s 3530
+ 3531 1
= 3532 3530
imp 3533 80
all 3534
imp 3535 80
spec 177 504 978
* 498 5
+ 3538 108
+ 3539 1
= 3540 3530
imp 3541 80
all 3542
imp 3543 80
= 3532 3539
imp 3545 80
all 3546
imp 3547 80
* 3400 108
+ 3549 274
s 3550
+ 3551 1
* 3400 17
+ 3553 123
= 3552 3554
imp 3555 80
all 3556
imp 3557 80
+ 3554 1
= 3559 5
imp 3560 80
all 3561
imp 3562 80
= 3552 5
imp 3564 80
all 3565
imp 3566 80
imp 3563 3567
imp 3558 3568
* 3414 123
+ 3570 667
s 3571
+ 3572 1
= 3573 17
imp 3574 80
all 3575
imp 3576 80
= 3573 5
imp 3578 80
all 3579
imp 3580 80
imp 104 3581
imp 3577 3582
all 3583
s 504
spec 121 3585 978
spec 3584 507 3586
spec 3569 504 3587
+ 3529 498
+ 3589 1
= 3590 3539
imp 3591 80
all 3592
imp 3593 80
= 3532 3589
imp 3595 80
all 3596
imp 3597 80
+ 3549 3400
= 3552 3599
imp 3600 80
all 3601
imp 3602 80
+ 3599 1
= 3604 5
imp 3605 80
all 3606
imp 3607 80
imp 3608 3567
imp 3603 3609
+ 503 496
spec 3584 3611 3586
spec 3610 507 3612
+ 3529 496
+ 3614 1
= 3615 3589
imp 3616 80
all 3617
imp 3618 80
= 3532 3614
imp 3620 80
all 3621
imp 3622 80
+ 3549 498
= 3552 3624
imp 3625 80
all 3626
imp 3627 80
+ 3624 1
= 3629 5
imp 3630 80
all 3631
imp 3632 80
imp 3633 3567
imp 3628 3634
+ 503 420
spec 3584 3636 3586
spec 3635 3611 3637
= 3585 3636
= 3531 1
imp 3640 3567
spec 106 3585 978
spec 3641 3636 3642
= 1 3614
addS 503 108
law 3645
refl 3636
law 3647
subst 3644 3636 3585 3646 3648
mp 3639 3643 3649
mp 3623 3638 3650
+ 3529 1
= 3652 3529
imp 3653 80
all 3654
imp 3655 80
+ 3549 1
= 3657 3549
imp 3658 80
all 3659
imp 3660 80
+ 3549 5
= 3629 3662
imp 3663 80
all 3664
imp 3665 80
imp 3505 3666
imp 3661 3667
+ 3570 1
= 3669 3570
imp 3670 80
all 3671
imp 3672 80
+ 3570 17
+ 3674 1
+ 3570 5
= 3675 3676
imp 3677 80
all 3678
imp 3679 80
imp 104 3680
imp 3673 3681
all 3682
s 834
* 3684 274
+ 3685 1
= 3686 108
imp 3687 80
all 3688
imp 3689 80
+ 3685 17
+ 3691 1
= 3692 131
imp 3693 80
all 3694
imp 3695 80
imp 104 3696
imp 3690 3697
all 3698
all 3699
spec 140 503 978
spec 3700 503 3701
spec 3683 420 3702
spec 3668 496 3703
spec 88 503 978
mp 3656 3704 3705
mp 502 3706 978
mp 3619 3651 3707
mp 3598 3613 3708
+ 3538 1
= 3710 3539
imp 3711 80
all 3712
imp 3713 80
= 3590 3538
imp 3715 80
all 3716
imp 3717 80
= 3604 3553
imp 3719 80
all 3720
imp 3721 80
+ 3553 1
= 3723 5
imp 3724 80
all 3725
imp 3726 80
imp 3727 3608
imp 3722 3728
+ 3570 3414
+ 3730 1
= 3731 17
imp 3732 80
all 3733
imp 3734 80
= 3731 5
imp 3736 80
all 3737
imp 3738 80
imp 104 3739
imp 3735 3740
all 3741
spec 121 3611 978
spec 3742 506 3743
spec 3729 507 3744
* 498 164
+ 3746 1
= 3747 3538
imp 3748 80
all 3749
imp 3750 80
= 3590 3746
imp 3752 80
all 3753
imp 3754 80
* 3400 420
= 3604 3756
imp 3757 80
all 3758
imp 3759 80
+ 3756 1
= 3761 5
imp 3762 80
all 3763
imp 3764 80
imp 3765 3608
imp 3760 3766
* 496 6
spec 3742 3768 3743
spec 3767 506 3769
= 3611 3768
= 3589 1
imp 3772 3608
spec 106 3611 978
spec 3773 3768 3774
= 1 3746
mulS 496 5
law 3777
refl 3768
law 3779
subst 3776 3768 3611 3778 3780
mp 3771 3775 3781
mp 3755 3770 3782
= 804 498
imp 3784 80
all 3785
imp 3786 80
= 3401 3400
imp 3788 80
all 3789
imp 3790 80
* 3400 5
= 3761 3792
imp 3793 80
all 3794
imp 3795 80
imp 1586 3796
imp 3791 3797
= 3415 3414
imp 3799 80
all 3800
imp 3801 80
* 3414 17
+ 3803 1
* 3414 5
= 3804 3805
imp 3806 80
all 3807
imp 3808 80
imp 104 3809
imp 3802 3810
all 3811
+ 3684 1
= 3813 108
imp 3814 80
all 3815
imp 3816 80
* 3684 17
+ 3818 1
= 3819 144
imp 3820 80
all 3821
imp 3822 80
imp 104 3823
imp 3817 3824
all 3825
all 3826
spec 153 496 978
spec 3827 496 3828
spec 3812 6 3829
spec 3798 1 3830
spec 88 496 978
mp 3787 3831 3832
mp 182 3833 978
mp 3751 3783 3834
mp 3718 3745 3835
= 507 507
spec 3712 17 978
refl 507
law 3839
mp 3837 3838 3840
intro 3841
mp 3714 3836 3842
mp 3594 3709 3843
mp 3548 3588 3844
= 507 504
= 3539 1
imp 3847 3563
spec 106 507 978
spec 3848 504 3849
= 1 3530
refl 504
law 3852
subst 3851 504 274 978 3853
subst 3847 274 504 3854 978
mp 3846 3850 3855
mp 3544 3845 3856
mp 3536 3537 3857
intro 3858
imp 200 80
spec 365 1 978
spec 364 5 3861
mp 3860 3862 978
mp 182 3859 3863
intro 3864
dne 3865
intro 3866
intro 3867
intro 3868
gen 3869
gen 3870
gen 3871
gen 3872
gen 3873
gen 3874
mp 517 3528 3875
intro 3876
imp 1463 80
all 3878
imp 3879 80
imp 3880 80
all 3881
imp 3882 80
imp 216 3883
spec 451 5 978
spec 3884 1 3885
spec 2490 1 2491
mp 93 3887 1726
subst 187 0 1 978 2496
mp 187 978 3889
intro 3890
mp 1707 3888 3891
mp 216 3886 3892
imp 2753 80
imp 2806 187
imp 537 80
all 3896
imp 3897 80
imp 2811 3898
imp 3899 80
imp 3895 3900
imp 3901 80
imp 3902 80
all 3903
imp 3904 80
spec 3903 5 978
imp 469 2953
imp 537 2851
all 3908
imp 2963 2877
all 3910
all 3911
spec 480 108 978
spec 3912 17 3913
spec 3909 5 3914
spec 3907 1 3915
mp 443 3916 978
mp 476 3906 3917
intro 3918
mp 3905 978 3919
intro 3920
gen 3921
mp 445 978 3922
intro 3923
dne 3924
mp 3894 978 3925
intro 3926
gen 3927
mp 448 3893 3928
intro 3929
dne 3930
mp 493 978 3931
intro 3932
= 0 0
imp 187 3934
+ 2725 1
= 3936 17
imp 3937 80
imp 363 3938
imp 3939 80
imp 3940 80
all 3941
imp 3942 80
imp 216 3943
imp 3944 80
imp 3935 3945
imp 3946 80
spec 491 0 978
intro 2496
mp 3935 978 3949
spec 1708 1 1709
mp 216 3951 978
subst 2525 1 0 978 2534
mp 1706 3952 3953
intro 3954
dne 3955
intro 3956
mp 3944 3950 3957
intro 3958
mp 3947 3948 3959
intro 3960
mp 493 978 3961
intro 3962
mp 188 3933 3963
intro 3964
dne 3965
gen 3966
gen 3967
mp 495 3877 3968
intro 3969
mp 455 978 1741
spec 470 1 978
mp 443 3972 978
intro 3973
intro 3974
mp 473 3971 3975
intro 3976
intro 3977
gen 3978
gen 3979
gen 3980
gen 3981
mp 481 3970 3982
intro 3983
spec 413 1 978
mp 216 3985 978
imp 2747 80
all 3987
imp 3988 80
imp 2756 80
all 3990
imp 3991 80
subst 578 5 189 978 1532
= 7 164
imp 3994 80
all 3995
imp 3996 80
+ 3339 5
= 3998 123
imp 3999 80
all 4000
imp 4001 80
imp 4002 80
imp 3997 4003
imp 4004 80
imp 4005 80
all 4006
spec 437 1 978
spec 436 17 4008
= 7 496
imp 4010 80
all 4011
imp 4012 80
+ 3350 1
= 4014 274
imp 4015 80
imp 4013 4016
imp 4017 80
imp 4018 80
all 4019
imp 4020 80
imp 4021 80
all 4022
imp 4023 80
= 7 498
imp 4025 80
all 4026
imp 4027 80
+ 503 1
= 4029 667
imp 4030 80
imp 4028 4031
imp 4032 80
imp 4033 80
all 4034
imp 4035 80
imp 4036 80
all 4037
imp 4038 80
spec 4037 1 978
= 165 420
imp 4041 80
all 4042
imp 4043 80
imp 4044 4000
imp 4045 80
spec 4019 5 978
mp 4044 978 978
mp 3999 4048 978
intro 4049
mp 4046 4047 4050
intro 4051
mp 4021 4040 4052
intro 4053
mp 4039 978 4054
intro 4055
gen 4056
mp 4001 978 4057
intro 4058
dne 4059
intro 4060
mp 4002 978 978
intro 4062
intro 4063
mp 4004 978 4064
intro 4065
dne 4066
mp 4002 4061 4067
intro 4068
mp 3997 978 978
intro 4070
intro 4071
mp 4004 978 4072
intro 4073
dne 4074
mp 3997 4069 4075
intro 4076
mp 4005 4077 978
mp 4024 978 4078
intro 4079
gen 4080
mp 4007 4009 4081
intro 4082
dne 4083
subst 3992 189 5 3993 4084
mp 3989 978 4085
intro 4086
gen 4087
mp 192 3986 4088
intro 4089
dne 4090
intro 4091
gen 4092
gen 4093
mp 452 3984 4094
intro 4095
= 426 164
imp 4097 80
all 4098
imp 4099 80
imp 4100 80
imp 424 4101
imp 4102 80
imp 4103 80
all 4104
imp 4105 80
imp 436 4106
all 4107
= 3998 0
imp 4109 80
all 4110
imp 4111 80
imp 4112 80
imp 3997 4113
imp 4114 80
imp 4115 80
all 4116
imp 4117 80
ind 436
+ 55 0
= 4120 0
imp 4121 80
all 4122
imp 4123 80
imp 4124 80
imp 418 4125
imp 4126 80
spec 4116 0 978
spec 418 1 978
mp 418 978 4129
* 189 0
+ 4131 0
= 4132 0
spec 4122 0 978
* 6 0
+ 4135 0
= 4136 1
mul0 189
law 4138
add0 4131
law 4140
subst 4137 4131 0 4139 4141
mp 4133 4134 4142
intro 4143
mp 4124 4130 4144
intro 4145
mp 4127 4128 4146
intro 4147
mp 4118 4119 4148
+ 506 5
= 4150 420
imp 4151 80
all 4152
imp 4153 80
imp 4154 80
imp 4013 4155
imp 4156 80
imp 4157 80
all 4158
imp 4159 80
mp 430 978 978
intro 4161
intro 4162
mp 432 978 4163
intro 4164
dne 4165
* 498 1
+ 4167 5
= 4168 496
imp 4169 80
all 4170
imp 4171 80
imp 4172 80
imp 4028 4173
imp 4174 80
imp 4175 80
all 4176
imp 4177 80
= 6 420
imp 4179 80
s 164
+ 4181 1
= 4182 496
imp 4183 80
all 4184
imp 4185 80
+ 506 164
= 4187 420
imp 4188 80
all 4189
imp 4190 80
imp 4191 80
imp 4186 4192
imp 4193 80
spec 4176 6 978
= 165 496
imp 4196 80
all 4197
imp 4198 80
imp 1617 80
s 420
+ 4201 1
= 4202 5
imp 4203 80
all 4204
imp 4205 80
imp 4200 4206
imp 1586 4207
spec 206 6 978
spec 4208 420 4209
mp 4199 4210 978
mp 4180 4211 978
mp 4186 978 4212
+ 425 6
= 4214 164
spec 4189 1 978
+ 503 164
= 4217 1
s 426
+ 503 17
s 4220
= 4221 189
refl 4219
law 4223
subst 4222 426 17 978 4224
addS 425 5
law 4226
subst 4218 4219 164 4225 4227
mp 4215 4216 4228
intro 4229
mp 4191 4213 4230
intro 4231
mp 4194 4195 4232
intro 4233
mp 4178 978 4234
intro 4235
+ 506 0
= 4237 420
imp 4238 80
all 4239
imp 4240 80
imp 4241 80
imp 3267 4242
imp 4243 80
spec 4176 0 978
spec 418 108 978
mp 3267 978 4246
* 420 189
+ 4248 0
= 4249 164
spec 4239 189 978
+ 3768 0
= 4252 1
+ 425 420
= 3611 1
+ 61 1
+ 61 164
= 4256 4257
= 1 496
subst 1616 6 420 978 1640
refl 420
law 4261
subst 4259 420 6 4260 4262
+ 55 6
refl 4264
law 4265
subst 4258 6 420 4263 4266
subst 4255 4214 164 4228 4267
mulS 420 1
law 4269
add0 4248
law 4271
subst 4253 4248 4254 4270 4272
subst 4253 4254 164 4268 4273
mp 4250 4251 4274
intro 4275
mp 4241 4247 4276
intro 4277
mp 4244 4245 4278
intro 4279
mp 4178 978 4280
intro 4281
mp 4180 4236 4282
intro 4283
dne 4284
mp 4178 978 4285
intro 4286
gen 4287
mp 429 4166 4288
intro 4289
dne 4290
intro 4291
mp 424 978 978
intro 4293
intro 4294
mp 432 978 4295
intro 4296
dne 4297
mp 424 4292 4298
mp 4160 978 4299
intro 4300
gen 4301
mp 435 978 4302
intro 4303
dne 4304
intro 4305
gen 4306
mp 4108 4149 4307
gen 4308
mp 438 4096 4309
intro 4310
gen 1727
mp 419 4311 4312
intro 4313
spec 194 1 978
mp 188 4315 3955
intro 4316
gen 4317
mp 414 4314 4318
intro 4319
= 2366 2613
imp 4321 80
all 4322
imp 4323 80
imp 4324 80
all 4325
+ 274 1814
= 1896 4327
imp 4328 80
all 4329
imp 4330 80
imp 4331 80
all 4332
imp 4333 80
+ 834 1842
+ 667 1844
= 4335 4336
imp 4337 80
all 4338
imp 4339 80
imp 4340 80
all 4341
imp 4342 80
* 834 129
+ 739 4344
= 4345 4327
imp 4346 80
all 4347
imp 4348 80
spec 4341 131 978
* 739 131
+ 667 4351
* 739 25
+ 123 4353
= 4352 4354
spec 4347 25 978
= 4345 1
* 739 108
+ 667 4358
+ 4359 1782
* 834 123
+ 739 4361
* 834 17
+ 4362 4363
= 4364 1
* 739 17
+ 274 4366
+ 4367 1782
+ 667 3134
+ 4369 4363
= 4370 1
+ 2366 4366
+ 667 4363
+ 4373 3134
= 4374 1
+ 2613 4366
+ 1953 3134
= 4377 1
* 1 739
+ 2092 123
+ 4379 4380
* 834 131
+ 274 4382
= 1 4383
= 4383 1
+ 4379 2092
+ 123 4386
* 5 834
* 108 834
+ 4388 4389
+ 274 4390
= 4391 1
+ 123 2092
+ 4379 4393
+ 274 4389
+ 4388 4395
+ 4388 1
= 4396 4397
spec 2134 2092 2135
refl 4394
law 4400
subst 4398 4393 4380 4399 4401
+ 274 4397
+ 4388 2132
= 4403 4404
+ 667 8
+ 5 3306
= 4406 4407
all 4408
spec 34 123 978
spec 4409 4379 4410
spec 4405 2092 4411
subst 4392 4394 4381 4402 4412
= 4383 2132
= 4382 1
* 739 42
* 834 367
= 4417 1
+ 1784 4366
+ 1812 3134
= 4420 1
+ 4379 4366
+ 4388 3134
= 4423 4397
* 1 834
= 1814 4425
spec 63 739 978
spec 4426 17 4427
refl 4422
law 4429
subst 4424 4366 2092 4428 4430
+ 1 3134
= 4420 4432
spec 4426 1 4427
refl 4419
law 4435
subst 4433 1784 4379 4434 4436
subst 4421 4422 4386 4431 4437
* 834 8
+ 1812 1814
= 4439 4440
* 884 8
+ 1842 1844
= 4442 4443
all 4444
spec 71 739 978
spec 4445 1 4446
spec 4441 17 4447
subst 4418 4419 4386 4438 4448
= 4382 1814
= 109 1318
spec 15 17 978
spec 4451 1 4452
refl 4353
law 4454
subst 4450 25 42 4453 4455
subst 4415 4416 4386 4449 4456
refl 4354
law 4458
subst 4414 4353 4386 4457 4459
subst 4385 4387 4381 4413 4460
subst 4384 4354 4381 4461 4459
+ 4379 123
+ 4463 2092
+ 4388 274
+ 4465 4389
= 4466 1
+ 4465 1
= 4468 4404
* 17 884
+ 4470 5
+ 4471 1
+ 4470 8
= 4472 4473
all 4474
spec 23 4379 978
spec 4475 123 4476
spec 4469 2092 4477
subst 4467 4394 4381 4402 4478
+ 4463 4366
+ 4465 3134
= 4481 4468
refl 4480
law 4483
subst 4482 4366 2092 4428 4484
= 4377 4432
= 1953 1
+ 123 4379
spec 2134 4379 2135
= 1953 2132
refl 2613
law 4491
subst 4490 1784 4379 4434 4492
subst 4487 4488 4463 4489 4493
refl 4376
law 4495
subst 4486 2613 4463 4494 4496
subst 4378 4480 4464 4485 4497
subst 4378 4464 4381 4479 4498
subst 4378 4381 4354 4462 4499
= 4374 4432
refl 4372
law 4502
subst 4501 2366 2613 978 4503
subst 4375 4376 4354 4500 4504
* 5 739
+ 2092 274
+ 4506 4507
= 1 4374
+ 4506 274
+ 4510 2092
* 17 834
+ 4512 667
+ 4513 4389
= 4514 1
+ 274 2092
+ 4506 4516
+ 667 4389
+ 4512 4518
+ 4512 1
= 4519 4520
+ 1 667
= 3306 4522
spec 15 274 978
spec 4523 2092 4524
refl 4517
law 4526
subst 4521 4516 4507 4525 4527
+ 4513 1
+ 4512 3306
= 4529 4530
* 108 884
+ 4532 5
+ 4533 1
+ 4532 8
= 4534 4535
all 4536
spec 23 4506 978
spec 4537 274 4538
spec 4531 2092 4539
subst 4515 4517 4508 4528 4540
+ 4510 4366
+ 4513 3134
= 4543 4529
refl 4542
law 4545
subst 4544 4366 2092 4428 4546
= 4373 1
+ 274 4506
spec 4523 4506 4524
= 4373 3306
spec 4426 5 4427
refl 2366
law 4553
subst 4551 1782 4506 4552 4554
subst 4548 4549 4510 4550 4555
subst 4501 2366 4510 4556 4503
subst 4375 4542 4511 4547 4557
subst 4375 4511 4508 4541 4558
subst 4509 4372 4508 4559 4503
+ 4507 4506
+ 4389 667
+ 4562 4512
= 4563 1
+ 2092 4510
+ 4389 4520
+ 4389 1
+ 4512 4567
= 4566 4568
* 123 884
+ 4570 8
+ 4570 1
+ 5 4572
= 4571 4573
all 4574
spec 34 2092 978
spec 4575 4506 4576
spec 4569 274 4577
+ 2092 4549
+ 667 4512
+ 4389 4580
= 4581 4567
refl 4579
law 4583
subst 4582 4549 4510 4550 4584
+ 4562 1
+ 4389 3306
= 4586 4587
+ 4570 5
+ 4589 1
= 4590 4571
all 4591
spec 23 2092 978
spec 4592 274 4593
spec 4588 4506 4594
subst 4564 4579 4565 4585 4595
subst 4564 4565 4508 4578 4596
+ 4507 1782
+ 4562 4363
= 4599 4586
refl 4598
law 4601
subst 4600 1782 4506 4552 4602
+ 1 4363
= 4370 4604
= 4369 1
= 4369 3306
refl 4367
law 4608
subst 4607 4366 2092 4428 4609
subst 4606 4516 4507 4525 4610
refl 4368
law 4612
subst 4605 4367 4507 4611 4613
subst 4371 4598 4561 4603 4614
subst 4371 4561 4508 4597 4615
subst 4371 4508 4372 4560 4616
subst 4371 4372 4354 4505 4617
= 4364 4604
refl 4360
law 4620
subst 4619 4359 4367 978 4621
subst 4365 4368 4354 4618 4622
+ 2143 667
+ 4506 4624
= 1 4364
+ 4624 4506
* 123 834
+ 4628 739
+ 4629 4512
= 4630 1
+ 4506 667
+ 2143 4632
+ 4628 4520
+ 4628 1
+ 4512 4635
= 4634 4636
* 274 884
+ 4638 8
+ 4638 1
+ 5 4640
= 4639 4641
all 4642
spec 34 2143 978
spec 4643 4506 4644
spec 4637 667 4645
+ 667 4506
+ 2143 4647
+ 739 4512
+ 4628 4649
= 4650 4635
+ 739 1
+ 1 739
= 4652 4653
spec 15 667 978
spec 4654 4506 4655
refl 4648
law 4657
subst 4651 4647 4632 4656 4658
+ 4629 1
+ 4628 4652
= 4660 4661
+ 4638 5
+ 4663 1
= 4664 4639
all 4665
spec 23 2143 978
spec 4666 667 4667
spec 4662 4506 4668
subst 4631 4648 4633 4659 4669
subst 4631 4633 4625 4646 4670
+ 4624 1782
+ 4629 4363
= 4673 4660
refl 4672
law 4675
subst 4674 1782 4506 4552 4676
= 4362 1
+ 667 2143
spec 4654 2143 4655
= 4362 4652
spec 4426 108 4427
refl 4359
law 4683
subst 4681 4358 2143 4682 4684
subst 4678 4679 4624 4680 4685
subst 4619 4359 4624 4686 4621
subst 4365 4672 4627 4677 4687
subst 4365 4627 4625 4671 4688
subst 4626 4360 4625 4689 4621
+ 4506 2143
+ 667 4691
+ 4512 4628
+ 739 4693
= 4694 1
+ 4506 4679
+ 739 4628
+ 4512 4697
= 4698 4520
refl 4696
law 4700
subst 4699 4679 4624 4680 4701
+ 739 4520
+ 4512 4652
= 4703 4704
+ 834 8
+ 834 1
+ 5 4707
= 4706 4708
all 4709
spec 34 667 978
spec 4710 4506 4711
spec 4705 2143 4712
subst 4695 4696 4625 4702 4713
= 4345 4652
= 4344 1
* 739 367
* 834 273
= 4718 1
+ 1782 4358
+ 4363 4361
= 4721 1
+ 4506 4358
+ 4512 4361
= 4724 4520
refl 4723
law 4726
subst 4725 4358 2143 4682 4727
+ 1 4361
= 4721 4729
refl 4720
law 4731
subst 4730 1782 4506 4552 4732
subst 4722 4723 4691 4728 4733
* 834 25
+ 4363 1814
= 4735 4736
spec 4445 5 4446
spec 4737 108 4738
subst 4719 4720 4691 4734 4739
= 4344 1814
spec 2045 5 2046
refl 4351
law 4743
subst 4741 131 367 4742 4744
subst 4716 4717 4691 4740 4745
refl 4352
law 4747
subst 4715 4351 4691 4746 4748
subst 4357 4692 4625 4714 4749
subst 4357 4625 4360 4690 4750
subst 4357 4360 4354 4623 4751
mp 4355 4356 4752
intro 4753
mp 4349 4350 4754
intro 4755
mp 4343 978 4756
intro 4757
gen 4758
mp 4323 978 4759
intro 4760
dne 4761
mp 4334 978 4762
intro 4763
gen 4764
mp 4326 978 4765
intro 4766
dne 4767
mp 2620 978 4768
intro 4769
gen 4770
mp 291 978 4771
intro 4772
dne 4773
mp 2612 978 4774
intro 4775
gen 4776
mp 294 978 4777
intro 4778
dne 4779
intro 4780
intro 4781
gen 4782
gen 4783
gen 4784
gen 4785
mp 412 4320 4786
intro 4787
= 8 108
imp 4789 80
all 4790
imp 4791 80
imp 4792 539
imp 117 4793
spec 210 5 978
spec 4794 1 4795
+ 5 123
= 518 4797
imp 4798 80
all 4799
imp 4800 80
imp 4801 117
imp 406 4802
+ 5 274
= 165 4804
imp 4805 80
all 4806
imp 4807 80
imp 4808 104
imp 713 4809
all 4810
spec 375 17 978
spec 4811 5 4812
spec 4803 1 4813
mp 311 4814 978
= 109 367
imp 4816 80
all 4817
imp 4818 80
= 518 123
imp 4820 80
all 4821
imp 4822 80
imp 1286 1586
imp 4823 4824
spec 1665 17 1666
spec 4825 42 4826
mp 380 4827 978
spec 4817 1 978
mp 1618 4829 4453
intro 4830
mp 4819 4828 4831
mp 371 4815 4832
mp 104 4796 4833
= 7 277
imp 4835 80
all 4836
imp 4837 80
= 165 4797
imp 4839 80
all 4840
imp 4841 80
imp 4842 104
imp 399 4843
spec 4811 1 4812
spec 4844 5 4845
+ 17 275
+ 123 278
= 4847 4848
imp 4849 80
all 4850
imp 4851 80
imp 4852 80
all 4853
imp 4854 80
imp 406 4855
= 2390 2605
imp 4857 80
all 4858
imp 4859 80
imp 4860 80
all 4861
imp 4862 80
imp 713 4863
all 4864
spec 323 17 978
spec 4865 5 4866
spec 4856 1 4867
mp 311 4868 978
mp 320 4846 4869
= 109 277
imp 4871 80
all 4872
imp 4873 80
imp 1286 182
imp 3038 4875
+ 5 17
= 518 17
imp 4878 80
all 4879
imp 4880 80
imp 104 1586
imp 4881 4882
all 4883
spec 121 189 978
spec 4884 17 4885
spec 4876 4877 4886
mp 384 4887 978
= 18 4877
spec 4872 5 978
spec 4451 5 4452
mp 4889 4890 4891
intro 4892
mp 4874 4888 4893
mp 4838 4870 4894
mp 200 4834 4895
intro 4896
intro 4897
intro 4898
gen 4899
gen 4900
gen 4901
mp 390 4788 4902
intro 4903
= 165 17
imp 4905 80
all 4906
imp 4907 80
spec 177 5 978
+ 367 1
= 4910 17
imp 4911 80
all 4912
imp 4913 80
= 518 273
imp 4915 80
all 4916
imp 4917 80
+ 273 1
= 4919 5
imp 4920 80
all 4921
imp 4922 80
imp 4923 1586
imp 4918 4924
spec 1665 42 1666
spec 4925 5 4926
mp 371 4927 978
imp 182 4923
imp 399 4929
+ 1961 1
= 4931 5
imp 4932 80
all 4933
imp 4934 80
imp 182 4935
imp 713 4936
all 4937
spec 358 17 978
spec 4938 1 4939
spec 4930 5 4940
mp 320 4941 4869
imp 117 80
imp 4943 384
spec 365 5 978
spec 4944 1 4945
mp 196 4946 978
mp 363 4942 4947
mp 4914 4928 4948
mp 4908 4909 4949
intro 4950
dne 4951
intro 4952
intro 4953
gen 4954
gen 4955
gen 4956
mp 376 4904 4957
intro 4958
imp 2525 80
spec 206 1 978
spec 205 5 4961
imp 4943 4792
spec 202 5 978
spec 4963 1 4964
mp 196 4965 978
mp 200 4962 4966
imp 539 117
spec 106 5 978
spec 4968 1 4969
subst 2525 1 5 978 2534
mp 100 4970 4971
mp 104 978 4972
intro 4973
mp 4960 4967 4974
intro 4975
gen 4976
gen 4977
mp 366 4959 4978
intro 4979
= 25 164
imp 4981 80
all 4982
imp 4983 80
= 109 420
imp 4985 80
all 4986
imp 4987 80
imp 1586 117
imp 4988 4989
imp 104 1286
imp 1563 4991
all 4992
spec 121 5 978
spec 4993 6 4994
spec 4990 1 4995
spec 98 5 978
mp 4984 4996 4997
mp 182 4998 978
= 2051 17
imp 5000 80
all 5001
imp 5002 80
= 155 17
imp 5004 80
all 5005
imp 5006 80
= 2051 131
imp 5008 80
all 5009
imp 5010 80
+ 123 274
+ 5012 1
= 5013 129
imp 5014 80
all 5015
imp 5016 80
= 130 5
imp 5018 80
all 5019
imp 5020 80
= 5013 5
imp 5022 80
all 5023
imp 5024 80
imp 5021 5025
imp 5017 5026
+ 274 667
+ 5028 1
= 5029 17
imp 5030 80
all 5031
imp 5032 80
= 5029 5
imp 5034 80
all 5035
imp 5036 80
imp 104 5037
imp 5033 5038
all 5039
spec 121 277 978
spec 5040 25 5041
spec 5027 5 5042
= 109 108
imp 5044 80
all 5045
imp 5046 80
= 124 123
imp 5048 80
all 5049
imp 5050 80
= 2132 5
imp 5052 80
all 5053
imp 5054 80
= 5013 1554
imp 5056 80
all 5057
imp 5058 80
imp 5055 5059
imp 5051 5060
= 2132 274
imp 5062 80
all 5063
imp 5064 80
+ 1026 1
+ 274 5
= 5066 5067
imp 5068 80
all 5069
imp 5070 80
imp 104 5071
imp 5065 5072
all 5073
= 3306 108
imp 5075 80
all 5076
imp 5077 80
+ 1056 1
= 5079 131
imp 5080 80
all 5081
imp 5082 80
imp 104 5083
imp 5078 5084
all 5085
all 5086
spec 140 17 978
spec 5087 17 5088
spec 5074 108 5089
spec 5061 1 5090
spec 88 17 978
mp 5047 5091 5092
= 303 5
imp 5094 80
all 5095
imp 5096 80
= 278 5
imp 5098 80
all 5099
imp 5100 80
imp 188 5055
imp 5101 5102
spec 230 108 978
spec 5103 1 5104
+ 129 278
= 287 5106
imp 5107 80
all 5108
imp 5109 80
imp 5110 80
all 5111
imp 5112 80
imp 5113 5097
imp 5097 5113
imp 5115 80
imp 5114 5116
+ 1026 670
= 669 5118
imp 5119 80
all 5120
imp 5121 80
imp 5122 80
all 5123
imp 5124 80
imp 5125 5101
imp 5101 5125
imp 5127 80
imp 5126 5128
imp 5129 80
+ 333 1784
= 2398 5131
imp 5132 80
all 5133
imp 5134 80
imp 5135 80
all 5136
imp 5137 80
= 670 5
imp 5139 80
all 5140
imp 5141 80
imp 5138 5142
imp 5142 5138
imp 5144 80
imp 5143 5145
imp 5146 80
all 5147
spec 348 108 978
spec 5148 17 5149
spec 5130 1 5150
mp 5114 978 978
intro 5152
intro 5153
mp 5117 5151 5154
intro 5155
dne 5156
= 1 131
refl 25
law 5159
subst 5158 25 5 978 5160
subst 2266 5 25 5161 978
mp 5113 5157 5162
mp 5097 5105 5163
mp 188 5164 978
mp 1286 5093 5165
mp 5011 5043 5166
= 131 1
imp 5168 5021
spec 106 25 978
spec 5169 5 5170
mp 101 5171 978
mp 5007 5167 5172
intro 5173
imp 1662 3098
spec 185 17 978
spec 5175 5 5176
mp 4881 5177 978
= 2666 1
= 2666 109
refl 1624
law 5181
subst 5180 0 1 3953 5182
subst 5179 25 5 978 5183
= 1 2666
subst 5185 1624 17 2657 5182
subst 754 1624 5 5184 5186
mp 37 5178 5187
intro 5188
mp 188 5174 5189
mp 5003 978 5190
intro 5191
gen 5192
mp 103 4999 5193
intro 5194
dne 5195
intro 5196
intro 5197
gen 5198
gen 5199
gen 5200
mp 359 4980 5201
intro 5202
+ 0 303
= 312 5204
imp 5205 80
all 5206
imp 5207 80
imp 5208 80
all 5209
imp 5210 80
+ 0 278
= 4847 5212
imp 5213 80
all 5214
imp 5215 80
imp 5216 80
all 5217
imp 5218 80
imp 5219 5097
spec 271 17 978
spec 5220 1 5221
+ 333 301
+ 2666 303
= 5223 5224
imp 5225 80
all 5226
imp 5227 80
imp 5228 80
all 5229
imp 5230 80
+ 277 275
+ 1624 278
= 5232 5233
imp 5234 80
all 5235
imp 5236 80
imp 5237 80
all 5238
imp 5239 80
= 391 5212
imp 5241 80
all 5242
imp 5243 80
imp 5244 80
all 5245
imp 5246 80
imp 5240 5247
+ 273 668
+ 277 670
= 5249 5250
imp 5251 80
all 5252
imp 5253 80
imp 5254 80
all 5255
imp 5256 80
= 2014 2605
imp 5258 80
all 5259
imp 5260 80
imp 5261 80
all 5262
imp 5263 80
imp 5257 5264
all 5265
imp 1951 1942
all 5267
all 5268
spec 299 17 978
spec 5269 1 5270
spec 5266 0 5271
spec 5248 5 5272
+ 744 275
= 5274 392
imp 5275 80
all 5276
imp 5277 80
imp 5278 80
all 5279
imp 5280 80
= 1 1624
refl 1622
law 5283
subst 5282 1622 5 1628 5284
refl 8
law 5286
spec 4856 8 4867
mp 341 5288 978
subst 4855 8 8 5287 5289
subst 5281 5 1622 5285 5290
mp 5231 5273 5291
mp 5211 5222 5292
intro 5293
mp 342 978 5294
= 5223 313
imp 5296 80
all 5297
imp 5298 80
imp 5299 80
all 5300
imp 5301 80
+ 744 278
= 4847 5303
imp 5304 80
all 5305
imp 5306 80
imp 5307 80
all 5308
imp 5309 80
imp 5281 5310
spec 4865 8 4866
spec 5311 5 5312
+ 123 0
+ 5314 278
= 4847 5315
imp 5316 80
all 5317
imp 5318 80
imp 5319 80
all 5320
imp 5321 80
imp 5247 5240
imp 5264 5257
all 5324
all 1952
all 5326
spec 328 17 978
spec 5327 1 5328
spec 5325 0 5329
spec 5323 5 5330
imp 5097 5219
spec 331 17 978
spec 5332 1 5333
mp 250 5334 978
mp 5211 5331 5335
subst 5322 8 8 5287 5336
subst 5281 1622 5 1628 5337
mp 5302 5313 5338
intro 5339
mp 343 5295 5340
intro 5341
gen 5342
gen 5343
gen 5344
mp 349 5203 5345
intro 5346
= 302 5204
imp 5348 80
all 5349
imp 5350 80
imp 5351 80
all 5352
imp 5353 80
+ 17 2781
= 5355 262
imp 5356 80
all 5357
imp 5358 80
spec 5352 0 978
+ 0 67
= 2718 5361
spec 5357 1 978
= 5355 1
= 144 1
+ 0 144
= 1 5366
= 5366 1
+ 0 2903
spec 3 2903 978
= 5366 2
refl 5361
law 5372
subst 5371 67 2903 2910 5373
subst 5368 5369 2903 5370 5374
subst 5367 5361 2903 5375 5373
subst 5365 2903 5361 5376 2910
= 1 144
refl 67
law 5379
subst 5378 67 5 978 5380
subst 539 67 5361 5377 5381
= 5355 25
refl 2718
law 5384
subst 5383 2717 0 2787 5385
subst 5364 1622 5 1628 5386
subst 5364 5 5361 5382 5387
mp 5362 5363 5388
intro 5389
mp 5359 5360 5390
intro 5391
mp 5354 978 5392
intro 5393
gen 5394
mp 226 978 5395
intro 5396
dne 5397
intro 5398
gen 5399
gen 5400
mp 332 5347 5401
intro 5402
+ 2166 668
+ 2022 670
= 5404 5405
imp 5406 80
all 5407
imp 5408 80
imp 5409 80
all 5410
imp 5411 80
+ 123 667
+ 5413 1782
+ 5012 1784
= 5414 5415
imp 5416 80
all 5417
imp 5418 80
imp 5419 80
all 5420
imp 5421 80
= 2189 5405
imp 5423 80
all 5424
imp 5425 80
spec 5420 5 978
spec 5424 1 978
= 2189 1
+ 17 287
+ 108 2010
= 5431 1
+ 17 288
+ 108 2014
= 5434 1
= 1 2061
= 2061 1
subst 5437 2021 2018 2060 2069
subst 5436 279 2018 5438 2068
= 5434 109
refl 5433
law 5441
subst 5440 288 2026 2108 5442
subst 5435 2027 2018 2038 5443
subst 5435 2018 279 5439 5444
= 5431 109
refl 5430
law 5447
subst 5446 287 288 978 5448
subst 5432 5433 279 5445 5449
= 1 5431
subst 5446 287 2122 2161 5448
subst 5432 2169 2120 2174 5452
subst 5451 5430 2120 5453 5448
subst 5429 2165 2120 2188 2193
subst 5429 2120 5430 5454 5455
subst 5429 5430 279 5450 5456
mp 280 5428 5457
intro 5458
mp 5426 5427 5459
intro 5460
mp 5422 978 5461
intro 5462
gen 5463
mp 291 978 5464
intro 5465
dne 5466
mp 5412 978 5467
intro 5468
gen 5469
mp 294 978 5470
intro 5471
dne 5472
intro 5473
gen 5474
gen 5475
gen 5476
gen 5477
mp 329 5403 5478
intro 5479
= 391 4848
imp 5481 80
all 5482
imp 5483 80
imp 5484 80
all 5485
imp 5486 80
= 2014 2267
imp 5488 80
all 5489
imp 5490 80
imp 5491 80
all 5492
imp 5493 80
spec 5492 1 978
= 304 302
spec 5482 5 978
+ 123 2839
= 1 5498
refl 302
law 5500
subst 5499 302 304 978 5501
mp 5496 5497 5502
intro 5503
mp 5484 5495 5504
intro 5505
mp 5494 978 5506
intro 5507
gen 5508
mp 307 978 5509
intro 5510
dne 5511
mp 5487 978 5512
intro 5513
gen 5514
mp 310 978 5515
intro 5516
dne 5517
intro 5518
gen 5519
gen 5520
gen 5521
mp 324 5480 5522
intro 5523
= 2010 671
imp 5525 80
all 5526
imp 5527 80
spec 1883 5 978
spec 5526 1 978
= 5430 5433
+ 1 2010
+ 1 2014
= 5532 5533
= 2010 2014
imp 5534 5535
+ 1 4359
= 5537 13
= 4359 5
imp 5538 5539
all 5540
spec 46 287 978
spec 5541 288 5542
spec 5536 17 5543
= 1 5434
subst 5545 5433 2018 5444 5442
subst 5437 2018 5433 5546 5438
subst 5429 279 5433 5547 978
= 1 2189
subst 5549 276 2120 5455 2192
subst 5432 2120 276 5550 5453
subst 5432 276 5433 5548 5551
mp 5531 5544 5552
mp 289 5530 5553
intro 5554
mp 5528 5529 5555
intro 5556
mp 1885 978 5557
intro 5558
gen 5559
mp 282 978 5560
intro 5561
dne 5562
mp 678 978 5563
intro 5564
gen 5565
mp 285 978 5566
intro 5567
dne 5568
intro 5569
gen 5570
gen 5571
gen 5572
gen 5573
mp 300 5524 5574
intro 5575
= 303 108
imp 5577 80
all 5578
imp 5579 80
+ 108 142
= 303 5581
imp 5582 80
all 5583
imp 5584 80
= 303 142
imp 5586 80
all 5587
imp 5588 80
= 278 1554
imp 5590 80
all 5591
imp 5592 80
= 278 123
imp 5594 80
all 5595
imp 5596 80
imp 5593 5597
imp 5101 5598
= 670 18
imp 5600 80
all 5601
imp 5602 80
= 670 17
imp 5604 80
all 5605
imp 5606 80
imp 5603 5607
imp 5142 5608
all 5609
spec 259 108 978
spec 5610 17 5611
spec 5599 144 5612
= 144 144
spec 5587 5 978
refl 144
law 5616
mp 5614 5615 5617
intro 5618
mp 5589 5613 5619
= 238 261
spec 5583 1 978
= 301 1
= 1 5581
refl 261
law 5625
subst 5624 261 262 978 5626
+ 0 301
= 1 5628
= 5628 1
+ 0 2907
spec 3 2907 978
= 5628 2
* 1 123
= 303 5634
spec 63 108 978
spec 5635 1 5636
refl 262
law 5638
subst 5633 238 2907 5637 5639
subst 5630 5631 2907 5632 5640
subst 5629 262 2907 5641 5639
subst 5623 2907 262 5642 5637
subst 5623 262 261 5627 5643
mp 5621 5622 5644
intro 5645
mp 5585 5620 5646
mp 5580 978 5647
intro 5648
gen 5649
mp 265 978 5650
intro 5651
dne 5652
mp 242 978 5653
intro 5654
gen 5655
mp 268 978 5656
intro 5657
dne 5658
intro 5659
gen 5660
gen 5661
mp 272 5576 5662
intro 5663
= 238 4877
imp 5665 80
all 5666
imp 5667 80
= 303 17
imp 5669 80
all 5670
imp 5671 80
= 303 18
imp 5673 80
all 5674
imp 5675 80
imp 5676 5097
imp 5672 5677
= 278 17
imp 5679 80
all 5680
imp 5681 80
= 278 18
imp 5683 80
all 5684
imp 5685 80
imp 5686 5101
imp 5682 5687
all 5688
spec 254 17 978
spec 5689 1 5690
spec 5678 5 5691
mp 250 5692 978
spec 1618 1 1619
subst 5097 8 13 5694 978
mp 5668 5693 5695
intro 5696
intro 5697
gen 5698
gen 5699
gen 5700
mp 260 5664 5701
intro 5702
= 303 333
imp 5704 80
all 5705
= 278 108
imp 5707 80
all 5708
imp 5709 80
+ 744 1
= 5711 123
imp 5712 80
all 5713
imp 5714 80
spec 83 123 978
subst 5142 0 17 1737 5716
intro 5717
= 109 0
imp 5719 80
all 5720
imp 5721 80
spec 236 17 978
+ 0 123
= 2051 5724
imp 5725 80
all 5726
imp 5727 80
= 1555 1514
imp 5729 80
all 5730
imp 5731 80
= 124 0
imp 5733 80
all 5734
imp 5735 80
imp 5732 5736
+ 5067 1
= 5738 18
imp 5739 80
all 5740
imp 5741 80
= 2132 17
imp 5743 80
all 5744
imp 5745 80
imp 5742 5746
all 5747
spec 162 17 978
spec 5748 0 5749
spec 5737 108 5750
= 5711 5724
imp 5752 80
all 5753
imp 5754 80
= 2051 744
imp 5756 80
all 5757
imp 5758 80
= 5013 782
imp 5760 80
all 5761
imp 5762 80
+ 782 1
= 5764 5
imp 5765 80
all 5766
imp 5767 80
imp 5768 5025
imp 5763 5769
+ 0 108
spec 5040 333 5041
spec 5770 5771 5772
= 277 333
= 2022 1
imp 5775 5025
spec 106 277 978
spec 5776 333 5777
refl 333
law 5779
subst 871 333 277 2072 5780
mp 5774 5778 5781
mp 5759 5773 5782
= 124 5724
imp 5784 80
all 5785
imp 5786 80
= 5764 274
imp 5788 80
all 5789
imp 5790 80
imp 5055 5768
imp 5791 5792
+ 790 1
= 5794 17
imp 5795 80
all 5796
imp 5797 80
= 5794 5
imp 5799 80
all 5800
imp 5801 80
imp 104 5802
imp 5798 5803
all 5804
spec 121 333 978
spec 5805 108 5806
spec 5793 5771 5807
mp 5715 5808 978
= 108 5771
imp 845 5055
spec 106 108 978
spec 5811 5771 5812
= 1 5724
spec 3 108 978
refl 5771
law 5816
subst 5814 5771 108 5815 5817
mp 5810 5813 5818
mp 5787 5809 5819
mp 5755 5783 5820
mp 5728 5751 5821
mp 5722 5723 5822
mp 453 5718 5823
intro 5824
= 3072 123
imp 5826 80
all 5827
imp 5828 80
= 5711 275
imp 5830 80
all 5831
imp 5832 80
= 5764 2000
imp 5834 80
all 5835
imp 5836 80
+ 2000 1
= 5838 5
imp 5839 80
all 5840
imp 5841 80
imp 5842 5768
imp 5837 5843
spec 5805 303 5806
spec 5844 108 5845
= 333 303
= 744 1
imp 5848 5768
spec 106 333 978
spec 5849 303 5850
= 1 275
refl 303
law 5853
subst 5852 303 333 978 5854
mp 5847 5851 5855
mp 5833 5846 5856
= 2840 123
imp 5858 80
all 5859
imp 5860 80
= 3072 2839
imp 5862 80
all 5863
imp 5864 80
* 667 108
= 5838 5866
imp 5867 80
all 5868
imp 5869 80
+ 5866 1
= 5871 5
imp 5872 80
all 5873
imp 5874 80
imp 5875 5842
imp 5870 5876
+ 4358 1
= 5878 17
imp 5879 80
all 5880
imp 5881 80
= 5878 5
imp 5883 80
all 5884
imp 5885 80
imp 104 5886
imp 5882 5887
all 5888
spec 121 303 978
spec 5889 301 5890
spec 5877 108 5891
= 3306 667
imp 5893 80
all 5894
imp 5895 80
= 5838 668
imp 5897 80
all 5898
imp 5899 80
imp 104 5900
imp 5896 5901
= 4652 739
imp 5903 80
all 5904
imp 5905 80
+ 4366 1
= 5907 1782
imp 5908 80
all 5909
imp 5910 80
imp 104 5911
imp 5906 5912
all 5913
= 4707 108
imp 5915 80
all 5916
imp 5917 80
+ 4363 1
= 5919 144
imp 5920 80
all 5921
imp 5922 80
imp 104 5923
imp 5918 5924
all 5925
all 5926
spec 153 123 978
spec 5927 123 5928
spec 5914 1 5929
spec 5902 5 5930
spec 88 123 978
mp 5065 5931 5932
mp 200 5933 4966
mp 5865 5892 5934
= 301 108
= 2839 1
imp 5937 5875
spec 106 301 978
spec 5938 108 5939
mp 5936 5940 978
mp 5861 5935 5941
mp 5829 5857 5942
mp 5715 5825 5943
mp 5710 978 5944
intro 5945
= 670 123
imp 5947 80
all 5948
imp 5949 80
spec 5948 1 978
= 4848 744
= 2070 2044
= 668 123
imp 5953 5954
+ 1 4366
= 5956 13
= 4366 5
imp 5957 5958
all 5959
spec 46 278 978
spec 5960 108 5961
spec 5955 123 5962
= 669 1
+ 2839 278
+ 5866 668
= 5966 1
* 274 25
* 667 131
= 5969 1
= 5969 670
refl 5968
law 5972
subst 5971 25 5 978 5973
subst 5970 275 744 978 5974
= 1 5969
* 667 109
+ 5866 670
= 5977 5978
* 739 8
+ 1782 1784
= 5980 5981
all 5982
spec 71 274 978
spec 5983 17 5984
spec 5979 1 5985
subst 5976 5968 5965 5986 5973
subst 5967 5968 744 5975 5987
= 669 2070
= 1 5866
refl 2839
law 5991
subst 5990 2839 123 978 5992
refl 4848
law 5994
subst 5989 123 2839 5993 5995
subst 5964 5965 744 5988 5996
mp 5952 5963 5997
mp 5707 5951 5998
intro 5999
mp 5950 978 6000
intro 6001
gen 6002
mp 103 978 6003
intro 6004
dne 6005
mp 5710 978 6006
intro 6007
mp 196 5946 6008
intro 6009
dne 6010
mp 5710 978 6011
intro 6012
gen 6013
mp 5706 978 6014
intro 6015
dne 6016
mp 5672 978 6017
intro 6018
gen 6019
mp 241 978 6020
intro 6021
dne 6022
intro 6023
intro 6024
gen 6025
gen 6026
gen 6027
mp 255 5703 6028
intro 6029
spec 210 1 978
spec 209 0 6031
mp 235 6032 978
mp 93 6033 1726
intro 6034
gen 6035
mp 237 6030 6036
intro 6037
= 2740 17
imp 6039 80
all 6040
imp 6041 80
= 109 144
imp 6043 80
all 6044
imp 6045 80
= 124 142
imp 6047 80
all 6048
imp 6049 80
= 143 5
imp 6051 80
all 6052
imp 6053 80
imp 6054 1286
imp 6050 6055
imp 104 5055
imp 5746 6057
all 6058
spec 121 17 978
spec 6059 67 6060
spec 6056 5 6061
= 124 301
imp 6063 80
all 6064
imp 6065 80
imp 216 6066
spec 222 17 978
spec 6067 1 6068
mp 216 6069 3892
mp 6046 6062 6070
imp 5365 6054
spec 106 67 978
spec 6072 5 6073
mp 224 6074 978
mp 6042 6071 6075
intro 6076
= 144 238
subst 6078 1 0 978 5380
subst 5365 2717 0 2787 6079
subst 539 67 0 6080 5381
mp 454 978 6081
intro 6082
mp 188 6077 6083
mp 113 978 6084
intro 6085
gen 6086
mp 226 978 6087
intro 6088
dne 6089
intro 6090
intro 6091
gen 6092
gen 6093
mp 231 6038 6094
intro 6095
* 17 51
+ 6097 1
= 6098 66
imp 6099 80
all 6100
imp 6101 80
= 25 6097
imp 6103 80
all 6104
imp 6105 80
* 108 51
= 109 6107
imp 6108 80
all 6109
imp 6110 80
+ 6107 1
= 6112 5
imp 6113 80
all 6114
imp 6115 80
imp 6116 117
imp 6111 6117
* 5 51
spec 4993 6119 4994
spec 6118 56 6120
= 5 6119
spec 4968 6119 4969
= 1 6097
spec 53 5 978
refl 6119
law 6126
subst 6124 6119 5 6125 6127
mp 6122 6123 6128
mp 6106 6121 6129
= 25 17
imp 6131 80
all 6132
imp 6133 80
= 6112 144
imp 6135 80
all 6136
imp 6137 80
imp 216 6138
imp 5047 6139
= 143 301
imp 6141 80
all 6142
imp 6143 80
imp 104 6144
imp 5051 6145
all 6146
= 2840 144
imp 6148 80
all 6149
imp 6150 80
imp 104 6151
imp 3305 6152
all 6153
all 6154
spec 153 5 978
spec 6155 5 6156
spec 6147 51 6157
spec 6140 1 6158
spec 88 5 978
mp 6134 6159 6160
mp 216 6161 978
mp 6102 6130 6162
intro 6163
gen 6164
gen 6165
mp 223 6096 6166
intro 6167
spec 1665 1 1666
spec 4883 5 6169
imp 540 1586
imp 117 6171
spec 206 5 978
spec 6172 1 6173
mp 104 6174 978
mp 183 6175 978
mp 182 6170 6176
mp 200 6177 978
mp 4908 4909 6178
intro 6179
dne 6180
intro 6181
intro 6182
gen 6183
gen 6184
mp 211 6168 6185
intro 6186
mp 188 4315 978
= 497 108
imp 6189 80
all 6190
imp 6191 80
spec 6190 1 978
+ 496 5
= 6194 1
= 1 129
refl 131
law 6197
subst 6196 131 17 978 6198
subst 551 17 131 6199 1362
= 6194 124
+ 51 1318
+ 108 189
+ 123 6
= 1 6204
= 6204 1
+ 108 212
+ 123 1615
= 6208 1
+ 51 109
+ 51 1554
= 6211 212
spec 2045 1 2046
refl 6210
law 6214
subst 6212 109 1318 6213 6215
+ 123 212
+ 51 124
= 6217 6218
+ 274 8
+ 5 2132
= 6220 6221
all 6222
spec 34 108 978
spec 6223 51 6224
spec 6219 1 6225
subst 6209 6210 6202 6216 6226
= 6204 124
refl 6203
law 6229
subst 6228 189 212 1694 6230
subst 6206 6207 6202 6227 6231
subst 6205 6203 6202 6232 6230
+ 51 108
+ 6234 1
+ 51 123
+ 6236 5
= 6237 1
+ 6236 1
= 6239 6218
+ 1615 1
+ 51 8
= 6241 6242
all 6243
spec 23 51 978
spec 6244 108 6245
spec 6240 1 6246
subst 6238 6210 6202 6216 6247
= 6194 13
= 496 1
spec 2045 51 2046
= 1 1594
= 1594 1
s 2666
s 5314
= 6255 189
refl 6254
law 6257
subst 6256 2666 108 2668 6258
addS 108 0
law 6260
subst 6253 6254 420 6259 6261
refl 1577
law 6263
subst 6252 1577 420 6262 6264
subst 6250 1577 6234 6251 6265
refl 518
law 6267
subst 6249 420 6234 6266 6268
subst 6195 6235 6202 6248 6269
subst 6195 6202 6203 6233 6270
subst 6201 189 5 3993 6271
subst 6195 131 17 6200 6272
mp 4878 6193 6273
intro 6274
mp 6192 978 6275
intro 6276
gen 6277
mp 192 6188 6278
intro 6279
dne 6280
mp 4881 978 6281
intro 6282
= 108 109
subst 6284 0 1 3953 5186
subst 754 25 5 978 6285
mp 37 978 6286
intro 6287
dne 6288
mp 4881 978 6289
intro 6290
mp 188 6283 6291
intro 6292
dne 6293
mp 4881 978 6294
intro 6295
gen 6296
mp 103 978 6297
intro 6298
dne 6299
intro 6300
intro 6301
gen 6302
gen 6303
mp 207 6187 6304
intro 6305
imp 182 80
= 8 164
imp 6308 80
all 6309
imp 6310 80
imp 6307 6311
all 6312
imp 202 6313
all 6314
imp 93 80
imp 6316 235
all 6317
ind 202
mp 93 978 1726
intro 6320
dne 6321
intro 6322
gen 6323
mp 6318 6319 6324
= 25 420
imp 6326 80
all 6327
imp 6328 80
= 8 496
imp 6330 80
all 6331
imp 6332 80
spec 171 1 978
spec 170 17 6334
imp 1286 80
imp 6336 3328
spec 6337 1 978
spec 1291 1 1292
mp 117 6339 978
subst 1662 189 5 3993 6340
mp 4881 978 6341
intro 6342
mp 4943 6338 6343
mp 4792 6335 6344
subst 6333 189 5 3993 6345
mp 6329 978 6346
intro 6347
gen 6348
mp 192 6188 6349
intro 6350
dne 6351
mp 6311 978 6352
intro 6353
= 8 420
imp 6355 80
all 6356
imp 6357 80
spec 93 6 978
subst 6358 0 1 3953 6359
mp 6311 978 6360
intro 6361
mp 188 6354 6362
intro 6363
dne 6364
intro 6365
gen 6366
intro 6367
gen 6368
mp 6315 6325 6369
mp 203 6306 6370
intro 6371
= 189 0
imp 6373 80
= 6 189
imp 6375 80
all 6376
imp 6377 80
imp 6374 6378
imp 194 6379
all 6380
imp 3934 80
= 0 189
imp 6383 80
all 6384
imp 6385 80
imp 6382 6386
ind 194
mp 3934 978 2496
intro 6389
dne 6390
intro 6391
mp 6387 6388 6392
= 189 189
spec 6376 1 978
refl 189
law 6396
mp 6394 6395 6397
intro 6398
intro 6399
intro 6400
gen 6401
mp 6381 6393 6402
mp 195 6372 6403
intro 6404
mp 182 6170 978
spec 106 1 978
spec 105 5 6407
mp 2525 6408 2637
mp 200 6406 6409
mp 4908 4909 6410
intro 6411
intro 6412
gen 6413
gen 6414
mp 186 6405 6415
intro 6416
nz 1
law 6418
+ 5 189
= 6420 1622
+ 1 6
= 6422 1682
= 6 0
imp 6423 6424
+ 1 164
= 6426 13
= 164 5
imp 6427 6428
all 6429
spec 46 189 978
spec 6430 0 6431
spec 6425 5 6432
+ 17 6
= 6434 1
+ 164 5
= 6436 1
subst 6437 5 1622 5285 978
+ 51 13
= 1 6436
+ 51 17
+ 6441 5
= 6442 1
+ 51 18
= 6444 212
refl 6242
law 6446
subst 6445 8 13 5694 6447
+ 6441 1
+ 51 25
= 6449 6450
spec 6244 5 6245
spec 6451 1 6452
subst 6443 6242 6439 6448 6453
= 6436 13
refl 7
law 6456
subst 6455 6 1615 1638 6457
subst 6437 6241 6439 6454 6458
subst 6440 7 6439 6459 6457
+ 5 212
+ 17 1615
= 6462 1
+ 17 212
= 6464 6450
+ 108 8
+ 5 109
= 6466 6467
all 6468
spec 34 5 978
spec 6469 51 6470
spec 6465 1 6471
subst 6463 6242 6439 6448 6472
= 6434 25
refl 6420
law 6475
subst 6474 189 212 1694 6476
subst 6435 6461 6439 6473 6477
subst 6435 6439 7 6460 6478
subst 6435 7 1622 6438 6479
mp 6421 6433 6480
mp 6373 6419 6481
mp 80 978 6482
intro 6483
gen 6484
mp 175 978 6485
intro 6486
dne 6487
intro 6488
gen 6489
mp 178 6417 6490
intro 6491
spec 1650 1 978
+ 420 5
= 6494 189
subst 578 5 25 5161 1532
= 6494 1
+ 51 42
s 25
s 131
= 1 6500
= 6500 1
+ 42 51
+ 367 51
= 6504 1
+ 1 6441
= 6461 6242
spec 34 1 978
spec 33 51 6508
spec 6507 17 6509
+ 1 1547
+ 5 1577
= 6512 8
spec 4451 51 4452
refl 6511
law 6515
subst 6513 1547 6441 6514 6516
= 4910 6467
spec 23 1 978
spec 22 17 6519
spec 6518 51 6520
subst 6505 6511 6506 6517 6521
subst 6505 6506 6498 6510 6522
s 42
= 1 6504
+ 42 0
s 6526
+ 367 0
s 6528
= 6529 189
add0 42
law 6531
refl 6527
law 6533
subst 6530 6526 42 6532 6534
addS 42 0
law 6536
subst 6505 6527 6524 6535 6537
refl 6503
law 6539
subst 6525 6503 6524 6538 6540
= 6500 189
refl 6499
law 6543
subst 6542 25 42 4453 6544
subst 6502 6524 6503 6541 6545
subst 6502 6503 6498 6523 6546
subst 6501 6499 6498 6547 6544
+ 6234 5
= 6549 1
+ 51 131
= 6551 212
refl 6450
law 6553
subst 6552 25 42 4453 6554
= 6235 6210
spec 6244 17 6245
spec 6556 1 6557
subst 6550 6450 6498 6555 6558
= 6494 13
= 420 1
= 1 1577
= 1577 1
= 6254 189
refl 1625
law 6565
subst 6564 1624 17 2657 6566
addS 17 0
law 6568
subst 6563 1625 164 6567 6569
refl 1547
law 6571
subst 6562 1547 164 6570 6572
subst 6561 1547 6441 6514 6573
refl 165
law 6575
subst 6560 164 6441 6574 6576
subst 6497 6449 6498 6559 6577
subst 6497 6498 6499 6548 6578
subst 6495 25 5 6496 6579
mp 166 6493 6580
intro 6581
mp 1652 978 6582
intro 6583
gen 6584
mp 103 978 6585
intro 6586
dne 6587
intro 6588
gen 6589
gen 6590
mp 172 6492 6591
intro 6592
spec 126 1 978
+ 109 5
= 6595 18
= 1555 109
= 1554 108
imp 6597 6598
= 5066 8
= 1026 5
imp 6600 6601
all 6602
spec 40 109 978
spec 6603 17 6604
spec 6599 5 6605
+ 1554 17
= 6607 1
+ 1 367
+ 129 5
= 1 6610
= 6610 1
+ 273 5
= 6613 1
+ 5 1318
spec 6469 1 6470
spec 32 108 6616
+ 17 1554
= 6618 25
refl 6467
law 6620
subst 6619 109 1318 6213 6621
+ 17 124
= 4919 6623
= 155 6466
all 6625
spec 23 5 978
spec 6626 108 6627
spec 6624 1 6628
subst 6614 6467 6615 6622 6629
subst 6614 6615 6609 6617 6630
= 6610 13
refl 155
law 6633
subst 6632 131 367 4742 6634
subst 6612 4910 6609 6631 6635
subst 6611 155 6609 6636 6634
+ 1318 5
+ 4797 17
= 6639 1
+ 1 131
+ 5 129
= 6642 8
refl 6641
law 6644
subst 6643 131 367 4742 6645
+ 4797 1
= 6647 2033
spec 22 108 6519
spec 6648 5 6649
subst 6640 6641 6609 6646 6650
= 6607 42
refl 6595
law 6653
subst 6652 109 1318 6213 6654
subst 6608 6638 6609 6651 6655
subst 6608 6609 155 6637 6656
subst 6608 155 18 978 6657
mp 6596 6606 6658
mp 110 6594 6659
intro 6660
mp 128 978 6661
intro 6662
gen 6663
mp 158 978 6664
intro 6665
dne 6666
intro 6667
gen 6668
gen 6669
gen 6670
mp 163 6593 6671
intro 6672
* 274 108
+ 6674 1
= 6675 142
imp 6676 80
all 6677
imp 6678 80
* 667 123
+ 6680 1
= 6681 6674
imp 6682 80
all 6683
imp 6684 80
* 5 108
+ 6686 303
+ 6674 6687
= 6688 142
spec 6683 6687 978
* 17 123
+ 6691 61
+ 6680 6692
= 6693 2907
= 1 1056
refl 5067
law 6696
subst 6695 5067 123 978 6697
subst 1259 123 5067 6698 3449
* 1056 5
+ 6691 6700
+ 6680 6701
* 1056 1
= 6702 6703
= 1 1554
refl 109
law 6706
subst 6705 109 17 978 6707
subst 551 17 109 6708 1362
= 6702 1
* 108 274
+ 6686 6711
+ 2017 6712
+ 61 6713
* 5067 109
* 1056 1554
= 1 6716
= 6716 1
* 4804 1318
+ 17 667
* 6720 4797
= 6721 1
+ 61 6686
+ 2017 6711
+ 6723 6724
* 5 17
+ 6726 6691
* 123 667
+ 2023 6728
+ 6727 6729
= 6730 1
+ 6686 6724
+ 61 6732
+ 6691 6729
+ 6726 6734
+ 6726 1
= 6735 6736
+ 6691 2028
+ 6691 1
+ 2023 6739
= 6738 6740
+ 6711 8
+ 6711 1
+ 5 6743
= 6742 6744
all 6745
spec 34 6686 978
spec 6746 2017 6747
spec 6741 6711 6748
refl 6733
law 6750
subst 6737 6732 6713 6749 6751
+ 6727 1
+ 6726 6739
= 6753 6754
* 17 108
+ 6756 5
+ 6757 1
+ 6756 8
= 6758 6759
all 6760
spec 23 61 978
spec 6761 6686 6762
spec 6755 6724 6763
subst 6731 6733 6714 6752 6764
* 5 1318
* 274 1318
+ 6766 6767
* 17 4797
* 667 4797
+ 6769 6770
= 6771 1
+ 6723 6767
+ 6727 6770
= 6774 6753
= 6770 1
+ 278 6674
+ 668 6680
= 6778 1
+ 2017 6674
+ 2023 6680
= 6781 2028
spec 2064 108 2065
refl 6780
law 6784
subst 6782 6674 6711 6783 6785
+ 1 6680
= 6778 6787
refl 6777
law 6789
subst 6788 278 2017 2066 6790
subst 6779 6780 6724 6786 6791
* 667 8
+ 668 670
= 6793 6794
spec 5983 1 5984
spec 6795 108 6796
subst 6776 6777 6724 6792 6797
refl 6773
law 6799
subst 6775 6767 6724 6798 6800
+ 1 6770
= 6771 6802
= 6769 1
+ 56 6686
+ 66 6691
+ 1 6691
= 6806 6807
= 67 2903
spec 63 5 978
spec 6809 1 6810
refl 6805
law 6812
subst 6808 56 61 6811 6813
* 108 8
+ 144 238
= 6815 6816
all 6817
spec 71 5 978
spec 6818 1 6819
spec 69 108 6820
subst 6804 6805 6723 6814 6821
refl 6768
law 6823
subst 6803 6766 6723 6822 6824
subst 6772 6773 6725 6801 6825
* 6720 1
+ 67 670
= 6827 6828
* 131 1
+ 238 56
= 6830 6831
all 6832
spec 77 5 978
spec 6833 274 6834
spec 6829 1318 6835
subst 6722 6768 6725 6826 6836
subst 6722 6725 6714 6765 6837
* 4804 109
* 6720 1554
= 6840 6827
refl 6839
law 6842
subst 6841 109 1318 6213 6843
* 1 1554
= 6716 6845
spec 4523 5 4524
refl 6715
law 6848
subst 6846 5067 4804 6847 6849
subst 6718 6839 6719 6844 6850
subst 6718 6719 6714 6838 6851
subst 6717 6715 6714 6852 6849
+ 2017 6686
+ 61 6854
+ 6711 6855
+ 2023 6691
+ 6726 6857
+ 6728 6858
= 6859 1
+ 6711 6854
+ 61 6861
+ 6728 6857
+ 6726 6863
= 6864 6736
= 6863 1
+ 6711 6686
+ 2017 6867
+ 6728 6691
+ 2023 6869
= 6870 2028
+ 6728 1
+ 1 6728
= 6872 6873
spec 15 6711 978
spec 6874 6686 6875
refl 6868
law 6877
subst 6871 6867 6712 6876 6878
+ 6728 2028
+ 2023 6872
= 6880 6881
* 274 739
+ 6883 8
+ 6883 1
+ 5 6885
= 6884 6886
all 6887
spec 34 6711 978
spec 6888 2017 6889
spec 6882 6686 6890
subst 6866 6868 6713 6879 6891
refl 6862
law 6893
subst 6865 6861 6713 6892 6894
+ 6728 6736
+ 6726 6872
= 6896 6897
spec 6888 61 6889
spec 6898 6854 6899
subst 6860 6862 6714 6895 6900
* 5067 1
+ 6686 6902
+ 6711 6903
+ 6728 6701
= 6905 6872
= 6701 1
+ 61 2017
+ 6686 6908
+ 6726 2023
+ 6691 6910
= 6911 1
+ 6686 2017
+ 61 6913
+ 6691 2023
+ 6726 6915
= 6916 6736
= 6739 6807
spec 15 6686 978
spec 6918 2017 6919
refl 6914
law 6921
subst 6917 6913 6854 6920 6922
+ 6691 6736
= 6924 6754
spec 6746 61 6747
spec 6925 2017 6926
subst 6912 6914 6855 6923 6927
= 6701 6739
= 6700 1
* 4804 1
* 6720 5
= 6932 1
+ 56 278
+ 66 668
= 6935 1
+ 61 278
+ 6726 668
= 6938 6736
refl 6937
law 6940
subst 6939 278 2017 2066 6941
= 6935 2070
refl 6934
law 6944
subst 6943 56 61 6811 6945
subst 6936 6937 6908 6942 6946
spec 6829 1 6835
subst 6933 6934 6908 6947 6948
= 6700 61
refl 6902
law 6951
subst 6950 5067 4804 6847 6952
subst 6930 6931 6908 6949 6953
refl 6903
law 6955
subst 6929 6902 6908 6954 6956
subst 6907 6909 6855 6928 6957
refl 6904
law 6959
subst 6906 6903 6855 6958 6960
+ 1 6701
= 6702 6962
+ 6674 6903
refl 6964
law 6965
subst 6963 6674 6711 6783 6966
subst 6710 6904 6856 6961 6967
subst 6710 6856 6714 6901 6968
subst 6710 6714 6715 6853 6969
subst 6704 109 17 6709 6970
subst 6694 5067 123 6699 6971
mp 6689 6690 6972
intro 6973
mp 6685 978 6974
intro 6975
gen 6976
mp 112 978 6977
intro 6978
dne 6979
mp 6679 978 6980
intro 6981
gen 6982
mp 127 978 6983
intro 6984
dne 6985
intro 6986
intro 6987
gen 6988
gen 6989
gen 6990
gen 6991
mp 154 6673 6992
intro 6993
+ 714 1
= 6995 129
imp 6996 80
all 6997
imp 6998 80
+ 1781 1
= 7000 714
imp 7001 80
all 7002
imp 7003 80
+ 714 8
= 7005 129
spec 7002 8 978
+ 1781 18
= 7008 1318
= 7008 5079
= 7008 1
+ 5 2166
+ 1 7012
+ 5067 109
+ 1056 1554
= 1 7015
= 7015 1
+ 4804 1318
+ 6720 4797
= 7019 1
+ 1 2166
+ 5 7021
spec 32 2166 6616
+ 274 1318
+ 5 7024
+ 667 4797
+ 17 7026
= 7027 25
= 7026 1
+ 1 714
+ 5 1781
= 7031 8
spec 4523 108 4524
refl 7030
law 7034
subst 7032 714 2166 7033 7035
+ 739 8
+ 5 4652
= 7037 7038
all 7039
spec 34 274 978
spec 7040 1 7041
spec 4408 108 7042
subst 7029 7030 7021 7036 7043
refl 7025
law 7045
subst 7028 7024 7021 7044 7046
+ 6720 1
+ 17 3306
= 7048 7049
spec 6626 274 6627
spec 7050 1318 7051
subst 7020 7025 7022 7047 7052
subst 7020 7022 7013 7023 7053
+ 4804 109
+ 6720 1554
= 7056 7048
refl 7055
law 7058
subst 7057 109 1318 6213 7059
+ 1 1554
= 7015 7061
refl 7014
law 7063
subst 7062 5067 4804 6847 7064
subst 7017 7055 7018 7060 7065
subst 7017 7018 7013 7054 7066
subst 7016 7014 7013 7067 7064
+ 2166 13
+ 5413 4877
= 7070 1
+ 1 4804
+ 108 7072
+ 5 6720
+ 123 7074
= 7075 1
+ 108 4804
+ 1 7077
+ 123 6720
+ 5 7079
= 7080 8
+ 123 25
= 7082 6623
spec 6223 5 6224
spec 7083 274 7084
refl 7078
law 7086
subst 7081 7077 7012 7085 7087
spec 6223 1 6224
spec 2034 4804 7089
subst 7076 7078 7013 7088 7090
+ 274 13
+ 108 7092
+ 667 4877
+ 123 7094
= 7095 124
= 7094 1
+ 1 5067
+ 5 1056
= 7099 8
refl 7098
law 7101
subst 7100 5067 4804 6847 7102
spec 4408 5 7042
subst 7097 7098 7072 7103 7104
refl 7093
law 7106
subst 7096 7092 7072 7105 7107
+ 5413 1
+ 123 3306
= 7109 7110
= 5738 6220
all 7112
spec 23 108 978
spec 7113 274 7114
spec 7111 13 7115
subst 7071 7093 7073 7108 7116
subst 7071 7073 7013 7091 7117
+ 2166 8
+ 5413 18
= 7120 7109
refl 7119
law 7122
subst 7121 8 13 5694 7123
+ 1 18
= 7008 7125
refl 7005
law 7127
subst 7126 714 2166 7033 7128
subst 7011 7119 7069 7124 7129
subst 7011 7069 7013 7118 7130
subst 7011 7013 7014 7068 7131
subst 7010 109 17 6709 7132
subst 7009 5067 123 6699 7133
mp 7006 7007 7134
intro 7135
mp 7004 978 7136
intro 7137
gen 7138
mp 112 978 7139
intro 7140
dne 7141
mp 6999 978 7142
intro 7143
gen 7144
mp 127 978 7145
intro 7146
dne 7147
intro 7148
intro 7149
gen 7150
gen 7151
gen 7152
gen 7153
mp 141 6994 7154
intro 7155
= 2032 17
spec 3303 8 978
+ 274 18
= 7159 1
= 7159 13
= 1 1026
refl 1554
law 7163
subst 7162 1554 108 978 7164
refl 108
law 7166
subst 1188 108 1554 7165 7167
+ 1 4797
+ 1026 5
= 1 7170
= 7170 1
+ 1961 5
= 7173 1
+ 5 2044
spec 32 123 6616
+ 17 5067
= 7177 25
spec 2134 1 2135
refl 2033
law 7180
subst 7178 124 2044 7179 7181
+ 17 2132
= 4931 7183
spec 6626 123 6627
spec 7184 1 7185
subst 7174 2033 7175 7182 7186
subst 7174 7175 7169 7176 7187
= 7170 13
spec 2134 5 2135
refl 1555
law 7191
subst 7189 1554 4797 7190 7192
subst 7172 6647 7169 7188 7193
subst 7171 1555 7169 7194 7192
+ 123 13
+ 274 4877
= 7197 1
+ 5 1026
= 7199 8
refl 7061
law 7201
subst 7200 1554 4797 7190 7202
spec 4409 1 4410
spec 6222 5 7204
subst 7198 7061 7169 7203 7205
= 7159 2132
refl 2032
law 7208
subst 7207 8 13 5694 7209
subst 7160 7196 7169 7206 7210
subst 7160 7169 1555 7195 7211
subst 7161 1554 108 7168 7212
subst 7160 109 17 6709 7213
mp 7157 7158 7214
intro 7215
mp 3305 978 7216
intro 7217
gen 7218
mp 112 978 7219
intro 7220
dne 7221
mp 1563 978 7222
intro 7223
gen 7224
mp 112 978 7225
intro 7226
dne 7227
intro 7228
intro 7229
gen 7230
gen 7231
gen 7232
mp 122 7156 7233
intro 7234
= 1622 1
spec 102 0 978
= 1624 1
subst 7238 5 1 978 1628
mp 7236 7237 7239
intro 7240
intro 7241
gen 7242
gen 7243
mp 107 7235 7244
intro 7245
= 1593 189
spec 96 51 978
= 1 6
subst 7249 189 212 1694 6397
subst 1681 212 189 7250 1677
mp 7247 7248 7251
intro 7252
gen 7253
mp 99 7246 7254
intro 7255
spec 91 1 978
mp 3 7257 3002
intro 7258
gen 7259
mp 94 7256 7260
intro 7261
= 1682 1
spec 86 0 978
mp 7263 7264 1686
intro 7265
gen 7266
mp 89 7262 7267
intro 7268
= 1325 0
spec 81 0 978
mul0 1
law 7272
mp 7270 7271 7273
intro 7274
gen 7275
mp 84 7269 7276
intro 7277
* 333 5
= 7279 1
* 1 18
* 5 333
= 7282 1
+ 2903 61
+ 6686 6726
= 7285 1
+ 67 61
+ 144 6726
= 7288 2740
spec 63 1 978
spec 62 5 7290
refl 7287
law 7292
subst 7289 61 56 7291 7293
+ 1 6726
= 7285 7295
spec 62 17 7290
refl 7284
law 7298
subst 7296 2903 67 7297 7299
subst 7286 7287 74 7294 7300
* 5 109
+ 6686 56
= 7302 7303
spec 71 1 978
spec 70 17 7305
spec 7304 5 7306
subst 7283 7284 74 7301 7307
* 333 1
* 1 333
= 7309 7310
spec 63 18 978
spec 7311 1 7312
subst 7280 7281 74 7308 7313
gen 7314
gen 7315
gen 7316
mp 78 7278 7317
intro 7318
* 17 6420
* 17 189
+ 66 7321
= 7320 7322
imp 69 7323
all 7324
* 5 1682
+ 56 2725
= 7326 7327
ind 69
* 17 1622
= 7330 1
= 66 1
+ 56 0
+ 66 0
= 7334 439
= 1 2717
mul0 5
law 7337
refl 2725
law 7339
subst 7336 2725 0 7338 7340
refl 7333
law 7342
subst 7335 0 2725 7341 7343
= 1 7334
add0 56
law 7346
subst 7345 7333 56 7347 7343
subst 7332 7333 7327 7344 7348
= 7330 67
refl 7326
law 7351
subst 7350 1682 1 1686 7352
subst 7331 56 7327 7349 7353
mp 7328 7329 7354
* 108 6434
= 7356 1
* 17 9
s 18
* 108 7359
= 7360 1
+ 65 17
* 108 18
+ 7363 108
= 7364 1
+ 68 17
+ 464 144
+ 7367 108
= 7368 1
+ 67 17
+ 66 7370
+ 144 108
+ 464 7372
= 7373 465
* 108 6
= 1 7375
mulS 17 1
law 7377
refl 7321
law 7379
subst 7376 7321 7370 7378 7380
refl 7371
law 7382
subst 7374 7370 7321 7381 7383
+ 7367 1
+ 464 2740
= 7385 7386
+ 3062 1
+ 523 8
= 7388 7389
all 7390
spec 23 66 978
spec 7391 67 7392
spec 7387 17 7393
subst 7369 7371 7322 7384 7394
= 7364 1318
refl 7362
law 7397
subst 7396 65 68 978 7398
subst 7365 7366 7322 7395 7399
mulS 17 8
law 7401
subst 7361 7362 7322 7400 7402
= 7356 238
addS 5 1
law 7405
refl 7320
law 7407
subst 7404 6420 9 7406 7408
subst 7357 7358 7322 7403 7409
intro 7410
gen 7411
mp 7325 7355 7412
gen 7413
gen 7414
mp 72 7319 7415
intro 7416
* 5 189
* 189 5
= 7418 7419
imp 62 7420
all 7421
= 1325 48
ind 62
= 2725 1
= 1 614
refl 48
law 7427
subst 7426 48 0 2659 7428
subst 7425 0 48 7429 7273
mp 7423 7424 7430
* 17 6
= 7432 1
+ 56 5
+ 66 17
= 7435 1
+ 61 5
* 6 17
= 1 7438
spec 59 1 978
spec 58 5 7440
refl 7419
law 7442
subst 7439 7419 7437 7441 7443
= 7435 42
refl 7434
law 7446
subst 7445 56 61 978 7447
subst 7436 7437 7419 7444 7448
mulS 5 1
law 7450
subst 7433 7434 7419 7449 7451
intro 7452
gen 7453
mp 7422 7431 7454
gen 7455
mp 64 7417 7456
intro 7457
* 6 189
+ 7418 189
= 7459 7460
imp 58 7461
all 7462
+ 1325 0
= 4131 7464
ind 58
= 4135 1
+ 2725 0
= 1 7468
add0 1325
law 7470
refl 7464
law 7472
subst 7469 7464 1325 7471 7473
= 1 2725
refl 1325
law 7476
subst 7475 1325 0 7273 7477
subst 1706 1325 7464 7474 7478
subst 7467 0 7464 7479 4139
mp 7465 7466 7480
* 164 6
= 7482 1
+ 3336 164
= 7484 1
+ 57 6
+ 66 5
+ 7487 164
= 7488 1
+ 57 5
s 7490
+ 7487 17
s 7492
= 7493 1
+ 7434 1
s 7495
+ 7435 5
s 7497
= 7498 1
+ 7434 189
+ 7435 6
= 7501 6422
= 1 7432
refl 7418
law 7504
subst 7503 7418 7434 7451 7505
refl 7500
law 7507
subst 7502 7434 7418 7506 7508
= 1 7501
addS 7434 1
law 7511
subst 7510 7500 7496 7512 7508
subst 7499 7500 7460 7509 7513
= 7493 189
+ 7487 1
+ 439 5
= 7516 7517
+ 2993 1
+ 465 5
= 7519 7520
all 7521
spec 29 56 978
spec 7522 1 7523
spec 7518 5 7524
refl 7491
law 7526
subst 7515 7490 7495 7525 7527
subst 7494 7496 7460 7514 7528
addS 57 5
law 7530
subst 7489 7491 7460 7529 7531
= 7484 6426
subst 7533 55 57 978 4266
subst 7485 7486 7460 7532 7534
mulS 6 1
law 7536
subst 7483 4264 7460 7535 7537
intro 7538
gen 7539
mp 7463 7481 7540
gen 7541
mp 60 7458 7542
intro 7543
= 6119 1
+ 1325 1
+ 2725 5
= 7547 1
= 7547 13
refl 7546
law 7550
subst 7549 1325 0 7273 7551
subst 7548 2 1 3002 7552
mulS 1 0
law 7554
subst 7545 7546 1 7553 7555
gen 7556
mp 54 7544 7557
intro 7558
* 0 189
= 7560 0
imp 49 7561
all 7562
* 0 0
= 7564 0
ind 49
mul0 0
law 7567
mp 7565 7566 7568
* 0 6
= 7570 1
+ 48 0
+ 614 0
= 7573 1
add0 48
law 7575
subst 7574 48 0 978 7576
mulS 0 1
law 7578
subst 7571 7572 0 7577 7579
intro 7580
gen 7581
mp 7563 7569 7582
mp 50 7559 7583
intro 7584
= 109 25
imp 7586 2545
= 124 8
imp 7588 3077
all 7589
spec 40 17 978
spec 7590 5 7591
spec 7587 1 7592
= 367 1
spec 14 5 1676
subst 7594 13 8 7595 978
subst 5168 42 8 7596 4453
mp 36 7593 7597
intro 7598
gen 7599
gen 7600
gen 7601
mp 47 7585 7602
intro 7603
+ 17 189
= 7605 6420
imp 7606 37
imp 38 7607
all 7608
= 1622 1682
imp 7610 100
ind 38
subst 7238 1682 1 1686 978
subst 539 1622 1 7613 5285
intro 7614
mp 7611 7612 7615
= 6499 9
inj 25 8
law 7618
+ 108 6
= 7620 1
subst 7621 6420 9 7406 978
= 1 7620
addS 17 1
law 7624
refl 7605
law 7626
subst 7623 7605 6499 7625 7627
subst 6502 7605 9 7622 7628
mp 7617 7619 7629
mp 36 978 7630
intro 7631
intro 7632
gen 7633
mp 7609 7616 7634
gen 7635
gen 7636
mp 41 7604 7637
intro 7638
+ 108 18
= 7640 1
+ 333 5
= 7642 1
+ 4877 1
+ 17 109
= 350 7645
spec 6626 17 6627
spec 7646 1 7647
= 7642 13
refl 19
law 7650
subst 7649 18 4877 4891 7651
subst 7643 7644 31 7648 7652
= 1 7642
+ 333 1
+ 108 25
= 7655 7656
spec 2055 5 2056
spec 7657 1 7658
subst 7654 19 20 7659 7651
subst 7641 19 31 7653 7660
gen 7661
gen 7662
gen 7663
mp 35 7639 7664
intro 7665
+ 17 13
+ 131 17
= 1 7668
spec 2055 1 2056
spec 6625 5 7670
refl 26
law 7672
subst 7669 26 7667 7671 7673
= 7640 109
refl 20
law 7676
subst 7675 8 13 5694 7677
subst 7641 7667 26 7674 7678
subst 7643 20 26 7679 7659
gen 7680
gen 7681
gen 7682
mp 30 7666 7683
intro 7684
+ 18 189
+ 17 6420
= 7686 7687
imp 21 7688
all 7689
+ 8 0
+ 5 1682
= 7691 7692
ind 21
+ 18 0
= 7695 1
= 18 25
= 1 1622
refl 1682
law 7699
subst 7698 1682 1 1686 7700
subst 7697 1 1682 7701 5287
add0 8
law 7703
subst 7696 8 7692 7702 7704
mp 7693 7694 7705
+ 333 6
= 7707 1
s 19
s 7642
= 7710 1
s 20
s 7640
= 7713 1
+ 17 9
+ 108 7359
= 7716 109
= 1 6434
subst 7718 6420 9 7406 6476
refl 7715
law 7720
subst 7717 9 6420 7719 7721
= 1 7716
addS 17 8
law 7724
subst 7723 7715 7712 7725 7721
subst 7714 7715 7687 7722 7726
= 7710 189
refl 7709
law 7729
subst 7728 19 20 978 7730
subst 7711 7712 7687 7727 7731
addS 18 1
law 7733
subst 7708 7709 7687 7732 7734
intro 7735
gen 7736
mp 7690 7706 7737
gen 7738
gen 7739
mp 24 7685 7740
intro 7741
+ 189 5
= 6420 7743
imp 14 7744
all 7745
= 1682 2
ind 14
= 1 1514
refl 2
law 7750
subst 7749 2 1 3002 7751
subst 7236 1 2 7752 1686
mp 7747 7748 7753
= 7359 1
s 13
+ 6 17
= 1 7757
spec 11 1 978
spec 10 5 7759
refl 7743
law 7761
subst 7758 7743 7756 7760 7762
= 7359 189
refl 9
law 7765
subst 7764 8 13 978 7766
subst 7755 7756 7743 7763 7767
subst 6435 9 7743 7768 7406
intro 7769
gen 7770
mp 7746 7754 7771
gen 7772
mp 16 7742 7773
intro 7774
+ 6 189
s 6420
= 7776 7777
imp 10 7778
all 7779
+ 189 0
= 7781 1683
ind 10
+ 6 0
= 7784 1
subst 6375 1 1682 7701 6397
add0 189
law 7787
subst 7785 189 1683 7786 7788
mp 7782 7783 7789
+ 164 6
= 7791 1
s 7
s 6436
= 7794 1
s 9
s 7359
= 7797 189
refl 7796
law 7799
subst 7798 9 6420 7719 7800
= 7794 189
refl 7793
law 7803
subst 7802 7 9 978 7804
subst 7795 7796 7777 7801 7805
addS 6 1
law 7807
subst 7792 7793 7777 7806 7808
intro 7809
gen 7810
mp 7780 7790 7811
gen 7812
mp 12 7775 7813
intro 7814
+ 0 189
= 7816 189
imp 3 7817
all 7818
+ 0 0
= 7820 0
ind 3
add0 0
law 7823
mp 7821 7822 7824
+ 0 6
= 7826 1
s 2
s 1514
= 7829 189
refl 7828
law 7831
subst 7830 2 1 978 7832
addS 0 1
law 7834
subst 7827 7828 189 7833 7835
intro 7836
gen 7837
mp 7819 7825 7838
mp 4 7815 7839"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 7
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 7 result4
    (link Peanis.Theory.pa target part4.rest 4 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n6) + n2) = (n0 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n6) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n6) + n4) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n5 = (n3 + n4))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * n6) + n5) = (n3 + n4)) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n5))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = (n0 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) + n2) = (n0 + n1)))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = n0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) + n3) = n0))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n4 = n1)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) + n4) = n1))))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n5 = (n3 + n4))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((Nat.succ (Nat.succ 0)) * n6) + n5) = (n3 + n4)))))) → (n2 = n5))))))))))) :=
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
