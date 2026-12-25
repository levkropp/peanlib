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
s 38
+ 71 3
* 2 5
s 73
= 72 74
imp 75 9
all 76
imp 77 9
* 3 74
+ 79 38
= 13 80
imp 81 9
all 82
imp 83 9
imp 84 9
imp 78 85
imp 86 9
imp 87 9
imp 70 88
imp 89 9
imp 90 9
imp 22 91
imp 92 9
imp 93 9
all 94
imp 95 9
imp 96 9
all 97
imp 98 9
= 5 0
= 3 0
imp 100 101
+ 1 3
= 103 13
imp 104 9
all 105
imp 106 9
= 30 31
imp 108 9
all 109
imp 110 9
* 13 5
+ 112 3
= 113 31
imp 114 9
imp 111 115
imp 116 9
imp 117 9
all 118
imp 119 9
imp 107 120
imp 121 9
imp 102 122
imp 123 9
imp 124 101
imp 99 125
all 126
all 127
imp 128 9
= 4 1
imp 130 9
all 131
imp 132 9
= 31 0
imp 133 134
= 38 0
imp 136 134
= 4 2
imp 138 9
all 139
imp 140 9
v n5
= 103 142
imp 143 9
all 144
imp 145 9
v n9
= 24 147
imp 148 9
all 149
imp 150 9
imp 151 67
all 152
all 153
s 31
+ 155 3
v n7
s 157
* 158 5
s 159
= 156 160
imp 161 9
all 162
imp 163 9
* 3 160
+ 165 31
= 13 166
imp 167 9
all 168
imp 169 9
imp 170 9
imp 164 171
imp 172 9
imp 173 9
imp 154 174
imp 175 9
imp 176 9
imp 22 177
imp 178 9
imp 179 9
all 180
imp 181 9
imp 182 9
all 183
imp 184 9
+ 5 3
v n6
= 186 187
imp 188 9
all 189
imp 190 9
s 187
+ 192 3
= 193 48
imp 194 9
all 195
imp 196 9
imp 197 9
imp 191 198
imp 199 9
imp 200 9
imp 185 201
imp 202 9
imp 203 9
all 204
imp 205 9
imp 146 206
imp 141 207
imp 208 9
imp 137 209
imp 210 9
imp 211 9
imp 135 212
imp 213 9
s 142
+ 215 3
= 216 74
imp 217 9
all 218
imp 219 9
+ 79 142
= 13 221
imp 222 9
all 223
imp 224 9
imp 225 9
imp 220 226
imp 227 9
imp 228 9
imp 70 229
imp 230 9
imp 231 9
imp 22 232
imp 233 9
imp 234 9
all 235
imp 236 9
imp 237 9
all 238
imp 239 9
= 13 0
imp 241 100
= 103 31
imp 243 9
all 244
imp 245 9
= 30 38
imp 247 9
all 248
imp 249 9
* 31 13
+ 251 3
= 252 142
imp 253 9
imp 250 254
imp 255 9
imp 256 9
all 257
imp 258 9
imp 246 259
imp 260 9
imp 242 261
imp 262 9
imp 133 101
= 24 187
imp 265 9
all 266
imp 267 9
imp 268 67
all 269
all 270
* 71 5
s 272
= 156 273
imp 274 9
all 275
imp 276 9
* 3 273
+ 278 31
= 13 279
imp 280 9
all 281
imp 282 9
imp 283 9
imp 277 284
imp 285 9
imp 286 9
imp 271 287
imp 288 9
imp 289 9
imp 22 290
imp 291 9
imp 292 9
all 293
imp 294 9
imp 295 9
all 296
imp 297 9
= 186 31
imp 299 9
all 300
imp 301 9
= 156 48
imp 303 9
all 304
imp 305 9
imp 306 9
imp 302 307
imp 308 9
imp 309 9
imp 298 310
imp 311 9
imp 312 9
all 313
imp 314 9
imp 107 315
imp 141 316
imp 317 9
imp 102 318
imp 319 9
imp 320 9
imp 264 321
imp 322 9
s 3
= 31 324
imp 323 325
imp 263 326
imp 240 327
imp 214 328
all 329
all 330
all 331
all 332
imp 129 333
all 334"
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
= 25 112
imp 216 89
all 217
imp 218 89
imp 219 201
imp 117 191
imp 221 89
imp 220 222
imp 223 89
imp 224 89
all 225
imp 226 89
all 227
all 228
= 7 17
imp 230 89
all 231
imp 232 89
imp 200 233
all 234
all 235
s 51
+ 237 1
= 238 112
imp 239 89
all 240
imp 241 89
+ 51 1
= 243 17
imp 244 89
all 245
imp 246 89
= 113 51
imp 248 89
all 249
imp 250 89
imp 251 191
= 5 0
imp 253 191
* 51 5
s 255
= 238 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 51
= 17 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
v n6
= 169 270
imp 271 89
all 272
imp 273 89
* 168 112
s 275
= 7 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 5
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
v n8
* 5 290
s 291
+ 292 1
s 168
* 294 112
s 295
= 293 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 291
= 127 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
imp 289 309
imp 274 310
all 311
all 312
s 112
+ 314 1
s 127
* 316 5
s 317
= 315 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 112
= 17 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
imp 331 89
imp 313 332
imp 333 89
imp 334 89
imp 269 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
all 341
imp 342 89
= 8 112
imp 344 89
all 345
imp 346 89
* 5 127
= 315 348
imp 349 89
all 350
imp 351 89
imp 352 89
imp 347 353
imp 354 89
imp 355 89
imp 343 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 247 361
imp 242 362
imp 363 89
imp 254 364
imp 365 89
imp 366 89
imp 252 367
imp 368 89
imp 369 361
imp 247 370
imp 242 371
all 372
all 373
all 374
= 243 5
imp 376 89
all 377
imp 378 89
= 25 69
imp 380 89
all 381
imp 382 89
imp 379 383
all 384
all 385
= 70 5
imp 387 89
all 388
imp 389 89
imp 192 108
imp 390 391
all 392
all 393
= 169 0
imp 395 89
all 396
imp 397 89
v n5
* 5 399
s 400
+ 401 1
= 402 296
imp 403 89
all 404
imp 405 89
+ 301 400
= 127 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 289 414
imp 398 415
all 416
all 417
imp 269 89
imp 418 419
imp 420 89
imp 421 89
imp 269 422
imp 423 89
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
all 430
= 243 6
imp 432 89
all 433
imp 434 89
all 435
= 243 69
imp 437 89
all 438
imp 439 89
imp 379 440
imp 247 441
all 442
all 443
* 112 1
= 445 17
imp 446 89
all 447
imp 448 89
= 445 69
imp 450 89
all 451
imp 452 89
imp 449 453
all 454
all 455
all 456
imp 173 108
all 458
all 459
= 59 17
imp 461 89
all 462
imp 463 89
imp 347 464
imp 379 465
all 466
imp 121 89
imp 467 468
imp 469 89
imp 470 89
imp 379 471
imp 472 89
imp 473 89
all 474
imp 475 89
all 476
all 477
= 7 314
imp 479 89
all 480
imp 481 89
* 314 1
+ 483 5
= 484 17
imp 485 89
all 486
imp 487 89
imp 488 89
imp 482 489
imp 490 89
imp 491 89
all 492
imp 493 89
all 494
all 495
* 276 1
+ 497 5
= 498 127
imp 499 89
all 500
imp 501 89
imp 502 89
imp 280 503
imp 504 89
imp 505 289
all 506
all 507
all 508
all 509
imp 289 89
all 511
imp 512 89
all 513
all 514
all 515
imp 379 197
all 517
* 5 5
* 5 519
s 520
= 58 521
imp 522 89
all 523
imp 524 89
imp 379 525
all 526
* 112 17
* 528 59
* 148 70
= 529 530
all 531
all 532
all 533
all 534
= 243 127
imp 536 89
all 537
imp 538 89
= 8 127
imp 540 89
all 541
imp 542 89
= 59 399
imp 544 89
all 545
imp 546 89
imp 543 547
imp 379 548
all 549
* 168 399
s 551
* 552 5
* 314 399
s 554
* 555 1
s 556
= 553 557
imp 558 89
all 559
imp 560 89
imp 561 89
all 562
imp 563 89
imp 233 564
imp 219 565
imp 550 566
imp 539 567
all 568
all 569
all 570
all 571
s 70
* 5 573
+ 574 1
* 17 575
s 576
s 69
* 578 573
= 577 579
all 580
all 581
all 582
= 59 112
imp 584 89
all 585
imp 586 89
imp 204 587
imp 379 588
all 589
= 7 112
imp 591 89
all 592
imp 593 89
* 6 127
s 595
* 596 1
* 314 127
s 598
* 599 17
s 600
= 597 601
imp 602 89
all 603
imp 604 89
imp 594 605
all 606
imp 607 89
all 608
imp 609 89
imp 590 610
imp 247 611
all 612
all 613
s 483
+ 528 5
* 615 616
+ 17 617
* 1 616
+ 619 17
* 620 314
+ 621 5
= 618 622
all 623
all 624
all 625
all 626
= 169 599
imp 628 89
all 629
imp 630 89
* 1 599
+ 632 17
= 399 633
imp 634 89
all 635
imp 636 89
imp 637 89
imp 631 638
imp 639 89
* 599 1
= 641 5
imp 642 89
all 643
imp 644 89
+ 399 5
= 646 633
imp 647 89
all 648
imp 649 89
imp 650 89
imp 631 651
imp 652 89
imp 645 653
imp 640 654
all 655
all 656
all 657
all 658
all 659
= 243 112
imp 661 89
all 662
imp 663 89
= 59 127
imp 665 89
all 666
imp 667 89
imp 347 668
imp 379 669
all 670
= 5 633
imp 672 89
all 673
imp 674 89
imp 675 89
imp 631 676
imp 677 89
= 169 399
imp 679 89
all 680
imp 681 89
* 168 270
s 683
= 7 684
imp 685 89
all 686
imp 687 89
v n7
* 1 684
+ 690 5
= 689 691
imp 692 89
all 693
imp 694 89
imp 695 89
imp 688 696
imp 697 89
= 112 691
imp 699 89
all 700
imp 701 89
imp 702 89
imp 688 703
imp 704 89
imp 698 705
imp 682 706
all 707
all 708
imp 709 89
imp 678 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 347 715
imp 671 716
imp 664 717
all 718
all 719
all 720
all 721
imp 289 543
all 723
all 724
all 725
all 726
+ 316 1
s 399
= 728 729
imp 730 89
all 731
imp 732 89
+ 317 112
= 734 399
* 316 1
+ 736 17
= 737 399
imp 738 204
imp 735 739
imp 733 740
all 741
all 742
all 743
all 744
all 745
all 746
= 169 314
imp 748 89
all 749
imp 750 89
+ 483 17
= 752 127
imp 753 89
all 754
imp 755 89
imp 756 89
imp 751 757
imp 758 89
= 484 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 482 764
imp 765 89
imp 766 104
imp 759 767
all 768
all 769
all 770
all 771
imp 289 505
all 773
all 774
all 775
all 776
= 7 599
imp 778 89
all 779
imp 780 89
+ 632 5
= 399 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 781 787
imp 788 89
imp 789 104
imp 640 790
all 791
all 792
all 793
all 794
all 795
= 128 5
imp 797 89
all 798
imp 799 89
* 168 127
s 801
= 7 802
imp 803 89
all 804
imp 805 89
* 1 802
+ 807 5
= 112 808
imp 809 89
all 810
imp 811 89
imp 812 89
imp 806 813
imp 814 89
imp 698 815
imp 682 816
all 817
all 818
imp 819 89
all 820
imp 821 89
imp 800 822
imp 467 823
imp 379 824
all 825
all 826
all 827
all 828
* 168 689
s 830
= 7 831
imp 832 89
all 833
imp 834 89
* 1 831
+ 836 5
= 290 837
imp 838 89
all 839
imp 840 89
imp 841 89
imp 835 842
imp 843 89
imp 844 289
imp 274 845
all 846
all 847
imp 848 89
imp 331 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
all 855
imp 856 89
all 857
all 858
all 859
all 860
* 168 290
s 862
= 7 863
imp 864 89
all 865
imp 866 89
v n9
* 1 863
+ 869 5
= 868 870
imp 871 89
all 872
imp 873 89
imp 874 89
imp 867 875
imp 876 89
imp 877 698
imp 682 878
all 879
all 880
= 169 112
imp 882 89
all 883
imp 884 89
= 399 808
imp 886 89
all 887
imp 888 89
imp 889 89
imp 806 890
imp 891 89
imp 892 698
imp 885 893
imp 881 894
all 895
all 896
all 897
all 898
all 899
all 900
all 901
* 5 689
s 903
+ 904 1
= 905 296
imp 906 89
all 907
imp 908 89
+ 301 903
= 127 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 909 915
imp 916 89
imp 289 917
imp 274 918
all 919
all 920
imp 921 332
imp 922 89
imp 923 89
imp 269 924
imp 925 89
imp 926 89
all 927
imp 928 89
imp 929 89
all 930
imp 931 89
s 270
= 169 933
imp 934 89
all 935
imp 936 89
imp 937 918
all 938
all 939
* 112 399
s 941
+ 942 1
s 316
* 944 5
s 945
= 943 946
imp 947 89
all 948
imp 949 89
* 1 946
+ 951 941
= 17 952
imp 953 89
all 954
imp 955 89
imp 956 89
imp 950 957
imp 958 89
imp 959 89
imp 940 960
imp 961 89
imp 962 89
imp 269 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 968 89
all 969
imp 970 89
imp 932 971
all 972
all 973
all 974
imp 932 89
all 976
imp 977 89
all 978
all 979
* 5 270
s 981
+ 982 1
= 983 296
imp 984 89
all 985
imp 986 89
+ 301 981
= 127 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 987 993
imp 994 89
imp 289 995
imp 398 996
all 997
all 998
= 315 256
imp 1000 89
all 1001
imp 1002 89
+ 261 112
= 17 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
imp 1003 1009
imp 1010 89
imp 1011 89
imp 999 1012
imp 1013 89
imp 1014 89
imp 269 1015
imp 1016 89
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
all 1021
imp 1022 89
= 1 51
imp 1023 1024
all 1025
all 1026
= 315 946
imp 1028 89
all 1029
imp 1030 89
+ 951 112
= 17 1032
imp 1033 89
all 1034
imp 1035 89
imp 1036 89
imp 1031 1037
imp 1038 89
imp 1039 89
imp 940 1040
imp 1041 89
imp 1042 89
imp 269 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
= 169 689
imp 1052 89
all 1053
imp 1054 89
imp 1055 310
all 1056
all 1057
* 729 5
s 1059
= 315 1060
imp 1061 89
all 1062
imp 1063 89
* 1 1060
+ 1065 112
= 17 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 89
imp 1064 1071
imp 1072 89
imp 1073 89
imp 1058 1074
imp 1075 89
imp 1076 89
imp 269 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
* 1 112
= 5 1086
imp 1087 89
imp 1085 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1051 1093
all 1094
all 1095
all 1096
= 728 1060
imp 1098 89
all 1099
imp 1100 89
+ 1065 127
= 17 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1101 1107
imp 1108 89
imp 1109 89
imp 1058 1110
imp 1111 89
imp 1112 89
imp 269 1113
imp 1114 89
imp 1115 89
all 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1085 104
imp 1121 1122
all 1123
all 1124
all 1125
all 1126
* 5 868
s 1128
+ 1129 1
= 1130 296
imp 1131 89
all 1132
imp 1133 89
+ 301 1128
= 127 1135
imp 1136 89
all 1137
imp 1138 89
imp 1139 89
imp 1134 1140
imp 1141 89
imp 289 1142
imp 274 1143
all 1144
all 1145
imp 1146 332
imp 1147 89
imp 1148 89
imp 269 1149
imp 1150 89
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
+ 290 270
= 169 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 1143
all 1163
all 1164
* 399 112
s 1166
+ 1167 1
+ 270 127
s 1169
* 1170 5
s 1171
= 1168 1172
imp 1173 89
all 1174
imp 1175 89
* 1 1172
+ 1177 1166
= 17 1178
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
imp 1176 1183
imp 1184 89
imp 1185 89
imp 1165 1186
imp 1187 89
imp 1188 89
imp 269 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1157 1197
all 1198
all 1199
imp 932 1200
all 1201
all 1202
all 1203
= 169 290
imp 1205 89
all 1206
imp 1207 89
imp 1208 1143
all 1209
all 1210
* 933 5
s 1212
= 728 1213
imp 1214 89
all 1215
imp 1216 89
* 1 1213
+ 1218 127
= 17 1219
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
imp 1217 1224
imp 1225 89
imp 1226 89
imp 1211 1227
imp 1228 89
imp 1229 89
imp 269 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1055 1143
all 1239
all 1240
imp 1241 1074
imp 1242 89
imp 1243 89
imp 269 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
all 1250
imp 1251 89
imp 1252 390
imp 1238 1253
imp 132 1254
all 1255
all 1256
all 1257
all 1258
all 1259
imp 932 379
all 1261
all 1262
imp 379 1263
all 1264
= 243 399
imp 1266 89
all 1267
imp 1268 89
imp 1252 108
imp 1238 1270
imp 132 1271
imp 1269 1272
all 1273
all 1274
all 1275
all 1276
all 1277
= 238 399
imp 1279 89
all 1280
imp 1281 89
+ 399 1
= 1283 51
imp 1284 89
all 1285
imp 1286 89
= 17 0
imp 1287 1288
= 112 0
imp 1290 1288
v n10
* 5 1292
s 1293
+ 1294 1
= 1295 296
imp 1296 89
all 1297
imp 1298 89
+ 301 1293
= 127 1300
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
imp 1299 1305
imp 1306 89
imp 289 1307
imp 1208 1308
all 1309
all 1310
= 315 1213
imp 1312 89
all 1313
imp 1314 89
+ 1218 112
= 17 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1315 1321
imp 1322 89
imp 1323 89
imp 1311 1324
imp 1325 89
imp 1326 89
imp 269 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
= 8 399
imp 1336 89
all 1337
imp 1338 89
+ 729 1
= 1340 981
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
imp 1339 1345
imp 1346 89
imp 1347 89
imp 1335 1348
imp 1349 89
imp 1350 89
all 1351
imp 1352 89
imp 539 1353
imp 1282 1354
imp 1355 89
imp 1291 1356
imp 1357 89
imp 1358 89
imp 1289 1359
imp 1360 89
= 315 17
imp 1362 89
all 1363
imp 1364 89
= 728 5
imp 1366 89
all 1367
imp 1368 89
imp 1157 1369
imp 1365 1370
imp 1361 1371
imp 539 1372
imp 1282 1373
all 1374
all 1375
all 1376
all 1377
all 1378
= 169 51
imp 1380 89
all 1381
imp 1382 89
imp 1383 415
all 1384
all 1385
* 237 5
s 1387
= 315 1388
imp 1389 89
all 1390
imp 1391 89
* 1 1388
+ 1393 112
= 17 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1392 1399
imp 1400 89
imp 1401 89
imp 1386 1402
imp 1403 89
imp 1404 89
imp 269 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
all 1413
imp 369 379
imp 117 1415
imp 242 1416
all 1417
all 1418
all 1419
= 113 127
imp 1421 89
all 1422
imp 1423 89
= 18 112
imp 1424 1425
imp 132 253
imp 1427 89
imp 1426 1428
imp 1429 89
= 159 127
imp 1431 89
all 1432
imp 1433 89
imp 1434 204
imp 1430 1435
all 1436
all 1437
all 1438
all 1439
imp 186 89
imp 1441 204
all 1442
all 1443
imp 543 219
imp 1157 1445
imp 1361 1446
imp 1282 1447
all 1448
all 1449
all 1450
all 1451
all 1452
+ 69 1
= 1454 112
imp 1455 89
imp 594 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 379 1464
all 1465
all 1466
= 1 112
imp 1288 1468
+ 445 5
= 1470 127
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
imp 594 1475
imp 1476 89
imp 664 1477
imp 1478 89
imp 1469 1479
imp 1480 89
imp 1458 1481
all 1482
all 1483
all 1484
all 1485
= 1 17
imp 253 1487
+ 70 5
= 1489 112
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 233 1494
imp 1495 89
imp 247 1496
imp 1497 89
imp 1488 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
all 1503
all 1504
= 315 399
imp 1506 89
all 1507
imp 1508 89
* 127 112
+ 1510 17
= 1511 399
imp 1512 89
imp 1509 1513
imp 1514 89
= 7 399
imp 1516 89
all 1517
imp 1518 89
* 127 5
+ 1520 1
= 1521 399
imp 1522 89
imp 1519 1523
imp 1524 89
= 112 5
= 17 1
imp 1527 89
imp 1526 1528
imp 1529 89
imp 1525 1530
imp 1515 1531
all 1532
all 1533
all 1534
all 1535
all 1536
all 1537
imp 1288 253
= 7 127
imp 1540 89
all 1541
imp 1542 89
+ 528 1
= 1544 127
imp 1545 89
imp 1543 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 664 1551
imp 1552 89
imp 1539 1553
imp 1554 89
imp 1481 1458
imp 1555 1556
imp 664 1557
all 1558
all 1559
all 1560
all 1561
imp 1481 1455
imp 1555 1563
all 1564
all 1565
all 1566
all 1567
imp 247 1461
imp 1569 89
imp 254 1570
imp 1571 89
all 1456
imp 1573 89
imp 1572 1574
all 1575
all 1576
all 1577
= 728 112
imp 1579 89
all 1580
imp 1581 89
s 133
+ 1583 1
= 1584 135
imp 1585 89
all 1586
imp 1587 89
imp 108 1588
imp 1582 1589
all 1590
all 1591
all 1592
all 1593
* 17 6
= 315 1595
imp 1596 89
all 1597
imp 1598 89
imp 1572 1599
imp 247 1600
all 1601
all 1602
all 1603
+ 148 1
= 1605 127
imp 1606 89
all 1607
imp 1608 89
imp 204 1609
imp 1609 204
imp 1611 89
imp 1610 1612
imp 1613 89
imp 1555 1614
imp 664 1615
all 1616
all 1617
all 1618
all 1619
imp 1157 543
imp 219 1621
imp 1361 1622
imp 539 1623
imp 1282 1624
all 1625
all 1626
all 1627
all 1628
all 1629
= 8 0
imp 1631 89
all 1632
imp 1633 89
imp 1634 191
all 1635
imp 369 191
imp 251 1637
all 1638
all 1639
all 1640
all 1624
all 1642
all 1643
all 1644
all 1645
= 25 51
imp 1647 89
all 1648
imp 1649 89
imp 1650 191
= 0 0
imp 1652 191
= 238 17
imp 1654 89
all 1655
imp 1656 89
= 243 0
imp 1658 89
all 1659
imp 1660 89
* 5 112
= 243 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1634 1667
imp 1668 89
imp 1669 89
imp 932 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1661 1675
imp 1657 1676
imp 1677 89
imp 1653 1678
imp 1679 89
imp 1680 89
imp 1651 1681
imp 1682 89
imp 1683 191
all 1684
all 1685
imp 1288 191
imp 1543 1607
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 664 1692
imp 1693 89
imp 1687 1694
imp 1695 89
imp 1696 104
imp 1555 1697
all 1698
all 1699
all 1700
all 1701
= 1454 0
imp 1703 89
imp 594 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
imp 247 1709
imp 1710 89
imp 254 1711
imp 1712 89
imp 1713 191
all 1714
all 1715
= 169 1292
imp 1717 89
all 1718
imp 1719 89
v n12
* 5 1721
s 1722
+ 1723 1
= 1724 296
imp 1725 89
all 1726
imp 1727 89
+ 301 1722
= 127 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 289 1736
imp 1720 1737
all 1738
all 1739
s 689
+ 1741 1
s 290
* 1743 5
s 1744
= 1742 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 689
= 17 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
imp 1758 89
imp 1740 1759
imp 1760 89
imp 1761 89
imp 269 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
= 127 0
imp 1771 1290
= 7 270
imp 1773 89
all 1774
imp 1775 89
* 399 127
+ 1777 1
= 1778 689
imp 1779 89
imp 1776 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1269 1785
imp 1786 89
imp 1772 1787
imp 1788 89
+ 290 1
= 1790 51
imp 1791 89
all 1792
imp 1793 89
imp 1794 1288
= 238 290
imp 1796 89
all 1797
imp 1798 89
v n13
* 5 1800
s 1801
+ 1802 1
= 1803 296
imp 1804 89
all 1805
imp 1806 89
+ 301 1801
= 127 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1807 1813
imp 1814 89
imp 289 1815
imp 1208 1816
all 1817
all 1818
imp 1819 1324
imp 1820 89
imp 1821 89
imp 269 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
= 1340 1128
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
imp 1339 1835
imp 1836 89
imp 1837 89
imp 1830 1838
imp 1839 89
imp 1840 89
all 1841
imp 1842 89
imp 539 1843
imp 1799 1844
imp 1845 89
imp 1291 1846
imp 1847 89
imp 1848 89
imp 1795 1849
imp 1850 89
imp 1794 253
= 270 0
imp 1853 253
= 243 689
imp 1855 89
all 1856
imp 1857 89
imp 1055 1816
all 1859
all 1860
imp 1861 1074
imp 1862 89
imp 1863 89
imp 269 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 8 290
imp 1873 89
all 1874
imp 1875 89
+ 1743 1
= 1877 1128
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1872 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1858 1890
imp 1799 1891
imp 1892 89
imp 1854 1893
imp 1894 89
imp 1895 89
imp 1852 1896
imp 1897 89
+ 270 1
= 1899 17
imp 1900 89
all 1901
imp 1902 89
= 1283 5
imp 1903 1904
= 25 270
imp 1906 89
all 1907
imp 1908 89
imp 1909 191
imp 1910 89
imp 1905 1911
imp 1912 89
imp 1913 1527
imp 1898 1914
imp 1851 1915
imp 1789 1916
imp 1770 1917
all 1918
all 1919
all 1920
all 1921
all 1922
all 1923
all 1924
all 1925
= 399 0
imp 1927 1290
= 243 270
imp 1929 89
all 1930
imp 1931 89
= 7 689
imp 1933 89
all 1934
imp 1935 89
* 270 127
+ 1937 1
= 1938 399
imp 1939 89
imp 1936 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1932 1945
imp 1946 89
imp 1928 1947
imp 1948 89
= 1899 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 1288
= 238 270
imp 1955 89
all 1956
imp 1957 89
v n11
* 5 1959
s 1960
+ 1961 1
= 1962 296
imp 1963 89
all 1964
imp 1965 89
+ 301 1960
= 127 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 289 1974
imp 1208 1975
all 1976
all 1977
imp 1978 1324
imp 1979 89
imp 1980 89
imp 269 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
= 1340 903
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1339 1994
imp 1995 89
imp 1996 89
imp 1989 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 539 2002
imp 1958 2003
imp 2004 89
imp 1291 2005
imp 2006 89
imp 2007 89
imp 1954 2008
imp 2009 89
imp 1953 253
imp 1771 253
imp 1055 1975
all 2013
all 2014
imp 2015 1074
imp 2016 89
imp 2017 89
imp 269 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
= 8 270
imp 2027 89
all 2028
imp 2029 89
+ 933 1
= 2031 903
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 2026 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 1269 2044
imp 1958 2045
imp 2046 89
imp 2012 2047
imp 2048 89
imp 2049 89
imp 2011 2050
imp 2051 89
imp 247 376
imp 1651 89
imp 2053 2054
imp 2055 89
imp 2056 1527
imp 2052 2057
imp 2010 2058
imp 1949 2059
all 2060
all 2061
all 2062
all 2063
all 2064
all 2065
= 1283 127
imp 2067 89
all 2068
imp 2069 89
imp 1771 1288
+ 1166 1
= 2072 127
imp 2073 89
imp 1776 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 1269 2079
imp 2080 89
imp 2071 2081
imp 2082 89
imp 1287 253
imp 1290 253
imp 1055 1308
all 2086
all 2087
imp 2088 1074
imp 2089 89
imp 2090 89
imp 269 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 1348
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 539 2104
imp 1282 2105
imp 2106 89
imp 2085 2107
imp 2108 89
imp 2109 89
imp 2084 2110
imp 2111 89
imp 1287 191
imp 274 1308
all 2114
all 2115
imp 2116 332
imp 2117 89
imp 2118 89
imp 269 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 728 981
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 543 2132
imp 2133 89
imp 2134 89
imp 2127 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 664 2140
imp 1282 2141
imp 2142 89
imp 1687 2143
imp 2144 89
imp 2145 89
imp 2113 2146
imp 2147 89
+ 1 51
= 5 2149
imp 2148 2150
imp 2112 2151
imp 2083 2152
imp 2070 2153
imp 1282 2154
all 2155
all 2156
all 2157
all 2158
all 2159
= 127 1
+ 5 51
= 2162 1
= 1 6
= 6 1
hyp
spec 15 1 2166
spec 14 51 2167
= 1 2162
+ 1 0
s 2170
+ 5 0
s 2172
= 2173 193
add0 1
law 2175
refl 2171
law 2177
subst 2174 2170 1 2176 2178
addS 1 0
law 2180
subst 2163 2171 193 2179 2181
refl 2149
law 2183
subst 2169 2149 193 2182 2184
subst 2165 2149 243 2168 2185
refl 193
law 2187
subst 2164 193 243 2186 2188
subst 2163 243 193 2189 2168
= 238 51
imp 2191 89
all 2192
imp 2193 89
imp 2194 191
= 238 237
imp 2196 89
all 2197
imp 2198 89
* 5 237
s 2200
+ 2201 1
= 2202 296
imp 2203 89
all 2204
imp 2205 89
+ 301 2200
= 127 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 289 2214
imp 274 2215
all 2216
all 2217
imp 2218 332
imp 2219 89
imp 2220 89
imp 269 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
= 315 2200
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 347 2234
imp 2235 89
imp 2236 89
imp 2229 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 247 2242
imp 2199 2243
imp 2244 89
imp 254 2245
imp 2246 89
imp 2247 89
imp 2195 2248
imp 2249 89
imp 2194 1290
= 169 868
imp 2252 89
all 2253
imp 2254 89
imp 2255 2215
all 2256
all 2257
* 1741 5
s 2259
= 315 2260
imp 2261 89
all 2262
imp 2263 89
* 1 2260
+ 2265 112
= 17 2266
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 2264 2271
imp 2272 89
imp 2273 89
imp 2258 2274
imp 2275 89
imp 2276 89
imp 269 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
= 2031 2200
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2030 2290
imp 2291 89
imp 2292 89
imp 2285 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 1269 2298
imp 2199 2299
imp 2300 89
imp 1772 2301
imp 2302 89
imp 2303 89
imp 2251 2304
imp 2305 89
= 237 0
imp 2307 253
= 243 237
imp 2309 89
all 2310
imp 2311 89
= 7 237
imp 2313 89
all 2314
imp 2315 89
* 237 17
+ 2317 1
= 2318 399
imp 2319 89
imp 2316 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2312 2325
imp 2326 89
imp 2308 2327
imp 2328 89
imp 2307 1288
* 237 112
+ 2331 1
= 2332 270
imp 2333 89
imp 2316 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2312 2339
imp 2340 89
imp 2330 2341
imp 2342 89
imp 2194 1771
imp 1927 1771
imp 1720 2215
all 2346
all 2347
= 315 1745
imp 2349 89
all 2350
imp 2351 89
+ 1750 112
= 17 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2352 2358
imp 2359 89
imp 2360 89
imp 2348 2361
imp 2362 89
imp 2363 89
imp 269 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
= 8 689
imp 2373 89
all 2374
imp 2375 89
= 1742 2200
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2376 2381
imp 2382 89
imp 2383 89
imp 2372 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 1932 2389
imp 2199 2390
imp 2391 89
imp 2345 2392
imp 2393 89
imp 2394 89
imp 2344 2395
imp 2396 89
= 728 2200
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
imp 543 2402
imp 2403 89
imp 2404 89
imp 2229 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 664 2410
imp 2199 2411
imp 2412 89
imp 1687 2413
imp 2414 89
imp 2415 89
imp 2195 2416
imp 2417 89
= 127 2149
imp 2418 2419
imp 2397 2420
imp 2343 2421
imp 1958 2422
imp 2199 2423
= 238 689
imp 2425 89
all 2426
imp 2427 89
imp 2307 1290
* 237 127
+ 2430 1
= 2431 689
imp 2432 89
imp 2316 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2312 2438
imp 2439 89
imp 2429 2440
imp 2441 89
imp 2194 253
imp 1055 2215
all 2444
all 2445
imp 2446 1074
imp 2447 89
imp 2448 89
imp 269 2449
imp 2450 89
imp 2451 89
all 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
= 1877 2200
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
imp 1876 2462
imp 2463 89
imp 2464 89
imp 2457 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 1858 2470
imp 2199 2471
imp 2472 89
imp 1854 2473
imp 2474 89
imp 2475 89
imp 2443 2476
imp 2477 89
imp 1290 191
= 1340 2200
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 1339 2484
imp 2485 89
imp 2486 89
imp 2229 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 539 2492
imp 2199 2493
imp 2494 89
imp 2479 2495
imp 2496 89
imp 2497 89
imp 2195 2498
imp 2499 89
imp 2500 2150
imp 2478 2501
imp 2442 2502
imp 2428 2503
imp 2199 2504
all 2505
= 2332 290
imp 2507 89
imp 2316 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2312 2513
imp 2514 89
imp 2330 2515
imp 2516 89
= 689 0
imp 2518 253
= 243 290
imp 2520 89
all 2521
imp 2522 89
= 8 868
imp 2524 89
all 2525
imp 2526 89
s 868
+ 2528 1
= 2529 2200
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
imp 2527 2534
imp 2535 89
imp 2536 89
imp 2457 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2523 2542
imp 2199 2543
imp 2544 89
imp 2519 2545
imp 2546 89
imp 2547 89
imp 2443 2548
imp 2549 89
imp 2418 2150
imp 2550 2551
imp 2517 2552
imp 1799 2553
imp 2199 2554
all 2555
all 2556
= 238 127
imp 2558 89
all 2559
imp 2560 89
= 2332 127
imp 2562 89
imp 2316 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2312 2568
imp 2569 89
imp 2330 2570
imp 2571 89
imp 2457 2487
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 539 2577
imp 2199 2578
imp 2579 89
imp 2085 2580
imp 2581 89
imp 2582 89
imp 2443 2583
imp 2584 89
imp 2585 2551
imp 2572 2586
imp 2561 2587
imp 2199 2588
all 2589
all 2590
all 2591
spec 2159 237 2166
spec 2592 127 2593
spec 2557 5 2594
spec 2506 112 2595
spec 2424 1 2596
spec 92 237 2166
mp 2199 2597 2598
all 2320
imp 2600 89
= 238 2317
imp 2602 89
all 2603
imp 2604 89
= 238 2331
imp 2606 89
all 2607
imp 2608 89
= 2332 5
imp 2610 89
all 2611
imp 2612 89
= 238 5
imp 2614 89
all 2615
imp 2616 89
imp 2613 2617
imp 2609 2618
imp 108 2617
imp 1657 2620
all 2621
spec 125 237 2166
spec 2622 1387 2623
spec 2619 127 2624
* 237 51
+ 2626 1
= 2627 2317
imp 2628 89
all 2629
imp 2630 89
= 238 2626
imp 2632 89
all 2633
imp 2634 89
= 2627 5
imp 2636 89
all 2637
imp 2638 89
imp 2639 2617
imp 2635 2640
spec 2622 2626 2623
spec 2641 1387 2642
= 237 2626
= 237 1
imp 2645 2617
spec 110 237 2166
spec 2646 2626 2647
+ 51 51
= 1 2626
= 2626 1
* 2649 51
= 2652 1
* 51 51
+ 2654 2654
= 2655 1
+ 51 2654
= 2657 243
spec 56 51 2166
refl 2657
law 2660
subst 2658 2654 51 2659 2661
+ 1 2654
= 2655 2663
refl 2655
law 2665
subst 2664 2654 51 2659 2666
subst 2656 2657 2649 2662 2667
* 2649 1
+ 55 55
= 2669 2670
+ 51 5
* 2672 1
+ 55 59
= 2673 2674
all 2675
spec 80 51 2166
spec 2676 51 2677
spec 2671 51 2678
subst 2653 2655 2649 2668 2679
= 2626 52
= 1 2649
= 2649 1
+ 51 0
s 2684
= 2685 193
add0 51
law 2687
refl 2685
law 2689
subst 2686 2684 51 2688 2690
addS 51 0
law 2692
subst 2683 2685 237 2691 2693
refl 2649
law 2695
subst 2682 2649 237 2694 2696
refl 2626
law 2698
subst 2681 237 2649 2697 2699
subst 2651 2652 2649 2680 2700
subst 2650 2626 2649 2701 2699
subst 2645 2649 2626 2702 2697
mp 2644 2648 2703
mp 2635 2643 2704
= 2318 2317
imp 2706 89
all 2707
imp 2708 89
= 2627 2331
imp 2710 89
all 2711
imp 2712 89
imp 2613 2639
imp 2713 2714
= 2627 17
imp 2716 89
all 2717
imp 2718 89
imp 108 2639
imp 2719 2720
all 2721
spec 125 2626 2166
spec 2722 1387 2723
spec 2715 1387 2724
= 2627 1387
imp 2726 89
all 2727
imp 2728 89
imp 379 2729
imp 2199 2730
= 2318 1387
imp 2732 89
all 2733
imp 2734 89
imp 108 2735
imp 2199 2736
all 2737
= 2318 148
imp 2739 89
all 2740
imp 2741 89
imp 108 2742
imp 242 2743
all 2744
all 2745
spec 157 237 2166
spec 2746 237 2747
spec 2738 51 2748
spec 2731 5 2749
mp 2199 2750 2598
= 0 5
imp 2752 89
= 2 17
imp 2754 89
all 2755
imp 2756 89
= 0 1
imp 2758 89
imp 2759 379
imp 97 2760
spec 210 0 2166
spec 2761 5 2762
spec 97 5 2166
mp 2757 2763 2764
imp 1383 2215
all 2766
all 2767
= 728 1388
imp 2769 89
all 2770
imp 2771 89
+ 1393 127
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
imp 2780 89
imp 2768 2781
imp 2782 89
imp 2783 89
imp 269 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
= 1454 689
imp 2793 89
imp 594 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 247 2799
imp 2800 89
imp 254 2801
imp 2802 89
imp 2803 191
imp 2792 2804
all 2805
all 2806
imp 2307 191
+ 1387 1
= 2809 689
imp 2810 89
imp 2316 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2312 2816
imp 2817 89
imp 2808 2818
imp 2819 89
= 2318 290
imp 2821 89
imp 2316 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2312 2827
imp 2828 89
imp 2308 2829
imp 2830 89
= 2809 290
imp 2832 89
imp 2316 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2312 2838
imp 2839 89
imp 2808 2840
imp 2841 89
imp 2842 104
imp 2831 2843
= 2318 868
imp 2845 89
imp 2316 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2312 2851
imp 2852 89
imp 2308 2853
imp 2854 89
= 2809 868
imp 2856 89
imp 2316 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2312 2862
imp 2863 89
imp 2808 2864
imp 2865 89
imp 2866 104
imp 2855 2867
all 2868
= 1544 1292
imp 2870 89
imp 1543 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 664 2876
imp 2877 89
imp 1539 2878
imp 2879 89
= 1605 1292
imp 2881 89
imp 1543 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 664 2887
imp 2888 89
imp 1687 2889
imp 2890 89
imp 2891 104
imp 2880 2892
all 2893
all 2894
spec 1701 270 2166
spec 2895 237 2896
spec 2869 1 2897
spec 2844 112 2898
imp 191 253
* 5 17
+ 2901 1
= 2902 290
imp 2903 89
imp 233 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 379 2909
imp 2910 89
imp 2900 2911
imp 2912 89
s 237
+ 2914 1
= 2915 1388
imp 2916 89
all 2917
imp 2918 89
+ 1393 237
= 17 2920
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 2919 2925
imp 2926 89
imp 2927 89
imp 2768 2928
imp 2929 89
imp 2930 89
imp 269 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
= 1340 1388
imp 2940 89
all 2941
imp 2942 89
+ 1393 399
= 17 2944
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
imp 2943 2949
imp 2950 89
imp 2951 89
imp 2768 2952
imp 2953 89
imp 2954 89
imp 269 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2768 1402
imp 2964 89
imp 2965 89
imp 269 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 1527
imp 2963 2975
imp 2974 104
imp 2792 2977
all 2978
imp 2446 1110
imp 2980 89
imp 2981 89
imp 269 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2457 104
imp 2990 2991
all 2992
all 2993
spec 1126 237 2166
spec 2994 51 2995
spec 2979 5 2996
spec 2976 237 2997
mp 2792 2998 2166
spec 1413 237 2166
mp 2939 2999 3000
subst 2913 5 237 3001 2166
mp 2820 2899 3002
imp 191 1771
+ 400 1
= 3005 290
imp 3006 89
imp 233 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 379 3012
imp 3013 89
imp 3004 3014
imp 3015 89
= 1742 1388
imp 3017 89
all 3018
imp 3019 89
+ 1393 689
= 17 3021
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
imp 3020 3026
imp 3027 89
imp 3028 89
imp 2768 3029
imp 3030 89
imp 3031 89
imp 269 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
= 1877 1388
imp 3041 89
all 3042
imp 3043 89
+ 1393 290
= 17 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3044 3050
imp 3051 89
imp 3052 89
imp 2768 3053
imp 3054 89
imp 3055 89
imp 269 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
= 399 1
imp 2974 3065
imp 3064 3066
spec 2979 127 2996
spec 3067 237 3068
mp 3040 3069 2166
mp 2939 3070 3000
subst 3016 127 237 3071 2166
mp 2442 3003 3072
subst 104 112 0 2166 3073
intro 3074
intro 3075
gen 3076
gen 3077
mp 2807 2166 3078
intro 3079
refl 0
law 3081
subst 191 0 5 2166 3082
mp 253 3080 3083
intro 3084
mp 2753 2765 3085
mp 247 2751 3086
mp 2631 2725 3087
= 1387 1387
= 2317 1
imp 3090 2613
spec 110 1387 2166
spec 3091 1387 3092
refl 1387
law 3094
mp 3089 3093 3095
mp 2709 3088 3096
mp 2631 2705 3097
mp 2605 2625 3098
= 2809 270
imp 3100 89
imp 2316 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 2312 3106
imp 3107 89
imp 2808 3108
imp 3109 89
all 3101
imp 3111 89
imp 3110 3112
all 2794
imp 3114 89
imp 2803 3115
all 3116
spec 1577 127 2166
spec 3117 237 3118
spec 3113 5 3119
imp 191 1288
+ 1662 1
= 3122 270
imp 3123 89
imp 233 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 379 3129
imp 3130 89
imp 3121 3131
imp 3132 89
= 2031 1388
imp 3134 89
all 3135
imp 3136 89
+ 1393 270
= 17 3138
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
imp 3137 3143
imp 3144 89
imp 3145 89
imp 2768 3146
imp 3147 89
imp 3148 89
imp 269 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
= 112 1
imp 2974 3158
imp 3157 3159
spec 2979 17 2996
spec 3160 237 3161
mp 2963 3162 2166
mp 2939 3163 3000
subst 3133 17 237 3164 2166
mp 2329 3120 3165
mp 2601 3099 3166
mp 1282 2599 3167
mp 2329 3168 3165
mp 2306 3169 2166
mp 2250 3170 2166
subst 2161 2149 193 2190 3171
intro 3172
intro 3173
intro 3174
intro 3175
gen 3176
gen 3177
gen 3178
gen 3179
intro 3180
gen 3181
intro 3182
imp 664 244
imp 252 89
imp 3184 3185
imp 3186 89
imp 3187 89
all 3188
= 25 127
imp 3190 89
all 3191
imp 3192 89
imp 3193 344
= 128 17
imp 3195 89
all 3196
imp 3197 89
imp 3198 191
imp 3199 89
imp 3194 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
spec 228 5 2166
spec 3205 51 3206
= 17 2162
= 2672 1
+ 17 51
= 1 3210
= 25 42
spec 15 5 2166
spec 3212 51 3213
refl 2162
law 3215
subst 3211 2162 2672 3214 3216
= 2672 243
imp 1989 2039
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 1269 3223
imp 1958 3224
imp 3225 89
imp 2071 3226
imp 3227 89
imp 3228 89
imp 1954 3229
imp 3230 89
imp 2026 1997
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 539 3236
imp 1958 3237
imp 3238 89
imp 2085 3239
imp 3240 89
imp 3241 89
imp 2011 3242
imp 3243 89
imp 1853 1771
= 7 290
imp 3246 89
all 3247
imp 3248 89
* 689 399
+ 3250 1
= 3251 270
imp 3252 89
imp 3249 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 1858 3258
imp 3259 89
imp 3245 3260
imp 3261 89
+ 689 1
= 3263 51
imp 3264 89
all 3265
imp 3266 89
imp 3267 1288
imp 1208 1737
all 3269
all 3270
imp 3271 1324
imp 3272 89
imp 3273 89
imp 269 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
= 2031 291
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 2030 3287
imp 3288 89
imp 3289 89
imp 3282 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 1269 3295
imp 2428 3296
imp 3297 89
imp 2071 3298
imp 3299 89
imp 3300 89
imp 3268 3301
imp 3302 89
imp 3267 1290
imp 2255 1737
all 3305
all 3306
imp 3307 2274
imp 3308 89
imp 3309 89
imp 269 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
= 1742 291
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
imp 2376 3323
imp 3324 89
imp 3325 89
imp 3318 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 1932 3331
imp 2428 3332
imp 3333 89
imp 1928 3334
imp 3335 89
imp 3336 89
imp 3304 3337
imp 3338 89
imp 539 661
= 128 51
imp 3341 89
all 3342
imp 3343 89
imp 3344 191
imp 3345 89
imp 3340 3346
imp 3347 89
imp 3348 1527
imp 3339 3349
imp 3303 3350
imp 3262 3351
imp 2518 1927
= 7 868
imp 3354 89
all 3355
imp 3356 89
* 290 270
+ 3358 1
= 3359 689
imp 3360 89
imp 3357 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 2523 3366
imp 3367 89
imp 3353 3368
imp 3369 89
imp 1794 1290
imp 2255 1816
all 3372
all 3373
imp 3374 2274
imp 3375 89
imp 3376 89
imp 269 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
= 1742 1128
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
imp 2376 3390
imp 3391 89
imp 3392 89
imp 3385 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 1932 3398
imp 1799 3399
imp 3400 89
imp 1928 3401
imp 3402 89
imp 3403 89
imp 3371 3404
imp 3405 89
imp 2056 3158
imp 1898 3407
imp 3406 3408
imp 3370 3409
all 3410
= 290 0
imp 3412 1853
= 243 868
imp 3414 89
all 3415
imp 3416 89
= 7 1292
imp 3418 89
all 3419
imp 3420 89
* 868 689
+ 3422 1
= 3423 290
imp 3424 89
imp 3421 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3417 3430
imp 3431 89
imp 3413 3432
imp 3433 89
+ 868 1
= 3435 51
imp 3436 89
all 3437
imp 3438 89
imp 3439 1288
imp 1853 1288
= 238 868
imp 3442 89
all 3443
imp 3444 89
v n14
* 5 3446
s 3447
+ 3448 1
= 3449 296
imp 3450 89
all 3451
imp 3452 89
+ 301 3447
= 127 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
imp 289 3461
imp 1208 3462
all 3463
all 3464
imp 3465 1324
imp 3466 89
imp 3467 89
imp 269 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
= 1877 1293
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
imp 1876 3481
imp 3482 89
imp 3483 89
imp 3476 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 1858 3489
imp 3445 3490
imp 3491 89
imp 3441 3492
imp 3493 89
imp 3494 89
imp 3440 3495
imp 3496 89
imp 3439 253
imp 1055 3462
all 3499
all 3500
imp 3501 1074
imp 3502 89
imp 3503 89
imp 269 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
= 2529 1293
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 2527 3517
imp 3518 89
imp 3519 89
imp 3512 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 2523 3525
imp 3445 3526
imp 3527 89
imp 2519 3528
imp 3529 89
imp 3530 89
imp 3498 3531
imp 3532 89
imp 3533 2057
imp 3497 3534
imp 3434 3535
all 3536
all 3537
= 868 0
imp 3539 1290
= 243 1292
imp 3541 89
all 3542
imp 3543 89
= 7 1959
imp 3545 89
all 3546
imp 3547 89
* 1292 127
+ 3549 1
= 3550 868
imp 3551 89
imp 3548 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3544 3557
imp 3558 89
imp 3540 3559
imp 3560 89
+ 1292 1
= 3562 51
imp 3563 89
all 3564
imp 3565 89
imp 3566 1288
= 238 1292
imp 3568 89
all 3569
imp 3570 89
v n15
* 5 3572
s 3573
+ 3574 1
= 3575 296
imp 3576 89
all 3577
imp 3578 89
+ 301 3573
= 127 3580
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3579 3585
imp 3586 89
imp 289 3587
imp 1208 3588
all 3589
all 3590
imp 3591 1324
imp 3592 89
imp 3593 89
imp 269 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
= 1340 1960
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 1339 3607
imp 3608 89
imp 3609 89
imp 3602 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 539 3615
imp 3571 3616
imp 3617 89
imp 1291 3618
imp 3619 89
imp 3620 89
imp 3567 3621
imp 3622 89
imp 3566 253
imp 3412 253
imp 1055 3588
all 3626
all 3627
imp 3628 1074
imp 3629 89
imp 3630 89
imp 269 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
= 8 1292
imp 3640 89
all 3641
imp 3642 89
s 1292
+ 3644 1
= 3645 1960
imp 3646 89
all 3647
imp 3648 89
imp 3649 89
imp 3643 3650
imp 3651 89
imp 3652 89
imp 3639 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3417 3658
imp 3571 3659
imp 3660 89
imp 3625 3661
imp 3662 89
imp 3663 89
imp 3624 3664
imp 3665 89
imp 3666 2057
imp 3623 3667
imp 3561 3668
all 3669
all 3670
all 3671
= 1292 0
imp 3673 1290
= 243 1959
imp 3675 89
all 3676
imp 3677 89
= 7 1721
imp 3679 89
all 3680
imp 3681 89
* 1959 127
+ 3683 1
= 3684 399
imp 3685 89
imp 3682 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3678 3691
imp 3692 89
imp 3674 3693
imp 3694 89
+ 1959 1
= 3696 51
imp 3697 89
all 3698
imp 3699 89
imp 3700 1288
= 238 1959
imp 3702 89
all 3703
imp 3704 89
v n16
* 5 3706
s 3707
+ 3708 1
= 3709 296
imp 3710 89
all 3711
imp 3712 89
+ 301 3707
= 127 3714
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
imp 3713 3719
imp 3720 89
imp 289 3721
imp 1208 3722
all 3723
all 3724
imp 3725 1324
imp 3726 89
imp 3727 89
imp 269 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
= 1340 1722
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 1339 3741
imp 3742 89
imp 3743 89
imp 3736 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 539 3749
imp 3705 3750
imp 3751 89
imp 1291 3752
imp 3753 89
imp 3754 89
imp 3701 3755
imp 3756 89
imp 3700 253
imp 1055 3722
all 3759
all 3760
imp 3761 1074
imp 3762 89
imp 3763 89
imp 269 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
= 2031 1722
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
imp 2030 3777
imp 3778 89
imp 3779 89
imp 3772 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 1269 3785
imp 3705 3786
imp 3787 89
imp 2012 3788
imp 3789 89
imp 3790 89
imp 3758 3791
imp 3792 89
imp 3793 2057
imp 3757 3794
imp 3695 3795
all 3796
all 3797
all 3798
all 3799
spec 2065 399 2166
spec 3800 127 3801
spec 3672 112 3802
spec 3538 5 3803
spec 3411 17 3804
spec 3352 1 3805
mp 1949 3806 2166
mp 3244 3807 2166
mp 3231 3808 2166
mp 3187 3809 2166
refl 5
law 3811
subst 1487 5 1 3810 3812
refl 243
law 3814
subst 3218 1 5 3813 3815
subst 3209 2672 2162 3217 3816
= 1 2672
mp 3184 2166 2166
intro 3819
intro 3820
mp 3186 2166 3821
intro 3822
dne 3823
= 1899 399
imp 3825 89
all 3826
imp 3827 89
= 3263 270
imp 3829 89
all 3830
imp 3831 89
imp 3267 191
imp 1927 191
imp 274 1737
all 3835
all 3836
imp 3837 332
imp 3838 89
imp 3839 89
imp 269 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 3326
imp 3849 89
imp 3850 89
all 3851
imp 3852 89
imp 1932 3853
imp 2428 3854
imp 3855 89
imp 3834 3856
imp 3857 89
imp 3858 89
imp 3833 3859
imp 3860 89
imp 3861 379
imp 3832 3862
imp 2428 3863
= 1790 17
imp 3865 89
all 3866
imp 3867 89
imp 1794 191
imp 274 1816
all 3870
all 3871
imp 3872 332
imp 3873 89
imp 3874 89
imp 269 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
= 315 1128
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 347 3888
imp 3889 89
imp 3890 89
imp 3883 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 247 3896
imp 1799 3897
imp 3898 89
imp 254 3899
imp 3900 89
imp 3901 89
imp 3869 3902
imp 3903 89
imp 3904 379
imp 3868 3905
imp 1799 3906
all 3907
spec 1419 399 2166
spec 3908 127 3909
spec 3864 17 3910
mp 1958 3911 2166
mp 3828 3912 2166
mp 3231 3913 2166
mp 664 3824 3914
subst 3818 243 17 3915 3815
subst 3158 243 2162 3817 3916
mp 3208 2166 3917
intro 3918
gen 3919
mp 3189 3207 3920
intro 3921
dne 3922
intro 3923
intro 3924
intro 3925
intro 3926
intro 3927
gen 3928
gen 3929
gen 3930
gen 3931
gen 3932
mp 2160 3183 3933
intro 3934
imp 1383 1308
all 3936
all 3937
imp 3938 3053
imp 3939 89
imp 3940 89
imp 269 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
all 3947
imp 3948 89
imp 1383 1975
all 3950
all 3951
= 2529 1388
imp 3953 89
all 3954
imp 3955 89
+ 1393 868
= 17 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3956 3962
imp 3963 89
imp 3964 89
imp 3952 3965
imp 3966 89
imp 3967 89
imp 269 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3318 3290
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 1269 3981
imp 2428 3982
imp 3983 89
imp 1772 3984
imp 3985 89
imp 3986 89
imp 3304 3987
imp 3988 89
imp 1927 1288
imp 3282 3326
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 1932 3995
imp 2428 3996
imp 3997 89
imp 3990 3998
imp 3999 89
imp 4000 89
imp 3268 4001
imp 4002 89
imp 3187 3158
imp 4003 4004
imp 3989 4005
imp 3262 4006
imp 3976 4007
imp 1383 1737
all 4009
all 4010
= 3645 1388
imp 4012 89
all 4013
imp 4014 89
+ 1393 1292
= 17 4016
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
imp 4015 4021
imp 4022 89
imp 4023 89
imp 4011 4024
imp 4025 89
imp 4026 89
imp 269 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 1794 1771
imp 1720 1816
all 4037
all 4038
imp 4039 2361
imp 4040 89
imp 4041 89
imp 269 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 3393
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 1932 4055
imp 1799 4056
imp 4057 89
imp 2345 4058
imp 4059 89
imp 4060 89
imp 4036 4061
imp 4062 89
imp 2056 2161
imp 1898 4064
imp 4063 4065
imp 3370 4066
imp 4035 4067
all 4068
imp 1383 1816
all 4070
all 4071
s 1959
+ 4073 1
= 4074 1388
imp 4075 89
all 4076
imp 4077 89
+ 1393 1959
= 17 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4078 4084
imp 4085 89
imp 4086 89
imp 4072 4087
imp 4088 89
imp 4089 89
imp 269 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 3536
all 4099
all 4100
imp 1383 3462
all 4102
all 4103
s 1721
+ 4105 1
= 4106 1388
imp 4107 89
all 4108
imp 4109 89
+ 1393 1721
= 17 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
imp 4118 89
imp 4104 4119
imp 4120 89
imp 4121 89
imp 269 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 3669
all 4131
all 4132
all 4133
imp 1383 3588
all 4135
all 4136
imp 4137 3029
imp 4138 89
imp 4139 89
imp 269 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
= 1778 1292
imp 4149 89
imp 1776 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 1269 4155
imp 4156 89
imp 1772 4157
imp 4158 89
imp 3539 253
= 8 1959
imp 4161 89
all 4162
imp 4163 89
= 4074 1722
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4164 4169
imp 4170 89
imp 4171 89
imp 3772 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 3544 4177
imp 3705 4178
imp 4179 89
imp 4160 4180
imp 4181 89
imp 4182 89
imp 3758 4183
imp 4184 89
imp 4185 2057
imp 3757 4186
imp 4159 4187
imp 4148 4188
all 4189
all 4190
all 4191
all 4192
imp 1720 3722
all 4194
all 4195
imp 4196 1759
imp 4197 89
imp 4198 89
imp 269 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
= 1778 1959
imp 4208 89
imp 1776 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 1269 4214
imp 4215 89
imp 1772 4216
imp 4217 89
+ 1721 1
= 4219 51
imp 4220 89
all 4221
imp 4222 89
imp 4223 1288
= 238 1721
imp 4225 89
all 4226
imp 4227 89
v n17
* 5 4229
s 4230
+ 4231 1
= 4232 296
imp 4233 89
all 4234
imp 4235 89
+ 301 4230
= 127 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4236 4242
imp 4243 89
imp 289 4244
imp 1208 4245
all 4246
all 4247
imp 4248 1324
imp 4249 89
imp 4250 89
imp 269 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
= 1340 1801
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 1339 4264
imp 4265 89
imp 4266 89
imp 4259 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 539 4272
imp 4228 4273
imp 4274 89
imp 1291 4275
imp 4276 89
imp 4277 89
imp 4224 4278
imp 4279 89
imp 4223 253
imp 3673 253
imp 1055 4245
all 4283
all 4284
imp 4285 1074
imp 4286 89
imp 4287 89
imp 269 4288
imp 4289 89
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
all 4294
imp 4295 89
= 8 1721
imp 4297 89
all 4298
imp 4299 89
= 4106 1801
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
imp 4300 4305
imp 4306 89
imp 4307 89
imp 4296 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 3678 4313
imp 4228 4314
imp 4315 89
imp 4282 4316
imp 4317 89
imp 4318 89
imp 4281 4319
imp 4320 89
imp 4321 1914
imp 4280 4322
imp 4218 4323
imp 4207 4324
all 4325
all 4326
all 4327
all 4328
all 4329
imp 1720 4245
all 4331
all 4332
imp 4333 1759
imp 4334 89
imp 4335 89
imp 269 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
+ 1800 1
= 4345 51
imp 4346 89
all 4347
imp 4348 89
imp 4349 1288
= 238 1800
imp 4351 89
all 4352
imp 4353 89
v n18
* 5 4355
s 4356
+ 4357 1
= 4358 296
imp 4359 89
all 4360
imp 4361 89
+ 301 4356
= 127 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4362 4368
imp 4369 89
imp 289 4370
imp 1208 4371
all 4372
all 4373
imp 4374 1324
imp 4375 89
imp 4376 89
imp 269 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
= 1340 3447
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 1339 4390
imp 4391 89
imp 4392 89
imp 4385 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 539 4398
imp 4354 4399
imp 4400 89
imp 1291 4401
imp 4402 89
imp 4403 89
imp 4350 4404
imp 4405 89
imp 4349 253
imp 1055 4371
all 4408
all 4409
imp 4410 1074
imp 4411 89
imp 4412 89
imp 269 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
= 1877 3447
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 1876 4426
imp 4427 89
imp 4428 89
imp 4421 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 1858 4434
imp 4354 4435
imp 4436 89
imp 1854 4437
imp 4438 89
imp 4439 89
imp 4407 4440
imp 4441 89
imp 4442 1914
imp 4406 4443
imp 1789 4444
imp 4344 4445
all 4446
all 4447
all 4448
all 4449
all 4450
all 4451
spec 1925 399 2166
spec 4452 127 4453
spec 4330 51 4454
spec 4193 399 4455
spec 4134 112 4456
spec 4101 17 4457
spec 4069 5 4458
spec 4008 1 4459
spec 1413 399 2166
mp 3949 4460 4461
mp 1949 4462 2166
mp 2010 4463 2166
mp 2052 4464 2166
mp 2056 4465 2166
intro 4466
intro 4467
intro 4468
intro 4469
gen 4470
gen 4471
gen 4472
gen 4473
gen 4474
gen 4475
mp 2066 3935 4476
intro 4477
imp 1794 89
imp 1853 89
imp 543 3158
imp 800 4481
spec 214 17 2166
spec 4482 1 4483
imp 1288 89
imp 1830 89
all 4486
imp 274 3462
all 4488
all 4489
imp 4490 332
imp 4491 89
imp 4492 89
imp 269 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
spec 979 689 2166
spec 4504 17 4505
+ 689 127
+ 4507 1
= 4508 112
imp 4509 89
all 4510
imp 4511 89
= 3263 112
imp 4513 89
all 4514
imp 4515 89
+ 270 5
= 4517 17
imp 4516 4518
= 113 689
imp 4520 89
all 4521
imp 4522 89
imp 4523 253
imp 4524 89
imp 4519 4525
imp 4526 89
= 1790 127
imp 4528 89
all 4529
imp 4530 89
+ 689 17
= 4532 112
imp 4531 4533
= 128 290
imp 4535 89
all 4536
imp 4537 89
imp 4538 1288
imp 4539 89
imp 4534 4540
imp 4541 89
+ 290 5
+ 4543 1
= 4544 127
imp 4545 89
all 4546
imp 4547 89
imp 4548 347
imp 4542 4549
= 3435 399
imp 4551 89
all 4552
imp 4553 89
= 4543 127
imp 4554 4555
= 1283 868
imp 4557 89
all 4558
imp 4559 89
imp 4560 253
imp 4561 89
imp 4556 4562
imp 4563 89
+ 868 5
+ 4565 1
= 4566 399
imp 4567 89
all 4568
imp 4569 89
imp 4570 204
imp 4564 4571
all 4572
= 113 270
imp 4574 89
all 4575
imp 4576 89
= 18 399
imp 4577 4578
= 1899 112
imp 4580 89
all 4581
imp 4582 89
imp 4583 253
imp 4584 89
imp 4579 4585
imp 4586 89
= 159 270
imp 4588 89
all 4589
imp 4590 89
imp 4591 204
imp 4587 4592
all 4593
all 4594
spec 1439 17 2166
spec 4595 270 4596
spec 4573 5 4597
spec 4550 112 4598
mp 4527 4599 2166
* 270 5
+ 4601 1
= 4602 290
imp 4603 89
all 4604
imp 4605 89
+ 1959 290
= 169 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 1816
all 4612
all 4613
* 290 112
s 4615
+ 4616 1
+ 868 270
s 4618
* 4619 5
s 4620
= 4617 4621
imp 4622 89
all 4623
imp 4624 89
* 1 4621
+ 4626 4615
= 17 4627
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
imp 4625 4632
imp 4633 89
imp 4634 89
imp 4614 4635
imp 4636 89
imp 4637 89
imp 269 4638
imp 4639 89
imp 4640 89
all 4641
imp 4642 89
imp 4643 89
all 4644
imp 4645 89
imp 2518 1288
imp 3476 3520
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 2523 4652
imp 3445 4653
imp 4654 89
imp 4647 4655
imp 4656 89
imp 4657 89
imp 3440 4658
imp 4659 89
imp 3566 1290
imp 3412 1290
imp 2255 3588
all 4663
all 4664
imp 4665 2274
imp 4666 89
imp 4667 89
imp 269 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 3653
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 3417 4681
imp 3571 4682
imp 4683 89
imp 4662 4684
imp 4685 89
imp 4686 89
imp 4661 4687
imp 4688 89
+ 1721 868
= 169 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 3462
all 4695
all 4696
+ 1292 689
s 4698
* 4699 5
s 4700
= 315 4701
imp 4702 89
all 4703
imp 4704 89
* 1 4701
+ 4706 112
= 17 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4705 4712
imp 4713 89
imp 4714 89
imp 4697 4715
imp 4716 89
imp 4717 89
imp 269 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
+ 290 399
+ 4727 1
= 4728 127
imp 4729 89
all 4730
imp 4731 89
imp 2527 4732
imp 4726 4733
imp 4689 4734
imp 3571 4735
* 399 1
imp 3700 1771
imp 3539 1771
imp 4196 2361
imp 4740 89
imp 4741 89
imp 269 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 4172
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
imp 3544 4755
imp 3705 4756
imp 4757 89
imp 4739 4758
imp 4759 89
imp 4760 89
imp 4738 4761
imp 4762 89
imp 274 3588
all 4764
all 4765
imp 4766 332
imp 4767 89
imp 4768 89
imp 269 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
= 25 399
imp 4778 89
all 4779
imp 4780 89
imp 3643 4781
imp 4777 4782
imp 4763 4783
imp 3705 4784
all 4785
+ 270 112
imp 3673 1288
imp 4259 4308
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 3678 4793
imp 4228 4794
imp 4795 89
imp 4788 4796
imp 4797 89
imp 4798 89
imp 4224 4799
imp 4800 89
imp 274 3722
all 4802
all 4803
imp 4804 332
imp 4805 89
imp 4806 89
imp 269 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4164 219
imp 4815 4816
imp 4801 4817
imp 4228 4818
all 4819
all 4820
imp 274 4245
all 4822
all 4823
imp 4824 332
imp 4825 89
imp 4826 89
imp 269 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 1445
imp 4406 4836
imp 4354 4837
all 4838
all 4839
all 4840
spec 1452 290 2166
spec 4841 689 4842
spec 4821 17 4843
spec 4786 4787 4844
spec 4736 4737 4845
mp 3445 4846 2166
mp 4660 4847 2166
imp 2255 3462
all 4849
all 4850
imp 4851 2274
imp 4852 89
imp 4853 89
imp 269 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
* 868 112
s 4863
+ 4864 1
= 4865 4701
imp 4866 89
all 4867
imp 4868 89
+ 4706 4863
= 17 4870
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
imp 4869 4875
imp 4876 89
imp 4877 89
imp 4697 4878
imp 4879 89
imp 4880 89
imp 269 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4862 4889
+ 1800 270
= 169 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 3588
all 4896
all 4897
* 1292 112
s 4899
+ 4900 1
+ 1959 127
s 4902
* 4903 5
s 4904
= 4901 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 4899
= 17 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
imp 4918 89
imp 4898 4919
imp 4920 89
imp 4921 89
imp 269 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4777 4930
all 4931
= 169 1959
imp 4933 89
all 4934
imp 4935 89
imp 4936 1816
all 4937
all 4938
* 2528 5
s 4940
= 1877 4941
imp 4942 89
all 4943
imp 4944 89
* 1 4941
+ 4946 290
= 17 4947
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 4945 4952
imp 4953 89
imp 4954 89
imp 4939 4955
imp 4956 89
imp 4957 89
imp 269 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
= 169 1721
imp 4967 89
all 4968
imp 4969 89
imp 4970 3462
all 4971
all 4972
* 3644 5
s 4974
= 315 4975
imp 4976 89
all 4977
imp 4978 89
* 1 4975
+ 4980 112
= 17 4981
imp 4982 89
all 4983
imp 4984 89
imp 4985 89
imp 4979 4986
imp 4987 89
imp 4988 89
imp 4973 4989
imp 4990 89
imp 4991 89
imp 269 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
+ 3446 270
= 169 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 3722
all 5006
all 5007
+ 1721 127
s 5009
* 5010 5
s 5011
= 1168 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 1166
= 17 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
imp 5025 89
imp 5008 5026
imp 5027 89
imp 5028 89
imp 269 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
all 5035
imp 5036 89
imp 4815 5037
all 5038
all 5039
imp 5000 5040
imp 1162 4245
all 5042
all 5043
imp 5044 1186
imp 5045 89
imp 5046 89
imp 269 5047
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 4835 5055
all 5056
all 5057
imp 4777 5058
all 5059
spec 1203 290 2166
spec 5060 270 5061
spec 5041 399 5062
mp 4966 5063 2166
spec 4932 112 5064
spec 4890 1 5065
mp 1830 5066 2166
mp 4646 4848 5067
imp 1339 4606
imp 4606 1339
imp 5070 89
imp 5069 5071
* 270 399
+ 5073 1
= 5074 290
imp 5075 89
imp 1936 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 1932 5081
imp 5082 89
imp 2345 5083
imp 5084 89
imp 1853 1927
* 689 270
+ 5087 1
= 5088 868
imp 5089 89
imp 3249 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 1858 5095
imp 5096 89
imp 5086 5097
imp 5098 89
* 689 5
+ 5100 1
= 5101 868
imp 5102 89
all 5103
imp 5104 89
imp 2030 5105
imp 5105 2030
imp 5107 89
imp 5106 5108
imp 5109 89
imp 5099 5110
imp 1858 5111
* 290 17
+ 5113 1
= 5114 1292
imp 5115 89
imp 3357 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 2523 5121
imp 5122 89
imp 2519 5123
imp 5124 89
* 290 5
+ 5126 1
= 5127 1292
imp 5128 89
all 5129
imp 5130 89
imp 204 5131
imp 5131 204
imp 5133 89
imp 5132 5134
imp 5135 89
imp 5125 5136
imp 2523 5137
all 5138
= 1544 1959
imp 5140 89
imp 1543 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 664 5146
imp 5147 89
imp 1539 5148
imp 5149 89
= 1605 1959
imp 5151 89
all 5152
imp 5153 89
imp 204 5154
imp 5154 204
imp 5156 89
imp 5155 5157
imp 5158 89
imp 5150 5159
imp 664 5160
all 5161
all 5162
spec 1619 689 2166
spec 5163 399 5164
spec 5139 127 5165
spec 5112 1 5166
imp 5000 379
imp 4777 379
all 5169
spec 1264 290 2166
imp 2617 379
imp 2312 5172
imp 108 379
imp 247 5174
all 5175
spec 125 51 2166
spec 5176 237 5177
spec 5173 290 5178
spec 102 51 2166
mp 2312 5179 5180
mp 3445 5181 2166
mp 3417 5171 5182
spec 5170 270 5183
spec 5168 399 5184
mp 4966 5185 2166
mp 1932 5167 5186
mp 5085 5187 2166
mp 5069 2166 2166
intro 5189
intro 5190
mp 5072 5188 5191
intro 5192
dne 5193
= 128 127
imp 5195 89
all 5196
imp 5197 89
imp 3439 1290
= 2031 1293
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 2030 5204
imp 5205 89
imp 5206 89
imp 4862 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 1269 5212
imp 3445 5213
imp 5214 89
imp 1772 5215
imp 5216 89
imp 5217 89
imp 5199 5218
imp 5219 89
imp 3566 1771
imp 1720 3588
all 5222
all 5223
imp 5224 2361
imp 5225 89
imp 5226 89
imp 269 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
= 1742 1960
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 2376 5240
imp 5241 89
imp 5242 89
imp 5235 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 1932 5248
imp 3571 5249
imp 5250 89
imp 2345 5251
imp 5252 89
imp 5253 89
imp 5221 5254
imp 5255 89
= 1283 399
imp 5257 89
all 5258
imp 5259 89
imp 4862 2030
imp 5260 5261
imp 5256 5262
imp 1932 5263
imp 3700 1927
imp 4936 3722
all 5266
all 5267
= 315 4941
imp 5269 89
all 5270
imp 5271 89
+ 4946 112
= 17 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
imp 5280 89
imp 5268 5281
imp 5282 89
imp 5283 89
imp 269 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
= 1877 1722
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 1876 5297
imp 5298 89
imp 5299 89
imp 5292 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 1858 5305
imp 3705 5306
imp 5307 89
imp 5086 5308
imp 5309 89
imp 5310 89
imp 5265 5311
imp 5312 89
imp 4777 2376
imp 1909 5314
imp 5313 5315
imp 1858 5316
all 5317
= 2529 1801
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 2527 5323
imp 5324 89
imp 5325 89
imp 4259 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 2523 5331
imp 4228 5332
imp 5333 89
imp 4647 5334
imp 5335 89
imp 5336 89
imp 4224 5337
imp 5338 89
imp 4815 1876
imp 219 5340
imp 5339 5341
imp 2523 5342
all 5343
all 5344
imp 4835 543
imp 219 5346
imp 4406 5347
imp 539 5348
all 5349
all 5350
all 5351
spec 1645 290 2166
spec 5352 127 5353
spec 5345 112 5354
spec 5318 112 5355
spec 5264 1 5356
= 0 127
imp 5358 89
= 2 399
imp 5360 89
all 5361
imp 5362 89
spec 2761 127 2762
spec 97 127 2166
mp 5363 5364 5365
imp 1652 1290
= 243 1293
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 1634 5372
imp 5373 89
imp 5374 89
imp 4862 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 1661 5380
imp 3445 5381
imp 5382 89
imp 5367 5383
imp 5384 89
imp 5385 89
imp 5199 5386
imp 5387 89
imp 3566 191
= 243 1960
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 1634 5394
imp 5395 89
imp 5396 89
imp 4777 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 1661 5402
imp 3571 5403
imp 5404 89
imp 1653 5405
imp 5406 89
imp 5407 89
imp 5389 5408
imp 5409 89
imp 5410 191
spec 1685 290 2166
spec 5411 112 5412
= 169 1960
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 204 5418
imp 5419 89
imp 5420 89
imp 5235 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 379 5426
imp 3571 5427
imp 5428 89
imp 3004 5429
imp 5430 89
imp 5431 89
imp 5221 5432
imp 5433 89
subst 5434 127 0 2166 2166
mp 5388 5413 5435
mp 1290 2166 5436
intro 5437
subst 191 0 127 2166 3082
mp 1771 5438 5439
intro 5440
mp 5359 5366 5441
mp 1269 5357 5442
mp 5220 5443 2166
spec 92 112 2166
mp 5198 5444 5445
mp 1830 5446 2166
mp 1339 5194 5447
mp 4606 5068 5448
mp 4512 4600 5449
mp 3198 2166 5450
intro 5451
gen 5452
mp 4487 4506 5453
intro 5454
dne 5455
mp 121 2166 5456
intro 5457
refl 17
law 5459
subst 1468 17 0 2166 5460
spec 97 1 2166
subst 204 0 17 5461 5462
mp 121 2166 5463
intro 5464
mp 4485 5458 5465
intro 5466
dne 5467
mp 121 4484 5468
imp 3883 89
all 5470
spec 4504 1 4505
= 113 399
imp 5473 89
all 5474
imp 5475 89
imp 2030 5476
imp 3512 5477
imp 5256 5478
imp 3571 5479
imp 2376 1909
imp 4777 5481
imp 5313 5482
imp 3705 5483
all 5484
imp 1876 219
imp 4815 5486
imp 5339 5487
imp 4228 5488
all 5489
all 5490
spec 4841 127 4842
spec 5491 112 5492
spec 5485 5 5493
spec 5480 1 5494
mp 3445 5495 2166
mp 5220 5496 2166
mp 3883 5497 2166
mp 5070 2166 2166
intro 5499
intro 5500
mp 5072 5188 5501
intro 5502
dne 5503
= 4617 1060
imp 5505 89
all 5506
imp 5507 89
+ 1065 4615
= 17 5509
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
imp 5508 5514
imp 5515 89
imp 5516 89
imp 1861 5517
imp 5518 89
imp 5519 89
imp 269 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
= 113 112
imp 5529 89
all 5530
imp 5531 89
imp 3476 2527
imp 5198 5533
imp 4689 5534
imp 3417 5535
imp 4777 3643
imp 4781 5537
imp 4763 5538
imp 3544 5539
all 5540
imp 4815 4164
imp 219 5542
imp 4801 5543
imp 3678 5544
all 5545
all 5546
spec 5352 689 5353
spec 5547 17 5548
spec 5541 17 5549
spec 5536 4737 5550
= 0 689
imp 5552 89
= 2 290
imp 5554 89
all 5555
imp 5556 89
spec 2761 689 2762
spec 97 689 2166
mp 5557 5558 5559
subst 191 0 689 2166 3082
mp 2518 2166 5561
intro 5562
mp 5553 5560 5563
mp 2523 5551 5564
mp 4660 5565 2166
spec 92 17 2166
mp 5532 5566 5567
imp 682 3462
all 5569
all 5570
* 868 127
s 5572
+ 5573 1
* 314 5
s 5575
= 5574 5576
imp 5577 89
all 5578
imp 5579 89
* 1 5576
+ 5581 5572
= 17 5582
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
imp 5580 5587
imp 5588 89
imp 5589 89
imp 5571 5590
imp 5591 89
imp 5592 89
imp 269 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
mp 4519 2166 2166
intro 5602
intro 5603
mp 4526 2166 5604
intro 5605
dne 5606
imp 4523 89
imp 800 89
imp 5609 543
spec 206 17 2166
spec 5610 270 5611
mp 4524 2166 2166
intro 5613
intro 5614
mp 4526 2166 5615
intro 5616
dne 5617
mp 4523 5618 2166
mp 253 2166 5619
intro 5620
mp 5608 5612 5621
mp 4516 5607 5622
+ 1721 689
= 169 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 3462
all 5629
all 5630
+ 1292 399
s 5632
* 5633 5
s 5634
= 4865 5635
imp 5636 89
all 5637
imp 5638 89
* 1 5635
+ 5640 4863
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5639 5646
imp 5647 89
imp 5648 89
imp 5631 5649
imp 5650 89
imp 5651 89
imp 269 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 3512 5660
spec 4932 5 5064
spec 5661 1 5662
mp 3883 5663 2166
subst 5601 4517 17 5623 5664
mp 5528 5568 5665
mp 4606 5504 5666
mp 1339 5498 5667
mp 3193 2166 5668
intro 5669
gen 5670
mp 5471 5472 5671
intro 5672
dne 5673
mp 347 2166 5674
intro 5675
= 1 5
refl 1
law 5678
subst 5677 1 0 2166 5679
spec 97 17 2166
subst 543 0 1 5680 5681
mp 347 2166 5682
intro 5683
mp 192 5676 5684
intro 5685
dne 5686
mp 347 5469 5687
intro 5688
= 3435 5
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5694 3357
spec 235 689 2166
spec 5695 51 5696
mp 4479 5697 2166
mp 1799 5689 5698
mp 1527 2166 5699
intro 5700
mp 1910 2166 2166
intro 5702
intro 5703
mp 1912 2166 5704
intro 5705
dne 5706
imp 1652 253
= 243 1128
imp 5709 89
all 5710
imp 5711 89
imp 5712 89
imp 1634 5713
imp 5714 89
imp 5715 89
imp 1872 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 1661 5721
imp 1799 5722
imp 5723 89
imp 5708 5724
imp 5725 89
imp 5726 89
imp 1852 5727
imp 5728 89
imp 3439 191
imp 4501 5375
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 1661 5735
imp 3445 5736
imp 5737 89
imp 1653 5738
imp 5739 89
imp 5740 89
imp 5730 5741
imp 5742 89
imp 5743 191
spec 1685 689 2166
spec 5744 5 5745
= 169 1293
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 204 5751
imp 5752 89
imp 5753 89
imp 3476 5754
imp 5755 89
imp 5756 89
all 5757
imp 5758 89
imp 379 5759
imp 3445 5760
imp 5761 89
imp 3121 5762
imp 5763 89
imp 5764 89
imp 3440 5765
imp 5766 89
subst 5767 270 0 2166 2166
mp 5729 5746 5768
subst 1487 5 0 5769 3812
spec 97 399 2166
subst 2376 0 5 5770 5771
mp 1909 5707 5772
subst 5677 1 0 5773 5679
imp 1652 1288
imp 1830 5716
imp 5776 89
imp 5777 89
all 5778
imp 5779 89
imp 1661 5780
imp 1799 5781
imp 5782 89
imp 5775 5783
imp 5784 89
imp 5785 89
imp 1795 5786
imp 5787 89
spec 5744 17 5745
imp 191 1290
imp 4862 5754
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 379 5795
imp 3445 5796
imp 5797 89
imp 5790 5798
imp 5799 89
imp 5800 89
imp 5199 5801
imp 5802 89
= 1778 0
imp 5804 89
imp 1776 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 1269 5810
imp 5811 89
imp 1772 5812
imp 5813 89
= 4602 0
imp 5815 89
imp 1936 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 1932 5821
imp 5822 89
imp 3834 5823
imp 5824 89
imp 5825 191
spec 1715 127 2166
spec 5826 112 5827
= 5074 5
imp 5829 89
imp 1936 5830
imp 5831 89
imp 5832 89
all 5833
imp 5834 89
imp 1932 5835
imp 5836 89
imp 2345 5837
imp 5838 89
subst 5839 270 0 2166 2166
mp 5814 5828 5840
subst 5803 112 0 5841 2166
mp 5788 5789 5842
subst 3158 0 1 5774 5843
mp 1527 2166 5844
intro 5845
mp 4480 5701 5846
intro 5847
dne 5848
mp 1527 2166 5849
intro 5850
imp 2518 191
imp 4501 3520
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 2523 5857
imp 3445 5858
imp 5859 89
imp 5852 5860
imp 5861 89
imp 5862 89
imp 5730 5863
imp 5864 89
imp 5865 191
imp 3439 5866
= 315 1960
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 347 5872
imp 5873 89
imp 5874 89
imp 4777 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 247 5880
imp 3571 5881
imp 5882 89
imp 254 5883
imp 5884 89
imp 5885 89
imp 5389 5886
imp 5887 89
imp 5888 191
imp 3566 5889
all 5890
spec 1640 689 2166
spec 5891 270 5892
spec 5867 5 5893
mp 1794 5894 2166
mp 1898 5895 2166
subst 1487 5 0 5896 3812
subst 2376 0 5 5897 5771
mp 1909 5707 5898
subst 5677 1 0 5899 5679
imp 1771 191
imp 4501 5207
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 1269 5906
imp 3445 5907
imp 5908 89
imp 5901 5909
imp 5910 89
imp 5911 89
imp 5730 5912
imp 5913 89
imp 5914 191
imp 3439 5915
spec 5891 112 5892
spec 5916 17 5917
mp 1794 5918 2166
mp 1851 5919 2166
subst 3158 0 1 5900 5920
mp 1527 2166 5921
intro 5922
mp 4479 5851 5923
intro 5924
dne 5925
intro 5926
intro 5927
intro 5928
intro 5929
intro 5930
gen 5931
gen 5932
gen 5933
gen 5934
gen 5935
gen 5936
gen 5937
gen 5938
mp 1926 4478 5939
intro 5940
imp 253 1652
* 17 0
+ 5943 1
= 5944 0
imp 5945 89
imp 594 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 247 5951
imp 5952 89
imp 5942 5953
imp 5954 89
= 1544 0
imp 5956 89
imp 1543 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 664 5962
imp 5963 89
imp 1539 5964
imp 5965 89
= 1605 0
imp 5967 89
imp 1543 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 664 5973
imp 5974 89
imp 1687 5975
imp 5976 89
imp 5977 104
imp 5966 5978
= 147 0
imp 5980 89
imp 1519 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 539 5986
imp 5987 89
imp 2085 5988
imp 5989 89
= 1521 0
imp 5991 89
imp 1519 5992
imp 5993 89
imp 5994 89
all 5995
imp 5996 89
imp 539 5997
imp 5998 89
imp 2479 5999
imp 6000 89
imp 6001 104
imp 5990 6002
all 6003
all 5979
all 6005
spec 1701 0 2166
spec 6006 5 6007
spec 6004 1 6008
spec 5979 0 6009
mp 1713 6010 2166
intro 3082
mp 5942 2166 6012
* 5 0
+ 6014 0
= 6015 0
imp 6016 89
imp 247 6017
imp 6018 89
spec 5949 0 2166
mp 247 2166 2166
+ 5943 0
= 6022 1
+ 0 0
add0 0
law 6025
= 6022 2170
mul0 5
law 6028
refl 6015
law 6030
subst 6027 6014 0 6029 6031
subst 6023 6024 0 6026 6032
mp 6016 6021 6033
intro 6034
mp 6019 6020 6035
intro 6036
intro 6037
mp 5952 6013 6038
intro 6039
mp 5955 6011 6040
intro 6041
gen 6042
gen 6043
mp 1716 5941 6044
intro 6045
mp 1552 2166 2166
intro 6047
intro 6048
mp 1554 2166 6049
intro 6050
dne 6051
= 0 17
imp 6053 89
= 2 112
imp 6055 89
all 6056
imp 6057 89
spec 2761 17 2762
mp 6058 6059 5681
subst 191 0 17 2166 3082
mp 1288 2166 6061
intro 6062
mp 6054 6060 6063
mp 664 6052 6064
= 147 399
imp 6066 89
imp 1519 6067
imp 6068 89
imp 6069 89
all 6070
imp 6071 89
imp 539 6072
imp 6073 89
imp 2085 6074
mp 6073 2166 2166
intro 6076
intro 6077
mp 6075 2166 6078
intro 6079
dne 6080
= 0 112
imp 6082 89
= 2 127
imp 6084 89
all 6085
imp 6086 89
spec 2761 112 2762
spec 97 112 2166
mp 6087 6088 6089
subst 191 0 112 2166 3082
mp 1290 2166 6091
intro 6092
mp 6083 6090 6093
mp 539 6081 6094
= 112 17
imp 6096 187
+ 1510 5
= 6098 399
imp 6099 89
imp 682 6100
imp 6101 89
= 315 270
imp 6103 89
all 6104
imp 6105 89
+ 1777 17
= 6107 270
imp 6108 89
imp 6106 6109
imp 6110 89
= 2072 270
imp 6112 89
imp 1776 6113
imp 6114 89
= 127 112
imp 6116 1528
imp 6117 89
imp 6115 6118
imp 6111 6119
= 728 689
imp 6121 89
all 6122
imp 6123 89
+ 5073 112
= 6125 689
imp 6126 89
imp 6124 6127
imp 6128 89
= 4602 689
imp 6130 89
imp 1936 6131
imp 6132 89
= 399 5
imp 3158 89
imp 6134 6135
imp 6136 89
imp 6133 6137
imp 6129 6138
all 6139
= 315 290
imp 6141 89
all 6142
imp 6143 89
+ 5087 17
= 6145 290
imp 6146 89
imp 6144 6147
imp 6148 89
= 5101 290
imp 6150 89
imp 3249 6151
imp 6152 89
= 270 5
imp 6154 1528
imp 6155 89
imp 6153 6156
imp 6149 6157
all 6158
all 6159
= 315 868
imp 6161 89
all 6162
imp 6163 89
+ 4615 17
= 6165 868
imp 6166 89
imp 6164 6167
imp 6168 89
= 5127 868
imp 6170 89
imp 3357 6171
imp 6172 89
imp 6173 1530
imp 6169 6174
all 6175
all 6176
all 6177
= 1511 1292
imp 6179 89
imp 1509 6180
imp 6181 89
= 1521 1292
imp 6183 89
imp 1519 6184
imp 6185 89
imp 6186 1530
imp 6182 6187
all 6188
all 6189
all 6190
all 6191
spec 1537 399 2166
spec 6192 127 6193
spec 6178 112 6194
spec 6160 5 6195
spec 6140 17 6196
spec 6120 1 6197
mp 6102 6198 2166
mp 6069 6199 2166
mp 6096 2166 2166
intro 6201
intro 6202
mp 6097 6200 6203
intro 6204
dne 6205
intro 6206
mp 6066 2166 2166
intro 6208
intro 6209
mp 6068 2166 6210
intro 6211
dne 6212
mp 6066 6207 6213
intro 6214
mp 1519 2166 2166
intro 6216
intro 6217
mp 6068 2166 6218
intro 6219
dne 6220
mp 1519 6215 6221
intro 6222
mp 6069 6223 2166
mp 6096 2166 6224
intro 6225
gen 6226
mp 6071 6095 6227
intro 6228
dne 6229
intro 6230
mp 1545 2166 2166
intro 6232
intro 6233
mp 1547 2166 6234
intro 6235
dne 6236
mp 1545 6231 6237
intro 6238
mp 1543 2166 2166
intro 6240
intro 6241
mp 1547 2166 6242
intro 6243
dne 6244
mp 1543 6239 6245
intro 6246
mp 1548 6247 2166
mp 37 2166 6248
intro 6249
gen 6250
mp 1550 6065 6251
intro 6252
dne 6253
mp 104 2166 6254
intro 6255
mp 1687 2166 2166
intro 6257
intro 6258
mp 1695 2166 6259
intro 6260
dne 6261
mp 1288 6262 2166
subst 5677 1 0 6263 5679
mp 1539 2166 2166
intro 6265
intro 6266
mp 1554 2166 6267
intro 6268
dne 6269
mp 1288 6270 2166
subst 1527 0 1 6264 6271
mp 104 2166 6272
intro 6273
mp 4485 6256 6274
intro 6275
dne 6276
intro 6277
intro 6278
gen 6279
gen 6280
gen 6281
gen 6282
mp 1702 6046 6283
intro 6284
mp 1680 2166 2166
intro 6286
intro 6287
mp 1682 2166 6288
intro 6289
dne 6290
mp 1653 2166 2166
intro 6292
intro 6293
mp 1679 6291 6294
intro 6295
dne 6296
mp 1652 6297 3082
intro 6298
gen 6299
gen 6300
mp 1686 6285 6301
intro 6302
imp 1287 89
imp 1953 1290
imp 2255 1975
all 6306
all 6307
imp 6308 2274
imp 6309 89
imp 6310 89
imp 269 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
all 6317
imp 6318 89
imp 6319 2039
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 1269 6324
imp 1958 6325
imp 6326 89
imp 1772 6327
imp 6328 89
imp 6329 89
imp 6305 6330
imp 6331 89
imp 2099 1339
imp 1424 6333
imp 6332 6334
imp 1269 6335
imp 1958 6336
imp 3267 1771
imp 1740 2361
imp 6339 89
imp 6340 89
imp 269 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 3326
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 1932 6354
imp 2428 6355
imp 6356 89
imp 2345 6357
imp 6358 89
imp 6359 89
imp 6338 6360
imp 6361 89
imp 274 1975
all 6363
all 6364
imp 6365 332
imp 6366 89
imp 6367 89
imp 269 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
imp 6376 2030
imp 4781 6377
imp 6362 6378
imp 1932 6379
imp 2428 6380
all 6381
imp 1830 1885
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 1858 6387
imp 1799 6388
imp 6389 89
imp 3441 6390
imp 6391 89
imp 6392 89
imp 1795 6393
imp 6394 89
imp 3848 2376
imp 219 6396
imp 6395 6397
imp 1858 6398
imp 1799 6399
all 6400
all 6401
= 1340 1293
imp 6403 89
all 6404
imp 6405 89
imp 6406 89
imp 1339 6407
imp 6408 89
imp 6409 89
imp 3476 6410
imp 6411 89
imp 6412 89
all 6413
imp 6414 89
imp 539 6415
imp 3445 6416
imp 6417 89
imp 1291 6418
imp 6419 89
imp 6420 89
imp 3440 6421
imp 6422 89
imp 3883 543
imp 219 6424
imp 6423 6425
imp 539 6426
imp 3445 6427
all 6428
all 6429
all 6430
spec 1629 127 2166
spec 6431 112 6432
spec 6402 17 6433
spec 6382 5 6434
spec 6337 1 6435
= 1899 5
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6441 1776
spec 235 127 2166
spec 6442 51 6443
mp 6304 6444 2166
mp 1282 6436 6445
mp 539 6446 2166
mp 1361 6447 2166
mp 219 6448 2166
mp 1157 6449 2166
mp 543 2166 6450
intro 6451
imp 398 1143
all 6453
all 6454
imp 6455 1012
imp 6456 89
imp 6457 89
imp 269 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 398 1308
all 6467
all 6468
imp 6469 1012
imp 6470 89
imp 6471 89
imp 269 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 6480 1024
spec 1026 127 2166
spec 6481 1 6482
imp 682 1308
all 6484
all 6485
= 728 5576
imp 6487 89
all 6488
imp 6489 89
+ 5581 127
= 17 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6490 6496
imp 6497 89
imp 6498 89
imp 6486 6499
imp 6500 89
imp 6501 89
imp 269 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
= 25 0
imp 6511 89
all 6512
imp 6513 89
spec 1635 5 2166
imp 1953 191
imp 6376 2039
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 1269 6521
imp 1958 6522
imp 6523 89
imp 5901 6524
imp 6525 89
imp 6526 89
imp 6516 6527
imp 6528 89
imp 6529 191
imp 1953 6530
= 315 291
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
imp 347 6536
imp 6537 89
imp 6538 89
imp 3848 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 247 6544
imp 2428 6545
imp 6546 89
imp 254 6547
imp 6548 89
imp 6549 89
imp 3833 6550
imp 6551 89
imp 6552 191
imp 3267 6553
all 6554
spec 1640 127 2166
spec 6555 112 6556
spec 6531 17 6557
mp 1287 6558 2166
mp 1361 6559 2166
subst 121 17 0 6560 2166
mp 6514 6515 6561
subst 6510 5 0 6562 2166
mp 6466 6483 6563
subst 5677 1 51 6564 5679
subst 1339 51 1 6565 2166
mp 543 2166 6566
intro 6567
mp 6304 6452 6568
intro 6569
dne 6570
intro 6571
intro 6572
intro 6573
intro 6574
gen 6575
gen 6576
gen 6577
gen 6578
gen 6579
mp 1646 6303 6580
intro 6581
mp 252 2166 2166
intro 6583
intro 6584
mp 368 2166 6585
intro 6586
dne 6587
mp 251 6588 2166
intro 6589
intro 6590
gen 6591
gen 6592
gen 6593
mp 1641 6582 6594
intro 6595
spec 214 1 2166
spec 213 0 6597
mp 1634 6598 2166
mp 97 6599 5462
intro 6600
gen 6601
mp 1636 6596 6602
intro 6603
imp 6529 6521
imp 1269 6605
imp 1958 6606
imp 6552 6544
imp 247 6608
imp 2428 6609
all 6610
spec 374 127 2166
spec 6611 112 6612
spec 6607 17 6613
mp 1282 6614 2166
mp 539 6615 2166
mp 1361 6616 2166
imp 108 800
imp 3198 6618
all 6619
spec 125 5 2166
spec 6620 1 6621
spec 123 127 6622
imp 2088 1110
imp 6624 89
imp 6625 89
imp 269 6626
imp 6627 89
imp 6628 89
all 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
= 128 399
imp 6635 89
all 6636
imp 6637 89
= 1340 1213
imp 6639 89
all 6640
imp 6641 89
+ 1218 399
= 17 6643
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
imp 6642 6648
imp 6649 89
imp 6650 89
imp 1978 6651
imp 6652 89
imp 6653 89
imp 269 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6319 121
imp 6662 6663
imp 6638 6664
imp 1858 6665
= 1283 270
imp 6667 89
all 6668
imp 6669 89
= 728 2260
imp 6671 89
all 6672
imp 6673 89
+ 2265 127
= 17 6675
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
imp 6674 6680
imp 6681 89
imp 6682 89
imp 3307 6683
imp 6684 89
imp 6685 89
imp 269 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6349 108
imp 6694 6695
imp 6670 6696
imp 2523 6697
all 6698
= 728 1745
imp 6700 89
all 6701
imp 6702 89
+ 1750 127
= 17 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6703 6709
imp 6710 89
imp 6711 89
imp 4039 6712
imp 6713 89
imp 6714 89
imp 269 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 1872 108
imp 6723 6724
imp 4583 6725
imp 3417 6726
all 6727
all 6728
imp 3465 1227
imp 6730 89
imp 6731 89
imp 269 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 3512 108
imp 6740 6741
imp 132 6742
imp 3544 6743
all 6744
all 6745
all 6746
spec 1277 399 2166
spec 6747 17 6748
spec 6729 112 6749
spec 6699 5 6750
spec 6666 1 6751
spec 5173 399 5178
mp 2312 6753 5180
mp 1958 6754 2166
mp 1932 6752 6755
mp 1424 6756 2166
mp 6634 6757 2166
mp 1335 6758 2166
mp 108 6623 6759
mp 1339 6760 2166
intro 6761
mp 1344 2166 2166
intro 6763
intro 6764
mp 1346 2166 6765
intro 6766
dne 6767
mp 1344 6762 6768
intro 6769
mp 1339 2166 2166
intro 6771
intro 6772
mp 1346 2166 6773
intro 6774
dne 6775
mp 1339 6770 6776
intro 6777
mp 1347 2166 2166
intro 6779
intro 6780
mp 1349 2166 6781
intro 6782
dne 6783
mp 1347 6778 6784
intro 6785
mp 1335 2166 2166
intro 6787
intro 6788
mp 1349 2166 6789
intro 6790
dne 6791
mp 1335 6786 6792
intro 6793
mp 1350 6794 2166
mp 4781 2166 6795
intro 6796
gen 6797
mp 1352 6617 6798
intro 6799
dne 6800
intro 6801
intro 6802
intro 6803
intro 6804
intro 6805
gen 6806
gen 6807
gen 6808
gen 6809
gen 6810
mp 1630 6604 6811
intro 6812
all 1546
imp 6814 89
= 1605 528
imp 6816 89
all 6817
imp 6818 89
= 147 1510
imp 6820 89
all 6821
imp 6822 89
+ 1510 1
= 6824 5
imp 6825 89
all 6826
imp 6827 89
= 147 5
imp 6829 89
all 6830
imp 6831 89
imp 6828 6832
imp 6823 6833
= 2072 17
imp 6835 89
all 6836
imp 6837 89
= 2072 5
imp 6839 89
all 6840
imp 6841 89
imp 108 6842
imp 6838 6843
all 6844
spec 125 70 2166
spec 6845 69 6846
spec 6834 112 6847
= 147 1520
imp 6849 89
all 6850
imp 6851 89
imp 108 6852
imp 5198 6853
* 399 17
+ 6855 1
* 399 5
= 6856 6857
imp 6858 89
all 6859
imp 6860 89
imp 108 6861
imp 5260 6862
all 6863
* 270 17
+ 6865 1
= 6866 148
imp 6867 89
all 6868
imp 6869 89
imp 108 6870
imp 4583 6871
all 6872
all 6873
spec 157 17 2166
spec 6874 17 6875
spec 6864 1 6876
spec 6854 5 6877
mp 5532 6878 5567
mp 204 6879 2166
mp 6819 6848 6880
imp 1525 89
all 6882
imp 6883 89
imp 539 6884
imp 6885 89
imp 2479 6886
imp 6887 89
all 1523
imp 6889 89
imp 6888 6890
= 1454 270
imp 6892 89
imp 594 6893
imp 6894 89
imp 6895 89
all 6896
imp 6897 89
imp 247 6898
imp 6899 89
imp 254 6900
imp 6901 89
all 6893
imp 6903 89
imp 6902 6904
all 6905
spec 1577 112 2166
spec 6906 17 6907
spec 6891 5 6908
mp 1555 6909 2166
mp 6815 6881 6910
intro 6911
mp 1610 2166 6912
= 728 127
imp 6914 89
all 6915
imp 6916 89
spec 181 112 2166
= 728 148
imp 6919 89
all 6920
imp 6921 89
= 1340 146
imp 6923 89
all 6924
imp 6925 89
= 1340 5
imp 6927 89
all 6928
imp 6929 89
imp 6832 6930
imp 6926 6931
= 2031 17
imp 6933 89
all 6934
imp 6935 89
= 2031 5
imp 6937 89
all 6938
imp 6939 89
imp 108 6940
imp 6936 6941
all 6942
spec 125 314 2166
spec 6943 70 6944
spec 6932 112 6945
* 112 168
+ 6947 1
= 6948 148
imp 6949 89
all 6950
imp 6951 89
= 728 6947
imp 6953 89
all 6954
imp 6955 89
* 127 314
= 1340 6957
imp 6958 89
all 6959
imp 6960 89
+ 6957 1
= 6962 5
imp 6963 89
all 6964
imp 6965 89
imp 6966 6930
imp 6961 6967
spec 6943 1595 6944
spec 6968 70 6969
* 127 6
= 1340 6971
imp 6972 89
all 6973
imp 6974 89
imp 6888 6975
imp 539 6976
= 2031 1595
imp 6978 89
all 6979
imp 6980 89
imp 6902 6981
imp 247 6982
all 6983
spec 1603 112 2166
spec 6984 17 6985
spec 6977 5 6986
mp 664 6987 2166
mp 1555 6988 2166
mp 6956 6970 6989
= 315 5
imp 6991 89
all 6992
imp 6993 89
= 6962 1520
imp 6995 89
all 6996
imp 6997 89
imp 6994 6998
imp 5198 6999
spec 6864 6 6876
spec 7000 1 7001
mp 5532 7002 5567
imp 204 89
spec 235 1 2166
spec 234 5 7005
mp 7004 7006 2166
mp 186 7003 7007
mp 6952 6990 7008
mp 6922 6946 7009
mp 1609 7010 2166
mp 6917 6918 7011
intro 7012
dne 7013
intro 7014
mp 1611 6913 7015
intro 7016
intro 7017
intro 7018
gen 7019
gen 7020
gen 7021
gen 7022
mp 1620 6813 7023
intro 7024
mp 1569 2166 2166
intro 7026
intro 7027
mp 1571 2166 7028
intro 7029
dne 7030
mp 247 7031 2166
+ 5 528
s 7033
+ 7034 1
= 7035 6947
imp 7036 89
all 7037
imp 7038 89
= 728 7034
imp 7040 89
all 7041
imp 7042 89
+ 17 1510
s 7044
= 1340 7045
imp 7046 89
all 7047
imp 7048 89
+ 7045 1
= 7050 5
imp 7051 89
all 7052
imp 7053 89
imp 7054 6930
imp 7049 7055
+ 1 69
s 7057
spec 6943 7058 6944
spec 7056 1595 7059
= 314 7058
= 316 1
imp 7062 6930
spec 110 314 2166
spec 7063 7058 7064
= 316 193
= 616 1
+ 1 2901
= 1 7033
= 7033 8
= 445 1086
spec 66 17 2166
spec 7071 5 7072
refl 7057
law 7074
subst 7070 69 2901 7073 7075
subst 7069 7057 7068 7076 7075
* 17 112
+ 7078 1
+ 1 7078
= 7079 7080
spec 15 2901 2166
spec 7081 1 7082
= 616 13
refl 1454
law 7085
subst 7084 69 2901 7073 7086
subst 7067 2902 7068 7083 7087
subst 7067 7068 7057 7077 7088
= 1 616
subst 7090 1454 112 2166 7086
subst 2161 1454 7057 7089 7091
refl 314
law 7093
subst 7066 112 7057 7092 7094
mp 7061 7065 7095
mp 7043 7060 7096
+ 112 528
+ 7098 1
= 7099 6947
imp 7100 89
all 7101
imp 7102 89
= 7035 7098
imp 7104 89
all 7105
imp 7106 89
+ 127 1510
= 7050 7108
imp 7109 89
all 7110
imp 7111 89
+ 7108 1
= 7113 5
imp 7114 89
all 7115
imp 7116 89
imp 7117 7054
imp 7112 7118
+ 112 1777
s 7120
+ 7121 1
= 7122 17
imp 7123 89
all 7124
imp 7125 89
= 7122 5
imp 7127 89
all 7128
imp 7129 89
imp 108 7130
imp 7126 7131
all 7132
+ 17 69
spec 125 7058 2166
spec 7133 7134 7135
spec 7119 1595 7136
= 1544 528
imp 7138 89
all 7139
imp 7140 89
= 169 127
imp 7142 89
all 7143
imp 7144 89
+ 127 5
= 7050 7146
imp 7147 89
all 7148
imp 7149 89
imp 6828 7150
imp 7145 7151
+ 112 17
s 7153
+ 7154 1
= 7155 646
imp 7156 89
all 7157
imp 7158 89
imp 108 7159
imp 1509 7160
all 7161
spec 1593 1 2166
spec 1592 17 7163
spec 7162 69 7164
spec 7152 69 7165
mp 594 7166 2166
spec 92 69 2166
mp 7141 7167 7168
mp 7107 7137 7169
= 7134 1595
= 7098 1
imp 7172 7117
spec 110 7134 2166
spec 7173 1595 7174
+ 2901 17
= 1 6947
= 6947 1
* 17 2672
+ 51 17
* 112 7180
= 7181 1
+ 17 2901
+ 1 112
= 113 7184
spec 15 17 2166
spec 7185 2901 7186
* 17 51
+ 7188 69
* 112 51
+ 7190 528
= 7191 1
= 7098 113
refl 7134
law 7194
subst 7193 69 2901 7073 7195
+ 1 528
= 7191 7197
spec 53 17 2166
refl 7189
law 7200
subst 7198 7188 17 7199 7201
subst 7192 7134 7183 7196 7202
* 112 243
+ 7190 445
= 7204 7205
* 127 8
* 127 1
+ 1520 7208
= 7207 7209
all 7210
spec 74 17 2166
spec 7211 51 7212
spec 7206 5 7213
subst 7182 7189 7183 7203 7214
subst 7182 7183 7176 7187 7215
= 6947 445
= 168 1
= 3210 1
+ 17 0
s 7220
= 7221 193
add0 5
law 7223
refl 2173
law 7225
subst 7222 2172 5 7224 7226
addS 5 0
law 7228
subst 7219 2173 6 7227 7229
subst 3211 2162 6 7230 3216
subst 7218 2162 2672 3214 7231
refl 1595
law 7233
subst 7217 6 2672 7232 7234
subst 7178 7179 7176 7216 7235
subst 7177 1595 7176 7236 7234
subst 7172 7183 7176 7187 7196
subst 7172 7176 1595 7237 7238
mp 7171 7175 7239
mp 7103 7170 7240
mp 7039 7097 7241
intro 7242
mp 1455 2166 2166
intro 7244
intro 7245
mp 1457 2166 7246
intro 7247
dne 7248
mp 1455 7243 7249
intro 7250
mp 594 2166 2166
intro 7252
intro 7253
mp 1457 2166 7254
intro 7255
dne 7256
mp 594 7251 7257
intro 7258
mp 1458 7259 2166
mp 6956 2166 7260
intro 7261
gen 7262
mp 1460 7032 7263
intro 7264
dne 7265
intro 7266
intro 7267
gen 7268
gen 7269
gen 7270
mp 1604 7025 7271
intro 7272
+ 316 17
+ 7274 1
= 7275 135
imp 7276 89
all 7277
imp 7278 89
= 1584 7274
imp 7280 89
all 7281
imp 7282 89
+ 399 112
s 7284
+ 7285 1
+ 729 112
= 7286 7287
imp 7288 89
all 7289
imp 7290 89
+ 7287 1
= 7292 5
imp 7293 89
all 7294
imp 7295 89
= 7286 5
imp 7297 89
all 7298
imp 7299 89
imp 7296 7300
imp 7291 7301
+ 1170 1
= 7303 17
imp 7304 89
all 7305
imp 7306 89
= 7303 5
imp 7308 89
all 7309
imp 7310 89
imp 108 7311
imp 7307 7312
all 7313
+ 314 5
s 135
spec 125 7316 2166
spec 7314 7315 7317
spec 7302 25 7318
= 7316 7315
= 1583 1
imp 7321 7300
spec 110 7316 2166
spec 7322 7315 7323
= 1 7274
s 128
= 728 7326
spec 11 112 2166
spec 7327 5 7328
refl 7315
law 7330
subst 7325 7315 7316 7329 7331
mp 7320 7324 7332
mp 7283 7319 7333
= 1340 127
imp 7335 89
all 7336
imp 7337 89
= 7292 7146
imp 7339 89
all 7340
imp 7341 89
imp 121 7342
imp 7338 7343
= 2031 399
imp 7345 89
all 7346
imp 7347 89
+ 933 17
+ 7349 1
= 7350 646
imp 7351 89
all 7352
imp 7353 89
imp 108 7354
imp 7348 7355
all 7356
= 1742 112
imp 7358 89
all 7359
imp 7360 89
+ 1741 17
+ 7362 1
= 7363 135
imp 7364 89
all 7365
imp 7366 89
imp 108 7367
imp 7361 7368
all 7369
all 7370
spec 144 314 2166
spec 7371 17 7372
spec 7357 5 7373
spec 7344 1 7374
mp 1582 7375 2166
mp 108 7376 2166
mp 7279 7334 7377
intro 7378
intro 7379
gen 7380
gen 7381
gen 7382
gen 7383
mp 1594 7273 7384
intro 7385
imp 1481 89
all 7387
= 1 127
imp 253 7389
= 1489 399
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 233 7395
imp 7396 89
imp 247 7397
imp 7398 89
imp 7390 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
spec 1504 17 2166
spec 7404 5 7405
spec 1546 1 2166
= 6824 399
imp 7408 89
imp 1519 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
imp 539 7414
imp 7415 89
imp 1291 7416
imp 7417 89
imp 1290 7389
+ 7208 5
= 7420 399
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 1543 7425
imp 7426 89
imp 539 7427
imp 7428 89
imp 7419 7429
imp 7430 89
imp 7431 1545
imp 7418 7432
= 6856 270
imp 7434 89
imp 1776 7435
imp 7436 89
imp 7437 89
all 7438
imp 7439 89
imp 1269 7440
imp 7441 89
imp 2012 7442
imp 7443 89
= 1 399
imp 1771 7445
+ 4737 5
= 7447 270
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
imp 1519 7452
imp 7453 89
imp 1269 7454
imp 7455 89
imp 7446 7456
imp 7457 89
imp 7458 1522
imp 7444 7459
all 7460
= 1544 689
imp 7462 89
imp 1543 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 664 7468
imp 7469 89
imp 1539 7470
imp 7471 89
= 1 270
imp 1288 7473
= 1470 689
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 594 7479
imp 7480 89
imp 664 7481
imp 7482 89
imp 7474 7483
imp 7484 89
imp 7485 6892
imp 7472 7486
all 7487
all 7488
spec 1567 112 2166
spec 7489 17 7490
spec 7461 5 7491
spec 7433 1 7492
mp 1555 7493 2166
mp 1481 7494 2166
mp 1455 7407 7495
intro 7496
mp 6815 2166 7497
intro 7498
gen 7499
mp 7388 7406 7500
intro 7501
dne 7502
intro 7503
gen 7504
gen 7505
gen 7506
mp 1578 7386 7507
intro 7508
imp 7431 1548
imp 7418 7510
imp 539 7511
imp 7458 1525
imp 7444 7513
imp 1269 7514
all 7515
imp 7485 6895
imp 7472 7517
imp 664 7518
all 7519
all 7520
spec 1561 112 2166
spec 7521 17 7522
spec 7516 5 7523
spec 7512 1 7524
mp 664 7525 6064
mp 1555 7526 2166
mp 1481 7527 2166
mp 1457 7528 7246
intro 7529
dne 7530
mp 1455 2166 7531
intro 7532
mp 1469 2166 2166
intro 7534
intro 7535
mp 1480 2166 7536
intro 7537
dne 7538
mp 1288 7539 2166
spec 3 1 2166
= 528 1
* 0 5
spec 49 5 2166
* 1 17
= 528 7545
refl 69
law 7547
subst 7546 17 0 2166 7548
subst 7542 7543 0 7544 7549
subst 7084 69 0 7550 7086
subst 7067 2 1 7541 7551
subst 7067 1 112 7540 7552
mp 1455 2166 7553
intro 7554
mp 4485 7533 7555
intro 7556
dne 7557
intro 7558
intro 7559
gen 7560
gen 7561
gen 7562
gen 7563
mp 1568 7509 7564
intro 7565
mp 664 6052 2166
= 616 127
imp 7568 89
imp 7145 7569
imp 7570 89
+ 7208 17
= 7572 399
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 7145 7577
imp 7578 89
imp 1509 7574
imp 7580 89
= 1778 270
imp 7582 89
imp 1776 7583
imp 7584 89
= 5 17
imp 7586 89
imp 3158 7587
+ 6857 1
= 7589 270
imp 7590 89
imp 1776 7591
imp 7592 89
= 127 5
imp 7594 1528
imp 7595 89
imp 7593 7596
imp 6111 7597
spec 6140 1 6196
spec 7598 17 7599
mp 6102 7600 2166
mp 7581 7601 2166
mp 7586 2166 2166
intro 7603
intro 7604
mp 7588 7602 7605
intro 7606
dne 7607
subst 7585 5 17 7608 2166
intro 7609
mp 1509 2166 2166
mp 7573 7611 2166
intro 7612
mp 7581 7610 7613
mp 1515 2166 7614
intro 7615
gen 7616
mp 7575 2166 7617
intro 7618
dne 7619
intro 7620
mp 7576 2166 2166
intro 7622
intro 7623
mp 7578 2166 7624
intro 7625
dne 7626
mp 7576 7621 7627
intro 7628
mp 7145 2166 2166
intro 7630
intro 7631
mp 7578 2166 7632
intro 7633
dne 7634
mp 7145 7629 7635
intro 7636
= 5 127
imp 1290 7638
imp 539 7579
imp 7640 89
imp 7639 7641
mp 7640 2166 2166
intro 7643
intro 7644
mp 7642 2166 7645
intro 7646
dne 7647
mp 539 7648 2166
mp 7579 7637 7649
intro 7650
mp 1545 7651 6237
intro 7652
mp 1543 7653 6245
intro 7654
mp 1548 7655 2166
mp 7571 2166 7656
intro 7657
gen 7658
mp 1550 7567 7659
intro 7660
dne 7661
intro 7662
intro 7663
intro 7664
gen 7665
gen 7666
gen 7667
gen 7668
mp 1562 7566 7669
intro 7670
= 399 193
imp 7672 89
all 7673
spec 517 127 2166
= 243 314
imp 7676 89
all 7677
imp 7678 89
= 243 316
imp 7680 89
all 7681
imp 7682 89
imp 1369 379
imp 7683 7684
spec 5176 168 5177
spec 7685 127 7686
imp 97 435
spec 175 0 2166
spec 7688 17 7689
mp 6058 7690 5681
mp 7679 7687 7691
intro 7611
intro 7693
mp 1514 2166 7694
intro 7695
dne 7696
mp 1509 7692 7697
mp 1269 7675 7698
= 127 17
imp 1526 89
imp 7700 7701
imp 7702 89
= 728 6
imp 7704 89
all 7705
imp 7706 89
* 193 127
+ 7708 112
= 7709 270
imp 7710 89
imp 7707 7711
imp 7712 89
* 193 17
+ 7714 5
= 7715 270
imp 7716 89
imp 173 7717
imp 7718 89
= 1283 112
imp 7720 89
all 7721
imp 7722 89
imp 2030 3065
imp 6440 7724
spec 214 127 2166
spec 7725 17 7726
= 315 168
imp 7728 89
all 7729
imp 7730 89
* 6 112
+ 7732 17
= 7733 689
+ 58 127
= 7735 689
imp 7736 543
imp 7734 7737
imp 7731 7738
= 728 314
imp 7740 89
all 7741
imp 7742 89
* 168 5
+ 7744 112
= 7745 290
* 168 1
+ 7747 399
= 7748 290
imp 7749 204
imp 7746 7750
imp 7743 7751
all 7752
= 1340 316
imp 7754 89
all 7755
imp 7756 89
+ 5575 127
= 7758 868
= 752 868
imp 7760 204
imp 7759 7761
imp 7757 7762
all 7763
all 7764
= 734 1292
= 737 1292
imp 7767 204
imp 7766 7768
imp 733 7769
all 7770
all 7771
all 7772
= 734 1959
= 737 1959
imp 7775 204
imp 7774 7776
imp 733 7777
all 7778
all 7779
all 7780
all 7781
spec 746 270 2166
spec 7782 1 7783
spec 7773 5 7784
spec 7765 112 7785
spec 7753 17 7786
spec 7739 127 7787
mp 173 7788 2166
mp 7716 7789 2166
mp 7710 7790 2166
mp 7723 7727 7791
= 1340 168
imp 7793 89
all 7794
imp 7795 89
* 6 399
+ 7797 127
= 7798 689
+ 58 17
= 7800 689
imp 7801 2030
imp 7799 7802
imp 7796 7803
= 2031 314
imp 7805 89
all 7806
imp 7807 89
+ 7744 399
= 7809 290
+ 7747 112
= 7811 290
imp 7812 204
imp 7810 7813
imp 7808 7814
all 7815
= 1742 316
imp 7817 89
all 7818
imp 7819 89
+ 5575 270
= 7821 868
imp 7822 7761
imp 7820 7823
all 7824
all 7825
spec 7773 112 7784
spec 7826 5 7827
spec 7816 127 7828
spec 7804 17 7829
mp 7707 7830 2166
mp 7710 7831 2166
mp 7716 7832 2166
mp 5476 7792 7833
mp 7700 2166 7834
+ 7708 5
= 7709 7836
+ 1 127
= 7838 42
imp 7839 7700
+ 1 399
= 7841 13
imp 7842 6134
all 7843
spec 46 112 2166
spec 7844 5 7845
spec 7840 7708 7846
= 7798 1
= 689 1
= 7733 7800
refl 127
law 7851
subst 7445 127 17 7834 7852
refl 7715
law 7854
subst 7850 17 127 7853 7855
= 1 7733
subst 7857 7715 270 2166 7855
subst 7849 7715 7836 7856 7858
subst 7848 270 7836 7859 2166
mp 7837 7847 7860
mp 1526 7835 7861
intro 7862
intro 7863
mp 7716 2166 2166
intro 7865
intro 7866
mp 7718 2166 7867
intro 7868
dne 7869
mp 7716 7864 7870
intro 7871
mp 173 2166 2166
intro 7873
intro 7874
mp 7718 2166 7875
intro 7876
dne 7877
mp 173 7872 7878
intro 7879
+ 1086 17
= 7881 689
imp 7882 89
imp 6994 7883
imp 7884 89
subst 7885 399 193 2166 2166
mp 7719 7880 7886
intro 7887
mp 7710 2166 2166
intro 7889
intro 7890
mp 7712 2166 7891
intro 7892
dne 7893
mp 7710 7888 7894
intro 7895
mp 7707 2166 2166
intro 7897
intro 7898
mp 7712 2166 7899
intro 7900
dne 7901
mp 7707 7896 7902
intro 7903
* 1 399
+ 7905 127
= 7906 689
imp 7907 89
imp 6930 7908
imp 7909 89
subst 7910 399 193 2166 2166
mp 7713 7904 7911
mp 7703 2166 7912
intro 7913
gen 7914
mp 7674 7699 7915
intro 7916
dne 7917
intro 7918
intro 7919
gen 7920
gen 7921
gen 7922
gen 7923
gen 7924
gen 7925
mp 1538 7671 7926
intro 7927
= 1454 127
imp 7929 89
imp 594 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 379 7938
spec 1466 5 2166
spec 7939 1 7940
spec 2761 1 2762
mp 97 7942 5462
subst 191 0 1 2166 3082
mp 191 2166 7944
intro 7945
mp 2759 7943 7946
mp 379 7941 7947
imp 7388 89
imp 7431 89
all 7950
imp 7951 89
spec 7950 1 2166
imp 1548 7431
imp 1525 7458
all 7955
imp 6895 7485
all 7957
all 7958
spec 1485 112 2166
spec 7959 17 7960
spec 7956 5 7961
spec 7954 1 7962
mp 1458 7963 2166
mp 1481 7953 7964
intro 7965
mp 7952 2166 7966
intro 7967
gen 7968
mp 1460 2166 7969
intro 7970
dne 7971
mp 7949 2166 7972
intro 7973
gen 7974
mp 1463 7948 7975
intro 7976
dne 7977
mp 1503 2166 7978
intro 7979
= 5 5
imp 191 7981
+ 59 17
= 7983 17
imp 7984 89
all 7985
imp 7986 89
imp 7987 89
imp 186 7988
imp 7989 89
imp 379 7990
imp 7991 89
imp 7982 7992
imp 7993 89
spec 1501 5 2166
intro 3812
mp 7982 2166 7996
imp 379 2759
spec 189 0 2166
spec 7998 1 7999
mp 379 8000 2166
mp 2758 8001 5680
intro 8002
dne 8003
intro 8004
mp 7991 7997 8005
intro 8006
mp 7994 7995 8007
intro 8008
mp 1503 2166 8009
intro 8010
mp 192 7980 8011
intro 8012
dne 8013
gen 8014
gen 8015
mp 1505 7928 8016
intro 8017
spec 7998 17 7999
= 243 168
imp 8020 89
all 8021
imp 8022 89
imp 186 379
imp 8023 8024
spec 5176 193 5177
spec 8025 17 8026
spec 7688 1 7689
mp 97 8028 5462
mp 435 8027 8029
mp 594 8030 7257
mp 664 8019 8031
mp 6053 8032 5461
intro 8033
dne 8034
intro 8035
mp 1469 2166 8036
mp 594 2166 7257
spec 1472 5 2166
mp 1455 8039 7249
intro 8040
mp 1474 8038 8041
intro 8042
intro 8043
mp 1478 8037 8044
intro 8045
intro 8046
gen 8047
gen 8048
gen 8049
gen 8050
mp 1486 8018 8051
intro 8052
spec 517 1 2166
mp 379 8054 2166
imp 1692 89
all 8056
imp 8057 89
= 1454 399
imp 8059 89
imp 594 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
subst 1487 5 193 2166 3812
= 7 168
imp 8070 89
all 8071
imp 8072 89
+ 7747 5
= 8074 127
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8073 8079
imp 8080 89
imp 8081 89
all 8082
spec 495 1 2166
spec 494 17 8084
= 7 316
imp 8086 89
all 8087
imp 8088 89
+ 5575 1
= 8090 399
imp 8091 89
imp 8089 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
= 7 729
imp 8101 89
all 8102
imp 8103 89
+ 317 1
= 8105 270
imp 8106 89
imp 8104 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 8114 89
spec 8113 1 2166
imp 751 8076
imp 8117 89
spec 8095 5 2166
mp 751 2166 2166
mp 8075 8120 2166
intro 8121
mp 8118 8119 8122
intro 8123
mp 8097 8116 8124
intro 8125
mp 8115 2166 8126
intro 8127
gen 8128
mp 8077 2166 8129
intro 8130
dne 8131
intro 8132
mp 8078 2166 2166
intro 8134
intro 8135
mp 8080 2166 8136
intro 8137
dne 8138
mp 8078 8133 8139
intro 8140
mp 8073 2166 2166
intro 8142
intro 8143
mp 8080 2166 8144
intro 8145
dne 8146
mp 8073 8141 8147
intro 8148
mp 8081 8149 2166
mp 8100 2166 8150
intro 8151
gen 8152
mp 8083 8085 8153
intro 8154
dne 8155
subst 8068 193 5 8069 8156
mp 8058 2166 8157
intro 8158
gen 8159
mp 196 8055 8160
intro 8161
dne 8162
intro 8163
gen 8164
gen 8165
mp 1467 8053 8166
intro 8167
imp 1365 89
imp 1369 89
imp 8170 543
spec 1443 17 2166
spec 8171 5 8172
= 1340 17
imp 8174 89
all 8175
imp 8176 89
imp 108 6930
imp 8177 8178
spec 6943 1 6944
spec 8179 112 8180
imp 2099 6930
imp 1582 8182
imp 6332 8183
imp 1269 8184
imp 1958 8185
imp 6376 6940
imp 8177 8187
imp 6362 8188
imp 1932 8189
imp 2428 8190
all 8191
= 1742 5
imp 8193 89
all 8194
imp 8195 89
imp 3848 8196
imp 1365 8197
imp 6395 8198
imp 1858 8199
imp 1799 8200
all 8201
all 8202
imp 3883 1369
imp 1365 8204
imp 6423 8205
imp 539 8206
imp 3445 8207
all 8208
all 8209
all 8210
spec 1378 127 2166
spec 8211 112 8212
spec 8203 17 8213
spec 8192 5 8214
spec 8186 1 8215
mp 1282 8216 2166
spec 5176 1 5177
spec 5175 112 8218
imp 2099 379
imp 6376 379
all 8221
spec 1264 127 2166
spec 5173 127 5178
mp 2312 8224 5180
mp 1282 8225 2166
mp 1269 8223 8226
spec 8222 5 8227
spec 8220 1 8228
mp 1157 8229 2166
mp 379 8219 8230
mp 543 8231 2166
mp 539 8217 8232
mp 1361 8233 2166
mp 1365 8234 2166
mp 1157 8235 2166
mp 1369 8181 8236
mp 543 8237 2166
mp 6917 6918 8238
intro 8239
mp 8169 8173 8240
intro 8241
intro 8242
intro 8243
intro 8244
gen 8245
gen 8246
gen 8247
gen 8248
gen 8249
mp 1453 8168 8250
intro 8251
mp 186 2166 7007
intro 8253
dne 8254
intro 8255
gen 8256
gen 8257
mp 1444 8252 8258
intro 8259
+ 5 112
+ 8261 1
+ 17 112
= 8262 8263
imp 8264 89
all 8265
imp 8266 89
= 19 135
imp 8268 89
all 8269
imp 8270 89
imp 8271 219
spec 166 1 2166
spec 165 5 8273
spec 8272 17 8274
= 159 8263
imp 8276 89
all 8277
imp 8278 89
= 8262 135
imp 8280 89
all 8281
imp 8282 89
+ 17 127
+ 8284 1
= 8285 133
imp 8286 89
all 8287
imp 8288 89
= 134 5
imp 8290 89
all 8291
imp 8292 89
= 8285 5
imp 8294 89
all 8295
imp 8296 89
imp 8293 8297
imp 8289 8298
+ 5 17
+ 112 399
+ 8301 1
= 8302 17
imp 8303 89
all 8304
imp 8305 89
= 8302 5
imp 8307 89
all 8308
imp 8309 89
imp 108 8310
imp 8306 8311
all 8312
spec 125 42 2166
spec 8313 25 8314
spec 8299 8300 8315
= 42 25
= 8261 1
imp 8318 8297
spec 110 42 2166
spec 8319 25 8320
= 1 135
spec 7185 1 7186
refl 25
law 8324
subst 8322 25 42 8323 8325
mp 8317 8321 8326
mp 8283 8316 8327
= 128 8263
imp 8329 89
all 8330
imp 8331 89
= 134 399
imp 8333 89
all 8334
imp 8335 89
imp 1904 89
all 8337
imp 8338 89
imp 8339 8293
imp 8336 8340
+ 7284 1
= 8342 17
imp 8343 89
all 8344
imp 8345 89
= 8342 5
imp 8347 89
all 8348
imp 8349 89
imp 108 8350
imp 8346 8351
all 8352
spec 125 25 2166
spec 8353 112 8354
spec 8341 8300 8355
mp 1434 8356 2166
= 112 8300
imp 2161 8339
spec 110 112 2166
spec 8359 8300 8360
spec 7185 5 7186
= 1 7153
mp 1426 2166 2166
intro 8364
intro 8365
mp 1429 2166 8366
intro 8367
dne 8368
= 113 135
imp 8370 89
all 8371
imp 8372 89
= 128 133
imp 8374 89
all 8375
imp 8376 89
imp 8293 800
imp 8377 8378
= 1283 17
imp 8380 89
all 8381
imp 8382 89
imp 108 8339
imp 8383 8384
all 8385
spec 125 17 2166
spec 8386 25 8387
spec 8379 112 8388
= 25 25
spec 8371 1 2166
mp 8390 8391 8325
intro 8392
mp 8373 8389 8393
mp 1434 8394 2166
mp 1424 8369 8395
refl 18
law 8397
subst 8363 18 112 8396 8398
subst 2161 18 8300 8362 8399
mp 8358 8361 8400
mp 8332 8357 8401
mp 8279 8328 8402
mp 8267 8275 8403
intro 8404
intro 8405
gen 8406
gen 8407
gen 8408
gen 8409
mp 1440 8260 8410
intro 8411
imp 1634 89
spec 234 0 7005
= 169 17
imp 8415 89
all 8416
imp 8417 89
spec 181 5 2166
= 315 127
imp 8420 89
all 8421
imp 8422 89
imp 800 6994
imp 8423 8424
= 728 17
imp 8426 89
all 8427
imp 8428 89
imp 108 1369
imp 8429 8430
all 8431
spec 125 6 2166
spec 8432 17 8433
spec 8425 5 8434
imp 1383 918
all 8436
all 8437
imp 8438 2952
imp 8439 89
imp 8440 89
imp 269 8441
imp 8442 89
imp 8443 89
all 8444
imp 8445 89
imp 8446 89
all 8447
imp 8448 89
= 7 51
imp 8450 89
all 8451
imp 8452 89
imp 3344 253
= 728 400
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 543 8459
imp 8460 89
imp 8461 89
imp 1252 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 664 8467
imp 2561 8468
imp 8469 89
imp 1539 8470
imp 8471 89
imp 8472 89
imp 8454 8473
imp 8474 89
imp 1383 310
all 8476
all 8477
imp 8478 1402
imp 8479 89
imp 8480 89
imp 269 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
all 8487
imp 8488 89
imp 8489 6994
imp 1383 8490
imp 8475 8491
imp 664 8492
imp 2561 8493
imp 2127 6930
imp 1365 8495
imp 3231 8496
imp 1269 8497
imp 1958 8498
all 8499
all 8500
= 1340 291
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 1339 8506
imp 8507 89
imp 8508 89
imp 3282 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 539 8514
imp 2428 8515
imp 8516 89
imp 1291 8517
imp 8518 89
imp 8519 89
imp 3268 8520
imp 8521 89
imp 6376 1369
imp 1365 8523
imp 8522 8524
imp 539 8525
imp 2428 8526
all 8527
all 8528
all 8529
spec 1378 17 2166
spec 8530 5 8531
spec 8501 1 8532
spec 1375 51 8533
spec 8494 17 8534
mp 242 8535 2166
imp 800 379
imp 539 8537
spec 5176 17 5177
spec 8538 5 8539
spec 5173 17 5178
mp 2312 8541 5180
mp 242 8542 2166
mp 664 8540 8543
mp 117 8544 2166
mp 247 8536 8545
mp 369 8546 2166
spec 175 1 2166
spec 174 0 8548
mp 1634 8549 2166
mp 8453 8547 8550
spec 1413 17 2166
mp 8449 8551 8552
mp 885 8435 8553
mp 117 8554 2166
mp 8418 8419 8555
intro 8556
mp 8413 8414 8557
intro 8558
intro 8559
intro 8560
gen 8561
gen 8562
gen 8563
mp 1420 8412 8564
intro 8565
imp 1383 996
all 8567
all 8568
imp 8569 1402
imp 8570 89
imp 8571 89
imp 269 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
spec 56 1 2166
* 112 127
s 8582
+ 8583 1
= 8584 1388
imp 8585 89
all 8586
imp 8587 89
+ 1393 8582
= 17 8589
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 8588 8594
imp 8595 89
imp 8596 89
imp 8569 8597
imp 8598 89
imp 8599 89
imp 269 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 8605 89
all 8606
imp 8607 89
imp 1023 8608
spec 974 1 2166
spec 973 0 8610
spec 8609 51 8611
spec 430 1 2166
mp 430 8612 8613
subst 8580 55 1 8581 8614
gen 8615
mp 1414 8566 8616
intro 8617
+ 981 1
= 8619 17
imp 8620 89
all 8621
imp 8622 89
* 17 689
= 2031 8624
imp 8625 89
all 8626
imp 8627 89
+ 8624 1
= 8629 5
imp 8630 89
all 8631
imp 8632 89
imp 8633 6940
imp 8628 8634
= 1742 17
imp 8636 89
all 8637
imp 8638 89
imp 108 8196
imp 8639 8640
all 8641
spec 125 316 2166
spec 8642 7905 8643
spec 8635 5 8644
mp 1344 8645 2166
= 169 1743
imp 8647 89
all 8648
imp 8649 89
imp 8650 1308
all 8651
all 8652
* 112 290
s 8654
+ 8655 1
s 933
* 8657 5
s 8658
= 8656 8659
imp 8660 89
all 8661
imp 8662 89
* 1 8659
+ 8664 8654
= 17 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8663 8670
imp 8671 89
imp 8672 89
imp 8653 8673
imp 8674 89
imp 8675 89
imp 269 8676
imp 8677 89
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
all 8682
imp 8683 89
= 169 2528
imp 8685 89
all 8686
imp 8687 89
imp 8688 1975
all 8689
all 8690
* 127 868
s 8692
+ 8693 1
s 1741
* 8695 5
s 8696
= 8694 8697
imp 8698 89
all 8699
imp 8700 89
* 1 8697
+ 8702 8692
= 17 8703
imp 8704 89
all 8705
imp 8706 89
imp 8707 89
imp 8701 8708
imp 8709 89
imp 8710 89
imp 8691 8711
imp 8712 89
imp 8713 89
imp 269 8714
imp 8715 89
imp 8716 89
all 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
imp 1989 8633
imp 8722 8723
imp 7338 8724
imp 1858 8725
= 169 3644
imp 8727 89
all 8728
imp 8729 89
imp 8730 1737
all 8731
all 8732
s 1743
* 8734 5
s 8735
= 728 8736
imp 8737 89
all 8738
imp 8739 89
* 1 8736
+ 8741 127
= 17 8742
imp 8743 89
all 8744
imp 8745 89
imp 8746 89
imp 8740 8747
imp 8748 89
imp 8749 89
imp 8733 8750
imp 8751 89
imp 8752 89
imp 269 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 3318 108
imp 8761 8762
imp 7348 8763
imp 2523 8764
all 8765
= 169 4073
imp 8767 89
all 8768
imp 8769 89
imp 8770 1816
all 8771
all 8772
s 2528
* 8774 5
s 8775
= 728 8776
imp 8777 89
all 8778
imp 8779 89
* 1 8776
+ 8781 127
= 17 8782
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8780 8787
imp 8788 89
imp 8789 89
imp 8773 8790
imp 8791 89
imp 8792 89
imp 269 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 6724
imp 7361 8802
imp 3417 8803
all 8804
all 8805
spec 6747 314 6748
spec 8806 17 8807
spec 8766 7905 8808
spec 8726 5 8809
mp 1932 8810 6755
mp 1582 8811 2166
* 112 868
s 8813
+ 8814 1
= 8815 8697
imp 8816 89
all 8817
imp 8818 89
+ 8702 8813
= 17 8820
imp 8821 89
all 8822
imp 8823 89
imp 8824 89
imp 8819 8825
imp 8826 89
imp 8827 89
imp 8691 8828
imp 8829 89
imp 8830 89
imp 269 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
imp 6319 8839
imp 937 1737
all 8841
all 8842
* 112 1292
s 8844
+ 8845 1
= 8846 946
imp 8847 89
all 8848
imp 8849 89
+ 951 8844
= 17 8851
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 8850 8856
imp 8857 89
imp 8858 89
imp 8843 8859
imp 8860 89
imp 8861 89
imp 269 8862
imp 8863 89
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
all 8868
imp 8869 89
imp 3848 8870
all 8871
spec 974 399 2166
spec 8872 112 8873
spec 8840 1 8874
mp 1335 8875 2166
mp 8684 8812 8876
mp 6634 8877 2166
mp 8623 8646 8878
intro 8879
mp 1344 8880 6768
intro 8881
mp 1339 8882 6776
intro 8883
mp 1347 8884 6784
intro 8885
mp 1335 8886 6792
intro 8887
mp 1350 8888 2166
mp 8177 2166 8889
intro 8890
gen 8891
mp 1352 6617 8892
intro 8893
dne 8894
intro 8895
intro 8896
intro 8897
intro 8898
intro 8899
gen 8900
gen 8901
gen 8902
gen 8903
gen 8904
mp 1379 8618 8905
intro 8906
= 445 5
imp 8908 89
all 8909
imp 8910 89
imp 192 121
imp 8911 8912
spec 393 5 2166
spec 8913 1 8914
imp 2255 1308
all 8916
all 8917
= 1340 2260
imp 8919 89
all 8920
imp 8921 89
+ 2265 399
= 17 8923
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 8922 8928
imp 8929 89
imp 8930 89
imp 8918 8931
imp 8932 89
imp 8933 89
imp 269 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 1335 8911
imp 8942 8943
imp 2070 8944
imp 1720 1975
all 8946
all 8947
imp 8948 6712
imp 8949 89
imp 8950 89
imp 269 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 6319 390
imp 8959 8960
imp 3828 8961
all 8962
imp 4936 1737
all 8964
all 8965
= 728 4941
imp 8967 89
all 8968
imp 8969 89
+ 4946 127
= 17 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8970 8976
imp 8977 89
imp 8978 89
imp 8966 8979
imp 8980 89
imp 8981 89
imp 269 8982
imp 8983 89
imp 8984 89
all 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 1055 1737
all 8991
all 8992
imp 8993 1074
imp 8994 89
imp 8995 89
imp 269 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 390
imp 8990 9005
imp 4516 9006
all 9007
all 9008
imp 1819 1227
imp 9010 89
imp 9011 89
imp 269 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
imp 1872 390
imp 9020 9021
imp 132 9022
all 9023
all 9024
all 9025
spec 1259 127 2166
spec 9026 112 9027
spec 9009 17 9028
spec 8963 5 9029
spec 8945 1 9030
mp 132 9031 2166
mp 1238 9032 2166
mp 1252 9033 2166
mp 390 8915 9034
imp 1335 379
mp 1269 8223 2166
spec 8222 17 9037
spec 9036 1 9038
mp 1252 9039 2166
mp 379 8000 9040
mp 2758 9041 5680
intro 9042
mp 192 9035 9043
intro 9044
intro 9045
intro 9046
intro 9047
gen 9048
gen 9049
gen 9050
gen 9051
gen 9052
mp 1278 8907 9053
intro 9054
imp 1051 379
all 9056
imp 1262 9057
all 9058
imp 1023 379
all 9060
ind 1262
imp 398 918
all 9063
all 9064
imp 9065 1012
imp 9066 89
imp 9067 89
imp 269 9068
imp 9069 89
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 1024
spec 1026 5 2166
spec 9077 1 9078
mp 1023 9079 2166
subst 5677 1 51 9080 5679
spec 92 51 2166
subst 379 51 1 9081 9082
intro 9083
gen 9084
mp 9061 9062 9085
= 169 1741
imp 9087 89
all 9088
imp 9089 89
imp 9090 310
all 9091
all 9092
s 729
* 9094 5
s 9095
= 315 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 112
= 17 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
imp 9109 89
imp 9093 9110
imp 9111 89
imp 9112 89
imp 269 9113
imp 9114 89
imp 9115 89
all 9116
imp 9117 89
imp 9118 89
all 9119
imp 9120 89
imp 1211 1324
imp 9122 89
imp 9123 89
imp 269 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
* 1 127
= 5 9133
imp 9134 89
imp 9132 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9121 9140
imp 937 1143
all 9142
all 9143
imp 9144 1040
imp 9145 89
imp 9146 89
imp 269 9147
imp 9148 89
imp 9149 89
all 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
= 5 7905
imp 9156 89
imp 2099 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9155 9162
all 9163
spec 1096 17 2166
spec 9164 5 9165
spec 9141 1 9166
mp 1051 9167 2166
mp 1087 2166 2166
intro 9169
intro 9170
mp 1089 2166 9171
intro 9172
dne 9173
subst 1487 5 1086 9174 3812
spec 443 1 2166
spec 442 112 9176
imp 9132 379
spec 9178 1 2166
mp 1085 2166 2166
intro 9180
intro 9181
mp 1089 2166 9182
intro 9183
dne 9184
mp 1085 9179 9185
mp 379 9177 9186
mp 539 9187 2166
subst 379 1086 5 9175 9188
mp 247 2166 9189
intro 9190
gen 9191
mp 1092 9168 9192
intro 9193
dne 9194
intro 9195
gen 9196
intro 9197
gen 9198
mp 9059 9086 9199
intro 9200
gen 9201
mp 1265 9055 9202
intro 9203
imp 6376 89
all 9205
imp 3848 89
all 9207
imp 9208 89
spec 979 399 2166
spec 9209 1 9210
= 7208 112
imp 9212 89
all 9213
imp 9214 89
= 4737 5
imp 9216 89
all 9217
imp 9218 89
imp 6308 8931
imp 9220 89
imp 9221 89
imp 269 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 9227 89
all 9228
imp 9229 89
* 270 112
s 9231
+ 9232 1
= 9233 2260
imp 9234 89
all 9235
imp 9236 89
+ 2265 9231
= 17 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9237 9243
imp 9244 89
imp 9245 89
imp 6308 9246
imp 9247 89
imp 9248 89
imp 269 9249
imp 9250 89
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
* 689 127
s 9258
+ 9259 1
= 9260 1745
imp 9261 89
all 9262
imp 9263 89
+ 1750 9258
= 17 9265
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 9264 9270
imp 9271 89
imp 9272 89
imp 1740 9273
imp 9274 89
imp 9275 89
imp 269 9276
imp 9277 89
imp 9278 89
all 9279
imp 9280 89
imp 9281 89
all 9282
imp 9283 89
= 1520 1
imp 6349 9285
imp 9284 9286
imp 4939 8979
imp 9288 89
imp 9289 89
imp 269 9290
imp 9291 89
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 4939 5281
imp 9299 89
imp 9300 89
imp 269 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 104
imp 9298 9310
all 9311
imp 3501 1110
imp 9313 89
imp 9314 89
imp 269 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
all 9321
imp 9322 89
imp 3512 104
imp 9323 9324
all 9325
all 9326
spec 1126 270 2166
spec 9327 127 9328
spec 9312 445 9329
spec 9287 17 9330
imp 682 1737
all 9332
all 9333
= 9260 5576
imp 9335 89
all 9336
imp 9337 89
+ 5581 9258
= 17 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9338 9344
imp 9345 89
imp 9346 89
imp 9334 9347
imp 9348 89
imp 9349 89
imp 269 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
+ 1959 689
= 169 9359
imp 9360 89
all 9361
imp 9362 89
imp 9363 1737
all 9364
all 9365
* 689 112
s 9367
+ 9368 1
+ 868 399
s 9370
* 9371 5
s 9372
= 9369 9373
imp 9374 89
all 9375
imp 9376 89
* 1 9373
+ 9378 9367
= 17 9379
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 9377 9384
imp 9385 89
imp 9386 89
imp 9366 9387
imp 9388 89
imp 9389 89
imp 269 9390
imp 9391 89
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
all 9396
imp 9397 89
imp 9004 9398
+ 1721 270
= 169 9400
imp 9401 89
all 9402
imp 9403 89
imp 9404 1816
all 9405
all 9406
+ 1292 127
s 9408
* 9409 5
s 9410
= 4617 9411
imp 9412 89
all 9413
imp 9414 89
* 1 9411
+ 9416 4615
= 17 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9415 9422
imp 9423 89
imp 9424 89
imp 9407 9425
imp 9426 89
imp 9427 89
imp 269 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 3883 9436
all 9437
= 2031 1745
imp 9439 89
all 9440
imp 9441 89
+ 1750 270
= 17 9443
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 9442 9448
imp 9449 89
imp 9450 89
imp 8948 9451
imp 9452 89
imp 9453 89
imp 269 9454
imp 9455 89
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
imp 8966 5281
imp 9463 89
imp 9464 89
imp 269 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
imp 4895 3462
all 9474
all 9475
= 1168 4905
imp 9477 89
all 9478
imp 9479 89
+ 4910 1166
= 17 9481
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
imp 9480 9486
imp 9487 89
imp 9488 89
imp 9476 9489
imp 9490 89
imp 9491 89
imp 269 9492
imp 9493 89
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
all 9498
imp 9499 89
imp 4501 9500
all 9501
all 9502
imp 9473 9503
imp 1162 3588
all 9505
all 9506
imp 9507 1186
imp 9508 89
imp 9509 89
imp 269 9510
imp 9511 89
imp 9512 89
all 9513
imp 9514 89
imp 9515 89
all 9516
imp 9517 89
imp 4777 9518
all 9519
all 9520
imp 3883 9521
all 9522
spec 1203 270 2166
spec 9523 399 9524
spec 9504 112 9525
mp 9462 9526 2166
spec 9438 5 9527
spec 9399 1 9528
mp 6376 9529 2166
subst 9358 646 127 2166 9530
mp 9257 9331 9531
mp 9230 9532 2166
= 445 445
= 7208 1520
imp 9535 89
spec 9536 1 2166
refl 445
law 9538
mp 9534 9537 9539
intro 9540
subst 9219 445 17 9533 9541
mp 9215 2166 9542
intro 9543
gen 9544
mp 9206 9211 9545
intro 9546
dne 9547
mp 449 2166 9548
intro 9549
gen 9550
mp 131 2166 9551
intro 9552
dne 9553
intro 9554
intro 9555
intro 9556
gen 9557
gen 9558
gen 9559
gen 9560
gen 9561
mp 1260 9204 9562
intro 9563
+ 290 933
= 169 9565
imp 9566 89
all 9567
imp 9568 89
imp 9569 1143
all 9570
all 9571
+ 270 316
s 9573
* 9574 5
s 9575
= 1168 9576
imp 9577 89
all 9578
imp 9579 89
* 1 9576
+ 9581 1166
= 17 9582
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 9580 9587
imp 9588 89
imp 9589 89
imp 9572 9590
imp 9591 89
imp 9592 89
imp 269 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
imp 9155 9601
all 9602
imp 1199 9603
all 9604
imp 398 310
all 9606
all 9607
imp 9608 1012
imp 9609 89
imp 9610 89
imp 269 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
+ 689 0
= 169 9620
imp 9621 89
all 9622
imp 9623 89
imp 9624 310
all 9625
all 9626
s 1510
+ 9628 1
+ 399 0
s 9630
* 9631 5
s 9632
= 9629 9633
imp 9634 89
all 9635
imp 9636 89
* 1 9633
+ 9638 1510
= 17 9639
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 9637 9644
imp 9645 89
imp 9646 89
imp 9627 9647
imp 9648 89
imp 9649 89
imp 269 9650
imp 9651 89
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 9619 9658
all 9659
ind 1199
+ 290 0
= 169 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 1143
all 9667
all 9668
+ 270 0
s 9670
* 9671 5
s 9672
= 315 9673
imp 9674 89
all 9675
imp 9676 89
* 1 9673
+ 9678 112
= 17 9679
imp 9680 89
all 9681
imp 9682 89
imp 9683 89
imp 9677 9684
imp 9685 89
imp 9686 89
imp 9669 9687
imp 9688 89
imp 9689 89
imp 269 9690
imp 9691 89
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
all 9696
imp 9697 89
= 1 69
= 70 17
imp 6466 1024
spec 1026 112 2166
spec 9701 1 9702
mp 9619 9703 2166
subst 5677 1 51 9704 5679
spec 53 5 2166
subst 9700 51 1 9705 9706
refl 59
law 9708
subst 9699 59 5 9707 9709
imp 682 1143
all 9711
all 9712
= 1340 5576
imp 9714 89
all 9715
imp 9716 89
+ 5581 399
= 17 9718
imp 9719 89
all 9720
imp 9721 89
imp 9722 89
imp 9717 9723
imp 9724 89
imp 9725 89
imp 9713 9726
imp 9727 89
imp 9728 89
imp 269 9729
imp 9730 89
imp 9731 89
all 9732
imp 9733 89
imp 9734 89
all 9735
imp 9736 89
+ 112 0
= 1 9738
add0 17
law 9740
refl 7220
law 9742
subst 9739 7220 17 9741 9743
subst 9737 17 7220 9744 2166
subst 9698 5 59 9710 9745
intro 9746
gen 9747
mp 9660 9661 9748
imp 9090 1308
all 9750
all 9751
imp 9752 9110
imp 9753 89
imp 9754 89
imp 269 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
* 1 270
= 5 9764
imp 9765 89
imp 1989 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
imp 9763 9771
imp 937 1975
all 9773
all 9774
imp 9775 1040
imp 9776 89
imp 9777 89
imp 269 9778
imp 9779 89
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
* 1 689
= 5 9787
imp 9788 89
imp 9004 9789
imp 9790 89
imp 9791 89
all 9792
imp 9793 89
imp 9786 9794
all 9795
spec 1096 127 2166
spec 9796 5 9797
spec 9772 1 9798
mp 9155 9799 2166
+ 868 1741
= 169 9801
imp 9802 89
all 9803
imp 9804 89
imp 9805 1308
all 9806
all 9807
s 1937
+ 9809 1
+ 689 729
s 9811
* 9812 5
s 9813
= 9810 9814
imp 9815 89
all 9816
imp 9817 89
* 1 9814
+ 9819 1937
= 17 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9818 9825
imp 9826 89
imp 9827 89
imp 9808 9828
imp 9829 89
imp 9830 89
imp 269 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
+ 1292 1743
= 169 9840
imp 9841 89
all 9842
imp 9843 89
imp 9844 1975
all 9845
all 9846
s 9565
* 9848 5
s 9849
= 315 9850
imp 9851 89
all 9852
imp 9853 89
* 1 9850
+ 9855 112
= 17 9856
imp 9857 89
all 9858
imp 9859 89
imp 9860 89
imp 9854 9861
imp 9862 89
imp 9863 89
imp 9847 9864
imp 9865 89
imp 9866 89
imp 269 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
* 445 399
* 1520 270
= 9877 1
* 112 7905
* 127 981
= 9880 7208
subst 1487 5 7905 2166 3812
refl 9879
law 9883
subst 9881 7905 5 9882 9884
* 1 941
= 1 9880
= 9880 1
* 1086 399
* 348 1
* 5 7208
= 9890 9891
spec 86 1 2166
spec 85 112 9893
spec 9892 399 9894
= 9877 9764
= 7208 9133
spec 66 112 2166
spec 9897 1 9898
refl 9876
law 9900
subst 9896 445 1086 9899 9901
= 1 9877
* 1520 1
* 127 59
= 9904 9905
* 6857 1
* 399 59
= 9907 9908
all 9909
spec 86 112 2166
spec 9910 1 9911
spec 9906 399 9912
subst 9903 9876 9879 9913 9901
subst 9888 9876 9889 9902 9914
subst 9888 9889 9886 9895 9915
subst 9887 9879 9886 9916 9884
subst 9878 9889 9886 9895 9902
subst 9878 9886 9879 9917 9918
subst 9878 9879 148 9885 9919
imp 682 1975
all 9921
all 9922
* 9258 868
s 9924
+ 9925 1
= 9926 5576
imp 9927 89
all 9928
imp 9929 89
+ 5581 9924
= 17 9931
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
imp 9923 9939
imp 9940 89
imp 9941 89
imp 269 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
+ 127 168
= 7285 1
+ 51 8284
+ 399 314
= 1 9954
= 9954 1
+ 127 7180
+ 51 112
+ 399 9958
= 9959 1
+ 51 133
+ 51 7284
= 9962 243
= 1283 7841
spec 15 127 2166
spec 9964 17 9965
refl 9961
law 9967
subst 9963 133 8284 9966 9968
+ 399 243
+ 51 1283
= 9970 9971
+ 270 8
+ 5 1899
= 9973 9974
all 9975
spec 34 127 2166
spec 9976 51 9977
spec 9972 17 9978
subst 9960 9961 9953 9969 9979
= 9954 1283
= 314 1
spec 7185 51 7186
+ 112 51
= 1 9984
= 9984 1
s 9738
= 9987 193
refl 7221
law 9989
subst 9988 7220 17 9741 9990
addS 17 0
law 9992
subst 9986 7221 168 9991 9993
refl 3210
law 9995
subst 9985 3210 168 9994 9996
subst 9982 3210 7180 9983 9997
refl 9951
law 9999
subst 9981 168 7180 9998 10000
subst 9956 9957 9953 9980 10001
subst 9955 9951 9953 10002 10000
+ 8284 51
+ 8301 51
= 10005 1
+ 51 127
+ 17 10007
+ 112 243
+ 51 113
= 10009 10010
+ 127 8
+ 5 128
= 10012 10013
all 10014
spec 34 17 2166
spec 10015 51 10016
spec 10011 127 10017
+ 127 51
+ 17 10019
+ 399 51
+ 112 10021
= 10022 113
spec 9964 51 9965
refl 10020
law 10025
subst 10023 10019 10007 10024 10026
+ 112 1283
= 8302 10028
+ 7146 1
= 10030 10012
all 10031
spec 23 17 2166
spec 10032 127 10033
spec 10029 51 10034
subst 10006 10020 10008 10027 10035
subst 10006 10008 9953 10018 10036
s 8284
= 1 10005
+ 8284 0
s 10040
+ 8301 0
s 10042
= 10043 193
add0 8284
law 10045
refl 10041
law 10047
subst 10044 10040 8284 10046 10048
addS 8284 0
law 10050
subst 10006 10041 10038 10049 10051
refl 10004
law 10053
subst 10039 10004 10038 10052 10054
= 7285 193
refl 1583
law 10057
subst 10056 133 8284 9966 10058
subst 9952 10038 10004 10055 10059
subst 9952 10004 9953 10037 10060
subst 9952 9953 9951 10003 10061
+ 868 689
= 169 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 1308
all 10068
all 10069
+ 689 399
s 10071
* 10072 5
s 10073
= 9233 10074
imp 10075 89
all 10076
imp 10077 89
* 1 10074
+ 10079 9231
= 17 10080
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
imp 10078 10085
imp 10086 89
imp 10087 89
imp 10070 10088
imp 10089 89
imp 10090 89
imp 269 10091
imp 10092 89
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
all 10097
imp 10098 89
+ 1292 290
= 169 10100
imp 10101 89
all 10102
imp 10103 89
imp 10104 1975
all 10105
all 10106
s 1158
* 10108 5
s 10109
= 315 10110
imp 10111 89
all 10112
imp 10113 89
* 1 10110
+ 10115 112
= 17 10116
imp 10117 89
all 10118
imp 10119 89
imp 10120 89
imp 10114 10121
imp 10122 89
imp 10123 89
imp 10107 10124
imp 10125 89
imp 10126 89
imp 269 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
s 10100
= 169 10136
imp 10137 89
all 10138
imp 10139 89
imp 10140 1975
all 10141
all 10142
s 10108
* 10144 5
s 10145
= 8815 10146
imp 10147 89
all 10148
imp 10149 89
* 1 10146
+ 10151 8813
= 17 10152
imp 10153 89
all 10154
imp 10155 89
imp 10156 89
imp 10150 10157
imp 10158 89
imp 10159 89
imp 10143 10160
imp 10161 89
imp 10162 89
imp 269 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 10135 10171
spec 8872 133 8873
spec 10172 445 10173
= 9369 10110
imp 10175 89
all 10176
imp 10177 89
+ 10115 9367
= 17 10179
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 10178 10184
imp 10185 89
imp 10186 89
imp 10107 10187
imp 10188 89
imp 10189 89
imp 269 10190
imp 10191 89
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 1989 10198
spec 10199 1 2166
mp 2099 10200 2166
mp 10099 10174 10201
subst 9950 1583 9951 10062 10202
subst 9875 9876 148 9920 10203
intro 10204
mp 9156 2166 2166
intro 10206
intro 10207
mp 9158 2166 10208
intro 10209
dne 10210
mp 9156 10205 10211
intro 10212
mp 2099 2166 2166
intro 10214
intro 10215
mp 9158 2166 10216
intro 10217
dne 10218
mp 2099 10213 10219
intro 10220
mp 9159 10221 2166
mp 9839 2166 10222
intro 10223
gen 10224
mp 9161 9800 10225
intro 10226
dne 10227
intro 10228
gen 10229
intro 10230
gen 10231
mp 9605 9749 10232
intro 10233
gen 10234
gen 10235
gen 10236
mp 1204 9564 10237
intro 10238
= 728 9096
imp 10240 89
all 10241
imp 10242 89
+ 9101 127
= 17 10244
imp 10245 89
all 10246
imp 10247 89
imp 10248 89
imp 10243 10249
imp 10250 89
imp 10251 89
imp 9093 10252
imp 10253 89
imp 10254 89
imp 269 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 9121 104
imp 10263 10264
all 10265
all 10266
imp 1125 10267
all 10268
= 728 256
imp 10270 89
all 10271
imp 10272 89
+ 261 127
= 17 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 10273 10279
imp 10280 89
imp 10281 89
imp 9065 10282
imp 10283 89
imp 10284 89
imp 269 10285
imp 10286 89
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
imp 9076 104
imp 10293 10294
all 10295
all 10296
ind 1125
imp 9619 1024
spec 1026 17 2166
spec 10299 1 10300
mp 9076 10301 2166
subst 5677 1 51 10302 5679
spec 10299 5 10300
mp 10293 10304 2166
subst 1527 51 1 10303 10305
intro 10306
intro 10307
gen 10308
gen 10309
mp 10297 10298 10310
= 17 9133
imp 10312 89
imp 9132 10313
imp 10314 89
imp 10315 89
all 10316
imp 8650 1143
all 10318
all 10319
= 315 8659
imp 10321 89
all 10322
imp 10323 89
+ 8664 112
= 17 10325
imp 10326 89
all 10327
imp 10328 89
imp 10329 89
imp 10324 10330
imp 10331 89
imp 10332 89
imp 10320 10333
imp 10334 89
imp 10335 89
imp 269 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 8918 2274
imp 10345 89
imp 10346 89
imp 269 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 10355 9157
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10344 10360
imp 937 1308
all 10362
all 10363
imp 10364 1040
imp 10365 89
imp 10366 89
imp 269 10367
imp 10368 89
imp 10369 89
all 10370
imp 10371 89
imp 10372 89
all 10373
imp 10374 89
imp 2026 9766
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10375 10380
all 10381
spec 1096 112 2166
spec 10382 17 10383
spec 10361 5 10384
mp 10263 10385 2166
= 17 7905
imp 10387 89
imp 10355 10388
imp 10389 89
imp 10390 89
all 10391
= 728 8659
imp 10393 89
all 10394
imp 10395 89
+ 8664 127
= 17 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10396 10402
imp 10403 89
imp 10404 89
imp 10320 10405
imp 10406 89
imp 10407 89
imp 269 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
imp 8688 1308
all 10417
all 10418
= 315 8697
imp 10420 89
all 10421
imp 10422 89
+ 8702 112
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
imp 269 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
imp 10440 89
all 10441
imp 10442 89
imp 8948 2361
imp 10444 89
imp 10445 89
imp 269 10446
imp 10447 89
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
all 10452
imp 10453 89
imp 10454 9766
imp 10455 89
imp 10456 89
all 10457
imp 10458 89
imp 10443 10459
spec 9796 112 9797
spec 10460 5 10461
mp 10416 10462 2166
* 17 270
= 10464 1
mp 10387 2166 2166
intro 10466
intro 10467
mp 10389 2166 10468
intro 10469
dne 10470
subst 1468 17 7905 10471 5460
= 10464 9764
imp 8918 6683
imp 10474 89
imp 10475 89
imp 269 10476
imp 10477 89
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
all 10482
imp 10483 89
= 1340 1745
imp 10485 89
all 10486
imp 10487 89
+ 1750 399
= 17 10489
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 10488 10494
imp 10495 89
imp 10496 89
imp 8948 10497
imp 10498 89
imp 10499 89
imp 269 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
imp 10505 89
all 10506
imp 10507 89
imp 10454 1527
imp 10508 10509
imp 9473 104
imp 8990 10511
all 10512
spec 10513 5 2166
spec 10510 1 10514
= 112 400
imp 10516 89
imp 10484 10517
mp 10484 2166 2166
intro 10519
intro 10520
mp 10518 2166 10521
intro 10522
dne 10523
mp 10484 10515 10524
mp 10355 2166 2166
intro 10526
intro 10527
mp 10389 2166 10528
intro 10529
dne 10530
mp 10355 10525 10531
refl 400
law 10533
subst 10473 5 1 10532 10534
subst 10465 7905 17 10472 10535
mp 10516 2166 2166
intro 10537
intro 10538
mp 10518 2166 10539
intro 10540
dne 10541
subst 2161 400 17 10536 10542
mp 6096 2166 10543
intro 10544
gen 10545
mp 10392 10463 10546
intro 10547
dne 10548
mp 37 2166 10549
intro 10550
gen 10551
mp 10317 10386 10552
intro 10553
dne 10554
intro 10555
intro 10556
gen 10557
gen 10558
intro 10559
gen 10560
mp 10269 10311 10561
gen 10562
mp 1127 10239 10563
intro 10564
imp 10317 89
= 112 7905
imp 10567 89
imp 10355 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
* 729 17
s 10574
= 7 10575
imp 10576 89
all 10577
imp 10578 89
* 1 10575
+ 10580 5
= 112 10581
imp 10582 89
all 10583
imp 10584 89
imp 10585 89
imp 10579 10586
imp 10587 89
imp 10588 89
all 10589
= 399 282
imp 10591 89
all 10592
imp 10593 89
imp 10594 89
imp 280 10595
imp 10596 89
imp 10597 89
all 10598
imp 10599 89
all 10600
spec 515 5 2166
spec 10601 1 10602
spec 513 112 10603
= 127 9764
imp 10605 89
imp 10454 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
spec 10609 1 2166
= 127 262
imp 10613 89
all 10614
imp 10615 89
imp 10616 89
imp 260 10617
imp 10618 89
= 270 282
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 280 10624
imp 10625 89
= 270 1135
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 1134 10631
imp 10632 89
imp 10626 10633
imp 1208 10634
all 10635
all 10636
= 169 1213
imp 10638 89
all 10639
imp 10640 89
+ 1218 17
= 127 10642
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
imp 10641 10647
imp 10648 89
imp 10649 89
imp 10637 10650
imp 10651 89
imp 10652 89
imp 10619 10653
imp 10654 89
imp 10655 89
all 10656
imp 10657 89
spec 10353 17 2166
* 51 17
s 10660
= 238 10661
imp 10662 89
all 10663
imp 10664 89
* 1 10661
+ 10666 51
= 112 10667
imp 10668 89
all 10669
imp 10670 89
imp 10671 89
imp 10665 10672
imp 10673 89
* 294 127
s 10675
= 293 10676
imp 10677 89
all 10678
imp 10679 89
* 1 10676
+ 10681 291
= 399 10682
imp 10683 89
all 10684
imp 10685 89
imp 10686 89
imp 10680 10687
imp 10688 89
imp 892 10689
imp 1055 10690
all 10691
all 10692
imp 10693 10589
imp 10694 89
imp 10695 89
imp 10674 10696
imp 10697 89
spec 10656 5 2166
mp 10674 2166 2166
= 315 1743
imp 10701 89
all 10702
imp 10703 89
= 7 555
imp 10705 89
all 10706
imp 10707 89
* 1 555
+ 10709 5
= 270 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10708 10715
imp 10716 89
s 314
* 10718 399
s 10719
= 1130 10720
imp 10721 89
all 10722
imp 10723 89
* 1 10720
+ 10725 1128
= 270 10726
imp 10727 89
all 10728
imp 10729 89
imp 10730 89
imp 10724 10731
imp 10732 89
imp 10717 10733
imp 10704 10734
* 294 270
s 10736
= 1295 10737
imp 10738 89
all 10739
imp 10740 89
* 1 10737
+ 10742 1293
= 689 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 89
imp 10741 10748
imp 10749 89
imp 698 10750
imp 8688 10751
all 10752
spec 10753 5 2166
spec 10735 1 10754
= 3263 1741
imp 10756 89
all 10757
imp 10758 89
= 1790 5
imp 10760 89
all 10761
imp 10762 89
imp 10763 6994
imp 6144 10764
spec 8432 270 8433
spec 10765 933 10766
mp 1055 10767 2166
spec 102 270 2166
mp 10759 10768 10769
mp 9090 10755 10770
mp 892 10771 2166
intro 10772
intro 10773
gen 10774
gen 10775
mp 10693 2166 10776
mp 10588 10777 2166
intro 10778
mp 10695 10700 10779
intro 10780
mp 10698 10699 10781
intro 10782
mp 10658 10659 10783
intro 10784
mp 10355 2166 10785
* 9094 17
s 10787
= 983 10788
imp 10789 89
all 10790
imp 10791 89
* 1 10788
+ 10793 981
= 112 10794
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
imp 10792 10799
imp 10800 89
= 728 10788
imp 10802 89
all 10803
imp 10804 89
+ 10793 127
= 112 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
* 8657 112
s 10814
= 1340 10815
imp 10816 89
all 10817
imp 10818 89
* 1 10815
+ 10820 399
= 127 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
imp 10819 10826
imp 10827 89
= 7 10815
imp 10829 89
all 10830
imp 10831 89
+ 10820 5
= 127 10833
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 10832 10838
imp 10839 89
imp 10840 2161
imp 10828 10841
* 8695 127
s 10843
= 169 10844
imp 10845 89
all 10846
imp 10847 89
* 1 10844
+ 10849 17
= 399 10850
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
imp 10848 10855
imp 10856 89
= 7 10844
imp 10858 89
all 10859
imp 10860 89
+ 10849 5
= 399 10862
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10861 10867
imp 10868 89
imp 10869 104
imp 10857 10870
all 10871
= 169 555
imp 10873 89
all 10874
imp 10875 89
+ 10709 17
= 270 10877
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
imp 10876 10882
imp 10883 89
imp 10717 104
imp 10884 10885
all 10886
all 10887
= 689 633
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 631 10893
imp 10894 89
= 689 782
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 781 10900
imp 10901 89
imp 10902 104
imp 10895 10903
all 10904
all 10905
all 10906
spec 795 17 2166
spec 10907 5 10908
spec 10888 316 10909
spec 10872 112 10910
spec 10842 7905 10911
mp 10813 10912 2166
= 1340 729
imp 10914 89
all 10915
imp 10916 89
= 2031 933
imp 10918 89
all 10919
imp 10920 89
* 933 112
s 10922
= 7 10923
imp 10924 89
all 10925
imp 10926 89
* 1 10923
+ 10928 5
= 127 10929
imp 10930 89
all 10931
imp 10932 89
imp 10933 89
imp 10927 10934
imp 10935 89
= 905 10815
imp 10937 89
all 10938
imp 10939 89
+ 10820 903
= 127 10941
imp 10942 89
all 10943
imp 10944 89
imp 10945 89
imp 10940 10946
imp 10947 89
imp 10936 10948
imp 10921 10949
imp 9090 10690
all 10951
spec 10952 127 2166
spec 10950 1 10953
spec 92 316 2166
mp 10917 10954 10955
mp 10588 10956 2166
mp 10801 10913 10957
mp 10567 10786 10958
intro 10959
mp 10570 10612 10960
intro 10961
mp 10611 2166 10962
intro 10963
gen 10964
mp 10590 10604 10965
intro 10966
dne 10967
intro 10968
mp 1039 2166 2166
intro 10970
intro 10971
mp 1041 2166 10972
intro 10973
dne 10974
mp 1039 10969 10975
intro 10976
mp 940 2166 2166
intro 10978
intro 10979
mp 1041 2166 10980
intro 10981
dne 10982
mp 940 10977 10983
intro 10984
mp 1042 2166 2166
intro 10986
intro 10987
mp 1044 2166 10988
intro 10989
dne 10990
mp 1042 10985 10991
intro 10992
mp 269 2166 2166
intro 10994
intro 10995
mp 1044 2166 10996
intro 10997
dne 10998
mp 269 10993 10999
intro 11000
mp 1045 11001 2166
mp 10573 2166 11002
intro 11003
gen 11004
mp 1047 2166 11005
intro 11006
dne 11007
mp 10566 2166 11008
intro 11009
gen 11010
mp 1050 2166 11011
intro 11012
dne 11013
intro 11014
gen 11015
gen 11016
gen 11017
mp 1097 10565 11018
intro 11019
= 5 51
= 17 51
= 728 10661
imp 11023 89
all 11024
imp 11025 89
+ 10666 127
= 112 11027
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 11026 11032
imp 11033 89
= 7 10661
imp 11035 89
all 11036
imp 11037 89
+ 10666 5
= 112 11039
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
imp 11038 11044
imp 11045 89
imp 11046 3158
imp 11034 11047
* 51 112
s 11049
= 169 11050
imp 11051 89
all 11052
imp 11053 89
* 1 11050
+ 11055 17
= 127 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11054 11061
imp 11062 89
= 7 11050
imp 11064 89
all 11065
imp 11066 89
+ 11055 5
= 127 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11067 11073
imp 11074 89
imp 11075 104
imp 11063 11076
all 11077
= 270 633
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 631 11083
imp 11084 89
= 270 782
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 781 11090
imp 11091 89
imp 11092 104
imp 11085 11093
all 11094
all 11095
all 11096
spec 795 5 2166
spec 11097 1 11098
spec 793 0 11099
spec 11078 17 11100
spec 11048 51 11101
mp 1011 11102 2166
mp 269 11103 2166
intro 11104
mp 1011 2166 2166
intro 11106
intro 11107
mp 1013 2166 11108
intro 11109
dne 11110
mp 1011 11105 11111
intro 11112
mp 999 2166 2166
intro 11114
intro 11115
mp 1013 2166 11116
intro 11117
dne 11118
mp 999 11113 11119
intro 11120
mp 1014 2166 2166
intro 11122
intro 11123
mp 1016 2166 11124
intro 11125
dne 11126
mp 1014 11121 11127
intro 11128
mp 1016 2166 10996
intro 11130
dne 11131
mp 269 11129 11132
intro 11133
mp 1017 11134 2166
mp 11022 2166 11135
intro 11136
gen 11137
mp 1019 2166 11138
intro 11139
dne 11140
mp 11021 2166 11141
intro 11142
gen 11143
mp 1022 2166 11144
intro 11145
dne 11146
intro 11147
gen 11148
gen 11149
mp 1027 11020 11150
intro 11151
imp 1051 89
all 11153
imp 11154 89
imp 978 11155
all 11156
imp 1023 89
all 11158
imp 11159 89
ind 978
spec 11158 51 2166
mp 430 11162 8613
intro 11163
mp 11160 11161 11164
imp 9121 89
all 11166
imp 11167 89
spec 11166 7545 2166
* 112 270
s 11170
+ 11171 1
= 11172 9096
imp 11173 89
all 11174
imp 11175 89
+ 9101 11170
= 17 11177
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
imp 11176 11182
imp 11183 89
imp 11184 89
imp 9093 11185
imp 11186 89
imp 11187 89
imp 269 11188
imp 11189 89
imp 11190 89
all 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 1085 11196
* 112 689
s 11198
+ 11199 1
= 11200 946
imp 11201 89
all 11202
imp 11203 89
+ 951 11198
= 17 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11204 11210
imp 11211 89
imp 11212 89
imp 9144 11213
imp 11214 89
imp 11215 89
imp 269 11216
imp 11217 89
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
all 11222
imp 11223 89
imp 1157 11224
all 11225
spec 974 17 2166
spec 11226 5 11227
spec 11197 1 11228
mp 932 11229 2166
mp 971 11169 11230
intro 11231
mp 11168 2166 11232
intro 11233
gen 11234
mp 977 2166 11235
intro 11236
dne 11237
intro 11238
gen 11239
mp 11157 11165 11240
gen 11241
mp 980 11152 11242
intro 11243
* 127 270
s 11245
+ 11246 1
= 11247 9096
imp 11248 89
all 11249
imp 11250 89
+ 9101 11245
= 17 11252
imp 11253 89
all 11254
imp 11255 89
imp 11256 89
imp 11251 11257
imp 11258 89
imp 11259 89
imp 9093 11260
imp 11261 89
imp 11262 89
imp 269 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
all 11269
imp 11270 89
* 399 689
s 11272
+ 11273 1
= 11274 8659
imp 11275 89
all 11276
imp 11277 89
+ 8664 11272
= 17 11279
imp 11280 89
all 11281
imp 11282 89
imp 11283 89
imp 11278 11284
imp 11285 89
imp 11286 89
imp 10320 11287
imp 11288 89
imp 11289 89
imp 269 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
imp 11295 89
all 11296
imp 11297 89
= 7 552
imp 11299 89
all 11300
imp 11301 89
* 1 552
+ 11303 5
= 270 11304
imp 11305 89
all 11306
imp 11307 89
imp 11308 89
imp 11302 11309
imp 11310 89
imp 11311 289
imp 8650 11312
all 11313
all 11314
imp 11315 89
imp 11286 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 698 289
imp 8688 11324
all 11325
all 11326
imp 11327 89
imp 10431 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
imp 11335 89
* 17 127
= 868 837
imp 11338 89
all 11339
imp 11340 89
imp 11341 89
imp 835 11342
imp 11343 89
imp 11344 289
imp 274 11345
all 11346
all 11347
imp 11348 89
imp 331 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
all 11357
all 11358
spec 860 5 2166
spec 11359 1 11360
spec 858 314 11361
spec 11336 11337 11362
* 270 290
s 11364
+ 11365 1
= 11366 8697
imp 11367 89
all 11368
imp 11369 89
+ 8702 11364
= 17 11371
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
imp 11370 11376
imp 11377 89
imp 11378 89
imp 10419 11379
imp 11380 89
imp 11381 89
imp 269 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 8730 1975
all 11391
all 11392
* 689 868
s 11394
+ 11395 1
= 11396 8736
imp 11397 89
all 11398
imp 11399 89
+ 8741 11394
= 17 11401
imp 11402 89
all 11403
imp 11404 89
imp 11405 89
imp 11400 11406
imp 11407 89
imp 11408 89
imp 11393 11409
imp 11410 89
imp 11411 89
imp 269 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
= 112 262
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 260 11425
imp 11426 89
= 399 1300
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
imp 1299 11432
imp 11433 89
imp 10597 11434
imp 8688 11435
all 11436
all 11437
= 112 11371
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11370 11443
imp 11444 89
imp 11445 89
imp 11438 11446
imp 11447 89
imp 11448 89
imp 11427 11449
imp 11450 89
imp 11451 89
all 11452
imp 11453 89
spec 11418 5 2166
spec 11452 1 2166
= 238 11050
imp 11457 89
all 11458
imp 11459 89
+ 11055 51
= 127 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11460 11466
imp 11467 89
= 243 933
imp 11469 89
all 11470
imp 11471 89
= 243 1741
imp 11473 89
all 11474
imp 11475 89
* 51 127
s 11477
= 7 11478
imp 11479 89
all 11480
imp 11481 89
* 1 11478
+ 11483 5
= 399 11484
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 11482 11489
imp 11490 89
imp 11491 11046
imp 11476 11492
spec 11314 0 2166
spec 11493 51 11494
spec 435 399 2166
mp 11472 11495 11496
mp 11468 11497 2166
mp 269 2166 11498
= 5 689
imp 11500 89
* 294 399
s 11502
= 1130 11503
imp 11504 89
all 11505
imp 11506 89
* 1 11503
+ 11508 1128
= 270 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
imp 11507 11514
imp 11515 89
+ 294 1
= 11517 1743
imp 11518 89
all 11519
imp 11520 89
+ 10718 1
= 11522 2528
imp 11523 89
all 11524
imp 11525 89
* 10718 270
s 11527
= 7 11528
imp 11529 89
all 11530
imp 11531 89
* 1 11528
+ 11533 5
= 689 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 11532 11539
imp 11540 89
* 10718 127
s 11542
= 7 11543
imp 11544 89
all 11545
imp 11546 89
* 1 11543
+ 11548 5
= 399 11549
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
imp 11547 11554
imp 11555 89
imp 11541 11556
imp 11526 11557
* 1 290
imp 844 11311
imp 8730 11560
all 11561
spec 11562 6 2166
spec 11558 11559 11563
= 11522 6
imp 11565 89
all 11566
imp 11567 89
imp 6994 11568
spec 175 6 2166
spec 11569 689 11570
mp 1208 11571 2166
mp 11521 11564 11572
* 314 270
s 11574
= 7 11575
imp 11576 89
all 11577
imp 11578 89
* 1 11575
+ 11580 5
= 689 11581
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
imp 11579 11586
imp 11587 89
= 1295 11528
imp 11589 89
all 11590
imp 11591 89
+ 11533 1293
= 689 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 11592 11598
imp 11599 89
imp 11588 11600
imp 6164 11601
* 294 689
s 11603
= 1962 11604
imp 11605 89
all 11606
imp 11607 89
* 1 11604
+ 11609 1960
= 290 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11608 11615
imp 11616 89
imp 844 11617
imp 1720 11618
all 11619
spec 11620 5 2166
spec 11602 1 11621
mp 1208 11622 2166
all 11562
imp 8770 878
all 11625
all 11626
= 315 2528
imp 11628 89
all 11629
imp 11630 89
imp 789 11588
imp 11631 11632
imp 11627 11633
= 169 4105
imp 11635 89
all 11636
imp 11637 89
* 168 868
s 11639
= 7 11640
imp 11641 89
all 11642
imp 11643 89
* 1 11640
+ 11645 5
= 1292 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11644 11651
imp 11652 89
imp 11653 844
imp 11638 11654
all 11655
all 11656
imp 11311 844
imp 8730 11658
imp 11657 11659
all 11660
* 168 1292
s 11662
= 7 11663
imp 11664 89
all 11665
imp 11666 89
* 1 11663
+ 11668 5
= 1959 11669
imp 11670 89
all 11671
imp 11672 89
imp 11673 89
imp 11667 11674
imp 11675 89
imp 11676 877
imp 682 11677
all 11678
all 11679
imp 698 877
imp 885 11681
imp 11680 11682
all 11683
all 11684
* 168 1959
s 11686
= 7 11687
imp 11688 89
all 11689
imp 11690 89
* 1 11687
+ 11692 5
= 1721 11693
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
imp 11691 11698
imp 11699 89
= 1292 691
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
imp 688 11705
imp 11706 89
imp 11700 11707
imp 682 11708
all 11709
all 11710
= 290 808
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 806 11716
imp 11717 89
imp 11718 11653
imp 885 11719
imp 11711 11720
all 11721
all 11722
all 11723
* 168 1721
s 11725
= 7 11726
imp 11727 89
all 11728
imp 11729 89
* 1 11726
+ 11731 5
= 1800 11732
imp 11733 89
all 11734
imp 11735 89
imp 11736 89
imp 11730 11737
imp 11738 89
imp 11739 698
imp 682 11740
all 11741
all 11742
imp 892 11676
imp 885 11744
imp 11743 11745
all 11746
all 11747
all 11748
all 11749
= 3446 870
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
imp 867 11755
imp 11756 89
imp 11757 698
imp 682 11758
all 11759
all 11760
= 1721 691
imp 11762 89
all 11763
imp 11764 89
imp 11765 89
imp 688 11766
imp 11767 89
imp 892 11768
imp 885 11769
imp 11761 11770
all 11771
all 11772
all 11773
all 11774
all 11775
spec 901 399 2166
spec 11776 127 11777
spec 11750 112 11778
spec 11724 17 11779
spec 11685 1741 11780
spec 11661 5 11781
spec 11634 1 11782
mp 11624 11783 2166
mp 8650 11784 2166
mp 289 11785 2166
mp 11311 11623 11786
mp 11516 11573 11787
intro 11788
= 25 290
imp 11790 89
all 11791
imp 11792 89
imp 1528 6994
imp 121 11794
spec 210 5 2166
spec 11795 689 11796
= 315 6
imp 11798 89
all 11799
imp 11800 89
imp 11801 121
spec 459 5 2166
spec 11802 689 11803
mp 8650 11804 2166
mp 11793 11797 11805
mp 11501 11806 2166
mp 1208 11789 11807
mp 1142 2166 11808
intro 11809
* 17 1292
s 11811
+ 11812 1
s 6
* 11814 127
s 11815
= 11813 11816
imp 11817 89
all 11818
imp 11819 89
* 1 11816
+ 11821 11811
= 399 11822
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 11820 11827
imp 11828 89
subst 1487 5 689 2166 3812
* 8774 127
s 11831
= 1295 11832
imp 11833 89
all 11834
imp 11835 89
* 1 11832
+ 11837 1293
= 399 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11836 11843
imp 11844 89
* 1743 112
s 11846
= 7 11847
imp 11848 89
all 11849
imp 11850 89
* 1 11847
+ 11852 5
= 127 11853
imp 11854 89
all 11855
imp 11856 89
imp 11857 89
imp 11851 11858
imp 11859 89
= 1742 11847
imp 11861 89
all 11862
imp 11863 89
+ 11852 689
= 127 11865
imp 11866 89
all 11867
imp 11868 89
imp 11869 89
imp 11864 11870
imp 11871 89
* 2528 127
s 11873
= 1877 11874
imp 11875 89
all 11876
imp 11877 89
* 1 11874
+ 11879 290
= 399 11880
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
imp 11878 11885
imp 11886 89
= 7 11874
imp 11888 89
all 11889
imp 11890 89
+ 11879 5
= 399 11892
imp 11893 89
all 11894
imp 11895 89
imp 11896 89
imp 11891 11897
imp 11898 89
imp 11899 7849
imp 11887 11900
* 3644 399
s 11902
= 169 11903
imp 11904 89
all 11905
imp 11906 89
* 1 11903
+ 11908 17
= 270 11909
imp 11910 89
all 11911
imp 11912 89
imp 11913 89
imp 11907 11914
imp 11915 89
= 7 11903
imp 11917 89
all 11918
imp 11919 89
+ 11908 5
= 270 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11920 11926
imp 11927 89
imp 11928 104
imp 11916 11929
all 11930
= 169 11575
imp 11932 89
all 11933
imp 11934 89
+ 11580 17
= 689 11936
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 11935 11941
imp 11942 89
imp 11588 104
imp 11943 11944
all 11945
all 11946
= 290 633
imp 11948 89
all 11949
imp 11950 89
imp 11951 89
imp 631 11952
imp 11953 89
= 290 782
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 781 11959
imp 11960 89
imp 11961 104
imp 11954 11962
all 11963
all 11964
all 11965
spec 795 112 2166
spec 11966 17 11967
spec 11947 689 11968
spec 11931 270 11969
spec 11901 1 11970
* 1743 399
s 11972
= 1742 11973
imp 11974 89
all 11975
imp 11976 89
* 1 11973
+ 11978 689
= 270 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11977 11984
imp 11985 89
= 1877 1743
imp 11987 89
all 11988
imp 11989 89
= 2529 2528
imp 11991 89
all 11992
imp 11993 89
* 2528 270
s 11995
= 7 11996
imp 11997 89
all 11998
imp 11999 89
* 1 11996
+ 12001 5
= 689 12002
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 12000 12007
imp 12008 89
imp 12009 11899
imp 11994 12010
spec 11562 689 2166
spec 12011 270 12012
spec 92 1741 2166
mp 11990 12013 12014
mp 11986 12015 2166
mp 11872 11971 12016
= 169 596
imp 12018 89
all 12019
imp 12020 89
* 1 596
+ 12022 17
= 399 12023
imp 12024 89
all 12025
imp 12026 89
imp 12027 89
imp 12021 12028
imp 12029 89
subst 12030 5 689 2166 2166
mp 11860 12017 12031
subst 11845 270 1 12032 2166
subst 11829 689 5 11830 12033
mp 1142 2166 12034
intro 12035
mp 11501 11810 12036
intro 12037
dne 12038
intro 12039
intro 12040
gen 12041
gen 12042
mp 10320 2166 12043
mp 11286 12044 2166
intro 12045
mp 11289 11499 12046
intro 12047
mp 11292 11456 12048
intro 12049
mp 11454 11455 12050
intro 12051
intro 12052
mp 11315 2166 2166
intro 12054
intro 12055
mp 11317 2166 12056
intro 12057
dne 12058
mp 11315 12053 12059
intro 12060
mp 11286 2166 2166
intro 12062
intro 12063
mp 11317 2166 12064
intro 12065
dne 12066
mp 11286 12061 12067
intro 12068
mp 11318 12069 2166
mp 11420 2166 12070
intro 12071
gen 12072
mp 11320 2166 12073
intro 12074
dne 12075
mp 11390 2166 12076
intro 12077
gen 12078
mp 11323 11363 12079
intro 12080
dne 12081
intro 12082
mp 331 2166 2166
intro 12084
intro 12085
mp 922 2166 12086
intro 12087
dne 12088
mp 331 12083 12089
intro 12090
mp 921 2166 2166
intro 12092
intro 12093
mp 922 2166 12094
intro 12095
dne 12096
mp 921 12091 12097
intro 12098
mp 923 2166 2166
intro 12100
intro 12101
mp 925 2166 12102
intro 12103
dne 12104
mp 923 12099 12105
intro 12106
mp 925 2166 10996
intro 12108
dne 12109
mp 269 12107 12110
intro 12111
mp 926 12112 2166
mp 11298 2166 12113
intro 12114
gen 12115
mp 928 2166 12116
intro 12117
dne 12118
mp 11271 2166 12119
intro 12120
gen 12121
mp 931 2166 12122
intro 12123
dne 12124
intro 12125
gen 12126
gen 12127
gen 12128
mp 975 11244 12129
intro 12130
* 314 689
s 12132
= 7 12133
imp 12134 89
all 12135
imp 12136 89
* 1 12133
+ 12138 5
= 290 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12137 12144
imp 12145 89
imp 12146 89
all 12147
imp 877 89
all 12149
imp 12150 89
= 1292 282
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 280 12156
imp 12157 89
imp 12158 89
all 12159
imp 12160 89
all 12161
spec 515 270 2166
spec 12162 399 12163
spec 12151 5 12164
= 169 12133
imp 12166 89
all 12167
imp 12168 89
+ 12138 17
= 290 12170
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 12169 12175
imp 12176 89
* 316 290
s 12178
= 7 12179
imp 12180 89
all 12181
imp 12182 89
* 1 12179
+ 12184 5
= 868 12185
imp 12186 89
all 12187
imp 12188 89
imp 12189 89
imp 12183 12190
imp 12191 89
* 316 270
s 12193
= 169 12194
imp 12195 89
all 12196
imp 12197 89
* 1 12194
+ 12199 17
= 689 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12198 12205
imp 12206 89
= 7 12194
imp 12208 89
all 12209
imp 12210 89
+ 12199 5
= 689 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 12211 12217
imp 12218 89
imp 12219 104
imp 12207 12220
* 729 689
s 12222
= 169 12223
imp 12224 89
all 12225
imp 12226 89
* 1 12223
+ 12228 17
= 290 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12227 12234
imp 12235 89
= 7 12223
imp 12237 89
all 12238
imp 12239 89
+ 12228 5
= 290 12241
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 12240 12246
imp 12247 89
imp 12248 104
imp 12236 12249
all 12250
* 314 290
s 12252
= 169 12253
imp 12254 89
all 12255
imp 12256 89
* 1 12253
+ 12258 17
= 868 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12257 12264
imp 12265 89
= 7 12253
imp 12267 89
all 12268
imp 12269 89
+ 12258 5
= 868 12271
imp 12272 89
all 12273
imp 12274 89
imp 12275 89
imp 12270 12276
imp 12277 89
imp 12278 104
imp 12266 12279
all 12280
all 12281
= 1292 633
imp 12283 89
all 12284
imp 12285 89
imp 12286 89
imp 631 12287
imp 12288 89
= 1292 782
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
imp 781 12294
imp 12295 89
imp 12296 104
imp 12289 12297
all 12298
all 12299
all 12300
spec 795 399 2166
spec 12301 127 12302
spec 12282 17 12303
spec 12251 1 12304
spec 12221 5 12305
= 728 399
imp 12307 89
all 12308
imp 12309 89
imp 12192 12219
imp 12310 12311
imp 274 11654
all 12313
spec 12314 17 2166
spec 12312 1 12315
mp 8423 12316 2166
mp 12146 12317 2166
mp 10717 12306 12318
mp 10884 12319 2166
subst 12192 1 5 12320 2166
mp 12177 2166 12321
intro 12322
gen 12323
mp 12148 12165 12324
intro 12325
dne 12326
intro 12327
intro 12328
intro 12329
gen 12330
gen 12331
gen 12332
gen 12333
gen 12334
gen 12335
gen 12336
mp 902 12131 12337
intro 12338
imp 543 464
imp 379 12340
all 12341
+ 399 17
+ 12343 1
= 12344 5
imp 12345 89
all 12346
imp 12347 89
imp 12348 89
imp 12342 12349
imp 12350 89
imp 12351 89
imp 379 12352
imp 12353 89
imp 12354 89
all 12355
+ 4787 1
= 12357 5
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 467 12362
imp 12363 89
imp 12364 89
imp 379 12365
imp 12366 89
imp 12367 89
all 12368
imp 12369 89
spec 477 113 2166
spec 12370 5 12371
imp 877 289
imp 1055 12373
all 12374
all 12375
imp 12376 89
imp 1109 12377
imp 12378 89
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
all 12383
imp 12384 89
imp 844 815
imp 274 12386
all 12387
all 12388
imp 12389 89
all 12390
imp 1339 464
imp 379 12392
all 12393
imp 877 815
imp 1055 12395
all 12396
all 12397
imp 12398 89
all 12399
imp 12400 89
imp 6440 12401
imp 12394 12402
imp 379 12403
= 3263 5
imp 12405 89
all 12406
imp 12407 89
imp 11653 815
imp 682 12409
all 12410
all 12411
imp 12412 89
all 12413
imp 12414 89
imp 12408 12415
imp 467 12416
imp 379 12417
all 12418
= 1959 691
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 688 12424
imp 12425 89
imp 12426 815
imp 682 12427
all 12428
all 12429
imp 12430 89
all 12431
imp 12432 89
imp 10763 12433
imp 467 12434
imp 379 12435
all 12436
all 12437
spec 828 127 2166
spec 12438 112 12439
spec 12419 17 12440
spec 12404 1 12441
mp 379 12442 2166
mp 12342 12443 2166
= 1283 12343
imp 12445 89
all 12446
imp 12447 89
= 1899 4787
imp 12449 89
all 12450
imp 12451 89
imp 12361 6440
imp 12452 12453
= 3263 17
imp 12455 89
all 12456
imp 12457 89
imp 108 12408
imp 12458 12459
all 12460
spec 125 127 2166
spec 12461 7146 12462
spec 12454 1 12463
= 7146 7146
spec 12446 5 2166
refl 7146
law 12467
mp 12465 12466 12468
intro 12469
mp 12448 12464 12470
mp 12348 12471 2166
mp 8339 12444 12472
imp 11653 289
imp 1208 12474
all 12475
all 12476
imp 12477 89
imp 6650 12478
imp 12479 89
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
all 12484
imp 12485 89
* 729 112
s 12487
= 728 12488
imp 12489 89
all 12490
imp 12491 89
* 1 12488
+ 12493 127
= 5 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 12492 12499
imp 12500 89
= 127 11304
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 11302 12506
imp 12507 89
= 112 11304
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
imp 11302 12513
imp 12514 89
imp 12508 12515
imp 1055 12516
all 12517
all 12518
imp 12519 89
imp 12501 12520
imp 12521 89
imp 12522 89
all 12523
imp 1339 587
imp 379 12525
all 12526
imp 2030 668
imp 379 12528
all 12529
* 933 127
s 12531
= 169 12532
imp 12533 89
all 12534
imp 12535 89
* 1 12532
+ 12537 17
= 5 12538
imp 12539 89
all 12540
imp 12541 89
imp 12542 89
imp 12536 12543
imp 12544 89
= 399 691
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 688 12550
imp 12551 89
imp 12552 705
imp 1208 12553
all 12554
all 12555
imp 12556 89
imp 12545 12557
imp 12558 89
imp 12559 89
all 12560
imp 12561 89
imp 347 12562
imp 12530 12563
imp 664 12564
imp 347 547
imp 379 12566
all 12567
= 5 10877
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 10876 12573
imp 12574 89
= 270 837
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 835 12580
imp 12581 89
= 112 837
imp 12583 89
all 12584
imp 12585 89
imp 12586 89
imp 835 12587
imp 12588 89
imp 12582 12589
imp 682 12590
all 12591
all 12592
imp 12593 89
imp 12575 12594
imp 12595 89
imp 12596 89
all 12597
imp 12598 89
imp 543 12599
imp 12568 12600
imp 539 12601
all 12602
spec 721 1 2166
spec 720 5 12604
spec 12603 112 12605
spec 12565 17 12606
mp 247 12607 2166
mp 12527 12608 2166
= 12357 17
imp 12610 89
all 12611
imp 12612 89
= 113 4787
imp 12614 89
all 12615
imp 12616 89
= 128 4507
imp 12618 89
all 12619
imp 12620 89
= 4508 5
imp 12622 89
all 12623
imp 12624 89
imp 12625 800
imp 12621 12626
spec 8386 12343 8387
spec 12627 5 12628
+ 17 399
= 12630 12343
spec 12615 399 2166
spec 7185 399 7186
mp 12631 12632 12633
intro 12634
mp 12617 12629 12635
mp 12613 12636 2166
mp 117 12609 12637
= 2031 2260
imp 12639 89
all 12640
imp 12641 89
+ 2265 270
= 17 12643
imp 12644 89
all 12645
imp 12646 89
imp 12647 89
imp 12642 12648
imp 12649 89
imp 11676 289
imp 2255 12651
all 12652
all 12653
imp 12654 89
imp 12650 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
imp 12660 89
all 12661
imp 12662 89
spec 12661 1 2166
imp 877 12515
imp 1055 12665
all 12666
all 12667
imp 12668 89
imp 12501 12669
imp 12670 89
spec 12481 17 2166
mp 12501 2166 2166
= 399 11581
imp 12674 89
all 12675
imp 12676 89
imp 12677 89
imp 11579 12678
imp 12679 89
= 127 11581
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 11579 12685
imp 12686 89
imp 12680 12687
imp 6144 12688
= 399 837
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 835 12694
imp 12695 89
imp 12582 12696
imp 2255 12697
all 12698
spec 12699 5 2166
spec 12689 1 12700
mp 1055 12701 2166
* 314 868
s 12703
= 7 12704
imp 12705 89
all 12706
imp 12707 89
* 1 12704
+ 12709 5
= 1292 12710
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 12708 12715
imp 12716 89
imp 12717 12680
imp 6144 12718
imp 11676 12582
imp 2255 12720
all 12721
spec 12722 5 2166
spec 12719 1 12723
mp 1055 12724 2166
mp 877 12725 2166
mp 12508 12702 12726
intro 12727
intro 12728
gen 12729
gen 12730
mp 12668 12673 12731
intro 12732
mp 12671 12672 12733
intro 12734
mp 12483 12664 12735
intro 12736
intro 12737
mp 12519 2166 2166
intro 12739
intro 12740
mp 12521 2166 12741
intro 12742
dne 12743
mp 12519 12738 12744
intro 12745
intro 12673
intro 12747
mp 12521 2166 12748
intro 12749
dne 12750
mp 12501 12746 12751
intro 12752
mp 12522 12753 2166
mp 12663 2166 12754
intro 12755
gen 12756
mp 12524 12638 12757
intro 12758
dne 12759
mp 12486 2166 12760
intro 12761
gen 12762
mp 12391 12473 12763
intro 12764
dne 12765
intro 12766
mp 12348 2166 2166
intro 12768
intro 12769
mp 12350 2166 12770
intro 12771
dne 12772
mp 12348 12767 12773
intro 12774
mp 12342 2166 2166
intro 12776
intro 12777
mp 12350 2166 12778
intro 12779
dne 12780
mp 12342 12775 12781
intro 12782
mp 12351 2166 2166
intro 12784
intro 12785
mp 12353 2166 12786
intro 12787
dne 12788
mp 12351 12783 12789
intro 12790
mp 379 2166 2166
intro 12792
intro 12793
mp 12353 2166 12794
intro 12795
dne 12796
mp 379 12791 12797
intro 12798
mp 12354 12799 2166
mp 12385 2166 12800
intro 12801
gen 12802
mp 12356 12372 12803
intro 12804
dne 12805
gen 12806
gen 12807
gen 12808
gen 12809
mp 861 12339 12810
intro 12811
imp 844 12515
imp 7145 12813
all 12814
all 12815
imp 12816 89
all 12817
imp 12818 89
imp 347 12819
all 12820
= 25 17
imp 12822 89
all 12823
imp 12824 89
spec 12820 5 2166
spec 92 5 2166
mp 12825 12826 12827
intro 12828
= 169 316
imp 12830 89
all 12831
imp 12832 89
imp 12833 12813
all 12834
all 12835
imp 12836 89
all 12837
imp 12838 89
imp 594 12839
imp 12820 12840
all 12841
imp 398 816
all 12843
all 12844
imp 12845 89
all 12846
imp 12847 89
imp 2757 12848
ind 12820
= 0 282
imp 12851 89
all 12852
imp 12853 89
imp 12854 89
imp 280 12855
imp 12856 89
imp 11311 12857
imp 398 12858
all 12859
all 12860
spec 12846 0 2166
= 315 0
imp 12863 89
all 12864
imp 12865 89
imp 97 6994
imp 12866 12867
spec 8432 0 8433
spec 12868 5 12869
mp 398 12870 2166
mp 2757 12871 2764
mp 8418 8419 12872
intro 12873
dne 12874
intro 12875
intro 12876
gen 12877
gen 12878
mp 12861 12862 12879
intro 12880
intro 12881
mp 12849 12850 12882
mp 347 2166 2166
= 169 729
imp 12885 89
all 12886
imp 12887 89
imp 877 705
imp 12888 12889
all 12890
all 12891
imp 12892 89
all 12893
imp 12894 89
imp 11588 89
all 12896
imp 844 89
all 12898
imp 12899 89
= 868 282
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 280 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
all 12910
spec 515 399 2166
spec 12911 127 12912
spec 12900 5 12913
imp 11653 12589
imp 937 12915
all 12916
all 12917
imp 12918 89
all 12919
imp 12920 89
* 316 399
s 12922
= 169 12923
imp 12924 89
all 12925
imp 12926 89
* 1 12923
+ 12928 17
= 5 12929
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 12927 12934
imp 12935 89
imp 12696 12589
imp 274 12937
all 12938
all 12939
imp 12940 89
imp 12936 12941
imp 12942 89
imp 12943 89
all 12944
= 59 270
imp 12946 89
all 12947
imp 12948 89
imp 1339 12949
imp 379 12950
all 12951
* 729 270
s 12953
= 169 12954
imp 12955 89
all 12956
imp 12957 89
* 1 12954
+ 12959 17
= 5 12960
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 12958 12965
imp 12966 89
= 270 870
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 867 12972
imp 12973 89
= 112 870
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 867 12979
imp 12980 89
imp 12974 12981
imp 1055 12982
all 12983
all 12984
imp 12985 89
imp 12967 12986
imp 12987 89
imp 12988 89
all 12989
imp 12990 89
imp 1339 12991
imp 12952 12992
imp 1269 12993
= 59 689
imp 12995 89
all 12996
imp 12997 89
imp 347 12998
imp 379 12999
all 13000
= 5 12170
imp 13002 89
all 13003
imp 13004 89
imp 13005 89
imp 12169 13006
imp 13007 89
= 689 11646
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
imp 11644 13013
imp 13014 89
= 112 11646
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 11644 13020
imp 13021 89
imp 13015 13022
imp 682 13023
all 13024
all 13025
imp 13026 89
imp 13008 13027
imp 13028 89
imp 13029 89
all 13030
imp 13031 89
imp 2030 13032
imp 13001 13033
imp 1932 13034
all 13035
= 290 691
imp 13037 89
all 13038
imp 13039 89
imp 13040 89
imp 688 13041
imp 13042 89
imp 13043 705
imp 682 13044
all 13045
all 13046
imp 13047 89
imp 678 13048
imp 13049 89
imp 13050 89
all 13051
imp 13052 89
imp 347 13053
imp 671 13054
imp 664 13055
all 13056
all 13057
spec 721 5 2166
spec 13058 112 13059
spec 13036 17 13060
spec 12994 1 13061
mp 539 13062 2166
imp 2376 12949
imp 379 13064
spec 13065 1 2166
mp 379 13066 2166
= 128 270
imp 13068 89
all 13069
imp 13070 89
imp 8339 108
imp 4781 13072
spec 125 1 2166
spec 124 112 13074
spec 13073 399 13075
mp 543 13076 2166
mp 13071 13077 2166
mp 2030 13067 13078
intro 13079
intro 13080
gen 13081
mp 550 13063 13082
= 3263 127
imp 13084 89
all 13085
imp 13086 89
imp 10763 108
imp 11793 13088
spec 124 270 13074
spec 13089 112 13090
* 316 689
s 13092
= 7 13093
imp 13094 89
all 13095
imp 13096 89
* 1 13093
+ 13098 5
= 290 13099
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 13097 13104
imp 13105 89
imp 13106 1876
imp 877 2527
all 13108
imp 12158 3643
all 13110
all 13111
spec 726 270 2166
spec 13112 399 13113
spec 13109 17 13114
spec 13107 1 13115
mp 11588 13116 2166
mp 2376 13091 13117
mp 13087 13118 2166
mp 543 13083 13119
imp 11676 12981
imp 9090 13121
all 13122
all 13123
imp 13124 89
all 13125
imp 13126 89
spec 13125 1 2166
= 5 399
imp 13129 89
= 315 689
imp 13131 89
all 13132
imp 13133 89
= 270 12271
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 12270 13139
imp 13140 89
= 127 12271
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 12270 13146
imp 13147 89
imp 13141 13148
imp 13134 13149
= 399 11646
imp 13151 89
all 13152
imp 13153 89
imp 13154 89
imp 11644 13155
imp 13156 89
imp 13015 13157
imp 1208 13158
all 13159
spec 13160 5 2166
spec 13150 1 13161
mp 274 13162 2166
* 314 1292
s 13164
= 7 13165
imp 13166 89
all 13167
imp 13168 89
* 1 13165
+ 13170 5
= 1959 13171
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
imp 13169 13176
imp 13177 89
imp 13178 13141
imp 13134 13179
imp 11700 13015
imp 1208 13181
all 13182
spec 13183 5 2166
spec 13180 1 13184
mp 274 13185 2166
mp 11653 13186 2166
mp 12696 13163 13187
intro 13188
spec 11795 399 11796
spec 11802 399 11803
mp 937 13191 2166
mp 1909 13190 13192
mp 13130 13193 2166
mp 274 13189 13194
mp 12589 2166 13195
intro 13196
* 6 290
s 13198
= 169 13199
imp 13200 89
all 13201
imp 13202 89
* 1 13199
+ 13204 17
= 127 13205
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 13203 13210
imp 13211 89
subst 1487 5 399 2166 3812
* 933 868
s 13214
= 7 13215
imp 13216 89
all 13217
imp 13218 89
* 1 13215
+ 13220 5
= 1292 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13219 13226
imp 13227 89
* 1741 290
s 13229
= 7 13230
imp 13231 89
all 13232
imp 13233 89
* 1 13230
+ 13235 5
= 127 13236
imp 13237 89
all 13238
imp 13239 89
imp 13240 89
imp 13234 13241
imp 13242 89
= 728 13215
imp 13244 89
all 13245
imp 13246 89
+ 13220 127
= 1292 13248
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 13247 13253
imp 13254 89
* 1741 1292
s 13256
= 1340 13257
imp 13258 89
all 13259
imp 13260 89
* 1 13257
+ 13262 399
= 1959 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
imp 13261 13268
imp 13269 89
= 7 13257
imp 13271 89
all 13272
imp 13273 89
+ 13262 5
= 1959 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13274 13280
imp 13281 89
imp 13282 2161
imp 13270 13283
* 1743 1959
s 13285
= 169 13286
imp 13287 89
all 13288
imp 13289 89
* 1 13286
+ 13291 17
= 1721 13292
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 13290 13297
imp 13298 89
= 7 13286
imp 13300 89
all 13301
imp 13302 89
+ 13291 5
= 1721 13304
imp 13305 89
all 13306
imp 13307 89
imp 13308 89
imp 13303 13309
imp 13310 89
imp 13311 104
imp 13299 13312
all 13313
* 314 1721
s 13315
= 169 13316
imp 13317 89
all 13318
imp 13319 89
* 1 13316
+ 13321 17
= 1800 13322
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 13320 13327
imp 13328 89
= 7 13316
imp 13330 89
all 13331
imp 13332 89
+ 13321 5
= 1800 13334
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 13333 13339
imp 13340 89
imp 13341 104
imp 13329 13342
all 13343
all 13344
= 3446 633
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 631 13350
imp 13351 89
= 3446 782
imp 13353 89
all 13354
imp 13355 89
imp 13356 89
imp 781 13357
imp 13358 89
imp 13359 104
imp 13352 13360
all 13361
all 13362
all 13363
spec 795 868 2166
spec 13364 290 13365
spec 13345 399 13366
spec 13314 112 13367
spec 13284 1 13368
mp 13255 13369 2166
mp 13228 13370 2166
subst 13243 112 1 13371 2166
intro 13372
* 6 1292
s 13374
= 169 13375
imp 13376 89
all 13377
imp 13378 89
* 1 13375
+ 13380 17
= 1959 13381
imp 13382 89
all 13383
imp 13384 89
imp 13385 89
imp 13379 13386
imp 13387 89
refl 399
law 13389
subst 7473 399 5 13213 13390
subst 13388 5 399 13391 2166
mp 13228 13373 13392
subst 13212 399 5 13213 13393
mp 12589 2166 13394
intro 13395
mp 13130 13197 13396
intro 13397
dne 13398
intro 13399
intro 13400
gen 13401
gen 13402
mp 12918 13128 13403
intro 13404
intro 13405
mp 12940 2166 2166
intro 13407
intro 13408
mp 12942 2166 13409
intro 13410
dne 13411
mp 12940 13406 13412
intro 13413
mp 12936 2166 2166
intro 13415
intro 13416
mp 12942 2166 13417
intro 13418
dne 13419
mp 12936 13414 13420
intro 13421
mp 12943 13422 2166
mp 13127 2166 13423
intro 13424
gen 13425
mp 12945 13120 13426
intro 13427
dne 13428
mp 12921 2166 13429
intro 13430
gen 13431
mp 12897 12914 13432
intro 13433
dne 13434
mp 12895 2166 13435
intro 13436
gen 13437
mp 12818 12884 13438
intro 13439
dne 13440
intro 13441
= 25 168
imp 13443 89
all 13444
imp 13445 89
imp 186 108
imp 13446 13447
spec 124 193 13074
spec 13448 17 13449
spec 102 1 2166
mp 102 13450 13451
mp 594 13452 2166
mp 347 13442 13453
intro 13454
intro 13455
gen 13456
mp 12842 12883 13457
mp 12821 12829 13458
intro 13459
intro 13460
intro 13461
gen 13462
gen 13463
gen 13464
gen 13465
mp 829 12812 13466
intro 13467
+ 641 5
= 13469 399
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 781 13474
imp 13475 89
+ 641 17
= 13477 399
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 631 13482
imp 13483 89
= 315 12923
imp 13485 89
all 13486
imp 13487 89
* 12923 1
+ 13489 112
= 13490 270
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 13488 13495
imp 13496 89
= 7 12923
imp 13498 89
all 13499
imp 13500 89
+ 13489 5
= 13502 270
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
imp 13501 13507
imp 13508 89
imp 13509 1527
imp 13497 13510
* 12954 1
+ 13512 17
= 13513 689
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 12958 13518
imp 13519 89
= 7 12954
imp 13521 89
all 13522
imp 13523 89
+ 13512 5
= 13525 689
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13524 13530
imp 13531 89
imp 13532 104
imp 13520 13533
all 13534
= 752 290
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 751 13540
imp 13541 89
= 484 290
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 482 13547
imp 13548 89
imp 13549 104
imp 13542 13550
all 13551
all 13552
spec 771 127 2166
spec 13553 275 13554
spec 13535 5 13555
spec 13511 1 13556
+ 12928 5
= 270 13558
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 13501 13563
imp 13564 89
imp 13565 13509
* 684 1
+ 13567 5
= 13568 689
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 688 13573
imp 13574 89
imp 698 13575
all 13576
= 290 282
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 280 13582
imp 13583 89
= 498 290
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 280 13589
imp 13590 89
imp 13584 13591
all 13592
all 13593
spec 776 127 2166
spec 13594 112 13595
spec 13577 17 13596
spec 13566 5 13597
mp 640 13598 2166
mp 13484 13557 13599
spec 13566 1 13597
mp 789 13601 2166
mp 13476 13600 13602
intro 13603
intro 13604
gen 13605
gen 13606
gen 13607
gen 13608
gen 13609
mp 796 13468 13610
intro 13611
mp 280 2166 2166
intro 13613
intro 13614
mp 288 2166 13615
intro 13616
dne 13617
mp 280 2166 13618
mp 286 2166 2166
intro 13620
intro 13621
mp 288 2166 13622
intro 13623
dne 13624
spec 13479 1 2166
* 599 5
+ 13627 17
= 13628 1
subst 7445 127 282 2166 7852
= 13628 42
= 641 632
spec 66 276 2166
spec 13632 1 13633
refl 498
law 13635
subst 13631 497 281 13634 13636
subst 13629 282 127 13630 13637
mp 499 13626 13638
intro 13639
mp 13481 2166 13640
intro 13641
gen 13642
mp 285 13625 13643
intro 13644
dne 13645
mp 502 13619 13646
intro 13647
intro 13648
gen 13649
gen 13650
gen 13651
gen 13652
mp 777 13612 13653
intro 13654
imp 738 89
all 13656
+ 317 17
= 734 13658
= 7838 7184
imp 13660 6116
spec 7844 17 7845
spec 13661 317 13662
+ 10574 127
= 13664 1
= 270 1
* 729 1
+ 13667 112
+ 10574 112
= 13668 13669
imp 347 1527
imp 121 13671
spec 214 5 2166
spec 13672 1 13673
= 315 729
imp 13675 89
all 13676
imp 13677 89
= 728 933
imp 13679 89
all 13680
imp 13681 89
+ 1059 112
= 13683 270
+ 13667 127
= 13685 270
imp 13686 204
imp 13684 13687
imp 13682 13688
= 1340 1741
imp 13690 89
all 13691
imp 13692 89
+ 1212 127
= 13694 689
* 933 1
+ 13696 399
= 13697 689
imp 13698 204
imp 13695 13699
imp 13693 13700
all 13701
= 2031 1743
imp 13703 89
all 13704
imp 13705 89
+ 2259 399
= 13707 290
* 1741 1
+ 13709 17
= 13710 290
imp 13711 204
imp 13708 13712
imp 13706 13713
all 13714
all 13715
= 728 2528
imp 13717 89
all 13718
imp 13719 89
+ 1744 112
= 13721 868
* 1743 1
+ 13723 17
= 13724 868
imp 13725 204
imp 13722 13726
imp 13720 13727
all 13728
all 13729
all 13730
all 7773
spec 746 399 2166
spec 13732 127 13733
spec 13731 17 13734
spec 13716 112 13735
spec 13702 1 13736
spec 13689 5 13737
mp 13678 13738 2166
mp 738 13739 2166
mp 735 13740 2166
mp 108 13674 13741
= 1340 933
imp 13743 89
all 13744
imp 13745 89
= 13664 270
= 13668 270
imp 13748 347
imp 13747 13749
imp 13746 13750
= 2031 1741
imp 13752 89
all 13753
imp 13754 89
+ 1212 399
= 13756 689
+ 13696 127
= 13758 689
imp 13759 204
imp 13757 13760
imp 13755 13761
all 13762
= 1742 1743
imp 13764 89
all 13765
imp 13766 89
+ 2259 270
= 13768 290
imp 13769 13712
imp 13767 13770
all 13771
all 13772
spec 13731 112 13734
spec 13773 17 13774
spec 13763 5 13775
spec 13751 1 13776
mp 733 13777 2166
mp 735 13778 2166
mp 738 13779 2166
mp 204 13742 13780
subst 1487 5 1 13781 3812
subst 5677 1 5 13782 5679
refl 13658
law 13784
subst 13670 5 1 13783 13785
= 1 13683
refl 737
law 13788
subst 13787 737 399 2166 13789
subst 13666 737 13658 13786 13790
subst 13665 399 13658 13791 2166
mp 13659 13663 13792
mp 6096 2166 13793
intro 13794
gen 13795
mp 13657 2166 13796
intro 13797
dne 13798
mp 37 2166 13799
intro 13800
gen 13801
mp 755 2166 13802
intro 13803
dne 13804
intro 13805
mp 763 2166 2166
intro 13807
intro 13808
mp 765 2166 13809
intro 13810
dne 13811
mp 763 13806 13812
intro 13813
mp 482 2166 2166
intro 13815
intro 13816
mp 765 2166 13817
intro 13818
dne 13819
mp 482 13814 13820
intro 13821
mp 766 13822 2166
intro 13823
mp 756 2166 2166
intro 13825
intro 13826
mp 758 2166 13827
intro 13828
dne 13829
mp 756 13824 13830
intro 13831
intro 8120
intro 13833
mp 758 2166 13834
intro 13835
dne 13836
mp 751 13832 13837
intro 13838
mp 759 13839 2166
intro 13840
intro 13841
gen 13842
gen 13843
gen 13844
gen 13845
mp 772 13655 13846
intro 13847
s 13664
+ 13849 1
= 13850 13664
imp 13851 89
all 13852
imp 13853 89
spec 181 734 2166
+ 13683 1
= 13856 13664
imp 13857 89
all 13858
imp 13859 89
= 13850 13683
imp 13861 89
all 13862
imp 13863 89
+ 10922 399
s 13865
+ 13866 1
* 933 17
+ 13868 127
= 13867 13869
imp 13870 89
all 13871
imp 13872 89
+ 13869 1
= 13874 5
imp 13875 89
all 13876
imp 13877 89
= 13867 5
imp 13879 89
all 13880
imp 13881 89
imp 13878 13882
imp 13873 13883
* 1741 127
+ 13885 270
s 13886
+ 13887 1
= 13888 17
imp 13889 89
all 13890
imp 13891 89
= 13888 5
imp 13893 89
all 13894
imp 13895 89
imp 108 13896
imp 13892 13897
all 13898
s 734
spec 125 13900 2166
spec 13899 737 13901
spec 13884 734 13902
+ 10574 729
+ 13904 1
= 13905 13683
imp 13906 89
all 13907
imp 13908 89
= 13850 13904
imp 13910 89
all 13911
imp 13912 89
+ 10922 933
= 13867 13914
imp 13915 89
all 13916
imp 13917 89
+ 13914 1
= 13919 5
imp 13920 89
all 13921
imp 13922 89
imp 13923 13882
imp 13918 13924
+ 317 316
spec 13899 13926 13901
spec 13925 737 13927
+ 10574 316
+ 13929 1
= 13930 13904
imp 13931 89
all 13932
imp 13933 89
= 13850 13929
imp 13935 89
all 13936
imp 13937 89
+ 10922 729
= 13867 13939
imp 13940 89
all 13941
imp 13942 89
+ 13939 1
= 13944 5
imp 13945 89
all 13946
imp 13947 89
imp 13948 13882
imp 13943 13949
+ 317 314
spec 13899 13951 13901
spec 13950 13926 13952
= 13900 13951
= 13849 1
imp 13955 13882
spec 110 13900 2166
spec 13956 13951 13957
= 1 13929
addS 317 112
law 13960
refl 13951
law 13962
subst 13959 13951 13900 13961 13963
mp 13954 13958 13964
mp 13938 13953 13965
+ 10574 1
= 13967 10574
imp 13968 89
all 13969
imp 13970 89
+ 10922 1
= 13972 10922
imp 13973 89
all 13974
imp 13975 89
+ 10922 5
= 13944 13977
imp 13978 89
all 13979
imp 13980 89
imp 6930 13981
imp 13976 13982
+ 13885 1
= 13984 13885
imp 13985 89
all 13986
imp 13987 89
+ 13885 17
+ 13989 1
+ 13885 5
= 13990 13991
imp 13992 89
all 13993
imp 13994 89
imp 108 13995
imp 13988 13996
all 13997
+ 11972 1
= 13999 112
imp 14000 89
all 14001
imp 14002 89
+ 11972 17
+ 14004 1
= 14005 135
imp 14006 89
all 14007
imp 14008 89
imp 108 14009
imp 14003 14010
all 14011
all 14012
spec 144 317 2166
spec 14013 317 14014
spec 13998 314 14015
spec 13983 316 14016
spec 92 317 2166
mp 13971 14017 14018
mp 733 14019 2166
mp 13934 13966 14020
mp 13913 13928 14021
+ 1059 1
= 14023 13683
imp 14024 89
all 14025
imp 14026 89
= 13905 1059
imp 14028 89
all 14029
imp 14030 89
= 13919 13868
imp 14032 89
all 14033
imp 14034 89
+ 13868 1
= 14036 5
imp 14037 89
all 14038
imp 14039 89
imp 14040 13923
imp 14035 14041
+ 13885 1741
+ 14043 1
= 14044 17
imp 14045 89
all 14046
imp 14047 89
= 14044 5
imp 14049 89
all 14050
imp 14051 89
imp 108 14052
imp 14048 14053
all 14054
spec 125 13926 2166
spec 14055 736 14056
spec 14042 737 14057
* 729 168
+ 14059 1
= 14060 1059
imp 14061 89
all 14062
imp 14063 89
= 13905 14059
imp 14065 89
all 14066
imp 14067 89
* 933 314
= 13919 14069
imp 14070 89
all 14071
imp 14072 89
+ 14069 1
= 14074 5
imp 14075 89
all 14076
imp 14077 89
imp 14078 13923
imp 14073 14079
* 316 6
spec 14055 14081 14056
spec 14080 736 14082
= 13926 14081
= 13904 1
imp 14085 13923
spec 110 13926 2166
spec 14086 14081 14087
= 1 14059
mulS 316 5
law 14090
refl 14081
law 14092
subst 14089 14081 13926 14091 14093
mp 14084 14088 14094
mp 14068 14083 14095
= 14074 1212
imp 14097 89
all 14098
imp 14099 89
imp 6994 14100
imp 10921 14101
= 1742 1741
imp 14103 89
all 14104
imp 14105 89
* 1741 17
+ 14107 1
= 14108 2259
imp 14109 89
all 14110
imp 14111 89
imp 108 14112
imp 14106 14113
all 14114
= 1877 112
imp 14116 89
all 14117
imp 14118 89
* 1743 17
+ 14120 1
= 14121 148
imp 14122 89
all 14123
imp 14124 89
imp 108 14125
imp 14119 14126
all 14127
all 14128
spec 157 316 2166
spec 14129 316 14130
spec 14115 6 14131
spec 14102 1 14132
mp 10917 14133 10955
mp 186 14134 2166
mp 14064 14096 14135
mp 14031 14058 14136
= 737 737
spec 14025 17 2166
mp 14138 14139 13789
intro 14140
mp 14027 14137 14141
mp 13909 14022 14142
mp 13864 13903 14143
= 737 734
= 13683 1
imp 14146 13878
spec 110 737 2166
spec 14147 734 14148
= 1 13664
refl 734
law 14151
subst 14150 734 399 2166 14152
subst 14146 399 734 14153 2166
mp 14145 14149 14154
mp 13860 14144 14155
mp 13854 13855 14156
intro 14157
mp 186 14158 7007
intro 14159
dne 14160
intro 14161
intro 14162
intro 14163
gen 14164
gen 14165
gen 14166
gen 14167
gen 14168
gen 14169
mp 747 13848 14170
intro 14171
+ 5 281
= 14173 127
spec 4779 281 2166
* 5 599
+ 17 14176
= 14177 1
spec 3212 281 3213
subst 14178 282 127 13630 14179
mp 14174 14175 14180
intro 14181
mp 4781 2166 14182
intro 14183
gen 14184
mp 285 13625 14185
intro 14186
dne 14187
intro 14188
gen 14189
gen 14190
gen 14191
gen 14192
mp 727 14172 14193
intro 14194
s 7797
* 14196 1
* 12923 17
s 14198
= 14197 14199
imp 14200 89
all 14201
imp 14202 89
imp 1543 14203
all 14204
imp 14205 89
all 14206
imp 204 547
imp 379 14208
all 14209
* 6 270
s 14211
* 14212 1
* 11575 17
s 14214
= 14213 14215
imp 14216 89
all 14217
imp 14218 89
imp 594 14219
all 14220
imp 14221 89
all 14222
imp 14223 89
imp 14210 14224
imp 539 14225
spec 613 17 2166
spec 14226 5 14227
mp 664 14228 2166
mp 671 14229 2166
+ 12928 112
= 5 14231
imp 14232 89
all 14233
imp 14234 89
imp 14235 89
imp 13488 14236
imp 14237 89
imp 844 12589
imp 274 14239
all 14240
all 14241
imp 14242 89
imp 14238 14243
imp 14244 89
imp 14245 89
all 14246
imp 14247 89
s 13627
* 598 399
+ 14250 17
* 14249 14251
+ 399 14252
= 14253 633
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
imp 631 14258
imp 14259 89
* 12954 112
s 14261
* 12953 689
+ 14263 127
* 14262 14264
+ 689 14265
= 14266 691
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 688 14271
imp 14272 89
imp 698 14273
imp 682 14274
all 14275
all 14276
imp 14277 89
imp 14260 14278
imp 14279 89
s 497
* 275 127
+ 14282 5
* 14281 14283
+ 127 14284
spec 14246 14285 2166
= 25 598
imp 14287 89
all 14288
imp 14289 89
imp 121 11801
spec 175 5 2166
spec 14291 275 14292
= 128 598
imp 14294 89
all 14295
imp 14296 89
imp 8339 121
imp 5476 14298
spec 6620 112 6621
spec 14299 275 14300
mp 3193 14301 2166
+ 11477 1
= 14303 598
imp 14304 89
all 14305
imp 14306 89
= 128 11477
imp 14308 89
all 14309
imp 14310 89
* 51 399
= 1283 14312
imp 14313 89
all 14314
imp 14315 89
+ 14312 1
= 14317 5
imp 14318 89
all 14319
imp 14320 89
imp 14321 8339
imp 14316 14322
imp 108 6440
imp 1903 14324
all 14325
spec 125 112 2166
spec 14326 11049 14327
spec 14323 275 14328
= 112 11049
spec 8359 11049 8360
= 1 11477
spec 56 112 2166
refl 11049
law 14334
subst 14332 11049 112 14333 14335
mp 14330 14331 14336
mp 14311 14329 14337
= 14317 317
imp 14339 89
all 14340
imp 14341 89
imp 8339 14342
imp 7683 14343
= 243 729
imp 14345 89
all 14346
imp 14347 89
+ 10660 1
= 14349 1059
imp 14350 89
all 14351
imp 14352 89
imp 108 14353
imp 14348 14354
all 14355
= 14349 148
imp 14357 89
all 14358
imp 14359 89
imp 108 14360
imp 664 14361
all 14362
all 14363
spec 157 51 2166
spec 14364 168 14365
spec 14356 112 14366
spec 14344 112 14367
spec 435 17 2166
mp 7679 14368 14369
mp 5198 14370 5445
mp 14307 14338 14371
mp 14297 14302 14372
mp 14290 14293 14373
mp 631 2166 14374
* 1 14283
+ 14376 127
* 14377 276
+ 14378 5
= 14285 14379
spec 14255 14377 2166
s 641
* 14382 14251
+ 399 14383
* 1 14251
+ 14385 399
* 14386 599
+ 14387 17
= 14384 14388
s 13489
* 12922 270
+ 14391 5
* 14390 14392
+ 270 14393
* 1 14392
+ 14395 270
* 14396 12923
+ 14397 5
= 14394 14398
all 14399
s 13512
* 12953 17
+ 14402 5
* 14401 14403
+ 17 14404
* 1 14403
+ 14406 17
* 14407 12954
+ 14408 5
= 14405 14409
all 14410
all 14411
spec 626 275 2166
spec 14412 127 14413
spec 14400 5 14414
spec 14389 1 14415
mp 14380 14381 14416
intro 14417
mp 14257 14375 14418
intro 14419
mp 14260 2166 14420
= 13567 14265
imp 14422 89
all 14423
imp 14424 89
* 12133 1
= 14426 5
imp 14427 89
all 14428
imp 14429 89
= 4543 12170
imp 14431 89
all 14432
imp 14433 89
imp 14434 89
imp 12169 14435
imp 14436 89
imp 14430 14437
imp 12177 14438
+ 14391 112
* 14199 14440
= 169 12179
imp 14442 89
all 14443
imp 14444 89
+ 12184 17
= 868 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14445 14451
imp 14452 89
* 12179 1
= 14454 5
imp 14455 89
all 14456
imp 14457 89
= 4565 14446
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14445 14463
imp 14464 89
imp 14458 14465
imp 14453 14466
all 14467
= 169 12704
imp 14469 89
all 14470
imp 14471 89
+ 12709 17
= 1292 14473
imp 14474 89
all 14475
imp 14476 89
imp 14477 89
imp 14472 14478
imp 14479 89
* 12704 1
= 14481 5
imp 14482 89
all 14483
imp 14484 89
+ 1292 5
= 14486 14473
imp 14487 89
all 14488
imp 14489 89
imp 14490 89
imp 14472 14491
imp 14492 89
imp 14485 14493
imp 14480 14494
all 14495
all 14496
= 1959 633
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 631 14502
imp 14503 89
+ 1959 5
= 14505 633
imp 14506 89
all 14507
imp 14508 89
imp 14509 89
imp 631 14510
imp 14511 89
imp 645 14512
imp 14504 14513
all 14514
all 14515
all 14516
spec 659 270 2166
spec 14517 399 14518
spec 14497 5 14519
spec 14468 1 14520
spec 14439 14441 14521
mp 698 14522 2166
= 13567 14262
imp 14524 89
all 14525
imp 14526 89
* 933 689
s 14528
* 14529 127
s 14530
= 14426 14531
imp 14532 89
all 14533
imp 14534 89
* 14531 5
= 14426 14536
imp 14537 89
all 14538
imp 14539 89
imp 14535 14540
= 14454 17
imp 14542 89
all 14543
imp 14544 89
= 14454 69
imp 14546 89
all 14547
imp 14548 89
imp 14545 14549
all 14550
spec 456 14196 2166
spec 14551 14199 14552
spec 14541 14440 14553
* 6 689
s 14555
* 14556 1
= 14557 14531
imp 14558 89
all 14559
imp 14560 89
imp 1776 14561
spec 14562 5 2166
mp 682 14563 2166
mp 14527 14554 14564
mp 14425 14523 14565
intro 14566
intro 14567
gen 14568
gen 14569
mp 14277 14421 14570
intro 14571
mp 14280 14286 14572
intro 14573
mp 14248 2166 14574
intro 14575
gen 14576
mp 14207 14230 14577
intro 14578
dne 14579
intro 14580
intro 14581
intro 14582
gen 14583
gen 14584
gen 14585
gen 14586
mp 722 14195 14587
intro 14588
mp 631 2166 2166
intro 14590
intro 14591
mp 639 2166 14592
intro 14593
dne 14594
mp 631 2166 14595
mp 637 2166 2166
intro 14597
intro 14598
mp 639 2166 14599
intro 14600
dne 14601
+ 270 17
= 14603 14231
imp 14604 89
all 14605
imp 14606 89
= 13489 17
imp 14608 89
all 14609
+ 689 112
+ 12959 127
= 14611 14612
imp 14613 89
all 14614
imp 14615 89
* 8 12923
+ 14617 112
= 14603 14618
spec 14614 8 2166
* 18 12954
+ 14621 127
= 7184 14622
* 5 12923
+ 14624 112
= 1 689
refl 270
law 14627
subst 14626 270 14625 2166 14628
* 17 12954
+ 14630 127
+ 14631 1
= 14632 14622
* 12954 5
= 1 14634
refl 13489
law 14636
subst 14635 13489 17 2166 14637
subst 1468 17 13489 14638 5460
+ 14631 14634
= 14640 1
* 127 399
* 1 14642
* 5 14642
+ 400 112
+ 14644 14645
+ 5 14646
+ 7905 14647
+ 14643 14648
+ 1 14649
= 1 14622
= 14622 1
+ 14644 400
+ 5 14653
+ 7905 14654
+ 14643 14655
+ 1 14656
+ 14657 112
* 399 270
* 5 14659
* 17 14659
+ 14661 10464
+ 17 14662
+ 981 14663
+ 14660 14664
+ 5 14665
+ 14666 127
= 14667 1
+ 14656 112
+ 1 14669
+ 14665 127
+ 5 14671
= 14672 8
= 14671 1
+ 14655 112
+ 14643 14675
+ 14664 127
+ 14660 14677
+ 14660 1
= 14678 14679
= 14677 1
+ 14654 112
+ 7905 14682
+ 14663 127
+ 981 14684
= 14685 8619
= 14684 1
+ 14653 112
+ 5 14688
+ 14662 127
+ 17 14690
= 14691 25
+ 14662 1
+ 10464 1
+ 14661 14694
= 14693 14695
* 270 689
* 112 14697
+ 14698 5
+ 14699 1
+ 14698 8
= 14700 14701
all 14702
spec 23 14644 2166
spec 14703 400 14704
spec 14696 112 14705
refl 14689
law 14707
subst 14692 14688 14646 14706 14708
+ 14663 1
+ 17 14693
= 14710 14711
+ 112 8
= 159 14713
all 14714
spec 23 5 2166
spec 14715 14653 14716
spec 14712 112 14717
subst 14687 14689 14647 14709 14718
refl 14683
law 14720
subst 14686 14682 14647 14719 14721
+ 14664 1
+ 981 14710
= 14723 14724
+ 8624 5
+ 14726 1
+ 8624 8
= 14727 14728
all 14729
spec 23 7905 2166
spec 14730 14654 14731
spec 14725 112 14732
subst 14681 14683 14648 14722 14733
refl 14676
law 14735
subst 14680 14675 14648 14734 14736
+ 14665 1
+ 14660 14723
= 14738 14739
* 17 14697
+ 14741 5
+ 14742 1
+ 14741 8
= 14743 14744
all 14745
spec 23 14643 2166
spec 14746 14655 14747
spec 14740 112 14748
subst 14674 14676 14649 14737 14749
refl 14670
law 14751
subst 14673 14669 14649 14750 14752
+ 14666 1
+ 5 14738
= 14754 14755
spec 23 1 2166
spec 22 14656 14757
spec 14756 112 14758
subst 14668 14670 14650 14753 14759
= 14622 7838
= 14621 1
+ 14642 399
+ 51 14763
* 13 14764
+ 14659 270
+ 51 14766
* 8300 14767
= 14768 1
+ 14643 7905
+ 1 14770
+ 14771 14654
+ 14660 981
+ 5 14773
+ 14774 14663
= 14775 1
+ 14770 14654
+ 1 14777
+ 14773 14663
+ 5 14779
= 14780 8
+ 14773 1
+ 14660 8619
= 14782 14783
spec 14746 7905 14747
spec 14784 14654 14785
refl 14778
law 14787
subst 14781 14777 14656 14786 14788
+ 14774 1
+ 5 14782
= 14790 14791
spec 22 14770 14757
spec 14792 14654 14793
subst 14776 14778 14657 14789 14794
* 1 14764
* 5 14764
+ 14796 14797
* 5 14767
* 17 14767
+ 14799 14800
= 14801 1
+ 14771 14797
+ 14774 14800
= 14804 14790
= 14800 1
* 5 51
* 5 14763
+ 14807 14808
* 17 14766
+ 7188 14810
= 14811 1
+ 5 14808
+ 17 14810
= 14814 25
+ 14659 1
* 17 14816
+ 14661 70
= 14817 14818
* 112 8
+ 148 445
= 14820 14821
all 14822
spec 74 5 2166
spec 14823 14642 14824
spec 14819 399 14825
refl 14813
law 14827
subst 14815 14808 14653 14826 14828
+ 1 14810
= 14811 14830
refl 14809
law 14832
subst 14831 14807 5 9706 14833
subst 14812 14813 14654 14829 14834
* 17 243
+ 7188 70
= 14836 14837
spec 14823 51 14824
spec 14838 14763 14839
subst 14806 14809 14654 14835 14840
refl 14803
law 14842
subst 14805 14797 14654 14841 14843
+ 1 14800
= 14801 14845
= 14799 1
* 1 14763
+ 52 14848
* 5 14766
+ 14807 14850
= 14851 1
+ 1 14848
+ 5 14850
= 14854 8
* 5 14816
+ 14660 59
= 14856 14857
spec 74 1 2166
spec 73 14642 14859
spec 14858 399 14860
refl 14853
law 14862
subst 14855 14848 14770 14861 14863
+ 1 14850
= 14851 14865
spec 53 1 2166
refl 14849
law 14868
subst 14866 52 1 14867 14869
subst 14852 14853 14771 14864 14870
* 5 243
+ 14807 59
= 14872 14873
spec 73 51 14859
spec 14874 14763 14875
subst 14847 14849 14771 14871 14876
refl 14798
law 14878
subst 14846 14796 14771 14877 14879
subst 14802 14803 14772 14844 14880
* 8300 1
+ 59 70
= 14882 14883
spec 80 1 2166
spec 79 5 14885
spec 14884 14764 14886
subst 14769 14798 14772 14881 14887
subst 14769 14772 14657 14795 14888
* 13 12923
* 8300 12954
= 14891 14882
= 12954 1
+ 14763 51
+ 14766 51
= 14895 1
+ 51 399
+ 14642 14897
+ 14659 243
+ 51 14816
= 14899 14900
+ 14697 8
+ 14697 1
+ 5 14903
= 14902 14904
all 14905
spec 34 14642 2166
spec 14906 51 14907
spec 14901 399 14908
+ 14642 10021
+ 270 51
+ 14659 14911
= 14912 14816
+ 1 270
= 1899 14914
spec 15 399 2166
spec 14915 51 14916
refl 14910
law 14918
subst 14913 10021 14897 14917 14919
+ 14766 1
+ 14659 1899
= 14921 14922
+ 14697 5
+ 14924 1
= 14925 14902
all 14926
spec 23 14642 2166
spec 14927 399 14928
spec 14923 51 14929
subst 14896 14910 14898 14920 14930
subst 14896 14898 14764 14909 14931
s 14763
= 1 14895
+ 14763 0
s 14935
+ 14766 0
s 14937
= 14938 193
add0 14763
law 14940
refl 14936
law 14942
subst 14939 14935 14763 14941 14943
addS 14763 0
law 14945
subst 14896 14936 14933 14944 14946
refl 14894
law 14948
subst 14934 14894 14933 14947 14949
= 12954 193
= 12953 1
* 10007 399
* 14897 270
= 14954 1
+ 399 14642
spec 14915 14642 14916
+ 14312 14642
* 51 270
+ 14959 14659
+ 1 14659
= 14960 14961
spec 56 399 2166
refl 14958
law 14964
subst 14962 14312 399 14963 14965
* 14897 1
+ 55 4737
= 14967 14968
spec 2676 127 2677
spec 14969 399 14970
subst 14955 14958 14956 14966 14971
subst 14955 14956 14763 14957 14972
= 12953 9764
= 729 1
= 1 10021
= 10021 1
+ 127 0
s 14978
= 9631 193
add0 127
law 14981
refl 14979
law 14983
subst 14980 14978 127 14982 14984
addS 127 0
law 14986
subst 14977 14979 316 14985 14987
refl 10019
law 14989
subst 14976 10019 316 14988 14990
subst 14975 10019 10007 10024 14991
refl 12922
law 14993
subst 14974 316 10007 14992 14994
subst 14952 14953 14763 14973 14995
refl 12923
law 14997
subst 14951 12922 14763 14996 14998
subst 14893 14933 14894 14950 14999
subst 14893 14894 14764 14932 15000
refl 14890
law 15002
subst 14892 12923 14764 15001 15003
= 14621 12959
spec 3212 1 3213
refl 14617
law 15007
subst 15005 8 13 15006 15008
subst 14762 14890 14765 15004 15009
subst 14762 14765 14657 14889 15010
refl 14618
law 15012
subst 14761 14617 14657 15011 15013
subst 14652 14658 14650 14760 15014
subst 14651 14618 14650 15015 15013
+ 14647 14771
+ 10464 127
+ 14661 15018
+ 17 15019
+ 15020 14774
= 15021 1
+ 7905 14646
+ 14643 15023
+ 1 15024
+ 5 15025
+ 981 15019
+ 14660 15027
+ 5 15028
+ 17 15029
= 15030 1
+ 5 15024
+ 1 15032
+ 17 15028
+ 5 15034
= 15035 8
= 15034 1
+ 5 15023
+ 14643 15038
+ 17 15027
+ 14660 15040
= 15041 14679
+ 17 8619
+ 981 25
= 15043 15044
+ 5 113
= 14713 15046
all 15047
spec 34 5 2166
spec 15048 7905 15049
spec 15045 14646 15050
refl 15039
law 15052
subst 15042 15038 14648 15051 15053
+ 17 14679
+ 14660 25
= 15055 15056
spec 15048 14643 15049
spec 15057 15023 15058
subst 15037 15039 14649 15054 15059
refl 15033
law 15061
subst 15036 15032 14649 15060 15062
spec 15048 1 15049
spec 32 15024 15064
subst 15031 15033 14650 15063 15065
+ 14646 14771
+ 5 15067
+ 15019 14774
+ 17 15069
= 15070 25
= 15069 1
+ 7905 14645
+ 14643 15073
+ 1 15074
+ 14644 15075
+ 981 15018
+ 14660 15077
+ 5 15078
+ 14661 15079
= 15080 1
+ 14644 15074
+ 1 15082
+ 14661 15078
+ 5 15084
= 15085 8
= 15084 1
+ 14644 15073
+ 14643 15088
+ 14661 15077
+ 14660 15090
= 15091 14679
+ 14661 8619
+ 14661 1
+ 981 15094
= 15093 15095
+ 14698 1
+ 5 15097
= 14701 15098
all 15099
spec 34 14644 2166
spec 15100 7905 15101
spec 15096 14645 15102
refl 15089
law 15104
subst 15092 15088 15023 15103 15105
+ 14661 14679
+ 14660 15094
= 15107 15108
spec 15100 14643 15101
spec 15109 15073 15110
subst 15087 15089 15024 15106 15111
refl 15083
law 15113
subst 15086 15082 15024 15112 15114
+ 14661 8
+ 5 15094
= 15116 15117
spec 15100 1 15101
spec 15118 15074 15119
subst 15081 15083 15025 15115 15120
+ 14645 14771
+ 14644 15122
+ 15018 14774
+ 14661 15124
= 15125 15094
= 15124 1
+ 7905 112
+ 14643 15128
+ 1 15129
+ 400 15130
+ 981 127
+ 14660 15132
+ 5 15133
+ 10464 15134
= 15135 1
+ 400 15129
+ 1 15137
+ 10464 15133
+ 5 15139
= 15140 8
= 15139 1
+ 400 15128
+ 14643 15143
+ 10464 15132
+ 14660 15145
= 15146 14679
+ 10464 8619
+ 981 14694
= 15148 15149
+ 11198 8
+ 11198 1
+ 5 15152
= 15151 15153
all 15154
spec 34 400 2166
spec 15155 7905 15156
spec 15150 112 15157
refl 15144
law 15159
subst 15147 15143 15073 15158 15160
+ 10464 14679
+ 14660 14694
= 15162 15163
spec 15155 14643 15156
spec 15164 15128 15165
subst 15142 15144 15074 15161 15166
refl 15138
law 15168
subst 15141 15137 15074 15167 15169
+ 10464 8
+ 5 14694
= 15171 15172
spec 15155 1 15156
spec 15173 15129 15174
subst 15136 15138 15075 15170 15175
+ 112 14771
+ 400 15177
+ 127 14774
+ 10464 15179
= 15180 14694
= 15179 1
+ 112 14770
+ 1 15183
+ 127 14773
+ 5 15185
= 15186 8
= 15185 1
+ 112 7905
+ 14643 15189
+ 127 981
+ 14660 15191
= 15192 14679
= 128 7838
spec 15 112 2166
spec 15194 7905 15195
refl 15190
law 15197
subst 15193 15189 15128 15196 15198
+ 127 14679
+ 14660 128
= 15200 15201
+ 399 8
+ 5 1283
= 15203 15204
all 15205
spec 34 112 2166
spec 15206 14643 15207
spec 15202 7905 15208
subst 15188 15190 15129 15199 15209
refl 15184
law 15211
subst 15187 15183 15129 15210 15212
spec 15206 1 15207
spec 10014 14770 15214
subst 15182 15184 15130 15213 15215
refl 15178
law 15217
subst 15181 15177 15130 15216 15218
+ 15018 1
+ 10464 128
= 15220 15221
+ 11198 5
+ 15223 1
= 15224 15151
all 15225
spec 23 400 2166
spec 15226 112 15227
spec 15222 14771 15228
subst 15127 15178 15131 15219 15229
subst 15127 15131 15075 15176 15230
refl 15123
law 15232
subst 15126 15122 15075 15231 15233
+ 15019 1
+ 14661 15220
= 15235 15236
spec 14703 14645 14704
spec 15237 14771 15238
subst 15072 15123 15076 15234 15239
subst 15072 15076 15025 15121 15240
refl 15068
law 15242
subst 15071 15067 15025 15241 15243
+ 15020 1
+ 17 15235
= 15245 15246
spec 14715 14646 14716
spec 15247 14771 15248
subst 15022 15068 15026 15244 15249
subst 15022 15026 14650 15066 15250
+ 14647 13489
+ 15020 14634
= 15253 15245
= 14634 1
* 14764 1
* 14767 5
= 15257 1
* 14763 1
+ 55 15259
* 14766 5
+ 255 15261
= 15262 1
+ 1 15259
+ 5 15261
= 15265 8
= 15261 1
* 14642 1
+ 15268 4737
* 14659 5
+ 15270 4601
= 15271 1
+ 14643 4737
+ 14660 4601
= 15274 14679
* 270 1
= 15276 9764
spec 66 399 2166
spec 15277 1 15278
refl 15273
law 15280
subst 15275 4737 7905 15279 15281
+ 1 4601
= 15271 15283
= 15270 1
* 127 7905
* 399 981
= 15287 1
* 9133 399
* 400 1
* 5 4737
= 15290 15291
spec 85 127 9893
spec 15292 399 15293
* 7208 399
* 6857 270
= 15296 9764
= 4737 7905
spec 66 127 2166
spec 15298 1 15299
refl 15295
law 15301
subst 15297 7208 9133 15300 15302
= 1 15296
* 4601 1
* 270 59
= 15305 15306
all 15307
spec 86 127 2166
spec 15308 1 15309
spec 9909 399 15310
subst 15304 15295 15286 15311 15302
subst 15288 15295 15289 15303 15312
subst 15288 15289 14643 15294 15313
* 127 4737
* 399 4601
= 15316 4737
refl 15315
law 15318
subst 15317 4737 7905 15279 15319
* 14659 1
* 399 15276
= 15321 15322
spec 15308 399 15309
spec 15323 1 15324
subst 15285 15315 15286 15320 15325
subst 15285 15286 14643 15314 15326
refl 15269
law 15328
subst 15284 15268 14643 15327 15329
subst 15272 15273 14770 15282 15330
* 14766 1
+ 15321 15276
= 15332 15333
* 14924 1
* 14697 1
+ 15336 59
= 15335 15337
all 15338
spec 80 14642 2166
spec 15339 399 15340
spec 15334 1 15341
subst 15267 15269 14770 15331 15342
refl 15264
law 15344
subst 15266 15259 14770 15343 15345
+ 1 15261
= 15262 15347
refl 15260
law 15349
subst 15348 55 1 8581 15350
subst 15263 15264 14771 15346 15351
* 14767 1
+ 55 15332
= 15353 15354
spec 2676 14763 2677
spec 15355 1 15356
subst 15258 15260 14771 15352 15357
= 14634 64
subst 15359 12923 14764 15001 14637
subst 15255 15256 14771 15358 15360
refl 15252
law 15362
subst 15254 13489 14771 15361 15363
+ 1 14634
= 14640 15365
= 14631 1
= 14631 7838
= 14630 1
= 14630 70
refl 14624
law 15371
subst 15370 12923 14764 15001 15372
subst 15369 14797 14654 14841 15373
refl 14625
law 15375
subst 15368 14624 14654 15374 15376
subst 15367 14682 14647 14719 15377
+ 14625 13489
refl 15379
law 15380
subst 15366 14625 14647 15378 15381
subst 14641 15252 15017 15364 15382
subst 14641 15017 14650 15251 15383
subst 14641 14650 14618 15016 15384
subst 14633 13489 17 14639 15385
subst 14623 14625 270 14629 15386
mp 14619 14620 15387
intro 15388
mp 14616 2166 15389
intro 15390
gen 15391
mp 14610 2166 15392
intro 15393
dne 15394
mp 14607 2166 15395
intro 15396
gen 15397
mp 636 14602 15398
intro 15399
dne 15400
mp 650 14596 15401
intro 15402
intro 15403
intro 15404
gen 15405
gen 15406
gen 15407
gen 15408
gen 15409
mp 660 14589 15410
intro 15411
* 318 1511
+ 112 15413
= 15414 1
* 1 1662
* 1 7078
* 112 112
* 17 15418
* 1 15419
+ 17 7078
+ 5 15421
+ 15420 15422
+ 15417 15423
+ 15416 15424
+ 64 15425
* 5 1511
+ 15427 112
* 15428 316
+ 15429 17
= 1 15430
= 15430 1
+ 15420 15421
+ 15417 15433
+ 15416 15434
+ 64 15435
+ 15436 5
* 5 11337
* 5 8582
* 127 127
* 112 15440
* 5 15441
+ 112 8582
+ 15442 15443
+ 15439 15444
+ 15438 15445
+ 2901 15446
+ 15447 17
= 15448 1
+ 15435 5
+ 64 15450
+ 15446 17
+ 2901 15452
= 15453 2902
= 15452 1
+ 15434 5
+ 15416 15456
+ 15445 17
+ 15438 15458
+ 15438 1
= 15459 15460
= 15458 1
+ 15433 5
+ 15417 15463
+ 15444 17
+ 15439 15465
+ 15439 1
= 15466 15467
= 15465 1
+ 15421 5
+ 15420 15470
+ 15443 17
+ 15442 15472
+ 15442 1
= 15473 15474
= 15472 1
+ 5 7078
+ 17 15477
+ 112 25
+ 17 113
= 15479 15480
spec 10015 5 10016
spec 15481 7078 15482
+ 7078 5
+ 17 15484
+ 8582 17
+ 112 15486
= 15487 113
+ 8582 1
+ 1 8582
= 15489 15490
spec 15 7078 2166
spec 15491 5 15492
refl 15485
law 15494
subst 15488 15484 15477 15493 15495
+ 15443 1
+ 112 15489
= 15497 15498
spec 10032 7078 10033
spec 15499 5 15500
subst 15476 15485 15478 15496 15501
subst 15476 15478 15422 15483 15502
refl 15471
law 15504
subst 15475 15470 15422 15503 15505
+ 15444 1
+ 15442 15497
= 15507 15508
* 399 399
* 127 15510
* 17 15511
+ 15512 5
+ 15513 1
+ 15512 8
= 15514 15515
all 15516
spec 23 15420 2166
spec 15517 15421 15518
spec 15509 5 15519
subst 15469 15471 15423 15506 15520
refl 15464
law 15522
subst 15468 15463 15423 15521 15523
+ 15445 1
+ 15439 15507
= 15525 15526
* 17 14642
+ 15528 5
+ 15529 1
+ 15528 8
= 15530 15531
all 15532
spec 23 15417 2166
spec 15533 15433 15534
spec 15527 5 15535
subst 15462 15464 15424 15524 15536
refl 15457
law 15538
subst 15461 15456 15424 15537 15539
+ 15446 1
+ 15438 15525
= 15541 15542
* 17 941
+ 15544 5
+ 15545 1
+ 15544 8
= 15546 15547
all 15548
spec 23 15416 2166
spec 15549 15434 15550
spec 15543 5 15551
subst 15455 15457 15425 15540 15552
refl 15451
law 15554
subst 15454 15450 15425 15553 15555
+ 15447 1
+ 2901 15541
= 15557 15558
+ 15484 1
+ 7078 8
= 15560 15561
all 15562
spec 23 64 2166
spec 15563 15435 15564
spec 15559 5 15565
subst 15449 15451 15426 15556 15566
= 15430 42
= 15429 1
+ 15417 17
+ 64 15570
* 15571 9958
+ 15439 112
+ 2901 15573
* 15574 10007
= 15575 1
+ 64 15416
+ 15577 15434
+ 2901 15438
+ 15579 1
+ 2901 15460
= 15580 15581
spec 15563 15416 15564
spec 15582 15434 15583
* 64 9958
* 15570 9958
+ 15585 15586
* 2901 10007
* 15573 10007
+ 15588 15589
= 15590 1
+ 15577 15586
+ 15579 15589
= 15593 15580
= 15589 1
+ 15417 15420
+ 15596 15421
+ 15439 15442
+ 15598 1
+ 15439 15474
= 15599 15600
spec 15533 15420 15534
spec 15601 15421 15602
* 15417 9958
* 17 9958
+ 15604 15605
* 15439 10007
* 112 10007
+ 15607 15608
= 15609 1
+ 15596 15605
+ 15598 15608
= 15612 15599
= 15608 1
+ 7188 7078
+ 7190 8582
= 15616 15490
refl 15615
law 15618
subst 15617 7188 17 7199 15619
spec 7206 112 7213
subst 15614 15615 15421 15620 15621
refl 15611
law 15623
subst 15613 15605 15421 15622 15624
+ 1 15608
= 15609 15626
= 15607 1
* 15417 51
* 15417 112
+ 15629 15630
* 15439 51
* 15439 127
+ 15632 15633
= 15634 1
+ 15417 15630
+ 15439 15633
= 15637 15467
= 15633 1
* 7078 112
* 1 15640
* 8582 127
* 5 15642
= 15643 59
* 8582 1
* 112 7208
= 15645 15646
all 9906
spec 86 17 2166
spec 15648 112 15649
spec 15647 112 15650
refl 15641
law 15652
subst 15644 15640 15419 15651 15653
* 15439 1
* 5 15645
= 15655 15656
spec 85 7078 9893
spec 15657 112 15658
subst 15639 15641 15420 15654 15659
refl 15636
law 15661
subst 15638 15630 15420 15660 15662
+ 1 15633
= 15634 15664
spec 53 15417 2166
refl 15631
law 15667
subst 15665 15629 15417 15666 15668
subst 15635 15636 15596 15663 15669
* 15439 243
+ 15632 15655
= 15671 15672
* 15528 8
* 15528 5
* 15528 1
+ 15675 15676
= 15674 15677
all 15678
spec 74 15417 2166
spec 15679 51 15680
spec 15673 112 15681
subst 15628 15631 15596 15670 15682
refl 15606
law 15684
subst 15627 15604 15596 15683 15685
subst 15610 15611 15597 15625 15686
* 15573 1
+ 15655 445
= 15688 15689
* 15529 1
+ 15676 59
= 15691 15692
all 15693
spec 80 15417 2166
spec 15694 17 15695
spec 15690 9958 15696
subst 15595 15606 15597 15687 15697
subst 15595 15597 15434 15603 15698
refl 15592
law 15700
subst 15594 15586 15434 15699 15701
+ 1 15589
= 15590 15703
= 15588 1
* 64 51
* 64 112
+ 15706 15707
* 2901 51
* 2901 127
+ 15709 15710
= 15711 1
+ 64 15707
+ 2901 15710
= 15714 2902
* 2901 1
* 5 70
= 15716 15717
spec 85 5 9893
spec 15718 112 15719
refl 15713
law 15721
subst 15715 15707 15416 15720 15722
+ 1 15710
= 15711 15724
spec 53 64 2166
refl 15708
law 15727
subst 15725 15706 64 15726 15728
subst 15712 15713 15577 15723 15729
* 2901 243
+ 15709 15716
= 15731 15732
* 7078 8
* 7078 5
* 7078 1
+ 15735 15736
= 15734 15737
all 15738
spec 74 64 2166
spec 15739 51 15740
spec 15733 112 15741
subst 15705 15708 15577 15730 15742
refl 15587
law 15744
subst 15704 15585 15577 15743 15745
subst 15591 15592 15578 15702 15746
* 15574 1
+ 15716 15688
= 15748 15749
* 15484 1
+ 15736 59
= 15751 15752
all 15753
spec 80 64 2166
spec 15754 15570 15755
spec 15750 9958 15756
subst 15576 15587 15578 15747 15757
subst 15576 15578 15436 15584 15758
* 15571 314
* 15574 316
= 15761 15748
spec 15194 51 15195
= 1 10019
= 10019 1
= 14979 193
add0 112
law 15767
refl 9987
law 15769
subst 15766 9738 112 15768 15770
addS 112 0
law 15772
subst 15765 9987 314 15771 15773
refl 9984
law 15775
subst 15764 9984 314 15774 15776
subst 7062 9984 9958 15763 15777
refl 15760
law 15779
subst 15762 314 9958 15778 15780
* 1 316
= 15429 15782
= 15428 1
+ 64 15417
+ 15785 17
+ 2901 15439
+ 15787 1
+ 2901 15467
= 15788 15789
spec 15563 15417 15564
spec 15790 17 15791
= 15428 7184
= 15427 1
* 1 15477
* 5 25
+ 2901 59
= 15796 15797
spec 73 5 14859
spec 15798 7078 15799
= 15427 59
= 1511 1
= 1511 42
spec 9897 17 9898
refl 616
law 15805
subst 15803 528 7078 15804 15806
subst 15802 15484 15477 15493 15807
refl 619
law 15809
subst 15801 616 15477 15808 15810
subst 15794 15795 15785 15800 15811
refl 620
law 15813
subst 15793 619 15785 15812 15814
subst 15784 15786 15571 15792 15815
refl 621
law 15817
subst 15783 620 15571 15816 15818
subst 15569 15760 15572 15781 15819
subst 15569 15572 15436 15759 15820
refl 622
law 15822
subst 15568 621 15436 15821 15823
subst 15432 15437 15426 15567 15824
subst 15431 622 15426 15825 15823
+ 15420 15477
+ 15417 15827
+ 15416 15828
+ 64 15829
+ 17 15830
+ 17 8582
+ 15442 15832
+ 15439 15833
+ 15438 15834
+ 2901 15835
+ 112 15836
= 15837 1
+ 17 15829
+ 64 15839
+ 112 15835
+ 2901 15841
= 15842 2902
= 15841 1
+ 17 15828
+ 15416 15845
+ 112 15834
+ 15438 15847
= 15848 15460
= 15847 1
+ 17 15827
+ 15417 15851
+ 112 15833
+ 15439 15853
= 15854 15467
= 15853 1
+ 15420 15478
+ 112 15832
+ 15442 15858
= 15859 15474
refl 15857
law 15861
subst 15860 15478 15422 15483 15862
+ 112 15474
+ 15442 113
= 15864 15865
spec 10015 15420 10016
spec 15866 15477 15867
subst 15856 15857 15423 15863 15868
refl 15852
law 15870
subst 15855 15851 15423 15869 15871
+ 112 15467
+ 15439 113
= 15873 15874
spec 10015 15417 10016
spec 15875 15827 15876
subst 15850 15852 15424 15872 15877
refl 15846
law 15879
subst 15849 15845 15424 15878 15880
+ 112 15460
+ 15438 113
= 15882 15883
spec 10015 15416 10016
spec 15884 15828 15885
subst 15844 15846 15425 15881 15886
refl 15840
law 15888
subst 15843 15839 15425 15887 15889
+ 112 2902
+ 2901 113
= 15891 15892
spec 10015 64 10016
spec 15893 15829 15894
subst 15838 15840 15426 15890 15895
= 15414 113
= 15413 1
+ 1 1086
+ 51 15899
* 15900 15477
+ 5 348
+ 51 15902
* 15903 15832
= 15904 1
+ 15416 15596
+ 64 15906
+ 15477 15907
+ 15438 15598
+ 2901 15909
+ 15832 15910
= 15911 1
+ 15420 7078
+ 15417 15913
+ 15416 15914
+ 64 15915
+ 5 15916
+ 15442 8582
+ 15439 15918
+ 15438 15919
+ 2901 15920
+ 17 15921
= 15922 1
+ 5 15915
+ 64 15924
+ 17 15920
+ 2901 15926
= 15927 2902
= 15926 1
+ 5 15914
+ 15416 15930
+ 17 15919
+ 15438 15932
= 15933 15460
= 15932 1
+ 5 15913
+ 15417 15936
+ 17 15918
+ 15439 15938
= 15939 15467
+ 17 15474
+ 15442 25
= 15941 15942
spec 15048 15420 15049
spec 15943 7078 15944
refl 15937
law 15946
subst 15940 15936 15827 15945 15947
+ 17 15467
+ 15439 25
= 15949 15950
spec 15048 15417 15049
spec 15951 15913 15952
subst 15935 15937 15828 15948 15953
refl 15931
law 15955
subst 15934 15930 15828 15954 15956
+ 17 15460
+ 15438 25
= 15958 15959
spec 15048 15416 15049
spec 15960 15914 15961
subst 15929 15931 15829 15957 15962
refl 15925
law 15964
subst 15928 15924 15829 15963 15965
+ 17 2902
+ 2901 25
= 15967 15968
spec 15048 64 15049
spec 15969 15915 15970
subst 15923 15925 15830 15966 15971
+ 7078 15907
+ 5 15973
+ 8582 15910
+ 17 15975
= 15976 25
= 15975 1
+ 7078 15906
+ 64 15979
+ 8582 15909
+ 2901 15981
= 15982 2902
= 15981 1
+ 7078 15596
+ 15416 15985
+ 8582 15598
+ 15438 15987
= 15988 15460
= 15987 1
+ 7078 15420
+ 15417 15991
+ 8582 15442
+ 15439 15993
= 15994 15467
spec 15491 15420 15492
refl 15992
law 15997
subst 15995 15991 15913 15996 15998
+ 8582 15467
+ 15439 15489
= 16000 16001
+ 14642 8
+ 14642 1
+ 5 16004
= 16003 16005
all 16006
spec 34 7078 2166
spec 16007 15417 16008
spec 16002 15420 16009
subst 15990 15992 15914 15999 16010
refl 15986
law 16012
subst 15989 15985 15914 16011 16013
+ 8582 15460
+ 15438 15489
= 16015 16016
spec 16007 15416 16008
spec 16017 15596 16018
subst 15984 15986 15915 16014 16019
refl 15980
law 16021
subst 15983 15979 15915 16020 16022
+ 8582 2902
+ 2901 15489
= 16024 16025
spec 16007 64 16008
spec 16026 15906 16027
subst 15978 15980 15916 16023 16028
refl 15974
law 16030
subst 15977 15973 15916 16029 16031
+ 15832 1
+ 17 15489
= 16033 16034
spec 14715 7078 14716
spec 16035 15907 16036
subst 15912 15974 15917 16032 16037
subst 15912 15917 15830 15972 16038
* 51 15477
* 15899 15477
+ 16040 16041
* 51 15832
* 15902 15832
+ 16043 16044
= 16045 1
+ 15477 16041
+ 15832 16044
= 16048 16033
= 16044 1
+ 15416 15420
+ 15785 16051
+ 15438 15442
+ 15787 16053
= 16054 1
+ 15417 16051
+ 64 16056
+ 15439 16053
+ 2901 16058
= 16059 2902
+ 15439 15460
+ 15438 15467
= 16061 16062
+ 15528 1
+ 5 16064
= 15531 16065
all 16066
spec 34 15417 2166
spec 16067 15416 16068
spec 16063 15420 16069
refl 16057
law 16071
subst 16060 16056 15906 16070 16072
spec 15790 16051 15791
subst 16055 16057 15907 16073 16074
* 1086 15477
+ 15795 16076
* 5 15832
* 348 15832
+ 16078 16079
= 16080 1
+ 15785 16076
+ 15787 16079
= 16083 15788
= 16079 1
* 1086 5
* 1086 7078
+ 16086 16087
* 348 17
* 348 8582
+ 16089 16090
= 16091 1
+ 15416 16087
+ 15438 16090
= 16094 15460
= 16090 1
* 112 7078
* 1 16097
* 127 8582
* 5 16099
= 16100 59
= 16099 1
* 528 112
* 1510 127
= 16104 9133
refl 16103
law 16106
subst 16105 528 7078 15804 16107
= 1 16104
* 1510 1
* 127 445
= 16110 16111
spec 9910 17 9911
spec 16112 112 16113
subst 16109 16103 16097 16114 16107
subst 16102 16103 15640 16108 16115
subst 16102 15640 15419 15651 16116
refl 16098
law 16118
subst 16101 16097 15419 16117 16119
spec 9892 7078 9894
subst 16096 16098 15420 16120 16121
refl 16093
law 16123
subst 16095 16087 15420 16122 16124
+ 1 16090
= 16091 16126
= 16089 1
* 1 148
* 5 146
= 16130 59
spec 9897 5 9898
refl 16129
law 16133
subst 16131 148 1662 16132 16134
spec 9892 5 9894
subst 16128 16129 15416 16135 16136
refl 16088
law 16138
subst 16127 16086 15416 16137 16139
subst 16092 16093 16051 16125 16140
* 348 25
+ 16089 9890
= 16142 16143
* 17 399
* 16145 8
* 16145 5
* 16145 1
+ 16147 16148
= 16146 16149
all 16150
spec 74 1086 2166
spec 16151 5 16152
spec 16144 7078 16153
subst 16085 16088 16051 16141 16154
refl 16082
law 16156
subst 16084 16076 16051 16155 16157
+ 1 16079
= 16080 16159
refl 16077
law 16161
subst 16160 15795 15785 15800 16162
subst 16081 16082 16052 16158 16163
* 15902 1
+ 59 9890
= 16165 16166
spec 79 1086 14885
spec 16167 15477 16168
subst 16050 16077 16052 16164 16169
subst 16050 16052 15907 16075 16170
refl 16047
law 16172
subst 16049 16041 15907 16171 16173
+ 1 16044
= 16045 16175
= 16043 1
* 51 7078
+ 255 16178
* 51 8582
+ 10660 16180
= 16181 1
+ 5 16178
+ 17 16180
= 16184 25
spec 56 7078 2166
refl 16183
law 16187
subst 16185 16178 7078 16186 16188
+ 1 16180
= 16181 16190
spec 56 5 2166
refl 16179
law 16193
subst 16191 255 5 16192 16194
subst 16182 16183 15477 16189 16195
* 51 25
+ 10660 55
= 16197 16198
* 51 8
+ 255 55
= 16200 16201
all 16202
spec 74 51 2166
spec 16203 5 16204
spec 16199 7078 16205
subst 16177 16179 15477 16196 16206
refl 16042
law 16208
subst 16176 16040 15477 16207 16209
subst 16046 16047 15908 16174 16210
* 15903 1
+ 55 16165
= 16212 16213
spec 2676 15899 2677
spec 16214 15477 16215
subst 15905 16042 15908 16211 16216
subst 15905 15908 15830 16039 16217
* 15900 616
* 15903 1511
= 16220 16212
refl 16219
law 16222
subst 16221 616 15477 15808 16223
* 1 1511
= 15413 16225
= 318 1
+ 15899 51
+ 15902 51
= 16229 1
+ 51 1086
+ 1 16231
+ 5 243
+ 51 8
= 16233 16234
spec 34 1 2166
spec 33 51 16236
spec 16235 1086 16237
+ 1086 51
+ 1 16239
+ 348 51
+ 5 16241
= 16242 8
+ 348 1
+ 1 348
= 16244 16245
spec 15 1086 2166
spec 16246 51 16247
refl 16240
law 16249
subst 16243 16239 16231 16248 16250
+ 15902 1
+ 5 16244
= 16252 16253
spec 22 1086 14757
spec 16254 51 16255
subst 16230 16240 16232 16251 16256
subst 16230 16232 15900 16238 16257
s 15899
= 1 16229
+ 15899 0
s 16261
+ 15902 0
s 16263
= 16264 193
add0 15899
law 16266
refl 16262
law 16268
subst 16265 16261 15899 16267 16269
addS 15899 0
law 16271
subst 16230 16262 16259 16270 16272
refl 16228
law 16274
subst 16260 16228 16259 16273 16275
= 318 193
= 317 1
* 9958 1
* 10007 5
= 16280 1
+ 55 445
+ 255 1520
= 16283 1
+ 1 445
+ 5 1520
= 16286 8
refl 16285
law 16288
subst 16287 445 1086 9899 16289
+ 1 1520
= 16283 16291
refl 16282
law 16293
subst 16292 55 1 8581 16294
subst 16284 16285 15899 16290 16295
* 10007 1
+ 55 7208
= 16297 16298
spec 2676 112 2677
spec 16299 1 16300
subst 16281 16282 15899 16296 16301
= 317 64
refl 483
law 16304
subst 16303 314 9958 15778 16305
subst 16278 16279 15899 16302 16306
refl 615
law 16308
subst 16277 483 15899 16307 16309
subst 16227 16259 16228 16276 16310
subst 16227 16228 15900 16258 16311
refl 617
law 16313
subst 16226 615 15900 16312 16314
subst 15898 16219 15901 16224 16315
subst 15898 15901 15830 16218 16316
refl 618
law 16318
subst 15897 617 15830 16317 16319
subst 15415 15831 15426 15896 16320
subst 15415 15426 622 15826 16321
gen 16322
gen 16323
gen 16324
gen 16325
mp 627 15412 16326
intro 16327
imp 594 14203
all 16329
imp 16330 89
all 16331
imp 16332 89
imp 204 16333
all 16334
spec 16334 1 2166
spec 92 1 2166
mp 92 16336 16337
intro 16338
imp 482 14203
all 16340
imp 16341 89
all 16342
imp 16343 89
imp 233 16344
imp 16334 16345
all 16346
= 7 0
imp 16348 89
all 16349
imp 16350 89
imp 16351 605
all 16352
imp 16353 89
all 16354
imp 16355 89
imp 97 16356
ind 16334
s 7732
* 16359 1
* 276 0
s 16361
= 16360 16362
imp 16363 89
all 16364
imp 16365 89
imp 16351 16366
all 16367
spec 16354 0 2166
spec 181 1 2166
imp 97 186
imp 398 16371
imp 108 6994
imp 1365 16373
all 16374
spec 125 193 2166
spec 16375 0 16376
spec 16372 1 16377
mp 16351 16378 2166
mp 97 16379 5462
mp 180 16370 16380
intro 16381
dne 16382
intro 16383
gen 16384
mp 16368 16369 16385
intro 16386
intro 16387
mp 16357 16358 16388
spec 13448 5 13449
mp 102 16390 13451
mp 233 16391 2166
mp 204 2166 16392
* 12954 17
s 16394
= 14213 16395
imp 16396 89
all 16397
imp 16398 89
imp 8089 16399
all 16400
imp 16401 89
all 16402
imp 16403 89
* 555 5
= 16405 14390
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
* 684 5
= 16412 14401
imp 16413 89
all 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
imp 1543 16419
imp 5198 16420
imp 12952 16421
imp 1269 16422
imp 2030 12998
imp 379 16424
all 16425
* 831 5
s 14426
= 16427 16428
imp 16429 89
all 16430
imp 16431 89
imp 16432 89
all 16433
imp 16434 89
imp 233 16435
imp 4781 16436
imp 16426 16437
imp 1932 16438
all 16439
= 59 290
imp 16441 89
all 16442
imp 16443 89
imp 543 16444
imp 379 16445
all 16446
* 863 5
* 12253 1
s 16449
= 16448 16450
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
all 16455
imp 16456 89
imp 233 16457
imp 219 16458
imp 16447 16459
imp 1858 16460
all 16461
all 16462
spec 571 112 2166
spec 16463 17 16464
spec 16440 17 16465
spec 16423 5 16466
mp 539 16467 2166
mp 550 16468 2166
mp 5532 16469 5567
mp 885 16470 2166
* 14529 17
s 16472
= 14557 16473
imp 16474 89
all 16475
imp 16476 89
imp 8104 16477
all 16478
imp 16479 89
all 16480
imp 16481 89
= 7 933
imp 16483 89
all 16484
imp 16485 89
* 13199 1
* 13230 17
s 16488
= 16487 16489
imp 16490 89
all 16491
imp 16492 89
imp 16486 16493
all 16494
imp 16495 89
all 16496
imp 16497 89
* 127 16473
+ 16499 17
* 14529 16500
s 16501
= 14557 16502
imp 16503 89
all 16504
imp 16505 89
imp 8104 16506
all 16507
* 17 14390
+ 16509 1
spec 16496 16510 2166
* 863 1
= 16512 5
imp 16513 89
all 16514
imp 16515 89
s 14634
* 14262 16517
* 112 16517
+ 16519 5
* 12954 16520
s 16521
= 1 16502
* 14529 1
s 16524
* 127 16525
+ 16526 1
* 14529 16527
s 16528
* 14531 16525
= 16529 16530
* 13230 1
s 16532
* 5 16533
+ 16534 1
* 13230 16535
s 16536
* 13230 5
s 16538
* 16539 16533
= 16537 16540
all 16541
spec 582 12954 2166
spec 16542 112 16543
spec 16531 5 16544
refl 16522
law 16546
subst 16523 16522 16518 16545 16547
imp 7389 89
* 14531 16473
= 14557 16550
imp 16551 89
all 16552
imp 16553 89
* 13230 399
s 16555
= 16512 16556
imp 16557 89
all 16558
imp 16559 89
* 16556 5
= 16512 16561
imp 16562 89
all 16563
imp 16564 89
imp 16560 16565
= 14481 17
imp 16567 89
all 16568
imp 16569 89
= 14481 69
imp 16571 89
all 16572
imp 16573 89
imp 16570 16574
all 16575
* 193 270
s 16577
spec 456 16578 2166
spec 16576 14262 16579
spec 16566 16517 16580
= 16487 16556
imp 16582 89
all 16583
imp 16584 89
imp 1776 16585
spec 16586 1 2166
spec 210 1 2166
spec 209 127 16588
spec 459 1 2166
spec 458 127 16590
mp 8104 16591 2166
mp 1339 16589 16592
mp 16549 16593 2166
mp 1519 16587 16594
mp 14561 16581 16595
mp 16554 2166 16596
intro 16597
* 13230 112
s 16599
* 16556 16600
= 16487 16601
imp 16602 89
all 16603
imp 16604 89
subst 5677 1 127 2166 5679
* 933 290
s 16607
* 16608 1
= 16609 5
imp 16610 89
all 16611
imp 16612 89
* 16517 14262
= 1 16550
* 14531 1
* 1 14531
= 16616 16617
spec 66 14262 2166
spec 16618 16517 16619
refl 16518
law 16621
subst 16615 16518 16614 16620 16622
* 12223 1
= 16624 16473
imp 16625 89
all 16626
imp 16627 89
= 16609 16600
imp 16629 89
all 16630
imp 16631 89
* 16600 5
= 16609 16633
imp 16634 89
all 16635
imp 16636 89
imp 16632 16637
* 1741 868
s 16639
* 16640 1
= 16641 17
imp 16642 89
all 16643
imp 16644 89
= 16641 69
imp 16646 89
all 16647
imp 16648 89
imp 16645 16649
all 16650
spec 456 12194 2166
spec 16651 16517 16652
spec 16638 14262 16653
* 12194 17
= 16655 16517
spec 16626 17 2166
mp 16656 16657 2166
intro 16658
mp 16628 16654 16659
subst 16613 16614 16518 16623 16660
subst 16605 127 1 16606 16661
mp 16554 2166 16662
intro 16663
mp 16549 16598 16664
intro 16665
dne 16666
subst 16516 16518 16522 16548 16667
intro 16668
gen 16669
mp 16508 16511 16670
intro 16671
mp 16498 2166 16672
intro 16673
gen 16674
mp 16408 2166 16675
intro 16676
dne 16677
mp 16482 2166 16678
intro 16679
gen 16680
mp 16411 16471 16681
intro 16682
dne 16683
mp 16404 2166 16684
intro 16685
gen 16686
mp 16332 16393 16687
intro 16688
dne 16689
intro 16690
intro 16691
gen 16692
mp 16347 16389 16693
mp 16335 16339 16694
intro 16695
intro 16696
gen 16697
gen 16698
mp 614 16328 16699
intro 16700
s 148
* 17 16702
+ 16703 5
* 112 16704
s 16705
= 16706 1
* 17 17
* 5 16708
* 1 16709
+ 7545 2901
+ 16710 16711
+ 51 16712
s 528
* 16714 16702
= 1 16715
= 16715 1
+ 51 2901
+ 51 7545
* 16718 16719
+ 51 7078
+ 51 1662
* 16721 16722
= 16723 1
+ 16710 2901
+ 16719 16725
* 5 15419
+ 16727 7078
+ 16722 16728
= 16729 1
+ 7545 16725
+ 51 16731
+ 1662 16728
+ 51 16733
= 16734 243
+ 16727 1
+ 1662 16736
+ 16727 3122
= 16737 16738
+ 11337 8
+ 11337 1
+ 5 16741
= 16740 16742
all 16743
spec 34 7545 2166
spec 16744 16710 16745
spec 16739 2901 16746
refl 16732
law 16748
subst 16735 16731 16712 16747 16749
+ 16722 1
+ 51 3122
= 16751 16752
+ 2672 1
= 16754 16234
all 16755
spec 23 51 2166
spec 16756 7545 16757
spec 16753 16725 16758
subst 16730 16732 16713 16750 16759
* 51 16719
* 2901 16719
+ 16761 16762
* 51 16722
* 7078 16722
+ 16764 16765
= 16766 1
+ 16719 16762
+ 16722 16765
= 16769 16751
= 16765 1
+ 2901 16710
spec 7081 16710 7082
* 2901 7545
+ 15709 16774
* 7078 51
* 7078 1662
+ 16776 16777
= 16778 1
+ 2901 16774
+ 7078 16777
= 16781 7079
= 16777 1
* 1 16708
* 5 16784
* 5 15418
* 17 16786
= 16787 1
* 64 16708
spec 15718 16708 15719
* 59 16708
* 69 15418
* 1 15418
= 16792 16793
= 70 7545
spec 66 5 2166
spec 16795 1 16796
refl 16791
law 16798
subst 16794 59 64 16797 16799
= 1 16792
* 148 1
* 112 59
= 16802 16803
all 16804
spec 86 5 2166
spec 16805 1 16806
spec 84 16708 16807
subst 16801 16791 16785 16808 16799
subst 16788 16791 16789 16800 16809
subst 16788 16789 16710 16790 16810
* 17 7545
* 5 16812
* 112 1662
* 17 16814
= 16815 70
= 16814 1
* 7545 17
* 1662 1
* 5 445
= 16819 16820
spec 85 17 9893
spec 16821 17 16822
* 70 17
* 148 112
= 16825 1086
spec 7071 1 7072
refl 16824
law 16828
subst 16826 70 7545 16827 16829
= 1 16825
spec 15648 1 15649
spec 16804 17 16832
subst 16831 16824 16812 16833 16829
subst 16817 16824 16818 16830 16834
subst 16817 16818 16784 16823 16835
refl 16813
law 16837
subst 16816 16812 16784 16836 16838
* 17 445
= 15736 16840
spec 16805 17 16806
spec 16841 7545 16842
subst 16783 16813 16785 16839 16843
subst 16783 16785 16710 16811 16844
refl 16780
law 16846
subst 16782 16774 16710 16845 16847
+ 1 16777
= 16778 16849
spec 53 2901 2166
refl 16775
law 16852
subst 16850 15709 2901 16851 16853
subst 16779 16780 16772 16848 16854
* 7078 243
+ 16776 15736
= 16856 16857
* 8582 8
* 8582 5
+ 16860 15645
= 16859 16861
all 16862
spec 74 2901 2166
spec 16863 51 16864
spec 16858 7545 16865
subst 16771 16775 16772 16855 16866
subst 16771 16772 16725 16773 16867
refl 16768
law 16869
subst 16770 16762 16725 16868 16870
+ 1 16765
= 16766 16872
= 16764 1
* 51 7545
+ 2654 16875
* 51 1662
+ 2654 16877
= 16878 1
+ 51 16875
+ 51 16877
= 16881 243
spec 56 7545 2166
refl 16880
law 16884
subst 16882 16875 7545 16883 16885
+ 1 16877
= 16878 16887
refl 16876
law 16889
subst 16888 2654 51 2659 16890
subst 16879 16880 16719 16886 16891
* 51 243
+ 2654 55
= 16893 16894
spec 16203 51 16204
spec 16895 7545 16896
subst 16874 16876 16719 16892 16897
refl 16763
law 16899
subst 16873 16761 16719 16898 16900
subst 16767 16768 16726 16871 16901
* 16721 1
+ 55 15736
= 16903 16904
spec 2676 2901 2677
spec 16905 16719 16906
subst 16724 16763 16726 16902 16907
subst 16724 16726 16713 16760 16908
* 16718 573
* 16721 16702
= 16911 16903
= 16702 1
+ 7545 51
+ 1 1662
= 3122 16915
spec 15 7545 2166
spec 16916 51 16917
s 7545
+ 1662 51
= 1 16920
= 16920 1
+ 7545 0
s 16923
+ 1662 0
s 16925
= 16926 193
add0 7545
law 16928
refl 16924
law 16930
subst 16927 16923 7545 16929 16931
addS 7545 0
law 16933
subst 16922 16924 16919 16932 16934
refl 16914
law 16936
subst 16921 16914 16919 16935 16937
= 16702 193
refl 573
law 16940
subst 16939 70 7545 16827 16941
subst 16913 16919 16914 16938 16942
subst 16913 16914 16719 16918 16943
refl 16910
law 16945
subst 16912 573 16719 16944 16946
* 1 16702
= 16715 16948
= 16714 1
+ 2901 51
spec 7081 51 7082
s 2901
+ 7078 51
= 1 16954
= 16954 1
+ 2901 0
s 16957
+ 7078 0
s 16959
= 16960 193
add0 2901
law 16962
refl 16958
law 16964
subst 16961 16957 2901 16963 16965
addS 2901 0
law 16967
subst 16956 16958 16953 16966 16968
refl 16951
law 16970
subst 16955 16951 16953 16969 16971
= 16714 193
refl 578
law 16974
subst 16973 69 2901 7073 16975
subst 16950 16953 16951 16972 16976
subst 16950 16951 16718 16952 16977
refl 579
law 16979
subst 16949 578 16718 16978 16980
subst 16717 16910 16720 16947 16981
subst 16717 16720 16713 16909 16982
subst 16716 579 16713 16983 16980
+ 16712 51
+ 1662 7078
+ 16727 16986
+ 16987 51
= 16988 1
+ 51 16711
+ 16710 16990
+ 16727 243
+ 51 16736
= 16992 16993
* 17 15441
+ 16995 8
+ 16995 1
+ 5 16997
= 16996 16998
all 16999
spec 34 16710 2166
spec 17000 51 17001
spec 16994 16711 17002
+ 16711 51
+ 16710 17004
+ 16986 51
+ 16727 17006
= 17007 16736
= 17006 1
+ 7545 16718
+ 1662 243
= 17011 16752
spec 16744 51 16745
spec 17012 2901 17013
+ 7545 16951
+ 1662 16954
= 17016 3122
refl 17015
law 17018
subst 17017 16951 16718 16952 17019
+ 16986 1
+ 1662 7079
= 17021 17022
+ 11337 5
+ 17024 1
= 17025 16740
all 17026
spec 23 7545 2166
spec 17027 2901 17028
spec 17023 51 17029
subst 17009 17015 17010 17020 17030
subst 17009 17010 16990 17014 17031
refl 17005
law 17033
subst 17008 17004 16990 17032 17034
+ 16987 1
+ 16727 17021
= 17036 17037
+ 16995 5
+ 17039 1
= 17040 16996
all 17041
spec 23 16710 2166
spec 17042 16711 17043
spec 17038 51 17044
subst 16989 17005 16991 17035 17045
subst 16989 16991 16713 17003 17046
s 16712
= 1 16988
+ 16712 0
s 17050
+ 16987 0
s 17052
= 17053 193
add0 16712
law 17055
refl 17051
law 17057
subst 17054 17050 16712 17056 17058
addS 16712 0
law 17060
subst 16989 17051 17048 17059 17061
refl 16985
law 17063
subst 17049 16985 17048 17062 17064
= 16706 193
= 16705 1
* 1 2901
+ 17068 5
+ 1 17069
* 17 17070
* 5 7078
+ 17072 17
+ 5 17073
* 112 17074
= 17075 1
* 17 17069
+ 70 17077
* 112 17073
+ 148 17079
= 17080 1
+ 7545 17077
+ 1662 17079
= 17083 3122
= 17079 1
* 17 17068
+ 17086 69
* 112 17072
+ 17088 528
= 17089 1
+ 16710 69
+ 16727 528
= 17092 16736
refl 17091
law 17094
subst 17093 69 2901 7073 17095
= 17089 7197
= 17088 1
* 17 2901
* 1 17099
* 5 16097
= 17101 59
= 16097 1
* 2901 17
spec 16841 17 16842
* 69 17
= 16103 1086
refl 17106
law 17108
subst 17107 69 2901 7073 17109
= 1 16103
* 528 1
* 112 70
= 17112 17113
spec 15648 5 15649
spec 17114 17 17115
subst 17111 17106 17099 17116 17109
subst 17103 17106 17104 17110 17117
subst 17103 17104 16709 17105 17118
refl 17100
law 17120
subst 17102 17099 16709 17119 17121
* 7545 2901
spec 16821 2901 16822
* 70 2901
* 148 7078
= 17126 15417
refl 17125
law 17128
subst 17127 70 7545 16827 17129
= 1 17126
spec 16804 2901 16832
subst 17131 17125 17086 17132 17129
subst 17098 17125 17123 17130 17133
subst 17098 17123 17100 17124 17134
subst 17098 17100 16710 17122 17135
refl 17087
law 17137
subst 17097 17086 16710 17136 17138
subst 17090 17091 16725 17096 17139
+ 17072 1
* 112 17141
+ 17088 445
= 17142 17143
spec 7211 17068 7212
spec 17144 5 17145
subst 17085 17087 16725 17140 17146
refl 17082
law 17148
subst 17084 17077 16725 17147 17149
+ 1 17079
= 17080 17151
refl 17078
law 17153
subst 17152 70 7545 16827 17154
subst 17081 17082 16731 17150 17155
spec 7211 1 7212
spec 14822 17069 17157
subst 17076 17078 16731 17156 17158
subst 17076 16731 16712 16747 17159
= 16705 445
= 16704 1
+ 17069 1
+ 17073 5
= 17164 1
+ 17068 13
+ 17072 8
+ 5 17141
= 17167 17168
* 17 8582
+ 17170 8
+ 17170 1
+ 5 17172
= 17171 17173
all 17174
spec 34 17068 2166
spec 17175 1 17176
spec 17169 5 17177
+ 17068 8
+ 17072 18
= 17180 17141
refl 17179
law 17182
subst 17181 8 13 15006 17183
+ 17073 1
+ 17072 25
= 17185 17186
+ 17170 5
+ 17188 1
= 17189 17171
all 17190
spec 23 17068 2166
spec 17191 5 17192
spec 17187 1 17193
subst 17165 17179 17166 17184 17194
subst 17165 17166 17070 17178 17195
= 16704 13
= 16703 1
* 5 16719
* 17 16722
= 17200 1
+ 5 17068
spec 3212 17068 3213
* 5 7545
+ 14807 17204
* 17 1662
+ 7188 17206
= 17207 1
+ 5 17204
+ 17 17206
= 17210 25
= 17206 1
* 64 17
spec 15718 17 15719
* 59 17
* 69 112
= 17216 1086
refl 17215
law 17218
subst 17217 59 64 16797 17219
= 1 17216
spec 84 17 16807
subst 17221 17215 17204 17222 17219
subst 17212 17215 17213 17220 17223
subst 17212 17213 17068 17214 17224
refl 17209
law 17226
subst 17211 17204 17068 17225 17227
+ 1 17206
= 17207 17229
refl 17205
law 17231
subst 17230 14807 5 9706 17232
subst 17208 17209 17202 17228 17233
spec 14838 7545 14839
subst 17201 17205 17202 17234 17235
subst 17201 17202 17069 17203 17236
= 16703 70
refl 574
law 17239
subst 17238 573 16719 16944 17240
subst 17198 17199 17069 17237 17241
refl 575
law 17243
subst 17197 574 17069 17242 17244
subst 17162 17163 17070 17196 17245
refl 576
law 17247
subst 17161 575 17070 17246 17248
subst 17067 17071 16712 17160 17249
refl 577
law 17251
subst 17066 576 16712 17250 17252
subst 16707 17048 16985 17065 17253
subst 16707 16985 16713 17047 17254
subst 16707 16713 579 16984 17255
gen 17256
gen 17257
gen 17258
mp 583 16701 17259
intro 17260
* 11575 5
* 12194 1
s 17263
= 17262 17264
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
all 17269
imp 17270 89
= 58 399
imp 17272 89
all 17273
spec 12951 193 2166
spec 435 1 2166
mp 435 17275 17276
imp 800 186
imp 7145 17278
spec 16375 17 16376
spec 17279 112 17280
+ 193 5
= 17282 17
spec 592 5 2166
+ 6 17
= 17285 1
+ 51 13
+ 168 5
= 1 17288
= 17288 1
+ 7180 5
= 17291 1
+ 51 18
= 17293 243
refl 16234
law 17295
subst 17294 8 13 15006 17296
+ 7180 1
+ 51 25
= 17298 17299
spec 16756 5 16757
spec 17300 1 17301
subst 17292 16234 17287 17297 17302
= 17288 13
refl 7
law 17305
subst 17304 6 2672 7232 17306
subst 17290 16754 17287 17303 17307
subst 17289 7 17287 17308 17306
+ 243 5
spec 16756 1 16757
spec 16755 5 17311
= 17285 42
refl 17282
law 17314
subst 17313 193 243 2186 17315
subst 17286 17310 17287 17312 17316
subst 17286 17287 7 17309 17317
subst 17286 7 17 2166 17318
mp 17283 17284 17319
intro 17320
mp 594 17281 17321
mp 1424 17322 2166
mp 1543 17277 17323
* 13093 5
s 16624
= 17325 17326
imp 17327 89
all 17328
imp 17329 89
imp 17330 89
all 17331
imp 17332 89
* 11575 1
* 11574 11574
* 11574 17335
s 17336
= 17334 17337
imp 17338 89
all 17339
= 243 11574
imp 17341 89
all 17342
imp 17343 89
spec 526 551 2166
= 243 317
imp 17346 89
all 17347
imp 17348 89
imp 379 17349
imp 7683 17350
spec 443 168 2166
spec 17351 399 17352
mp 7679 17353 14369
mp 1932 17354 2166
mp 17344 17345 17355
* 729 290
s 17357
* 17358 5
s 16609
= 17359 17360
imp 17361 89
all 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
* 316 17
* 316 13092
* 17368 17369
+ 17370 5
* 13093 17371
= 17372 17326
imp 17373 89
all 17374
imp 17375 89
* 314 11574
* 5575 17377
+ 17378 1
spec 17365 17379 2166
* 11575 17379
* 12194 17378
s 17382
= 17381 17383
spec 17374 17378 2166
= 17372 1
* 11575 17378
+ 17387 17334
* 13093 17370
+ 17389 17325
= 17390 1
+ 17387 17337
* 13092 13092
* 13092 17393
s 17394
+ 17389 17395
= 17396 1
* 683 17378
s 17398
+ 17387 17399
* 12132 17370
s 17401
+ 17389 17402
= 17403 1
+ 11575 683
* 17405 17378
s 17406
+ 13093 12132
* 17408 17370
s 17409
* 1 17370
s 17411
= 17410 17412
= 1 12223
= 12223 1
+ 314 168
* 17416 270
s 17417
+ 316 314
* 17419 689
s 17420
= 17421 1
+ 11574 683
s 17423
= 1 17408
+ 13093 1
+ 13092 1
s 17427
= 17426 17428
spec 11 11574 2166
spec 17429 683 17430
refl 17405
law 17432
subst 17425 17405 17424 17431 17433
= 17421 193
* 17419 1
+ 736 483
= 17436 17437
+ 729 5
* 17439 1
+ 13667 59
= 17440 17441
all 17442
spec 80 314 2166
spec 17443 168 17444
spec 17438 270 17445
refl 17418
law 17447
subst 17435 17417 17423 17446 17448
subst 17422 17424 17405 17434 17449
s 9787
= 12223 17451
+ 314 17
s 17453
= 1 17419
addS 314 17
law 17456
refl 17416
law 17458
subst 17455 17416 17454 17457 17459
= 729 193
+ 316 112
= 1 17462
refl 17453
law 17464
subst 17463 17453 127 2166 17465
refl 316
law 17467
subst 17461 127 17453 17466 17468
subst 14975 17454 17416 17460 17469
refl 12194
law 17471
subst 17452 316 17416 17470 17472
subst 17415 17418 17405 17450 17473
subst 17414 12194 17405 17474 17472
refl 17407
law 17476
subst 17413 17405 12194 17475 17477
+ 17387 17398
s 17479
+ 17389 17401
s 17481
= 17482 193
= 1 17409
* 17408 1
* 13093 1
* 12132 1
+ 17486 17487
= 17485 17488
+ 17358 5
* 17490 1
* 17358 1
+ 17492 59
= 17491 17493
all 17494
spec 80 11575 2166
spec 17495 683 17496
spec 17489 17378 17497
refl 17406
law 17499
subst 17484 17406 17479 17498 17500
refl 17480
law 17502
subst 17483 17479 17406 17501 17503
addS 17387 17398
law 17505
subst 17404 17480 17407 17504 17506
subst 17404 17407 17383 17478 17507
+ 17389 193
= 17396 17509
= 1 17401
= 17401 1
* 168 5575
* 270 17377
* 17513 17514
* 689 17369
* 1 17516
= 17517 17394
* 314 17368
= 1 17519
= 17519 1
* 314 7744
* 314 17
* 316 17523
= 17524 736
refl 17522
law 17526
subst 17525 7744 270 2166 17527
+ 17072 1662
+ 2901 17529
+ 5 17530
= 1 17524
= 17524 1
+ 5 2901
* 9958 17534
* 10007 15421
= 17536 1
+ 17534 17529
+ 15421 1
+ 17 7079
= 17539 17540
spec 14715 2901 14716
spec 17541 17529 17542
* 51 17534
* 112 17534
+ 17544 17545
* 51 15421
* 127 15421
+ 17547 17548
= 17549 1
+ 17534 17545
+ 15421 17548
= 17552 17539
= 17548 1
+ 1662 17072
+ 1 11337
= 16741 17556
spec 15 1662 2166
spec 17557 17072 17558
* 112 2901
+ 148 17560
* 127 7078
+ 146 17562
= 17563 1
+ 1662 17560
+ 11337 17562
= 17566 16741
= 17562 1
* 5 528
* 17 1510
= 17570 70
refl 17569
law 17572
subst 17571 528 7078 15804 17573
* 1662 17
* 11337 1
* 17 7208
= 17576 17577
spec 16805 112 16806
spec 17578 17 17579
* 148 17
* 146 112
= 17582 1086
refl 17581
law 17584
subst 17583 148 1662 16132 17585
= 1 17582
* 146 1
* 127 70
= 17588 17589
spec 9910 5 9911
spec 17590 17 17591
subst 17587 17581 17560 17592 17585
subst 17568 17581 17575 17586 17593
subst 17568 17575 17569 17580 17594
subst 17568 17569 17072 17574 17595
refl 17565
law 17597
subst 17567 17560 17072 17596 17598
+ 1 17562
= 17563 17600
refl 17561
law 17602
subst 17601 148 1662 16132 17603
subst 17564 17565 17555 17599 17604
* 127 25
+ 146 7208
= 17606 17607
* 399 8
+ 6857 4737
= 17609 17610
all 17611
spec 74 112 2166
spec 17612 5 17613
spec 17608 2901 17614
subst 17554 17561 17555 17605 17615
subst 17554 17555 17529 17559 17616
refl 17551
law 17618
subst 17553 17545 17529 17617 17619
+ 1 17548
= 17549 17621
= 17547 1
* 51 2901
+ 255 17624
+ 10660 16178
= 17626 1
+ 5 17624
+ 17 16178
= 17629 25
spec 56 2901 2166
refl 17628
law 17632
subst 17630 17624 2901 17631 17633
+ 1 16178
= 17626 17635
refl 17625
law 17637
subst 17636 255 5 16192 17638
subst 17627 17628 17534 17634 17639
spec 16199 2901 16205
subst 17623 17625 17534 17640 17641
refl 17546
law 17643
subst 17622 17544 17534 17642 17644
subst 17550 17551 17538 17620 17645
spec 16299 17534 16300
subst 17537 17546 17538 17646 17647
subst 17537 17538 17531 17543 17648
* 9958 7744
* 10007 17523
= 17651 16297
= 17523 1
* 7180 5
* 9958 17
= 17655 1
+ 255 69
+ 10660 528
= 17658 1
+ 5 69
+ 17 528
= 17661 25
refl 17660
law 17663
subst 17662 69 2901 7073 17664
= 17658 7197
refl 17657
law 17667
subst 17666 255 5 16192 17668
subst 17659 17660 17534 17665 17669
= 16279 16282
spec 2676 17 2677
spec 17671 5 17672
subst 17656 17657 17534 17670 17673
= 17523 7545
refl 7744
law 17676
subst 17675 168 7180 9998 17677
subst 17653 17654 17534 17674 17678
refl 17650
law 17680
subst 17652 7744 17534 17679 17681
* 1 17523
= 17524 17683
subst 17684 314 9958 15778 17527
subst 17533 17650 17535 17682 17685
subst 17533 17535 17531 17649 17686
subst 17532 17522 17531 17687 17527
+ 5 1662
* 7180 17689
+ 17 11337
* 9958 17691
= 17692 1
+ 2901 17072
+ 17689 17694
+ 7078 17170
+ 17691 17696
= 17697 1
+ 1662 17694
+ 5 17699
+ 11337 17696
+ 17 17701
= 17702 25
= 17701 1
+ 2901 17555
+ 11337 17170
+ 7078 17706
= 17707 7079
refl 17705
law 17709
subst 17708 17555 17529 17559 17710
+ 11337 7079
+ 7078 16741
= 17712 17713
+ 941 8
+ 941 1
+ 5 17716
= 17715 17717
all 17718
spec 34 1662 2166
spec 17719 2901 17720
spec 17714 17072 17721
subst 17704 17705 17530 17711 17722
refl 17700
law 17724
subst 17703 17699 17530 17723 17725
+ 17691 1
+ 17 16741
= 17727 17728
spec 14715 1662 14716
spec 17729 17694 17730
subst 17698 17700 17531 17726 17731
* 51 17689
* 17 17689
+ 17733 17734
* 51 17691
* 112 17691
+ 17736 17737
= 17738 1
+ 17689 17734
+ 17691 17737
= 17741 17727
= 17737 1
+ 69 17206
* 112 11337
+ 528 17745
= 17746 1
+ 2901 17206
+ 7078 17745
= 17749 7079
= 17745 1
* 2901 112
spec 16841 112 16842
* 528 127
= 17754 9133
refl 17216
law 17756
subst 17755 69 2901 7073 17757
= 1 17754
spec 17114 112 17115
subst 17759 17216 17206 17760 17757
subst 17751 17216 17752 17758 17761
subst 17751 17752 17072 17753 17762
refl 17748
law 17764
subst 17750 17206 17072 17763 17765
+ 1 17745
= 17746 17767
refl 17744
law 17769
subst 17768 69 2901 7073 17770
subst 17747 17748 17694 17766 17771
* 112 25
+ 528 445
= 17773 17774
spec 7211 5 7212
spec 17775 1662 17776
subst 17743 17744 17694 17772 17777
refl 17740
law 17779
subst 17742 17734 17694 17778 17780
+ 1 17737
= 17738 17782
= 17736 1
+ 255 16877
* 51 11337
+ 10660 17786
= 17787 1
+ 5 16877
+ 17 17786
= 17790 25
spec 56 1662 2166
refl 17789
law 17793
subst 17791 16877 1662 17792 17794
+ 1 17786
= 17787 17796
refl 17785
law 17798
subst 17797 255 5 16192 17799
subst 17788 17789 17689 17795 17800
spec 16199 1662 16205
subst 17784 17785 17689 17801 17802
refl 17735
law 17804
subst 17783 17733 17689 17803 17805
subst 17739 17740 17695 17781 17806
spec 17671 17689 17672
subst 17693 17735 17695 17807 17808
subst 17693 17695 17531 17732 17809
* 7180 5575
* 9958 17368
= 17812 16279
= 17368 1
* 9958 5
* 10007 17
= 17816 1
+ 255 148
+ 10660 146
= 17819 1
+ 5 148
+ 17 146
= 17822 25
refl 17821
law 17824
subst 17823 148 1662 16132 17825
+ 1 146
= 17819 17827
refl 17818
law 17829
subst 17828 255 5 16192 17830
subst 17820 17821 17689 17826 17831
spec 16299 5 16300
subst 17817 17818 17689 17832 17833
= 17368 7545
refl 5575
law 17836
subst 17835 314 9958 15778 17837
subst 17814 17815 17689 17834 17838
refl 17811
law 17840
subst 17813 5575 17689 17839 17841
* 1 17368
= 17519 17843
refl 17513
law 17845
subst 17844 168 7180 9998 17846
subst 17521 17811 17690 17842 17847
subst 17521 17690 17531 17810 17848
subst 17521 17531 17522 17688 17849
subst 17521 17522 11574 17528 17850
subst 17520 17513 11574 17851 17846
* 13092 1
= 17853 17394
= 1 17516
= 17516 1
* 270 314
* 17857 11574
* 689 316
* 17859 13092
* 1 13092
= 17860 17861
* 689 1
= 17863 9787
spec 66 270 2166
spec 17864 314 17865
refl 17858
law 17867
subst 17862 17857 11574 17866 17868
= 1 17860
* 17859 1
* 689 736
= 17871 17872
* 5126 1
* 290 59
= 17874 17875
all 17876
spec 86 270 2166
spec 17877 314 17878
spec 17873 11574 17879
subst 17870 17858 17514 17880 17868
subst 17856 17858 17335 17869 17881
refl 17514
law 17883
subst 17855 17514 17335 17882 17884
refl 17336
law 17886
subst 17854 17335 17514 17885 17887
subst 17518 11574 17513 17852 17888
* 17368 1
* 12132 17890
* 17519 17863
= 17891 17892
* 12178 59
* 290 1
* 317 17895
= 17894 17896
all 17897
* 10574 59
* 1059 70
= 17899 17900
all 17901
all 17902
spec 534 168 2166
spec 17903 270 17904
spec 17898 5575 17905
spec 17893 17377 17906
subst 17512 17515 17336 17889 17907
refl 17398
law 17909
subst 17511 17398 17336 17908 17910
refl 17392
law 17912
subst 17510 17336 17398 17911 17913
subst 17397 17400 17383 17508 17914
+ 17389 1
= 17390 17916
refl 17388
law 17918
subst 17917 17334 17337 2166 17919
subst 17391 17392 17383 17915 17920
+ 17370 1
* 13093 17922
+ 17389 17486
= 17923 17924
* 17358 8
+ 17359 17492
= 17926 17927
all 17928
spec 74 11575 2166
spec 17929 17378 17930
spec 17925 1 17931
subst 17386 17388 17383 17921 17932
mp 17384 17385 17933
intro 17934
mp 17376 17380 17935
intro 17936
mp 17367 2166 17937
intro 17938
gen 17939
mp 17340 17356 17940
intro 17941
dne 17942
mp 17333 2166 17943
intro 17944
gen 17945
mp 17274 17324 17946
intro 17947
dne 17948
mp 17271 2166 17949
intro 17950
gen 17951
mp 232 2166 17952
intro 17953
dne 17954
intro 17955
intro 17956
intro 17957
intro 17958
gen 17959
gen 17960
gen 17961
gen 17962
mp 572 17261 17963
intro 17964
* 1510 69
= 17966 1
* 112 83
* 112 69
* 127 17969
= 17970 1
* 112 15717
* 146 148
= 1 17973
spec 17590 70 17591
refl 530
law 17976
subst 17974 530 17972 17975 17977
= 17970 7208
= 17969 1
* 17 148
= 1 17981
= 17981 1
= 17981 70
refl 15717
law 17985
subst 17984 70 7545 16827 17986
subst 17983 17204 17068 17225 17987
subst 17982 15717 17068 17988 17986
* 17 64
= 17560 1
* 1 69
= 17569 59
refl 17992
law 17994
subst 17993 69 2901 7073 17995
* 7545 5
spec 16821 5 16822
* 70 5
= 17581 7545
refl 17999
law 18001
subst 18000 70 7545 16827 18002
= 1 17581
spec 16804 5 16832
subst 18004 17999 17990 18005 18002
subst 17991 17999 17997 18003 18006
subst 17991 17997 17992 17998 18007
subst 17991 17992 17068 17996 18008
= 17969 445
refl 83
law 18011
subst 18010 59 64 16797 18012
subst 17980 17990 17068 18009 18013
subst 17980 17068 15717 17989 18014
refl 17968
law 18016
subst 17979 83 15717 18015 18017
subst 17971 17972 530 17978 18018
spec 16112 59 16113
subst 17967 17968 530 18019 18020
gen 18021
gen 18022
gen 18023
gen 18024
mp 535 17965 18025
intro 18026
* 17 16708
s 18028
= 7747 18029
imp 18030 89
all 18031
imp 18032 89
s 59
* 6 18034
= 18035 521
spec 18031 18034 2166
s 64
* 193 18038
* 1 1
* 1 18040
s 18041
= 18039 18042
* 6 5
s 18044
* 11814 18045
= 18046 1
+ 18040 18041
+ 18040 18048
+ 18040 18049
+ 1 18050
+ 1 18051
+ 1 18052
+ 51 18053
+ 51 18054
* 193 193
* 193 18056
s 18057
* 6 6
* 6 18059
s 18060
= 1 18061
= 18061 1
+ 18054 51
+ 519 520
+ 519 18065
+ 519 18066
+ 5 18067
+ 5 18068
+ 5 18069
+ 51 18070
+ 18071 51
= 18072 1
+ 18053 51
+ 51 18074
+ 18070 51
+ 51 18076
= 18077 243
= 18076 1
+ 51 18052
+ 1 18080
spec 16235 18052 16237
+ 18052 51
+ 1 18083
+ 18069 51
+ 5 18085
= 18086 8
= 18085 1
+ 51 18051
+ 1 18089
spec 16235 18051 16237
+ 18051 51
+ 1 18092
+ 18068 51
+ 5 18094
= 18095 8
= 18094 1
+ 51 18050
+ 1 18098
spec 16235 18050 16237
+ 18050 51
+ 1 18101
+ 18067 51
+ 5 18103
= 18104 8
= 18103 1
+ 51 18049
+ 18040 18107
+ 519 243
+ 519 1
+ 51 18110
= 18109 18111
+ 16708 8
+ 16708 1
+ 5 18114
= 18113 18115
all 18116
spec 34 18040 2166
spec 18117 51 18118
spec 18112 18049 18119
+ 18049 51
+ 18040 18121
+ 18066 51
+ 519 18123
= 18124 18110
= 18123 1
+ 51 18048
+ 18040 18127
spec 18112 18048 18119
+ 18048 51
+ 18040 18130
+ 18065 51
+ 519 18132
= 18133 18110
= 18132 1
+ 51 18041
+ 18040 18136
spec 18112 18041 18119
+ 18041 51
+ 18040 18139
+ 520 51
+ 519 18141
= 18142 18110
+ 520 1
+ 1 520
= 18144 18145
spec 15 18041 2166
spec 18146 51 18147
refl 18140
law 18149
subst 18143 18139 18136 18148 18150
+ 18065 1
+ 519 18144
= 18152 18153
+ 16708 5
+ 18155 1
= 18156 18113
all 18157
spec 23 18040 2166
spec 18158 18041 18159
spec 18154 51 18160
subst 18135 18140 18137 18151 18161
subst 18135 18137 18127 18138 18162
refl 18131
law 18164
subst 18134 18130 18127 18163 18165
+ 18066 1
+ 519 18152
= 18167 18168
spec 18158 18048 18159
spec 18169 51 18170
subst 18126 18131 18128 18166 18171
subst 18126 18128 18107 18129 18172
refl 18122
law 18174
subst 18125 18121 18107 18173 18175
+ 18067 1
+ 519 18167
= 18177 18178
spec 18158 18049 18159
spec 18179 51 18180
subst 18106 18122 18108 18176 18181
subst 18106 18108 18098 18120 18182
refl 18102
law 18184
subst 18105 18101 18098 18183 18185
+ 18068 1
+ 5 18177
= 18187 18188
spec 22 18050 14757
spec 18189 51 18190
subst 18097 18102 18099 18186 18191
subst 18097 18099 18089 18100 18192
refl 18093
law 18194
subst 18096 18092 18089 18193 18195
+ 18069 1
+ 5 18187
= 18197 18198
spec 22 18051 14757
spec 18199 51 18200
subst 18088 18093 18090 18196 18201
subst 18088 18090 18080 18091 18202
refl 18084
law 18204
subst 18087 18083 18080 18203 18205
+ 18070 1
+ 5 18197
= 18207 18208
spec 22 18052 14757
spec 18209 51 18210
subst 18079 18084 18081 18206 18211
subst 18079 18081 18054 18082 18212
refl 18075
law 18214
subst 18078 18074 18054 18213 18215
+ 18071 1
+ 51 18207
= 18217 18218
spec 16756 18053 16757
spec 18219 51 18220
subst 18073 18075 18055 18216 18221
s 18054
= 1 18072
+ 18054 0
s 18225
+ 18071 0
s 18227
= 18228 193
add0 18054
law 18230
refl 18226
law 18232
subst 18229 18225 18054 18231 18233
addS 18054 0
law 18235
subst 18073 18226 18223 18234 18236
refl 18064
law 18238
subst 18224 18064 18223 18237 18239
= 18061 193
= 18060 1
+ 1 18040
+ 1 18243
+ 51 18244
* 243 18245
+ 5 519
+ 5 18247
+ 51 18248
* 2672 18249
= 18250 1
+ 1 18049
+ 18245 18252
+ 5 18066
+ 18249 18254
= 18255 1
+ 18244 18252
+ 51 18257
+ 18248 18254
+ 51 18259
= 18260 243
= 18259 1
+ 18243 18252
+ 1 18263
+ 18247 18254
+ 5 18265
= 18266 8
= 18265 1
+ 18040 18252
+ 1 18269
+ 519 18254
+ 5 18271
= 18272 8
+ 519 8
+ 5 18110
= 18274 18275
spec 18117 1 18118
spec 18276 18049 18277
refl 18270
law 18279
subst 18273 18269 18051 18278 18280
+ 18247 1
= 18282 18275
spec 22 18040 14757
spec 18283 18252 18284
subst 18268 18270 18052 18281 18285
refl 18264
law 18287
subst 18267 18263 18052 18286 18288
+ 18248 1
+ 5 18282
= 18290 18291
spec 22 18243 14757
spec 18292 18252 18293
subst 18262 18264 18053 18289 18294
refl 18258
law 18296
subst 18261 18257 18053 18295 18297
+ 18249 1
+ 51 18290
= 18299 18300
spec 16756 18244 16757
spec 18301 18252 18302
subst 18256 18258 18054 18298 18303
* 51 18245
* 1 18245
+ 18305 18306
* 51 18249
* 5 18249
+ 18308 18309
= 18310 1
+ 18245 18306
+ 18249 18309
= 18313 18299
= 18309 1
* 1 18244
+ 52 18316
* 5 18248
+ 14807 18318
= 18319 1
+ 1 18316
+ 5 18318
= 18322 8
= 18318 1
* 1 18243
+ 18040 18325
* 5 18247
+ 519 18327
= 18328 18110
* 5 8
+ 519 59
= 18330 18331
spec 73 1 14859
spec 18332 18040 18333
refl 18326
law 18335
subst 18329 18325 18048 18334 18336
spec 18332 18243 18333
subst 18324 18326 18049 18337 18338
refl 18321
law 18340
subst 18323 18316 18049 18339 18341
+ 1 18318
= 18319 18343
refl 18317
law 18345
subst 18344 52 1 14867 18346
subst 18320 18321 18252 18342 18347
spec 14874 18244 14875
subst 18315 18317 18252 18348 18349
refl 18312
law 18351
subst 18314 18306 18252 18350 18352
+ 1 18309
= 18310 18354
= 18308 1
* 51 18244
+ 2654 18357
* 51 18248
+ 2654 18359
= 18360 1
+ 51 18357
+ 51 18359
= 18363 243
= 18359 1
* 51 18243
+ 55 18366
* 51 18247
+ 255 18368
= 18369 1
+ 1 18366
+ 5 18368
= 18372 8
= 18368 1
* 51 18040
+ 55 18375
* 51 519
+ 255 18377
= 18378 1
+ 1 18375
+ 5 18377
= 18381 8
spec 56 18040 2166
refl 18380
law 18384
subst 18382 18375 18040 18383 18385
+ 1 18377
= 18378 18387
refl 18376
law 18389
subst 18388 55 1 8581 18390
subst 18379 18380 18243 18386 18391
spec 16203 1 16204
spec 16202 18040 18393
subst 18374 18376 18243 18392 18394
refl 18371
law 18396
subst 18373 18366 18243 18395 18397
+ 1 18368
= 18369 18399
refl 18367
law 18401
subst 18400 55 1 8581 18402
subst 18370 18371 18244 18398 18403
spec 16202 18243 18393
subst 18365 18367 18244 18404 18405
refl 18362
law 18407
subst 18364 18357 18244 18406 18408
+ 1 18359
= 18360 18410
refl 18358
law 18412
subst 18411 2654 51 2659 18413
subst 18361 18362 18245 18409 18414
spec 16895 18244 16896
subst 18356 18358 18245 18415 18416
refl 18307
law 18418
subst 18355 18305 18245 18417 18419
subst 18311 18312 18253 18353 18420
spec 2676 1 2677
spec 2675 18245 18422
subst 18251 18307 18253 18421 18423
subst 18251 18253 18054 18304 18424
* 243 18056
* 2672 18059
= 18427 2673
= 18059 1
* 243 243
* 2672 2672
= 18431 1
+ 243 18243
spec 16755 18243 17311
* 1 243
+ 16893 18435
* 51 2672
* 5 2672
+ 18437 18438
= 18439 1
+ 243 18435
+ 2672 18438
= 18442 16754
= 18438 1
+ 52 18040
+ 14807 519
+ 1 519
= 18446 18447
refl 18445
law 18449
subst 18448 52 1 14867 18450
spec 14874 1 14875
subst 18444 18445 18243 18451 18452
refl 18441
law 18454
subst 18443 18435 18243 18453 18455
+ 1 18438
= 18439 18457
= 18437 1
+ 2654 255
= 18460 1
+ 51 55
+ 51 255
= 18463 243
refl 18462
law 18465
subst 18464 55 1 8581 18466
+ 1 255
= 18460 18468
refl 16894
law 18470
subst 18469 2654 51 2659 18471
subst 18461 18462 243 18467 18472
spec 16895 1 16896
subst 18459 16894 243 18473 18474
refl 18436
law 18476
subst 18458 16893 243 18475 18477
subst 18440 18441 18433 18456 18478
spec 2675 243 18422
subst 18432 18436 18433 18479 18480
subst 18432 18433 18245 18434 18481
* 243 193
* 2672 6
= 18484 2673
refl 18483
law 18486
subst 18485 193 243 2186 18487
* 1 6
= 18059 18489
refl 18056
law 18491
subst 18490 193 243 2186 18492
subst 18429 18483 18430 18488 18493
subst 18429 18430 18245 18482 18494
refl 18426
law 18496
subst 18428 18056 18245 18495 18497
* 1 18059
= 18060 18499
refl 18057
law 18501
subst 18500 193 243 2186 18502
subst 18242 18426 18246 18498 18503
subst 18242 18246 18054 18425 18504
refl 18058
law 18506
subst 18241 18057 18054 18505 18507
subst 18063 18223 18064 18240 18508
subst 18063 18064 18055 18222 18509
subst 18062 18058 18055 18510 18507
+ 51 243
+ 51 18243
* 18512 18513
+ 51 2672
+ 51 18247
* 18515 18516
= 18517 1
+ 1 18252
+ 51 18519
+ 18513 18520
+ 5 18254
+ 51 18522
+ 18516 18523
= 18524 1
+ 18243 18520
+ 51 18526
+ 18247 18523
+ 51 18528
= 18529 243
= 18528 1
+ 18040 18520
+ 1 18532
+ 519 18523
+ 5 18534
= 18535 8
= 18534 1
+ 18040 18519
+ 51 18538
+ 519 18522
+ 51 18540
= 18541 243
= 18540 1
spec 18276 18252 18277
subst 18543 18270 18052 18281 18544
refl 18539
law 18546
subst 18542 18538 18052 18545 18547
spec 18112 18519 18119
subst 18537 18539 18080 18548 18549
refl 18533
law 18551
subst 18536 18532 18080 18550 18552
spec 18283 18520 18284
subst 18531 18533 18081 18553 18554
subst 18531 18081 18054 18082 18555
refl 18527
law 18557
subst 18530 18526 18054 18556 18558
+ 18516 1
+ 51 18282
= 18560 18561
spec 16756 18243 16757
spec 18562 18520 18563
subst 18525 18527 18055 18559 18564
* 51 18513
* 243 18513
+ 18566 18567
* 51 18516
* 2672 18516
+ 18569 18570
= 18571 1
+ 18513 18567
+ 18516 18570
= 18574 18560
= 18570 1
+ 1 18048
+ 18513 18577
+ 5 18065
+ 18516 18579
= 18580 1
+ 18243 18577
+ 51 18582
+ 18247 18579
+ 51 18584
= 18585 243
= 18584 1
+ 18040 18577
+ 1 18588
+ 519 18579
+ 5 18590
= 18591 8
spec 18276 18048 18277
refl 18589
law 18594
subst 18592 18588 18252 18593 18595
spec 18283 18577 18284
subst 18587 18589 18519 18596 18597
refl 18583
law 18599
subst 18586 18582 18519 18598 18600
spec 18562 18577 18563
subst 18581 18583 18520 18601 18602
* 1 18513
+ 18566 18604
* 5 18516
+ 18569 18606
= 18607 1
+ 18513 18604
+ 18516 18606
= 18610 18560
= 18606 1
+ 52 18325
+ 14807 18327
= 18614 1
+ 1 18325
+ 5 18327
= 18617 8
refl 18616
law 18619
subst 18618 18325 18048 18334 18620
+ 1 18327
= 18614 18622
refl 18613
law 18624
subst 18623 52 1 14867 18625
subst 18615 18616 18577 18621 18626
spec 14874 18243 14875
subst 18612 18613 18577 18627 18628
refl 18609
law 18630
subst 18611 18604 18577 18629 18631
+ 1 18606
= 18607 18633
= 18569 1
+ 2654 18366
+ 2654 18368
= 18637 1
+ 51 18366
+ 51 18368
= 18640 243
refl 18639
law 18642
subst 18641 18366 18243 18395 18643
= 18637 18399
refl 18636
law 18646
subst 18645 2654 51 2659 18647
subst 18638 18639 18513 18644 18648
spec 16895 18243 16896
subst 18635 18636 18513 18649 18650
refl 18605
law 18652
subst 18634 18566 18513 18651 18653
subst 18608 18609 18578 18632 18654
spec 2675 18513 18422
subst 18576 18605 18578 18655 18656
subst 18576 18578 18520 18603 18657
refl 18573
law 18659
subst 18575 18567 18520 18658 18660
+ 1 18570
= 18571 18662
refl 18568
law 18664
subst 18663 18566 18513 18651 18665
subst 18572 18573 18521 18661 18666
* 18515 1
+ 55 2673
= 18668 18669
spec 2676 243 2677
spec 18670 18513 18671
subst 18518 18568 18521 18667 18672
subst 18518 18521 18055 18565 18673
* 193 1
s 18675
* 18512 18676
* 18515 18045
= 18678 18668
= 18045 1
+ 18243 51
+ 18247 51
= 18682 1
+ 51 18040
+ 1 18684
spec 16235 18040 16237
+ 18040 51
+ 1 18687
+ 519 51
+ 5 18689
= 18690 8
= 18110 18447
spec 15 18040 2166
spec 18692 51 18693
refl 18688
law 18695
subst 18691 18687 18684 18694 18696
spec 18283 51 18284
subst 18683 18688 18685 18697 18698
subst 18683 18685 18513 18686 18699
s 18243
= 1 18682
+ 18243 0
s 18703
+ 18247 0
s 18705
= 18706 193
add0 18243
law 18708
refl 18704
law 18710
subst 18707 18703 18243 18709 18711
addS 18243 0
law 18713
subst 18683 18704 18701 18712 18714
refl 18681
law 18716
subst 18702 18681 18701 18715 18717
= 18045 193
= 18044 1
* 243 1
* 2672 5
= 18722 1
+ 55 18040
+ 255 519
= 18725 18447
refl 18724
law 18727
subst 18726 55 1 8581 18728
spec 2675 1 18422
subst 18723 18724 18243 18729 18730
= 18044 64
refl 18675
law 18733
subst 18732 193 243 2186 18734
subst 18720 18721 18243 18731 18735
refl 18676
law 18737
subst 18719 18675 18243 18736 18738
subst 18680 18701 18681 18718 18739
subst 18680 18681 18513 18700 18740
refl 18677
law 18742
subst 18679 18676 18513 18741 18743
* 1 18045
= 18046 18745
s 193
= 11814 1
+ 243 51
+ 2672 51
= 18750 1
+ 51 2149
+ 51 2162
= 18753 243
refl 18752
law 18755
subst 18754 2149 243 2168 18756
spec 16755 51 17311
subst 18751 18752 18512 18757 18758
s 243
= 1 18750
+ 243 0
s 18762
+ 2672 0
s 18764
= 18765 193
add0 243
law 18767
refl 18763
law 18769
subst 18766 18762 243 18768 18770
addS 243 0
law 18772
subst 18751 18763 18760 18771 18773
refl 18749
law 18775
subst 18761 18749 18760 18774 18776
= 11814 193
refl 18747
law 18779
subst 18778 193 243 2186 18780
subst 18748 18760 18749 18777 18781
subst 18748 18749 18512 18759 18782
* 18747 18676
refl 18784
law 18785
subst 18746 18747 18512 18783 18786
subst 18047 18677 18514 18744 18787
subst 18047 18514 18055 18674 18788
subst 18047 18055 18058 18511 18789
subst 18043 193 5 8069 18790
mp 18036 18037 18791
intro 18792
mp 18033 2166 18793
intro 18794
gen 18795
mp 196 8055 18796
intro 18797
dne 18798
intro 18799
gen 18800
mp 527 18027 18801
intro 18802
spec 198 1 2166
mp 192 18804 8003
intro 18805
gen 18806
mp 518 18803 18807
intro 18808
imp 505 89
all 18810
= 13469 17
imp 18812 89
all 18813
imp 18814 89
imp 18815 89
imp 781 18816
imp 18817 89
imp 18818 89
all 18819
imp 18820 89
* 193 5
spec 495 18822 2166
spec 18821 17 18823
imp 789 89
all 18825
imp 18826 89
spec 18825 1 2166
imp 13476 789
* 552 1
+ 18830 5
= 18831 270
imp 18832 89
all 18833
imp 18834 89
imp 18835 89
imp 11302 18836
imp 18837 89
imp 18838 11311
all 18839
= 498 689
imp 18841 89
all 18842
imp 18843 89
imp 18844 89
imp 280 18845
imp 18846 89
= 689 282
imp 18848 89
all 18849
imp 18850 89
imp 18851 89
imp 280 18852
imp 18853 89
imp 18847 18854
all 18855
all 18856
spec 509 112 2166
spec 18857 17 18858
spec 18840 5 18859
spec 18829 1 18860
mp 505 18861 2166
mp 289 18828 18862
intro 18863
mp 18827 2166 18864
intro 18865
gen 18866
mp 18811 18824 18867
intro 18868
dne 18869
gen 18870
gen 18871
gen 18872
mp 516 18809 18873
intro 18874
mp 504 2166 13615
intro 18876
dne 18877
mp 280 2166 18878
mp 502 2166 2166
intro 18880
intro 18881
mp 504 2166 18882
intro 18883
dne 18884
spec 635 1 2166
= 1 13628
subst 18887 498 127 2166 13636
subst 3065 498 282 13637 18888
mp 283 18886 18889
intro 18890
mp 637 2166 18891
intro 18892
gen 18893
mp 501 18885 18894
intro 18895
dne 18896
mp 286 18879 18897
intro 18898
intro 18899
gen 18900
gen 18901
gen 18902
gen 18903
mp 510 18875 18904
intro 18905
= 484 168
imp 18907 89
all 18908
imp 18909 89
imp 18910 89
imp 482 18911
imp 18912 89
imp 18913 89
all 18914
imp 18915 89
imp 494 18916
all 18917
= 8074 0
imp 18919 89
all 18920
imp 18921 89
imp 18922 89
imp 8073 18923
imp 18924 89
imp 18925 89
all 18926
imp 18927 89
ind 494
+ 58 0
= 18930 0
imp 18931 89
all 18932
imp 18933 89
imp 18934 89
imp 435 18935
imp 18936 89
spec 18926 0 2166
mp 435 2166 17276
* 193 0
+ 18940 0
= 18941 0
spec 18932 0 2166
* 6 0
+ 18944 0
= 18945 1
mul0 193
law 18947
add0 18940
law 18949
subst 18946 18940 0 18948 18950
mp 18942 18943 18951
intro 18952
mp 18934 18939 18953
intro 18954
mp 18937 18938 18955
intro 18956
mp 18928 18929 18957
+ 736 5
= 18959 314
imp 18960 89
all 18961
imp 18962 89
imp 18963 89
imp 8089 18964
imp 18965 89
imp 18966 89
all 18967
imp 18968 89
mp 488 2166 2166
intro 18970
intro 18971
mp 490 2166 18972
intro 18973
dne 18974
+ 13667 5
= 18976 316
imp 18977 89
all 18978
imp 18979 89
imp 18980 89
imp 8104 18981
imp 18982 89
imp 18983 89
all 18984
imp 18985 89
= 6 314
imp 18987 89
= 11517 316
imp 18989 89
all 18990
imp 18991 89
+ 736 168
= 18993 314
imp 18994 89
all 18995
imp 18996 89
imp 18997 89
imp 18992 18998
imp 18999 89
spec 18984 6 2166
imp 7218 89
= 11522 5
imp 19003 89
all 19004
imp 19005 89
imp 19002 19006
imp 6994 19007
spec 210 6 2166
spec 19008 314 19009
mp 12833 19010 2166
mp 18988 19011 2166
mp 18992 2166 19012
+ 483 6
= 19014 168
spec 18995 1 2166
+ 317 168
= 19017 1
s 484
s 13658
= 19020 193
refl 19019
law 19022
subst 19021 484 17 2166 19023
addS 483 5
law 19025
subst 19018 19019 168 19024 19026
mp 19015 19016 19027
intro 19028
mp 18997 19013 19029
intro 19030
mp 19000 19001 19031
intro 19032
mp 18986 2166 19033
intro 19034
+ 736 0
= 19036 314
imp 19037 89
all 19038
imp 19039 89
imp 19040 89
imp 7683 19041
imp 19042 89
spec 18984 0 2166
spec 435 112 2166
mp 7683 2166 19045
* 314 193
+ 19047 0
= 19048 168
spec 19038 193 2166
+ 14081 0
= 19051 1
+ 483 314
= 13926 1
+ 64 1
+ 64 168
= 19055 19056
= 1 316
= 1 168
refl 6
law 19060
subst 19059 6 314 2166 19061
subst 19058 314 6 19062 7094
+ 58 6
refl 19064
law 19065
subst 19057 6 314 19063 19066
subst 19054 19014 168 19027 19067
mulS 314 1
law 19069
add0 19047
law 19071
subst 19052 19047 19053 19070 19072
subst 19052 19053 168 19068 19073
mp 19049 19050 19074
intro 19075
mp 19040 19046 19076
intro 19077
mp 19043 19044 19078
intro 19079
mp 18986 2166 19080
intro 19081
mp 18988 19035 19082
intro 19083
dne 19084
mp 18986 2166 19085
intro 19086
gen 19087
mp 487 18975 19088
intro 19089
dne 19090
intro 19091
mp 490 2166 13817
intro 19093
dne 19094
mp 482 19092 19095
mp 18969 2166 19096
intro 19097
gen 19098
mp 493 2166 19099
intro 19100
dne 19101
intro 19102
gen 19103
mp 18918 18958 19104
gen 19105
mp 496 18906 19106
intro 19107
= 8 314
imp 19109 89
all 19110
imp 19111 89
imp 19112 464
imp 379 19113
all 19114
imp 19115 468
imp 19116 89
imp 19117 89
imp 379 19118
imp 19119 89
imp 19120 89
all 19121
imp 19122 89
imp 476 19123
all 19124
imp 1634 464
imp 379 19126
all 19127
imp 19128 200
imp 19129 89
imp 19130 89
imp 379 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
ind 476
= 59 168
imp 19138 89
all 19139
imp 19140 89
imp 1634 19141
imp 379 19142
all 19143
imp 102 89
imp 19144 19145
imp 19146 89
imp 19147 89
imp 435 19148
imp 19149 89
spec 19134 193 2166
spec 181 0 2166
spec 5175 0 8218
mp 379 19153 2166
mp 1634 19154 2166
mp 1661 19152 19155
intro 19156
dne 19157
intro 19158
intro 19159
gen 19160
mp 19144 2166 19161
mp 102 19162 13451
intro 19163
mp 19147 18939 19164
intro 19165
mp 19150 19151 19166
intro 19167
mp 19136 19137 19168
= 8 316
imp 19170 89
all 19171
imp 19172 89
imp 19173 464
imp 379 19174
all 19175
imp 19176 5609
imp 19177 89
imp 19178 89
imp 379 19179
imp 19180 89
imp 19181 89
all 19182
imp 19183 89
* 5 168
= 243 19185
imp 19186 89
all 19187
imp 19188 89
* 17 314
= 59 19190
imp 19191 89
all 19192
imp 19193 89
imp 19112 19194
imp 379 19195
all 19196
= 113 19185
imp 19198 89
all 19199
imp 19200 89
imp 19201 89
imp 19197 19202
imp 19203 89
imp 19204 89
imp 19189 19205
imp 19206 89
spec 19182 18489 2166
spec 442 6 9176
mp 379 19209 2166
spec 435 5 2166
mp 8023 19210 19211
mp 19189 2166 19212
imp 19059 89
= 70 112
imp 19215 89
all 19216
imp 19217 89
= 70 148
imp 19219 89
all 19220
imp 19221 89
imp 19218 19222
spec 456 1 2166
spec 455 5 19224
spec 19223 168 19225
imp 543 587
imp 379 19227
spec 19228 1 2166
mp 379 19229 2166
spec 458 17 16590
spec 209 168 16588
mp 19112 19232 2166
mp 19214 19233 2166
mp 482 19231 19234
mp 347 19230 19235
mp 464 19226 19236
mp 19194 2166 19237
intro 19238
= 64 19185
spec 19192 5 2166
= 7545 19190
subst 5677 1 168 2166 5679
* 1 314
= 483 19244
spec 66 168 2166
spec 19245 5 19246
subst 19242 168 1 19243 19247
mp 19240 19241 19248
intro 19249
mp 19194 2166 19250
intro 19251
mp 19214 19239 19252
intro 19253
dne 19254
intro 19255
intro 19256
gen 19257
mp 19197 2166 19258
= 8 19185
imp 19260 89
all 19261
imp 19262 89
spec 8386 1 8387
spec 6619 18489 19264
mp 121 19265 2166
spec 385 1 2166
spec 384 6 19267
mp 8023 19268 19211
mp 19263 19266 19269
mp 19201 19259 19270
intro 19271
mp 19204 19213 19272
intro 19273
mp 19207 19208 19274
intro 19275
intro 19276
mp 121 2166 2166
intro 19278
intro 19279
mp 469 2166 19280
intro 19281
dne 19282
mp 121 19277 19283
intro 19284
mp 467 2166 2166
intro 19286
intro 19287
mp 469 2166 19288
intro 19289
dne 19290
mp 467 19285 19291
intro 19292
mp 470 2166 2166
intro 19294
intro 19295
mp 472 2166 19296
intro 19297
dne 19298
mp 470 19293 19299
intro 19300
mp 472 2166 12794
intro 19302
dne 19303
mp 379 19301 19304
intro 19305
mp 473 19306 2166
mp 19184 2166 19307
intro 19308
gen 19309
mp 475 2166 19310
intro 19311
dne 19312
intro 19313
gen 19314
mp 19125 19169 19315
gen 19316
mp 478 19108 19317
intro 19318
+ 3210 1
= 19320 2162
imp 19321 89
all 19322
imp 19323 89
= 10030 18
imp 19325 89
all 19326
imp 19327 89
imp 19328 3198
all 19329
spec 166 5 2166
spec 19330 1 19331
spec 164 51 19332
= 169 2162
imp 19334 89
all 19335
imp 19336 89
= 19320 168
imp 19338 89
all 19339
imp 19340 89
+ 9984 1
= 19342 314
imp 19343 89
all 19344
imp 19345 89
= 19342 5
imp 19347 89
all 19348
imp 19349 89
imp 6994 19350
imp 19346 19351
+ 10019 1
= 19353 17
imp 19354 89
all 19355
imp 19356 89
= 19353 5
imp 19358 89
all 19359
imp 19360 89
imp 108 19361
imp 19357 19362
all 19363
spec 125 2162 2166
spec 19364 6 19365
spec 19352 2149 19366
= 2162 6
imp 7219 19350
spec 110 2162 2166
spec 19369 6 19370
subst 19059 6 2672 7232 19061
subst 7219 2672 6 19372 3214
mp 19368 19371 19373
mp 19341 19367 19374
= 7 2162
imp 19376 89
all 19377
imp 19378 89
imp 186 6994
imp 7731 19380
spec 8432 193 8433
spec 19381 2149 19382
mp 173 19383 2166
= 193 2149
imp 2165 186
spec 110 193 2166
spec 19386 2149 19387
subst 2169 2149 243 2168 2184
subst 2165 243 2149 19389 2186
mp 19385 19388 19390
mp 19379 19384 19391
mp 19337 19375 19392
mp 19324 19333 19393
intro 19394
gen 19395
gen 19396
mp 460 19319 19397
intro 19398
= 7208 528
imp 19400 89
all 19401
imp 19402 89
* 112 64
= 19404 69
spec 19401 64 2166
* 127 2901
= 19407 1
* 445 5
* 1520 17
= 19410 7545
refl 19409
law 19412
subst 19411 445 17 2166 19413
= 1 19410
spec 9906 5 9912
subst 19415 19409 19404 19416 19413
subst 19408 19409 69 19414 19417
mp 19405 19406 19418
intro 19419
mp 19403 2166 19420
intro 19421
gen 19422
mp 448 2166 19423
intro 19424
dne 19425
intro 19426
gen 19427
gen 19428
gen 19429
mp 457 19399 19430
intro 19431
+ 2654 1
= 19433 69
imp 19434 89
all 19435
imp 19436 89
= 243 2654
imp 19438 89
all 19439
imp 19440 89
= 19433 5
imp 19442 89
all 19443
imp 19444 89
imp 19445 379
imp 19441 19446
spec 5176 2654 5177
spec 19447 59 19448
= 51 2654
= 51 1
imp 19451 379
spec 110 51 2166
spec 19452 2654 19453
= 1 2654
refl 2654
law 19456
subst 19455 2654 51 2659 19457
mp 19450 19454 19458
mp 19441 19449 19459
= 19433 148
imp 19461 89
all 19462
imp 19463 89
imp 379 19464
imp 664 19465
= 14349 1520
imp 19467 89
all 19468
imp 19469 89
imp 108 19470
imp 539 19471
all 19472
spec 14364 5 14365
spec 19473 51 19474
spec 19466 1 19475
mp 247 19476 2166
mp 379 19477 2166
mp 19437 19460 19478
intro 19479
intro 19480
gen 19481
gen 19482
mp 444 19432 19483
intro 19484
gen 8029
mp 436 19485 19486
intro 19487
= 51 262
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
imp 260 19493
imp 19494 89
= 51 282
imp 19496 89
all 19497
imp 19498 89
imp 19499 89
imp 280 19500
imp 19501 89
s 348
+ 19503 1
= 19504 296
imp 19505 89
all 19506
imp 19507 89
+ 301 348
= 51 19509
imp 19510 89
all 19511
imp 19512 89
imp 19513 89
imp 19508 19514
imp 19515 89
imp 19502 19516
imp 398 19517
all 19518
all 19519
imp 19495 89
imp 19520 19521
imp 19522 89
imp 19523 89
imp 19495 19524
imp 19525 89
imp 19526 89
all 19527
imp 19528 89
spec 428 51 2166
s 2654
= 238 19531
imp 19532 89
all 19533
imp 19534 89
* 1 19531
+ 19536 51
= 51 19537
imp 19538 89
all 19539
imp 19540 89
imp 19541 89
imp 19535 19542
imp 19543 89
* 168 51
s 19545
= 7 19546
imp 19547 89
all 19548
imp 19549 89
* 1 19546
+ 19551 5
= 51 19552
imp 19553 89
all 19554
imp 19555 89
imp 19556 89
imp 19550 19557
imp 19558 89
s 1662
+ 19560 1
* 294 51
s 19562
= 19561 19563
imp 19564 89
all 19565
imp 19566 89
* 1 19563
+ 19568 1662
= 51 19569
imp 19570 89
all 19571
imp 19572 89
imp 19573 89
imp 19567 19574
imp 19575 89
imp 19559 19576
imp 398 19577
all 19578
all 19579
imp 19544 89
imp 19580 19581
imp 19582 89
imp 19583 89
imp 19544 19584
imp 19585 89
spec 19527 51 2166
+ 237 0
= 19588 19531
spec 19533 0 2166
= 19588 1
= 1 19531
= 19531 1
= 19531 193
refl 19531
law 19595
subst 19594 2654 51 2659 19596
subst 19593 237 2649 2697 19597
subst 19592 19531 2649 19598 19596
+ 2649 0
add0 2649
law 19601
= 19588 2170
refl 19588
law 19604
subst 19603 237 2649 2697 19605
subst 19591 19600 2649 19602 19606
subst 19591 2649 19531 19599 19607
mp 19589 19590 19608
intro 19609
mp 19535 2166 19610
* 0 19531
+ 19612 51
= 51 19613
spec 19539 0 2166
= 1 19613
= 19613 1
+ 0 51
spec 3 51 2166
= 19613 2149
= 19612 1
* 0 2649
spec 49 2649 2166
= 19612 48
refl 19612
law 19625
subst 19624 19531 2649 19598 19626
subst 19621 19622 0 19623 19627
refl 19613
law 19629
subst 19620 19612 0 19628 19630
subst 19617 19618 51 19619 19631
subst 19616 19613 51 19632 19630
mp 19614 19615 19633
intro 19634
mp 19541 19611 19635
intro 19636
mp 19544 2166 19637
mp 19580 2166 12879
mp 19544 19639 19637
intro 19640
mp 19583 19638 19641
intro 19642
mp 19586 19587 19643
intro 19644
mp 19529 19530 19645
intro 19646
gen 19647
mp 431 19488 19648
intro 19649
= 1605 17
imp 19651 89
all 19652
imp 19653 89
= 113 148
imp 19655 89
all 19656
imp 19657 89
= 128 146
imp 19659 89
all 19660
imp 19661 89
imp 6832 800
imp 19662 19663
spec 8386 70 8387
spec 19664 5 19665
= 128 1520
imp 19667 89
all 19668
imp 19669 89
imp 379 19670
spec 385 17 2166
spec 19671 1 19672
mp 379 19673 7947
mp 19658 19666 19674
= 148 1
imp 19676 6832
spec 110 70 2166
spec 19677 5 19678
mp 387 19679 2166
mp 19654 19675 19680
intro 19681
mul0 17
law 19683
= 148 445
refl 70
law 19686
subst 19685 1 0 2166 19687
subst 19676 5943 0 19684 19688
= 1 148
subst 19690 70 5 2166 19687
subst 1527 70 0 19689 19691
mp 253 2166 19692
intro 19693
mp 192 19682 19694
mp 117 2166 19695
intro 19696
gen 19697
mp 389 2166 19698
intro 19699
dne 19700
intro 19701
intro 19702
gen 19703
gen 19704
mp 394 19650 19705
intro 19706
+ 7188 1
= 19708 69
imp 19709 89
all 19710
imp 19711 89
= 25 7188
imp 19713 89
all 19714
imp 19715 89
= 113 7190
imp 19717 89
all 19718
imp 19719 89
+ 7190 1
= 19721 5
imp 19722 89
all 19723
imp 19724 89
imp 19725 121
imp 19720 19726
spec 6620 14807 6621
spec 19727 59 19728
= 5 14807
imp 1527 121
spec 110 5 2166
spec 19731 14807 19732
= 1 7188
refl 14807
law 19735
subst 19734 14807 5 9706 19736
mp 19730 19733 19737
mp 19716 19729 19738
= 19721 148
imp 19740 89
all 19741
imp 19742 89
imp 379 19743
imp 5532 19744
all 6854
= 6856 148
imp 19747 89
all 19748
imp 19749 89
imp 108 19750
imp 7723 19751
all 19752
all 19753
spec 157 5 2166
spec 19754 5 19755
spec 19746 51 19756
spec 19745 1 19757
mp 12825 19758 12827
mp 379 19759 2166
mp 19712 19739 19760
intro 19761
gen 19762
gen 19763
mp 386 19707 19764
intro 19765
mp 366 2166 2166
intro 19767
intro 19768
mp 368 2166 19769
intro 19770
dne 19771
mp 363 2166 2166
intro 19773
intro 19774
mp 365 19772 19775
intro 19776
dne 19777
mp 242 19778 2166
mp 247 19779 2166
intro 19780
intro 19781
intro 19782
gen 19783
gen 19784
gen 19785
mp 375 19766 19786
intro 19787
imp 5677 89
spec 209 5 16588
imp 468 347
spec 206 5 2166
spec 19791 1 19792
mp 200 19793 2166
mp 204 19790 19794
spec 19731 1 19732
subst 5677 1 5 2166 5679
mp 104 19796 19797
mp 108 2166 19798
intro 19799
mp 19789 19795 19800
intro 19801
gen 19802
gen 19803
mp 236 19788 19804
intro 19805
imp 1424 216
imp 132 191
imp 19808 89
imp 19807 19809
imp 19810 89
imp 19811 89
all 19812
imp 19813 89
spec 19812 1 2166
intro 2166
mp 220 2166 19816
mp 117 2166 2166
intro 19818
dne 19819
intro 19820
mp 221 19817 19821
intro 19822
mp 224 19815 19823
intro 19824
mp 19814 2166 19825
intro 19826
gen 19827
mp 203 19794 19828
intro 19829
dne 19830
mp 227 2166 19831
intro 19832
= 2170 5
imp 204 19834
imp 108 1652
imp 19836 89
imp 19835 19837
imp 19838 89
spec 225 0 2166
= 2172 1
spec 213 5 6597
mp 204 19842 2166
mp 108 19843 2166
subst 19841 1 5 19844 2176
intro 19845
mp 19835 2166 19846
mp 19836 19847 6012
intro 19848
mp 19839 19840 19849
intro 19850
mp 227 2166 19851
intro 19852
mp 200 19833 19853
intro 19854
dne 19855
gen 19856
gen 19857
mp 229 19806 19858
intro 19859
spec 8432 1 8433
spec 16374 5 19861
spec 11795 1 11796
mp 108 19863 2166
mp 187 19864 2166
mp 186 19862 19865
mp 204 19866 2166
mp 8418 8419 19867
intro 19868
dne 19869
intro 19870
intro 19871
gen 19872
gen 19873
mp 215 19860 19874
intro 19875
mp 192 18804 2166
spec 1580 1 2166
+ 316 5
= 19879 1
= 1 133
refl 135
law 19882
subst 19881 135 17 2166 19883
subst 1468 17 135 19884 5460
= 19879 128
+ 51 7184
+ 112 193
+ 127 6
= 1 19889
= 19889 1
+ 127 2672
= 19892 1
+ 51 7146
= 19894 243
spec 15194 1 15195
refl 10010
law 19897
subst 19895 113 7184 19896 19898
+ 127 243
+ 51 128
= 19900 19901
spec 15206 51 15207
spec 19902 1 19903
subst 19893 10010 19887 19899 19904
= 19889 128
refl 19888
law 19907
subst 19906 193 243 2186 19908
subst 19891 10009 19887 19905 19909
subst 19890 19888 19887 19910 19908
+ 9958 1
+ 10007 5
= 19913 1
+ 10007 1
= 19915 19901
spec 16756 112 16757
spec 19916 1 19917
subst 19914 10010 19887 19899 19918
= 19879 13
refl 315
law 19921
subst 19920 314 9958 15778 19922
subst 19880 19912 19887 19919 19923
subst 19880 19887 19888 19911 19924
subst 19886 193 5 8069 19925
subst 19880 135 17 19885 19926
mp 1362 19878 19927
intro 19928
mp 1582 2166 19929
intro 19930
gen 19931
mp 196 19877 19932
intro 19933
dne 19934
mp 1365 2166 19935
intro 19936
= 112 113
subst 19938 0 1 5680 9744
subst 3158 25 5 2166 19939
mp 37 2166 19940
intro 19941
dne 19942
mp 1365 2166 19943
intro 19944
mp 192 19937 19945
intro 19946
dne 19947
mp 1365 2166 19948
intro 19949
gen 19950
mp 107 2166 19951
intro 19952
dne 19953
intro 19954
intro 19955
gen 19956
gen 19957
mp 211 19876 19958
intro 19959
= 8 168
imp 19961 89
all 19962
imp 19963 89
imp 1441 19964
all 19965
imp 206 19966
all 19967
imp 97 89
imp 19969 1634
all 19970
ind 206
mp 97 2166 5462
intro 19973
dne 19974
intro 19975
gen 19976
mp 19971 19972 19977
= 25 314
imp 19979 89
all 19980
imp 19981 89
spec 174 17 8548
spec 5610 1 2166
imp 800 7707
spec 175 17 2166
spec 19985 1 19986
mp 121 19987 2166
subst 1369 193 5 8069 19988
mp 1365 2166 19989
intro 19990
mp 468 19984 19991
mp 347 19983 19992
subst 19173 193 5 8069 19993
mp 19982 2166 19994
intro 19995
gen 19996
mp 196 19877 19997
intro 19998
dne 19999
mp 19964 2166 20000
intro 20001
spec 97 6 2166
subst 19112 0 1 5680 20003
mp 19964 2166 20004
intro 20005
mp 192 20002 20006
intro 20007
dne 20008
intro 20009
gen 20010
intro 20011
gen 20012
mp 19968 19978 20013
mp 207 19960 20014
intro 20015
= 193 0
imp 20017 89
= 6 193
imp 20019 89
all 20020
imp 20021 89
imp 20018 20022
imp 198 20023
all 20024
imp 1652 89
= 0 193
imp 20027 89
all 20028
imp 20029 89
imp 20026 20030
ind 198
mp 1652 2166 3082
intro 20033
dne 20034
intro 20035
mp 20031 20032 20036
= 193 193
spec 20020 1 2166
mp 20038 20039 2188
intro 20040
intro 20041
intro 20042
gen 20043
mp 20025 20037 20044
mp 199 20016 20045
intro 20046
mp 186 19862 2166
spec 110 1 2166
spec 109 5 20049
subst 1487 5 1 2166 3812
mp 5677 20050 20051
mp 204 20048 20052
mp 8418 8419 20053
intro 20054
intro 20055
gen 20056
gen 20057
mp 190 20047 20058
intro 20059
nz 1
law 20061
+ 5 193
= 20063 2172
+ 1 6
= 20065 2170
= 6 0
imp 20066 20067
+ 1 168
= 20069 13
= 168 5
imp 20070 20071
all 20072
spec 46 193 2166
spec 20073 0 20074
spec 20068 5 20075
+ 17 6
= 20077 1
= 1 7220
refl 2172
law 20080
subst 20079 2172 5 7224 20081
subst 17290 5 2172 20082 2166
+ 17 2672
= 20084 1
+ 17 243
= 20086 17299
spec 15048 51 15049
spec 20087 1 20088
subst 20085 16234 17287 17297 20089
= 20077 25
refl 20063
law 20092
subst 20091 193 243 2186 20093
subst 20078 16233 17287 20090 20094
subst 20078 17287 7 17309 20095
subst 20078 7 2172 20083 20096
mp 20064 20076 20097
mp 20017 20062 20098
mp 89 2166 20099
intro 20100
gen 20101
mp 179 2166 20102
intro 20103
dne 20104
intro 20105
gen 20106
mp 182 20060 20107
intro 20108
spec 7729 1 2166
= 7315 193
subst 8322 25 5 2166 8325
subst 1487 5 25 20112 3812
= 7315 1
+ 51 42
s 25
= 1 7316
= 7316 1
+ 42 51
+ 8261 51
= 20120 1
+ 1 7180
spec 16235 17 16237
+ 1 3210
+ 5 9984
= 20125 8
refl 20124
law 20127
subst 20126 3210 7180 9983 20128
= 8262 15046
spec 22 17 14757
spec 20130 51 20131
subst 20121 20124 20122 20129 20132
subst 20121 20122 20115 20123 20133
s 42
= 1 20120
+ 42 0
s 20137
+ 8261 0
s 20139
= 20140 193
add0 42
law 20142
refl 20138
law 20144
subst 20141 20137 42 20143 20145
addS 42 0
law 20147
subst 20121 20138 20135 20146 20148
refl 20119
law 20150
subst 20136 20119 20135 20149 20151
= 7316 193
refl 20116
law 20154
subst 20153 25 42 8323 20155
subst 20118 20135 20119 20152 20156
subst 20118 20119 20115 20134 20157
subst 20117 20116 20115 20158 20155
+ 9958 5
= 20160 1
+ 51 135
= 20162 243
refl 17299
law 20164
subst 20163 25 42 8323 20165
= 19912 10010
spec 16756 17 16757
spec 20167 1 20168
subst 20161 17299 20115 20166 20169
= 7315 13
refl 169
law 20172
subst 20171 168 7180 9998 20173
subst 20114 17298 20115 20170 20174
subst 20114 20115 20116 20159 20175
subst 20111 25 5 20113 20176
mp 170 20110 20177
intro 20178
mp 7731 2166 20179
intro 20180
gen 20181
mp 107 2166 20182
intro 20183
dne 20184
intro 20185
gen 20186
gen 20187
mp 176 20109 20188
intro 20189
spec 130 1 2166
+ 113 5
= 20192 18
= 10030 113
= 7146 112
imp 20194 20195
= 12344 8
= 12343 5
imp 20197 20198
all 20199
spec 40 113 2166
spec 20200 17 20201
spec 20196 5 20202
+ 7146 17
= 20204 1
+ 1 8261
+ 133 5
= 1 20207
= 20207 1
+ 8284 5
= 20210 1
+ 5 7184
spec 32 112 15064
+ 17 7146
= 20214 25
refl 15046
law 20216
subst 20215 113 7184 19896 20217
+ 17 128
= 8285 20219
spec 14715 112 14716
spec 20220 1 20221
subst 20211 15046 20212 20218 20222
subst 20211 20212 20206 20213 20223
= 20207 13
spec 15194 5 15195
refl 159
law 20227
subst 20225 135 8261 20226 20228
subst 20209 8262 20206 20224 20229
subst 20208 159 20206 20230 20228
+ 7184 5
+ 5 127
+ 20233 17
= 20234 1
+ 1 135
+ 5 133
= 20237 8
refl 20236
law 20239
subst 20238 135 8261 20226 20240
+ 20233 1
= 20242 10013
spec 22 112 14757
spec 20243 5 20244
subst 20235 20236 20206 20241 20245
= 20204 42
refl 20192
law 20248
subst 20247 113 7184 19896 20249
subst 20205 20232 20206 20246 20250
subst 20205 20206 159 20231 20251
subst 20205 159 18 2166 20252
mp 20193 20203 20253
mp 114 20191 20254
intro 20255
mp 132 2166 20256
intro 20257
gen 20258
mp 162 2166 20259
intro 20260
dne 20261
intro 20262
gen 20263
gen 20264
gen 20265
mp 167 20190 20266
intro 20267
= 2072 146
imp 20269 89
all 20270
imp 20271 89
= 1938 1166
imp 20273 89
all 20274
imp 20275 89
+ 1662 7208
+ 1166 20277
= 20278 146
spec 20274 20277 2166
+ 11337 64
+ 1937 20281
= 20282 1086
= 1 14603
refl 646
law 20285
subst 20284 646 127 2166 20286
subst 7445 127 646 20287 7852
* 14603 5
+ 11337 20289
+ 1937 20290
* 14603 1
= 20291 20292
= 1 7146
refl 113
law 20295
subst 20294 113 17 2166 20296
subst 1468 17 113 20297 5460
= 20291 1
+ 1662 941
+ 7905 20300
+ 64 20301
* 646 113
* 14603 7146
= 1 20304
= 20304 1
+ 5 399
* 20307 7184
+ 17 270
* 20309 20233
= 20310 1
+ 64 1662
+ 7905 941
+ 20312 20313
+ 2901 11337
+ 981 11245
+ 20315 20316
= 20317 1
+ 1662 20313
+ 64 20319
+ 11337 20316
+ 2901 20321
= 20322 2902
+ 11337 8619
+ 981 16741
= 20324 20325
spec 17719 7905 17720
spec 20326 941 20327
refl 20320
law 20329
subst 20323 20319 20301 20328 20330
+ 20315 1
+ 2901 16741
= 20332 20333
spec 15563 1662 15564
spec 20334 20313 20335
subst 20318 20320 20302 20331 20336
* 5 7184
* 399 7184
+ 20338 20339
* 17 20233
* 270 20233
+ 20341 20342
= 20343 1
+ 20312 20339
+ 20315 20342
= 20346 20332
= 20342 1
+ 4737 1166
+ 4601 1937
= 20350 1
+ 7905 1166
+ 981 1937
= 20353 8619
spec 15277 112 15278
refl 20352
law 20356
subst 20354 1166 941 20355 20357
+ 1 1937
= 20350 20359
refl 20349
law 20361
subst 20360 4737 7905 15279 20362
subst 20351 20352 20313 20358 20363
* 270 8
+ 4601 15276
= 20365 20366
* 689 8
+ 5100 17863
= 20368 20369
all 20370
spec 74 399 2166
spec 20371 1 20372
spec 20367 112 20373
subst 20348 20349 20313 20364 20374
refl 20345
law 20376
subst 20347 20339 20313 20375 20377
+ 1 20342
= 20343 20379
= 20341 1
+ 59 1662
+ 69 11337
= 20383 17556
refl 20382
law 20385
subst 20384 59 64 16797 20386
spec 14823 1 14824
spec 72 112 20388
subst 20381 20382 20312 20387 20389
refl 20340
law 20391
subst 20380 20338 20312 20390 20392
subst 20344 20345 20314 20378 20393
* 20309 1
+ 70 15276
= 20395 20396
* 135 1
+ 445 59
= 20398 20399
all 20400
spec 80 5 2166
spec 20401 399 20402
spec 20397 7184 20403
subst 20311 20340 20314 20394 20404
subst 20311 20314 20302 20337 20405
* 20307 113
* 20309 7146
= 20408 20395
refl 20407
law 20410
subst 20409 113 7184 19896 20411
* 1 7146
= 20304 20413
spec 14915 5 14916
refl 20303
law 20416
subst 20414 646 20307 20415 20417
subst 20306 20407 20308 20412 20418
subst 20306 20308 20302 20406 20419
subst 20305 20303 20302 20420 20417
+ 7905 1662
+ 64 20422
+ 941 20423
+ 981 11337
+ 2901 20425
+ 11245 20426
= 20427 1
+ 941 20422
+ 64 20429
+ 11245 20425
+ 2901 20431
= 20432 2902
= 20431 1
+ 941 1662
+ 7905 20435
+ 11245 11337
+ 981 20437
= 20438 8619
+ 11245 1
+ 1 11245
= 20440 20441
spec 15 941 2166
spec 20442 1662 20443
refl 20436
law 20445
subst 20439 20435 20300 20444 20446
+ 11245 8619
+ 981 20440
= 20448 20449
+ 11272 8
+ 11272 1
+ 5 20452
= 20451 20453
all 20454
spec 34 941 2166
spec 20455 7905 20456
spec 20450 1662 20457
subst 20434 20436 20301 20447 20458
refl 20430
law 20460
subst 20433 20429 20301 20459 20461
+ 11245 2902
+ 2901 20440
= 20463 20464
spec 20455 64 20456
spec 20465 20422 20466
subst 20428 20430 20302 20462 20467
* 646 1
+ 1662 20469
+ 941 20470
+ 11245 20290
= 20472 20440
= 20290 1
+ 64 7905
+ 1662 20475
+ 2901 981
+ 11337 20477
= 20478 1
+ 1662 7905
+ 64 20480
+ 11337 981
+ 2901 20482
= 20483 2902
spec 17557 7905 17558
refl 20481
law 20486
subst 20484 20480 20422 20485 20487
+ 11337 2902
= 20489 20333
spec 17719 64 17720
spec 20490 7905 20491
subst 20479 20481 20423 20488 20492
= 20290 16741
= 20289 1
* 20307 1
* 20309 5
= 20497 1
+ 59 4737
+ 69 4601
= 20500 1
+ 64 4737
+ 2901 4601
= 20503 2902
refl 20502
law 20505
subst 20504 4737 7905 15279 20506
= 20500 15283
refl 20499
law 20509
subst 20508 59 64 16797 20510
subst 20501 20502 20475 20507 20511
spec 20397 1 20403
subst 20498 20499 20475 20512 20513
= 20289 64
refl 20469
law 20516
subst 20515 646 20307 20415 20517
subst 20495 20496 20475 20514 20518
refl 20470
law 20520
subst 20494 20469 20475 20519 20521
subst 20474 20476 20423 20493 20522
refl 20471
law 20524
subst 20473 20470 20423 20523 20525
+ 1 20290
= 20291 20527
+ 1166 20470
refl 20529
law 20530
subst 20528 1166 941 20355 20531
subst 20299 20471 20424 20526 20532
subst 20299 20424 20302 20468 20533
subst 20299 20302 20303 20421 20534
subst 20293 113 17 20298 20535
subst 20283 646 127 20288 20536
mp 20279 20280 20537
intro 20538
mp 20276 2166 20539
intro 20540
gen 20541
mp 116 2166 20542
intro 20543
dne 20544
mp 20272 2166 20545
intro 20546
gen 20547
mp 131 2166 20548
intro 20549
dne 20550
intro 20551
intro 20552
gen 20553
gen 20554
gen 20555
gen 20556
mp 158 20268 20557
intro 20558
= 8342 133
imp 20560 89
all 20561
imp 20562 89
+ 1169 1
= 20564 7284
imp 20565 89
all 20566
imp 20567 89
+ 7284 8
= 20569 133
spec 20566 8 2166
+ 1169 18
= 20572 7184
+ 14603 1
= 20572 20574
= 20572 1
+ 5 8301
+ 1 20577
+ 646 113
+ 14603 7146
= 1 20580
= 20580 1
+ 20307 7184
+ 20309 20233
= 20584 1
+ 1 8301
+ 5 20586
spec 32 8301 15064
+ 399 7184
+ 5 20589
+ 270 20233
+ 17 20591
= 20592 25
= 20591 1
+ 1 7284
+ 5 1169
= 20596 8
spec 14915 112 14916
refl 20595
law 20599
subst 20597 7284 8301 20598 20600
+ 689 8
+ 5 3263
= 20602 20603
all 20604
spec 34 399 2166
spec 20605 1 20606
spec 9975 112 20607
subst 20594 20595 20586 20601 20608
refl 20590
law 20610
subst 20593 20589 20586 20609 20611
+ 20309 1
+ 17 1899
= 20613 20614
spec 14715 399 14716
spec 20615 7184 20616
subst 20585 20590 20587 20612 20617
subst 20585 20587 20578 20588 20618
+ 20307 113
+ 20309 7146
= 20621 20613
refl 20620
law 20623
subst 20622 113 7184 19896 20624
+ 1 7146
= 20580 20626
refl 20579
law 20628
subst 20627 646 20307 20415 20629
subst 20582 20620 20583 20625 20630
subst 20582 20583 20578 20619 20631
subst 20581 20579 20578 20632 20629
+ 8301 13
+ 127 270
+ 20635 8300
= 20636 1
+ 1 20307
+ 112 20638
+ 5 20309
+ 127 20640
= 20641 1
+ 112 20307
+ 1 20643
+ 127 20309
+ 5 20645
= 20646 8
+ 127 25
= 20648 20219
spec 15206 5 15207
spec 20649 399 20650
refl 20644
law 20652
subst 20647 20643 20577 20651 20653
spec 10014 20307 15214
subst 20642 20644 20578 20654 20655
+ 399 13
+ 112 20657
+ 270 8300
+ 127 20659
= 20660 128
= 20659 1
+ 1 646
+ 5 14603
= 20664 8
refl 20663
law 20666
subst 20665 646 20307 20415 20667
spec 9975 5 20607
subst 20662 20663 20638 20668 20669
refl 20658
law 20671
subst 20661 20657 20638 20670 20672
+ 20635 1
+ 127 1899
= 20674 20675
+ 646 1
= 20677 15203
all 20678
spec 23 112 2166
spec 20679 399 20680
spec 20676 13 20681
subst 20637 20658 20639 20673 20682
subst 20637 20639 20578 20656 20683
+ 8301 8
+ 20635 18
= 20686 20674
refl 20685
law 20688
subst 20687 8 13 15006 20689
+ 1 18
= 20572 20691
refl 20569
law 20693
subst 20692 7284 8301 20598 20694
subst 20576 20685 20634 20690 20695
subst 20576 20634 20578 20684 20696
subst 20576 20578 20579 20633 20697
subst 20575 113 17 20298 20698
subst 20573 646 127 20288 20699
mp 20570 20571 20700
intro 20701
mp 20568 2166 20702
intro 20703
gen 20704
mp 116 2166 20705
intro 20706
dne 20707
mp 20563 2166 20708
intro 20709
gen 20710
mp 131 2166 20711
intro 20712
dne 20713
intro 20714
intro 20715
gen 20716
gen 20717
gen 20718
gen 20719
mp 145 20559 20720
intro 20721
= 10012 17
spec 7721 8 2166
+ 399 18
= 20725 1
= 20725 13
= 1 12343
subst 20728 7146 112 2166 12468
refl 112
law 20730
subst 7389 112 7146 20729 20731
+ 1 20233
+ 12343 5
= 1 20734
= 20734 1
+ 12630 5
= 20737 1
+ 5 7838
spec 32 127 15064
+ 17 646
= 20741 25
spec 9964 1 9965
refl 10013
law 20744
subst 20742 128 7838 20743 20745
+ 12630 1
+ 17 1283
= 20747 20748
spec 14715 127 14716
spec 20749 1 20750
subst 20738 10013 20739 20746 20751
subst 20738 20739 20733 20740 20752
= 20734 13
spec 9964 5 9965
refl 10030
law 20756
subst 20754 7146 20233 20755 20757
subst 20736 20242 20733 20753 20758
subst 20735 10030 20733 20759 20757
+ 127 13
+ 399 8300
= 20762 1
+ 5 12343
= 20764 8
refl 20626
law 20766
subst 20765 7146 20233 20755 20767
spec 9976 1 9977
spec 15205 5 20769
subst 20763 20626 20733 20768 20770
= 20725 1283
refl 10012
law 20773
subst 20772 8 13 15006 20774
subst 20726 20761 20733 20771 20775
subst 20726 20733 10030 20760 20776
subst 20727 7146 112 20732 20777
subst 20726 113 17 20298 20778
mp 20723 20724 20779
intro 20780
mp 7723 2166 20781
intro 20782
gen 20783
mp 116 2166 20784
intro 20785
dne 20786
mp 3198 2166 20787
intro 20788
gen 20789
mp 116 2166 20790
intro 20791
dne 20792
intro 20793
intro 20794
gen 20795
gen 20796
gen 20797
mp 126 20722 20798
intro 20799
spec 106 0 2166
= 7220 1
subst 20802 5 1 2166 7224
mp 19841 20801 20803
intro 20804
intro 20805
gen 20806
gen 20807
mp 111 20800 20808
intro 20809
= 2149 193
spec 100 51 2166
mp 20811 20812 2190
intro 20813
gen 20814
mp 103 20810 20815
intro 20816
spec 95 1 2166
mp 3 20818 7541
intro 20819
gen 20820
mp 98 20817 20821
intro 20822
= 2170 1
spec 90 0 2166
mp 20824 20825 2176
intro 20826
gen 20827
mp 93 20823 20828
intro 20829
* 69 193
* 5 193
* 17 20832
= 20831 20833
imp 84 20834
all 20835
* 59 0
* 1 0
* 5 20838
= 20837 20839
ind 84
* 69 0
= 20842 1
= 5943 70
= 1 6014
mul0 1
law 20846
refl 20838
law 20848
subst 20845 20838 0 20847 20849
refl 6014
law 20851
subst 20844 0 20838 20850 20852
= 1 5943
subst 20854 6014 0 6029 20852
subst 2758 6014 20839 20853 20855
mul0 59
law 20857
subst 20843 0 20839 20856 20858
mp 20840 20841 20859
* 528 6
= 20861 1
+ 82 69
* 528 5
+ 20864 528
= 20865 1
+ 83 69
+ 17969 528
= 20868 1
+ 59 5
* 17 20870
+ 69 17
* 112 20872
= 20873 445
= 1 1595
mulS 5 1
law 20876
refl 20832
law 20878
subst 20875 20832 20870 20877 20879
refl 20871
law 20881
subst 20874 20870 20832 20880 20882
= 1 20873
* 112 1454
+ 17969 445
= 20885 20886
spec 7211 59 7212
spec 20887 5 20888
subst 20884 20871 20867 20889 20882
subst 20869 20871 20833 20883 20890
= 20865 7197
refl 20863
law 20893
subst 20892 82 83 2166 20894
subst 20866 20867 20833 20891 20895
mulS 69 1
law 20897
subst 20862 20863 20833 20896 20898
intro 20899
gen 20900
mp 20836 20860 20901
gen 20902
gen 20903
mp 87 20830 20904
intro 20905
* 7153 5
= 20907 1
* 1 18
* 5 7153
= 20910 1
+ 7545 64
+ 1662 2901
= 20913 1
+ 70 64
+ 148 2901
= 20916 1605
spec 66 1 2166
spec 65 5 20918
refl 20915
law 20920
subst 20917 64 59 20919 20921
= 20913 7068
spec 65 17 20918
refl 20912
law 20925
subst 20923 7545 70 20924 20926
subst 20914 20915 77 20922 20927
* 5 113
+ 1662 59
= 20929 20930
spec 73 17 14859
spec 20931 5 20932
subst 20911 20912 77 20928 20933
* 7153 1
* 1 7153
= 20935 20936
spec 66 18 2166
spec 20937 1 20938
subst 20908 20909 77 20934 20939
gen 20940
gen 20941
gen 20942
mp 81 20906 20943
intro 20944
* 17 20063
* 17 193
+ 69 20947
= 20946 20948
imp 72 20949
all 20950
* 5 2170
+ 59 6014
= 20952 20953
ind 72
* 17 2172
= 20956 1
= 69 1
+ 59 0
+ 69 0
= 20960 1454
refl 20959
law 20962
subst 20961 0 6014 20855 20963
= 1 20960
add0 59
law 20966
subst 20965 20959 59 20967 20963
subst 20958 20959 20953 20964 20968
= 20956 70
refl 20952
law 20971
subst 20970 2170 1 2176 20972
subst 20957 59 20953 20969 20973
mp 20954 20955 20974
* 112 20077
= 20976 1
* 17 9
s 18
* 112 20979
= 20980 1
+ 68 17
* 112 18
+ 20983 112
= 20984 1
+ 71 17
+ 528 148
+ 20987 112
= 20988 1
+ 70 17
+ 69 20990
+ 148 112
+ 528 20992
= 20993 1544
* 112 6
= 1 20995
mulS 17 1
law 20997
refl 20947
law 20999
subst 20996 20947 20990 20998 21000
refl 20991
law 21002
subst 20994 20990 20947 21001 21003
+ 20987 1
+ 528 1605
= 21005 21006
+ 6098 1
+ 1510 8
= 21008 21009
all 21010
spec 23 69 2166
spec 21011 70 21012
spec 21007 17 21013
subst 20989 20991 20948 21004 21014
= 20984 7184
refl 20982
law 21017
subst 21016 68 71 2166 21018
subst 20985 20986 20948 21015 21019
mulS 17 8
law 21021
subst 20981 20982 20948 21020 21022
= 20976 445
addS 5 1
law 21025
refl 20946
law 21027
subst 21024 20063 9 21026 21028
subst 20977 20978 20948 21023 21029
intro 21030
gen 21031
mp 20951 20975 21032
gen 21033
gen 21034
mp 75 20945 21035
intro 21036
= 20832 18822
imp 65 21038
all 21039
= 20838 48
ind 65
= 6014 1
= 1 7543
spec 49 1 2166
refl 48
law 21046
subst 21044 48 0 21045 21047
subst 21043 0 48 21048 20847
mp 21041 21042 21049
= 1595 1
= 20872 1
+ 64 5
* 6 17
= 1 21054
spec 62 1 2166
spec 61 5 21056
refl 18822
law 21058
subst 21055 18822 21053 21057 21059
= 20872 42
refl 20870
law 21062
subst 21061 59 64 2166 21063
subst 21052 21053 18822 21060 21064
subst 21051 20870 18822 21065 20877
intro 21066
gen 21067
mp 21040 21050 21068
gen 21069
mp 67 21037 21070
intro 21071
* 6 193
+ 20832 193
= 21073 21074
imp 61 21075
all 21076
+ 20838 0
= 18940 21078
ind 61
= 18944 1
= 1 6015
add0 20838
law 21083
refl 21078
law 21085
subst 21082 21078 20838 21084 21086
subst 2758 20838 21078 21087 20850
subst 21081 0 21078 21088 18948
mp 21079 21080 21089
* 168 6
= 21091 1
+ 7744 168
= 21093 1
+ 60 6
+ 69 5
+ 21096 168
= 21097 1
+ 60 5
s 21099
+ 21096 17
s 21101
= 21102 1
+ 20870 1
s 21104
+ 20872 5
s 21106
= 21107 1
+ 20870 193
+ 20872 6
= 21110 20065
refl 21109
law 21112
subst 21111 20870 20832 20880 21113
= 1 21110
addS 20870 1
law 21116
subst 21115 21109 21105 21117 21113
subst 21108 21109 21074 21114 21118
= 21102 193
+ 21096 1
+ 1454 5
= 21121 21122
+ 616 1
+ 1544 5
= 21124 21125
all 21126
spec 29 59 2166
spec 21127 1 21128
spec 21123 5 21129
refl 21100
law 21131
subst 21120 21099 21104 21130 21132
subst 21103 21105 21074 21119 21133
addS 60 5
law 21135
subst 21098 21100 21074 21134 21136
= 21093 20069
subst 21138 58 60 2166 19066
subst 21094 21095 21074 21137 21139
mulS 6 1
law 21141
subst 21092 19064 21074 21140 21142
intro 21143
gen 21144
mp 21077 21090 21145
gen 21146
mp 63 21072 21147
intro 21148
* 51 193
= 21150 193
imp 56 21151
all 21152
* 51 0
= 21154 0
ind 56
mul0 51
law 21157
mp 21155 21156 21158
* 51 6
= 21160 1
+ 55 51
+ 255 51
= 21163 1
+ 55 0
s 21165
+ 255 0
s 21167
= 21168 1
s 55
= 256 193
refl 21170
law 21172
subst 21171 55 1 2166 21173
= 21168 193
add0 55
law 21176
refl 21166
law 21178
subst 21175 21165 55 21177 21179
subst 21169 21170 193 21174 21180
addS 55 0
law 21182
subst 21164 21166 193 21181 21183
mulS 51 1
law 21185
subst 21161 21162 193 21184 21186
intro 21187
gen 21188
mp 21153 21159 21189
mp 57 21149 21190
intro 21191
= 14807 1
+ 20838 1
+ 6014 5
= 21195 1
= 21195 13
refl 21194
law 21198
subst 21197 20838 0 20847 21199
subst 21196 2 1 7541 21200
mulS 1 0
law 21202
subst 21193 21194 1 21201 21203
gen 21204
mp 54 21192 21205
intro 21206
* 0 193
= 21208 0
imp 49 21209
all 21210
* 0 0
= 21212 0
ind 49
mul0 0
law 21215
mp 21213 21214 21216
* 0 6
= 21218 1
+ 48 0
+ 7543 0
= 21221 1
add0 48
law 21223
subst 21222 48 0 2166 21224
mulS 0 1
law 21226
subst 21219 21220 0 21225 21227
intro 21228
gen 21229
mp 21211 21217 21230
mp 50 21207 21231
intro 21232
= 113 25
imp 21234 6096
= 128 8
imp 21236 7594
all 21237
spec 40 17 2166
spec 21238 5 21239
spec 21235 1 21240
= 135 1
spec 14 5 2167
subst 8318 13 8 21243 2166
subst 21242 42 8 21244 8323
mp 36 21241 21245
intro 21246
gen 21247
gen 21248
gen 21249
mp 47 21233 21250
intro 21251
+ 17 193
= 21253 20063
imp 21254 37
imp 38 21255
all 21256
= 2172 2170
imp 21258 104
ind 38
subst 20802 2170 1 2176 2166
subst 1527 2172 1 21261 20082
intro 21262
mp 21259 21260 21263
= 20116 9
inj 25 8
law 21266
+ 112 6
= 21268 1
subst 21269 20063 9 21026 2166
= 1 21268
addS 17 1
law 21272
refl 21253
law 21274
subst 21271 21253 20116 21273 21275
subst 20118 21253 9 21270 21276
mp 21265 21267 21277
mp 36 2166 21278
intro 21279
intro 21280
gen 21281
mp 21257 21264 21282
gen 21283
gen 21284
mp 41 21252 21285
intro 21286
+ 112 18
= 21288 1
+ 7153 5
= 21290 1
+ 8300 1
+ 8263 1
= 21293 15480
spec 14715 17 14716
spec 21294 1 21295
= 21290 13
refl 19
law 21298
subst 21297 18 8300 8362 21299
subst 21291 21292 31 21296 21300
= 1 21290
+ 7153 1
= 21303 15479
spec 10032 5 10033
spec 21304 1 21305
subst 21302 19 20 21306 21299
subst 21289 19 31 21301 21307
gen 21308
gen 21309
gen 21310
mp 35 21287 21311
intro 21312
+ 17 13
+ 135 17
= 1 21315
spec 10032 1 10033
spec 14714 5 21317
refl 26
law 21319
subst 21316 26 21314 21318 21320
= 21288 113
refl 20
law 21323
subst 21322 8 13 15006 21324
subst 21289 21314 26 21321 21325
subst 21291 20 26 21326 21306
gen 21327
gen 21328
gen 21329
mp 30 21313 21330
intro 21331
+ 18 193
+ 17 20063
= 21333 21334
imp 21 21335
all 21336
+ 8 0
+ 5 2170
= 21338 21339
ind 21
+ 18 0
= 21342 1
= 18 25
= 1 2172
refl 2170
law 21346
subst 21345 2170 1 2176 21347
refl 8
law 21349
subst 21344 1 2170 21348 21350
add0 8
law 21352
subst 21343 8 21339 21351 21353
mp 21340 21341 21354
+ 7153 6
= 21356 1
s 19
s 21290
= 21359 1
s 20
s 21288
= 21362 1
+ 17 9
+ 112 20979
= 21365 113
= 1 20077
subst 21367 20063 9 21026 20093
refl 21364
law 21369
subst 21366 9 20063 21368 21370
= 1 21365
addS 17 8
law 21373
subst 21372 21364 21361 21374 21370
subst 21363 21364 21334 21371 21375
= 21359 193
refl 21358
law 21378
subst 21377 19 20 2166 21379
subst 21360 21361 21334 21376 21380
addS 18 1
law 21382
subst 21357 21358 21334 21381 21383
intro 21384
gen 21385
mp 21337 21355 21386
gen 21387
gen 21388
mp 24 21332 21389
intro 21390
= 20063 17282
imp 14 21392
all 21393
= 2170 2
ind 14
+ 0 5
= 1 21397
refl 2
law 21399
subst 21398 2 1 7541 21400
subst 19841 1 2 21401 2176
mp 21395 21396 21402
= 20979 1
s 13
= 1 17285
spec 11 1 2166
spec 10 5 21407
subst 21406 17282 21405 21408 17315
= 20979 193
refl 9
law 21411
subst 21410 8 13 2166 21412
subst 21404 21405 17282 21409 21413
subst 20078 9 17282 21414 21026
intro 21415
gen 21416
mp 21394 21403 21417
gen 21418
mp 16 21391 21419
intro 21420
+ 6 193
s 20063
= 21422 21423
imp 10 21424
all 21425
+ 193 0
= 21427 2171
ind 10
+ 6 0
= 21430 1
subst 20019 1 2170 21348 2188
add0 193
law 21433
subst 21431 193 2171 21432 21434
mp 21428 21429 21435
+ 168 6
= 21437 1
s 7
s 17288
= 21440 1
s 9
s 20979
= 21443 193
refl 21442
law 21445
subst 21444 9 20063 21368 21446
= 21440 193
refl 21439
law 21449
subst 21448 7 9 2166 21450
subst 21441 21442 21423 21447 21451
addS 6 1
law 21453
subst 21438 21439 21423 21452 21454
intro 21455
gen 21456
mp 21426 21436 21457
gen 21458
mp 12 21421 21459
intro 21460
+ 0 193
= 21462 193
imp 3 21463
all 21464
= 6024 0
ind 3
mp 21466 21467 6026
+ 0 6
= 21469 1
s 2
s 21397
= 21472 193
refl 21471
law 21474
subst 21473 2 1 2166 21475
addS 0 1
law 21477
subst 21470 21471 193 21476 21478
intro 21479
gen 21480
mp 21465 21468 21481
mp 4 21461 21482"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 4
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 10
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 10 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ 0)) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n1 = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n1) → False)) → False) → ((((n1 * n2) + n3) = n0) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))))) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → (((((n0 = 0) → (n1 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (n5 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ 0)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n2 = 0) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → ((((n2 * n3) + n5) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((n5 + n6) = n3) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n5 * (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n1 = (Nat.succ n4)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ 0))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + n1)))))))) → ((((n1 = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n1)) ∧ (((n1 * n2) + n3) = n0))))) → (n2 = 0))))) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0))) → (n1 = 0)) ∧ (((n0 = 0) → (n1 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n0)) ∧ (∃ n6 : Nat, (((Nat.succ n0) + n6) = (n5 * (Nat.succ (Nat.succ 0)))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ 0))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + n2)))))))) → ((((n2 = 0) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (((n2 * n3) + n5) = n0))))) → ((((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ (Nat.succ 0)))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ 0)))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, ((n5 + n6) = n3)) ∧ (∃ n6 : Nat, (((Nat.succ n3) + n6) = (n5 * (Nat.succ (Nat.succ 0)))))))))))) → (n1 = (Nat.succ n4)))))))))))) :=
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
